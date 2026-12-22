import Accelerando.Models.V3.Gall
import Accelerando.Specs.Words

namespace Accelerando.V3.Anvil.Split
open AArch64.Anvil Words

abbrev High := Fin (2^31)
abbrev Hint := Fin 8
abbrev Low := Fin 11 → Hint

def channel : Census.Code (High × Low) (2^64) :=
  (Census.Code.index _).pair ((Census.Code.index _).array _)

structure State where
  main : List Word := []
  parts : List Hint := []
  label : Nat := 0

abbrev Rival := Contender 16 State
abbrev Instruction := Anvil.Op 16

def listen (op : Words.Op) (a b : State) :=
  channel.read (op.fuse.mix (a.main.headD 0) (b.main.headD 0)).toFin

def answer (op : Words.Op) (s : State) : Word :=
  let major : High := ⟨s.label % (2^31),Nat.mod_lt _ (by decide)⟩
  let terms := fun i : Fin 11 => s.parts[i.val]?.getD 0
  op.fuse.mix (BitVec.ofFin (channel.rank (major,terms))) (op.fuse.gather id s.main)

def probe (i j : Fin 16) : Probe 16 State :=
  {kind := if i = j then .single else .pair, base := 31, index := 31,
   dst := fun b => if b then j.val else i.val,
   pick := fun b _ _ _ => [if b then j else i],
   take := fun _ _ _ cells => {main := [pack (fun j => (cells j).headD 0)]}}

def mix (op : Words.Op) (a b d : Reg) (id : Option (Fin 11)) (label : Nat := 0) :
    Gate State Hint where
  vector := false
  dst := d
  left := a
  right := b
  extra := if id.isSome then 0 else a
  other := if id.isSome then 1 else b
  hint u v := (id.map (fun i => (listen op u v).2 i)).getD 0
  compute x y h :=
    {main := x.main ++ y.main,
     parts := x.parts ++ y.parts ++ if id.isSome then [h] else [],
     label}

def loads : List (Probe 16 State) :=
  [probe 2 3,probe 4 4,probe 5 5,probe 6 7,probe 0 0,probe 1 1,
   probe 8 8,probe 9 10,probe 11 11,probe 12 13,probe 14 14,probe 15 15]

def gates (op : Words.Op) : List (Gate State Hint) :=
  [mix op 2 3 16 none,mix op 4 5 17 none,
   mix op 16 17 18 (some 0),mix op 6 7 19 (some 1),
   mix op 18 19 20 (some 2),mix op 8 9 21 (some 3),mix op 10 11 22 (some 5),
   mix op 20 21 23 (some 4),mix op 22 12 24 (some 6),mix op 13 14 25 (some 8),
   mix op 23 24 26 (some 7),mix op 25 15 27 (some 9)]

def lastGate (op : Words.Op) (value : Nat) := mix op 26 27 28 (some 10) value

def tree (op : Words.Op) : Nat → Nat → Rival
  | 0,u => .op (lastGate op u) (.ret 28)
  | n+1,u => .test 0 1 (fun a b =>
      ⟨(listen op a b).1.val / 2^n % 2,Nat.mod_lt _ (by decide)⟩)
      fun bit => tree op n (2*u+bit.val)

def program (op : Words.Op) : Rival :=
  loads.foldr Code.load ((gates op).foldr Code.op (tree op 31 0))

def fork : Instruction := {form := .choice,args := [0,1]}
def leave : Instruction := {form := .ret,args := [28]}

theorem pick (x : Record) (op : Words.Op) (r : File State) (n : Nat) :
    let high := (listen op (r 0) (r 1)).1.val
    run x (tree op n (high / 2^n)) r =
      ⟨(lastGate op high).step r 28,
        List.replicate n fork ++ [(lastGate op 0).event 16 8,leave]⟩ := by
  induction n with
  | zero =>
    dsimp only
    rw [Nat.pow_zero,Nat.div_one]
    rfl
  | succ n ih =>
    let high := (listen op (r 0) (r 1)).1.val
    have eq : 2*(high / 2^(n+1)) + high / 2^n % 2 = high / 2^n := by
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]; omega
    change run x (tree op (n+1) (high / 2^(n+1))) r = _
    rw [tree,run]
    dsimp only
    rw [eq,ih,List.replicate_succ]
    rfl

def file (op : Words.Op) (x : Record) : File State :=
  let start : File State := fun _ => {}
  let full := loads.foldl (fun r g => g.step x r) start
  (gates op).foldl (fun r g => g.step r) full

def plan (op : Words.Op) :=
  (loads.map fun l => l.event (fun _ => {})) ++
  (gates op |>.map (·.event 16 8)) ++
  (List.replicate 31 fork ++ [(lastGate op 0).event 16 8,leave])

set_option maxRecDepth 12000 in
theorem evaluated (op : Words.Op) (x : Record) :
    let r := file op x
    let high := (listen op (r 0) (r 1)).1.val
    run x (program op) (fun _ => {}) =
      ⟨(lastGate op high).step r 28,plan op⟩ := by
  let r := file op x
  have go := pick x op r 31
  dsimp only at go
  rw [Nat.div_eq_of_lt (listen op (r 0) (r 1)).1.isLt] at go
  let out := run x (tree op 31 0) r
  have eq : run x (program op) (fun _ => {}) =
      ⟨out.value, (loads.map fun l => l.event (fun _ => {})) ++
        ((gates op |>.map (·.event 16 8)) ++ out.path)⟩ := by rfl
  rw [eq]
  unfold out
  rw [go]
  rfl

def flatten (v : Low) : List Hint :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10]

theorem unpack (v : Low) : (fun i : Fin 11 => (flatten v)[i.val]?.getD 0) = v := by
  funext i
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩

def word (x : Record) (i : Fin 16) : Word := pack (fun j => x j i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem correct (op : Words.Op) (x : Record) :
    answer op (run x (program op) (fun _ => {})).value = result op x := by
  rw [evaluated]
  let key := (op.fuse.mix (word x 0) (word x 1)).toFin
  let tags := channel.read key
  let rest := (List.finRange 16).drop 2
  have joined : let r := file op x
                (lastGate op (listen op (r 0) (r 1)).1.val).step r 28 =
                  ⟨rest.map (word x),flatten tags.2,tags.1.val⟩ := by rfl
  rw [joined]
  change op.fuse.mix
    (BitVec.ofFin (channel.rank
      ((⟨tags.1.val % 2^31,Nat.mod_lt _ (by decide)⟩ : High),
        fun i : Fin 11 => (flatten tags.2)[i.val]?.getD 0)))
    (op.fuse.gather id (rest.map (word x))) = _
  rw [unpack,show (⟨tags.1.val % 2^31,Nat.mod_lt _ (by decide)⟩ : High) = tags.1
    from Fin.ext (Nat.mod_eq_of_lt tags.1.isLt),show (tags.1,tags.2) = tags from rfl]
  unfold tags
  rw [channel.right]
  change op.fuse.mix (op.fuse.mix (word x 0) (word x 1)) _ = _
  rw [op.fuse.assoc]
  rfl

end Accelerando.V3.Anvil.Split
