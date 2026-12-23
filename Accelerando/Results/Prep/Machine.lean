import Accelerando.Results.Prep.Custody
import Accelerando.ISA.Countdown

namespace Accelerando.Prep
open AArch64 (Memory write)
open AArch64.Shove
open AArch64.Extend (State)
open AArch64.Stencil (File initial returned)
open AArch64.Tile (Entry)

/-- A loop over whole rows. X0, X1 and X2 arrive as destination,
    source and pitch. W7 counts laps. -/
structure Kernel where
  rows : Nat
  body : List Insn

namespace Kernel
variable (k : Kernel)

def trips := 64 / k.rows
def front : List Insn := [.movz 7 k.trips]
def test : Insn := .subs 7 7 1
def jump : Insn := .bne (k.body.length+1)
def lap := k.body ++ [test,k.jump]
def image := k.front ++ k.lap ++ [.ret]
def trace := k.front ++ (List.replicate k.trips k.lap).flatten ++ [.ret]

def Sound : Prop :=
  k.image.all Insn.valid ∧ k.image.all Insn.scratch ∧ k.body.all straight ∧
    k.rows * k.trips = 64 ∧ Audited k.rows k.body

instance : Decidable k.Sound := by unfold Sound; infer_instance

/-- Code that may run once ahead of the loop. -/
def Admits (pre : List Insn) : Prop :=
  pre.all Insn.valid ∧ pre.all Insn.scratch ∧ pre.all straight ∧ Inert k.rows pre

instance (pre : List Insn) : Decidable (k.Admits pre) := by unfold Admits; infer_instance

private abbrev Owed (t : Tract) (old : Memory) (j : Nat) (s : State) : Prop :=
  ∃ y, y + j*k.rows = 64 ∧ Holds t old y {} s ∧ s.reg.num 7 = j

private theorem tick (b : State) {j : Nat} (count : b.reg.num 7 = j+1) (small : j+1 < 2^32) :
    (eval b test).reg.num 7 = j ∧ (eval b test).reg.z = (j == 0) ∧
      (∀ i < 3, (eval b test).reg.x i = b.reg.x i) ∧
      (eval b test).reg.v = b.reg.v ∧ (eval b test).mem = b.mem := by
  have left : (2^32 + b.reg.num 7 % 2^32 - 1) % 2^32 = j := by omega
  refine ⟨?_,?_,fun i lt => ?_,rfl,rfl⟩
  · show (BitVec.ofNat 64 ((2^32 + b.reg.num 7 % 2^32 - 1) % 2^32)).toNat = j
    rw [left,BitVec.toNat_ofNat]
    omega
  · show ((2^32 + b.reg.num 7 % 2^32 - 1) % 2^32 == 0) = (j == 0)
    rw [left]
  · show (if i = 7 then _ else b.reg.x i) = _
    rw [if_neg (by omega)]

theorem machine {pre : List Insn} (ok : k.Sound) (calm : k.Admits pre) (t : Tract) (s : Entry)
    (legal : (contract t).pre s) :
    ∃ u, (cpu t.rights).Runs (pre ++ k.image) ⟨initial s.regs,s.data⟩ (pre ++ k.trace) u ∧
      (contract t).post s ⟨returned s.regs u.reg,u.mem⟩ := by
  obtain ⟨-,scratch,row,size,audit⟩ := ok
  obtain ⟨-,spare,line,inert⟩ := calm
  obtain ⟨d,p,pitch,-⟩ := legal.2
  have live : 0 < k.rows := Nat.pos_of_ne_zero fun none => by
    rw [none,Nat.zero_mul] at size; omega
  have laps : 0 < k.trips := Nat.pos_of_ne_zero fun none => by
    rw [none,Nat.mul_zero] at size; omega
  have few : k.trips ≤ 64 := Nat.div_le_self ..
  suffices ∃ u, (cpu t.rights).Runs (pre ++ k.image) ⟨initial s.regs,s.data⟩ (pre ++ k.trace) u ∧
      k.Owed t s.data 0 u by
    obtain ⟨u,ran,y,all,done,-⟩ := this
    obtain rfl : y = 64 := by omega
    have keep := (decoder t.rights).preserves ran fun i mem a =>
      keeps ((List.mem_append.mp mem).elim (List.all_eq_true.mp spare i)
        (List.all_eq_true.mp scratch i)) a
    refine ⟨u,ran,keep.restores,?_⟩
    show u.mem = t.render s.data
    funext a
    rw [Tract.render,write]
    split
    · have got := done.past (a-t.d) (by omega)
      rwa [show t.d + (a-t.d) = a by omega] at got
    · exact done.frame a (by omega)
  obtain ⟨safe,held⟩ := inert.pass (y := 0)
    (by have := Nat.le_mul_of_pos_right k.rows laps; omega)
    (Holds.enter (s := ⟨initial s.regs,s.data⟩) d p pitch)
  rw [show pre ++ k.image = (pre ++ k.front) ++ k.lap ++ [.ret] by simp [image],
    show pre ++ k.trace = (pre ++ k.front) ++ (List.replicate k.trips k.lap).flatten ++ [.ret] by
      simp [trace]]
  refine ISA.Cursor.countdown (c := cpu t.rights) (front := pre ++ k.front) (body := k.body)
    (test := test) (jump := k.jump) regular (by rw [List.all_append,line]; rfl) row rfl
    (by intro h; cases h) laps (k.Owed t s.data)
    ⟨safe.append (⟨trivial,trivial⟩ : True ∧ True),0,?_,?_,?_⟩ ?_
  · rw [Nat.zero_add,Nat.mul_comm]
    exact size
  · rw [List.foldl_append]
    exact held.transfer
      (fun j lt => by show (if j = 7 then _ else _) = _; rw [if_neg (by omega)]; rfl) rfl rfl
  · rw [List.foldl_append]
    show (File.setX _ 7 (BitVec.ofNat 64 k.trips)).num 7 = k.trips
    rw [File.num_setX,if_pos rfl,BitVec.toNat_ofNat]
    omega
  intro j a owed
  obtain ⟨y,total,h,count⟩ := owed
  rw [Nat.succ_mul] at total
  obtain ⟨safe,done,kept⟩ := audit.lap (by omega) h
  have seven : (k.body.foldl eval a).reg.num 7 = j+1 := by
    unfold File.num
    rw [kept 7 (by decide)]
    exact count
  have small := Nat.le_mul_of_pos_right j live
  obtain ⟨left,zero,same,vectors,memory⟩ := tick _ seven (by omega)
  refine ⟨safe,trivial,trivial,⟨y+k.rows,by omega,done.transfer same vectors memory,left⟩,?_⟩
  show (if (eval (k.body.foldl eval a) test).reg.z = true
      then (pre ++ k.front).length + k.body.length + 1 + 1
      else (pre ++ k.front).length + k.body.length + 1 - (k.body.length+1)) =
    if j = 0 then (pre ++ k.front).length + k.body.length + 2 else (pre ++ k.front).length
  rw [zero]
  by_cases last : j = 0
  · rw [if_pos last,if_pos (beq_iff_eq.mpr last)]
  · rw [if_neg last,if_neg (mt beq_iff_eq.mp last)]
    omega

/-- Every legal call returns, and with the same instruction trace. -/
theorem primed {T : Type} {pre : List Insn} (ok : k.Sound) (calm : k.Admits pre) (t : Tract)
    (project : List Insn → T) :
    Uniform ((decoder t.rights).routine project (pre ++ k.image) (bytes (pre ++ k.image)))
      (contract t) (project (pre ++ k.trace)) := by
  apply (decoder t.rights).realize
    (List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨calm.1,ok.1⟩))
  intro s legal
  obtain ⟨u,ran,out⟩ := k.machine ok calm t s legal
  exact ⟨_,_,ran,rfl,out⟩

theorem correct {T : Type} (ok : k.Sound) (t : Tract) (project : List Insn → T) :
    Uniform ((decoder t.rights).routine project k.image (bytes k.image)) (contract t)
      (project k.trace) :=
  k.primed (pre := []) ok ⟨rfl,rfl,rfl,rfl,rfl⟩ t project

private theorem price_laps (n : Nat) (lap : List Insn) :
    price (List.replicate n lap).flatten = (List.replicate n (price lap)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,← ih]
    exact price_append ..

/-- The priced trace sees a body only through its priced operations. -/
theorem blind {k l : Kernel} (rows : k.rows = l.rows) (body : price k.body = price l.body) :
    price k.trace = price l.trace := by
  have lap : price k.lap = price l.lap := by
    rw [lap,lap,price_append,price_append,body]
    rfl
  rw [trace,trace,price_append,price_append,price_append,price_append,price_laps,price_laps,lap,
    trips,rows]
  rfl

end Kernel
end Accelerando.Prep
