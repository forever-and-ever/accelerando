import Accelerando.Core.Substitution
import Accelerando.Results.Sad
import Accelerando.ISA.AArch64.Pairwise

namespace Accelerando.Sad.Neon
open AArch64.AAPCS64 AArch64.Pairwise

/-- A straight-line template: LD1 twice (post-index by register), UABD,
    UADDLP for the first row or UADALP for each subsequent row. -/
def group (first : Bool) : List Nat :=
  [0x4cc17000, 0x4cc37041, 0x6e217400, if first then 0x6e202802 else 0x6e206802]

private def bytes (w : Nat) := [w % 256, w/256%256, w/65536%256, w/16777216]

def image : List Nat :=
  (group true ++ (List.replicate 15 (group false)).flatten ++
    [0x6e703840, 0x1e260000]).flatMap bytes ++ ret

/-- Address before each LD1. Post-index writeback wraps at 64 bits;
    the last updated pointer need not name an accessible byte. -/
def address (r : Registers) (i : Nat) : Nat → Word
  | 0 => r.x i
  | k+1 => address r i k + r.x (i+1)

theorem pointer (r : Registers) (i k : Nat) :
    address r i k = BitVec.ofInt 64 ((r.x i).toNat + (k : Int) * (r.x (i+1)).toInt) := by
  induction k with
  | zero => simp [address]
  | succ k ih =>
    rw [address, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc,
      BitVec.ofInt_add _ (r.x (i+1)).toInt, BitVec.ofInt_toInt]

theorem load {r : Registers} {i : Nat} (valid : (plane r i).valid) (y : Lane) :
    (address r i y.val).toNat = ((plane r i).start y).toNat := by
  rw [pointer, BitVec.toNat_ofInt]
  have h := valid y
  change (((plane r i).start y) % (↑(2^64 : Nat) : Int)).toNat = _
  rw [Int.emod_eq_of_lt h.1 (by omega)]

private theorem row (a : Halves) (v : Lane → Nat) (ok : ∀ i, a i + 510 < 65536)
    (small : ∀ i, v i ≤ 255) : reduce (update a v) = reduce a + total v := by
  have partition : List.finRange 16 = (List.finRange 8).flatMap fun i => [lo i,hi i] :=
    by decide +kernel
  unfold total reduce
  rw [partition]
  generalize List.finRange 8 = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    have room : a j + (v (lo j) + v (hi j)) < 65536 := by
      have := small (lo j)
      have := small (hi j)
      have := ok j
      omega
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
    rw [ih,show update a v j = _ from Nat.mod_eq_of_lt room]
    omega

def diff (s : Entry) (y : Nat) (x : Lane) :=
  gap (s.data ((address s.regs 0 y).toNat + x.val))
      (s.data ((address s.regs 2 y).toNat + x.val))

theorem accumulate (s : Entry) (ys : List Lane) (a : Halves)
    (room : ∀ i, a i + 510 * ys.length < 65536) :
    reduce (ys.foldl (fun acc y => update acc (diff s y.val)) a) =
      reduce a + (ys.map (fun y => total (diff s y.val))).sum := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons,Nat.mul_succ] at room
    have small (i : Lane) : diff s y.val i ≤ 255 := gap_le _ _
    have safe (i : Fin 8) : a i + 510 < 65536 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left _ _) _) (room i)
    have next (i : Fin 8) : update a (diff s y.val) i + 510 * ys.length < 65536 := by
      have := small (lo i)
      have := small (hi i)
      have := room i
      unfold update; omega
    rw [List.foldl_cons, ih _ next, row a _ safe small,
      List.map_cons,List.sum_cons,Nat.add_assoc]

def program : Nat → List Insn
  | 0 => []
  | n+1 => program n ++ [.load0,.load1,.uabd,if n = 0 then .uaddlp else .uadalp]

def path := program 16 ++ [.uaddlv,.fmov]

theorem decoded : decode image = some path := by decide +kernel

def acc (s : Entry) : Nat → Halves
  | 0 => fun _ => 0
  | n+1 => update (acc s n) (diff s n)

def visits (r : Registers) : Nat → List Nat
  | 0 => []
  | n+1 => visits r n ++ [(address r 0 n).toNat, (address r 2 n).toNat]

def execute (s : Entry) (p : List Insn) :=
  p.foldl (advance s.regs s.data) (enter s.regs)

private theorem prefixState (s : Entry) (n : Nat) :
    let t := execute s (program n)
    t.x0 = address s.regs 0 n ∧ t.x2 = address s.regs 2 n ∧
    t.loads = visits s.regs n ∧ (n ≠ 0 → t.v2 = acc s n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,fun ne => False.elim (ne rfl)⟩
  | succ n ih =>
    obtain ⟨p,q,h,a⟩ := ih
    simp only [execute] at p q h a
    simp only [program,execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases first : n = 0
    · subst n; exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
    simp only [if_neg first,advance,p,q,h,a first,List.append_assoc,List.cons_append,
      List.nil_append,address,visits,acc]
    exact ⟨trivial,trivial,trivial,fun _ => rfl⟩

private theorem tail (s : Entry) : execute s path =
    advance s.regs s.data (advance s.regs s.data (execute s (program 16)) .uaddlv) .fmov := by
  simp only [execute,path,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem accesses {s : Entry} (ok : contract.pre s) :
    (execute s path).loads = starts s.regs := by
  simp only [tail,advance]
  rw [(prefixState s 16).2.2.1]
  have expand : visits s.regs 16 = (List.finRange 16).flatMap fun y =>
      [(address s.regs 0 y.val).toNat,(address s.regs 2 y.val).toNat] := by rfl
  simp only [expand,starts,load ok.2.1,load ok.2.2]

theorem arithmetic {s : Entry} (ok : contract.pre s) : reduce (acc s 16) = value s := by
  have expand : acc s 16 =
      (List.finRange 16).foldl (fun a y => update a (diff s y.val)) (fun _ => 0) := by rfl
  rw [expand,accumulate _ _ _ (by simp),show reduce (fun _ => 0) = 0 by decide +kernel,
    Nat.zero_add]
  change total (fun y => total (diff s y.val)) = _
  unfold value score
  apply congrArg total
  funext y
  apply congrArg total
  funext x
  simp only [diff,Plane.addr,load ok.2.1,load ok.2.2]

theorem returned {s : Entry} (ok : contract.pre s) :
    (execute s path).x0 = BitVec.ofNat 64 (value s) := by
  simp only [tail,advance]
  have bound : value s ≤ 65280 := fits _ _ _
  rw [low_scalar,(prefixState s 16).2.2.2 (by decide),arithmetic ok,
    Nat.mod_eq_of_lt (by omega)]

def exit (s : Entry) (t : State) : Entry := ⟨leave s.regs t,s.data⟩

/-- The only memory instructions are unmasked 16-byte loads. Check their
    entire footprint, not just the sector count. -/
def run (code : List Nat) : Behavior Entry (List Nat) :=
  .graph fun s t tr => ∃ p, decode code = some p ∧
    (∀ a ∈ (execute s p).loads, a ∈ starts s.regs) ∧
    t = exit s (execute s p) ∧ tr = charge (execute s p).loads

theorem simulates : Simulates contract (run image) rows := by
  constructor
  · intro s ok _
    have ran : (run image).returns s (exit s (execute s path)) (charge (execute s path).loads) :=
      ⟨path, decoded, by rw [accesses ok]; exact fun _ h => h,rfl,rfl⟩
    have unique : ∀ t tr, (run image).returns s t tr →
        exit s (execute s path) = t ∧ charge (execute s path).loads = tr := by
      rintro _ _ ⟨p,h,_,rfl,rfl⟩
      rw [Option.some.inj (h.symm.trans decoded)]
      exact ⟨rfl,rfl⟩
    exact ⟨fun h => h ⟨_,_,ran,unique⟩,_,_,ran⟩
  rintro s t tr ok ⟨p,h,_,rfl,rfl⟩
  rw [Option.some.inj (h.symm.trans decoded),accesses ok]
  refine ⟨finish s,⟨rfl,rfl⟩,?_⟩
  intro good
  have same : abi.observe (exit s (execute s path)).regs = abi.observe (finish s).regs := by
    have notTwo (i : Fin 11) : 19+i.val ≠ 2 := by omega
    simp [exit,leave,finish,resume,abi,view,notTwo]
  have out : result (exit s (execute s path)) = result (finish s) := by
    simp [result,exit,leave,finish,resume,returned ok]
  exact ⟨same.trans good.1,Prod.ext rfl (out.trans (Prod.mk.inj good.2).2)⟩

theorem correct : Implements (run image) contract := simulates.correct Sad.correct

theorem replacement {T : Type} {p : Behavior Entry T} (ok : Implements p contract) :
    Agree contract.pre (fun s => (abi.observe s.regs,s.data,result s)) (run image) p :=
  correct.agree ok (abi.preserves Call.regs (Contract.observing_determines _ _ _))

theorem optimal : WorstOptimal contract Admitted List.length (run image) 64 :=
  simulates.transport Sad.optimal (simulates.replay Sad.correct admitted)

end Accelerando.Sad.Neon
