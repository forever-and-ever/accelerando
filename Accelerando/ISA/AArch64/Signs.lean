import Accelerando.ISA.AArch64.Ink
import Accelerando.Specs.Scan

namespace Accelerando.AArch64.Stencil
open AAPCS64

def Good (m : Memory) (a n : Nat) := ∀ i < n, (m (a+i)).toNat < 128
def clean (v : Memory) := ∀ i < 16, (v i).toNat < 128
def quiet (x : Word) := x &&& mask = 0

theorem good_iff (m : Memory) (a n : Nat) : Scan.ascii a n m = true ↔ Good m a n := by
  simp only [Scan.ascii,decide_eq_true_eq,Scan.miss,Scan.high,decide_eq_false_iff_not,
    Nat.not_le,Good]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.isLt⟩

theorem chop (m : Memory) (a n k : Nat) :
    Good m a (n+k) ↔ Good m a n ∧ Good m (a+n) k := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),fun i hi =>
      by rw [Nat.add_assoc]; exact h _ (by omega)⟩
  rintro ⟨p,q⟩ i hi
  by_cases early : i < n
  · exact p i early
  have := q (i-n) (by omega)
  rwa [show a+n+(i-n) = a+i by omega] at this

theorem clean_iff (v : Memory) : nonnegative v = true ↔ clean v := by
  simp [nonnegative,clean]

theorem clean_load (m : Memory) (a n : Nat) (len : n ≤ 16) :
    clean (qload m a n) ↔ Good m a n := by
  constructor
  · intro h i hi
    simpa only [qload,if_pos hi] using h i (by omega)
  intro h i _
  unfold qload
  split
  · next h' => exact h i h'
  decide

private theorem byte (x : BitVec 8) : x.toNat < 128 ↔ x.msb = false := by
  rw [BitVec.msb_eq_decide,decide_eq_false_iff_not,Nat.not_le]

theorem combine (u v : Memory) :
    clean (fun i => u i ||| v i) ↔ clean u ∧ clean v := by
  simp only [clean,byte,BitVec.msb_or,Bool.or_eq_false_iff]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩

theorem pair (x y : Word) : quiet (x ||| y) ↔ quiet x ∧ quiet y := by
  unfold quiet
  rw [BitVec.and_or_distrib_right]
  exact BitVec.or_eq_zero_iff

private theorem splitMask (x y : Words.Digits) :
    Words.pack x &&& Words.pack y = Words.pack (fun i => x i &&& y i) := by
  unfold Words.pack
  rw [@BitVec.and_append 8 56, @BitVec.and_append 8 48, @BitVec.and_append 8 40,
    @BitVec.and_append 8 32, @BitVec.and_append 8 24, @BitVec.and_append 8 16,
    @BitVec.and_append 8 8]

private theorem bit (x : BitVec 8) : x &&& 128 = 0 ↔ x.toNat < 128 := by
  have test : ∀ i : Fin 256, (BitVec.ofNat 8 i.val &&& 128 = 0 ↔
      (BitVec.ofNat 8 i.val).toNat < 128) := by decide +kernel
  simpa using test ⟨x.toNat,x.isLt⟩

theorem quiet_load (m : Memory) (a : Nat) : quiet (dload m a) ↔ Good m a 8 := by
  have pieces : mask = Words.pack (fun _ => 128) := by decide +kernel
  have off : Words.pack (fun _ => 0) = 0 := by decide +kernel
  rw [quiet,pieces,dload,splitMask,← off]
  constructor
  · intro eq i hi
    exact (bit _).mp (congrFun (Words.injective _ _ eq) ⟨i,hi⟩)
  intro all
  exact congrArg Words.pack (funext fun i => (bit _).mpr (all i.val i.isLt))

end Accelerando.AArch64.Stencil
