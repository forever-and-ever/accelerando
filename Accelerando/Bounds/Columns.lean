import Accelerando.Specs.Widening
import Accelerando.Bounds.Census
import Accelerando.Bounds.Embargo

namespace Accelerando.Widen
open ByteBank Census

/-- Partition a conversion by whole elements, independently of
    register sizes and the units used to account for memory. -/
structure Columns (x : Slice) (q : Nat) where
  elements : Nat
  positive : 0 < elements
  exactSize : x.n = q*elements

namespace Columns
variable {x : Slice} {q : Nat} (c : Columns x q)

def bytes := c.elements*x.mode.src
def width := c.elements*x.mode.dst
def labels := 256^c.bytes

theorem nonempty : 0 < c.bytes := Nat.mul_pos c.positive x.mode.s
theorem extent : x.n*x.mode.dst = q*c.width := by rw [c.exactSize,Nat.mul_assoc]; rfl
theorem count : 0 < c.labels := Nat.pow_pos (by decide)
theorem bits : c.labels = 2^(8*c.bytes) := (Nat.pow_mul 2 8 c.bytes).symm

def code : Code (Fin c.bytes → BitVec 8) c.labels := (Code.bits 8).array _

def spool (a : Fin q → Fin c.labels) (j : Nat) : BitVec 8 :=
  if h : j/c.bytes < q then c.code.read (a ⟨_,h⟩) ⟨j%c.bytes,Nat.mod_lt _ c.nonempty⟩
  else 0

def seed (a : Fin q → Fin c.labels) : Memory :=
  write (fun _ => 85) x.p (x.n*x.mode.src) (c.spool a)

def address (i : Fin q) (j : Nat) := x.d+(i.val*c.width+j)

def extract (m : Memory) (i : Fin q) :=
  c.code.rank fun j => m (c.address i (j.val/x.mode.src*x.mode.dst+j.val%x.mode.src))

def Changed (old new : Memory) (i : Fin q) :=
  ∃ j < c.width, new (c.address i j) ≠ old (c.address i j)

theorem result (m : Memory) (i : Fin q) {j : Nat} (h : j < c.width) :
    x.render m x.n (c.address i j) =
      x.mode.extend (fun k => m (x.p+(i.val*c.bytes+k))) j := by
  have b := Nat.mul_le_mul_right c.width i.isLt
  rw [Nat.succ_mul,← c.extent] at b
  rw [address,Slice.render,write,if_pos (by omega),Nat.add_sub_cancel_left,Slice.answer]
  unfold width bytes
  rw [← Nat.mul_assoc,x.mode.slide,Nat.mul_assoc]

theorem changed (a : Fin q → Fin c.labels) (i : Fin q) :
    c.Changed (c.seed a) (x.render (c.seed a) x.n) i := by
  have h : x.mode.src < c.width :=
    Nat.lt_of_lt_of_le x.mode.ratio (Nat.le_mul_of_pos_left _ c.positive)
  have b := Nat.mul_le_mul_right c.width i.isLt
  rw [Nat.succ_mul,← c.extent] at b
  have disjoint := x.separate
  have old : c.seed a (c.address i x.mode.src) = 85 := by
    rw [seed,address,write,if_neg (by omega)]
  refine ⟨_,h,?_⟩
  rw [c.result _ i h,old,Mode.extend]
  simp only [Nat.mod_eq_of_lt x.mode.ratio,if_neg (Nat.lt_irrefl x.mode.src)]
  split <;> decide

theorem original (a : Fin q → Fin c.labels) (i : Fin q) (j : Fin c.bytes) :
    c.seed a (x.p+(i.val*c.bytes+j.val)) = c.code.read (a i) j := by
  have b := Nat.mul_le_mul_right c.bytes i.isLt
  rw [Nat.succ_mul] at b
  have bound : x.n*x.mode.src = q*c.bytes := by rw [c.exactSize,Nat.mul_assoc];rfl
  have sector : (i.val*c.bytes+j.val)/c.bytes = i.val := by
    rw [Nat.mul_comm,Nat.mul_add_div c.nonempty,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  rw [seed,write,if_pos (by omega),Nat.add_sub_cancel_left,spool,dif_pos (by omega)]
  refine congr (congrArg (fun (z : Fin q) => c.code.read (a z)) (Fin.ext ?_)) ?_
  · exact sector
  exact Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])

theorem recover (a : Fin q → Fin c.labels) (i : Fin q) :
    c.extract (x.render (c.seed a) x.n) i = a i := by
  refine Eq.trans (b:=c.code.rank (c.code.read (a i))) ?_ (c.code.right _)
  apply congrArg c.code.rank
  funext j
  have h : j.val/x.mode.src < c.elements := (Nat.div_lt_iff_lt_mul x.mode.s).mpr j.isLt
  have box := Nat.mul_le_mul_right x.mode.dst h
  rw [Nat.succ_mul,← show c.width = c.elements*x.mode.dst from rfl] at box
  have less := Nat.mod_lt j.val x.mode.s
  have := x.mode.ratio
  rw [c.result _ i (by omega),Mode.extend,Nat.mul_comm (j.val/x.mode.src) x.mode.dst,
    Nat.mul_add_div x.mode.t,Nat.mul_add_mod,Nat.div_eq_of_lt (show j.val%x.mode.src <
      x.mode.dst by omega),Nat.mod_eq_of_lt (show j.val%x.mode.src < x.mode.dst by omega),
    Nat.add_zero,if_pos less,Nat.mul_comm _ x.mode.src,Nat.div_add_mod]
  exact c.original a i j

end Columns
end Accelerando.Widen
