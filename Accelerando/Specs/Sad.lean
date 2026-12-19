import Accelerando.Bounds.Sector
import Accelerando.Bounds.Basis

namespace Accelerando.Sad

/-- Public caller memory only. No private stack or other callee-owned storage. -/
abbrev Memory := Nat → BitVec 8

structure Plane where
  base : Nat
  stride : Int

abbrev Lane := Fin 16

def Plane.start (p : Plane) (y : Lane) := (p.base : Int) + y.val * p.stride

def Plane.valid (p : Plane) :=
  ∀ y, 0 ≤ p.start y ∧ p.start y + 16 ≤ 2^64

def Plane.addr (p : Plane) (y x : Lane) := (p.start y).toNat + x.val

def total (f : Lane → Nat) := ((List.finRange 16).map f).sum

private theorem each {l : List Nat} {n : Nat} (mem : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons _ _ ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    have := ih tail
    omega

theorem total.ge (f : Lane → Nat) (i : Lane) : f i ≤ total f :=
  each (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem total.le (f : Lane → Nat) (cap : Nat) (h : ∀ i, f i ≤ cap) :
    total f ≤ 16 * cap := by
  suffices ∀ l : List Lane, (l.map f).sum ≤ l.length * cap by
    simpa only [total, List.length_finRange] using this (List.finRange 16)
  intro l
  induction l with
  | nil => simp
  | cons i _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h i
    omega

def gap (a b : BitVec 8) := (a.toNat - b.toNat) + (b.toNat - a.toNat)

def score (a b : Plane) (m : Memory) :=
  total fun y => total fun x => gap (m (a.addr y x)) (m (b.addr y x))

theorem gap_le (a b : BitVec 8) : gap a b ≤ 255 := by
  have := a.isLt
  have := b.isLt
  unfold gap; omega

theorem fits (a b : Plane) (m : Memory) : score a b m ≤ 65280 := by
  apply total.le _ (16*255)
  intro y
  apply total.le _ 255
  intro x
  exact gap_le _ _

theorem pixel_le (a b : Plane) (m : Memory) (y x : Lane) :
    gap (m (a.addr y x)) (m (b.addr y x)) ≤ score a b m :=
  Nat.le_trans (total.ge (fun i => gap (m (a.addr y i)) (m (b.addr y i))) x)
    (total.ge (fun j => total fun i => gap (m (a.addr j i)) (m (b.addr j i))) y)

/-- Both blocks start one byte into an aligned sector. Rows use disjoint
    pairs of sectors, with a single sample in the second one. -/
def left : Plane := ⟨4097,32⟩
def right : Plane := ⟨4609,32⟩

private theorem locations (y x : Lane) :
    left.addr y x = 4097 + y.val * 32 + x.val ∧
    right.addr y x = 4609 + y.val * 32 + x.val := by
  simp [Plane.addr, Plane.start, left, right]
  omega

private theorem reaches {k : Nat} (hk : k ∈ List.range' 256 64) :
    ∃ y x : Lane, left.addr y x / 16 = k ∨ right.addr y x / 16 = k := by
  simp only [List.mem_range', Nat.one_mul] at hk
  obtain ⟨i,hi,rfl⟩ := hk
  refine ⟨⟨i / 2 % 16,by omega⟩,⟨15 * (i%2),by omega⟩,?_⟩
  rw [(locations _ _).1, (locations _ _).2]
  dsimp; omega

private theorem stable (y x : Lane) :
    left.addr y x / 16 ∈ List.range' 256 64 ∧ right.addr y x / 16 ∈ List.range' 256 64 := by
  rw [(locations _ _).1, (locations _ _).2]
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · exact ⟨(4097 + y.val * 32 + x.val) / 16 - 256,by omega,by omega⟩
  · exact ⟨(4609 + y.val * 32 + x.val) / 16 - 256,by omega,by omega⟩

private theorem zero : score left right (fun _ => 0) = 0 := by decide +kernel

def basis : Basis (sector 16) (score left right) (fun _ => 0) where
  keys := List.range' 256 64
  distinct := List.nodup_range' 1 (by decide)
  essential := by
    intro k hk
    obtain ⟨y,x,h⟩ := reaches hk
    let a := left.addr y x
    let b := right.addr y x
    have ne : a ≠ b := by
      unfold a b; rw [(locations _ _).1,(locations _ _).2]; omega
    let addr := if a / 16 = k then a else b
    have key : addr / 16 = k := by unfold addr a b; split <;> omega
    let m := fun j => if j = addr then (1 : BitVec 8) else 0
    refine ⟨m,?_,?_⟩
    · intro t diff
      funext i
      have away : t * 16 + i.val ≠ addr := by omega
      simp [sector, m, away]
    · intro same
      have pos : 1 ≤ gap (m a) (m b) := by
        unfold m addr
        split <;> simp [Ne.symm ne, gap]
      have lower : 1 ≤ score left right m := Nat.le_trans pos
        (pixel_le left right m y x)
      rw [← same, zero] at lower
      exact Nat.not_succ_le_zero 0 lower
  sufficient := by
    intro m same
    have atByte (j : Nat) (h : j/16 ∈ List.range' 256 64) : 0 = m j := by
      have hit := congrFun (same (j/16) h) (⟨j%16,by omega⟩ : Lane)
      simpa only [sector, Nat.mul_comm (j/16), Nat.div_add_mod] using hit
    unfold score
    apply congrArg total
    funext y
    apply congrArg total
    funext x
    rw [← atByte _ (stable y x).1,← atByte _ (stable y x).2]

end Accelerando.Sad
