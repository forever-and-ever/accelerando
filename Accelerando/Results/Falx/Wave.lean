import Accelerando.Results.Falx.Knife

namespace Accelerando.Falx
open Widen (Slice load)
open AArch64 (Memory)
open AArch64.Scalable
open AArch64.Extend (State)
open AArch64.Stencil (File)

variable (x : Slice) (l : Length)

abbrev bank := cpu l x.region
abbrev lanes := l.count x.mode.b

/-- The count and the predicate survive the entire row. -/
structure Pointers (n step i : Nat) (s : State) : Prop where
  source : s.reg.num 0 = x.input i
  dest : s.reg.num 2 = x.output i
  count : s.reg.num 1 = n
  stride : s.reg.num 3 = step
  full : s.reg.active 0 = some (lanes x l)
  aligned : x.output i % 16 = 0

structure At (old : Memory) (n step i : Nat) (s : State) : Prop extends
    Pointers x l n step i s where
  wrote : s.mem = x.render old i

def value (old : Memory) (i j : Nat) :=
  load x.mode (x.render old i) (x.input (i+j*lanes x l)) (lanes x l)

structure Read (old : Memory) (n step i j : Nat) (s : State) : Prop extends
    At x l old n step i s where
  filled : ∀ z < j, s.reg.v z = value x l old i z

structure Write (old : Memory) (n step i j : Nat) (s : State) : Prop extends
    Pointers x l n step i s where
  filled : ∀ z, j ≤ z → z < 8 → s.reg.v z = value x l old i z
  wrote : s.mem = x.render old (i+j*lanes x l)

variable {n step i : Nat} {old : Memory}

private theorem room (live : i+span l x.mode ≤ x.n) {j : Nat} (inside : j < 8) :
    i+j*lanes x l+lanes x l ≤ x.n := by
  have := Nat.mul_le_mul_right (lanes x l) inside
  rw [Nat.succ_mul] at this
  change i+8*lanes x l ≤ x.n at live
  omega

theorem read (live : i+span l x.mode ≤ x.n) (j : Nat) (inRange : j ≤ 8) :
    (bank x l).Block (reads x.mode j) (At x l old n step i) (Read x l old n step i j) := by
  induction j with
  | zero => exact fun _ h => ⟨trivial,h,by simp⟩
  | succ j ih =>
    rw [reads,List.range_succ,List.map_append]
    apply (ih (by omega)).thenDo
    intro s h
    have addr : s.reg.num 0 + j*(lanes x l*x.mode.src) = x.input (i+j*lanes x l) := by
      rw [h.source,x.input_add,Nat.mul_assoc]
    refine ⟨⟨⟨h.full,?_⟩,trivial⟩,⟨⟨h.source,h.dest,h.count,h.stride,h.full,h.aligned⟩,h.wrote⟩,?_⟩
    · change x.region.read (s.reg.num 0+j*(lanes x l*x.mode.src)) (lanes x l*x.mode.src)
      rw [addr]
      refine ⟨Nat.le_add_right ..,?_⟩
      rw [← x.input_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (room x l live inRange)) _
    intro z hz
    change (if z = j then load _ s.mem (s.reg.num 0+j*(lanes x l*x.mode.src)) _ else s.reg.v z) = _
    split
    · subst z; rw [h.wrote,addr];rfl
    exact h.filled z (by omega)

theorem write (live : i+span l x.mode ≤ x.n) (j : Nat) (inRange : j ≤ 8) :
    (bank x l).Block (writes x.mode j) (Read x l old n step i 8) (Write x l old n step i j) := by
  induction j with
  | zero =>
    intro s h
    exact ⟨trivial,h.toPointers,fun z _ => h.filled z,by rw [Nat.zero_mul,Nat.add_zero]; exact h.wrote⟩
  | succ j ih =>
    rw [writes,List.range_succ,List.map_append]
    apply (ih (by omega)).thenDo
    intro s h
    have addr : s.reg.num 2 + j*l.size = x.output (i+j*lanes x l) := by
      rw [h.dest,x.output_add,Nat.mul_assoc,lanes,l.fills]
    have extent := room x l live inRange
    refine ⟨⟨⟨h.full,?_,?_,?_⟩,trivial⟩,
      ⟨h.source,h.dest,h.count,h.stride,h.full,h.aligned⟩,fun z hz => h.filled z (by omega),?_⟩
    · have := h.aligned
      simp only [h.dest,Length.size,← Nat.mul_assoc]
      omega
    · rw [addr];exact Nat.le_add_right ..
    · rw [addr,← l.fills x.mode,← x.output_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ extent) _
    change AArch64.write s.mem (s.reg.num 2+j*l.size) l.size (s.reg.v j) = _
    rw [addr,h.wrote,h.filled j (Nat.le_refl _) inRange,value,← l.fills x.mode,Nat.succ_mul,
      ← Nat.add_assoc]
    exact x.put old (by omega) extent

theorem advanceRow (live : i+span l x.mode ≤ x.n) :
    (bank x l).Block [.addvl 0 (advance x.mode),.addvl 2 8] (Write x l old n step i 8)
      (At x l old n step (i+span l x.mode)) := by
  intro s h
  have next : x.output (i+span l x.mode) = x.output i + 8*l.size := by
    rw [x.output_add,span,Nat.mul_assoc,l.fills]
  refine ⟨⟨trivial,trivial,trivial⟩,⟨?_,?_,h.count,h.stride,h.full,?_⟩,h.wrote⟩
  · change (BitVec.ofNat 64 (s.reg.num 0+advance x.mode*l.size)).toNat = _
    rw [BitVec.toNat_ofNat,h.source,← increment,← x.input_add,Nat.mod_eq_of_lt (x.bounds live).1]
  · change (BitVec.ofNat 64 (s.reg.num 2+8*l.size)).toNat = _
    rw [BitVec.toNat_ofNat,h.dest,← next,Nat.mod_eq_of_lt (x.bounds live).2]
  rw [next,Length.size]
  have := h.aligned;omega

theorem unroll (g : Nat) (live : i+g*span l x.mode ≤ x.n) :
    (bank x l).Block (sweep x.mode g) (At x l old n step i)
      (At x l old n step (i+g*span l x.mode)) := by
  induction g generalizing i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact fun _ h => ⟨trivial,h⟩
  | succ g ih =>
    rw [Nat.succ_mul,Nat.add_comm (g*span l x.mode),← Nat.add_assoc] at live ⊢
    have h : i+span l x.mode ≤ x.n := by omega
    rw [sweep,List.replicate_succ,List.flatten_cons]
    exact (((read x l h 8 (by decide)).thenDo (write x l h 8 (by decide))).thenDo
      (advanceRow x l h)).thenDo (ih live)

end Accelerando.Falx
