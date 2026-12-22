import Accelerando.ISA.Cursor

namespace Accelerando.ISA

namespace Layout
variable {J : Type} (width : Nat → Nat) (emit : Nat → List J)

/-- The prefix sums precede emission, so forward references are legal. -/
def mark : Nat → Nat
  | 0 => 0
  | i+1 => mark i + width i

def paste (n : Nat) := (List.range n).flatMap emit

theorem append (n : Nat) : paste emit (n+1) = paste emit n ++ emit n := by
  simp [paste,List.range_succ]

theorem size (n : Nat) (exactly : ∀ i < n, (emit i).length = width i) :
    (paste emit n).length = mark width n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [append,List.length_append,mark,exactly _ (Nat.lt_succ_self _)]
    rw [ih (fun i hi => exactly i (by omega))]

theorem span (m n : Nat) (ord : m ≤ n) (k : Nat) (bounds : ∀ i, 1 ≤ width i ∧ width i ≤ k) :
    mark width m + (n-m) ≤ mark width n ∧ mark width n ≤ mark width m + k*(n-m) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    by_cases h : m = n+1
    · simp [h]
    have := bounds n
    have le := ih (by omega)
    rw [show mark width (n+1) = mark width n + width n by rfl,
      show n+1-m=n-m+1 by omega,Nat.mul_succ]
    omega

theorem here {n pc : Nat} (within : pc < n)
    (exactly : ∀ i < n, (emit i).length = width i) (j : Nat) (part : j < (emit pc).length) :
    (paste emit n)[mark width pc + j]? = (emit pc)[j]? := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    have fewer : ∀ i < n, (emit i).length = width i := fun i hi => exactly i (by omega)
    rw [append]
    by_cases p : pc = n
    · subst pc
      rw [List.getElem?_append_right (by rw [size width _ _ fewer]; omega),
        size width _ _ fewer,Nat.add_sub_cancel_left]
    have small := ih (by omega) fewer
    have hit := List.getElem?_eq_getElem part
    have lim := List.getElem?_eq_some_iff.mp (small.trans hit)
    rw [List.getElem?_append_left (by exact lim.choose)]
    exact small

end Layout

namespace Cursor
variable {S I J E : Type} {a : Cursor I S} {b : Cursor J S}
  {xs : List I} {ys : List J} {pc endPc : Nat} {s t : S} {ops : List I}
  {loc : Nat → Nat} {before : I → List E} {after : J → List E}

/-- Simulate at each address, not just through concatenated straight-line
    bodies. Preserve a specified observation of the executed instructions. -/
structure Rewrite (a : Cursor I S) (b : Cursor J S) (xs : List I) (ys : List J)
    (loc : Nat → Nat) (before : I → List E) (after : J → List E) : Prop where
  origin : loc 0 = 0
  last : ∀ pc, xs[pc]? = some a.ret → ys[loc pc]? = some b.ret
  charged : after b.ret = before a.ret
  simulate : ∀ pc i, xs[pc]? = some i → i ≠ a.ret → ∀ s, a.permits s i →
    ∃ z, b.Path ys (loc pc) s z (loc (a.next s pc i)) (a.step s i) ∧
      z.flatMap after = before i ∧ 1 ≤ z.length

variable (edit : Rewrite a b xs ys loc before after)
include edit

theorem Rewrite.walk (h : a.Path xs pc s ops endPc t) :
    ∃ z, b.Path ys (loc pc) s z (loc endPc) t ∧
      z.flatMap after = ops.flatMap before ∧ ops.length ≤ z.length := by
  induction h with
  | nil => exact ⟨[],.nil ..,rfl,Nat.le_refl _⟩
  | cons atPc live ok tail ih =>
    obtain ⟨left,first,u,p⟩ := edit.simulate _ _ atPc live _ ok
    obtain ⟨right,rest,v,q⟩ := ih
    refine ⟨_,first.thenDo rest,?_,?_⟩
    · rw [List.flatMap_append,List.flatMap_cons,u,v]
    rw [List.length_append,List.length_cons]
    omega

theorem Rewrite.replay (h : a.Runs xs s ops t) :
    ∃ z, b.Runs ys s z t ∧ z.flatMap after = ops.flatMap before ∧ ops.length ≤ z.length := by
  obtain ⟨_,_,path,stop,rfl⟩ := h
  obtain ⟨body,p,charge,length⟩ := edit.walk path
  rw [edit.origin] at p
  refine ⟨body++[b.ret],⟨_,_,p,edit.last _ stop,rfl⟩,?_,?_⟩
  · simp only [List.flatMap_append,charge,List.flatMap_cons,edit.charged,List.flatMap_nil]
  simpa using length

end Cursor
end Accelerando.ISA
