import Accelerando.ISA.AArch64.Panel

namespace Accelerando.AArch64.Block
open Panel

private theorem prepend (a b c d : Nat) (xs : List Nat) {tail : Groups}
    (ne : xs ≠ []) (h : instructions xs = some tail) :
    instructions (a::b::c::d::xs) =
      (instructions (a::b::c::d::AAPCS64.ret)).map (· ++ tail) := by
  rw [instructions,instructions,h,show instructions AAPCS64.ret = some [] from rfl]
  · simp only [guard,bind_pure_comp]
    split
    · simp only [pure_bind]
      split
      · rfl
      split
      · rfl
      cases decode (a + 256 * (b + 256 * (c + 256 * d))) <;> rfl
    rfl
  all_goals simp [ne,AAPCS64.ret]

/-- A segment checked against RET can be used before any nonempty
    decoded suffix. RET itself is not an interior instruction. -/
theorem concatenate {chunk suffix : List Nat} {first last : Groups}
    (whole : chunk.length % 4 = 0)
    (left : instructions (chunk ++ AAPCS64.ret) = some first)
    (right : instructions suffix = some last) :
    instructions (chunk ++ suffix) = some (first ++ last) := by
  match chunk with
  | [] =>
    change some [] = some first at left
    cases left
    exact right
  | a::b::c::d::xs =>
    have aligned : xs.length%4 = 0 := by simp at whole; omega
    have more : xs ++ AAPCS64.ret ≠ [] := by simp [AAPCS64.ret]
    have endNe : suffix ≠ [] := by rintro rfl; contradiction
    have ne : xs ++ suffix ≠ [] := by simp [endNe]
    have parses : ∃ code, instructions (xs ++ AAPCS64.ret) = some code := by
      cases e : instructions (xs ++ AAPCS64.ret)
      · simp only [List.cons_append] at left
        rw [instructions] at left
        · simp [e,guard] at left
        all_goals simp [more]
      exact ⟨_,rfl⟩
    obtain ⟨code,h⟩ := parses
    have rest := concatenate aligned h right
    simp only [List.cons_append] at left ⊢
    rw [prepend a b c d _ more h] at left
    rw [prepend a b c d _ ne rest]
    cases e : instructions (a::b::c::d::AAPCS64.ret) <;>
      simp [e] at left ⊢
    rw [← left,List.append_assoc]
  | [_] | [_,_] | [_,_,_] => simp at whole
termination_by chunk.length

end Accelerando.AArch64.Block
