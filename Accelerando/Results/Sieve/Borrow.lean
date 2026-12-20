import Accelerando.Results.Sieve.Function

namespace Accelerando.Sieve
open AArch64.Tile (Entry)
open V3.Conveyor AArch64.Stencil

theorem threshold (p n : Nat) (admit : 2816 ≤ n) : 176 ≤ count p n := by
  unfold count
  omega

theorem oneByte {b : UInt8} (h : b.toNat < 128) :
    (Char.ofNat b.toNat).utf8Size = 1 ∧ (Char.ofNat b.toNat).toUInt8 = b := by
  have cases : ∀ i : Fin 128,
      (Char.ofNat i.val).utf8Size = 1 ∧ (Char.ofNat i.val).toUInt8 = UInt8.ofNat i.val := by
    decide +kernel
  simpa using cases ⟨_,h⟩

private theorem pushAll (xs : List UInt8)
    (small : ∀ x ∈ xs, x.toNat < 128) :
    (ByteArray.mk xs.reverse.toArray).IsValidUTF8 := by
  induction xs with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons x xs ih =>
    rw [List.forall_mem_cons] at small
    have eq : (x::xs).reverse.toArray = xs.reverse.toArray.push x := by
      apply Array.ext'
      simp
    rw [eq]
    obtain ⟨size,same⟩ := oneByte small.1
    have ok := (ih small.2).push size
    rw [same] at ok
    exact ok

theorem accepted (b : ByteArray) (small : ∀ i, ∀ hi : i < b.size, b[i].toNat < 128) :
    b.validateUTF8 = true := by
  rw [ByteArray.validateUTF8_eq_true_iff]
  have white : ∀ x ∈ b.data.toList.reverse, x.toNat < 128 := by
    intro x hx
    have mem : x ∈ b.data := by simpa using hx
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp mem
    exact small i h
  simpa using pushAll _ white

/-- The precise premise of the adapter's unchecked borrow. Connect
    bytes by content; no alignment, NUL or padding convention. -/
theorem borrow {q : Slice} {s t : Entry} {ops : List (Op Reg)}
    (legal : (contract q).pre s) (ran : (function program).returns s t ops)
    (yes : value t = 1) {b : ByteArray} (size : b.size = q.n)
    (same : ∀ i, ∀ h : i < b.size, b[i].toBitVec = s.data (q.p+i)) :
    b.validateUTF8 = true := by
  have h := ((correct q).result legal ran).2.2
  have clean := (good_iff _ _ _).mp (Bool.toNat_eq_one.mp (h.symm.trans yes))
  apply accepted
  intro i hi
  rw [← UInt8.toNat_toBitVec,same i hi]
  exact clean i (by omega)

end Accelerando.Sieve
