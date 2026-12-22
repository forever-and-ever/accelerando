import Accelerando.Results.Utf8.Mosaic.Wake

namespace Accelerando.Utf8.Mosaic
open Joint X86 X86.SysV X86.Vex Zen2 Zen2.Weir

set_option maxRecDepth 8192

variable {e : Slice.Entry} {p n k : Nat} {tr : List Event} {v : Stream}

theorem Route.reads (h : Route p n v k tr) (start : 320 ≤ k) :
    Scope p (p+n) tr := by
  induction h with
  | tail room last =>
    exact (homeBill _ _ _ (by omega) room last).hull.widen (by omega) (Nat.le_refl _)
  | @clear k _ enough _ ih =>
    exact ((passScope _).widen (by omega) (by omega)).join (ih (by omega))
  | @dirty k b _ enough _ _ ih =>
    have localRead := (chargePatch (p+k) b).hull
    exact ((localRead.widen (by omega) (by omega)).join (dry _)).join (ih (by omega))
  | @failed k b enough _ =>
    exact ((chargePatch (p+k) b).hull.widen (by omega) (by omega)).join (dry _)

theorem reached (log : PathShape p n v tr) (large : 512 ≤ n) :
    Scope p (p+n) tr := by
  by_cases hi : 704 ≤ n
  · have front := (leading p).hull.widen (Nat.le_refl _) (show p+320 ≤ p+n by omega)
    rcases log.1 hi with ⟨tail,rfl,rest⟩|rfl
    · exact (front.join (dry _)).join (rest.reads (by decide))
    exact front.join (dry _)
  rw [log.2 (by omega) (by omega)]
  exact (shortBill p n large (by omega)).hull

theorem envelope (proof : mismatch.Closed) (ok : Legal e) (large : 512 ≤ Slice.size e)
    {t} (ran : auto.returns e t tr) :
    Scope (Slice.base e) (Slice.base e+Slice.size e) tr := by
  obtain ⟨_,rfl,h⟩ := (traced proof).2 ok ran large
  apply (dry _).join
  suffices ∀ p n xs, Guard.March e program base p n xs → Scope p (p+n) xs from this _ _ _ h
  intro p n xs trek
  induction trek with
  | done => exact (endGuard _).hull
  | @onward p n more high _ ih =>
    have step : Guard.skip n ≤ n := by unfold Guard.skip; omega
    rw [Guard.motion]
    by_cases long : 1024 ≤ n
    · rw [if_pos long,List.append_nil]
      exact ((spanScope _).widen (by omega) (by omega)).join (ih.widen (by omega) (by omega))
    rw [if_neg long,← List.append_assoc (Guard.blockTo ..)]
    exact ((turnGuard _).hull.widen (by omega) (by omega)).join (ih.widen (by omega) (by omega))
  | land big _ r ran =>
    exact ((hitGuard _).hull.widen (by omega) (by omega)).join
      (reached (received (laneOfUnsat proof) ok r ran) big)

end Accelerando.Utf8.Mosaic
