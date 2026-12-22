import Accelerando.Results.Utf8.Mosaic.Drift

namespace Accelerando.Utf8.Mosaic.Budget
open Joint X86 X86.SysV X86.Vex

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e : Slice.Entry} {c : Budget} {a p n count : Nat} {ys tr : List Event}

def Sweep (c : Budget) :=
  Chain c c.guard (Mask c.wide (span 0)) (2*clearCost c.wide) 5

private theorem settle (ok : c.Covered e.data) (h : c.Sweep a p count tr)
    (inlet : c.active a) (length : p = a+512*count) (small : count ≤ 3)
    {d : Nat} (saved : 13 ≤ count*5+d) : c.Segment tr (c.guard a) (c.guard p+d) := by
  apply Chain.spend h (by omega) (guardCycle _) (by unfold guard; omega)
  · have := ok.live a inlet
    unfold guard clearCost
    cases c.wide <;> simp <;> omega
  split <;> omega

private theorem finalBlock (law : LaneLaw) (legal : Legal e)
    (walk : Guard.March e program Mosaic.base p 512 tr) :
    Sheet p (p+512) tr 180 := by
  cases walk with
  | done => exact (endGuard _).extend (by omega) (by omega) (by decide)
  | onward more => omega
  | land _ _ pos ran =>
    rw [(received law legal pos ran).2 (by decide) (by decide)]
    exact ((hitGuard _).extend (a:=p) (b:=p+512) (j:=29)
      (by omega) (by omega) (Nat.le_refl _)).append (shortBill _ _ (by decide) (by decide))

theorem coveredGuard (ok : c.Covered e.data) (law : LaneLaw) (legal : Legal e)
    (walk : Guard.March e program Mosaic.base p n tr)
    (origin : c.base ≤ p) (offset : (p-c.base)%512 = 0) (stop : p+n = c.last)
    (h : c.Sweep a p count ys) (inlet : c.active a)
    (length : p = a+512*count) (small : count < 3) :
    c.Segment (ys++tr) (c.guard a) c.endAt := by
  induction walk generalizing a count ys with
  | @done p =>
    have act : c.active p := ⟨origin,by omega⟩
    exact (settle ok h inlet length (by omega) (d:=14) (by omega)).append
      (ok.finish act (endGuard p) (by omega) (by omega)
        (by unfold guard; omega) (by unfold guard; omega))
  | @onward p n rest more walk ih =>
    by_cases long : 1024 ≤ n
    · have aligned := ok.fit.shift (y:=p) (by omega)
      have next := Chain.step h (by omega) (by omega : p ≤ p+512) (spanScope p)
        (spanBill aligned) (ok.sweep p origin (by omega))
      have advance : Guard.skip n = 512 := Nat.min_eq_left (by omega)
      rw [advance] at ih
      rw [Guard.motion,if_pos long,List.append_nil,← List.append_assoc]
      by_cases full : count+1 = 3
      · have buy := settle ok next inlet (by omega) (by omega) (d:=0) (by omega)
        exact buy.append (ih (by omega) (by omega) (by omega) (a:=p+512) (ys:=[]) (count:=0)
          Chain.nil ⟨by omega,by omega⟩ (by omega) (by decide))
      exact ih (by omega) (by omega) (by omega) next inlet (by omega) (by omega)
    have step : Guard.skip n = n-512 := Nat.min_eq_right (by omega)
    rw [step,show n-(n-512) = 512 by omega] at walk
    have last := finalBlock law legal walk
    have page : Sheet p (p+n) (bend p ++ rest) 209 :=
      ((turnGuard p).extend (by omega) (by omega) (Nat.le_refl _)).append
        (last.extend (by omega) (by omega) (Nat.le_refl _))
    rw [Guard.motion,if_neg long,← List.append_assoc (Guard.blockTo ..)]
    exact (settle ok h inlet length (by omega) (d:=14) (by omega)).append
      (ok.finish (a:=p) ⟨origin,by omega⟩ page (by omega) (by omega)
        (by unfold guard; omega) (by unfold guard; omega))
  | @land p n s t tail big _ pos ran =>
    have act : c.active p := ⟨origin,by omega⟩
    have beginAt := settle ok h inlet length (by omega) (d:=14) (by omega)
    have gap := ok.buy act (hitGuard p) (by omega) (by omega)
      (start:=c.guard p+14) (b:=c.due p+45) (by unfold guard;omega)
      (by unfold guard;omega) (by unfold guard;omega)
    have path := received law legal pos ran
    refine beginAt.append (gap.append ?_)
    by_cases large : 704 ≤ n
    · exact coveredLong ok (path.1 large) origin stop offset large
    rw [path.2 (by omega) (by omega)]
    exact ok.finish act (shortBill p n big (by omega)) (by omega) (by omega) (by omega) (by omega)

theorem scheduled (proof : mismatch.Closed) (legal : Legal e) (ok : c.Covered e.data)
    (start : Slice.base e = c.base) (stop : Slice.base e+Slice.size e = c.last)
    (big : 512 ≤ Slice.size e) {t} (ran : auto.returns e t tr) :
    c.Segment tr (c.due c.base) c.endAt := by
  obtain ⟨_,rfl,walk⟩ := (traced proof).2 legal ran big
  have act : c.active c.base := ⟨Nat.le_refl _,by omega⟩
  have first := ok.buy act (Sheet.code (lo:=c.base) (hi:=c.base) Price.entryPaid)
    (by omega) (by omega) (start:=c.due c.base) (Nat.le_refl _) (by omega)
    (b:=c.guard (Slice.base e)) (by rw [start];exact Nat.le_refl _)
  exact first.append (coveredGuard ok (laneOfUnsat proof) legal walk (by omega) (by omega)
    stop (a:=Slice.base e) (ys:=[]) (count:=0) Chain.nil
    ⟨by omega,by omega⟩ (by omega) (by decide))

end Accelerando.Utf8.Mosaic.Budget
