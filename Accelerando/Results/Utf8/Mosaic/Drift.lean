import Accelerando.Results.Utf8.Mosaic.Ration

namespace Accelerando.Utf8.Mosaic
open Joint X86 X86.Vex

set_option maxRecDepth 8192

theorem Fit.shift {w x y} (h : Fit w x) (same : y%32 = x%32) : Fit w y :=
  h.imp_left (same.trans ·)

namespace Budget
variable {c : Budget} {v : Stream} {a p k n b count : Nat} {tr ys : List Event}

def Flow (c : Budget) :=
  Chain c c.probe (Mask c.wide (pass 64)) (clearCost c.wide) 2

private theorem flush (ok : c.Covered v) (h : c.Flow a b count tr)
    (inlet : c.active a) (length : b = a+256*count) (small : count ≤ 7)
    {d : Nat} (saved : 14 ≤ count*2+d) : c.Segment tr (c.probe a) (c.probe b+d) := by
  apply Chain.spend h (by omega) (probeCycle _) (by unfold probe; omega)
  · have := ok.live a inlet
    unfold probe clearCost
    cases c.wide <;> simp <;> omega
  split <;> omega

private theorem high {b k : Nat} (h : bright (fun i => v (b+i)) k) : bright v (b+k) := by
  obtain ⟨i,lo,hi,m⟩ := h
  exact ⟨b+i,by omega,by omega,m⟩

theorem coveredRoute (ok : c.Covered v) (log : Route p n (fun i => v (p+i)) k tr)
    (endAt : p+n = c.last) (fit : Fit c.wide (p+k)) (onGrid : c.grid (p+k))
    (start : 320 ≤ k)
    (h : c.Flow a (p+k) count ys) (inlet : c.active a)
    (length : p+k = a+256*count) (small : count < 7) :
    c.Segment (ys++tr) (c.probe a) c.endAt := by
  induction log generalizing a count ys with
  | @tail k room last =>
    have act : c.active (p+k) := ⟨by have := inlet.1;omega,by omega⟩
    exact (flush ok h inlet length (by omega) (d:=14) (by omega)).append
      (ok.finish act (homeBill p n k (by omega) room last) (by omega) (by omega)
        (by unfold probe;omega) (by unfold probe;omega))
  | @clear k rest room _ ih =>
    have eligible : c.test (p+k) := ⟨onGrid,by omega⟩
    have next := Chain.step h (by omega) (by omega : p+k ≤ p+k+256) (passScope _)
       (passBill fit) (ok.clean _ eligible)
    rw [Nat.add_assoc p k] at next
    have aligned : Fit c.wide (p+(k+256)) := fit.shift (by omega)
    have further : c.grid (p+(k+256)) := by unfold grid at *; omega
    rw [← List.append_assoc]
    by_cases full : count+1 = 7
    · have paid := flush ok next inlet (by omega) (by omega) (d:=0) (by omega)
      exact paid.append (ih aligned further (by omega) (a:=p+(k+256)) (ys:=[]) (count:=0)
        Chain.nil ⟨by have := inlet.1;omega,by omega⟩ (by omega) (by decide))
    exact ih aligned further (by omega) next inlet (by omega) (by omega)
  | @dirty k near rest room shine _ ih =>
    have more : extra near = 0 ∨ extra near = 128 := by cases near <;> decide
    have act : c.active (p+k) := ⟨by have := inlet.1;omega,by omega⟩
    have paid := ok.dirty _ near ⟨onGrid,by omega⟩
      (by rw [Nat.add_assoc]; exact high shine)
    rw [Nat.add_assoc p k,Nat.add_assoc p] at paid
    have step := ok.buy act ((chargePatch (p+k) near).append (.code Price.testPaid))
      (by omega) (by omega) (start:=c.probe (p+k)+14)
      (by unfold probe;omega) (by unfold probe;omega) (by omega : _ ≤ c.probe (p+(k+extra near+256)))
    have aligned : Fit c.wide (p+(k+extra near+256)) := fit.shift (by omega)
    have further : c.grid (p+(k+extra near+256)) := by unfold grid at *;omega
    exact (flush ok h inlet length (by omega) (d:=14) (by omega)).append
      (step.append (ih aligned further (by omega) (a:=p+(k+extra near+256)) (ys:=[]) (count:=0)
        Chain.nil ⟨by have := inlet.1;omega,by omega⟩ (by omega) (by decide)))
  | @failed k near room _ =>
    have act : c.active (p+k) := ⟨by have := inlet.1;omega,by omega⟩
    exact (flush ok h inlet length (by omega) (d:=14) (by omega)).append
      (ok.finish act ((chargePatch (p+k) near).append (.code Price.badPaid))
        (by omega) (by omega) (by unfold probe;omega) (by unfold probe;omega))

theorem coveredLong (ok : c.Covered v) (path : Journey p n (fun i => v (p+i)) tr)
    (origin : c.base ≤ p) (endAt : p+n = c.last) (offset : (p-c.base)%512 = 0)
    (big : 704 ≤ n) : c.Segment tr (c.due p+45) c.endAt := by
  have act : c.active p := ⟨origin,by omega⟩
  rcases path with ⟨tail,rfl,route⟩|rfl
  · have later := ok.later (by omega : p ≤ p+320)
    have head := ok.buy act ((leading p).append (.code Price.testPaid))
      (by omega) (by omega) (start:=c.due p+45) (by omega) (by omega)
      (b:=c.probe (p+320)) (by unfold probe; omega)
    have fit := ok.fit
    exact head.append (coveredRoute ok route endAt (fit.shift (by omega))
      (by unfold grid;omega) (by decide) (ys:=[]) (count:=0) (a:=p+320)
      Chain.nil ⟨by omega,by omega⟩ (by omega) (by decide))
  exact ok.finish act ((leading p).append (.code Price.badPaid))
    (by omega) (by omega) (by omega) (by omega)

end Budget
end Accelerando.Utf8.Mosaic
