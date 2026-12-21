import Accelerando.Results.Utf8.Dual.Demand
import Accelerando.Results.Utf8.Dual.Machine
import Accelerando.Results.Utf8.Cohort

namespace Accelerando.Utf8.Dual
open Joint Zen2.Weir X86.SysV

variable {p : Pool} {b r w : Nat → Nat} {n d : Nat}

theorem admit (s : p.Scale 8) (h : p.channels ≤ 40) (b q : Nat) (big : 512 ≤ q) :
    (route s h).Admitted supply q (tagged q b (direct (b*64) (q*64))) (sheet q) := by
  refine ⟨show 52 ≤ q by omega,placed _,actual _ big,?_,covered big,?_,?_⟩
  · refine ⟨fun _ valid => issued big valid,?_,fun _ valid => seen big valid⟩
    intro ks t mem k hit
    have paid := available big mem hit
    exact ⟨paid.1,Nat.le_trans (show 8+(k+p.channels)*8 ≤ 8+(k+40)*8 by omega) paid.2⟩
  · change ∀ t, _ → wall q t < q*8 ∨ q*8+24 ≤ wall q t
    intro t _; unfold wall; (repeat' split) <;> omega
  change ∀ t, _ → wall q t < 416 → wall q t < 24
  intro t _; unfold wall stretch; (repeat' split) <;> omega

def Large (b w : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → 512 ≤ w i ∧ ∃ e, Fresh.Layout (b i) (w i) e

def Actual (b w : Nat → Nat) (n : Nat) (tr : Fresh.Traces) :=
  ∀ i, i < n → ∃ e t, Fresh.Layout (b i) (w i) e ∧ validator.returns e t (tr i)

def lower (b w : Nat → Nat) (tr : Fresh.Traces) (i : Nat) := tagged (w i) (b i) (tr i)

theorem admitTrace (proof : mismatch.Closed) (s : p.Scale 8) (h : p.channels ≤ 40)
    (size : Large b w n) {tr : Fresh.Traces} (actual : Actual b w n tr) (i : Nat) (hi : i < n) :
    (route s h).Admitted supply (w i) (lower b w tr i) (sheet (w i)) := by
  obtain ⟨e,t,⟨ok,ptr,len⟩,ran⟩ := actual i hi
  have big := (size i hi).1
  have path := (machine proof).2 ok ran (by omega)
  rw [lower,path,ptr,len]
  exact admit s h _ _ big

end Accelerando.Utf8.Dual
