import Accelerando.Models.V3.Triad
import Accelerando.Models.V3.Dispatch
import Accelerando.Models.V3.Shares

namespace Accelerando.V3.Triple
open Joint

def engine : Model Scalar.Trace V3.Unit := {Scalar.physical with supply := Anvil.supply 3}

def policy := Arbiter.audited engine Relay.source Scalar.permits

def reaches := Arbiter.reaches engine Relay.source Scalar.permits

theorem timed (x d) : reaches x d ↔ policy.meets x d :=
  Arbiter.reaches_iff _ _ _ _ _

theorem booking {tr : Scalar.Trace} {d : Nat}
    (h : policy.meets tr d) :
    ∃ b, (backend .ports).Run tr.path b d ∧ Anvil.Quota b 3 ∧ Relay.Delivered b := by
  obtain ⟨p,ran,ok,_,within⟩ := h
  have legal : Legal Scalar.physical.supply .single (Scalar.physical.lower tr) p := by
    refine ⟨ok.valid,ok.covers,fun u time => Nat.le_trans (ok.resources _ _) ?_⟩
    change Anvil.supply 3 u time ≤ rate .ports u
    unfold Anvil.supply
    split
    · next eq => subst u; decide
    exact Nat.le_refl _
  refine ⟨_,Scalar.underlying legal within,(fun tick => ?_),Relay.pipeline ran⟩
  exact Nat.le_trans (erase_load .single p tr.path.length _ tick) (ok.resources _ _)

end Accelerando.V3.Triple
