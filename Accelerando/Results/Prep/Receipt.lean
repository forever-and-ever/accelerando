import Accelerando.Results.Prep.Collision
import Accelerando.Results.Prep.Form

namespace Accelerando.Prep
open Joint AArch64.Shove V3.Conveyor V3.Kiln
open Pipeline (bare die fuel)

/-- The same body, ABI and legal inputs under both clocks. The cast
    theorem allows arbitrary paid writes. The kiln theorem additionally
    requires read accounting, payload inventory and pooled issue fees. -/
structure Receipt (t : Tract) (code : List Nat) : Prop where
  cast : Certificate t 0 code
  program : Uniform ((decoder t.rights).routine Form.stamp (kernel 2 0).image code)
    (contract t) bare
  priced : Forge.Accounts t ((decoder t.rights).routine Form.stamp (kernel 2 0).image code)
  kiln : Slope (die.FiredRun supply (bill nominal bare) fuel)
      (fun n d => Nonempty (Offer supply fuel 2304 n d)) 2304 8 81 8
  projected : ∀ {K : Type} [DecidableEq K] {xs : List (Forge.Bid K)} {d : Nat},
    Batch supply Forge.Bid.jobs Forge.Bid.plan xs d →
    Metered fuel (Forge.Bid.fees nominal) Forge.Bid.plan xs →
    Nonempty (Offer supply fuel 2304 xs.length d)

theorem accounted (t : Tract) {m : Nat} (small : m < 256) :
    Forge.Accounts t ((decoder t.rights).routine Form.stamp (kernel 2 m).image
      (bytes (kernel 2 m).image)) := by
  obtain ⟨r,v,w,_⟩ := Form.census m
  exact Forge.admitted (Nat.le_of_eq r.symm) (Nat.le_of_eq v.symm) (Nat.le_of_eq w.symm)
    (correct small t Form.stamp)

theorem certifyBoth (t : Tract) : Receipt t prep64 :=
  ⟨optimal t,Form.witness t,linked ▸ accounted t (by decide : 0 < 256),Pipeline.nominalRate,
   Forge.rivals nominal fuel⟩

/-- Neither the dynamic tie-break nor any choice of prices in the
    tariff can distinguish these two implementations by totals. -/
theorem sameBill (p : Price) :
    (bill p (Form.stamp fast.trace)).sum = (bill p (Form.stamp slow.trace)).sum := by
  unfold fast slow
  rw [Form.receipt,Form.receipt,show Form.severed 0x55 = Form.severed 0xc6 by decide]

end Accelerando.Prep
