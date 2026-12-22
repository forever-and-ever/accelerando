import Accelerando.Results.Crucible.Optimal

namespace Accelerando.Crucible
open Joint V3.Conveyor

variable {K : Type} (p : Tariff)

def excess (r : Request) (ops : List (Stamped K)) :=
  let w := demand Stamped.writes ops
  let m := demand Stamped.mints ops
  let s := demand Stamped.single ops
  (w-r.slice.units)*(p.transfer-p.mint) + (w+m-2*r.slice.units)*p.mint + s*p.single

theorem identity (r : Request) {ops : List (Stamped K)} (ok : Eligible r ops) :
    (fees p ops).sum = r.cycles*p.peak + excess p r ops := by
  obtain ⟨_,_,h,f,z⟩ := ok
  have price := (invoice h f (legal r.slice) (rich r.fit.toPacked) z).excess p.favor
  rw [balance,Nat.add_comm (_*p.mint),price,excess,r.price,Nat.mul_comm 2 r.cycles,
    Nat.mul_assoc,Nat.add_comm p.transfer,Tariff.peak,Tariff.unit]
  omega

/-- The whole run, not each invocation, gets the burst allowance. -/
theorem rigidity {v : Refill p.peak} {rs : List Request} {d k : Nat}
    (q : Offer p v rs d) (tight : v.credit d ≤ demand Request.cycles rs*p.peak + k) :
    demand (fun y => excess p (q.view y) (q.commands y)) q.xs ≤ k + (p.peak-1) := by
  have spent := q.pay.credit (a:=0) q.run (fun _ _ _ _ => Nat.zero_le _)
  rw [v.zero,Nat.sub_zero] at spent
  have whole (ys : List q.Label) (le : ys.Sublist q.xs) :
      demand (fun y => (fees p (q.commands y)).sum) ys =
      demand Request.cycles (ys.map q.view) * p.peak +
      demand (fun y => excess p (q.view y) (q.commands y)) ys := by
    induction ys with
    | nil => simp [demand]
    | cons y ys ih =>
      specialize ih ((List.sublist_cons_self ..).trans le)
      have each := identity p _ (q.eligible y (le.subset List.mem_cons_self))
      simp only [demand,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      omega
  have w := whole q.xs (.refl _)
  rw [q.same] at w
  simp only [Function.comp_apply] at spent
  omega

theorem tie (r s : Request) (same : r.slice = s.slice) (more : s.g ≤ r.g) :
    (trace r.slice.mode r.g r.t).length ≤ (trace s.slice.mode s.g s.t).length := by
  have eq : r.t*r.g = s.t*s.g := by
    have e := r.fit.sectors
    rw [same,s.fit.sectors] at e
    omega
  have bound := Nat.mul_le_mul_left r.t more
  have trips := Nat.le_of_mul_le_mul_right (Nat.le_trans bound (Nat.le_of_eq eq)) s.fit.stepped
  rw [executed,executed,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,
      Nat.mul_comm r.g,Nat.mul_comm s.g]
  omega

end Accelerando.Crucible
