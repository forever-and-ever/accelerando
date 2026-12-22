import Accelerando.Schedule.Tariff
import Accelerando.Schedule.Scoreboard

namespace Accelerando.Joint

/-- Shadow prices of simultaneous reservations. Nonnegative, with
    no assumption that the corresponding ports are independent. -/
abbrev Shadow (R : Type) := List (R × Nat)

namespace Shadow
variable {R K X : Type} [DecidableEq R]

def quote (q : Shadow R) (a : R → Nat) := demand (fun v => a v.1 * v.2) q

def price (q : Shadow R) (r : Route R) := quote q (fun u => load r.uses u 0)

def rates (q : Shadow R) (p : Plan R) := p.map (fun s => price q s.route)

def menu (q : Shadow R) (op : Instruction K R) :=
  [price q op.front,price q op.execute]

theorem attach (q : Shadow R) (z : Scoreboard.Tile K R) :
    (Scoreboard.path z).flatMap (menu q) = rates q (Scoreboard.plan z) := by
  simp [rates,Scoreboard.path,Scoreboard.plan,List.map_flatMap,List.flatMap_map,
    Scoreboard.Beat.front,Scoreboard.Beat.back,menu]

omit [DecidableEq R] in
theorem add (q : Shadow R) (a b : R → Nat) :
    quote q (fun u => a u + b u) = quote q a + quote q b := by
  induction q with
  | nil => simp [quote,demand]
  | cons x q ih =>
    simp only [quote,demand,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    omega

theorem charge (q : Shadow R) (p : Plan R) (t : Nat) :
    load (Bucket.bill (rates q p) p) () t ≤ quote q (fun r => load (footprint .single p) r t) := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons s p ih =>
    change load (⟨(),s.start,price q s.route⟩ :: Bucket.bill (rates q p) p) () t ≤ _
    rw [← List.singleton_append,load_append]
    have merge : quote q (fun r => load (footprint .single (s::p)) r t) =
        quote q (fun r => load (s.draws .single) r t) +
        quote q (fun r => load (footprint .single p) r t) := by
      simp only [footprint,List.flatMap_cons,load_append]
      exact add ..
    rw [merge]
    apply Nat.add_le_add _ ih
    by_cases h : s.start = t
    · subst t
      simp [load,demand,price,quote,Slot.draws,Workload.phase,Function.comp_def]
    simp [load,demand,h]

theorem fund {q : Shadow R} {fees : X → List Nat} {plans : X → Plan R} {xs : List X}
    {T : Nat} {cap : Supply R}
    (cash : ∀ x ∈ xs, fees x = rates q (plans x))
    (fits : Fits cap (footprint .single (xs.flatMap plans)))
    (limit : ∀ t, quote q (fun u => cap u t) ≤ T) :
    Bucket.Peak T (bills fees plans xs) := by
  have bounded (ys : List X) (sub : ys.Sublist xs) (t : Nat) :
      load (bills fees plans ys) () t ≤ quote q (fun r => load (footprint .single (ys.flatMap plans)) r t) := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons x ys ih =>
      have mem := sub.subset List.mem_cons_self
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      rw [bills,List.flatMap_cons,load_append,cash x mem]
      apply Nat.le_trans (Nat.add_le_add (charge _ _ _) tail)
      simp only [List.flatMap_cons,footprint,List.flatMap_append,load_append]
      exact Nat.le_of_eq (add ..).symm
  intro _ t
  refine Nat.le_trans (bounded xs (.refl _) t) (Nat.le_trans ?_ (limit t))
  exact demand_mono fun _ _ => Nat.mul_le_mul_right _ (fits _ t)

end Shadow
end Accelerando.Joint
