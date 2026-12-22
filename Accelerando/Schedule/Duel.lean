import Accelerando.Schedule.Appointments

namespace Accelerando.Joint

variable {R X Y : Type} [DecidableEq R] {cap : Supply R} {jobs : X → List (Job R)}
  {schedule : X → Plan R} {ys xs : List X} {d t : Nat}

/-- Finishing the first requests in a larger competition also gives
    a legitimate schedule for the prefix alone. -/
theorem Batch.project (larger : Batch cap jobs schedule xs d) (le : ys.Sublist xs)
    (last : Done (ys.flatMap schedule) t) : Batch cap jobs schedule ys t :=
  ⟨fun x h => larger.localFit x (le.subset h),
    larger.pooled.thin (footprint_sublist (Service.sub_flat le _) _),last⟩

namespace Service
namespace Stage
variable (g : Stage X R) (atTime : X → Nat)

def target (xs : List X) := (g.bound atTime xs + (g.width-1))/g.width

omit [DecidableEq R] in
/-- One absolute schedule; dropping future requests leaves all
    assignments in the prefix unchanged. -/
theorem prefixPlan (xs ys : List X) :
    g.runs atTime (xs++ys) = g.runs atTime xs ++ g.plan atTime (g.bound atTime xs) ys := by
  simp only [runs,plan,bound,join,List.flatMap_append]

omit [DecidableEq R] in
private theorem live (x : X) (h : x ∈ xs) (a : Nat) :
    atTime x*g.width + g.cost x ≤ finish g.width atTime g.cost a xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right ..) _) (endAfter _ _ _ _ _)
    exact ih tail _

/-- 'drain' is the number of further ticks owed by every competing
    use of the unit. The comparator may have different jobs. -/
structure Contest (drain : Nat) (xs : List X) (d : Nat) : Prop where
  admissible : g.Valid
  ordered : Ordered atTime xs
  oblige : ∀ x ∈ xs, 0 < g.cost x
  lower : g.target atTime xs ≤ d-drain

variable {g atTime} {drain : Nat}

omit [DecidableEq R] in
private theorem scale (m w : Nat) (clock cost : Y → Nat) (xs : List Y) (a : Nat) :
    finish (w*m) clock (fun y => cost y*m) (a*m) xs = finish w clock cost a xs * m := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    rw [finish,finish,beginAt,beginAt,← Nat.mul_assoc,Nat.mul_max_mul_right,← Nat.add_mul,ih]

/-- A bottleneck certificate. Arbitrary job orders, interleavings
    and foresight on the competing side. Compare the same releases. -/
theorem grouped {m : Nat} (unitSize : 0 < m) {js : Y → List (Job R)} {plan : Y → Plan R} {rivals : List Y}
    (valid : g.Valid) (unit : R) (see : Y → X)
    (other : Batch g.supply js plan rivals d)
    (rate : ∀ t, g.supply unit t ≤ g.width*m)
    (sorted : Ordered atTime (rivals.map see))
    (start : ∀ y ∈ rivals, From (atTime (see y)) (plan y))
    (trail : ∀ y ∈ rivals, ∀ j ∈ js y, Trails unit drain j)
    (work : ∀ y ∈ rivals, 0 < g.cost (see y) ∧ g.cost (see y)*m ≤ demand (meter unit) (plan y)) :
    g.Contest atTime drain (rivals.map see) d := by
  refine ⟨valid,sorted,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (work y hy).1
  have order : Ordered (atTime ∘ see) rivals := by
    unfold Ordered at sorted
    rw [List.pairwise_map] at sorted
    exact sorted
  have bound := floor (g.width*m) (atTime ∘ see) (fun y => (g.cost ∘ see) y*m)
    unit other rate order start trail (fun y hy =>
      ⟨Nat.mul_pos (work y hy).1 unitSize,(work y hy).2⟩)
  rw [← Nat.zero_mul m,scale,← Nat.mul_assoc] at bound
  have bound := Nat.le_of_mul_le_mul_right bound unitSize
  unfold target Stage.bound
  rw [Service.map]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul valid.positive,Nat.succ_mul]
  have := valid.positive
  omega

theorem duel {js : Y → List (Job R)} {plan : Y → Plan R} {rivals : List Y}
    (valid : g.Valid) (unit : R) (see : Y → X)
    (other : Batch g.supply js plan rivals d)
    (rate : ∀ t, g.supply unit t ≤ g.width)
    (sorted : Ordered atTime (rivals.map see))
    (start : ∀ y ∈ rivals, From (atTime (see y)) (plan y))
    (trail : ∀ y ∈ rivals, ∀ j ∈ js y, Trails unit drain j)
    (work : ∀ y ∈ rivals, 0 < g.cost (see y) ∧ g.cost (see y) ≤ demand (meter unit) (plan y)) :
    g.Contest atTime drain (rivals.map see) d := by
  apply grouped (by decide : 0 < 1) valid unit see other _ sorted start trail
  · simpa using work
  simpa using rate

variable (h : g.Contest atTime drain xs d)
include h

theorem Contest.response {x : X} (mem : x ∈ xs) :
    atTime x + pressure (g.cost x) g.width + drain ≤ d := by
  have h' := live g atTime x mem 0
  have pos := h.admissible.positive
  have minCost := h.oblige x mem
  have rounded : g.bound atTime xs ≤ g.target atTime xs * g.width := by
    rw [target,Nat.mul_comm]
    simpa only [pressure,show g.bound atTime xs + g.width - 1 =
      g.bound atTime xs + (g.width-1) by omega] using
      (supplied (units:=g.bound atTime xs) pos)
  have more := Nat.le_trans (Nat.le_trans h' rounded) (Nat.mul_le_mul_right _ h.lower)
  have early : atTime x < d-drain :=
    Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right minCost) more)
  have top : g.cost x ≤ (d-drain-atTime x)*g.width := by rw [Nat.sub_mul]; omega
  have wait : pressure (g.cost x) g.width ≤ d-drain-atTime x := by
    apply Nat.le_of_lt_succ
    rw [pressure,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega
  omega

theorem Contest.regret {x : X} (mem : x ∈ xs) : g.target atTime xs + g.lag ≤ d + (g.lag-drain) := by
  have := h.response mem
  have := h.lower
  omega

/-- Bound response time from the actual release, even after
    arbitrarily long idle gaps. Both sides owe the whole prefix. -/
theorem Contest.tenth {x : X} (mem : x ∈ xs)
    (long : 10*(g.lag-drain) ≤ pressure (g.cost x) g.width + drain) :
    10*(g.target atTime xs + g.lag - atTime x) ≤ 11*(d - atTime x) := by
  have := h.regret mem
  have := h.response mem
  omega

end Stage
end Service
end Accelerando.Joint
