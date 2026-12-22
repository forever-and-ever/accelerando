import Accelerando.Schedule.Gear
import Accelerando.Bounds.Ambush

namespace Accelerando.Joint

variable {K X V A : Type} {s : Sluice} {g : Gear}

/-- A value-dependent prefix in an otherwise fixed launch order.
    Distinct stopping points must have evidence of their divergence
    at least one fill latency before the first omitted launch. -/
structure Tripwire (read : X → K → V) (answer : X → A) (keys : List K)
    (rank : K → Nat) (bill : X → Nat) (reach : Nat) : Prop where
  unique : keys.Nodup
  replay : ∀ x y, (∀ k ∈ keys, rank k < bill x → read x k = read y k) → answer x = answer y
  split : ∀ x y, bill y < bill x →
    (∀ k ∈ keys, rank k + reach < bill y → read x k = read y k) → False

namespace Tripwire
variable {read : X → K → V} {answer : X → A} {keys : List K} {rank : K → Nat}
  {bill : X → Nat} (v : Pacer g s)

/-- An order-preserving extension can pay extra wrong-path
    requests without moving a decision earlier. -/
theorem extend {next : X → Nat} {r : Nat}
    (w : Tripwire read answer keys rank bill r)
    (more : ∀ x, bill x ≤ next x) (order : ∀ x y, next y < next x → bill y < bill x) :
    Tripwire read answer keys rank next r :=
  ⟨w.unique,fun x y eq => w.replay x y fun k h lt => eq k h (Nat.lt_of_lt_of_le lt (more x)),
   fun x y lt eq => w.split x y (order x y lt) fun k h past =>
     eq k h (Nat.lt_of_lt_of_le past (more y))⟩

def enter (w : Tripwire read answer keys rank bill g.reach) (deadline : X → Nat) (paid : ∀ x, s.Fits (fun k => k ∈ keys ∧ rank k < bill x)
    (fun k => v.offer (rank k+1)) (deadline x)) : Acquisition s read answer where
  keys x := keys.filter (fun k => decide (rank k < bill x))
  unique _ := w.unique.sublist (List.filter_sublist ..)
  start _ k := v.offer (rank k+1)
  deadline := deadline
  paid x := by simpa only [List.mem_filter,decide_eq_true_eq] using paid x
  replay x y agree := w.replay x y (fun k hk lt => agree k
    (List.mem_filter.mpr ⟨hk,decide_eq_true lt⟩))
  causal x y t agree k hk issued := by
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hk
    have inside := of_decide_eq_true yes
    refine ⟨List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩,rfl⟩
    apply Classical.byContradiction
    intro later
    apply w.split x y (by omega)
    intro j hj past
    refine agree j (List.mem_filter.mpr ⟨hj,decide_eq_true (by omega)⟩) ?_
    exact Nat.le_trans (v.reserve (rank j+1)) (Nat.le_trans (v.sorted (by omega)) issued)

end Tripwire
end Accelerando.Joint
