import Accelerando.Models.Overlap
import Accelerando.Models.Recent

namespace Accelerando

namespace Recent
variable {K : Type}

/-- Count transfers that conflict with at least one predecessor in a FIFO.
    A transfer pays at most once, even if the FIFO contains duplicates. -/
def mark (width : Nat) (conflict : K → K → Bool) (s : Recent K) (k : K) : Recent K :=
  ⟨(k :: s.history).take width, s.hits + (s.history.any (conflict k)).toNat⟩

def conflicts (width : Nat) (conflict : K → K → Bool) (xs : List K) :=
  (xs.foldl (mark width conflict) {}).hits

theorem step (width : Nat) (conflict : K → K → Bool) (xs : List K) (k : K) :
    conflicts width conflict (xs ++ [k]) = conflicts width conflict xs +
      ((xs.reverse.take width).any (conflict k)).toNat := by
  have hist : ∀ ys : List K,
      (ys.foldl (mark width conflict) {}).history = ys.reverse.take width := by
    intro ys
    rw [← List.reverse_reverse ys]
    generalize ys.reverse = zs
    rw [List.reverse_reverse]
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        mark, ih]
      cases width with
      | zero => simp
      | succ n => simp [List.take_take, Nat.min_eq_left]
  simp only [conflicts, List.foldl_append, List.foldl_cons, List.foldl_nil, mark, hist]

end Recent

/-- Release-constrained span and a separate joint service/depth budget.
    Auxiliary pressure may depend on an arbitrary history. -/
def Flow.Profile.blend (p : Flow.Profile) (weight rate : Nat)
    (rows : List (Resource Op)) (ops : List Op) (aux : Nat) :=
  let s := p.measure ops
  max (max s.span s.packet.groups)
    (overlap weight rate (Resource.bottleneck rows ops aux) (p.timing.depth ops))

theorem Flow.Profile.blend_covers (p : Flow.Profile) (weight rate : Nat)
    {rows : List (Resource Op)} {r : Resource Op} (mem : r ∈ rows)
    (ops : List Op) (aux : Nat) :
    r.cycles ops ≤ p.blend weight rate rows ops aux :=
  Nat.le_trans (Resource.dominates mem ops aux)
    (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

end Accelerando
