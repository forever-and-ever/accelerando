import Accelerando.Bounds.Combine
import Accelerando.Bounds.Observation

namespace Accelerando.FanIn

/-- Fixed wiring, unrestricted gate functions, free fan-out. Source and
    result wires have the same value type, which can itself be a sum. -/
inductive Circuit {Input Key Value : Type} (observe : Input → Key → Value) (arity : Nat) :
    Nat → List (Input → Value) → Prop
  | empty : Circuit observe arity 0 []
  | source {n wires} (key : Key) : Circuit observe arity n wires →
      Circuit observe arity n ((fun x => observe x key) :: wires)
  | gate {n wires args} (f : List Value → Value) :
      Circuit observe arity n wires → args ⊆ wires → args.length ≤ arity →
      Circuit observe arity (n + 1) ((fun x => f (args.map (· x))) :: wires)

variable {Input Key Value Group : Type} {observe : Input → Key → Value}
    {arity gates : Nat} {wires : List (Input → Value)}

private def Supports (observe : Input → Key → Value) (blocks : List (List Key))
    (wires : List (Input → Value)) :=
  ∀ f ∈ wires, ∃ b ∈ blocks, ∀ x, DeterminesAt observe f x b

/-- Move at most one block per operand to the front. Two operands
    supported by one component never require two copies of it. -/
private theorem gather {blocks : List (List Key)} (ready : Supports observe blocks wires) :
    ∃ used rest, blocks.Perm (used ++ rest) ∧ used.length ≤ wires.length ∧
      Supports observe used wires := by
  induction wires with
  | nil => exact ⟨[], blocks, .refl _, Nat.le_refl _, by simp [Supports]⟩
  | cons f fs ih =>
    obtain ⟨bs, rest, perm, fits, old⟩ := ih fun g h => ready g (List.mem_cons_of_mem _ h)
    obtain ⟨b, mem, det⟩ := ready f List.mem_cons_self
    by_cases seen : b ∈ bs
    · refine ⟨bs, rest, perm, by simp; omega, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨b, seen, det⟩
      · exact old g h
    · have tail := (List.mem_append.mp (perm.subset mem)).resolve_left seen
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp tail
      have move : (bs ++ (l ++ b :: r)).Perm (b :: bs ++ (l ++ r)) :=
        (List.Perm.append_left bs List.perm_middle).trans List.perm_middle
      refine ⟨b :: bs, l ++ r, perm.trans move, by simpa, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨b, List.mem_cons_self, det⟩
      · obtain ⟨c, hc, ok⟩ := old g h
        exact ⟨c, List.mem_cons_of_mem _ hc, ok⟩

private theorem Circuit.pool (net : Circuit observe arity gates wires) :
    ∃ blocks, Pool arity gates blocks ∧ Supports observe blocks wires := by
  induction net with
  | empty => exact ⟨[], .empty, by simp [Supports]⟩
  | source k _ ih =>
    obtain ⟨blocks, built, ready⟩ := ih
    refine ⟨_, .source k built, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨[k], List.mem_cons_self, fun _ _ agree => agree k List.mem_cons_self⟩
    · obtain ⟨b, mem, det⟩ := ready g h
      exact ⟨b, List.mem_cons_of_mem _ mem, det⟩
  | @gate n ws args f _ inputs fits ih =>
    obtain ⟨blocks, built, ready⟩ := ih
    obtain ⟨used, rest, perm, size, supply⟩ := gather (wires := args) (blocks := blocks)
      (observe := observe) fun g hg => ready g (inputs hg)
    refine ⟨_, .join (.permute built perm) (Nat.le_trans size fits), ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro x y agree
      apply congrArg f
      apply List.map_congr_left
      intro arg ha
      obtain ⟨b, mem, det⟩ := supply arg ha
      exact det x y fun k hk => agree k (List.mem_flatten.mpr ⟨b, mem, hk⟩)
    · obtain ⟨b, mem, det⟩ := ready g h
      rcases List.mem_append.mp (perm.subset mem) with taken | kept
      · exact ⟨_, List.mem_cons_self, fun x y agree => det x y fun k hk =>
          agree k (List.mem_flatten.mpr ⟨b, taken, hk⟩)⟩
      · exact ⟨b, List.mem_cons_of_mem _ kept, det⟩

private theorem Pool.label {blocks : List (List Key)} (tag : Key → Group)
    (built : Pool arity gates blocks) : Pool arity gates (blocks.map (List.map tag)) := by
  induction built with
  | empty => exact .empty
  | source k _ ih => exact .source (tag k) ih
  | permute _ p ih => exact .permute ih (p.map _)
  | join _ fits ih =>
    rw [List.map_append] at ih
    rw [List.map_cons, List.map_flatten]
    exact .join ih (by simpa)

/-- Tagging source keys makes the counted dependencies disjoint across
    outputs. Their sensitivity witnesses need not be the same input. -/
theorem Circuit.feasible [DecidableEq Group] {groups : List Group}
    (net : Circuit observe arity gates wires) (tag : Key → Group)
    (keys : Group → List Key) (answer : Group → Input → Value)
    (computed : ∀ g ∈ groups, answer g ∈ wires)
    (distinct : ∀ g ∈ groups, (keys g).Nodup)
    (required : ∀ g ∈ groups, ∀ k ∈ keys g, tag k = g ∧ ∃ x, EssentialAt observe (answer g) x k) :
    Feasible arity groups (fun g => (keys g).length) gates := by
  obtain ⟨blocks, built, ready⟩ := net.pool
  refine ⟨_, _, built.label tag, Nat.le_refl _, ?_⟩
  intro g hg
  obtain ⟨b, mem, det⟩ := ready (answer g) (computed g hg)
  refine ⟨_, List.mem_map_of_mem mem, ?_⟩
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  apply (distinct g hg).length_le_of_subset
  intro k hk
  obtain ⟨label, x, change⟩ := required g hg k hk
  exact List.mem_filter.mpr ⟨(det x).mustObserve change, by simp [label]⟩

end Accelerando.FanIn
