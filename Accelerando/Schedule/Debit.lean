import Accelerando.Schedule.Scoreboard
import Accelerando.Schedule.Deadline
import Accelerando.Schedule.Loom

namespace Accelerando.Joint.Scoreboard
variable {K R : Type} [DecidableEq K] [DecidableEq R]
  {cap : Supply R} {w : Workload} {p : Plan R}

/-- With a fixed back end, every valid plan pays both bills. -/
def fee (r : R) (op : Instruction K R) :=
  meter r ⟨0,op.front⟩ + meter r ⟨0,op.execute⟩

theorem debit {code : List (Instruction K R)} (h : Legal cap w (jobs code) p) (r : R) :
    demand (fee r) code ≤ demand (meter r) p := by
  let price := fun j : Job R => demand (fun u => meter r ⟨0,u⟩) j.routes
  have account (i : Nat) (m : File K (Option Nat)) :
      demand (fee r) code = demand price (lower m i code) := by
    clear h
    induction code generalizing m i with
    | nil => rfl
    | cons op rest ih =>
      rw [lower,demand_append,← ih]
      simp [price,fee,gates,demand]
  have unique (i : Nat) (m : File K (Option Nat)) :
      ∀ j ∈ lower m i code, ∃ route, j.routes = [route] := by
    clear h account
    induction code generalizing m i with
    | nil => simp [lower]
    | cons op rest ih =>
      intro j mem
      rw [lower,gates,List.mem_append,List.mem_cons,List.mem_singleton] at mem
      rcases mem with (rfl|rfl)|later
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
      exact ih _ _ _ later
  rw [account 0 (empty none)]
  apply demand_le h.length.symm
  intro i j s atJ atS
  obtain ⟨j',hit,ok,_⟩ := h.slot atS
  obtain rfl := Option.some.inj (hit.symm.trans atJ)
  obtain ⟨u,only⟩ := unique 0 (empty none) _ (List.mem_iff_getElem?.mpr ⟨i,atJ⟩)
  have chosen := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  rw [only,List.mem_singleton] at chosen
  simp [price,demand,only,← chosen,meter]

omit [DecidableEq R] in
theorem trail {code : List (Instruction K R)} {r : R} {lag : Nat}
    (valid : ∀ op ∈ code, ∀ u ∈ [op.front,op.execute],
      ∀ x ∈ u.uses, x.unit = r → x.tick + lag < u.duration) :
    ∀ j ∈ jobs code, Trails r lag j := by
  suffices ∀ i m, ∀ j ∈ lower m i code, Trails r lag j from this 0 (empty none)
  induction code with
  | nil => simp [lower]
  | cons op rest ih =>
    rw [List.forall_mem_cons] at valid
    intro i m j mem
    rw [lower,gates,List.mem_append,List.mem_cons,List.mem_singleton] at mem
    rcases mem with (rfl|rfl)|later
    · intro u h
      exact valid.1 u (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
    · intro u h
      exact valid.1 u (List.mem_cons_of_mem _ h)
    exact ih valid.2 _ _ _ later

end Accelerando.Joint.Scoreboard
