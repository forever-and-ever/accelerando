import Accelerando.Results.Salvo.Edges
import Accelerando.Results.Salvo.Resources
import Accelerando.Schedule.Endpoints

namespace Accelerando.Salvo
open Joint V3.Slice

theorem replay (swap : Bool) (o : Order) : Achieved swap o :=
  placed swap o (live swap o) (capacity swap o)

theorem solo (swap : Bool) :
    (clock swap).clock.Optimal (contract swap) (eligible swap) program 28 := by
  refine ⟨(correct swap).toImplements,accounted swap,?_,?_⟩
  · rintro _ ⟨s,u,pre,ran⟩
    rw [(correct swap).only pre ran]
    obtain ⟨rs,_,h⟩ := replay swap .solo
    obtain ⟨one,mem⟩ := List.exists_mem_of_length_pos h.busy
    exact ⟨one.plan,(h.response _ mem).1,trivial,(h.response _ mem).2⟩
  intro q eligible ok _
  have legal := (sample swap).legal Symmetric.full
  obtain ⟨u,t,ran⟩ := (ok.total _ legal).2
  exact ⟨t,⟨_,_,legal,ran⟩,fun _ hit => isolated eligible ok ran hit⟩

/-- The response and rate bounds are attained by the very same placements. -/
theorem timely (swap : Bool) (o : Order) (stream : o ≠ .solo) :
    Timely (clock swap) (contract swap) (eligible swap) program o.target := by
  refine ⟨(correct swap).toImplements,accounted swap,?_,?_⟩
  · rintro _ ⟨_,_,pre,ran⟩
    rw [(correct swap).only pre ran]
    exact replay swap o
  intro q eligible ok
  have legal := (sample swap).legal Symmetric.full
  obtain ⟨u,t,ran⟩ := (ok.total _ legal).2
  refine ⟨_,⟨_,_,legal,ran⟩,?_⟩
  intro p rs paced
  cases o with
  | solo => contradiction
  | tight =>
    have lower := balance eligible ok ran paced
    have maxSum : flow rs ≤ rs.length * 29 := paced.flow_bound
    change 44 * rs.length ≤ p * 2
    omega
  | tempo =>
    have lower := balance eligible ok ran paced
    have maxSum : flow rs ≤ rs.length * 30 := paced.flow_bound
    change 43 * rs.length ≤ p * 2
    omega
  | flood =>
    have floor := steady eligible ok ran (paced.repeats (fun _ _ => rfl))
    rw [List.length_map] at floor
    exact floor

theorem fastest (swap : Bool) :
    Fastest (clock swap) (contract swap) (eligible swap) program 64 3 := by
  refine ⟨(correct swap).toImplements,accounted swap,(solo swap).attain.total,by decide,?_,?_⟩
  · intro tr ran
    obtain ⟨rs,n,h⟩ := (timely swap .flood (by decide)).attain tr ran
    exact ⟨_,(List.length_map _).trans n,h.repeats (fun _ _ => rfl)⟩
  intro q eligible ok _
  have legal := (sample swap).legal Symmetric.full
  obtain ⟨u,t,ran⟩ := (ok.total _ legal).2
  exact ⟨_,⟨_,_,legal,ran⟩,fun _ _ rep => steady eligible ok ran rep⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private theorem totals : ∀ (swap : Bool) (o : Order), o = .solo ∨
    2 * o.target.ticks + flow (deliveries swap o) = 73 * o.target.calls := by
  decide +kernel

/-- Every non-isolated witness is on the same supporting line.
    The peak train has responses 30,30,31, not just a common upper bound. -/
theorem supported (swap : Bool) (o : Order) (stream : o ≠ .solo) :
    Support (clock swap) (contract swap) (eligible swap) program o.target 2 1 73 := by
  refine ⟨(correct swap).toImplements,accounted swap,?_,?_⟩
  · rintro _ ⟨_,_,pre,ran⟩
    rw [(correct swap).only pre ran]
    have len : (deliveries swap o).length = o.target.calls := by
      cases swap <;> cases o <;> rfl
    refine ⟨_,len,Pace.of_pool ?_ ?_ (fun _ _ => rfl) (live swap o) (capacity swap o),?_⟩
    · cases o <;> decide
    · rw [len]; cases o <;> decide
    simpa using (totals swap o).resolve_left stream
  intro q eligible ok
  have legal := (sample swap).legal Symmetric.full
  obtain ⟨u,t,ran⟩ := (ok.total _ legal).2
  refine ⟨_,⟨_,_,legal,ran⟩,?_⟩
  intro p d rs h
  simpa using balance eligible ok ran h

theorem mean (swap : Bool) (q : Behavior AArch64.Tile.Entry Track)
    (allowed : eligible swap q) (ok : Implements q (contract swap)) :
    ∃ tr, q.Run (contract swap) tr ∧
      ∀ p d rs, Pace (clock swap).supply ((clock swap).lower tr) p d rs →
        p * 3 ≤ 64 * rs.length → 91 * rs.length ≤ 3 * flow rs := by
  obtain ⟨tr,ran,bill⟩ := (supported swap .flood (by decide)).exclude q allowed ok
  refine ⟨tr,ran,?_⟩
  intro p d rs h peak
  have price := bill p d rs h
  omega

/-- The independent extrema do not compose. Full throughput forces
    a call taking at least three ticks more than the isolated optimum. -/
theorem sacrifice (swap : Bool) (q : Behavior AArch64.Tile.Entry Track)
    (allowed : eligible swap q) (ok : Implements q (contract swap)) :
    ∃ tr, q.Run (contract swap) tr ∧
      ∀ p rs, Pace (clock swap).supply ((clock swap).lower tr) p 30 rs →
        64 * rs.length < p * 3 := by
  obtain ⟨t,ran,bound⟩ := (timely swap .tempo (by decide)).exclude q allowed ok
  refine ⟨_,ran,fun p rs h => ?_⟩
  have positive := h.busy
  have lower : 43 * rs.length ≤ p * 2 := bound p rs h
  omega

end Accelerando.Salvo
