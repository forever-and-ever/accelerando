import Accelerando.Schedule.Mask
import Accelerando.Results.Lathe.Duel

namespace Accelerando.Lathe
open Joint X86.AVX2 Zen2.Mill

def fill (q : Nat × Round) : Attempt :=
  ⟨q.2,q.2.r.offer,q.2.r.ticket.place q.1⟩

theorem attainable (vs : List Round) : Due vs (deadline (vs.map Round.r)) := by
  let ys := Service.book line.width (Request.tick ∘ Round.r) (line.cost ∘ Round.r) 0 vs
  have b : Batch supply (Request.offer ∘ Prod.snd) line.atSlot
      (ys.map (Service.view Round.r)) (deadline (vs.map Round.r)) := by
    rw [show ys.map (Service.view Round.r) = line.bookings Request.tick (vs.map Round.r) from
      (Service.refineBook ..).symm]
    exact equipped.complete _ _
  refine ⟨ys.map fill,?_,b.bind fill (fun _ => rfl) (fun _ => rfl),?_⟩
  · rw [List.map_map]
    exact Service.origins line.width (Request.tick ∘ Round.r) (line.cost ∘ Round.r) vs
  intro u m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  have mem : Service.view Round.r q ∈ line.bookings Request.tick (vs.map Round.r) := by
    rw [Service.Stage.bookings,Service.refineBook]
    exact List.mem_map_of_mem h
  obtain ⟨t,_,post,paid⟩ := enters _ _ mem _ (q.2.r.starts (q.2.r.cols.seed q.2.x))
  exact ⟨t,post,paid q.2.table⟩

def Minimax (xs : List Request) (d : Nat) :=
  (∀ vs, vs.map Round.r = xs → Due vs d) ∧
  ∀ opponent past e, Due (deal opponent past xs) e → d ≤ e

theorem perfect (xs : List Request) (ordered : Service.Ordered Request.tick xs)
    (busy : xs ≠ []) : Minimax xs (deadline xs) := by
  exact ⟨fun vs eq => eq ▸ attainable vs,fun opponent past _ h =>
    exclusion opponent past _ ordered busy h⟩

theorem price (r : Request) :
    Minimax [r] (r.tick+r.cells+5) := by
  have formula : deadline [r] = r.tick+r.cells+5 := by
    change (Service.finish 1 Request.tick Request.cells 0 [r] + 0)/1 + 5 = _
    simp [Service.finish,Service.beginAt]
  rw [← formula]
  exact perfect _ (by simp [Service.Ordered]) (by simp)

theorem simultaneous (xs ys : List Request)
    (ordered : Service.Ordered Request.tick (xs++ys)) (busy : xs ≠ []) :
    Online (xs++ys) ∧
    line.runs Request.tick (xs++ys) = line.runs Request.tick xs ++
      line.plan Request.tick (line.bound Request.tick xs) ys ∧
    Online xs ∧ Minimax xs (deadline xs) := by
  have past := ordered.sublist (List.sublist_append_left _ _)
  exact ⟨causal ordered,Service.Stage.prefixPlan ..,causal past,perfect _ past busy⟩

end Accelerando.Lathe
