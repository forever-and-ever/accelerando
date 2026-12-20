import Accelerando.Schedule.Release
import Accelerando.Models.V3.Relay

namespace Accelerando.V3.Relay
open Joint Arbiter

def gate (key : Nat) := key / 12

theorem available (tr : Scalar.Trace) (k : Nat) :
    ∀ q ∈ feed (source.arrivals tr) k, Public gate k q := by
  intro q mem
  simp only [source,feedGroups,feed,List.getElem?_map] at mem
  cases atTick : (List.range ((tr.path.length+3)/4))[k]? with
  | none =>
    rw [atTick] at mem
    contradiction
  | some tick =>
    have tickEq : tick = k := by
      obtain ⟨ok,found⟩ := List.getElem?_eq_some_iff.mp atTick
      simpa using found.symm
    subst tick
    rw [atTick] at mem
    obtain ⟨i,low,off⟩ := List.mem_flatMap.mp mem
    simp only [List.mem_range,List.length_take] at low
    intro a ha e he
    simp only [offer,List.mem_cons,List.not_mem_nil,or_false] at off
    rcases off with rfl|rfl
    · simp only [Queue.dispatchAt,List.mem_singleton] at ha
      subst a
      simp only [List.mem_singleton] at he
      subst e
      unfold gate
      simp only [Queue.front]
      omega
    simp only [Queue.combinations,List.map_cons,List.map_nil] at ha
    obtain ⟨r,_,eq⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_singleton] at eq
    subst a
    simp only [List.mem_singleton] at he
    subst e
    unfold gate
    simp only [Queue.back]
    omega

def Delivered (plan : Scalar.Plan) :=
  ∀ i s, plan[i]? = some s → i < 4*(s.start+1)

theorem pipeline {m : Model Scalar.Trace V3.Unit} {p : Scalar.Plan} {d : Nat} {tr : Scalar.Trace}
    (ok : result m source tr d = some p) :
    Delivered (Scalar.backend tr p) := by
  intro i s hit
  have atSlot : p[tr.path.length+i]? = some s := by
    simpa only [Scalar.backend,List.getElem?_drop] using hit
  have size : (source.keys tr).length = p.length := by
    unfold result at ok
    dsimp only at ok
    split at ok
    · exact (accounted ok).2.1
    contradiction
  have below := (List.getElem?_eq_some_iff.mp atSlot).choose
  have bound : i < tr.path.length := by
    simp only [source,List.length_append,List.length_map,List.length_range] at size
    omega
  have entry : (source.keys tr)[tr.path.length+i]? = some (Queue.back i) := by
    simp only [source,List.getElem?_append_right (show
      ((List.range tr.path.length).map Queue.front).length ≤ tr.path.length+i by simp)]
    simp [List.getElem?_eq_getElem (show i < (List.range tr.path.length).length by simpa)]
  have seen := released (available tr) ok entry atSlot
  simp only [gate,Queue.back] at seen
  omega

end Accelerando.V3.Relay
