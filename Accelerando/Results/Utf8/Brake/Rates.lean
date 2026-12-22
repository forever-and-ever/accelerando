import Accelerando.Results.Utf8.Brake.Market

namespace Accelerando.Utf8.Brake.Squash
open Joint

/-- Exact controller price even if the service cannot be saturated. -/
theorem quote (z : Pitch) {s : Sluice} {p : Pool} (rate : s.Rate p) :
    ∃ r, (z.gear.guard s).Rate r ∧ r.latency*p.channels*z.reach =
      max (max (p.latency*z.reach) (8*p.channels*z.reach)) (s.transit*p.channels)*r.channels := by
  obtain ⟨r,h⟩ := z.gear.price s
  exact ⟨r,h,Pacer.premium rate h⟩

namespace Candidate

def stream : Pool := ⟨32,320,by decide,by decide⟩
def lane : Pool := ⟨1,7,by decide,by decide⟩
def price : Pool := ⟨1,10,by decide,by decide⟩

def service : Sluice := ⟨320,by decide,[stream,lane],by
  intro b h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide⟩

theorem rate : service.Rate price := by
  refine ⟨?_,stream,List.mem_cons_self,by decide⟩
  intro b h
  change b ∈ [stream,lane] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide

theorem charges :
    let guarded := fun z : Pitch => z.gear.guard service
    (¬ (guarded .h12).Rate price) ∧ (¬ (guarded .h16).Rate price) ∧
    (guarded .h28).Rate price ∧
    (∀ p, (guarded .h12).Rate p → p.latency*11 = 320*p.channels) ∧
    (∀ p, (guarded .h16).Rate p → p.latency*19 = 320*p.channels) := by
  dsimp only
  rw [Gear.covered rate,Gear.covered rate,Gear.covered rate]
  refine ⟨by decide,by decide,by decide,fun p h => ?_,fun p h => ?_⟩
  · have eq := Pacer.premium rate h
    rw [show price.channels = 1 by rfl,Nat.mul_one,Nat.mul_one,Nat.mul_one] at eq
    exact eq
  · have eq := Pacer.premium rate h
    rw [show price.channels = 1 by rfl,Nat.mul_one,Nat.mul_one,Nat.mul_one] at eq
    exact eq

end Candidate
end Accelerando.Utf8.Brake.Squash
