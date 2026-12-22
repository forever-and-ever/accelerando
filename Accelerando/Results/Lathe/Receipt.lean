import Accelerando.Results.Lathe.Volume
import Accelerando.Schedule.Forecast

namespace Accelerando.Lathe
open Joint Embargo Widen X86.AVX2 Zen2.Mill

namespace Request
variable (r : Request)

structure Forecast where
  messages : Nat
  seats : Nat
  usable : 0 < messages
  short : messages < r.cols.labels
  fits : seats ≤ 5
  wheel : Wheel r.cells r.cols.labels messages seats

theorem distinct : 2^32 ≤ r.cols.labels := by
  rw [r.cols.bits]
  have size : 4 ≤ r.cols.bytes := by
    change 4 ≤ 2*r.slice.mode.lanes*r.slice.mode.src
    generalize r.slice.mode = m
    obtain ⟨size,sign⟩ := m
    cases size <;> cases sign <;> decide
  exact Nat.pow_le_pow_right (by decide) (by omega)

def silent : r.Forecast := ⟨1,0,by decide,by have := r.distinct;omega,
  by decide,⟨fun _ => [],fun _ => rfl,fun _ => List.nodup_nil⟩⟩

def Paid (w : r.Forecast) (s t : Entry) (p : Plan Port) :=
  r.Covers s t p ∧
  ∃ (msg : Fin w.messages) (late : List (Fin r.cells)),
    late.length ≤ demand (meter Port.write) (Service.mature (r.tick+5) p) ∧
    ∀ i, r.cell s i = r.cell t i ∨ i ∈ late ∨
      (i,r.cols.extract t.data i) ∈ w.wheel.showAt msg

theorem supplied (w : r.Forecast) (s t : Entry) {a : Nat} (ready : r.tick ≤ a) :
    r.Paid w s t (r.ticket.place a) := by
  refine ⟨r.everything _ _ _,⟨0,w.usable⟩,List.finRange _,?_,fun i =>
    .inr (.inl (List.mem_finRange i))⟩
  rw [List.length_finRange]
  exact Nat.le_of_eq ((issues a r.t).earlier (Nat.add_le_add_right ready 5)).count.symm

variable {r} {a : r.Input} {t : Entry} {p : Plan Port} {w : r.Forecast}

theorem winning (post : (contract r.slice).post (r.input a) t)
    (ok : r.Paid w (r.input a) t p) {k : Nat}
    (fewer : demand (meter Port.write) (Service.mature (r.tick+5) p) + k ≤ r.cells) :
    w.wheel.Lucky k a := by
  obtain ⟨_,msg,late,le,cover⟩ := ok
  refine w.wheel.saved msg late le ?_ fewer
  intro i
  have value : t.data = r.slice.render (r.cols.seed a) r.slice.n := post.2
  rcases cover i with same|mem|hit
  · obtain ⟨j,hj,ne⟩ := r.cols.changed a i
    have eq := congrFun same ⟨j,hj⟩
    simp only [cell,value] at eq
    exact (ne eq.symm).elim
  · exact .inl mem
  rw [value,r.cols.recover a i] at hit
  exact .inr hit

theorem forced (post : (contract r.slice).post (r.input a) t)
    (ok : r.Paid w (r.input a) t p) (spoiled : ¬w.wheel.Lucky 1 a) :
    r.cells ≤ demand (meter Port.write) (Service.mature (r.tick+5) p) :=
  Nat.le_of_not_gt (fun less => spoiled (winning post ok less))

end Request
end Accelerando.Lathe
