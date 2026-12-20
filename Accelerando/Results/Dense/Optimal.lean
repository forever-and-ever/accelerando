import Accelerando.Results.Dense.Flow
import Accelerando.Results.Dense.Exclusion
import Accelerando.Schedule.Deadline
import Accelerando.Schedule.Endpoints

namespace Accelerando.Dense
open AArch64.Panel AArch64.Block Joint V3.Weave

def horizon (n : Nat) := 4*((16*n-1)/3)+33

theorem deadline (φ : Phase) (n : Nat) :
    Done ((stream φ n).frame.plan (marks φ 0)) (horizon n) := by
  have bound (p : Nat) (v : Part) (mem : (p,v) ∈ (stream φ n).order) :
      beginAt p + door v + 1 ≤ horizon n := by
    rw [occurrence] at mem
    obtain ⟨lt,h⟩ := mem
    have short := door_limit ((parts_mem ..).mpr h)
    unfold beginAt horizon
    omega
  intro s mem
  rcases List.mem_append.mp mem with first | second
  · obtain ⟨⟨p,v⟩,here,rfl⟩ := List.mem_map.mp first
    have one (f : Form) : (V3.dispatch f).duration = 1 := by cases f <;> rfl
    simp only [Frame.dispatch,Slot.finish,Stream.frame,one,marks,Nat.zero_add]
    exact bound p v here
  obtain ⟨⟨p,v⟩,here,rfl⟩ := List.mem_map.mp second
  simp only [marks,Nat.zero_add]
  cases v with
  | beat k i =>
    change (p,Part.beat k i) ∈ (stream φ n).order at here
    rw [occurrence] at here
    have limits : p < n ∧ i < 32 := here
    have col := same_line φ k i
    have timeZone : (32*p + column φ k i)/6 ≤ (16*n-1)/3 := by omega
    simp only [Slot.finish,seat,serviceSlot,service_duration,horizon]
    cases k <;> simp only [time,duration] <;> (try split) <;> omega
  | _ => exact bound p _ here

theorem origin_mem (φ : Phase) (n : Nat) :
    (stream φ n).frame.plan (marks φ 0) ∈ train φ n := by
  exact List.mem_cons_self

theorem located {f : Logic} {n : Nat} (lo : 0 < n) (hi : n < 65536)
    {t : Stream Id} (ran : (mask f n).Run (contract (512*n) (eval f)) t) :
    ∃ φ, t = stream φ n := by
  obtain ⟨s,u,pre,done⟩ := ran
  obtain rfl := emitted record (reference f lo hi) lo hi pre.2 done
  exact ⟨_,recorded ..⟩

theorem upper (f : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    (model Id).clock.Within (contract (512*n) (eval f)) (mask f n) (horizon n) := by
  intro t ran
  obtain ⟨φ,rfl⟩ := located lo hi ran
  exact ⟨_,(repeats φ lo).copies _ (origin_mem _ _),trivial,deadline φ n⟩

/-- The unrestricted clock and all refinements that retain this train
    have the same minimum. Both bounds concern the same callable image. -/
theorem optimal (f : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    Fastest (model Id) (contract (512*n) (eval f)) (admits f hi) (mask f n) (64*n) 3 := by
  refine ⟨correct record (reference f lo hi) lo hi,admission (reference f lo hi) lo hi,(upper f lo hi).total,by decide,?_,?_⟩
  · intro t ran
    obtain ⟨φ,rfl⟩ := located lo hi ran
    exact ⟨train φ n,rfl,repeats φ lo⟩
  exact fun _ a ok _ => lower (pivot f) a ok

/-- An explicit witness to the occupancy-time refinement. Reuse
    these exact placements; do not solve a different scheduling problem. -/
theorem bounded (φ : Phase) {n : Nat} (pos : 0 < n) :
    ∃ ms : List (Id → Mark V3.Unit), ms.length = 3 ∧
      (∀ m ∈ ms, (stream φ n).frame.Resides m 42) ∧
      Repeats supply ((model Id).lower (stream φ n)) (64*n)
        (ms.map (stream φ n).frame.plan) := by
  refine ⟨(origins n).map (marks φ),rfl,?_,repeats φ pos⟩
  intro m hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact residence _ _ _

theorem tail {I : Type} [DecidableEq I] (t : Stream I) : ∀ j ∈ t.frame.jobs, Trails V3.Unit.load 3 j := by
  intro j hj
  rcases List.mem_append.mp hj with a | b
  · obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp a
    have no (f : Form) : ∀ u ∈ (V3.dispatch f).uses, u.unit ≠ .load := by
      cases f <;> decide +kernel
    intro r hr u hu eq
    have same : r = V3.dispatch (t.beat i).form := List.mem_singleton.mp hr
    exact False.elim (no _ _ (same ▸ hu) eq)
  obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp b
  intro r hr u hu eq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hu with paid | extra
  · have yes (f : Form) : ∀ w ∈ V3.routes f, ∀ d ∈ w.uses,
        d.unit = .load → d.tick+3 < w.duration := by cases f <;> decide +kernel
    exact yes _ _ hv _ paid eq
  have no (a : Beat I) : ∀ d ∈ a.due, d.unit ≠ .load := by
    intro d mem
    unfold Beat.due at mem
    split at mem <;> simp at mem <;> grind
  exact False.elim (no _ _ extra eq)

theorem cutoff {I : Type} [DecidableEq I] (f : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    (model I).clock.Exclusion (contract (512*n) (eval f)) (admits f hi)
      ((64*n+2)/3 + 3) := by
  intro q proj ok _
  obtain ⟨t,ran,heavy⟩ := bottleneck (pivot f) proj ok
  refine ⟨t,ran,?_⟩
  rintro d ⟨plan,legal,_,done⟩
  have bound := Nat.le_trans (heavy plan legal) <|
    legal.by_deadline .load 3 3 (fun _ => Nat.le_refl _) (tail t) done
  omega

/-- Finite latency remains bracketed, not minimized. -/
theorem isolated (f : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    (model Id).clock.Sandwich (contract (512*n) (eval f)) (admits f hi) (mask f n)
      ((64*n+2)/3 + 3) (horizon n) := by
  exact ⟨correct record (reference f lo hi) lo hi,admission (reference f lo hi) lo hi,upper f lo hi,cutoff f lo hi⟩

end Accelerando.Dense
