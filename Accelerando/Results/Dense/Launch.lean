import Accelerando.Results.Dense.Retimed
import Accelerando.Schedule.Launch

namespace Accelerando.Dense
open AArch64.Panel AArch64.Block Joint V3.Weave
open Strip (Order)

def response (n : Nat) := (64*n+2)/3 + 32

/-- An endpoint relative to the panel of release, including deployments
    not beginning at a multiple of three panels. -/
private theorem service_limit (φ : Phase) {p n : Nat} (a : Nat) (v : Part)
    (mem : (p,v) ∈ (stream φ n).order) :
    (seat φ (a+p) v).finish ≤ beginAt a + response n := by
  rw [occurrence] at mem
  obtain ⟨lt,h⟩ := mem
  cases v with
  | beat k i =>
    have small : i < 32 := h
    have line := same_line φ k i
    simp only [seat,Slot.finish,serviceSlot,service_duration,beginAt,response]
    cases k <;> simp only [time,duration] <;> (try split) <;> omega
  | _ => simp [seat,door,control,V3.route,Slot.finish,beginAt,response]; all_goals omega

theorem window {seq : Order} (h : seq.Perm sweep) (φ : Phase) (n a gap : Nat)
    (m : Id → Mark V3.Unit) (valid : (stream φ n seq).frame.Sound m)
    (starts : ∀ i, beginAt a ≤ (m i).enter)
    (seats : ∀ i, (m i).issue.finish = gap + (marks φ a i).issue.finish) :
    (stream φ n seq).frame.Slice m (beginAt a) (response n+gap) := by
  refine ⟨valid,fun i _ => starts i,?_⟩
  have done (i) (mem : i ∈ (stream φ n seq).order) :
      (m i).issue.finish ≤ beginAt a + (response n+gap) := by
    rw [seats]
    obtain ⟨p,v⟩ := i
    have bound := service_limit φ a _ ((Strip.perm h φ n).mem_iff.mp mem)
    simp only [marks]
    omega
  intro s hs
  rcases List.mem_append.mp hs with head | tail
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp head
    have edge := (valid.active i hi).2.2.1
    have pos := (valid.active i hi).2.2.2.2.1
    have bound := done i hi
    have one : ((stream φ n seq).frame.front i).duration = 1 := by
      change (V3.dispatch _).duration = 1
      cases (stream φ n seq).beat i |>.form <;> rfl
    simp only [Slot.finish,Frame.dispatch,one] at bound ⊢
    omega
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
  exact done i hi

def goal (n gap : Nat) : Point := ⟨response n+gap,64*n,3⟩

def Runs (n : Nat) (seq : Order) (gap : Nat) :=
  ∀ φ, ∃ rs, rs.length = 3 ∧ Pace supply ((model Id).lower (stream φ n seq)) (64*n)
    (response n+gap) rs

theorem responsive {n : Nat} (pos : 0 < n) : Runs n sweep 0 := by
  intro φ
  refine ⟨_,rfl,Frame.launch (g := (stream φ n).frame)
    (fun _ _ => rfl) (origins n) (marks φ) beginAt (repeats φ pos) ?_⟩
  intro a _
  refine window (.refl _) φ n a 0 _ (sound _ _ _) ?_ (fun _ => by simp)
  rintro ⟨p,v⟩
  simp only [marks,beginAt]
  omega

theorem Strip.responsive {seq : Order} (h : seq.Perm sweep) {n : Nat}
    (pos : 0 < n) : Runs n seq 5 := by
  intro φ
  refine ⟨_,rfl,Frame.launch (g := (stream φ n seq).frame)
    (fun _ _ => rfl) (origins n) (placement seq φ) beginAt (periodic h φ pos) ?_⟩
  intro a _
  refine window h φ n a 5 _ (safe h _ _ _) ?_ ?_
  · rintro ⟨p,v⟩
    simp only [placement,retime,gate,beginAt]
    omega
  intro i
  simp only [placement,retime,Slot.finish,Slot.delay,Nat.add_assoc]

def Peak (f : Logic) (n gap : Nat) (hi : n < 65536) (code : List Nat) :=
  Fastest (model Id) (contract (512*n) (eval f)) (admits f hi) (routine record code)
    (64*n) 3 ∧
  Timely (model Id) (contract (512*n) (eval f)) (admits f hi) (routine record code)
    (goal n gap)

/-- The same minimum both with and without a bound on response. -/
theorem peak {f : Logic} {n gap : Nat} {d : Deck} {code : List Nat}
    (ok : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536)
    (schedule : Runs n d.order gap) : Peak f n gap hi code := by
  have attains (t) (ran : (routine record code).Run (contract (512*n) (eval f)) t) :
      ∃ rs, rs.length = 3 ∧ Pace supply ((model Id).lower t) (64*n) (response n+gap) rs := by
    obtain ⟨s,u,pre,run⟩ := ran
    obtain rfl := emitted record ok lo hi pre.2 run
    exact schedule _
  have right := correct record ok lo hi
  have included := admission ok lo hi
  refine ⟨⟨right,included,?_,by decide,?_,fun _ a c _ => lower (pivot f) a c⟩,
    right,included,attains,?_⟩
  · intro t ran
    obtain ⟨_,_,pace⟩ := attains t ran
    obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos pace.busy
    exact ⟨_,_,(pace.response r hr).1,trivial,(pace.response r hr).2⟩
  · intro t ran
    obtain ⟨_,length,pace⟩ := attains t ran
    exact ⟨_,(List.length_map _).trans length,pace.repeats (fun _ _ => rfl)⟩
  intro q allowed implements
  obtain ⟨t,run,cheap⟩ := lower (pivot f) allowed implements
  refine ⟨t,run,?_⟩
  intro p rs pace
  simpa only [List.length_map,goal] using cheap p _ (pace.repeats (fun _ _ => rfl))

theorem timely (f : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    Peak f n 0 hi (image f n) :=
  peak (reference f lo hi) lo hi (by rw [(sectors f).2.1]; exact responsive lo)

theorem specialize {f : Logic} {n : Nat} {code : List Nat} {d : Deck}
    (ok : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536) :
    Peak f n 5 hi code :=
  peak ok lo hi (Strip.responsive ok.2.1 lo)

theorem bracket {f : Logic} {n : Nat} {code : List Nat} {d : Deck}
    (ok : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536) :
    (model Id).clock.Sandwich (contract (512*n) (eval f)) (admits f hi) (routine record code)
      ((64*n+2)/3 + 3) (response n + 5) := by
  have cert := (specialize ok lo hi).2
  refine ⟨cert.correct,cert.eligible,?_,(isolated f lo hi).exclude⟩
  intro t ran
  obtain ⟨_,_,pace⟩ := cert.attain t ran
  obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos pace.busy
  exact ⟨_,(pace.response r hr).1,trivial,(pace.response r hr).2⟩

end Accelerando.Dense
