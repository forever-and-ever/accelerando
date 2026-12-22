import Accelerando.Results.Dense.Timing
import Accelerando.Results.Dense.Pool

namespace Accelerando.Dense
open Joint AArch64.Panel V3.Weave

private theorem accepts (φ : Phase) (q p : Nat) (v : Part) :
    let b := operation φ (p,v)
    let r := (seat φ q v).route
    r ∈ (V3.routes b.form).map b.bill ∧ 0 < r.duration ∧
      ∀ u ∈ r.uses, u.tick < r.duration := by
  cases v with
  | beat k i =>
    have mod8 : (32*q+column φ k i)%8 = column φ k i %8 := by omega
    cases k with
    | left | right =>
      simp [operation,data,seat,serviceSlot,service,V3.routes,V3.route,Beat.bill,Beat.due,
        Beat.setup,V3.loads,V3.stores,mod8]
    | mix =>
      by_cases h : (32*q+column φ .mix i)%2 = 0 <;>
        simp [operation,data,seat,serviceSlot,service,V3.routes,V3.route,Beat.bill,Beat.due,
          Beat.setup,V3.loads,V3.stores,h]
    | write =>
      have even : (32*q+column φ .write i)%2 = i%2 := by
        rw [natural φ .write i (Or.inr rfl)]
        omega
      by_cases h : i%2 = 0 <;>
        simp [operation,data,seat,serviceSlot,service,V3.routes,V3.route,Beat.bill,Beat.due,
          Beat.setup,V3.loads,V3.stores,even,h,mod8]
  | _ =>
    simp [operation,seat,control,V3.routes,V3.route,Beat.bill,Beat.due,Beat.setup,V3.loads,
      V3.stores]

theorem active (φ : Phase) (n origin : Nat) (i : Id) (mem : i ∈ (stream φ n).order) :
    (stream φ n).frame.Active (marks φ origin) i := by
  obtain ⟨p,v⟩ := i
  rw [occurrence] at mem
  have entry (f : AArch64.Block.Form) :
      0 < (V3.dispatch f).duration ∧ ∀ u ∈ (V3.dispatch f).uses,
        u.tick < (V3.dispatch f).duration := by cases f <;> decide +kernel
  exact ⟨(entry _).1,(entry _).2,launch_bound _ _ _ mem.2,accepts φ (origin+p) p v⟩

private theorem carried (φ : Phase) (origin p : Nat) (reg : Nat) (v : Part) {a b : Bool}
    (ok : live a b v) :
    (seat φ (origin+p) (.add reg)).finish ≤ (seat φ (origin+(p+1)) v).start := by
  refine Nat.le_trans ?_ (launch_bound _ _ _ ok)
  have := spacing (origin+p) (origin+(p+1)) (by omega)
  simp only [seat,Slot.finish,door,control,V3.route]
  omega

theorem ready (φ : Phase) (n origin : Nat) (i : Id) (mem : i ∈ (stream φ n).order) :
    (stream φ n).frame.Ready (marks φ origin) i := by
  obtain ⟨p,v⟩ := i
  rw [occurrence] at mem
  obtain ⟨lt,ok⟩ := mem
  have step (j : Nat) : beginAt (origin+j)+21 ≤ beginAt (origin+(j+1)) :=
    spacing _ _ (by omega)
  cases v with
  | beat k i =>
    change i < 32 at ok
    have joins (q : Nat) := And.intro (arrives φ q i .left (.inl rfl))
      (arrives φ q i .right (.inr rfl))
    have partner : twin i < 32 := by unfold twin; omega
    cases p with
    | zero =>
      cases k <;> simp [Frame.Ready,Stream.frame,show (stream φ n).beat = operation φ from rfl,
        operation,data,back,marks,V3.lag,occurrence,live,ok,partner,lt,together]
      · exact joins _
      exact emits ..
    | succ p =>
      have link (reg : Nat) (tag : Kind) :=
        carried φ origin p reg (.beat tag i) (a := true) (b := true) ok
      have prev : p < n := by omega
      cases k <;> simp [Frame.Ready,Stream.frame,show (stream φ n).beat = operation φ from rfl,
        operation,data,back,marks,V3.lag,occurrence,live,ok,partner,lt,prev,together,link]
      · exact joins _
      exact emits ..
  | enter | leave =>
    simp [Frame.Ready,Stream.frame,show (stream φ n).beat = operation φ from rfl,operation]
  | _ =>
    cases p with
    | zero =>
      simp [Frame.Ready,Stream.frame,show (stream φ n).beat = operation φ from rfl,operation,
        back,marks,V3.lag,occurrence,live,lt,seat,Slot.finish,door,control,V3.route]
    | succ p =>
      have sep := step p
      have prev : p < n := by omega
      simp [Frame.Ready,Stream.frame,show (stream φ n).beat = operation φ from rfl,operation,
        back,marks,V3.lag,occurrence,live,lt,prev,seat,Slot.finish,door,control,V3.route]
      all_goals simp [live] at ok; omega

theorem sound (φ : Phase) (n origin : Nat) : (stream φ n).frame.Sound (marks φ origin) :=
  ⟨ordered φ n origin,active φ n origin,ready φ n origin⟩

theorem repeats (φ : Phase) {n : Nat} (pos : 0 < n) :
    Repeats supply ((model Id).lower (stream φ n)) (64*n) (train φ n) :=
  Frame.train (g := (stream φ n).frame) (by omega) (fun _ _ => rfl)
    (by simp [origins]) (by
      intro a mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact sound φ n x) (pooled φ pos)

end Accelerando.Dense
