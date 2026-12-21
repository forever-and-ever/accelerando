import Accelerando.Results.Utf8.Exclusion
import Accelerando.Results.Utf8.Crossing
import Accelerando.Results.Utf8.Certificate

namespace Accelerando.Utf8.Fresh
open Joint X86 X86.SysV Zen2.Weir

def Layout (b q : Nat) (e : Slice.Entry) :=
  Utf8.Legal e ∧ Slice.base e = b*64 ∧ Slice.size e = q*64

/-- No conditions on contents. This class concerns the time claim,
    not the all-length calling contract of the validator. -/
def Large (b w : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → 128 ≤ w i ∧ ∃ e, Layout (b i) (w i) e

abbrev Traces := Nat → List Vex.Event

def Actual (b w : Nat → Nat) (n : Nat) (tr : Traces) :=
  ∀ i, i < n → ∃ e t, Layout (b i) (w i) e ∧ validator.returns e t (tr i)

def lower (b : Nat → Nat) (tr : Traces) (i : Nat) := tape (b i) (tr i)

def Rivals (p : Pool) (r b w : Nat → Nat) (n d : Nat) :=
  ∀ x, Challenge p r b w x n d

/-- A single schedule for *all* legal traces of these shapes. -/
structure Witness (p : Pool) (r b w : Nat → Nat) (n d : Nat) : Prop where
  correct : Implements validator (Slice.function answer)
  inhabited : ∃ tr, Actual b w n tr
  meets : ∃ plan fills, ∀ tr, Actual b w n tr →
    Dock p supply r w (lower b tr) n d plan fills

variable {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

theorem Witness.included (h : Witness p r b w n d) : Rivals p r b w n d := by
  obtain ⟨tr,run⟩ := h.inhabited
  obtain ⟨plan,fills,ok⟩ := h.meets
  exact fun x => ⟨_,_,(ok tr run).pool,enough b w x n⟩

theorem Large.inhabited (h : Large b w n)
    (correct : Implements validator (Slice.function answer)) :
    ∃ tr, Actual b w n tr := by
  have each (i : Nat) : ∃ tr, i < n → ∃ e t, Layout (b i) (w i) e ∧ validator.returns e t tr := by
    by_cases hi : i < n
    · obtain ⟨e,here⟩ := (h i hi).2
      obtain ⟨t,tr,ran⟩ := (correct.total e here.1).2
      exact ⟨tr,fun _ => ⟨e,t,here,ran⟩⟩
    exact ⟨[],fun lt => (hi lt).elim⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

theorem admitTrace (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (size : Large b w n) {tr : Traces} (actual : Actual b w n tr) (i : Nat) (hi : i < n) :
    (route s h).Admitted supply (w i) (lower b tr i) (sheet (w i)) := by
  obtain ⟨e,t,⟨ok,ptr,len⟩,ran⟩ := actual i hi
  have big := (size i hi).1
  have path := (machine (laneOfUnsat proof)).2 ok ran
  rw [longTrace (by omega),ptr,len] at path
  rw [lower,path]
  exact admit s h _ _ big

theorem achieve (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (size : Large b w n) (r : Nat → Nat) :
    Witness p r b w n ((route s h).deadline r w n) := by
  have ok := implements proof
  refine ⟨ok,size.inhabited ok,fun i => (route s h).placement r w i (sheet (w i)),
    (route s h).fill r w,?_⟩
  intro tr actual
  exact (route s h).assemble r w (score:=fun i => sheet (w i))
    (admitTrace proof s h size actual) (fun _ _ => rfl)

theorem blank (b w : Nat → Nat) (i : Nat) : result b w i (fun _ => 0) = 1 := by
  have h (n : Nat) : Valid (Stencil.block n (fun _ => 0)) := by
    induction n with
    | zero => exact .empty
    | succ n ih =>
      rw [Stencil.block,List.ofFn_succ]
      exact .one (by decide) ih
  exact if_pos (h _)

theorem limit (sorted : ∀ i j, i ≤ j → r i ≤ r j) (rival : Rivals p r b w n d) :
    p.frontier r w n ≤ d*p.channels :=
  forced (fun i _ => blank b w i) sorted (rival fun _ _ => 0)

/-- A mixed batch against the best offline competitor. The additive
    error in channel-ticks is independent of the horizon and shapes. -/
theorem competitive (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Witness p r b w n t ∧ ∀ d, Rivals p r b w n d →
      t*p.channels ≤ d*p.channels + (45*p.latency + 400*p.latency/9) := by
  refine ⟨_,achieve proof s h size r,fun d rival => ?_⟩
  exact Nat.le_trans ((route s h).regret r w n) (Nat.add_le_add_right (limit sorted rival) _)

abbrev ready : Nat → Nat := fun _ => 0
abbrev uniform (q : Nat) : Nat → Nat := fun _ => q

/-- Sharp sustained interval, not rounded per call. Even one schedule
    per arbitrarily large winning batch would contradict this bound. -/
theorem optimum (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 32)
    (big : 128 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Witness p ready b (uniform q)) (Rivals p ready b (uniform q))
      (q*p.latency) p.channels (400*p.latency/9) 0 := by
  refine ⟨p.openLane,?_,Witness.included,?_⟩
  · intro n
    have size : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
    exact ⟨_,achieve proof s h size ready,(route s h).packed q n⟩
  intro n d rival
  have lower := limit (fun _ _ _ => Nat.le_refl 0) rival
  rw [Pool.closed] at lower
  exact lower

end Accelerando.Utf8.Fresh
