import Accelerando.Models.V3.Issue

namespace Accelerando.V3
open Joint Palette

def six : Cut Form Unit where
  deadline := 6
  first := 4
  transit _ := 0
  probes := [⟨.load,0,16⟩]
  emissions := (List.range 6).map fun i => ⟨.store,i,if i < 4 then 1 else 16⟩

def nine : Cut Form Unit where
  deadline := 9
  first := 0
  transit f := if f = .wide then 2 else 0
  tail f := if f = .vector then 1 else 0
  exception f := f == .predicate
  probes := (List.range 9).map fun i => ⟨.load,i,16⟩
  emissions := (List.range 9).map fun i => ⟨.store,i,16⟩

theorem six_valid (p : Issue) : six.Valid alphabet (backend p) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intros; rfl
  · intro f; exact Nat.zero_le _
  · intro f g; cases g <;> simp [six,backend,routes,route]
  · intro f g; cases g <;> simp [six,alphabet,role,backend,routes,route]
  apply Cut.route_of_check
  intro f
  simp only [backend]
  cases f <;> decide +kernel

theorem nine_valid (p : Issue) : nine.Valid alphabet (backend p) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro f; cases f <;> simp [alphabet,role,nine]
  · intro f; cases f <;> decide +kernel
  · intro f g; cases f <;> cases g <;> simp [nine,alphabet,role,backend,routes,route,lag]
  · intro f g; cases f <;> cases g <;> simp [alphabet,role,nine,backend,lag,routes,route]
  apply Cut.route_of_check
  intro f
  simp only [backend]
  cases f <;> decide +kernel

def loads : Form → Nat
  | .single | .pair | .wide => 1
  | _ => 0

def stores : Form → Nat
  | .store | .vectorStore | .predicate => 1
  | _ => 0

def pairs (f : Form) := if f = .pair then 1 else 0

def fast : Form → Nat
  | .single => 8
  | .pair => 16
  | _ => 0

theorem early : ∀ f s w, alphabet.role f = .probe w → s.route ∈ routes f →
    nine.early f s → w ≤ fast f := by
  rintro f ⟨t,r⟩ w
  cases f <;> simp [alphabet,role,routes,nine,Cut.early,Slot.finish,route,fast]
  all_goals rintro rfl rfl; simp

theorem input (tr : Trace) :
    work (fun f => (alphabet.role f).bytesIn) tr ≤ 16 * work loads tr := by
  rw [← work_scale]
  apply work_le
  intro f; cases f <;> decide

theorem output (tr : Trace) :
    work (fun f => (alphabet.role f).bytesOut) tr +
      7 * work (exceptional alphabet nine) tr ≤ 16 * work stores tr := by
  rw [← work_scale,← work_add,← work_scale]
  apply work_le
  intro f; cases f <;> decide

theorem earlyBytes (tr : Trace) : work fast tr ≤ 8 * (work loads tr + work pairs tr) := by
  rw [← work_add,← work_scale]
  apply work_le
  intro f; cases f <;> decide

structure Limits (p : Issue) (tr : Trace) (calls ticks : Nat) : Prop where
  busy : 0 < calls
  memory : calls * (work loads tr + work stores tr) ≤ ticks * 4
  pair : calls * work pairs tr ≤ ticks * rate p .pair
  result : calls * (work loads tr + work pairs tr) ≤ ticks * rate p .result

theorem limits {p : Issue} {tr : Trace} {batch : Train Unit} {ticks : Nat}
    (ok : Repeats (backend p).supply ((backend p).model.lower tr) ticks batch) :
    Limits p tr batch.length ticks := by
  have bound (r : Unit) (charge : Form → Nat)
      (pays : ∀ f, ∀ entry ∈ routes f, charge f ≤ meter r ⟨0,entry⟩) :
      batch.length * work charge tr ≤ ticks * rate p r :=
    Fabric.capacity r _ _ (fun _ => Nat.le_refl _) (fun f s => pays f s.route) ok
  refine ⟨ok.busy,?_,?_,?_⟩
  · rw [← work_add]
    apply bound .address
    intro f; cases f <;> decide +kernel
  · apply bound .pair
    intro f; cases f <;> decide +kernel
  rw [← work_add]
  apply bound .result
  intro f; cases f <;> decide +kernel

end Accelerando.V3
