import Accelerando.Schedule.Appointments

namespace Accelerando.Joint
variable {X Y Z R : Type}

namespace Batch

/-- Replace a public key by refinement data without changing a single
    occupied slot. No injectivity condition: list occurrences are jobs. -/
theorem bind [DecidableEq R] {cap : Supply R} {js : X → List (Job R)} {plan : X → Plan R}
    {objs : Z → List (Job R)} {place : Z → Plan R} {ys : List Y} {see : Y → X} {d : Nat}
    (b : Batch cap js plan (ys.map see) d) (choose : Y → Z)
    (same : ∀ y, objs (choose y) = js (see y))
    (cost : ∀ y, place (choose y) = plan (see y)) :
    Batch cap objs place (ys.map choose) d := by
  have eq : (ys.map choose).flatMap place = (ys.map see).flatMap plan := by
    rw [List.flatMap_map,List.flatMap_map]
    exact congrArg (fun f => ys.flatMap f) (funext cost)
  refine ⟨?_,by rw [eq];exact b.pooled,by rw [eq];exact b.done⟩
  intro z m
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  rw [same,cost]
  exact b.localFit _ (List.mem_map_of_mem h)

end Batch

namespace Service

def view (f : Y → X) (y : Nat × Y) := (y.1,f y.2)

theorem refineBook (w : Nat) (release charge : X → Nat) (f : Y → X)
    (a : Nat) (ys : List Y) :
    book w release charge a (ys.map f) =
      (book w (release ∘ f) (charge ∘ f) a ys).map (view f) := by
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,book,ih]
    rfl

end Service
end Accelerando.Joint
