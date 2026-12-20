import Accelerando.Bounds.Palette
import Accelerando.Schedule.Cut

namespace Accelerando.Palette
open Joint

structure Fabric (C R : Type) where
  supply : Supply R
  routes : C → List (Route R)
  lag : C → C → Nat := fun _ _ => 0
  release : Path C → Nat → Nat := fun _ _ => 0
  extra : Path C → Nat → List Edge := fun _ _ => []

namespace Fabric
variable {C R : Type}

def edge (m : Fabric C R) (p : Path C) (to : C) (j : Nat) : Edge :=
  {source := j, lag := (p[j]?.map fun n => m.lag n.form to).getD 0}

def job (m : Fabric C R) (p : Path C) (n : Node C) (i : Nat) : Job R :=
  ⟨m.routes n.form, n.refs.map (m.edge p n.form) ++ m.extra p i, m.release p i⟩

def model (m : Fabric C R) : Model (Path C) R where
  supply := m.supply
  lower p := p.zipIdx.map fun (n,i) => m.job p n i

variable [DecidableEq R] {m : Fabric C R} {path : Path C} {plan : Plan R}
    {n : Node C} {s : Slot R} {i : Nat} {d : Nat}

/-- A named occurrence carries the same slot through all cuts. -/
structure Run (m : Fabric C R) (path : Path C) (plan : Plan R) (d : Nat) : Prop where
  legal : Legal m.supply .single (m.model.lower path) plan
  done : Done plan d

theorem Run.size (run : m.Run path plan d) : plan.length = path.length := by
  simpa [model] using run.legal.length

theorem Run.scheduled (run : m.Run path plan d) (node : path[i]? = some n) :
    ∃ s, plan[i]? = some s := by
  have lt := (List.getElem?_eq_some_iff.mp node).choose
  rw [← run.size] at lt
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem Run.named (run : m.Run path plan d) (slot : plan[i]? = some s) :
    ∃ n, path[i]? = some n := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  rw [run.size] at lt
  exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem Run.valid (run : m.Run path plan d) (node : path[i]? = some n)
    (slot : plan[i]? = some s) :
    s.route ∈ m.routes n.form ∧ s.start < s.finish ∧ s.finish ≤ d ∧
      ∀ j ∈ n.refs, ∃ src t, path[j]? = some src ∧ plan[j]? = some t ∧
        t.finish + m.lag src.form n.form ≤ s.start := by
  obtain ⟨j,get,ok,edges⟩ := run.legal.slot slot
  simp only [model,List.getElem?_map,List.getElem?_zipIdx,node,Option.map_some,
    Nat.zero_add,Option.some.injEq] at get
  subst j
  obtain ⟨mem,_,pos⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  refine ⟨mem,by unfold Slot.finish; omega,run.done s (List.mem_iff_getElem?.mpr ⟨_,slot⟩),?_⟩
  intro k hk
  have e := edges (m.edge path n.form k)
    (List.mem_append_left _ (List.mem_map_of_mem hk))
  unfold Edge.holds at e
  simp only [edge] at e
  cases sl : plan[k]? with
  | none => simp [sl] at e
  | some t =>
    obtain ⟨src,h⟩ := run.named sl
    exact ⟨src,t,h,rfl,by simpa [h,sl,Edge.accepts] using e⟩

end Fabric

end Accelerando.Palette
