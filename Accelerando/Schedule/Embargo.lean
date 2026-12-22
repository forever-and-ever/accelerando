import Accelerando.Schedule.Duel
import Accelerando.Bounds.Embargo

namespace Accelerando.Joint.Service
variable {X Y R : Type} {cap : Supply R} {js : X → List (Job R)} {pay : X → Plan R}
    {xs : List X} {d lead lag : Nat}

/-- Only count jobs issued after a visibility boundary. -/
def mature (a : Nat) (p : Plan R) := p.filter (fun s => decide (a ≤ s.start))

theorem mature_after {a : Nat} {p : Plan R} (ok : From a p) : mature a p = p :=
  List.filter_eq_self.mpr fun s m => decide_eq_true (ok s m)

theorem headstart (w : Nat) (release charge : X → Nat) (s : Nat)
    (busy : xs ≠ []) :
    finish w (fun x => release x+s) charge 0 xs =
      finish w release charge 0 xs + s*w := by
  have shift (ys : List X) (b : Nat) :
      finish w (fun x => release x+s) charge (b+s*w) ys =
        finish w release charge b ys + s*w := by
    induction ys generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [finish,finish,← ih]
      unfold beginAt
      rw [Nat.add_mul]
      congr 1
      omega
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [finish,finish,← shift]
    simp [beginAt,Nat.add_mul];congr 1;omega

variable [DecidableEq R] {g : Stage Y R} {clock : Y → Nat}

theorem stagger (unit : R) (view : X → Y) (ok : Batch cap js pay xs d)
    (pos : 0 < g.width) (rate : ∀ i, cap unit i ≤ g.width)
    (sorted : Ordered clock (xs.map view)) (busy : xs ≠ [])
    (trail : ∀ x ∈ xs, Clearance unit lag (pay x))
    (due : ∀ x ∈ xs, 0 < g.cost (view x) ∧ g.cost (view x) ≤
        demand (meter unit) (mature (clock (view x) + lead) (pay x))) :
    g.target clock (xs.map view) + lead + lag ≤ d := by
  let release := clock ∘ view
  let late := fun x => mature (release x + lead) (pay x)
  have sub : (xs.flatMap late).Sublist (xs.flatMap pay) := by
    clear sorted ok busy trail due
    induction xs with
    | nil => exact .slnil
    | cons x xs ih => exact List.Sublist.append List.filter_sublist ih
  have order : Ordered (fun x => release x + lead) xs := by
    rw [Ordered,List.pairwise_map] at sorted
    exact sorted.imp fun h => Nat.add_le_add_right h _
  have cut := crossing g.width _ (g.cost ∘ view) id unit
    (ok.pooled.thin (footprint_sublist sub _))
    (d:=d) (fun s m => ok.done s (sub.subset m))
    (fun i => by simpa only [id,Nat.succ_mul] using Nat.add_le_add_left (rate i) (i*g.width))
    order (fun _ _ _ m => of_decide_eq_true (List.mem_filter.mp m).2)
    (lag:=lag) (fun x m _ h => trail x m _ (List.mem_filter.mp h).1) due
  simp only [id_eq,Function.id_comp] at cut
  rw [headstart _ release _ lead busy,← map _ clock] at cut
  have bound : 0 < finish g.width clock g.cost 0 (xs.map view) := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.map_cons,finish]
      exact Nat.lt_of_lt_of_le (Nat.add_pos_right _ (due x List.mem_cons_self).1) (endAfter ..)
  have needed : lead*g.width < (d-lag)*g.width :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left bound) cut
  have h := Nat.lt_of_mul_lt_mul_right needed
  have top : finish g.width clock g.cost 0 (xs.map view) ≤ (d-lag-lead)*g.width := by
    rw [Nat.sub_mul];omega
  rw [Stage.target,Stage.bound]
  have final := (Nat.div_lt_iff_lt_mul pos).mpr
    (show finish g.width clock g.cost 0 (xs.map view) + (g.width-1) <
      (d-lag-lead+1)*g.width by rw [Nat.succ_mul];omega)
  omega

end Accelerando.Joint.Service
