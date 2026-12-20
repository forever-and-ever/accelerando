import Accelerando.ISA.AArch64.Lower
import Accelerando.Bounds.Puncture

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c : Nat} {V S A B Y : Type} {x y : Input n c V}

structure Report (A B : Type) where
  choices : List B
  hints : List A

def Report.fork (b : B) (t : Report A B) : Report A B := {t with choices := b :: t.choices}
def Report.gate (a : A) (t : Report A B) : Report A B := {t with hints := a :: t.hints}

/-- Record only the instruction-level outcomes, once per dynamic job. -/
def report (x : Input n c V) : Code n c V S A B → File S → Report A B
  | .load g next,r => report x next (g.step x r)
  | .op g next,r => Report.gate (g.hint (r g.extra) (r g.other)) (report x next (g.step r))
  | .fuse g next,r => report x next (g.step r)
  | .test a b pick next,r =>
    let key := pick (r a) (r b)
    Report.fork key (report x (next key) r)
  | .ret _,_ => ⟨[],[]⟩

def fetched (j : Fin c) (events : List (Event n c)) :=
  events.flatMap fun e => e.rows false j ++ e.rows true j

variable (p : Code n c V S A B) (r : File S)

theorem budget (x : Input n c V) (j : Fin c) :
    let t := report x p r
    let es := (run x p r).path
    (fetched j es).length + 2*(t.choices.length + t.hints.length + 1) ≤ 2*es.length := by
  induction p generalizing r with
  | ret => simp [report,run,fetched]
  | load g next ih =>
    have cap : g.kind.width false + g.kind.width true ≤ 2 := by cases g.kind <;> decide
    have h := ih (g.step x r)
    simp only [report,run,Execution.prepend,fetched,List.flatMap_cons,List.length_append,
      List.length_cons,Read.event,Read.select,List.length_take] at h ⊢
    omega
  | op g next ih =>
    have h := ih (g.step r)
    simp [report,run,Report.gate,Execution.prepend,Gate.event,fetched] at h ⊢
    omega
  | fuse g next ih =>
    have h := ih (g.step r)
    simp [report,run,Execution.prepend,Compound.event,fetched] at h ⊢
    omega
  | test a b pick next ih =>
    have h := ih (pick (r a) (r b)) r
    simp [report,run,Report.fork,Execution.prepend,fetched] at h ⊢
    omega

theorem replay (same : ∀ j, ∀ i ∈ fetched j (run x p r).path, x j i = y j i) :
    (run x p r).value = (run y p r).value := by
  induction p generalizing r with
  | ret => rfl
  | load g next ih =>
    have step : g.step x r = g.step y r := by
      unfold Read.step
      congr 1
      funext b
      apply congrArg
      funext j
      apply List.map_congr_left
      intro i mem
      apply same
      apply List.mem_append_left
      cases b
      · exact List.mem_append_left _ mem
      exact List.mem_append_right _ mem
    simp only [run,Execution.prepend,← step]
    exact ih _ (fun j i hit => same j i (List.mem_append_right _ hit))
  | op g next ih => exact ih _ (fun j i hit => same j i (List.mem_append_right _ hit))
  | fuse g next ih => exact ih _ (fun j i hit => same j i (List.mem_append_right _ hit))
  | test a b pick next ih =>
    exact ih _ _ (fun j i hit => same j i (List.mem_append_right _ hit))

theorem inspected (j : Fin c) (varies : ∀ a : V, ∃ b, a ≠ b)
    (answer : S → Y) (useful : Puncture.Recovers (fun x => answer (run x p r).value))
    (x : Input n c V) :
    List.finRange n ⊆ fetched j (run x p r).path := by
  intro i _
  apply Classical.byContradiction
  intro no
  obtain ⟨v,change⟩ := varies (x j i)
  let y := fun k h => if k = j ∧ h = i then v else x k h
  have same := replay (y := y) p r (x := x) (by
    intro k h hit
    rw [show y k h = x k h from if_neg (by rintro ⟨rfl,rfl⟩; contradiction)])
  have eq := useful (fun _ => i) x y (by intro k h ne; simp [y,ne]) (congrArg answer same)
  exact change ((congrFun (congrFun eq j) i).trans (if_pos ⟨rfl,rfl⟩))

theorem compulsory (j : Fin c) (varies : ∀ a : V, ∃ b, a ≠ b)
    (answer : S → Y) (useful : Puncture.Recovers (fun x => answer (run x p r).value))
    (x : Input n c V) :
    let t := report x p r
    n + 2*(t.choices.length + t.hints.length + 1) ≤ 2*(run x p r).path.length := by
  have cover := inspected p r j varies answer useful x
  have seen := (List.nodup_finRange n).length_le_of_subset cover
  rw [List.length_finRange] at seen
  exact Nat.le_trans (Nat.add_le_add_right seen _) (budget p r x j)

end Accelerando.AArch64.Anvil
