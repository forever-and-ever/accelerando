import Accelerando.Results.Fold.Homogeneous
import Accelerando.Models.V3.Recovery

namespace Accelerando.Fold
open AArch64 Harvest Words V3.Scalar

variable {n : Nat} {op : Op} {bytes : List Nat} {d : Deck n}

def wire : Expr n → Wire
  | .read k => .tap k.2 []
  | .binary _ a b => .join (wire a) (wire b) 0 []

def trace (d : Deck n) : Trace where
  path := d.events.map Event.node
  script :=
    {answer := wire d.root
     choices := if d.events.head?.any (fun e => e.node.form == .choice) then [(0,.fixed)] else []
     exit := d.events.length-1}

def observed (d : Deck n) (p : Harvest.Port) : List (Fin n) :=
  let cap := width (formAt (trace d).path p.1) p.2
  let rows := (d.events[p.1]?.map Event.rows).getD []
  (rows.drop p.2.toNat).take (min 1 cap)

def valid (d : Deck n) :=
  (leaves d.root).all fun k => decide (k.1 ∈ observed d k.2)

theorem fits (d : Deck n) : Width (trace d).path (fun _ => observed d) := by
  intro _ p
  change (observed d p).length ≤ _
  simp only [observed,List.length_take]
  omega

theorem changes {x y : Input n} {e : Expr n}
    (correct : ∀ k ∈ leaves e, k.1 ∈ observed d k.2)
    (ne : evaluate x e ≠ evaluate y e) :
    (wire e).Rift ((account (trace d) (fun _ => observed d)).moved x y) (wire e) := by
  induction e with
  | read k =>
    left
    by_cases eq : ∀ j, x j k.1 = y j k.1
    · change pack (fun j => x j k.1) ≠ pack (fun j => y j k.1) at ne
      exact False.elim (ne (congrArg pack (funext eq)))
    obtain ⟨j,diff⟩ := Classical.not_forall.mp eq
    exact ⟨j,k.1,correct _ List.mem_cons_self,diff⟩
  | binary p a b left right =>
    change mix p (evaluate x a) (evaluate x b) ≠ mix p (evaluate y a) (evaluate y b) at ne
    rw [wire]
    by_cases l : evaluate x a = evaluate y a
    · refine .inr (.inr (right (fun k mem => correct k (List.mem_append_right _ mem)) ?_))
      intro r
      exact ne (congr (congrArg (mix p) l) r)
    exact .inr (.inl (left (fun k mem => correct k (List.mem_append_left _ mem)) l))

def program (n : Nat) (branch : Bool) (bytes : List Nat) := (machine n branch bytes).annotate trace
def eligible (op : Op) (n : Nat) (small : n ≤ 16) := accounts (experiment n op small)

variable {q : Behavior Tile.Entry Trace} {small : n ≤ 16}

noncomputable def sample (small : n ≤ 16) (op : Op)
    (runs : ∀ x : Input n, ∃ t, q.returns (mount x) t (trace d)) :
    Sample (experiment n op small) q where
  final x := Classical.choose (runs x)
  tr _ := trace d
  seen _ _ := observed d
  occurs x := Classical.choose_spec (runs x)
  width _ := fits d

theorem rift (ok : Implements q (Harvest.contract n op))
    (runs : ∀ x : Input n, ∃ t, q.returns (mount x) t (trace d))
    (full : complete op d.root) (ledger : valid d) (x y : Input n)
    (ne : (experiment n op small).extract ((sample small op runs).final x) ≠
          (experiment n op small).extract ((sample small op runs).final y)) :
    (wire d.root).Rift ((account (trace d) (fun _ => observed d)).moved x y) (wire d.root) := by
  refine changes (fun k mem => of_decide_eq_true (List.all_eq_true.mp ledger k mem)) ?_
  rw [(sample small op runs).right ok x,(sample small op runs).right ok y,
      ← evaluated x full,← evaluated y full] at ne
  exact ne

theorem eligible_of (small : n ≤ 16)
    (ok : Implements q (Harvest.contract n op))
    (runs : ∀ x : Input n, ∃ t, q.returns (mount x) t (trace d))
    (full : complete op d.root) (ledger : valid d) :
    eligible op n small q :=
  ⟨⟨sample small op runs,fun x y ne _ =>
    .inl (rift (small := small) ok runs full ledger x y ne)⟩⟩

end Accelerando.Fold
