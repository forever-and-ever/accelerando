import Accelerando.ISA.Spur

namespace Accelerando.Spur

variable {n c d k : Nat} {V S P A B : Type}
    {x y : Input n c V} {q : Program n c V S P A B} {due : P → Nat}

namespace Expr
def ready (due : P → Nat) : Expr n c V S P A → Nat
  | .lit _ => 0
  | .read p a b .. => max (due p) (max (a.ready due) (b.ready due) + 4)
  | .gate l r aux g .. => max (max (l.ready due) (r.ready due)) (max (aux.ready due) (g.ready due)) + 1

theorem floor (due : P → Nat) (t : Expr n c V S P A) (active : t.live) :
    4 ≤ t.ready due := by
  induction t with
  | lit => contradiction
  | read => rw [ready]; omega
  | gate l r aux g h f left right extra other =>
    simp only [live,Bool.or_eq_true] at active
    rw [ready]
    rcases active with ((a|a)|a)|a
    · have := left a; omega
    · have := right a; omega
    · have := extra a; omega
    have := other a; omega

end Expr

namespace Program

/-- Serial resolution, not serial execution. Nothing stalls a predicted
    probe in the next block while its controlling fork is unresolved. -/
def finish (x : Input n c V) (due : P → Nat) :
    Program n c V S P A B → Nat → Nat
  | .emit e, t => max (t+1) (e.ready due)
  | .fork e g f next, t => (next (f (e.eval x) (g.eval x))).finish x due (max t (max (e.ready due) (g.ready due)) + 1)

def path (x : Input n c V) : Program n c V S P A B → List B
  | .emit _ => []
  | .fork e g f next =>
    let b := f (e.eval x) (g.eval x)
    (if e.live || g.live then [b] else []) ++ (next b).path x

theorem budget (q : Program n c V S P A B) (x : Input n c V) (due : P → Nat) (t : Nat) :
    (q.output x).ready due ≤ q.finish x due t ∧
    (q.path x).length + t + 1 ≤ q.finish x due t ∧
    ((q.path x).length ≠ 0 → (q.path x).length + 5 ≤ q.finish x due t) := by
  induction q generalizing t with
  | emit => simp [path,finish,output]; omega
  | fork e g f next ih =>
    obtain ⟨endAt,serial,late⟩ := ih (f (e.eval x) (g.eval x)) (max t (max (e.ready due) (g.ready due)) + 1)
    refine ⟨endAt,?_⟩
    simp only [finish,path,List.length_append]
    by_cases live : (e.live || g.live) = true
    · have start : 4 ≤ max (e.ready due) (g.ready due) := by
        rcases Bool.or_eq_true_iff.mp live with l|r
        · have := e.floor due l; omega
        have := g.floor due r; omega
      simp only [if_pos live,List.length_cons,List.length_nil]
      omega
    simp only [if_neg live,List.length_nil,Nat.zero_add]
    exact ⟨by omega,late⟩

variable [Inhabited B]

def key (q : Program n c V S P A B) (x : Input n c V) (k : Nat) :=
  fun i : Fin k => (q.path x)[i.val]?.getD default

/-- Padding costs no terminator. Whenever a symbol is needed, both
    executions have reached the very same data-dependent fork. -/
theorem selected (len : (q.path x).length ≤ k) (same : q.key x k = q.key y k) :
    q.output x = q.output y := by
  induction q generalizing k with
  | emit => rfl
  | fork e g f next ih =>
    simp only [output]
    by_cases live : (e.live || g.live) = true
    · cases k with
      | zero => simp [path,live] at len
      | succ k =>
        have first := congrFun same 0
        simp [key,path,live] at first
        rw [← first]
        apply ih _ (k := k)
        · simpa [path,live] using len
        funext i
        have tail := congrFun same i.succ
        simpa [key,path,live,← first] using tail
    have quiet : e.live = false ∧ g.live = false := by simpa using live
    have eq := e.fixed x y quiet.1
    have other := g.fixed x y quiet.2
    rw [← eq,← other]
    refine ih _ (k := k) ?_ ?_
    · simpa [path,quiet.1,quiet.2] using len
    funext i
    simpa [key,path,quiet.1,quiet.2,← eq,← other] using congrFun same i

end Program
end Accelerando.Spur
