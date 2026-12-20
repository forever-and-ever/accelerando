import Accelerando.ISA.AArch64.Transcript
import Accelerando.Bounds.Channel
import Accelerando.Bounds.Unfold

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c a f i : Nat} {V S A B : Type} {x y : Input n c V}
    {s : Terms n c V S A}

def Same (s : Terms n c V S A) (x y : Input n c V) :=
  ∀ j, (s j).wire x = (s j).wire y

theorem Same.load (ok : Same s x y) (g : Read n c V S) (i : Nat) :
    Same (g.assign i s) x y := by
  intro j
  simp only [Read.assign,putPair,put]
  split
  · rfl
  split
  · rfl
  exact ok _

theorem Same.op (ok : Same s x y) (g : Gate S A)
    (hint : g.hint ((s g.extra).eval x) ((s g.other).eval x) =
      g.hint ((s g.extra).eval y) ((s g.other).eval y)) :
    Same (g.assign s) x y := by
  intro j
  rw [Gate.assign,put]
  split
  · rw [Expr.wire,Expr.wire,hint,ok,ok]
  exact ok _

theorem Same.fuse (ok : Same s x y) (g : Compound S A) :
    Same (g.assign s) x y := by
  intro j
  rw [Compound.assign,put]
  split
  · unfold Same at ok
    simp only [binary,Expr.wire,ok]
  exact ok _

structure Sync (e z : Expr n c V S Ports A) (x y : Input n c V)
    (s : Terms n c V S A) (u v : Report A B) (l r : Nat) : Prop where
  payload : l = r
  length : u.hints.length = v.hints.length
  output : e = z
  aligned : Same s x y → u.hints = v.hints → e.wire x = z.wire y

/-- A decoded prefix tells the receiver where to stop reading control
    symbols. A single hint per issuing gate fixes the tree annotations
    even if a gate is copied into many places. -/
theorem sync {r t : File S} {l h : Nat}
    (keys : Census.Code B f) (p : Code n c V S A B)
    (left : holds s x r) (right : holds s y t)
    (message : keys.pack (report x p r).choices l = keys.pack (report y p t).choices h) :
    Sync ((lower p i s).output x) ((lower p i s).output y) x y s (report x p r) (report y p t) l h := by
  induction p generalizing i s r t l h with
  | ret reg => exact ⟨message,rfl,rfl,fun ok _ => ok _⟩
  | load g next ih =>
    have step := ih (i := i+1) (l := l) (h := h) (left.load g i) (right.load g i) message
    exact ⟨step.payload,step.length,step.output,fun ok => step.aligned (ok.load g i)⟩
  | fuse g next ih =>
    have step := ih (i := i+1) (l := l) (h := h) (left.fuse g) (right.fuse g) message
    exact ⟨step.payload,step.length,step.output,fun ok => step.aligned (ok.fuse g)⟩
  | op g next ih =>
    have step := ih (i := i+1) (l := l) (h := h) (left.op g) (right.op g) message
    refine ⟨step.payload,congrArg Nat.succ step.length,step.output,fun ok eq => ?_⟩
    obtain ⟨hint,tail⟩ := List.cons.inj eq
    exact step.aligned (ok.op g (by rw [left,left,right,right,hint])) tail
  | test a b pick next ih =>
    have parts := keys.split (x := pick (r a) (r b)) (y := pick (t a) (t b))
      (u := keys.pack (report x (next (pick (r a) (r b))) r).choices l)
      (v := keys.pack (report y (next (pick (t a) (t b))) t).choices h) message
    obtain ⟨eq,suffix⟩ := parts
    rw [← eq] at suffix
    have step := ih _ (i := i+1) left right suffix
    unfold holds at left right
    simp only [lower,Program.output,report,Report.fork,left,right,← eq]
    exact ⟨step.payload,step.length,step.output,step.aligned⟩

end Accelerando.AArch64.Anvil
