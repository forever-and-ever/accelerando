import Accelerando.ISA.AArch64.Anvil

namespace Accelerando.AArch64.Anvil
open Spur

abbrev Terms (n c : Nat) (V S A : Type) := File (Expr n c V S Ports A)

variable {n c : Nat} {V S A B : Type} {x : Input n c V} {p : Code n c V S A B}

def Read.assign (r : Read n c V S) (atJob : Nat) (s : Terms n c V S A) :=
  putPair r.dst (fun b =>
    Expr.read (atJob,b) (s r.base) (s r.index) (r.select b) (r.take b)) s

def Gate.assign (g : Gate S A) (s : Terms n c V S A) :=
  put g.dst (Expr.gate (s g.left) (s g.right) (s g.extra) g.hint g.compute) s

/-- Eliminate mutable registers. Only forks survive as control. -/
def lower : Code n c V S A B → Nat → Terms n c V S A → Program n c V S Ports A B
  | .load r next,i,s => lower next (i+1) (r.assign i s)
  | .op g next,i,s => lower next (i+1) (g.assign s)
  | .test reg pick next,i,s => .fork (s reg) pick (fun b => lower (next b) (i+1) s)
  | .ret reg,_,s => .emit (s reg)

def holds (s : Terms n c V S A) (x : Input n c V) (r : File S) :=
  ∀ i, (s i).eval x = r i

variable {r : File S} {s : Terms n c V S A}

theorem holds.load (ok : holds s x r) (g : Read n c V S) (i : Nat) :
    holds (g.assign i s) x (g.step x r) := by
  intro t
  unfold holds at ok
  simp only [Read.assign,Read.step,putPair,put,Read.event]
  split
  · simp only [Expr.eval,ok]
  split <;> simp only [Expr.eval,ok]

theorem holds.op (ok : holds s x r) (g : Gate S A) :
    holds (g.assign s) x (g.step r) := by
  intro t
  unfold holds at ok
  simp only [Gate.assign,Gate.step,put]
  split <;> simp only [Expr.eval,ok]

theorem simulate (ok : holds s x r) (p : Code n c V S A B) (i : Nat) :
    (lower p i s).run x = (run x p r).value := by
  induction p generalizing s r i with
  | ret reg => exact ok reg
  | load g next ih => exact ih (ok.load g i) _
  | op g next ih => exact ih (ok.op g) _
  | test reg pick next ih =>
    simp only [lower,Program.run,Program.output,run,Execution.prepend]
    rw [ok reg]
    exact ih _ ok _

def compile (p : Code n c V S A B) (s : File S) := lower p 0 (Expr.lit ∘ s)

theorem correct (p : Code n c V S A B) (s : File S) (x : Input n c V) :
    (compile p s).run x = (run x p s).value :=
  simulate (fun _ => rfl) p 0

end Accelerando.AArch64.Anvil
