import Accelerando.ISA.AArch64.Deal
import Accelerando.Bounds.Steering

namespace Accelerando.AArch64.Anvil
open Spur Mass

variable {n c i k : Nat} {V S A B : Type}
    {x y : Input n c V} {w : Weight n} {due : Ports → Nat}

/-- The time bound on an original expression pays for the corresponding
    expression on the tape. Only the latter drops steering. -/
structure Thread (x y : Input n c V) (due : Ports → Nat) (w : Weight n)
    (a : Expr n c V S Ports A) (b : Expr n c V S (Strip n) A) : Prop where
  eval : a.eval x = b.eval y
  live : a.live = b.live
  serves : b.served y (face n c)
  tariff : (b.wire y).Paid id w (a.ready due)
  hidden : ∀ p ∈ b.exposed 0, ∀ i ∈ p, w i ≤ 2^(a.ready due)

def Ribbon (x y : Input n c V) (due : Ports → Nat) (w : Weight n)
    (s : Terms n c V S A) (d : Deck n c V S A) :=
  ∀ j, Thread x y due w (s j) (d j)

namespace Thread
variable {a b u v : Expr n c V S Ports A} {l r h g : Expr n c V S (Strip n) A}

theorem op (left : Thread x y due w a l) (right : Thread x y due w b r)
    (aux : Thread x y due w u h) (guard : Thread x y due w v g)
    (hint : S → S → A) (f : S → S → A → S) :
    Thread x y due w (.gate a b u v hint f) (.gate l r h g hint f) := by
  have side (t : Nat) (early : u.ready due ≤ t) (ready : v.ready due ≤ t) :
      ∀ p ∈ h.exposed 0 ++ g.exposed 0, ∀ i ∈ p, w i ≤ 2^t :=
    List.forall_mem_append.mpr ⟨fun p m i z => Nat.le_trans (aux.hidden p m i z)
      (Nat.pow_le_pow_right (by decide) early),
      fun p m i z => Nat.le_trans (guard.hidden p m i z)
        (Nat.pow_le_pow_right (by decide) ready)⟩
  constructor
  · simp only [Expr.eval,left.eval,right.eval,aux.eval,guard.eval]
  · simp only [Expr.live,left.live,right.live,aux.live,guard.live]
  · exact ⟨left.serves,right.serves,aux.serves,guard.serves⟩
  · rw [Expr.ready,Expr.wire]
    exact ⟨_,Nat.lt_succ_self _,left.tariff.later (by omega),right.tariff.later (by omega),
      side _ (by omega) (by omega)⟩
  rw [Expr.exposed,Expr.ready,List.forall_mem_append]
  refine ⟨side _ (by omega) (by omega),List.forall_mem_append.mpr ?_⟩
  exact ⟨fun p m i z => Nat.le_trans (left.hidden p m i z)
    (Nat.pow_le_pow_right (by decide) (by omega)),fun p m i z => Nat.le_trans
    (right.hidden p m i z) (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem fuse (left : Thread x y due w a l) (right : Thread x y due w b r) (q : A) (f : S → S → S) :
    Thread x y due w (binary q f a b) (binary q f l r) :=
  left.op right left left _ _

end Thread

variable {s : Terms n c V S A} {d : Deck n c V S A}

theorem Ribbon.op (z : Ribbon x y due w s d) (g : Gate S A) :
    Ribbon x y due w (g.assign s) (g.assign d) := by
  intro j
  simp only [Gate.assign,put]
  split
  · exact (z _).op (z _) (z _) (z _) _ _
  exact z _

theorem Ribbon.fuse (z : Ribbon x y due w s d) (g : Compound S A) :
    Ribbon x y due w (g.assign s) (g.assign d) := by
  intro j
  simp only [Compound.assign,put]
  split
  · exact ((z _).fuse (z _) _ _).fuse ((z _).fuse (z _) _ _) _ _
  exact z _

def Funds (w : Weight n) (due : Ports → Nat) (k i : Nat) (l : Load) :=
  ∀ b, packet w id (l.page n k b) ≤ 2^(due (i,b))

def Funded (w : Weight n) (due : Ports → Nat) : Nat → List (Nat × Load) → Prop
  | _,[] => True
  | k,(i,l)::xs => Funds w due k i l ∧ Funded w due (l.next k) xs

theorem Ribbon.draw {p : Code n c V S A B} {r : File S} {g : Read n c V S}
    (line : Ribbon x y due w s d) (values : holds s x r)
    (closed : g.Sealed) (stock : Reel x y (.load g p) r k) (paid : Funds w due k i g.kind)
    (blank : S) :
    Ribbon x y due w (g.assign i s) (g.draw d blank k) := by
  have both (b) : Thread (A := A) x y due w
      (.read (i,b) (s g.base) (s g.index) (g.select b) (g.take b))
      (.read (g.kind.page n k b) (.lit blank) (.lit blank) (fun _ _ _ => g.kind.page n k b) (g.take b)) := by
    constructor
    · rw [Expr.eval,Expr.eval,values,values,closed b (r g.base) (r g.index) blank blank]
      exact congrArg (g.take b blank blank) (funext (stock.pop.1 b))
    · rfl
    · exact ⟨rfl,trivial,trivial⟩
    · rw [Expr.wire,Expr.ready]
      exact Nat.le_trans (paid b) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    simp only [Expr.exposed,List.append_nil,List.forall_mem_singleton,Expr.ready]
    intro u mem
    exact Nat.le_trans (Spur.contains (seen := id) mem)
      (Nat.le_trans (paid b) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
  intro j
  simp only [Read.assign,Read.draw,putPair,put]
  split
  · exact both _
  split
  · exact both _
  exact line _

end Accelerando.AArch64.Anvil
