import Accelerando.Results.Fold.Cone
import Accelerando.Models.V3.Relay

namespace Accelerando.Fold
open AArch64 Harvest Words V3 V3.Scalar Joint

variable {n time : Nat} {op : Op} {bytes : List Nat}
    {branch : Bool} {q : Behavior Tile.Entry Scalar.Trace}

/-- A causal upper certificate can be reused with a different bound.
    The experiment has one constant argument pointer. -/
structure Victory (m : V3.Issue) (n : Nat) (op : Op) (q : Behavior Tile.Entry Scalar.Trace) (time : Nat) : Prop where
  correct : Implements q (Harvest.contract n op)
  live : ∃ d : Deck n, complete op d.root ∧ valid d ∧
    ∀ x : Input n, ∃ t, q.returns (mount x) t (trace d)
  attain : (Relay.policy m).Within (Harvest.contract n op) q time

theorem Victory.duel {g : Nat} (win : Victory .ports n op q (g+6))
    (size : n = 4*g) (lo : 2 ≤ g) (hi : g ≤ 4) :
    Clock.Duel model Relay.clock (Harvest.contract n op) (eligible op n (by omega)) q (g+6) := by
  obtain ⟨d,full,ok,run⟩ := win.live
  exact ⟨win.correct,eligible_of _ win.correct run full ok,Relay.refines,win.attain,
    excludes (recovers op n) _ lo hi size⟩

def settled (m : V3.Issue) (op : Op) (time : Nat) (d : Deck n) :=
  complete op d.root && valid d && Relay.accepts m (trace d) time

def paid (op : Op) := @settled n .ports op

def check (m : V3.Issue) (n : Nat) (op : Op) (time : Nat) (branch : Bool) (code : List Nat) :=
  (readback n branch code).any (settled m op time)

def reaches := check .ports

theorem victory {m : V3.Issue} (small : n ≤ 16) (ok : check m n op time branch bytes) :
    Victory m n op (program n branch bytes) time := by
  unfold check at ok
  cases h : readback n branch bytes with
  | none => rw [h] at ok; contradiction
  | some d =>
    rw [h] at ok
    obtain ⟨right,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨full,correct⟩ := Bool.and_eq_true_iff.mp right
    have run := (verified h full).annotate trace
    refine ⟨run.toImplements,⟨d,full,correct,?_⟩,?_⟩
    · intro x
      have pre := (experiment n op small).legal x
      obtain ⟨t,tr,exec⟩ := (run.total _ pre).2
      exact ⟨t,by rwa [← run.only pre exec]⟩
    rintro _ ⟨_,_,pre,ran⟩
    rw [run.only pre ran]
    exact (Arbiter.reaches_iff (engine m) Relay.source permits _ _).mp done

end Accelerando.Fold
