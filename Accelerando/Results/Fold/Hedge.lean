import Accelerando.Core.Portfolio
import Accelerando.Results.Fold.Match
import Accelerando.Results.Fold.Online
import Accelerando.Models.V3.Collision
import Accelerando.Models.V3.Triple

namespace Accelerando.Fold.Hedge
open AArch64 Harvest Words

def size : Size := ⟨4,by decide,by decide⟩

def three (op : Op) (code : List Nat) (time : Nat) :=
  (readback 16 true code).any fun d => complete op d.root && valid d && V3.Triple.reaches (trace d) time

def accepts (op : Op) (bytes : List Nat) (four cap : Nat) :=
  header size bytes ∧ ∀ odd,
    let code := arm size bytes (pc size odd)
    aligned odd code ∧ reaches 16 op four true code ∧ three op code cap

instance {op : Op} {bytes : List Nat} {u v : Nat} : Decidable (accepts op bytes u v) := by
  unfold accepts header; infer_instance

variable {op : Op} {bytes : List Nat} {u v : Nat}

theorem wins (ok : three op bytes v) :
    V3.Triple.policy.Within (Harvest.contract 16 op) (program 16 true bytes) v ∧
    ∃ code, body bytes = some code ∧ ∀ x,
      let out := Anvil.run x (Translate.branch 16 true code) Tile.caller.x
      out.value = result op x ∧ V3.Anvil.Arrival .ports 3 out.path v := by
  unfold three at ok
  cases hit : readback 16 true bytes with
  | none => rw [hit] at ok; contradiction
  | some deck =>
    rw [hit] at ok
    obtain ⟨facts,paid⟩ := Bool.and_eq_true_iff.mp ok
    have full := (Bool.and_eq_true_iff.mp facts).1
    have path := (verified hit full).annotate trace
    have cost := (V3.Triple.timed _ _).mp paid
    constructor
    · rintro _ ⟨_,_,pre,ran⟩
      rw [path.only pre ran]
      exact cost
    obtain ⟨code,decode,asm⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨plan,place,quota,served⟩ := V3.Triple.booking cost
    refine ⟨code,decode,fun x => ?_⟩
    obtain ⟨value,legal,ready⟩ := Translate.reuse asm full place x
    exact ⟨value,_,legal,quota,ready,served⟩

/-- The two placements cover the same branch, not two
    independently chosen implementations of the same math. -/
def Enters (op : Op) (bytes : List Nat) (u v : Nat) :=
  ∃ code, body bytes = some code ∧ ∀ x,
    let out := Anvil.run x (Translate.branch 16 true code) Tile.caller.x
    out.value = result op x ∧ V3.Anvil.Arrival .ports 4 out.path u ∧
      V3.Anvil.Arrival .ports 3 out.path v

structure Results (op : Op) (bytes : List Nat) (u v : Nat) : Prop where
  correct : Implements (run size bytes) (Harvest.contract 16 op)
  full : V3.Relay.clock.Within (Harvest.contract 16 op) (run size bytes) u
  reduced : V3.Triple.policy.Within (Harvest.contract 16 op) (run size bytes) v
  transported : ∀ odd, Enters op (arm size bytes (pc size odd)) u v

theorem dispatch (ok : accepts op bytes u v) : Results op bytes u v := by
  have four := fun k => victory (m := .ports) size.small (ok.2 k).2.1
  have cap := fun k => wins (ok.2 k).2.2
  constructor
  · refine Behavior.dispatch (fun _ => Harvest.contract 16 op) ?_
    intro s pre
    exact ⟨_,s,(),enters ok.1 s,(four (bit s)).correct,pre,fun _ h => h⟩
  · rintro _ ⟨s,t,pre,k,m,a,b,hit,ran,rfl⟩
    rw [enters ok.1] at hit
    cases hit
    exact (four (bit s)).attain _ ⟨_,_,pre,ran⟩
  · rintro _ ⟨s,t,pre,k,m,a,b,hit,ran,rfl⟩
    rw [enters ok.1] at hit
    cases hit
    exact (cap (bit s)).1 _ ⟨_,_,pre,ran⟩
  intro odd
  obtain ⟨code,dec,a⟩ := Translate.attained (m := .ports) (ok.2 odd).2.1
  obtain ⟨other,also,b⟩ := (cap odd).2
  cases Option.some.inj (dec.symm.trans also)
  exact ⟨code,dec,fun x => ⟨(a x).1,(a x).2,(b x).2⟩⟩

/-- Worst-case time pairs for a single program, allowing all
    intermediate data types and a different calendar on each run. -/
def Feasible (op : Op) (u v : Nat) :=
  ∃ (S : Type) (p : V3.Anvil.Machine 16 S (Fin 8) (Fin 2))
    (initial : Anvil.File S) (answer : S → Word), ∀ x,
    let out := Anvil.run x p initial
    answer out.value = result op x ∧ V3.Anvil.meets .ports out.path u ∧
      V3.Anvil.triad out.path v

theorem lower (h : Feasible op u v) : V3.Anvil.pair u v := by
  obtain ⟨_,p,r,out,proof⟩ := h
  obtain ⟨x,no⟩ := V3.Anvil.collision (recovers op 16) p r out (fun x => (proof x).1)
  exact no u v (proof x).2.1 (proof x).2.2

theorem upper {i j : Nat} (hit : Results op bytes i j) (first : i ≤ u) (second : j ≤ v) :
    Feasible op u v := by
  obtain ⟨code,_,all⟩ := hit.transported false
  refine ⟨Word,Translate.branch 16 true code,Tile.caller.x,id,fun x => ?_⟩
  obtain ⟨a,b,c⟩ := all x
  exact ⟨a,V3.Anvil.later b.completion first,V3.Anvil.triad.later c.three second⟩

structure Frontier (op : Op) (rake brace : List Nat) : Prop where
  left : Results op rake 10 12
  right : Results op brace 11 11
  exact : ∀ u v, Feasible op u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)

theorem optimal {rake brace : List Nat} (a : accepts op rake 10 12)
    (b : accepts op brace 11 11) : Frontier op rake brace := by
  refine ⟨dispatch a,dispatch b,fun u v => ⟨fun h => ?_,?_⟩⟩
  · have := lower h
    unfold V3.Anvil.pair at this
    omega
  rintro (⟨hu,hv⟩|⟨hu,hv⟩)
  · exact upper (dispatch a) hu hv
  exact upper (dispatch b) hu hv

theorem choice {rake brace : List Nat} (h : Frontier op rake brace) :
    Portfolio.Least (Feasible op) (Portfolio.regret 10 11) 1 ∧
    Portfolio.Least (Feasible op) (Portfolio.ratio 10 11) 120 ∧
    Portfolio.Least (Feasible op) max 11 :=
  Portfolio.losses (a := 10) (b := 12) (c := 11) (d := 11) h.exact

end Accelerando.Fold.Hedge
