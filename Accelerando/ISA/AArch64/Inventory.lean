import Accelerando.ISA.AArch64.Prefix
import Accelerando.Bounds.Unfold

namespace Accelerando.AArch64.Anvil
open Spur

abbrev Signal (n c : Nat) (V S A : Type) := Expr n c V S Ports A

variable {n c i k : Nat} {V S A B : Type} {x : Input n c V} {s : Terms n c V S A}

def includes (s : Terms n c V S A) (p : Ports) :=
  ∃ r, p ∈ (s r).exposed 0

theorem from_load (g : Read n c V S) {p : Ports} (h : includes (g.assign i s) p) :
    includes s p ∨ p.1 = i := by
  obtain ⟨r,mem⟩ := h
  have reply (b : Bool)
      (q : p ∈ (Expr.read (i,b) (s g.base) (s g.index) (g.select b) (g.take b)).exposed 0) :
      includes s p ∨ p.1 = i := by
    rw [Expr.exposed,List.mem_cons,List.mem_append] at q
    rcases q with rfl|l|r
    · exact .inr rfl
    · exact .inl ⟨_,l⟩
    exact .inl ⟨_,r⟩
  unfold Read.assign putPair put at mem
  split at mem
  · exact reply false mem
  split at mem
  · exact reply true mem
  exact .inl ⟨r,mem⟩

theorem from_op (g : Gate S A) {p : Ports} (h : includes (g.assign s) p) :
    includes s p := by
  obtain ⟨r,mem⟩ := h
  rw [Gate.assign,put] at mem
  split at mem
  · simp only [Expr.exposed,List.mem_append] at mem
    rcases mem with (a|a)|a|a <;> exact ⟨_,a⟩
  exact ⟨r,mem⟩

theorem from_fuse (g : Compound S A) {p : Ports} (h : includes (g.assign s) p) :
    includes s p := by
  obtain ⟨r,mem⟩ := h
  have binary_live (a b : Signal n c V S A) (f : S → S → S)
      (hit : p ∈ (binary g.quiet f a b).exposed 0) :
      p ∈ a.exposed 0 ∨ p ∈ b.exposed 0 := by
    simp only [binary,Expr.exposed,List.mem_append] at hit
    rcases hit with (l|l)|l|r
    · exact .inl l
    · exact .inl l
    · exact .inl l
    exact .inr r
  rw [Compound.assign,put] at mem
  split at mem
  · rcases binary_live _ _ _ mem with ll|rr
    · rcases binary_live _ _ _ ll with a|a <;> exact ⟨_,a⟩
    rcases binary_live _ _ _ rr with a|a <;> exact ⟨_,a⟩
  exact ⟨r,mem⟩

/-- Every port used by a value in a suffix comes from the incoming
    environment, a recorded load or a job outside the prefix. -/
theorem recorded (p : Code n c V S A B) {port : Ports}
    (hit : port ∈ ((lower p i s).output x).exposed 0) :
    includes s port ∨ k ≤ port.1 ∨ port.1 ∈ (skim k x p i s).loads := by
  induction p generalizing i s with
  | ret r => exact .inl ⟨r,hit⟩
  | load g next ih =>
    rw [lower] at hit
    rcases ih hit with h|late|seen
    · rcases from_load g h with earlier|same
      · exact .inl earlier
      by_cases before : i < k
      · exact .inr (.inr (by simp [skim,before,Book.load,same]))
      exact .inr (.inl (by omega))
    · exact .inr (.inl late)
    by_cases before : i < k
    · exact .inr (.inr (by simp [skim,before,Book.load,seen]))
    rw [closed (by omega)] at seen
    contradiction
  | op g next ih =>
    rw [lower] at hit
    rcases ih hit with h|late|seen
    · exact .inl (from_op g h)
    · exact .inr (.inl late)
    by_cases before : i < k
    · exact .inr (.inr (by simp [skim,before,Book.gate,seen]))
    rw [closed (by omega)] at seen
    contradiction
  | fuse g next ih =>
    rw [lower] at hit
    rcases ih hit with h|late|seen
    · exact .inl (from_fuse g h)
    · exact .inr (.inl late)
    by_cases before : i < k
    · exact .inr (.inr (by simp [skim,before,Book.gate,seen]))
    rw [closed (by omega)] at seen
    contradiction
  | test a b pick next ih =>
    rw [lower,Program.output] at hit
    rcases ih _ hit with h|late|seen
    · exact .inl h
    · exact .inr (.inl late)
    by_cases before : i < k
    · exact .inr (.inr (by simp [skim,before,Book.fork,seen]))
    rw [closed (by omega)] at seen
    contradiction

/-- Even a dead scalar load takes a place in the prefix. -/
theorem singles (p : Code n c V S A B) {e : Event n c} {r : File S} {j : Nat}
    (values : holds s x r) (hit : (run x p r).path[j]? = some e)
    (small : e.form = .single) (before : i+j < k) : i+j ∈ (skim k x p i s).loads := by
  induction p generalizing i j s r with
  | ret a =>
    cases j <;> simp [run] at hit
    subst e; contradiction
  | load g next ih =>
    simp only [skim,if_pos (show i < k by omega),Book.load,List.mem_cons]
    cases j with
    | zero => exact .inl rfl
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact .inr (ih (values.load g i) (j := j) hit (by omega))
  | op g next ih =>
    rw [skim,if_pos (by omega)]
    cases j with
    | zero =>
      have eq : g.event n c = e := Option.some.inj hit
      rw [← eq,Gate.event] at small
      split at small <;> contradiction
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact ih (values.op g) (j := j) hit (by omega)
  | fuse g next ih =>
    rw [skim,if_pos (by omega)]
    cases j with
    | zero =>
      have eq : g.event n c = e := Option.some.inj hit
      subst e; contradiction
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact ih (values.fuse g) (j := j) hit (by omega)
  | test a b pick next ih =>
    rw [skim]
    simp only [if_pos (show i < k by omega),Book.fork,values a,values b]
    cases j with
    | zero =>
      simp only [run,Execution.prepend,List.getElem?_cons_zero,Option.some.injEq] at hit
      subst e; contradiction
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact ih _ values (j := j) hit (by omega)

end Accelerando.AArch64.Anvil
