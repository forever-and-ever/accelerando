import Accelerando.Results.Bitset.Placement
import Accelerando.Schedule.Endpoints

namespace Accelerando.Bitset.Spatial
open Joint V3 Palette V3.Packets

def busy (p : Phase) (n : Nat) :=
  (List.range 8).any fun i => n ≤ Packet.tally (color p) (.bank i) tags

inductive Class where
  | clear | double | triple
  deriving DecidableEq, Repr

def tier (p : Phase) := if busy p 3 then Class.triple else if busy p 2 then .double else .clear

def Class.calls : Class → Nat
  | .clear => 3
  | _ => 1

def Class.period : Class → Nat
  | .clear => 4
  | .double => 2
  | .triple => 3

def machine (i : V3.Issue) (p : Phase) := Packets.model i (color p)

variable {p : Phase} {i : V3.Issue} {q : Behavior Entry Track} {tr : Track}
    {t : Entry} {d : Nat}
    (allowed : admits p q) (ok : Implements q (slice p))
    (ran : q.returns ((trial p).start full) t tr)

include allowed ok ran in
theorem latency (hit : (machine i p).clock.meets tr d) : 7 ≤ d := by
  have weak := (strip i (color p)).latency tr d hit
  obtain ⟨_,l,law,_,_,replay⟩ := allowed _ _ ran
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨ps,legal,_,done⟩ := ((core i).model.onTrace Packets.Trace.ops).clock.later weak
    (show d ≤ 6 by omega)
  have run : (core i).Run tr.ops ps six.deadline := ⟨legal,done⟩
  have need := Cut.required (six_bound i) run law (fun _ => rfl) (trial p) ok replay unique
    (fun k _ => variety rfl k)
  have paid : keys.length ≤ 48 := Nat.le_trans need (Cut.fewKeys (six_bound i) run law)
  rw [size] at paid
  contradiction

include allowed ok ran in
theorem interval (hit : (machine i p).clock.meets tr d) {per : Nat} {batch : Train V3.Unit}
    (rep : Repeats (machine i p).supply ((machine i p).lower tr) per batch) :
    (tier p).period * batch.length ≤ per * (tier p).calls ∧
    (d ≤ 9 → i = .ports → 2 * batch.length ≤ per) := by
  obtain ⟨_,l,law,paid,init,replay⟩ := allowed _ _ ran
  obtain ⟨ps,legal,_,done⟩ := (strip i (color p)).latency tr d hit
  have run : (core i).Run tr.ops ps d := ⟨legal,done⟩
  have includeTags := Sites.covered (force p) paid run law init ok replay
  have capacity (n : Nat) (h : busy p n) : n * batch.length ≤ per := by
    obtain ⟨bank,_,count⟩ := List.any_eq_true.mp h
    have limit : batch.length * Packet.tally (color p) (.bank bank) tags ≤ per * 1 :=
      Packet.capacity (by decide +kernel : tags.Nodup) includeTags (.bank bank) 1
        (m := Packets.base i) (color := color p) (fun _ => Nat.le_refl _) rep
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (of_decide_eq_true count)) (by simpa using limit)
  have change (j : Cell) (_ : j ∈ cells) :
      (trial p).extract ((trial p).start full) j ≠ difference full j := by
    rw [old]
    simp [difference,full]
  obtain ⟨read,write⟩ := run.traffic law init ok replay unique (fun k _ => essential k)
    (List.nodup_finRange 32) change
  rw [List.length_finRange] at write
  obtain ⟨other,len,repeating⟩ := (strip i (color p)).train tr per batch rep
  obtain ⟨load,store,result⟩ := memory repeating
  rw [len] at load store result
  have src := V3.input tr.ops
  have dst := V3.output tr.ops
  constructor
  · unfold tier
    split
    · rename_i jam
      simpa [Class.period,Class.calls] using capacity _ jam
    split
    · rename_i jam
      simpa [Class.period,Class.calls] using capacity _ jam
    have lower : 4 * batch.length ≤ per * 3 := by
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (show 4 ≤ work loads tr.ops by rw [size] at read; omega)) load
    exact lower
  intro short h
  subst i
  change batch.length * (work loads tr.ops + work pairs tr.ops) ≤ per * 4 at result
  by_cases many : 4 ≤ work stores tr.ops
  · have := Nat.le_trans (Nat.mul_le_mul_left batch.length many) store
    omega
  have nineRun : (core .ports).Run tr.ops ps nine.deadline :=
    ⟨legal,fun s mem => Nat.le_trans (done _ mem) short⟩
  have same : ∃ v, ∀ j, l.initial j = v := ⟨0xaa,fun j => (congrFun init j).trans (old p _ j)⟩
  have spill := Cut.spill (nine_bound .ports) nineRun law rfl same (trial p) ok replay fast early
  have count := collective rfl (by omega) spill
  have := earlyBytes tr.ops
  have need : 8 ≤ work loads tr.ops + work pairs tr.ops := by omega
  have := Nat.le_trans (Nat.mul_le_mul_left batch.length need) result
  omega

end Accelerando.Bitset.Spatial
