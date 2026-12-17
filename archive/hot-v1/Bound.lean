import Flint

namespace Rebuild
open Flint

abbrev Octet := BitVec 8
abbrev Memory := Nat → Octet

def rebuild (x : Memory) (i : Nat) :=
  x i ^^^ x (4096+i) ^^^ x (8192+i) ^^^ x (12288+i)

/-- Each read transfer may gather 32 arbitrary bytes, even far apart.
Observe fewer by duplicating addresses or ignoring the unwanted data. -/
abbrev Beat := Fin 32 → Nat

def probes (beats : List Beat) := beats.flatMap List.ofFn

inductive Action (S : Type) where
  | stop (out : Memory)
  | ask (beats : List Beat) (op : Op) (next : List Octet → S)

-- No bound on private state, arithmetic, additional instructions or
-- branching. The next action can use all earlier memory observations.
inductive Exec {S : Type} (step : S → Action S) (x : Memory) :
    S → List Nat → List Op → Memory → Prop where
  | stop {s out} : step s = .stop out → Exec step x s [] [] out
  | ask {s beats op f rest ops out} : step s = .ask beats op f →
      Exec step x (f ((probes beats).map x)) rest ops out →
      Exec step x s (probes beats ++ rest) ({op with reads := beats.length}::ops) out

variable {S : Type} {step : S → Action S} {s : S} {x y : Memory}
  {ids ids' : List Nat} {ops ops' : List Op} {out out' : Memory}

def Solves (step : S → Action S) (s : S) :=
  ∀ x, ∃ ids ops out, Exec step x s ids ops out ∧ ∀ i < 4096, out i = rebuild x i

theorem replay (a : Exec step x s ids ops out) (b : Exec step y s ids' ops' out')
    (same : ∀ i ∈ ids, x i = y i) : out = out' := by
  induction a generalizing ids' ops' out' with
  | stop h =>
    cases b with
    | stop g => rw [g] at h; exact (Action.stop.inj h).symm
    | ask g _ => rw [g] at h; contradiction
  | @ask s beats op f rest tail out h _ ih =>
    cases b with
    | stop g => rw [g] at h; contradiction
    | ask g more =>
      rw [h] at g
      obtain ⟨rfl, rfl, rfl⟩ := Action.ask.inj g
      have eq : (probes beats).map x = (probes beats).map y := List.map_congr_left
        (fun i hi => same i (List.mem_append_left _ hi))
      apply ih
      · rw [eq]; exact more
      · exact fun i hi => same i (List.mem_append_right _ hi)

private theorem probeCount (beats : List Beat) : (probes beats).length = beats.length * 32 := by
  induction beats with
  | nil => rfl
  | cons a l ih =>
    unfold probes at *
    simp [ih, Nat.add_mul]

private theorem accounted (a : Exec step x s ids ops out) (start : Clock) :
    (ops.foldl Flint.step start).loads * 32 = start.loads * 32 + ids.length := by
  induction a generalizing start with
  | stop => simp
  | ask _ _ ih =>
    rw [List.foldl_cons, ih, List.length_append, probeCount]
    simp only [Flint.step]
    omega

private theorem essential (x : Memory) (n : Nat) (hn : n < 16384) :
    ∃ i < 4096, rebuild x i ≠ rebuild (fun k => if k = n then x k ^^^ 1 else x k) i := by
  let i := n % 4096
  have cases : n = i ∨ n = 4096+i ∨ n = 8192+i ∨ n = 12288+i := by unfold i; omega
  refine ⟨i, Nat.mod_lt _ (by decide), ?_⟩
  dsimp only [rebuild]
  repeat' first | omega | split
  all_goals
    simp only [ne_eq, BitVec.xor_left_inj, BitVec.xor_right_inj]
    intro eq
    have h := congrArg (fun v => v.getLsbD 0) eq
    simp at h

theorem mustRead (ok : Solves step s) (a : Exec step x s ids ops out) :
    List.range 16384 ⊆ ids := by
  intro n hn
  obtain ⟨j, hj, diff⟩ := essential x n (List.mem_range.mp hn)
  apply Classical.byContradiction
  intro missing
  let y := fun k => if k = n then x k ^^^ 1 else x k
  have same : ∀ i ∈ ids, x i = y i := by
    intro i hi
    have ne : i ≠ n := fun eq => missing (eq ▸ hi)
    simp [y, ne]
  obtain ⟨_, _, _, first, fx⟩ := ok x
  obtain ⟨_, _, _, second, fy⟩ := ok y
  have eq := congrFun ((replay a first (by simp)).symm.trans (replay a second same)) j
  rw [fx j hj, fy j hj] at eq
  exact diff eq

theorem bound (ok : Solves step s) (a : Exec step x s ids ops out) :
    256 ≤ (measure ops).cycles := by
  have reads := List.nodup_range.length_le_of_subset (mustRead ok a)
  rw [List.length_range] at reads
  have paid : (measure ops).loads * 32 = 0 * 32 + ids.length := accounted a {}
  have := bandwidth (measure ops)
  omega

end Rebuild
