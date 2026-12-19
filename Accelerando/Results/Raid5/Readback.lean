import Accelerando.Results.Raid5.Contact

namespace Accelerando.Raid5.Readback
open AArch64 Neoverse

/- A read-before-skip strategy. Free computation, but no free
   knowledge of the old destination. A round charges its entire trace. -/

def blocks (width count : Nat) :=
  (List.range count).map fun n (j : Fin width) => width * n + j.val

theorem probes (width count : Nat) :
    Adaptive.probes (blocks width count) = List.range (width * count) := by
  induction count with
  | zero => simp [Adaptive.probes, blocks]
  | succ n ih =>
    simp only [Adaptive.probes, blocks] at *
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, Nat.mul_succ,
      List.range_add]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    congr 1
    apply List.ext_getElem <;> simp

def old (x : Raid5.Memory) : Page := fun i => x (outputKey i)

private def recall (xs : List Octet) : Raid5.Memory := fun i => xs[i]?.getD 0

private theorem known (x : Raid5.Memory) :
    let y := recall ((List.range 20480).map x)
    old y = old x ∧ answer y = answer x := by
  have eq (i : Nat) (ok : i < 20480) : recall ((List.range 20480).map x) i = x i := by
    simp only [recall, List.getElem?_map, List.getElem?_range ok, Option.map_some,
      Option.getD_some]
  constructor
  · funext i
    exact eq _ (by unfold outputKey; omega)
  · funext i
    dsimp only [answer, rebuild]
    rw [eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega)]

inductive Round where
  | start
  | compare (out result : Page)
  | finish (result : Page)

def load : Op := {bytes := 4, pipe := .move, vectorOperand := true, reads := 1}

def store : Op := {bytes := 4, pipe := .move, vectorOperand := true, writes := 1}

def readAll := List.replicate 1280 load
def writeAll := List.replicate 256 store

def choose (xs : List Octet) : Round := .compare (old (recall xs)) (answer (recall xs))

def step : Round → Adaptive.Action Round Nat Octet (Fin 4096 → Option Octet) (List Op) 16
  | .start => .ask (blocks 16 1280) readAll choose
  | .compare out result => if ∀ i, out i = result i then .stop (fun _ => none)
    else .ask [] writeAll (fun _ => .finish result)
  | .finish result => .stop (fun i => some (result i))

def run (x : Raid5.Memory) (ops : List (List Op)) (p : Fin 4096 → Option Octet) :=
  Adaptive.Exec (fun m : Raid5.Memory => m) (demand Op.reads) step x .start
    (List.range 20480) ops p

private theorem first (x : Raid5.Memory) {ops p}
    (rest : Adaptive.Exec (fun m : Raid5.Memory => m) (demand Op.reads) step x
      (.compare (old x) (answer x)) [] ops p) : run x (readAll :: ops) p := by
  have replies : choose ((List.range 20480).map x) = .compare (old x) (answer x) := by
    unfold choose
    rw [(known x).1, (known x).2]
  have ha : Adaptive.probes (blocks 16 1280) = List.range 20480 := probes _ _
  have pay : demand Op.reads readAll = (blocks 16 1280).length := by
    simp only [blocks, List.length_map, List.length_range]
    decide +kernel
  rw [← replies, ← ha] at rest
  unfold run
  rw [← ha, ← List.append_nil (Adaptive.probes _)]
  exact Adaptive.Exec.ask rfl pay rest

theorem skip {x : Raid5.Memory} (same : old x = answer x) :
    run x [readAll] (fun _ => none) :=
  first x (.stop (by simp [step, same]))

theorem correct (x : Raid5.Memory) : ∃ ops p, run x ops p ∧
    Patch.render outputKey p x = answer x ∧
    Patch.Covers outputKey p 16 (demand Op.writes) ops := by
  by_cases same : old x = answer x
  · refine ⟨_, _, skip same, same, [], ?_, Nat.zero_le _⟩
    simp
  refine ⟨[readAll, writeAll], fun i => some (answer x i), first x ?_, rfl, ?_⟩
  · exact Adaptive.Exec.ask (beats := []) (e := writeAll)
      (f := fun _ => Round.finish (answer x)) (by
        have changed : ¬∀ i, old x i = answer x i := fun h => same (funext h)
        simp [step, changed])
      (by decide +kernel) (.stop rfl)
  · refine ⟨(List.finRange 4096).map outputKey, fun i _ =>
      List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
    rw [List.length_map, List.length_finRange]
    decide +kernel

def warm : Schedule where
  ops := readAll
  stores := []
  loads := (List.range 1280).map fun k => ((k / 256 + 1) % 5, k % 256)
  narrow := 0

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000

theorem warmPrice : Rendezvous.price v3 warm = 384 ∧ Rendezvous.price v2 warm = 480 :=
  by decide +kernel

end Accelerando.Raid5.Readback
