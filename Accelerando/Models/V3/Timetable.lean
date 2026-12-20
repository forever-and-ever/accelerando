import Accelerando.Models.V3.Split

namespace Accelerando.V3.Anvil
open Joint

namespace Table
variable {n : Nat}

def check (t : Table n) (d : Nat) : Nat → AArch64.Anvil.File Nat → List (Op n) → Bool
  | _,_,[] => true
  | i,s,e::es => e.args.all (fun j => decide (s j ≤ t.need i d e)) &&
    t.check d (i+1) (t.advance i e s) es

theorem checked {t : Table n} {i d} {a : AArch64.Anvil.File Nat} {es : List (Op n)} :
    t.check d i a es ↔ t.allows d i a es := by
  induction es generalizing i a with
  | nil => simp [check,allows]
  | cons e es ih =>
    simp only [check,allows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,ih]

/-- One certificate for independent delivery envelopes. -/
def valid (t : Table n) (k w b d finish : Nat) :=
  t.events.length ≤ w*(d+1) ∧
    Legal (supply k) .single ((backend .ports).model.lower t.path) t.slots ∧
    Done t.slots finish ∧
    t.check d 0 (fun _ => 0) t.events ∧
    t.slots.zipIdx.all (fun z => decide (z.2 < w*(z.1.start+1))) ∧
    Ingress.verify control t.issued b d 0 0 t.events

instance (t : Table n) (k w b d finish : Nat) : Decidable (t.valid k w b d finish) := by
  unfold valid; infer_instance

theorem admitted {k w b d finish : Nat} {t : Table 16}
    (ok : t.valid k w b d finish) (slots : k ≤ 4) :
    Aperture w k t.events d ∧ Flight .ports b k t.events d := by
  obtain ⟨size,full,done,ready,all,live⟩ := ok
  have job : Issued t finish k := by
    refine ⟨⟨⟨full.valid,full.covers,?_⟩,done⟩,fun time => full.resources .result time⟩
    intro r time
    refine Nat.le_trans (full.resources r time) ?_
    unfold supply
    split
    · next eq => subst r; exact slots
    exact Nat.le_refl _
  have stamp := checked.mp ready
  refine ⟨⟨size,t.slots,finish,job,stamp,?_⟩,
    t.slots,finish,job.jobs,job.results,stamp,Ingress.verified.mp live⟩
  intro i s hit
  exact of_decide_eq_true (List.all_eq_true.mp all (s,i) (List.mem_zipIdx_iff_getElem?.mpr hit))

end Table

namespace Split
open AArch64.Anvil

def single (t : Nat) : Slot V3.Unit := ⟨t,route 4 [.load,.address,.result]⟩
def dual (t : Nat) : Slot V3.Unit := ⟨t,route 4 [.load,.address,.pair,.result,.result]⟩

def calendar (k : Nat) : Scalar.Plan :=
  let off := 4-k
  let mix := if k = 4 then [dual 0,single 0,single 0,dual 1,single 1,single 1,
    single 2,dual 2,single 2,dual 3,single 3,single 3]
    else [dual 0,single 0,single 1,dual 1,single 2,single 2,
      single 2,dual 3,single 3,dual 4,single 4,single 5]
  let gate := fun start => (⟨start+off,route 1 [.simple]⟩ : Slot V3.Unit)
  let test := fun start => (⟨start,route 1 [.branch]⟩ : Slot V3.Unit)
  mix ++ [4,4,5,5,6,6,6,7,7,7,8,8].map gate ++
    (List.range' 16 31).map test ++ [gate 9,test 47]

def placement (k : Nat) : Table 16 := ⟨plan .sum,calendar k⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem calendar_valid (k : Nat) (rate : k = 3 ∨ k = 4) :
    (placement k).valid k 6 4 (cost k) 48 := by
  rcases rate with rfl|rfl <;> decide +kernel

theorem victory (op : Words.Op) (k : Nat) (rate : k = 3 ∨ k = 4) (x : Record) :
    let y := run x (program op) (fun _ => {})
    answer op y.value = Words.result op x ∧ Aperture 6 k y.path (cost k) ∧
      Flight .ports 4 k y.path (cost k) := by
  refine ⟨correct op x,?_⟩
  have log : (run x (program op) (fun _ => {})).path = plan op :=
    congrArg Execution.path (evaluated op x)
  have same : plan op = (placement k).events := by
    simp only [placement,plan,gates,mix,lastGate,List.map_cons,List.map_nil,Gate.event]
    rfl
  rw [log,same]
  exact Table.admitted (calendar_valid k rate) (by omega)

end Split
end Accelerando.V3.Anvil
