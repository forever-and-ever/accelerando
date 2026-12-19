import Accelerando.Bounds.Port
import Accelerando.Results.Raid5.ArmCall
import Accelerando.Results.Raid5.ZenCall

namespace Accelerando.Raid5
open Store

inductive Cell where
  | input (i : Nat)
  | output (i : Fin 4096)
  | frame (i : Nat)
  | slot (i : Fin 8)
  | scratch (i : Nat)
  deriving DecidableEq

/-- Arbitrary control, event detail and private state. Reading an input,
    reloading a spill and consulting a table all use the same interface. -/
structure Interpreter (R S E T : Type) where
  machine : Machine S Cell Octet E
  init : R → S
  finish : S → R
  auxiliary : Nat → Octet
  event : E → Op
  project : List E → T

namespace Interpreter

variable {R S E T : Type} (m : Interpreter R S E T)

def load (link : R → BitVec 64) (s : Call R Pages) : Cell → Octet
  | .input i => s.data.input i
  | .output i => s.data.out i.val
  | .frame i => s.data.frame i
  | .slot i => (link s.regs).extractLsb' (8 * i.val) 8
  | .scratch i => m.auxiliary i

def leave (u : S) (mem : Cell → Octet) : Call R Pages :=
  ⟨m.finish u,fun i => mem (.input i),
    fun i => if h : i < 4096 then mem (.output ⟨i,h⟩) else 0,
    fun i => mem (.frame i)⟩

def port (mask : R → R) (link : R → BitVec 64) :
    Port (Call R Pages) T S Cell Octet E :=
  ⟨m.machine,fun s => m.init (mask s.regs),m.load link,m.leave,m.project⟩

/-- No constraint on instruction selection, scheduling or the global counts. -/
structure Charges (width : Nat) (ops : T → List Op) : Prop where
  localCost : m.machine.Pays (fun e => width * (m.event e).reads)
    (fun e => width * (m.event e).writes)
  projection : ∀ es, ops (m.project es) = es.map m.event

variable {width : Nat} {ops : T → List Op}

theorem reads (h : m.Charges width ops) (es : List E) :
    demand (fun e => width * (m.event e).reads) es ≤
      width * demand Op.reads (ops (m.project es)) := by
  rw [h.projection, Machine.scale (fun e => (m.event e).reads)]
  simp [demand, Function.comp_def]

theorem sameOutput (link : R → BitVec 64) (s t : Call R Pages) (same : s.data.out = t.data.out)
    (u : S) (edits : List (Cell × Octet)) :
    written (m.leave u (overlay (m.load link s) edits)).data =
      written (m.leave u (overlay (m.load link t) edits)).data := by
  funext i
  simp only [written, leave, dif_pos i.isLt]
  exact agree edits fun _ => congrFun same i.val

private def output : Cell → Option (Fin 4096)
  | .output i => some i
  | _ => none

theorem writes (h : m.Charges width ops) {mask link} {s t : Call R Pages} {tr : T}
    (run : (m.port mask link).behavior.returns s t tr) :
    Written (written s.data) (written t.data) width Op.writes (ops tr) := by
  obtain ⟨u,y,es,ran,rfl,rfl⟩ := run
  obtain ⟨cells,kept,le⟩ := ran.written h.localCost
  refine ⟨cells.filterMap output,?_,?_⟩
  · intro i miss
    have untouched : Cell.output i ∉ cells := fun hit =>
      miss (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)
    simp only [written, port, leave, dif_pos i.isLt]
    exact kept _ untouched
  · change _ ≤ width * demand Op.writes (ops (m.project es))
    rw [h.projection]
    apply Nat.le_trans (List.length_filterMap_le ..)
    simpa [demand, Function.comp_def] using le

end Interpreter

variable {S E : Type}

namespace Arm.Function
open AArch64 AAPCS64

def interpret (m : Interpreter Registers S E Schedule) := m.port id (fun _ => 0)

theorem transfer (m : Interpreter Registers S E Schedule)
    (h : m.Charges 16 (fun t => t.ops)) : Admitted (interpret m).behavior := by
  refine ⟨?_,fun _ _ ran => m.writes h ran⟩
  let key : Cell → Nat := fun c => match c with | .input i => i | _ => 0
  apply (interpret m).replay trial _ hard h.localCost (m.reads h) (fun _ => rfl) key
  · intro z c eq
    cases c <;> first | rfl | exact eq
  · intro z u edits
    exact m.sameOutput (fun _ => 0) (trial.start hard) (trial.start z) rfl u edits

end Arm.Function

namespace Zen.Function
open X86.SysV

/-- The return slot is memory. The simulated program does not receive
    its contents for free in the register file. -/
def interpret (m : Interpreter Registers S E (List Op)) :=
  m.port (fun r => {r with slot := 0}) Registers.slot

theorem transfer (m : Interpreter Registers S E (List Op))
    (h : m.Charges 32 id) : Admitted (interpret m).behavior := by
  let key : Cell → Nat ⊕ Unit :=
    fun c => match c with | .input i => .inl i | _ => .inr ()
  apply (interpret m).replay trial _ (hard,false) h.localCost (m.reads h) (fun _ => rfl) key
  · intro z c eq
    cases c with
    | input => exact Sum.inl.inj eq
    | slot =>
      have same : false = z.2 := Sum.inr.inj eq
      simp only [interpret, Interpreter.port, Interpreter.load, trial, ← same]
    | output | frame | scratch => rfl
  · intro z u edits
    exact Prod.ext (m.sameOutput Registers.slot (trial.start (hard,false))
      (trial.start z) rfl u edits) rfl

end Zen.Function
end Accelerando.Raid5
