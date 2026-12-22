import Accelerando.Core.Switch
import Accelerando.ISA.Entrypoint
import Accelerando.Results.Utf8.Brake.Market
import Accelerando.Results.Utf8.Mosaic.Bridge

namespace Accelerando.Utf8.Mosaic
open X86.Vex X86.SysV

def stream := ISA.decode (enterAt Dual.base) leave some

/-- Transfer the executed batch relation used by the controller.
    It includes the counterfactual all-zero run used to check squash. -/
theorem release (proof : mismatch.Closed) :
    Implements stream (Slice.function answer) ∧
      ∀ b w, Dual.Executes stream b w = Brake.Runs .h12 b w := by
  obtain ⟨ok,eq⟩ := ISA.decode.agree (other:=enterAt Dual.base)
    (Brake.machine .h12 proof).1 (fun _ h _ _ => brakeSame (laneOfUnsat proof) h)
  refine ⟨ok,fun b w => ?_⟩
  funext x n tr
  apply propext
  constructor <;> intro runs i hi
  · obtain ⟨e,t,place,data,ran⟩ := runs i hi
    rw [stream,eq e place.1] at ran
    exact ⟨e,t,place,data,ran⟩
  obtain ⟨e,t,place,data,ran⟩ := runs i hi
  exact ⟨e,t,place,data,by rw [stream,eq e place.1]; exact ran⟩

inductive Entry
  | single | automatic | checkpoint | probe

def arm : Entry → Behavior Slice.Entry (List Event)
  | .single => ISA.decode (enterAt 0) leave some
  | .automatic => auto
  | .checkpoint => stream
  | .probe => validator

theorem implements (proof : mismatch.Closed) (key : Entry) :
    Implements (arm key) (Slice.function answer) := by
  cases key
  · exact (raw (laneOfUnsat proof)).1
  · exact (traced proof).1
  · exact (release proof).1
  · exact (machine proof).1

/-- No reliance on the selector getting the length or content
    heuristic right. Its own instructions are outside this contract. -/
theorem dispatch (choose : Slice.Entry → Entry) :
    Implements (Behavior.switch (fun e => some (choose e,e,())) arm (fun _ t => t))
      (Slice.function answer) := by
  apply Behavior.dispatch (fun _ => Slice.function answer)
  exact fun e h => ⟨_,_,_,rfl,implements mismatch.unsat (choose e),h,fun _ post => post⟩

end Accelerando.Utf8.Mosaic
