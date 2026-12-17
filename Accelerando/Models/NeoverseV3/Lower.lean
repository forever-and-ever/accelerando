import Accelerando.ISA.AArch64.Decode
import Accelerando.Models.Trace

namespace Accelerando.NeoverseV3
open AArch64

/-- X0–X5, NZCV = 6, V0–V31 at 7 and above. For the page loops, aligned
    Q pairs touch two sectors and no store aliases a later load. -/
def service : Insn → Op
  | .init _ => {bytes := 4, pipe := .integer, destinations := [5]}
  | .load _ d b _ => {bytes := 4, pipe := .move, reads := 1, vectorOperand := true,
                        address := [b], destinations := [7+d]}
  | .loadPair d t b _ => {bytes := 4, pipe := .move, reads := 2, vectorOperand := true,
                           address := [b], destinations := [7+d,7+t]}
  | .store _ d b _ => {bytes := 4, pipe := .move, writes := 1, vectorOperand := true,
                         address := [b], data := [7+d]}
  | .storePair d t b _ => {bytes := 4, pipe := .move, writes := 2, vectorOperand := true,
                            address := [b], data := [7+d,7+t]}
  | .mix _ d a b => {bytes := 4, pipe := .vector, data := [7+a,7+b], destinations := [7+d]}
  | .add r _ => {bytes := 4, pipe := .integer, data := [r], destinations := [r]}
  | .dec => {bytes := 4, pipe := .integer, data := [5], destinations := [5,6]}
  | .bne back => {bytes := 4, pipe := .branch, branchSite := some back, data := [6]}

end Accelerando.NeoverseV3
