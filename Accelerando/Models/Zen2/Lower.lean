import Accelerando.ISA.X86.Decode
import Accelerando.Models.Trace

namespace Accelerando.Zen2
open X86

/-- Projection for the page slice. Its safety predicate guarantees that
    each vector memory operand fits one sector. The body has one branch. -/
-- RAX = 0, RDI = 1, arithmetic flags = 2, vectors start at 3.
def service (i : Encoded) : Op :=
  match i.insn with
  | .clear => {bytes := i.size, pipe := .integer, destinations := [0,2]}
  | .load v _ _ => {bytes := i.size, pipe := .move, reads := 1, vectorOperand := true, address := [0],
                     destinations := [3+v]}
  | .mix v a _ _ => {bytes := i.size, pipe := .vector, reads := 1, vectorOperand := true, address := [0],
                      data := [3+a], destinations := [3+v]}
  | .store v _ => {bytes := i.size, pipe := .move, writes := 1, vectorOperand := true, address := [1], data := [3+v]}
  | .advance dst _ =>
    let r := if dst then 1 else 0
    {bytes := i.size, pipe := .integer, data := [r], destinations := [r,2]}
  | .cmp _ => {bytes := i.size, pipe := .integer, compare := true, data := [0], destinations := [2]}
  | .jne back => {bytes := i.size, pipe := .branch, branchSite := some back, data := [2]}

end Accelerando.Zen2
