import Accelerando.ISA.AArch64.Bitwise
import Accelerando.Models.V3.Packets

namespace Accelerando.V3.Packets
open AArch64.Block

abbrev Sector := Nat × Nat

/-- Base register and aligned sector number. The projection assumes
    sector-aligned bases; a crossing transfer touches both sectors. -/
def sectors (base off width : Nat) : List Sector :=
  (List.range ((off%16 + width + 15)/16)).map fun j => (base,off/16 + j)

def charges (n : Nat) : Insn → List (Group Sector)
  | .load how _ b off | .store how _ b off => [⟨[n],sectors b off how.width⟩]
  | .mix .. => []

def groups : List (List Insn) → Nat → List (Group Sector)
  | [], _ => []
  | chunk::rest, n =>
    let next := groups rest (n + chunk.length)
    match chunk with
    | [.store .q _ b off,.store .q _ _ _] => ⟨[n,n+1],sectors b off 32⟩ :: next
    | _ => (chunk.zipIdx n).flatMap (fun (ins,i) => charges i ins) ++ next

def annotate (bytes : List Nat) (ops : V3.Trace) : Trace Sector :=
  ⟨ops,groups ((instructions bytes).getD []) 0⟩

end Accelerando.V3.Packets
