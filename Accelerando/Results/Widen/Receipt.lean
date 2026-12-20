import Accelerando.Results.Widen.Optimal
import Lean.Data.Json

namespace Accelerando.Widen
open Lean (Json toJson)
open AArch64.Extend (Insn)

def instructions (k r : Nat) := 27 + 16*k + 8*(r/4%2) + 5*(r/2%2) + 4*(r%2)

theorem executed (x : Slice) :
    (trace x.mode x.turns x.rest).length = instructions x.turns x.rest := by
  have main (k : Nat) : (List.replicate k (turn x.mode)).flatten.length = 16*k := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,
        show (turn x.mode).length = 16 by rfl]
      omega
  have endCount (m : Mode) (r : Fin 8) :
      (exit m r.val).length = 6+8*(r.val/4%2)+5*(r.val/2%2)+4*(r.val%2) := by
    revert r
    have same (r : Nat) : (exit m r).length = (exit canonical r).length := by
      simp only [exit,suffix,List.length_append,List.length_cons]
      split <;> split <;> split <;> rfl
    simp only [same]
    decide +kernel
  have tail : (exit x.mode x.rest).length =
      6+8*(x.rest/4%2)+5*(x.rest/2%2)+4*(x.rest%2) := endCount x.mode ⟨_,x.small⟩
  rw [trace,List.length_append,List.length_append,tail,main,
    show (entry x.mode).length = 21 by rfl,instructions]
  omega

/-- The index names the executed instruction within this piece.
    Two operations from one STP share an index; identical loads do not. -/
def rows (code : List Insn) (z : Calendar.Script) : List (List Nat) :=
  let indices := code.zipIdx.flatMap fun (i,j) => List.replicate i.ops.length j
  indices.zipWith (fun j b => [j,b.enter,b.issue,b.issue+b.op.execute.duration]) z

def calendar (p : Nat) : Json := Json.mkObj [
  ("open",toJson (rows (Calendar.before canonical 3) (Calendar.opening p))),
  ("step",toJson (rows (turn canonical) (Calendar.lap p))),
  ("exit",toJson ((List.range 8).map fun r => rows (exit canonical r) (Calendar.closing p r)))]

def receipt := toJson ((List.range 2).map calendar)

end Accelerando.Widen
