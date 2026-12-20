import Accelerando.Results.Sieve.Borrow
import Accelerando.Results.Sieve.Optimal
import Lean.Data.Json

namespace Accelerando.Sieve
open Lean (Json toJson)
open AArch64.Stencil (Insn)

/-- Gross path length before the observer's indirect call loop. -/
def instructions (k r : Nat) := 42 + 31*k + 2*r + r/2%2 + r/4%2 + r/8%2

theorem executed (q : Slice) : (path q).length = instructions q.turns q.rest := by
  have loop (n : Nat) : (List.replicate n turn).flatten.length = 31*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,
        show turn.length = 31 by decide +kernel]
      omega
  have tail : ∀ r : Fin 12, (ending r.val).length =
      19 + 2*r.val + r.val/2%2 + r.val/4%2 + r.val/8%2 := by decide +kernel
  have t : (ending q.rest).length = _ := tail ⟨_,q.small⟩
  simp only [path,List.length_map,trace,List.length_append,t,loop,
    show entry.length = 23 by decide +kernel,instructions]
  omega

/-- The phase is the number of preceding sectors modulo three. Each
    row is an encoded word, its dispatch, issue and completion tick. -/
def rows (code : List Insn) (z : Calendar.Script) : List (List Nat) :=
  code.zipWith (fun op b => [op.word,b.enter,b.issue,b.issue+b.op.execute.duration]) z

def calendar (p : Nat) : Json := Json.mkObj [
  ("entry",toJson (rows entry (Calendar.init p))),
  ("double",toJson (rows (turn++turn) (Calendar.double p))),
  ("single",toJson (rows turn (Calendar.single p))),
  ("rest",toJson ((List.range 12).map fun r => rows (ending r) (Calendar.rest p r)))]

def receipt := toJson ((List.range 3).map calendar)

end Accelerando.Sieve
