import Accelerando.Transport.LRAT
import Lean

namespace Accelerando.Transport
open Lean Meta Elab Command Std.Tactic.BVDecide

private def extras (name : Name) : CoreM (Array Name) := do
  return (← collectAxioms name).filter fun n =>
    n != ``propext && n != ``Classical.choice && n != ``Quot.sound

/-- Factor a one-query bv_decide proof into a kernel-checked implication
    from the concrete CNF's unsatisfiability and a separate native replay.
    Fail closed if the tactic changes its proof construction. -/
elab "isolate_cnf " src:ident " as " dst:ident : command => liftTermElabM do
  let n ← resolveGlobalConstNoOverload src
  let .thmInfo thm ← getConstInfo n | throwError "expected a theorem"
  let #[ax] ← extras n | throwError "expected one LRAT check in {n}"
  let some (ty,verify,ok) := (← getConstInfo ax).type.eq? | throwError "expected equality"
  unless ty.isConstOf ``Bool && ok.isConstOf ``Bool.true &&
      verify.isAppOfArity ``Reflect.verifyBVExpr 2 do
    throwError "expected verifyBVExpr = true"
  let circuit := verify.appFn!.appArg!
  let cert := verify.appArg!
  let name := (← getCurrNamespace) ++ dst.getId
  let t := mkConst name
  addAndCompile <| .defnDecl {
    name, levelParams := [], type := mkConst ``Ticket
    value := mkApp2 (mkConst ``Ticket.mk) circuit cert
    hints := .abbrev, safety := .safe }
  let closed := mkApp (mkConst ``Ticket.Closed) t
  let replacement ← withLocalDeclD `unsat closed fun h => do
    let rhs := mkApp2 (mkConst ``Ticket.reflect) t h
    let lhs := mkApp3 (mkConst ``Reflect.unsat_of_verifyBVExpr_eq_true) circuit cert (mkConst ax)
    let body := thm.value.replace fun e => if e == lhs then some rhs else none
    mkLambdaFVars #[h] body
  let bridge := name ++ `sound
  addDecl <| .thmDecl {
    name := bridge, levelParams := thm.levelParams
    type := ← mkArrow closed thm.type, value := replacement }
  unless (← extras bridge).isEmpty do throwError "impure reduction: {bridge}"
  addDecl <| .thmDecl {
    name := name ++ `unsat, levelParams := [], type := closed
    value := mkApp2 (mkConst ``Ticket.checked) t (mkConst ax) }

end Accelerando.Transport
