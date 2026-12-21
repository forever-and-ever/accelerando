import Accelerando.ISA.Enclave
import Accelerando.ISA.X86.Tail

namespace Accelerando.X86.Vex
open ISA SysV

def intact (keep : Nat → Bool) (pair : Op × Nat) :=
  let (op,pc) := pair
  !keep pc || match op with
    | .ret => true
    | .branch _ dst _ => keep dst && keep (pc+1)
    | _ => keep (pc+1)

theorem island {bank : Bank} {old image : List Op} {keep : Nat → Bool}
    (e : Slice.Entry) (agree : ∀ (pc : Nat) i, keep pc → old[pc]? = some i → image[pc]? = some i)
    (closed : old.zipIdx.all (intact keep)) :
    Cursor.Enclave (cursor e bank) old image keep := by
  refine ⟨agree,?_⟩
  intro pc i inBox fetch live s
  have allowed := List.all_eq_true.mp closed (i,pc) (List.mem_zipIdx_iff_getElem?.mpr fetch)
  cases i <;> simp [intact,inBox,cursor,jump] at allowed live ⊢ <;> try exact allowed
  split
  · exact allowed.1
  exact allowed.2

/-- A full-width comparison, like a register clear, discards the
    incoming arithmetic flags. Transfer an interior entry after it. -/
theorem tailCompare {e : Slice.Entry} {p : List Op} {pc d n : Nat}
    {s t : State} {bank : Bank} {tr : List Event}
    (space : Within (handoff e s) e) (pred : s.cpu.pred = fun _ => none)
    (first : p[pc]? = some (.cmpImm d n))
    (run : (cursor (handoff e s) bank).From observe p pc (enter (handoff e s)) tr t) :
    (cursor e bank).From observe p pc s tr t := by
  obtain ⟨xs,last,go,stop,rfl⟩ := run
  cases go with
  | nil =>
    rw [first] at stop
    change some (Op.cmpImm d n) = some Op.ret at stop
    cases stop
  | @cons _ _ _ rest _ _ hit live ok after =>
    rw [first] at hit
    cases Option.some.inj hit
    have reset : step bank s (.cmpImm d n) = step bank (enter (handoff e s)) (.cmpImm d n) := by
      simp only [step,registers,test,store,handoff,enter,Block.initial,Block.commit,pred,gpr]
      rfl
    refine ⟨.cmpImm d n :: rest,last,.cons first live trivial ?_,stop,?_⟩
    · simp only [cursor,jump,reset]
      have transferred := after.extend (extra:=[]) space.permits
      rw [List.append_nil] at transferred
      exact transferred
    simp only [List.cons_append,Cursor.log,cursor,reset]
    rfl

end Accelerando.X86.Vex
