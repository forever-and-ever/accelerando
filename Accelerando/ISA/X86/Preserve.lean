import Accelerando.ISA.Entrance
import Accelerando.ISA.Symbol
import Accelerando.ISA.X86.Effect

namespace Accelerando.X86.Vex
open SysV ISA

instance (e : Slice.Entry) (i n : Nat) : Decidable (Private e i n) := by
  unfold Private; infer_instance

/-- RET consumes the link. Only an actual VZEROUPPER may clear YMM
    state. Private storage drops out of the caller's memory view. -/
def leave (e : Slice.Entry) (m : State) : Slice.Entry :=
  let r := Block.commit e.regs m.cpu
  ⟨{resume r with ymm := m.cpu.v},
    fun i => if Private e i 1 then e.data i else m.mem i⟩

def owns (i : Nat) : Bool := i == 3 || i == 4 || i == 5 || (12 ≤ i && i < 16)

def preserves (op : Op) : Bool := op.gOut.all fun d => !owns d

variable {e : Slice.Entry} {bank : Bank} {p : List Op} {s t : State}

private theorem keeps (m : State) (op : Op) (save : preserves op) (i : Nat) (owned : owns i) :
    (step bank m op).cpu.g i = m.cpu.g i := by
  apply unwritten
  intro mem
  have bad := List.all_eq_true.mp save i mem
  simp [owned] at bad

private theorem memory (op : Op) (ok : permits e s op) (i : Nat) (kept : ¬Private e i 1) :
    (step bank s op).mem i = s.mem i := by
  have outside (a n : Nat) (p : Private e a n) : ¬(a ≤ i ∧ i < a+n) := by
    unfold Private at *
    omega
  cases op <;> try rfl
  · exact if_neg (outside _ _ ok.2.2.1)
  · exact if_neg (outside _ _ ok.2)

private theorem intact {i pc j : Nat} {xs : List Op}
    (h : (cursor e bank).Path p pc s xs j t) (kept : ¬Private e i 1) :
    t.mem i = s.mem i := by
  induction h with
  | nil => rfl
  | cons _ _ ok _ ih => exact ih.trans (memory _ ok i kept)

theorem branchAt {pc dst j : Nat} {cc : Cond} {wide : Bool}
    (found : p[pc]? = some (Op.branch cc dst wide))
    (live : s.cpu.carry.isSome)
    (go : (if cc.holds s.cpu then dst else pc+1) = j) :
    (cursor e bank).Track observe p pc s [⟨.branch cc dst wide,.none⟩] j s := by
  rw [← go]
  exact Cursor.Track.one (c:=cursor e bank) (s:=s) (observe:=observe) found
    (by simp [cursor]) live

def exec (bank : Bank) (p : List Op) (e : Slice.Entry) (t : State) (tr : List Event) :=
  (cursor e bank).Observed observe p (enter e) tr t

def behavior (bank : Bank) (p : List Op) := ISA.decode (exec bank p) leave some

theorem returnsAt {pc : Nat} {tr : List Event} {answer : Slice.Report}
    (fixed : p.all preserves) (ran : (cursor e bank).From observe p pc (enter e) tr t)
    (result : gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data) :
    (Slice.function answer).post e (leave e t) := by
  obtain ⟨_,_,path,_,_⟩ := ran
  have same (i : Nat) (k : owns i) : t.cpu.g i = e.regs.gpr i :=
    path.frame (fun m => m.cpu.g i)
      (fun op mem m => keeps m op (List.all_eq_true.mp fixed _ mem) _ k)
  have high (i : Fin 4) : t.cpu.g (12+i.val) = e.regs.gpr (12+i.val) :=
    same _ (by simp [owns]; omega)
  have nz (i : Fin 4) : 12 + i.val ≠ 4 := by omega
  constructor
  · simp only [leave,abi,resume,Block.commit,view,sp]
    simp [same 3 (by decide),same 4 (by decide),same 5 (by decide),high,nz]
  have intactMem : (leave e t).data = e.data := by
    funext i
    dsimp only [leave]
    split
    · rfl
    · next no => exact intact path no
  change ((leave e t).data,((leave e t).regs.gpr 0).toNat) =
    (e.data,answer (Slice.base e) (Slice.size e) e.data)
  rw [intactMem]
  exact congrArg (Prod.mk e.data) result

theorem returns {tr : List Event} {answer : Slice.Report}
    (fixed : p.all preserves) (ran : exec bank p e t tr)
    (result : gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data) :
    (Slice.function answer).post e (leave e t) :=
  returnsAt fixed (Cursor.Observed.fromZero ran) result

end Accelerando.X86.Vex
