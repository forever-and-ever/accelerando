import Accelerando.ISA.X86.Shuttle

namespace Accelerando.X86.Vex

/-- Explicit and implicit destinations. Cursor return is handled by the
    caller boundary, so its stack increment is outside this relation. -/
def Op.gOut : Op → List Nat
  | .diff d _ | .shl d _ | .shr d _ => [d]
  | .signs d _ | .zero d | .imm d _ | .mov d _ | .lea d _ | .add d _ | .sub d _ | .cmov _ d _ => [d]
  | .movsb => [1,6,7]
  | .sete => [0]
  | _ => []

def Op.vOut : Op → List Nat
  | .load d _ | .literal d _ | .subtract d .. | .binary _ d .. | .memory _ d ..
    | .permute d .. | .align d .. | .right d .. => [d]
  | .vzu => List.range 16
  | _ => []

def Op.writes : Op → Bool
  | .store .. | .movsb => true
  | _ => false

variable {op : Op} {i : Nat} {bank : Bank} {s : State} {ops : List Op}

theorem unwritten (h : i ∉ op.gOut) : (step bank s op).cpu.g i = s.cpu.g i := by
  cases op <;> simp [Op.gOut] at h <;>
    simp [step,registers,Block.arithmetic,Block.vector,Block.put,test,wipe,copy,h]

theorem untouched (h : i ∉ op.vOut) : (step bank s op).cpu.v i = s.cpu.v i := by
  cases op <;> simp [Op.vOut] at h <;>
    simp [step,registers,Block.arithmetic,Block.vector,Block.put,test,wipe,copy,h]
  funext; rw [if_neg (by omega)]

theorem readOnly (h : op.writes = false) : (step bank s op).mem = s.mem := by
  cases op <;> first | rfl | contradiction

structure Frozen (gs vs : List Nat) (ops : List Op) : Prop where
  scalar : ∀ o ∈ ops, ∀ i ∈ gs, i ∉ o.gOut
  vector : ∀ o ∈ ops, ∀ i ∈ vs, i ∉ o.vOut
  ram : ∀ o ∈ ops, o.writes = false

instance (gs vs : List Nat) (ops : List Op) : Decidable (Frozen gs vs ops) :=
  decidable_of_iff
    ((∀ o ∈ ops, ∀ i ∈ gs, i ∉ o.gOut) ∧ (∀ o ∈ ops, ∀ i ∈ vs, i ∉ o.vOut) ∧
      ∀ o ∈ ops, o.writes = false)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.scalar,h.vector,h.ram⟩⟩

namespace Frozen
variable {gs vs : List Nat}

private theorem fold {A : Type} (projection : State → A)
    (fixed : ∀ o ∈ ops, ∀ x, projection (step bank x o) = projection x) :
    projection (ops.foldl (step bank) s) = projection s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i xs ih =>
    exact (ih (s := step bank s i) (fun _ mem => fixed _ (List.mem_cons_of_mem _ mem))).trans
      (fixed _ (List.mem_cons_self ..) s)

theorem g (h : Frozen gs vs ops) (key : i ∈ gs) :
    gpr (ops.foldl (step bank) s).cpu i = gpr s.cpu i :=
  fold (fun x => gpr x.cpu i) fun _ mem _ =>
    congrArg BitVec.toNat (unwritten (h.scalar _ mem i key))

theorem v (h : Frozen gs vs ops) (key : i ∈ vs) :
    (ops.foldl (step bank) s).cpu.v i = s.cpu.v i :=
  fold (fun x => x.cpu.v i) fun _ mem _ => untouched (h.vector _ mem i key)

theorem mem (h : Frozen gs vs ops) : (ops.foldl (step bank) s).mem = s.mem :=
  fold State.mem fun _ mem _ => readOnly (h.ram _ mem)

end Frozen
end Accelerando.X86.Vex
