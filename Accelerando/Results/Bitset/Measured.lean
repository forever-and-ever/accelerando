import Accelerando.Results.Bitset.Loop

namespace Accelerando.Bitset.Measured
open AArch64.Block

inductive Layout where
  | dense | spread | rotate | alias
  deriving DecidableEq, Repr

/-- Displacements in whole bitmaps, indexed by argument number. -/
def slots : Layout → Nat → List Nat
  | .dense, _ => [0,1,2,3]
  | .spread, _ => [0,4,8,12]
  | .rotate, 0 => [9,4,11,6]
  | .rotate, 1 => [0,1,4,5]
  | .rotate, _ => [2,6,9,13]
  | .alias, 0 => [0,1,2,3]
  | .alias, 1 => [12,13,14,15]
  | .alias, _ => [8,9,10,11]

theorem disjoint (l : Layout) :
    ∀ base ∈ [0,1,2], (slots l base).length = 4 ∧ (slots l base).Nodup ∧
      ∀ i ∈ slots l base, i < 16 := by cases l <;> decide +kernel

def shift (l : Layout) (copy : Nat) (b : Nat) := 32 * ((slots l b)[copy]?.getD 16)

def rebase (delta : Nat → Nat) : Insn → Insn
  | .load how d b off => .load how d b (delta b + off)
  | .store how s b off => .store how s b (delta b + off)
  | x => x

private def bytes (w : Nat) := [w%256,w/256%256,w/65536%256,w/16777216]

private def safe : Insn → Bool
  | .load (.pair hi) lo .. => lo != 15 && hi != 15
  | .load .x d .. | .mix false _ d .. => d != 15
  | _ => true

/-- Full symbol including the register setup, decrement, backedge and return.
    Return the body shared by all four decoded copies up to base relocation. -/
def recover (k : Kernel) (l : Layout) (code : List Nat) : Option (List Insn) := do
  let n := k.bytes.length-4
  let body := (code.drop 4).take (4*n)
  let back := 0x54000001 + 32 * (2^19 - (n+1))
  guard (code.length == 16 + 4*n)
  guard (code == bytes 0xaa0303ef ++ body ++ bytes 0xf10005ef ++ bytes back ++ AArch64.AAPCS64.ret)
  let kernel ← program k.bytes
  guard (kernel.all safe)
  for i in [0:4] do
    let copy := (body.drop (i*n)).take n
    let insns ← program (copy ++ AArch64.AAPCS64.ret)
    guard (insns == kernel.map (rebase (shift l i)))
  return kernel

def graph (k : Kernel) (l : Layout) (code : List Nat) : Option V3.Trace := do
  let core ← recover k l code
  let rows ← wires 32 core
  return Loop.tile (Tape.path rows)

def linked (k : Kernel) (l : Layout) (code : List Nat) : Prop :=
  recover k l code = program k.bytes

instance {k : Kernel} {l : Layout} {code : List Nat} : Decidable (linked k l code) := by
  unfold linked
  infer_instance

theorem exact {k : Kernel} {l : Layout} {code : List Nat} (h : linked k l code) :
    graph k l code = some (Loop.four k) := by
  have compiled := k.compiled
  unfold compile at compiled
  unfold graph
  rw [show recover k l code = program k.bytes from h]
  cases eq : program k.bytes with
  | none => rw [eq] at compiled; contradiction
  | some core =>
    rw [eq] at compiled
    change wires 32 core = some k.script at compiled
    change ((wires 32 core).bind _) = _
    rw [compiled]
    rfl

end Accelerando.Bitset.Measured
