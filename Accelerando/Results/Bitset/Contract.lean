import Accelerando.Specs.Bitset
import Accelerando.ISA.AArch64.Calling

namespace Accelerando.Bitset
open AArch64.AAPCS64

abbrev Entry := Call Registers (Nat → Byte)

def base (r : Registers) (i : Nat) := (r.x i).toNat

def separate (p q : Nat) := p + 32 ≤ q ∨ q + 32 ≤ p

def spans (r : Registers) :=
  (∀ i ∈ [0,1,2], base r i % 16 = 0 ∧ base r i + 32 ≤ 2^64) ∧
    separate (base r 0) (base r 1) ∧ separate (base r 0) (base r 2)

def input (s : Entry) : Input :=
  fun k => s.data (base s.regs (if k.1 then 2 else 1) + k.2.val)

def patch (start : Nat) (block : Cell → Byte) (rest : Nat → Byte) (k : Nat) :=
  if h : start ≤ k ∧ k < start + 32 then block ⟨k-start,by omega⟩ else rest k

theorem patched (n : Nat) (block : Cell → Byte) (rest : Nat → Byte) (i : Cell) :
    patch n block rest (n + i.val) = block i := by
  have small := i.isLt
  simp [patch,small]

def finish (s : Entry) (block : Cell → Byte) : Entry :=
  ⟨resume s.regs,patch (base s.regs 0) block s.data⟩

/-- Read the output through the original argument. A rival can freely
    clobber X0. The experiment below fixes that address. -/
def contract : Contract Entry := abi.protect Call.regs
  ⟨fun s => spans s.regs,fun s t => t.data = patch (base s.regs 0) (difference (input s)) s.data⟩

def caller : Registers where
  x i := BitVec.ofNat 64 (65536 + i*4096)
  v _ _ := 0
  sp := 0x1000000
  pc := 0x8000000
  control := 0
  nep := false

def start (x : Input) : Entry :=
  ⟨caller,patch 69632 (fun j => x (false,j))
    (patch 73728 (fun j => x (true,j)) (fun _ => 0xaa))⟩

theorem inputs (x : Input) : input (start x) = x := by
  funext k
  obtain ⟨b,j⟩ := k
  have one : base caller 1 = 69632 := by decide
  have two : base caller 2 = 73728 := by decide
  cases b <;> simp [input,start,one,two,patched]
  rw [patch,dif_neg (by omega),patched]

def extract (s : Entry) (i : Cell) := s.data (65536+i.val)

def experiment : Experiment contract difference where
  start := start
  legal x := by
    change (caller.sp.toNat % 16 = 0 ∧ caller.nep = false) ∧ spans caller
    unfold spans separate
    decide +kernel
  extract := extract
  result := by
    intro x t post
    have mem := post.2
    change t.data = patch 65536 (difference (input (start x))) _ at mem
    rw [inputs] at mem
    funext j
    exact (congrFun mem _).trans (patched _ _ _ j)

theorem initial (x : Input) (j : Cell) : experiment.extract (experiment.start x) j = 0xaa := by
  simp only [experiment,extract,start]
  rw [patch,dif_neg (by omega),patch,dif_neg (by omega)]

end Accelerando.Bitset
