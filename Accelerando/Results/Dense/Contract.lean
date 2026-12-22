import Accelerando.Specs.Mask
import Accelerando.Bounds.Experiment
import Accelerando.Results.Dense.Image

namespace Accelerando.Dense
open AArch64.AAPCS64 Mask

abbrev Memory := Nat → Byte
abbrev Entry := Call Registers Memory

def addr (r : Registers) (i : Nat) := (r.x i).toNat

def separated (n p q : Nat) := p = q ∨ p + n ≤ q ∨ q + n ≤ p

def valid (n : Nat) (r : Registers) :=
  (∀ i ∈ [0,1,2], addr r i % 16 = 0 ∧ addr r i + n ≤ 2^64) ∧
    ∀ i ∈ [1,2], separated n (addr r 0) (addr r i)

def inputs (s : Entry) : Input :=
  fun k => s.data (addr s.regs (if k.1 then 2 else 1) + k.2)

def patch (base n : Nat) (change prior : Memory) (i : Nat) :=
  if base ≤ i ∧ i < base + n then change (i-base) else prior i

theorem within {i n : Nat} (lt : i < n) (base : Nat) (a b : Memory) :
    patch base n a b (base+i) = a i := by simp [patch,lt]

def written (s : Entry) (f : Op) (n : Nat) :=
  patch (addr s.regs 0) n (atByte f (inputs s)) s.data

def contract (n : Nat) (f : Op) : Contract Entry :=
  abi.protect Call.regs ⟨fun s => valid n s.regs,fun s t => t.data = written s f n⟩

def baseCase : Registers where
  x i := BitVec.ofNat 64 ((i+1)*2^26)
  v _ _ := 0
  sp := 2^34
  pc := 2^33
  control := 0
  nep := false

def entry (n : Nat) (x : Input) : Entry :=
  ⟨baseCase,patch (2*2^26) n (fun i => x (false,i))
    (patch (3*2^26) n (fun i => x (true,i)) (fun _ => 0xaa))⟩

theorem samples {n : Nat} (small : n ≤ 2^26) (x : Input) {i : Nat} (lt : i < n) (b : Bool) :
    inputs (entry n x) (b,i) = x (b,i) := by
  have a : addr baseCase 1 = 2*2^26 := by decide +kernel
  have d : addr baseCase 2 = 3*2^26 := by decide +kernel
  cases b <;> simp [inputs,entry,a,d,within lt]
  rw [patch,if_neg (by omega),within lt]

def trial {n : Nat} (small : n ≤ 2^26) (f : Op) :
    Experiment (contract n f) (answer n f) where
  start := entry n
  legal x := by
    change (baseCase.sp.toNat % 16 = 0 ∧ baseCase.nep = false) ∧ valid n baseCase
    refine ⟨by decide +kernel,?_,?_⟩
    · simp [addr,baseCase,BitVec.toNat_ofNat]; omega
    simp [separated,addr,baseCase,BitVec.toNat_ofNat]; omega
  extract t i := t.data (2^26+i.val)
  result := by
    intro x t post
    funext i
    have h := post.2
    change t.data = written (entry n x) f n at h
    change t.data (addr (entry n x).regs 0 + i.val) = _
    rw [h,written,within i.isLt,atByte,samples small x i.isLt,samples small x i.isLt]
    rfl

def pivot (f : AArch64.Block.Logic) : Pivot (AArch64.Block.eval f) where
  value b :=
    match f with
    | .xor | .union => 0
    | .inter => 255
    | .diff => if b then 0 else 255
  other b :=
    match f with
    | .xor | .union => 255
    | .inter => 0
    | .diff => if b then 255 else 0
  changeLeft := by cases f <;> decide +kernel
  changeRight := by cases f <;> decide +kernel

end Accelerando.Dense
