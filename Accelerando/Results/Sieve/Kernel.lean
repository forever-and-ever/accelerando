import Accelerando.ISA.AArch64.Stencil

namespace Accelerando.Sieve
open AArch64.Stencil

def entry : List Insn := [
  .align 3 0,.add 3 3 16,.minus 2 3 0,.minus 1 1 2,.sub 1 1 97,
  .nibble 4 1,.add 4 4 1,.add 5 3 96,.align 6 1,.plus 6 5 6,
  .whilelo 0 2,.ld1b 0 0 0,.whilelo 1 4,.ld1b 1 1 6,
  .ldr 2 3 0,.ldr 3 3 1,.ldr 4 3 2,.ldr 5 3 3,.ldr 6 3 4,.ldr 7 3 5,
  .zero 2,.zero 3,.sub 1 1 192]

def triple (i : Nat) : List Insn :=
  let a := 2*i
  let u := 6+a
  let j := 2+i%2
  [.ldr (16+a) 5 (3*i),.ldr (17+a) 5 (3*i+1),.ldp u (u+1) 5 (6*i+4),
   .orX u u (u+1),.orX j j u,.orV (a+1) (a+1) (17+a),.orV a a (16+a)]

def body := triple 0 ++ triple 1 ++ triple 2 ++ triple 3 ++ [.add 5 5 192,.subs 1 1 192]
def turn := body ++ [.again body.length]

def group (i n : Nat) : List Insn :=
  let lanes := (List.range n).map (i+·)
  (lanes.map fun j => Insn.ldr (16+j) 5 j) ++ lanes.reverse.map fun j => .orV j j (16+j)

def eight := group 0 3 ++ group 3 3 ++ group 6 2 ++ [.add 5 5 128]
def four := group 0 3 ++ group 3 1 ++ [.add 5 5 64]
def two := group 0 2 ++ [.add 5 5 32]
def one := group 0 1

def reduce : List Insn := [
  .orX 2 2 3,.high 2 2,
  .orV 0 0 1,.orV 2 2 3,.orV 4 4 5,.orV 6 6 7,
  .orV 0 0 2,.orV 4 4 6,.orV 0 0 4,
  .vl16,.negative,.test,.result]

def testBit (i : Nat) (z : List Insn) := Insn.skip 1 i (1+z.length)

def fringe (keep : Nat → Bool) :=
  let taken := fun i z => testBit i z :: (if keep i then z else [])
  [.add 1 1 192] ++ taken 7 eight ++ taken 6 four ++ taken 5 two ++ taken 4 one ++ reduce ++ [.ret]

def ending (r : Nat) := fringe fun i => (r / 2^(i-4)) % 2 == 1

def image := entry ++ turn ++ fringe (fun _ => true)
def program := bytes image

def trace (k r : Nat) := entry ++ (List.replicate k turn).flatten ++ ending r

theorem wellFormed : image.all Insn.valid = true ∧ program.length = 424 := by decide +kernel

end Accelerando.Sieve
