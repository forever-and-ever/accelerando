import Accelerando.Results.Prep.Machine

namespace Accelerando.Prep
open AArch64.Shove
open AArch64.Stencil (x v)

/-- Store both answer registers, as a pair or as two singles. -/
def pair (split : Bool) (off : Nat) : List Insn :=
  if split then [.str 2 0 off,.str 3 0 (off+1)] else [.stp 2 3 0 off]

/-- 32 source bytes become 64 answer bytes. Mask bits site and site+1
    split the two stores. Offsets count 16 bytes. -/
def quad (mask site col out : Nat) : List Insn :=
  [.ldp 0 1 1 col,.ushll 2 0 4,.ushll2 3 0 4] ++ pair (mask.testBit site) out ++
  [.ushll 2 1 4,.ushll2 3 1 4] ++ pair (mask.testBit (site+1)) (out+2)

def row (mask r : Nat) : List Insn :=
  quad mask (4*r) 0 (8*r) ++ quad mask (4*r+2) 2 (8*r+4) ++ [.plus 1 1 2]

def kernel (rows mask : Nat) : Kernel :=
  ⟨rows,(List.range rows).flatMap (row mask) ++ [.add 0 0 (128*rows)]⟩

theorem sound : ∀ mask < 256, (kernel 2 mask).Sound := by decide +kernel

theorem unrolled : ∀ rows ∈ [1,4,8], (kernel rows 0).Sound := by decide +kernel

/-- Two rows per lap, with any of the eight pair stores split. -/
theorem correct {T : Type} {mask : Nat} (small : mask < 256) (t : Tract)
    (project : List Insn → T) :
    Uniform ((decoder t.rights).routine project (kernel 2 mask).image
      (bytes (kernel 2 mask).image)) (contract t) (project (kernel 2 mask).trace) :=
  (kernel 2 mask).correct (sound mask small) t project

/-- accelerando_prep64 as linked. -/
def prep64 : List Nat :=
  [0x07,0x04,0x80,0x52,0x20,0x04,0x40,0xad,0x02,0xa4,0x0c,0x2f,0x03,0xa4,0x0c,0x6f,0x02,0x0c,0x00,0xad,
   0x22,0xa4,0x0c,0x2f,0x23,0xa4,0x0c,0x6f,0x02,0x0c,0x01,0xad,0x20,0x04,0x41,0xad,0x02,0xa4,0x0c,0x2f,
   0x03,0xa4,0x0c,0x6f,0x02,0x0c,0x02,0xad,0x22,0xa4,0x0c,0x2f,0x23,0xa4,0x0c,0x6f,0x02,0x0c,0x03,0xad,
   0x21,0x00,0x02,0x8b,0x20,0x04,0x40,0xad,0x02,0xa4,0x0c,0x2f,0x03,0xa4,0x0c,0x6f,0x02,0x0c,0x04,0xad,
   0x22,0xa4,0x0c,0x2f,0x23,0xa4,0x0c,0x6f,0x02,0x0c,0x05,0xad,0x20,0x04,0x41,0xad,0x02,0xa4,0x0c,0x2f,
   0x03,0xa4,0x0c,0x6f,0x02,0x0c,0x06,0xad,0x22,0xa4,0x0c,0x2f,0x23,0xa4,0x0c,0x6f,0x02,0x0c,0x07,0xad,
   0x21,0x00,0x02,0x8b,0x00,0x00,0x04,0x91,0xe7,0x04,0x00,0x71,0x01,0xfc,0xff,0x54,0xc0,0x03,0x5f,0xd6]

theorem linked : bytes (kernel 2 0).image = prep64 := by decide +kernel

private theorem pair_price (split : Bool) (off : Nat) :
    price (pair split off) = [⟨.spill,[x 0,v 2],[]⟩,⟨.spill,[x 0,v 3],[]⟩] := by
  cases split <;> rfl

/-- Splitting pair stores leaves the priced trace unchanged. -/
theorem split_blind (rows mask : Nat) :
    price (kernel rows mask).trace = price (kernel rows 0).trace := by
  have same (r : Nat) : price (row mask r) = price (row 0 r) := by
    simp only [row,quad,price_append,pair_price]
  apply Kernel.blind (k := kernel rows mask) (l := kernel rows 0) rfl
  show price (_ ++ _) = price (_ ++ _)
  rw [price_append,price_append]
  congr 1
  unfold price
  rw [List.flatMap_assoc,List.flatMap_assoc]
  exact congrArg (List.flatMap · _) (funext same)

end Accelerando.Prep
