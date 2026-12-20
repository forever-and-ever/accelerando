import Accelerando.ISA.AArch64.Stencil
import Accelerando.ISA.Cursor
import Accelerando.ISA.AArch64.Tile
import Accelerando.Specs.Words

namespace Accelerando.AArch64.Stencil
open AAPCS64

/-- P0 and P1 track prefix lengths until a compare can leave a
    non-prefix mask. The projected state then forbids reuse of that
    predicate without initialization. Only C and Z are consulted. -/
structure File where
  x : Nat → Word
  v : Nat → Memory
  active : Nat → Option Nat
  carry : Bool
  z : Bool

def initial (r : Registers) : File :=
  ⟨r.x,r.v,fun _ => none,false,false⟩

def returned (r : Registers) (s : File) : Registers :=
  {r with x := s.x, v := s.v, pc := s.x 30}

def File.num (s : File) (i : Nat) := (s.x i).toNat

def File.setX (s : File) (d : Nat) (a : Word) :=
  {s with x := fun j => if j = d then a else s.x j}

def File.setV (s : File) (d : Nat) (a : Memory) :=
  {s with v := fun j => if j = d then a else s.v j}

def File.setP (s : File) (d : Nat) (a : Option Nat) :=
  {s with active := fun j => if j = d then a else s.active j}

def mask : Word := 0x8080808080808080

def qload (m : Memory) (a n : Nat) : Memory :=
  fun i => if i < n then m (a+i) else 0

def dload (m : Memory) (a : Nat) : Word := Words.pack fun i => m (a+i.val)

def nonnegative (v : Memory) := (List.range 16).all fun i => (v i).toNat < 128

def step (mem : Memory) (s : File) : Insn → File
  | .align d n => s.setX d (BitVec.ofNat 64 (s.num n / 16 * 16))
  | .nibble d n => s.setX d (BitVec.ofNat 64 (s.num n % 16))
  | .high d n => s.setX d (s.x n &&& mask)
  | .plus d n m => s.setX d (BitVec.ofNat 64 (s.num n + s.num m))
  | .minus d n m => s.setX d (BitVec.ofNat 64 (2^64 + s.num n - s.num m))
  | .add d n i => s.setX d (BitVec.ofNat 64 (s.num n + i))
  | .sub d n i => s.setX d (BitVec.ofNat 64 (2^64 + s.num n - i))
  | .subs d n i =>
      let v := BitVec.ofNat 64 (2^64 + s.num n - i)
      {s.setX d v with carry := decide (i ≤ s.num n), z := v == 0}
  | .zero d => s.setX d 0
  | .orX d n m => s.setX d (s.x n ||| s.x m)
  | .orV d n m => s.setV d (fun i => s.v n i ||| s.v m i)
  | .whilelo p m =>
      let count := min 16 (s.num m)
      {s.setP p (some count) with carry := decide (count < 16), z := count == 0}
  | .ld1b d p n => s.setV d (qload mem (s.num n) ((s.active p).getD 0))
  | .ldr d n off => s.setV d (qload mem (s.num n + 16*off) 16)
  | .ldp d e n off =>
      let a := s.num n + 8*off
      (s.setX d (dload mem a)).setX e (dload mem (a+8))
  | .vl16 => s.setP 0 (some 16)
  | .negative =>
      {s.setP 0 none with z := nonnegative (s.v 0), carry := decide ((s.v 0 15).toNat < 128)}
  | .test => {s with z := s.z && s.x 2 == 0, carry := s.z}
  | .result => s.setX 0 (if s.z then 1 else 0)
  | .again _ | .skip .. | .ret => s

def Insn.next (s : File) (pc : Nat) : Insn → Nat
  | .again dist => if s.carry then pc-dist else pc+1
  | .skip n i dist => if s.num n / 2^i % 2 = 0 then pc+dist else pc+1
  | _ => pc+1

def inside (p n a len : Nat) :=
  p ≤ a ∧ a+len ≤ p+n ∧ 0 < len ∧ a%16+len ≤ 16

def permits (p len : Nat) (s : File) : Insn → Prop
  | .ld1b _ k n => ∃ count, s.active k = some count ∧ inside p len (s.num n) count
  | .ldr _ n i => inside p len (s.num n + 16*i) 16
  | .ldp _ _ n i => inside p len (s.num n + 8*i) 16
  | .negative => s.active 0 = some 16
  | _ => True

def execute (mem : Memory) (s : File) (path : List Insn) := path.foldl (step mem) s

def reader (mem : Memory) (p n : Nat) : ISA.Cursor Insn File :=
  ⟨.ret,Insn.next,permits p n,step mem⟩

abbrev Safe (mem : Memory) (p n : Nat) := (reader mem p n).Safe
abbrev Path (image : List Insn) (mem : Memory) (p n : Nat) := (reader mem p n).Path image
abbrev Runs (image : List Insn) (mem : Memory) (p n : Nat) := (reader mem p n).Runs image

variable {mem : Memory} {p n pc : Nat} {s : File} {image path : List Insn}

theorem Path.one {i : Insn} (fetch : image[pc]? = some i)
    (live : i ≠ .ret) (valid : permits p n s i) :
    Path image mem p n pc s [i] (i.next s pc) (step mem s i) :=
  ISA.Cursor.Path.one fetch live valid

def straight : Insn → Bool
  | .again _ | .skip .. | .ret => false
  | _ => true

abbrev Linear := ISA.Cursor.Linear straight

theorem Linear.run (line : Linear image pc path) (safe : Safe mem p n s path) :
    Path image mem p n pc s path (pc+path.length) (execute mem s path) := by
  refine ISA.Cursor.Linear.run ?_ line safe
  intro i h a j
  cases i <;> simp [straight,reader,Insn.next] at h ⊢

end Accelerando.AArch64.Stencil
