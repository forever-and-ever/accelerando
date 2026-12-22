import Accelerando.ISA.X86.Calling
import Accelerando.Specs.Widening

namespace Accelerando.X86.AVX2
open SysV Widen

inductive Insn where
  | read (m : Mode) (v off : Nat)
  | write (v off : Nat)
  | indexedRead (m : Mode) (v scale off : Nat)
  | indexedWrite (v scale off : Nat)
  | clear | pad
  | cmp (n : Nat)
  | add (r n : Nat)
  | sub (n : Nat)
  | jne | vzu | ret
  deriving DecidableEq, Repr

abbrev Image := List Insn
def ending : Image := [.vzu,.ret]

def op (n : Nat) : Option Mode := do
  guard (0x20 ≤ n && n < 0x40)
  let kind ← match n%16 with
    | 0 => some Size.bh
    | 1 => some Size.bs
    | 2 => some Size.bd
    | 3 => some Size.hs
    | 4 => some Size.hd
    | 5 => some Size.sd
    | _ => none
  return ⟨kind,n < 0x30⟩

def operand (load : Option Mode) (modrm : Nat) (xs : List Nat) :
    Option (Insn × List Nat) := do
  guard (modrm < 128)
  let base := if load.isSome then 7 else 2
  let (index,xs) ← if modrm%8 = 4 then do
    let sib::tail := xs | none
    guard (sib < 256 && sib%64 = base)
    pure (some (2^(sib/64)),tail)
  else if modrm%8 = base then some (none,xs) else none
  let v := modrm/8%8
  let (n,tail) ← if modrm < 64 then some (0,xs) else do
    let n::tail := xs | none
    guard (0 < n && n < 128)
    pure (n,tail)
  return (match load,index with
    | some m,some k => .indexedRead m v k n
    | some m,none => .read m v n
    | none,some k => .indexedWrite v k n
    | none,none => .write v n,tail)

def decode : List Nat → Option (Insn × List Nat)
  | 0xc4::0xe2::0x7d::n::r::xs => do operand (some (← op n)) r xs
  | 0xc5::0xfd::0x7f::r::xs => operand none r xs
  | 0x48::0x83::0xc0::n::xs => if 0 < n ∧ n < 128 then some (.add 0 n,xs) else none
  | 0x48::0x3d::a::b::0::0::xs =>
    if a < 256 ∧ b < 256 then some (.cmp (a+256*b),xs) else none
  | 0x48::0x83::0xc7::n::xs => if 0 < n ∧ n < 128 then some (.add 7 n,xs) else none
  | 0x48::0x81::0xc2::128::0::0::0::xs => some (.add 2 128,xs)
  | 0x48::0x83::0xee::n::xs => if 0 < n ∧ n < 128 then some (.sub n,xs) else none
  | _ => none

/-- Decode one backwards branch to the loop header and an exact epilogue.
    The PC counts bytes rather than instructions. -/
def parse (pc : Nat) (xs : List Nat) : Nat → Option Image
  | 0 => none
  | n+1 => match xs with
    | [0x75,off,0xc5,0xf8,0x77,0xc3] =>
      if pc+2+off = 256 ∧ 128 ≤ off ∧ off < 256 then some [.jne] else none
    | _ => do
      let (i,tail) ← decode xs
      return i::(← parse (pc+(xs.length-tail.length)) tail n)

abbrev body (code : List Nat) := parse 0 code code.length
abbrev Entry := Call Registers Memory

def num (s : Entry) (r : Nat) := (s.regs.gpr r).toNat

def set (reg : Registers) (r n : Nat) : Registers :=
  {reg with
    gpr := fun i => if i = r then BitVec.ofNat 64 n else reg.gpr i
    zero := (BitVec.ofNat 64 n == 0)}

def step (s : Entry) : Insn → Entry
  | .read m v k =>
    let y := Widen.load m s.data (num s 7+k) (2*m.lanes)
    {s with regs := {s.regs with ymm := fun i => if i = v then y else s.regs.ymm i}}
  | .write v k => {s with data := ByteBank.write s.data (num s 2 + k) 32 (s.regs.ymm v)}
  | .indexedRead m v scale k =>
    let y := Widen.load m s.data (num s 7+num s 0*scale+k) (2*m.lanes)
    {s with regs := {s.regs with ymm := fun i => if i = v then y else s.regs.ymm i}}
  | .indexedWrite v scale k =>
    {s with data := ByteBank.write s.data (num s 2+num s 0*scale+k) 32 (s.regs.ymm v)}
  | .clear => {s with regs := set s.regs 0 0}
  | .cmp n => {s with regs := {s.regs with zero := num s 0 == n}}
  | .add r n => {s with regs := set s.regs r (num s r+n)}
  | .sub n => {s with regs := set s.regs 6 (num s 6+2^64-n)}
  | _ => s

def permits (x : Slice) (s : Entry) : Insn → Prop
  | .read m _ k => x.p ≤ num s 7+k ∧ num s 7+k+2*m.stride ≤ x.input x.n
  | .write _ k => x.d ≤ num s 2+k ∧ num s 2+k+32 ≤ x.output x.n ∧ (num s 2+k)%32 = 0
  | .indexedRead m _ scale k =>
    let a := num s 7+num s 0*scale+k
    x.p ≤ a ∧ a+2*m.stride ≤ x.input x.n
  | .indexedWrite _ scale k =>
    let a := num s 2+num s 0*scale+k
    x.d ≤ a ∧ a+32 ≤ x.output x.n ∧ a%32 = 0
  | _ => True

def safe (x : Slice) (s : Entry) : Image → Prop
  | [] => True
  | i::is => permits x s i ∧ safe x (step s i) is

def lap (xs : Image) (s : Entry) := xs.foldl step s

def loop (x : Slice) (xs : Image) :=
  ISA.Loop (fun s => safe x s xs) (lap xs) (fun s => s.regs.zero)

def trace (xs : Image) (t : Nat) := (List.replicate t xs).flatten ++ ending

def cpu (x : Slice) (code : List Nat) : Behavior Entry Image :=
  .graph fun s t ops => ∃ xs n u, body code = some xs ∧ loop x xs s n u ∧
    t = {u with regs := resume u.regs} ∧ ops = trace xs n

def startBytes : List Nat :=
  [0x31,0xc0,0x66,0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]

def start : Image := [.clear,.pad]

def indexed (x : Slice) (code : List Nat) : Behavior Entry Image :=
  .graph fun s t ops =>
    code.take startBytes.length = startBytes ∧
    ∃ xs n u, body (code.drop startBytes.length) = some xs ∧
      loop x xs (lap start s) n u ∧ t = {u with regs := resume u.regs} ∧
      ops = start ++ trace xs n

end Accelerando.X86.AVX2
