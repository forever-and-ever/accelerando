import Accelerando.ISA.Tape
import Accelerando.ISA.AArch64.Forms

namespace Accelerando.AArch64.Block
open Tape

inductive Logic where
  | xor | inter | union | diff
  deriving Repr, DecidableEq

def eval : Logic → BitVec 8 → BitVec 8 → BitVec 8
  | .xor => (· ^^^ ·)
  | .inter => (· &&& ·)
  | .union => (· ||| ·)
  | .diff => fun a b => a &&& ~~~b

inductive Access where
  | x | pair (second : Nat) | q
  deriving DecidableEq, Repr

inductive Insn where
  | load (how : Access) (dst base offset : Nat)
  | mix (vector : Bool) (op : Logic) (dst left right : Nat)
  | store (how : Access) (src base offset : Nat)
  deriving DecidableEq, Repr

def decode (w : Nat) : Option Insn := do
  guard (w < 2^32)
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  let second := w / 1024 % 32
  let pair := w / 32768 % 64 * 8
  let imm := w / 1024 % 4096
  if w &&& 0xffe00000 == 0xa9400000 && d != second then return .load (.pair second) d n pair
  if w &&& 0xffe00000 == 0xa9000000 then return .store (.pair second) d n pair
  if w &&& 0xffe0fc00 == 0xca000000 then return .mix false .xor d n m
  if w &&& 0xffe0fc00 == 0x6e201c00 then return .mix true .xor d n m
  if w &&& 0xffe0fc00 == 0x4e201c00 then return .mix true .inter d n m
  if w &&& 0xffe0fc00 == 0x4ea01c00 then return .mix true .union d n m
  if w &&& 0xffe0fc00 == 0x4e601c00 then return .mix true .diff d n m
  match w &&& 0xffc00000 with
  | 0xf9400000 => return .load .x d n (8*imm)
  | 0xf9000000 => return .store .x d n (8*imm)
  | 0x3dc00000 => return .load .q d n (16*imm)
  | 0x3d800000 => return .store .q d n (16*imm)
  | _ => none

/-- A pair can have one address even when it has two data beats. -/
def instructions : List Nat → Option (List (List Insn))
  | [0xc0,0x03,0x5f,0xd6] => some []
  | a::b::c::d::bs => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    let w := a + 256 * (b + 256 * (c + 256 * d))
    let rest ← instructions bs
    let lo := w % 32
    let hi := w / 1024 % 32
    let base := w / 32 % 32
    let off := w / 32768 % 64 * 16
    if w &&& 0xffe00000 == 0xad400000 && lo != hi then
      return [.load .q lo base off,.load .q hi base (off+16)] :: rest
    if w &&& 0xffe00000 == 0xad000000 then
      return [.store .q lo base off,.store .q hi base (off+16)] :: rest
    return [← decode w] :: rest
  | _ => none

def program (code : List Nat) := (instructions code).map List.flatten

abbrev Input (size : Nat) := Bool × Fin size
abbrev Lines (size : Nat) := Script Form (Input size) (Fin size) Logic
abbrev Lanes (size : Nat) := List (Wire (Input size) Logic)

structure State (size : Nat) where
  tape : Lines size := []
  regs : Bool → Nat → Lanes size := fun _ _ => []

variable {size : Nat}

def State.put (s : State size) (q : Bool) (reg : Nat) (vs : Lanes size) :
    Option (State size) := do
  guard (if q then reg < 8 ∨ 16 ≤ reg ∧ reg < 32 else 3 ≤ reg ∧ reg ≤ 17)
  return {s with regs := fun bank i => if bank = q ∧ i = reg then vs else s.regs bank i}

def State.push (s : State size) (f : Form) (row : Step (Input size) (Fin size) Logic) :
    State size × Lanes size :=
  let wires := row.output.zipIdx.map fun (v,i) => ⟨s.tape.length,i,v⟩
  ({s with tape := s.tape ++ [⟨f,row⟩]},wires)

def Access.vector : Access → Bool
  | .q => true
  | _ => false

def Access.width : Access → Nat
  | .x => 8
  | _ => 16

def Access.form : Access → Form
  | .x => .single
  | .q => .wide
  | .pair _ => .pair

def span (off width : Nat) : Option (List (Fin size)) := do
  if h : off + width ≤ size then
    return (List.finRange width).map fun i => ⟨off+i.val,by omega⟩
  else none

def advance (s : State size) : Insn → Option (State size)
  | .load how dst base off => do
    guard (base = 1 ∨ base = 2)
    let ks : List (Fin size) ← span off how.width
    let (next,vs) := s.push how.form (.read (ks.map fun i => (base == 2,i)))
    match how with
    | .pair snd => (← next.put false dst (vs.take 8)).put false snd (vs.drop 8)
    | _ => next.put how.vector dst vs
  | .mix q op dst left right => do
    let a := s.regs q left
    let b := s.regs q right
    guard (a.length = (if q then 16 else 8) ∧ b.length = a.length)
    let (next,vs) := s.push (if q then .vector else .integer) (.mix op (a.zip b))
    next.put q dst vs
  | .store how src base off => do
    guard (base = 0)
    let js : List (Fin size) ← span off how.width
    let vs := match how with
      | .pair snd => s.regs false src ++ s.regs false snd
      | _ => s.regs how.vector src
    guard (vs.length = how.width)
    return (s.push (if how.vector then .vectorStore else .store) (.write js vs)).1

def wires (size : Nat) (code : List Insn) : Option (Lines size) := do
  let final ← code.foldlM advance ({} : State size)
  return final.tape ++ [⟨.ret,.leave⟩]

def compile (size : Nat) (bytes : List Nat) : Option (Lines size) :=
  (program bytes).bind (wires size)

end Accelerando.AArch64.Block
