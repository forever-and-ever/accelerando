import Accelerando.ISA.AArch64.Tile
import Accelerando.Specs.Words

namespace Accelerando.AArch64.Harvest
open Words AAPCS64 Tile

inductive Insn where
  | single (dst index : Nat)
  | pair (low high index : Nat)
  | mix (op : Op) (out left right : Nat)
  deriving DecidableEq, Repr

/-- Base X0, unsigned word offsets, no writeback, no shifted operands. -/
def decode (w : Nat) : Option Insn := do
  guard (w < 2^32)
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  if w &&& 0xffe0fc00 == 0x8b000000 then return .mix .sum d n m
  match ← Block.decode w with
  | .load .x x 0 off => return .single x (off/8)
  | .load (.pair r) x 0 off => return .pair x r (off/8)
  | .mix false .xor x a b => return .mix .xor x a b
  | _ => none

def body : List Nat → Option (List Insn)
  | [0xc0,0x03,0x5f,0xd6] => some []
  | a::b::c::d::bs => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    return (← decode (a + 256*(b + 256*(c + 256*d)))) :: (← body bs)
  | _ => none

def load (m : Memory) (addr : Nat) := pack (fun j => m (addr+j.val))

def mix (op : Op) := op.fuse.mix

def put (r : Registers) (i : Nat) (x : Words.Word) :=
  {r with x := fun j => if j = i then x else r.x j}

def step (m : Memory) (r : Registers) : Insn → Registers
  | .single d i => put r d (load m (base r 0 + 8*i))
  | .pair a b i =>
    let p := base r 0 + 8*i
    put (put r a (load m p)) b (load m (p+8))
  | .mix op d a b => put r d (mix op (r.x a) (r.x b))

def allowed (r : Nat) := r ≤ 17

/-- The program reads a single range of memory with its original
    pointer. SP, X18, LR and callee-saved registers stay untouched. -/
def legal (n ptr : Nat) (r : Registers) : Insn → Prop
  | .single d i => allowed d ∧ base r 0 = ptr ∧ i < n ∧ base r 0 + 8*i + 8 ≤ ptr + 8*n
  | .pair a b i => allowed a ∧ allowed b ∧ a ≠ b ∧ base r 0 = ptr ∧ i+1 < n ∧
    base r 0 + 8*i + 16 ≤ ptr + 8*n
  | .mix _ d a b => allowed d ∧ a < 31 ∧ b < 31

def safe (n ptr : Nat) (m : Memory) : Registers → List Insn → Prop
  | _,[] => True
  | r,i::is => legal n ptr r i ∧ safe n ptr m (step m r i) is

abbrev Port := Nat × Bool
abbrev Key (n : Nat) := Fin n × Port
abbrev Expr (n : Nat) := Tape.Term (Key n) Op
abbrev Value (n : Nat) := Tape.Wire (Key n) Op

structure Event (n : Nat) where
  node : Palette.Node Block.Form
  rows : List (Fin n) := []
  deriving Repr

structure State (n : Nat) where
  log : List (Event n) := []
  regs : Nat → Option (Value n) := fun _ => none

variable {n : Nat}

def State.record (s : State n) (r : Nat) (v : Value n) :=
  {s with regs := fun j => if j = r then some v else s.regs j}

def probe (i : Fin n) (atJob : Nat) (second : Bool) : Value n :=
  ⟨atJob,second.toNat,.read (i,atJob,second)⟩

def State.next (s : State n) : Insn → Option (State n)
  | .single d i =>
    if ok : d ≤ 17 ∧ s.regs 0 = none ∧ i < n then
      let row : Fin n := ⟨i,ok.2.2⟩
      let t := s.record d (probe row s.log.length false)
      some {t with log := s.log ++ [⟨{form := .single},[row]⟩]}
    else none
  | .pair a b i =>
    if ok : a ≤ 17 ∧ b ≤ 17 ∧ a ≠ b ∧ s.regs 0 = none ∧ i+1 < n then
      let low : Fin n := ⟨i,by omega⟩
      let high : Fin n := ⟨i+1,ok.2.2.2.2⟩
      let t := (s.record a (probe low s.log.length false)).record b (probe high s.log.length true)
      some {t with log := s.log ++ [⟨{form := .pair},[low,high]⟩]}
    else none
  | .mix op d a b =>
    if d ≤ 17 ∧ a < 31 ∧ b < 31 then
      match s.regs a,s.regs b with
      | some l,some r =>
        let t := s.record d ⟨s.log.length,0,.binary op l.term r.term⟩
        some {t with log := s.log ++ [⟨⟨.integer,[l.source,r.source]⟩,[]⟩]}
      | _,_ => none
    else none

structure Deck (n : Nat) where
  events : List (Event n)
  root : Expr n
  deriving Repr

def finish (s : State n) : Option (Deck n) :=
  (s.regs 0).map fun v => ⟨s.log ++ [⟨{form := .ret},[]⟩],v.term⟩

def initial (branch : Bool) : State n where
  log := if branch then [⟨{form := .choice},[]⟩] else []

def assemble (n : Nat) (branch : Bool) (code : List Insn) :=
  (code.foldlM State.next (initial branch : State n)).bind finish

def readback (n : Nat) (branch : Bool) (bytes : List Nat) :=
  (body bytes).bind (assemble n branch)

def input (s : Entry) : Puncture.Board n 8 Words.Byte :=
  fun j i => s.data (base s.regs 0 + 8*i.val + j.val)

def contract (n : Nat) (op : Op) : Contract Entry := abi.protect Call.regs
  ⟨fun s => base s.regs 0 % 8 = 0 ∧ base s.regs 0 + 8*n ≤ 2^64,
   fun s t => t.data = s.data ∧ t.regs.x 0 = result op (input (n := n) s)⟩

def execute (s : Entry) (code : List Insn) : Entry :=
  ⟨resume (code.foldl (step s.data) s.regs),s.data⟩

def machine (n : Nat) (branch : Bool) (bytes : List Nat) : Behavior Entry (Deck n) :=
  Behavior.graph fun s t d =>
    ∃ code, body bytes = some code ∧ assemble n branch code = some d ∧
      safe n (base s.regs 0) s.data s.regs code ∧ t = execute s code

end Accelerando.AArch64.Harvest
