import Accelerando.ISA.AArch64.Bitwise
import Accelerando.ISA.AArch64.Calling

namespace Accelerando.AArch64.Panel
open Block

/-- A sector tag names a producer. The expression is independent
    evidence of its value, including the logical operation and order. -/
inductive Kind where
  | left | right | mix | write
  deriving DecidableEq, Repr

abbrev Name := Kind × Nat
abbrev Expr := Tape.Term (Bool × Nat) Logic

structure Deck where
  order : List Name := []
  output : List (Nat × Expr) := []
  deriving DecidableEq, Repr

structure Machine where
  deck : Deck := {}
  regs : Nat → Option (Name × Expr) := fun _ => none

local instance (q : Nat) : Decidable (allowed q) := by unfold allowed; infer_instance

def Machine.put (s : Machine) (q : Nat) (name : Name) (e : Expr) : Option Machine := do
  guard (allowed q)
  return {deck := {s.deck with order := name :: s.deck.order},
          regs := fun i => if i = q then some (name,e) else s.regs i}

/-- Only accept this dataflow grammar for witnesses. A sector may
    alias an input: once written, re-reading either input there would
    require store forwarding rather than a read of the incoming value. -/
def Machine.load (s : Machine) (q b i : Nat) : Option Machine := do
  guard (b = 1 ∨ b = 2)
  guard (s.deck.output.all fun p => p.1 != i)
  let right := b == 2
  s.put q (if right then .right else .left,i) (.read (right,i))

def Machine.store (s : Machine) (q i : Nat) : Option Machine := do
  let (name,v) ← s.regs q
  guard (name = (.mix,i))
  return {s with deck := ⟨(.write,i) :: s.deck.order,(i,v) :: s.deck.output⟩}

def Machine.next (sectors : Nat) (s : Machine) : List Block.Insn → Option Machine
  | [.load .q x b p,.load .q y c r] => do
    guard (p % 32 = 0 ∧ p/16+1 < sectors ∧ c = b ∧ r = p+16)
    (← s.load x b (p/16)).load y b (p/16+1)
  | [.mix true op d x y] => do
    let (a,u) ← s.regs x
    let (b,v) ← s.regs y
    guard (a.1 = .left ∧ b = (.right,a.2))
    s.put d (.mix,a.2) (.binary op u v)
  | [.store .q x 0 p,.store .q y 0 r] => do
    guard (p % 32 = 0 ∧ p/16+1 < sectors ∧ r = p+16)
    (← s.store x (p/16)).store y (p/16+1)
  | _ => none

abbrev Groups := List (List Block.Insn)

def summarize (sectors : Nat) (code : Groups) : Option Deck := do
  let s ← code.foldlM (Machine.next sectors) {}
  return {s.deck with order := s.deck.order.reverse}

/-- One expression per Q register; evaluate it independently at
    each of the sixteen byte positions. Outputs are last write first. -/
def Deck.run (d : Deck) (src : Bool → Nat → BitVec 8) (dst : Nat → BitVec 8)
    (i : Nat) : BitVec 8 :=
  match d.output.lookup (i/16) with
  | none => dst i
  | some t => t.eval Block.eval fun k => src k.1 (16*k.2+i%16)

def le (w : Nat) := [w%256,w/256%256,w/65536%256,w/16777216]

/-- MOVZ X3,#n; panel; ADD X{1,2,0},X{1,2,0},#512;
    SUBS X3,X3,#1; B.NE to first panel instruction; RET X30. -/
def end512 (bytes : Nat) :=
  [0x91080021,0x91080042,0x91080000,0xf1000463,
    0x54000001 + 32*(2^19 - (bytes/4+4)),0xd65f03c0].flatMap le

def split512 (body : List Nat) : Option Groups := do
  let k := body.length - 24
  guard (k % 4 = 0 ∧ k / 4 + 4 ≤ 2^18 ∧ body.drop k = end512 k)
  instructions (body.take k ++ AAPCS64.ret)

def open512 (body : List Nat) := (split512 body).bind (summarize 32)

def unpack : List Nat → Option (Nat × Groups)
  | a::b::c::d::body => do
    guard (a < 256 ∧ b < 256 ∧ 128 ≤ c ∧ c < 160 ∧ d = 210 ∧ a%32 = 3)
    let n := a/32 + b*8 + (c-128)*2048
    guard (n > 0)
    return (n,← split512 body)
  | _ => none

def decode512 (code : List Nat) : Option (Nat × Deck) := do
  let (n,ins) ← unpack code
  return (n,← summarize 32 ins)

theorem raw {code : List Nat} {n : Nat} {d : Deck} (h : decode512 code = some (n,d)) :
    ∃ ins, unpack code = some (n,ins) ∧ summarize 32 ins = some d := by
  unfold decode512 at h
  cases e : unpack code with
  | none => simp [e] at h
  | some z =>
    obtain ⟨k,ins⟩ := z
    cases r : summarize 32 ins <;> simp [e,r] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,rfl,r⟩

theorem movz {n : Nat} (lo : 0 < n) (hi : n < 65536) (body : List Nat) :
    decode512 (le (0xd2800003 + 32*n) ++ body) = (open512 body).map (n,·) := by
  let w := 0xd2800003 + 32*n
  have ok : w%256 < 256 ∧ w/256%256 < 256 ∧ 128 ≤ w/65536%256 ∧
      w/65536%256 < 160 ∧ w/16777216 = 210 ∧ w%256%32 = 3 := by unfold w; omega
  have count : w%256/32 + w/256%256*8 + (w/65536%256-128)*2048 = n := by unfold w; omega
  change decode512 (w%256::w/256%256::w/65536%256::w/16777216::body) = _
  rw [decode512,unpack]
  simp only [guard,if_pos ok,pure_bind,count,if_pos lo,open512]
  cases split512 body with
  | none => rfl
  | some ins => cases h : summarize 32 ins <;> simp [h]

end Accelerando.AArch64.Panel
