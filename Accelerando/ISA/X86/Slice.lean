import Accelerando.Bounds.Port
import Accelerando.Bounds.ReadWindow
import Accelerando.ISA.X86.Calling

namespace Accelerando.X86.SysV.Slice

abbrev Entry := Call Registers Memory
abbrev Query := Nat ⊕ Unit
abbrev Trace := List Query
abbrev Report := Nat → Nat → Memory → Nat

def base (s : Entry) := (s.regs.gpr 7).toNat
def size (s : Entry) := (s.regs.gpr 6).toNat
/-- The empty slice occupies no space, even at a dangling address. -/
def separate (depth : Nat) (s : Entry) :=
  size s = 0 ∨ base s + size s + depth ≤ (sp s.regs).toNat ∨
    (sp s.regs).toNat + 8 ≤ base s

def legal (s : Entry) :=
  size s < 2^63 ∧ base s + size s < 2^64 ∧ separate 128 s

def observe (s : Entry) := (s.data,(s.regs.gpr 0).toNat)
def expect (answer : Report) (s : Entry) := (s.data,answer (base s) (size s) s.data)

def task (answer : Report) := Contract.observing legal (expect answer) observe
def function (answer : Report) := abi.protect Call.regs (task answer)

/-- Both callees get the larger declared extent, in addition to the
    ABI minimum. Reserving it restricts callers, not the instruction set. -/
def room (depth : Nat) (s : Entry) :=
  depth ≤ (sp s.regs).toNat ∧ separate depth s

def under (answer : Report) (domain : Entry → Prop) : Contract Entry :=
  { function answer with pre := domain }

def seed (r : Registers) (z : Memory × Bool) : Entry :=
  ⟨{r with slot := continuation z.2},z.1⟩

/-- One caller family per length. No window intersects both the input
    and the return slot. Hold registers fixed and vary both independently. -/
structure Placement (w : Nat) (domain : Entry → Prop) (n : Nat) where
  regs : Registers
  length : (regs.gpr 6).toNat = n
  apart : (regs.gpr 7).toNat + n + w ≤ (sp regs).toNat + 1 ∨
    (sp regs).toNat + 8 + w ≤ (regs.gpr 7).toNat + 1
  legal : ∀ z, domain (seed regs z)

def Rich (w : Nat) (domain : Entry → Prop) :=
  ∀ s, domain s → Nonempty (Placement w domain (size s))

variable {n w : Nat} {domain : Entry → Prop}

def Placement.origin (p : Placement w domain n) := (p.regs.gpr 7).toNat

theorem Placement.size_eq (p : Placement w domain n) (z : Memory × Bool) :
    size (seed p.regs z) = n := p.length

private def caller (n : Nat) : Registers where
  gpr := fun i => match i with
    | 4 => 0x40008
    | 6 => BitVec.ofNat 64 n
    | 7 => 0x1000000
    | _ => 0
  ymm := fun _ _ => 0
  slot := 0
  pc := 0x80000
  zero := false
  df := false
  x87 := true
  cw := 0x037f
  mxcsrControl := 0x7e

theorem ordinary (answer : Report) (space : 0x40008 + 8 + w ≤ 0x1000000 + 1) :
    Rich w (function answer).pre := by
  intro s h
  let n := size s
  have ok : n < 2^63 := h.2.1
  have len : ((caller n).gpr 6).toNat = n :=
    Nat.mod_eq_of_lt (show n < 2^64 from Nat.lt_trans ok (by decide))
  refine ⟨caller n,len,Or.inr space,?_⟩
  intro z
  constructor
  · exact ⟨(by decide : 128 ≤ 0x40008),(by decide : 0x40008 % 16 = 8),
      (by decide : 0x40008 + 8 < 2^64),rfl,rfl⟩
  change legal (seed (caller n) z)
  unfold legal separate
  rw [show size (seed (caller n) z) = n from len]
  refine ⟨ok,?_,Or.inr (Or.inr ?_)⟩
  · change 0x1000000 + n < 2^64
    omega
  · exact (by decide : 0x40008 + 8 ≤ 0x1000000)

def trial (p : Placement w domain n) (answer : Report) :
    Experiment (under answer domain) (Prod.map (answer p.origin n) continuation) where
  start := seed p.regs
  legal := p.legal
  extract t := ((t.regs.gpr 0).toNat,t.regs.pc)
  result z t post := by
    have eq := (Prod.mk.inj post.2).2
    change (t.regs.gpr 0).toNat = answer p.origin (size (seed p.regs z)) z.1 at eq
    rw [p.size_eq] at eq
    exact Prod.ext eq (congrArg View.pc post.1)

def reveal (w : Nat) := Basis.joint (readWindow (V := BitVec 8) w) (fun b : Bool => fun _ : Unit => b)

/-- Each paid window may reveal either input bytes or the link. The
    transcript need not describe the witness's instructions or schedule. -/
def Admitted (w : Nat) (answer : Report) (domain : Entry → Prop) (p : Behavior Entry Trace) :=
  ∀ s, domain s → ∃ place : Placement w domain (size s),
    ∀ z, (trial place answer).Replay (reveal w) z List.length p

def withReturn (starts : List Nat) (_ : Unit) : Trace :=
  starts.map Sum.inl ++ [.inr ()]

/-- Never give control the unobserved link. -/
def blind (r : Registers) := {r with slot := 0}

/-- A flat initial byte store including stack contents and constants. -/
def flat (context : Registers → Memory) (s : Entry) (k : Nat) : BitVec 8 :=
  let link := (sp s.regs).toNat
  if base s ≤ k ∧ k < base s + size s then s.data k
  else if link ≤ k ∧ k < link+8 then s.regs.slot.extractLsb' (8*(k-link)) 8
  else context (blind s.regs) k

def Placement.channel (p : Placement w domain n) (a : Nat) : Query :=
  let link := (sp p.regs).toNat
  if a < link+8 ∧ link < a+w then .inr () else .inl a

/-- A window that touches the slot cannot touch the slice. Unknown
    bytes outside both ranges are fixed across the caller family. -/
theorem Placement.cell (p : Placement w domain n) (context : Registers → Memory)
    (x y : Memory × Bool) (a : Nat)
    (same : reveal w x (p.channel a) = reveal w y (p.channel a))
    (k : Nat) (inside : a ≤ k ∧ k < a+w) :
    flat context (seed p.regs x) k = flat context (seed p.regs y) k := by
  have gap := p.apart
  have len := p.length
  dsimp +instances only [flat,base,size,seed,sp,blind]
  dsimp only [channel] at same
  unfold sp at same gap
  split
  · rw [if_neg (by omega)] at same
    have eq : readWindow w x.1 a = readWindow w y.1 a := Sum.inl.inj same
    have byte := congrFun eq ⟨k-a,by omega⟩
    simpa only [readWindow, show a+(k-a) = k by omega] using byte
  split
  · rw [if_pos (by omega)] at same
    have eq : x.2 = y.2 := Sum.inr.inj same
    rw [eq]
  · rfl

/-- Replay needs no promise about the result. Reconstructing the memory
    frame can use the entry state, but RAX and PC must come from control. -/
theorem localReads {S E : Type} {answer : Report} {read write : E → Nat}
    (rich : Rich w domain)
    (machine : Store.Machine S Nat (BitVec 8) E)
    (enter : Registers → S) (exit : S → Registers)
    (context : Registers → Memory) (frame : Entry → Memory → Memory)
    (trace : List E → Trace)
    (paid : machine.Funds (fun a k => a ≤ k ∧ k < a+w) read write)
    (budget : ∀ es, demand read es ≤ (trace es).length) :
    Admitted w answer domain (Store.Port.framed {
      machine
      enter := fun s => enter (blind s.regs)
      load := flat context
      leave := fun u cells => ⟨exit u,cells⟩
      trace } (fun s t => ⟨t.regs,frame s t.data⟩)) := by
  intro s h
  obtain ⟨place⟩ := rich s h
  refine ⟨place,?_⟩
  intro z
  apply Store.Port.covered _ _ _ _ _ paid budget _ place.channel (place.cell context z)
  · intros; rfl
  · intro; rfl

end Accelerando.X86.SysV.Slice
