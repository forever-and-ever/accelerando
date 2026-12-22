import Accelerando.ISA.AArch64.Scalable
import Accelerando.Results.Widen.Adversary

namespace Accelerando.Falx
open AArch64.Scalable
open Widen (Mode Slice)

def span (l : Length) (m : Mode) := 8*l.count m.b
def amount (l : Length) (m : Mode) (k : Nat) := 2^k*span l m

/-- A source row always advances an integral number of whole VLs,
    including the eightfold widening. -/
def advance (m : Mode) := 8*m.stride/16

theorem increment (l : Length) (m : Mode) : span l m * m.src = advance m * l.size := by
  have multiple : advance m * 16 = 8*m.stride := by
    obtain ⟨t,b⟩ := m
    cases t <;> cases b <;> decide
  change 8*(l.sectors*m.lanes)*m.src = advance m * (l.sectors*16)
  rw [Nat.mul_comm l.sectors 16,← Nat.mul_assoc (advance m),multiple,Mode.stride]
  ac_rfl

def setup (m : Mode) (k : Nat) : List Insn :=
  [.ptrue m.b,.count m.b] ++ if k = 0 then [] else [.scale k]

def reads (m : Mode) (n : Nat) := (List.range n).map fun j => Insn.load m j j
def writes (m : Mode) (n : Nat) := (List.range n).map fun j => Insn.store m.b j j

def row (m : Mode) : List Insn :=
  reads m 8 ++ writes m 8 ++ [.addvl 0 (advance m),.addvl 2 8]

def sweep (m : Mode) (n : Nat) := (List.replicate n (row m)).flatten
def back (k : Nat) := Insn.back (18*2^k+1)
def lap (m : Mode) (k : Nat) := sweep m (2^k) ++ [.sub,back k]
def image (m : Mode) (k : Nat) := setup m k ++ lap m k ++ [.ret]
def program (m : Mode) (k : Nat) := bytes (image m k)
def trace (m : Mode) (k t : Nat) := setup m k ++ (List.replicate t (lap m k)).flatten ++ [.ret]

theorem setup_size (m : Mode) (k : Nat) : (setup m k).length = (if k = 0 then 2 else 3) := by
  by_cases h : k = 0 <;> simp [setup,h]

theorem sweep_size (m : Mode) (n : Nat) : (sweep m n).length = 18*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sweep at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,show (row m).length = 18 from rfl]
    omega

theorem executed (m : Mode) (k t : Nat) :
    (trace m k t).length = (if k = 0 then 3 else 4)+(18*2^k+2)*t := by
  have parts : (List.replicate t (lap m k)).flatten.length = (18*2^k+2)*t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
      simp [lap,sweep_size]
  simp only [trace,List.length_append,setup_size,parts,List.length_cons,List.length_nil]
  split <;> omega

structure Fit (x : Slice) (l : Length) (k t : Nat) : Prop where
  base : x.d%16 = 0
  shift : k ≤ 3
  trips : 0 < t
  total : x.n = t*amount l x.mode k

theorem Fit.sectors {x : Slice} {l : Length} {k t : Nat} (h : Fit x l k t) :
    x.units = 8*(t*2^k)*l.sectors := by
  have vol : x.n*x.mode.dst = 8*(t*2^k)*l.sectors*16 := by
    rw [h.total,amount,span,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,l.fills,Length.size]
    ac_rfl
  rw [Slice.units,h.base,vol]; omega

def Sound (m : Mode) (k : Nat) : Prop :=
  (image m k).all Insn.valid ∧ (setup m k).all straight ∧ (sweep m (2^k)).all straight

theorem sound (m : Mode) (k : Nat) (hk : k ≤ 3) : Sound m k := by
  have bound : m.b ≤ 3 ∧ advance m < 32 := by
    obtain ⟨t,b⟩ := m
    cases t <;> cases b <;> decide
  have readsOk : (reads m 8).all Insn.valid ∧ (reads m 8).all straight := by
    simp [reads,List.all_eq_true,Insn.valid,straight]
  have writesOk : (writes m 8).all Insn.valid ∧ (writes m 8).all straight := by
    simp [writes,List.all_eq_true,Insn.valid,straight,bound.1]
  have sweepOk (n : Nat) : (sweep m n).all Insn.valid ∧ (sweep m n).all straight := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      unfold sweep at *
      simp [List.replicate_succ,row,readsOk,writesOk,Insn.valid,bound.2,straight]
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have yes := sweepOk (2^k)
  by_cases e : k = 0
  · simp [Sound,image,setup,lap,yes,back,Insn.valid,bound.1,straight,if_pos e]
    omega
  simp [Sound,image,setup,lap,yes,back,Insn.valid,bound.1,straight,e]
  omega

end Accelerando.Falx
