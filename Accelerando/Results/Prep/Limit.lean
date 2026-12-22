import Accelerando.Bounds.Dirty
import Accelerando.Results.Prep.Rate
import Accelerando.Results.Prep.Tract

namespace Accelerando.Prep
open AArch64 (Memory write)
open AArch64.Tile (Entry)
open Joint V3.Conveyor

namespace Tract
variable (t : Tract)

def entry (m : Memory) : Entry :=
  ⟨{ AArch64.Tile.caller with x := fun i => BitVec.ofNat 64 <|
    match i with
    | 0 => t.d | 1 => t.p | 2 => t.s | 3 | 4 => 64 | _ => 0 },m⟩

theorem ready (m : Memory) : (contract t).pre (t.entry m) := by
  have := t.room
  refine ⟨⟨show (0x1000000 : BitVec 64).toNat % 16 = 0 by decide,rfl⟩,
    Nat.mod_eq_of_lt (show t.d < 2^64 by omega),
    Nat.mod_eq_of_lt (show t.p < 2^64 by omega),
    Nat.mod_eq_of_lt (show t.s < 2^64 by omega),?_,?_⟩
  all_goals intro i h; simp at h; rcases h with rfl | rfl <;> rfl

theorem sectors_eq : (sectors 16 t.d 8192).length = 512 := by
  have := t.aligned
  simp [sectors]
  omega

/-- No byte of a correct answer can be FF: high bytes are at most
    15 and low bytes are multiples of 16. No input-dependent poison. -/
theorem fresh (m : Memory) (i : Nat) : 255 ≠ t.answer m i := by
  intro eq
  have h := congrArg BitVec.toNat eq
  simp only [answer,BitVec.toNat_ofNat] at h
  generalize m (t.p + i/2/64*t.s + i/2%64) = b at h
  have := b.isLt
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e | e <;> rw [e] at h <;> simp at h <;> omega

def poison (m : Memory) := write m t.d 8192 (fun _ => 255)

theorem adversary (s : Entry) (legal : (contract t).pre s) :
    ∃ u, (contract t).pre u ∧ u.regs = s.regs ∧
      (∀ j, j < t.d ∨ t.d+8192 ≤ j → u.data j = s.data j) ∧
      Dirty t.d 8192 u.data (t.render u.data) := by
  refine ⟨{s with data := t.poison s.data},legal,rfl,fun j _ => if_neg (by omega),?_⟩
  intro i hi
  change t.poison _ _ ≠ t.render (t.poison s.data) _
  rw [render,write,if_pos (by omega),Nat.add_sub_cancel_left]
  rw [show t.poison s.data (t.d+i) = 255 from if_pos (by omega)]
  exact t.fresh _ i

end Tract

variable {K : Type} {t : Tract} {f : Behavior Entry (List (Op K))}
  {s u : Entry} {z : List (Op K)}

def Accounts (t : Tract) (f : Behavior Entry (List (Op K))) :=
  ∀ s u z, (contract t).pre s → f.returns s u z →
    Written (sector 16 s.data) (sector 16 u.data) 1 Op.writes z

def hard (t : Tract) (s : Entry) :=
  Marked 16 t.d 8192 s.data (t.render s.data)

theorem mandatory (priced : Accounts t f) (correct : Implements f (contract t))
    (legal : (contract t).pre s) (forced : hard t s) (run : f.returns s u z) :
    512 ≤ demand Op.writes z := by
  have cover := priced _ _ _ legal run
  rw [(correct.result legal run).2] at cover
  rw [← t.sectors_eq]
  exact Marked.work forced cover

/-- A second cut for the all-FF adversary. Even discontiguous groups of
    16 byte edits, with no address alignment at all, require 512 payments. -/
theorem scattered (correct : Implements f (contract t))
    (legal : (contract t).pre s) (forced : Dirty t.d 8192 s.data (t.render s.data))
    (run : f.returns s u z) (cover : Written s.data u.data 16 Op.writes z) :
    512 ≤ demand Op.writes z := by
  rw [(correct.result legal run).2] at cover
  have := Dirty.flat forced cover
  omega

theorem covers {b : Behavior Entry (List Pipeline.Micro)}
    (ok : Uniform b (contract t) Pipeline.ops) : Accounts t b := by
  intro s u z legal run
  cases ok.only legal run
  apply Written.frame (b:=t.d) (n:=8192) _ (by decide)
    (by rw [t.sectors_eq,Pipeline.volume]; exact Nat.le_refl _)
  intro a outside
  rw [(ok.result legal run).2,Tract.render,write,if_neg (by omega)]

/-- The challenger chooses its program, private names, entry, returning
    path and calendar afresh on each call. There is no witness decoder
    or restriction on scratch registers on this side of the proof. -/
structure Trial (K : Type) where
  tick : Nat
  tract : Tract
  program : Behavior Entry (List (Op K))
  priced : Accounts tract program
  correct : Implements program (contract tract)
  input : Entry
  output : Entry
  path : List (Op K)
  legal : (contract tract).pre input
  forced : hard tract input
  ran : program.returns input output path
  plan : Plan Port
  released : Service.From tick plan

variable [DecidableEq K] {xs : List (Trial K)} {d : Nat}

def Trial.jobs (x : Trial K) := (clock K).lower x.path

theorem Trial.debit (x : Trial K) (ok : Legal supply .single x.jobs x.plan) :
    512 ≤ demand (meter .write) x.plan :=
  Nat.le_trans (mandatory x.priced x.correct x.legal x.forced x.ran) (written x.path ok)

open Pipeline (line press)

theorem paid (ok : Batch supply Trial.jobs Trial.plan xs d) :
    press.Rival .write 512 xs.length d :=
  Joint.Scoreboard.Runway.admit ok (fun x _ => V3.Conveyor.clear x.path)
    (fun x h => x.debit (ok.localFit x h))

theorem lower (ok : Batch supply Trial.jobs Trial.plan xs d) : xs.length*256 ≤ d := by
  simpa using Pipeline.optimal.lower (paid ok)

/-- The reference's causal schedule is at most nine ticks behind
    a rival allowed to see even future arrivals. -/
theorem contest (order : Service.Ordered id (xs.map Trial.tick))
    (ok : Batch supply Trial.jobs Trial.plan xs d) :
    line.Contest id 0 (xs.map Trial.tick) d :=
  Service.Stage.grouped (by decide : 0 < 2) Pipeline.qualifies.book .write Trial.tick ok
    (fun _ => Nat.le_refl _) order (fun x _ => x.released)
    (fun x _ => V3.Conveyor.clear x.path)
    (fun x h => ⟨Nat.zero_lt_succ _, x.debit (ok.localFit x h)⟩)

theorem response (order : Service.Ordered id (xs.map Trial.tick))
    (ok : Batch supply Trial.jobs Trial.plan xs d) {r : Nat} (mem : r ∈ xs.map Trial.tick) :
    256 * (line.target id (xs.map Trial.tick) + 9 - r) ≤ 265 * (d - r) := by
  have floor := (contest order ok).response mem
  simp only [id,show line.width = 1 from rfl,show line.cost r = 256 from rfl,
    pressure,Nat.div_one] at floor
  have bound : line.target id (xs.map Trial.tick) ≤ d := (contest order ok).lower
  omega

end Accelerando.Prep
