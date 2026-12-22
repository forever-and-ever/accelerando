import Accelerando.Bounds.Picket
import Accelerando.Bounds.Streak
import Accelerando.Results.Crucible.Stamp

namespace Accelerando.Crucible.Hammer
open Widen (Slice contract)
open AArch64.Tile (Entry)

def byte (side : Bool) (j : Nat) : BitVec 8 :=
  let k := (j+1)%256
  BitVec.ofNat 8 (if side then 255-k else k)

theorem flip (side : Bool) (j : Nat) : byte side j ≠ byte (!side) j := by
  intro eq
  have h := congrArg BitVec.toNat eq
  cases side <;> simp [byte] at h <;> omega

def landmarks (side : Bool) :=
  (List.range 512).filter fun j => byte side j != 0

set_option maxRecDepth 8192 in
theorem surviving (side : Bool) : (landmarks side).length = 510 := by
  cases side <;> decide +kernel

def Source (x : Slice) (s : Entry) (side : Bool) :=
  ∀ j < 512, s.data (x.p + (j*x.mode.lanes)*x.mode.src) = byte side j

/-- Only one incoming byte per 16 outgoing bytes matters. All
    addresses, sign and width may change, even between calls. -/
structure Stroke where
  x : Slice
  start : Entry
  stop : Entry
  side : Bool
  size : x.n*x.mode.dst = 8192
  legal : (contract x).pre start
  serial : Source x start side
  valid : (contract x).post start stop
  windows : List Nat
  covers : (Paint.windows 16 (· = (0 : BitVec 8))).Covers start.data stop.data windows

def Stroke.work (a : Stroke) := a.windows.length

def Next (a b : Stroke) :=
  b.side = !a.side ∧ ∀ j < 512,
    a.stop.data (a.x.d+j*16) = b.start.data (b.x.d+j*16)

theorem Stroke.seen (a : Stroke) {j : Nat} (inRange : j < 512) :
    a.stop.data (a.x.d+j*16) = byte a.side j := by
  rw [a.valid.2,Slice.render,ByteBank.write,if_pos (by have := a.size;omega),
    Nat.add_sub_cancel_left]
  have atLane : j*16 = j*a.x.mode.lanes*a.x.mode.dst := by
    rw [Nat.mul_assoc,a.x.mode.full]
  rw [atLane,Slice.answer,a.x.mode.low]
  exact a.serial _ inRange

theorem effect {a b : Stroke} (h : Next a b) : 510 ≤ b.work := by
  rw [← surviving b.side]
  apply Paint.stride (base:=b.x.d) b.covers (landmarks b.side)
    (List.nodup_range.filter _)
  intro i m
  obtain ⟨inside,positive⟩ := List.mem_filter.mp m
  have small := List.mem_range.mp inside
  rw [← h.2 _ small,a.seen small,b.seen small]
  exact ⟨by rw [h.1];exact flip _ _,bne_iff_ne.mp positive⟩

/-- Any correct implementation on a labeled input admits a receipt.
    The rival is free to produce a cheaper one. -/
theorem issued {T : Type} {f : Behavior Entry T} {s t : Entry} {u : T}
    {x : Slice} {side : Bool} (ok : Implements f (contract x))
    (legal : (contract x).pre s) (size : x.n*x.mode.dst = 8192)
    (label : Source x s side) (ran : f.returns s t u) :
    ∃ a : Stroke, a.x = x ∧ a.start = s ∧ a.stop = t ∧ a.side = side ∧ a.work = 512 := by
  let pieces := (List.range 512).map fun i => x.d+i*16
  have correct := ok.result legal ran
  have paid : (Paint.windows 16 (· = (0 : BitVec 8))).Covers s.data t.data pieces := by
    intro i changed _
    have pos : x.d ≤ i ∧ i < x.d+8192 := by
      apply Classical.byContradiction
      intro outside
      apply changed
      rw [correct.2,Slice.render,ByteBank.write,if_neg (by omega)]
    refine ⟨x.d+((i-x.d)/16)*16,List.mem_map.mpr ⟨_,List.mem_range.mpr ?_,rfl⟩,?_,?_⟩ <;> omega
  exact ⟨⟨x,s,t,side,size,legal,label,correct,pieces,paid⟩,rfl,rfl,rfl,rfl,by simp [Stroke.work,pieces]⟩

abbrev Trial := Streak Next

theorem earned {runs : List Trial} {ticks : Nat}
    (measured : Streak.Envelope Stroke.work runs ticks 52 25 (runs.length*256)) :
    25*(demand Streak.links runs*510) ≤ 52*ticks + 25*(runs.length*256) :=
  measured.bound fun _ _ h => effect h

def Protocol (runs : List Trial) :=
  runs.length = 6 ∧ ∀ r ∈ runs, r.calls.length = 131072

theorem opportunities {runs : List Trial} (fields : Protocol runs) :
    demand Streak.links runs = 6*131071 := by
  have eq : runs.map Streak.links = runs.map (fun _ => 131071) :=
    List.map_congr_left fun r m => by rw [Streak.links,fields.2 r m]
  rw [demand,eq,List.map_const',List.sum_replicate_nat,fields.1]

/-- Conditional exclusion at a 4% faster rate than the structural
    model. Premises on the rival, not a hardware guarantee. -/
theorem tenth {runs : List Trial} (fields : Protocol runs) {rival reference : Nat}
    (room : reference ≤ 268*6*131072)
    (rate : Streak.Envelope Stroke.work runs rival 52 25 (6*256)) :
    10*reference ≤ 11*rival := by
  apply rate.margin (k:=510) (fun _ _ h => effect h) (by decide)
  rw [opportunities fields]
  omega

theorem outlier {runs : List Trial} (fields : Protocol runs) {rival reference : Nat}
    (room : reference ≤ 268*6*131072) (win : 11*rival < 10*reference) :
    52*rival + 25*(6*256) < 25*demand (Streak.price Stroke.work) runs :=
  Nat.lt_of_not_ge (fun bound => Nat.not_lt_of_ge (tenth fields room ⟨bound⟩) win)

end Accelerando.Crucible.Hammer
