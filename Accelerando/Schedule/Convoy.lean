import Accelerando.Schedule.Dock
import Accelerando.Core.Slope

namespace Accelerando.Joint

structure Convoy (p : Pool) where
  stride : Nat
  offset : Nat
  lag : Nat
  drain : Nat
  hole : Nat
  scale : p.Scale stride
  clear : lag ≤ drain*stride
  flush : offset+p.channels*stride ≤ lag+stride

/-- A local strip and its timing deformation. -/
structure Score (G R : Type) where
  tile : Scoreboard.Tile G R
  io : Station.Record Nat
  clock : Cadence
  span : Nat
  age : Nat

namespace Convoy
open Pool Booking Scoreboard
variable {p : Pool} (v : Convoy p) {G R : Type}

def request (j : Nat) := v.offset + j*v.stride
def delivery (j : Nat) := v.request (j+p.channels)

structure Admitted [DecidableEq G] [DecidableEq R] (v : Convoy p) (cap : Supply R)
    (q : Nat) (xs : Station.Tape Nat G R) (s : Score G R) (consumed : Nat := q) : Prop where
  wide : v.drain ≤ q
  core : Strip cap s.age 0 s.span s.tile
  receipt : Station.Receipt xs s.tile s.io
  tether : Tether q v.request v.delivery s.clock.atTick s.io consumed
  last : s.clock.atTick s.span ≤ q*v.stride + v.lag
  gap : ∀ t, t < s.span → s.clock.atTick t < q*v.stride ∨
    q*v.stride + v.hole ≤ s.clock.atTick t
  early : ∀ t, t < s.span → s.clock.atTick t < v.lag → s.clock.atTick t < v.hole

variable (r w : Nat → Nat)

def fromLine (i : Nat) := start p v.drain r w i
def origin (i : Nat) := v.fromLine r w i * v.stride
def boundary (n : Nat) := tail p v.drain r w n * v.stride + v.lag
def deadline (n : Nat) := v.scale.time (v.boundary r w n)
def index (x : Key) := v.fromLine r w x.1 + x.2
def fill (x : Key) : p.Fill := v.scale.launch v.offset (v.index r w x)

def time (i : Nat) (s : Score G R) : Cadence where
  atTick t := v.scale.time (v.origin r w i + s.clock.atTick t)
  step t := Nat.lt_of_not_ge (fun h => Nat.not_le_of_gt (s.clock.step t)
    (Nat.le_of_add_le_add_left (v.scale.clock.order.mp h)))

def placement (i : Nat) (s : Score G R) :=
  (plan s.tile).map (v.time r w i s).warp

theorem ready (i : Nat) : r i ≤ v.scale.time (v.origin r w i) :=
  v.scale.released (entrance p v.drain r w i).1

theorem ordered {i j : Nat} (lt : i < j) :
    v.origin r w i + w i*v.stride ≤ v.origin r w j := by
  unfold origin fromLine
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (before p v.drain r w lt)

theorem room {i n : Nat} (lt : i < n) :
    v.origin r w i + w i*v.stride + v.lag ≤ v.boundary r w n := by
  unfold origin fromLine boundary
  rw [← Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Booking.ordered p v.drain r w lt)) _

theorem due (i j : Nat) :
    (v.fill r w (i,j)).ready = v.scale.time (v.origin r w i + v.delivery j) := by
  unfold fill
  rw [v.scale.delivery]
  simp only [index,origin,delivery,request,Nat.add_mul]
  congr 1; omega

theorem opens (i j : Nat) :
    (v.fill r w (i,j)).start = v.scale.time (v.origin r w i + v.request j) := by
  simp only [fill,Scale.launch,index,origin,request,Nat.add_mul]
  congr 1; omega

theorem ledger (n : Nat) :
    p.Ledger r n (v.deadline r w n) (active w n) (v.fill r w) := by
  constructor
  · apply v.scale.schedule
    · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨_,hj⟩ ⟨_,hl⟩ same
      change start p v.drain r w i + j = start p v.drain r w k + l at same
      change j < w i at hj
      change l < w k at hl
      rcases Nat.lt_trichotomy i k with lt|eq|gt
      · have := before p v.drain r w lt; omega
      · subst k; exact Prod.ext rfl (Nat.add_left_cancel same)
      have := before p v.drain r w gt; omega
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    change j < w i at hj
    change i < n at hi
    apply v.scale.mono
    have a := v.room r w hi
    have b := v.flush
    have c := Nat.mul_le_mul_right v.stride hj
    rw [Nat.succ_mul] at c
    simp only [index,Nat.add_mul]
    unfold origin at a
    omega
  · intro i hi
    have := v.room r w hi
    exact Nat.le_trans (v.ready r w i) (v.scale.mono (by omega))
  rintro ⟨i,j⟩ ⟨hi,_⟩
  refine ⟨hi,?_⟩
  rw [v.opens]
  exact Nat.le_trans (v.ready r w i) (v.scale.mono (Nat.le_add_right ..))

theorem regret (n : Nat) :
    v.deadline r w n * p.channels ≤ p.frontier r w n +
      (max 1 v.drain*p.latency + v.lag*p.latency/v.stride) :=
  Nat.le_trans (v.scale.cost _ _) (by have := Booking.regret p v.drain r w n; omega)

theorem packed (q n : Nat) :
    v.deadline (fun _ => 0) (fun _ => q) n * p.channels ≤
      n*(q*p.latency) + v.lag*p.latency/v.stride := by
  unfold deadline boundary
  rw [Booking.packed,← Nat.mul_assoc]
  exact v.scale.cost _ _

variable [DecidableEq R] [DecidableEq G] {cap : Supply R}
  {xs : Nat → Station.Tape Nat G R} {score : Nat → Score G R} {n : Nat}

omit [DecidableEq R] [DecidableEq G] in
private theorem instant (c : Cadence) {work : Plan R} (h : Cadence.Immediate work) :
    Cadence.Immediate (work.map c.warp) := by
  intro a ha
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp ha
  exact h b mem

variable {consumed : Nat → Nat} (admit : ∀ i, i < n → v.Admitted cap (w i) (xs i) (score i) (consumed i))
include admit

theorem separate {i j t u : Nat} (lt : i < j) (hj : j < n)
    (before : t < (score i).span) (after : u < (score j).span) :
    (v.time r w i (score i)).atTick t ≠ (v.time r w j (score j)).atTick u := by
  intro same
  have eq : v.origin r w i + (score i).clock.atTick t =
      v.origin r w j + (score j).clock.atTick u :=
    Nat.le_antisymm (v.scale.clock.order.mp (Nat.le_of_eq same))
      (v.scale.clock.order.mp (Nat.le_of_eq same.symm))
  have left := admit i (Nat.lt_trans lt hj)
  have right := admit j hj
  have lim := (score i).clock.reserve (i:=t) (k:=1) before
  have := left.last
  have order := v.ordered r w lt
  have only := right.early u after (by omega)
  have away := left.gap t before
  rcases Booking.gap p v.drain r w lt
      (fun k h => (admit k (Nat.lt_trans h hj)).wide) with together | gap
  · have h := congrArg (· * v.stride) together
    rw [Nat.add_mul] at h
    unfold origin fromLine at eq
    omega
  have long := Nat.mul_le_mul_right v.stride gap
  rw [Nat.add_mul,Nat.add_mul] at long
  have := v.clear
  unfold origin fromLine at eq
  omega

theorem assemble (fixed : ∀ u t, cap u t = cap u 0) :
    Dock p cap r w xs n (v.deadline r w n)
      (fun i => v.placement r w i (score i)) (v.fill r w) consumed := by
  let localTime := fun i => v.time r w i (score i)
  have placed (i : Nat) (hi : i < n) :
      Legal cap .single (Station.tasks (xs i)) (v.placement r w i (score i)) := by
    have h := admit i hi
    have base : Legal cap .single (Station.tasks (xs i)) (plan (score i).tile) := by
      refine ⟨by decide,?_,h.core.paid⟩
      rw [Station.tasks,← h.receipt.1]
      exact h.core.order.placed
    refine ⟨by decide,(localTime i).place base,?_⟩
    exact (localTime i).resource h.core.instant h.core.paid (fun u t => by
      rw [fixed u t,fixed u ((localTime i).atTick t)]
      exact Nat.le_refl _)
  have range (i : Nat) (hi : i < n) {slot} (mem : slot ∈ plan (score i).tile) :
      slot.start < (score i).span := by
    have h := (admit i hi).core
    have endBy := h.drain slot mem
    have := h.order.live slot mem
    unfold Slot.finish at endBy
    omega
  refine ⟨Batch.disjoint placed (fun i hi => instant _ (admit i hi).core.instant) ?_ ?_,
    ?_,v.ledger r w n,?_⟩
  · intro i hi u hu
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hu
    have h := admit i hi
    have endBy := (localTime i).reserve (h.core.drain s mem)
    refine Nat.le_trans endBy (v.scale.mono ?_)
    exact Nat.le_trans (Nat.add_le_add_left h.last _) (by
      rw [← Nat.add_assoc]; exact v.room r w hi)
  · intro i j lt hj x hx y hy
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,inZ,rfl⟩ := List.mem_map.mp hy
    exact v.separate r w admit lt hj (range i (Nat.lt_trans lt hj) mem) (range j hj inZ)
  · intro i _ s mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_trans (v.ready r w i) (v.scale.mono (Nat.le_add_right ..))
  intro i hi
  have h := admit i hi
  unfold placement
  rw [h.receipt.retime]
  apply h.tether.warp
  · intro t k lt
    rw [v.opens]
    exact Nat.lt_of_not_ge fun e => Nat.not_le_of_lt lt
      (Nat.le_of_add_le_add_left (v.scale.clock.order.mp e))
  intro k t le
  rw [v.due]
  exact v.scale.mono (Nat.add_le_add_left le _)

end Convoy
end Accelerando.Joint
