import Accelerando.Schedule.Fare

namespace Accelerando.Joint

/-- A circular buffer driven by an independent service calendar.
    Line i occupies its slot from fill through the next overwrite. -/
structure Spool where
  clock : Cadence
  room : Nat

namespace Spool

open Scoreboard

def Live (s : Spool) (key t : Nat) :=
  s.clock.atTick (key+1) ≤ t ∧ t < s.clock.atTick (key+1+s.room)

def Holds (s : Spool) (io : Station.Record Nat) :=
  ∀ ks t, (Probe.demand ks,t) ∈ io → ∀ k ∈ ks, s.Live k t

variable {G R : Type} [DecidableEq G] [DecidableEq R]
  {xs ys : Station.Tape Nat G R} {cap : Supply R} {u : R} {h a b c : Nat} {s : Spool}

/-- The strip, issue ledger and path are witnesses for the same jobs. -/
def Segment (s : Spool) (cap : Supply R) (u : R) (h : Nat)
    (xs : Station.Tape Nat G R) (a b : Nat) :=
  a ≤ b ∧ ∃ z io, Station.Receipt xs z io ∧ s.Holds io ∧ Strip cap h a b z ∧ Bounded u h (b+h) z

theorem Segment.append (l : s.Segment cap u h xs a b) (r : s.Segment cap u h ys b c) :
    s.Segment cap u h (xs++ys) a c := by
  obtain ⟨ab,x,m,lx,hx,sx,bx⟩ := l
  obtain ⟨bc,y,n,ly,hy,sy,by'⟩ := r
  exact ⟨Nat.le_trans ab bc,x++y,m++n,lx.append ly,fun k t mem =>
    (List.mem_append.mp mem).elim (hx k t) (hy k t),
    sx.append sy bc,bx.append by' (by omega)⟩

theorem Segment.relax (l : s.Segment cap u h xs a b) (le : b ≤ c) :
    s.Segment cap u h xs a c := by
  obtain ⟨ab,x,m,p,hx,sx,bx⟩ := l
  exact ⟨Nat.le_trans ab le,x,m,p,hx,
    ⟨sx.order.loosen ⟨le,fun _ => le⟩,sx.quick,sx.paid,sx.instant,
      fun _ hv => Nat.le_trans (sx.drain _ hv) le⟩,
    bx.groups,fun _ mem => Nat.lt_of_lt_of_le (bx.last _ mem) (by omega)⟩

omit [DecidableEq G] [DecidableEq R] in
private theorem source {ks t} {p : Plan R} (m : (Probe.demand ks,t) ∈ Station.log xs p) :
    (∃ x ∈ xs, x.probe = .demand ks) ∧ ∃ v ∈ p, t = v.start := by
  obtain ⟨mem,_⟩ := List.mem_filter.mp m
  obtain ⟨left,right⟩ := List.of_mem_zip mem
  obtain ⟨x,hx,probe⟩ := List.mem_flatMap.mp left
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp right
  exact ⟨⟨_,hx,by simpa [eq_comm] using probe⟩,_,hv,rfl⟩

/-- Charge a block at any price covering its core schedule. The
    residence test need only cover the paid work, not any trailing idle. -/
theorem segment {price : Nat}
    (cost : Fare cap u h (Station.core xs) price) (fits : a+price ≤ b)
    (ready : ∀ x ∈ xs, ∀ ks, x.probe = .demand ks → ∀ k ∈ ks,
      s.clock.atTick (k+1) ≤ a ∧ a+price ≤ s.clock.atTick (k+1+s.room)) :
    s.Segment cap u h xs a b := by
  obtain ⟨z,path,run,closed⟩ := cost a
  apply Segment.relax (b:=a+price) _ fits
  refine ⟨Nat.le_add_right ..,z,_,⟨path,rfl⟩,?_,run,closed⟩
  intro ks t mem k member
  obtain ⟨⟨x,hx,eq⟩,v,hv,rfl⟩ := source mem
  obtain ⟨lo,hi⟩ := ready _ hx _ eq _ member
  have beginAt := run.order.opening v hv
  have := run.order.live v hv
  have endBy := run.drain v hv
  change a ≤ v.start at beginAt
  unfold Slot.finish at endBy
  exact ⟨by omega,by omega⟩

/-- The terminal drain includes retirement. -/
theorem Segment.realize {width} (l : s.Segment cap u h xs a b)
    (rate : ∀ t, cap u t ≤ width) (clock : Cadence) :
    ∃ z : Tile G R, path z = Station.core xs ∧ Retires clock u h (b+h) width z ∧
      Legal cap .single (Station.tasks xs) (plan z) ∧
      Done (plan z) b ∧ s.Holds (Station.log xs (plan z)) := by
  obtain ⟨_,z,_,⟨eq,rfl⟩,resident,ok,bound⟩ := l
  refine ⟨z,eq,reclaimBundles ok.quick clock (ok.order.retirement 0) bound rate ok.paid,
    ⟨by simp,?_,ok.paid⟩,ok.drain,resident⟩
  rw [Station.tasks,← eq]
  exact (ok.order.weaken (s:=empty 0) ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩).placed

end Spool
end Accelerando.Joint
