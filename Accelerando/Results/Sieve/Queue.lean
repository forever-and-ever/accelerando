import Accelerando.Results.Sieve.Optimal
import Accelerando.Models.V3.Impulse

namespace Accelerando.Sieve
open Joint Scoreboard V3.Conveyor Calendar

structure Request where
  tick : Nat
  slice : Slice

def line : Service.Stage Request Port :=
  ⟨3,47,supply,Funding.row,work ∘ Request.slice,ticket ∘ Request.slice⟩

private theorem early (a f b : Nat) (z : Script) :
    Service.From (a/3) (plan (stretch (a/3+f) (a/3+b) z)) := by
  intro s mem
  obtain ⟨y,r,q⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl <;> simp only [Beat.stretch,Beat.front,Beat.back] <;> omega

private theorem later {a z} (h : Service.From (a/3) (plan z)) (f k : Nat) (y : Script) :
    Service.From (a/3) (plan (Calendar.join a f k z y)) := by
  rw [Calendar.join,plan,List.flatMap_append]
  intro s mem
  exact (List.mem_append.mp mem).elim (h s) (early a f (4*k) y s)

private theorem starts (a k r : Nat) : Service.From (a/3) (plan (stitch a k r)) := by
  have pair (j : Nat) : Service.From (a/3) (plan (press a j)) := by
    induction j with
    | zero => exact early a 0 0 _
    | succ j ih => exact later ih _ _ _
  have last (j : Nat) : Service.From (a/3) (plan (extend a j)) := by
    induction j with
    | zero => exact pair _
    | succ j ih => exact later ih _ _ _
  exact later (last _) _ _ _

theorem valid : line.Valid where
  positive := by decide
  valid := Funding.funded
  charged x := honored x.slice
  legal x := charged x.slice
  starts x a := starts a x.slice.turns x.slice.rest
  ends x a := by
    intro s mem
    have done := (Calendar.checked a x.slice.turns x.slice.rest x.slice.full x.slice.small).done s mem
    have := x.slice.shape
    change s.finish ≤ (a+x.slice.sectors+2)/3 + 47
    omega

theorem released (xs : List Request) :
    Batch supply (line.jobs ∘ Prod.snd) line.atSlot (line.bookings Request.tick xs)
      (line.target Request.tick xs + 47) :=
  valid.complete _ _

theorem causal (xs : List Request) (order : Service.Ordered Request.tick xs) :
    (line.controller Request.tick).follows (Service.Stage.ready Request.tick) xs
      (line.runs Request.tick xs) :=
  valid.follows order

theorem supplyAt (c : Cadence) : c.Envelope line (c.interrupt line .read) .read :=
  c.concrete line .read (fun _ _ => rfl) rfl

structure Race (K : Type) extends Trial K where
  tick : Nat
  plan : Plan Port
  available : Service.From tick plan

variable {K : Type} [DecidableEq K] {xs : List (Race K)} {d : Nat}

def Race.request (x : Race K) : Request := ⟨x.tick,x.slice⟩
def Race.jobs (x : Race K) := x.toTrial.jobs

private theorem Race.owed (x : Race K) {cap : Supply Port} (ok : Legal cap .single x.jobs x.plan) :
    0 < line.cost x.request ∧ line.cost x.request ≤ demand (meter .read) x.plan :=
  ⟨Nat.lt_of_lt_of_le (by decide : 0 < 176) x.slice.large,
    Nat.le_trans (mandatory x.admitted x.correct x.legal x.white x.returned) (service _ ok)⟩

theorem contest (order : Service.Ordered Request.tick (xs.map Race.request))
    (ok : Batch supply Race.jobs Race.plan xs d) :
    line.Contest Request.tick 3 (xs.map Race.request) d :=
  Service.Stage.duel valid .read Race.request ok (fun _ => Nat.le_refl _) order
    (fun y _ => y.available) (fun y _ => drain y.ops) (fun y h => y.owed (ok.localFit y h))

theorem tenth (order : Service.Ordered Request.tick (xs.map Race.request))
    (ok : Batch supply Race.jobs Race.plan xs d) {x : Request} (mem : x ∈ xs.map Race.request)
    (long : 1309 ≤ x.slice.sectors) :
    10*(line.target Request.tick (xs.map Race.request) + 47 - x.tick) ≤ 11*(d-x.tick) := by
  apply (contest order ok).tenth mem
  change 10*(47-3) ≤ pressure x.slice.sectors 3 + 3
  unfold pressure
  omega

variable {c : Cadence} {cap : Supply Port} (calendar : c.Envelope line cap .read)
include calendar

theorem online {rs : List Request} (order : Service.Ordered Request.tick rs) :
    c.Served line cap Request.tick rs (c.endAt (c.floor line Request.tick rs + 47)) :=
  Cadence.serve calendar valid (fun _ => immediate _) order
    (c.deadline.mp (Nat.le_refl _))

theorem blackout (order : Service.Ordered Request.tick (xs.map Race.request))
    (ok : Batch cap Race.jobs Race.plan xs d) :
    c.floor line Request.tick (xs.map Race.request) ≤ c.count (d-3) :=
  Cadence.cut calendar valid Race.request ok order (fun y _ => y.available)
    (fun y _ => drain y.ops) (fun y h => y.owed (ok.localFit y h))

theorem catchup (order : Service.Ordered Request.tick (xs.map Race.request))
    (ok : Batch cap Race.jobs Race.plan xs d) {delta : Nat}
    (openings : c.count (d-3) + 47 ≤ c.count (d+delta)) :
    c.Served line cap Request.tick (xs.map Race.request) (d+delta) :=
  Cadence.chase (d:=d) (lag:=3) calendar valid (fun _ => immediate _) order
    (blackout calendar order ok) openings

end Accelerando.Sieve
