import Accelerando.Results.Sieve.Limit
import Accelerando.Results.Sieve.Stitch

namespace Accelerando.Sieve
open Joint V3.Conveyor AArch64.Stencil
open AArch64.Tile (Entry)

def work (q : Slice) := (clock Reg).lower (path q)

def ticket (q : Slice) : Rail.Ticket Port :=
  ⟨q.sectors,fun a => Scoreboard.plan (Calendar.stitch a q.turns q.rest)⟩

theorem honored (q : Slice) : Rail.Honored Funding.row (ticket q) := by
  intro a
  apply Pays.accounted Funding.deposit
  have h := (Calendar.checked a q.turns q.rest q.full q.small).paid
  rw [← q.shape] at h
  exact h

theorem charged (q : Slice) (a : Nat) :
    placed .single (work q) ((ticket q).place a) := by
  have h := Calendar.checked a q.turns q.rest q.full q.small
  have complete := h.ordered.placed
  rw [h.decoded] at complete
  exact complete

def train (q : Slice) := [0,q.sectors,q.sectors*2].map (ticket q).place

theorem saturated (q : Slice) : Repeats supply (work q) q.sectors (train q) := by
  have positive : 0 < q.sectors := Nat.lt_of_lt_of_le (by decide) q.large
  have result := Rail.Valid.repeat ticket Funding.funded (x := q) (jobs := work q)
    (n := 3) (k := q.sectors) (by decide) positive (honored q) (charged q)
    (Nat.le_of_eq (Nat.mul_comm 3 q.sectors))
  simpa [Rail.number,Rail.placedAt,train,ticket,List.replicate_succ,Nat.mul_two] using result

/-- Schedule a fresh request without future information. No common
    dispatch phase, period, alignment, byte string or length. -/
theorem stream (xs : List Slice) :
    Batch supply (work ∘ Prod.snd) (Rail.placedAt ticket) (Rail.number ticket 0 xs)
      ((demand Slice.sectors xs + 2)/3 + 47) := by
  apply Rail.Valid.batch ticket Funding.funded (by decide) honored charged
  intro q a inside s mem
  have finish := (Calendar.checked a q.turns q.rest q.full q.small).done s mem
  have total : Rail.volume (xs.map ticket) = demand Slice.sectors xs := by
    simp only [Rail.volume,demand,List.map_map,Function.comp_def,ticket]
  rw [total] at inside
  change a + q.sectors ≤ _ at inside
  have := q.shape
  omega

/-- Full price interval, not a stand-alone read bound. The comparison
    holds even against any nondeterministic path that returns correctly
    on the chosen all-ASCII call and implements the full contract. -/
structure Frontier (q : Slice) (code : List Nat) : Prop where
  implements : Uniform (function code) (contract q) (path q)
  admitted : Accounts q (function code)
  attained : Repeats supply (work q) q.sectors (train q)
  copies : (train q).length = 3
  minimum : ∀ {K : Type} [DecidableEq K] {rival : Behavior Entry (List (Op K))}
    {s t : Entry} {ops : List (Op K)}, Accounts q rival → Implements rival (contract q) →
    (contract q).pre s → Scan.ascii q.p q.n s.data → rival.returns s t ops →
    ∀ {period : Nat} {schedule : Train Port},
      Repeats supply ((clock K).lower ops) period schedule → schedule.length*q.sectors ≤ period*3

theorem optimal (q : Slice) : Frontier q program :=
  ⟨correct q,accounted q,saturated q,rfl,fun paid right legal white ran =>
    lower paid right legal white ran⟩

end Accelerando.Sieve
