import Accelerando.Results.Prep.Rate
import Accelerando.Models.V3.Kiln
import Accelerando.Schedule.Furnace

namespace Accelerando.Prep.Pipeline
open V3.Conveyor V3.Kiln Joint Scoreboard

/-- A tighter resource envelope for placing this program only. The
    architectural supplies of competitors are unchanged. -/
def need (u : Port) (t : Nat) :=
  match u with
  | .read => 1
  | .data => 0
  | _ => supply u t

def die : Runway AArch64.Stencil.Reg Port := { press with capacity := need }

theorem counts : demand Op.reads ops = 256 ∧
    demand (fun x => if x.form = .vector then 1 else 0) ops = 512 := by
  have count (f : Micro → Nat) (m : Nat)
      (body : ∀ b, demand f (row b) = m)
      (start : demand f setup = 0) (last : demand f leave = 0) :
      demand f ops = 64*m := by
    have rows (bs : List Bool) : demand f (bs.flatMap row) = bs.length*m := by
      induction bs with
      | nil => simp [demand]
      | cons b bs ih =>
        rw [List.flatMap_cons,demand_append,body,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [ops,stream,demand_append,demand_append,start,last,rows,events,switches_length _ _ (by decide)]
    simp
  exact ⟨count _ 4 (by decide +kernel) rfl rfl,count _ 8 (by decide +kernel) rfl rfl⟩

def bare := plain ops

theorem loadCount : demand V3.Kiln.read bare = 256 := by
  simpa only [bare,plain,demand,List.map_map,Function.comp_def,V3.Kiln.read] using counts.1

theorem minted : demand made bare = 512 := by
  simpa only [bare,plain,demand,List.map_map,Function.comp_def,made,Nat.add_zero] using counts.2

theorem writtenCount : demand Stamped.writes bare = 512 := by
  simpa only [bare,plain,demand,List.map_map,Function.comp_def,Stamped.writes] using volume

theorem bundled : demand Stamped.single bare = 0 := by
  simp [bare,plain,demand,List.map_map,Function.comp_def,Stamped.single,List.map_const']

variable (p : Price)

theorem receipt : (bill p bare).sum = 256*p.burn := by
  rw [V3.Kiln.balance,loadCount,minted,writtenCount,bundled]
  unfold Price.burn Tariff.peak Tariff.unit
  omega

theorem heating : die.Fired supply (bill p bare) p.burn := by
  refine ⟨⟨⟨funded.positive,funded.cycle,fun _ _ => rfl,by decide +kernel⟩,qualifies.2⟩,
    ?_,immediate ops,V3.Kiln.size p ops,receipt p,prices p,shadow p ops,?_⟩
  · intro u _ _
    change need u 0 ≤ supply u 0
    cases u <;> decide
  intro t
  change Shadow.quote (prices p) (fun u => need u t) ≤ p.burn
  have := p.favor
  simp [Shadow.quote,prices,demand,need,supply,rate,Price.burn,Tariff.peak,Tariff.unit]
  omega

/-- Exact worst-case sustained slope for any refill up to the burn
    of a saturated structural tick. At higher rates the writes bind. -/
theorem hot {rate : Nat} (lo : 0 < rate) (hi : rate ≤ p.burn) :
    let fuel := Refill.constant lo hi
    Slope (die.FiredRun supply (bill p bare) fuel)
      (fun n d => Nonempty (Offer supply fuel (256*p.burn) n d))
      (256*p.burn) rate (9*p.burn) (p.burn-1) :=
  (heating p).optimal lo hi

abbrev fuel := Refill.constant (T:=nominal.burn) (r:=8) (by decide) (by decide)

theorem nominalRate :
    Slope (die.FiredRun supply (bill nominal bare) fuel)
      (fun n d => Nonempty (Offer supply fuel 2304 n d)) 2304 8 81 8 :=
  hot nominal (by decide : 0 < 8) (by decide)

end Accelerando.Prep.Pipeline
