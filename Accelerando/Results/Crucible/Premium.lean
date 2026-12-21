import Accelerando.Results.Crucible.Split
import Accelerando.Schedule.Lattice

namespace Accelerando.Crucible.Split
open Joint V3.Conveyor

variable (p : Tariff) (r : Request)

/-- A scheduling aid only. Competition always takes place
    under the original tariff, supply and burst allowance. -/
def raised : Tariff :=
  ⟨p.mint,p.transfer+p.single,0,Nat.le_trans p.favor (Nat.le_add_right ..),
    Nat.add_pos_left p.positive _⟩

theorem more : (raised p).peak = p.peak + 2*p.single := by
  simp only [raised,Tariff.peak,Tariff.unit];omega

theorem charges : fees p (path r) = amounts (raised p) r := by
  rw [path,amounts,fees,fees,List.flatMap_map]
  apply congrArg (fun k => r.path.flatMap k)
  funext t
  have eq : point p (apart t) = point (raised p) t := by
    change t.mints*p.mint + t.writes*p.transfer + t.writes*p.single =
      t.mints*p.mint + t.writes*(p.transfer+p.single) + t.single*0
    rw [Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.add_assoc]
  simp only [eq]

theorem price : (fees p (path r)).sum =
    (fees p r.path).sum + r.slice.units*p.single := by
  rw [charges,exactCost,more,r.price,Nat.mul_comm 2 r.cycles,Nat.mul_assoc,Nat.mul_add]
  exact congrArg (· + _) (exactCost p r).symm

variable {p} {v : Refill p.peak} {w : Refill (raised p).peak}
  {rs : List Request} {d c : Nat}

def Solo (q : Offer p v rs d) :=
  ∀ y ∈ q.xs, (q.view y).slice.units ≤ demand Stamped.single (q.commands y)

theorem floor (q : Offer p v rs d) (h : Solo q) :
    demand Request.cycles rs * (raised p).peak ≤ v.credit d + (p.peak-1) := by
  have enough (y) (m : y ∈ q.xs) :
      (q.view y).cycles*(raised p).peak ≤ (fees p (q.commands y)).sum := by
    refine Nat.le_trans ?_ (activityFloor p _ (q.eligible y m))
    rw [more,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm _ 2,← Request.price]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h y m)) _
  have b := q.pay.budget (units:=Request.cycles ∘ q.view) (a:=0) q.run
    (fun _ _ _ _ => Nat.zero_le _) enough
  rw [v.zero,Nat.sub_zero] at b
  rw [← q.same,demand,List.map_map]
  exact b

def entry (p : Tariff) (v : Refill p.peak) (xs : List Request) (d : Nat) :=
  ∃ q : Offer p v xs d, Solo q

theorem compete (lattice : Lattice v w c)
    (ready : line.Regulated supply (amounts (raised p)) w Request.tick rs d) :
    entry p v rs d := by
  refine ⟨⟨AArch64.Stencil.Reg,inferInstance,Nat × Request,w.pulses.cursor line Request.tick rs,
    Prod.snd,path ∘ Prod.snd,w.pulses.placeAt line,Service.origins _ _ _ _,
    fun _ _ => eligible _,ready.done.available,?_,?_⟩,?_⟩
  · rw [show tickets ∘ (path ∘ (Prod.snd : Nat × Request → Request)) = line.jobs ∘ Prod.snd
        from funext fun x => structural x.2]
    exact ready.done.legal
  · rw [show fees p ∘ (path ∘ (Prod.snd : Nat × Request → Request)) =
        amounts (raised p) ∘ Prod.snd from funext fun x => charges p x.2]
    apply lattice.retime _ (peak (raised p) rs _)
    intro x m
    have b := ready.charged.lengths x m
    rwa [Cadence.placeAt,List.length_map] at b
  intro y _
  exact Nat.le_of_eq (solo y.2).symm

variable (p)

theorem sustained {rate : Nat} (lo : 0 < rate) (hi : rate ≤ p.peak)
    (hi' : rate ≤ (raised p).peak)
    (lattice : Lattice (Refill.constant lo hi) (Refill.constant lo hi') c) :
    let v := Refill.constant lo hi
    let w := Refill.constant lo hi'
    Slope (fun n d =>
        line.Regulated supply (amounts (raised p)) w Request.tick (stream r n) d)
      (fun n d => entry p v (stream r n) d)
      (r.cycles*(raised p).peak) rate (9*(raised p).peak) (p.peak-1) := by
  refine ⟨lo,(Crucible.sustained (raised p) r lo hi').attain,compete lattice,?_⟩
  rintro n d ⟨q,h⟩
  have b := floor q h
  rw [volume,Nat.mul_assoc] at b
  exact b

end Accelerando.Crucible.Split
