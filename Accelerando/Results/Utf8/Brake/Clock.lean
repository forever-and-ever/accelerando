import Accelerando.Results.Utf8.Brake.Bill
import Accelerando.Results.Utf8.Dual.Interlock

namespace Accelerando.Utf8
open Joint

namespace Pitch

def reach (z : Pitch) := min 40 (2*z.lead-13)
def drain (z : Pitch) := z.reach+12
def gear (z : Pitch) : Gear := ⟨8,z.reach,by decide,by unfold reach; have := z.bounds; omega⟩
theorem room (z : Pitch) : z.gear.reach ≤ z.drain := Nat.le_add_right _ _
def motor (z : Pitch) := z.gear.motor z.room 24

theorem fit (z : Pitch) : z.reach+13 ≤ 2*z.lead ∧ z.reach ≤ 40 ∧
    z.drain ≤ 52 ∧ (z.lead = 28 ∨ z.reach ≤ 19) := by cases z <;> decide

end Pitch

namespace Brake
open Zen2.Weir
open Dual (pairs fork)

variable (z : Pitch) {q i j k t u : Nat}

def stretch (q t : Nat) := t+8*(z.reach+9)+min ((t-46)/15) (pairs q-90)

def gauge (q n t : Nat) :=
  if t < 24 then t else if stretch z q t < n*8 then stretch z q t else stretch z q t+24

def wall (q k t : Nat) := gauge z q (charge z q k) t

def calendar (q n : Nat) : Cadence :=
  ⟨gauge z q n,by intro t; unfold gauge stretch; (repeat' split) <;> omega⟩

def sheet (q k : Nat) : Score Reg Port where
  tile := strip z q k
  io := docket z q k
  clock := calendar z q (charge z q k)
  span := span q k
  age := 15

theorem over (big : 512 ≤ q) (fits : k ≤ pairs q) :
    wall z q k (span q k) ≤ charge z q k*8+z.drain*8 := by
  have := Dual.split big
  have := size z big fits
  have := z.bounds
  unfold span Pitch.drain
  split
  · unfold wall gauge stretch; (repeat' split) <;> omega
  rw [show k = pairs q by omega]
  unfold Dual.span wall gauge stretch
  rw [full z big]
  (repeat' split) <;> omega

theorem inTime {n : Nat} (active : j < n) (pre : stretch z q t < 8+j*8) :
    gauge z q n t < 8+j*8 := by
  unfold gauge
  have : t ≤ stretch z q t := by unfold stretch; omega
  (repeat' split) <;> omega

theorem early {n : Nat} (big : 512 ≤ q) (fits : k ≤ pairs q) (lt : i < k)
    (time : t ≤ 8) (lead : hinted z q i ≤ j) (active : j < n) :
    gauge z q n (46+15*i+t) < 8+j*8 := by
  apply inTime z active
  have := Dual.split big
  have := z.bounds
  have := z.fit
  have := amount z big (k:=i) (by omega)
  unfold hinted at lead
  unfold stretch
  omega

theorem delayed {n : Nat} (big : 512 ≤ q) (fits : k ≤ pairs q) (under : i < k)
    (line : j ≤ 2*i+2 ∨ (j ≤ 2*i+3 ∧ 7 ≤ u)) :
    j < hinted z q k ∧ 8+(j+z.reach)*8 ≤ gauge z q n (46+15*i+u) := by
  have := Dual.split big
  have := z.bounds
  have := amount z big fits
  unfold gauge stretch
  (repeat' split) <;> omega

theorem late (big : 512 ≤ q) (ready : 61+15*pairs q+(j-(q-56))*8 ≤ t) :
    8+(j+z.reach)*8 ≤ wall z q (pairs q) t := by
  have := Dual.split big
  unfold wall gauge stretch
  (repeat' split) <;> omega

end Brake
end Accelerando.Utf8
