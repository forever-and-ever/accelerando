import Accelerando.Results.Utf8.Dual.Docket

namespace Accelerando.Utf8.Dual
open Joint Zen2.Weir

def route {p : Pool} (s : p.Scale 8) (h : p.channels ≤ 40) : Convoy p :=
  ⟨8,8,416,52,24,s,by decide,by omega⟩

def stretch (q t : Nat) := t+392+min ((t-46)/15) (pairs q-90)

def wall (q t : Nat) :=
  if t < 24 then t else if stretch q t < q*8 then stretch q t else stretch q t+24

def sheet (q : Nat) : Score Reg Port where
  tile := strip (pairs q)
  io := docket q
  clock := ⟨wall q,by intro t; unfold wall stretch; (repeat' split) <;> omega⟩
  span := span (pairs q)
  age := 15

variable {q i j t u : Nat}

theorem covered (big : 512 ≤ q) : wall q ((sheet q).span) ≤ q*8+416 := by
  have := Dual.split big
  change wall q (538+15*pairs q) ≤ _
  unfold wall stretch
  (repeat' split) <;> omega

theorem early (big : 512 ≤ q) (under : i < pairs q)
    (offset : u ≤ 8) (lead : 2*i+56 ≤ j) :
    wall q (46+15*i+u) < 8+j*8 := by
  have := Dual.split big
  unfold wall stretch
  (repeat' split) <;> omega

theorem delayed (big : 512 ≤ q) (under : i < pairs q)
    (line : j ≤ 2*i+2 ∨ (j ≤ 2*i+3 ∧ 7 ≤ u)) :
    j < q ∧ 8+(j+40)*8 ≤ wall q (46+15*i+u) := by
  have := Dual.split big
  unfold wall stretch
  (repeat' split) <;> omega

theorem late (big : 512 ≤ q) (ready : 61+15*pairs q+(j-(q-56))*8 ≤ t) :
    8+(j+40)*8 ≤ wall q t := by
  have := Dual.split big
  unfold wall stretch
  (repeat' split) <;> omega

end Accelerando.Utf8.Dual
