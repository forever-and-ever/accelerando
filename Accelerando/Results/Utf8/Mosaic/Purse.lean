import Accelerando.Results.Utf8.Mosaic.Market

namespace Accelerando.Utf8.Mosaic
open Joint X86 X86.SysV X86.Vex
open Hot (Caller)

/-- Minimum spacing and enough window for the worst permitted burst.
    A applies to one channel shared by all the calls. -/
structure Supply (s : Spool) (rate peak : Nat) : Prop where
  speed : 2 ≤ rate
  price : ∀ i, s.clock.atTick i = s.clock.atTick 0 + i*rate
  space : 33 ≤ s.room
  room : 2*(peak+226) ≤ (s.room-33)*rate

def eligible (n i : Nat) := 2 ≤ i ∧ 128*i+512 ≤ n
def shines (v : Stream) (i : Nat) := bright v (128*i+64)

/-- Constraints on edges leaving the probe at byte 128i+64.
    A two-cell jump can also be the fast path. -/
structure Purse (v : Stream) (n : Nat) (wide : Bool) (rate peak : Nat) (u : Nat → Nat) :
    Prop where
  cap : ∀ i, u i ≤ peak
  step : ∀ i, eligible n i →
    u i + (clearCost wide+2) + 1 ≤ u (i+2)+4*rate
  first : ∀ i, eligible n i → shines v i → u i+80+1 ≤ u (i+2)+4*rate
  second : ∀ i, eligible n i → shines v (i+1) → u i+80+2 ≤ u (i+3)+6*rate

def content (e : Slice.Entry) : Stream := fun i => e.data (Slice.base e+i)

structure Profile (e : Slice.Entry) (rate peak : Nat) : Prop where
  legal : Legal e
  large : 512 ≤ Slice.size e
  size : 4*(peak+226) ≤ lines e
  funded : ∃ wide u, Fit wide (Slice.base e) ∧ 2*clearCost wide+7 ≤ 8*rate ∧
    Purse (content e) (Slice.size e) wide rate peak u

def fill (rate peak : Nat) := 32*rate+(peak+226)

namespace Supply
variable {s : Spool} {e : Slice.Entry} {rate peak : Nat} (ok : Supply s rate peak)
include ok

theorem shift (x : Caller) (i : Nat) : Supply (channel s x i) rate peak where
  speed := ok.speed
  price j := by
    change s.clock.atTick (volume x i+j) = s.clock.atTick (volume x i+0)+_
    rw [ok.price,ok.price (volume x i+0),Nat.add_mul,Nat.add_zero];omega
  space := ok.space
  room := ok.room

private theorem remaining (i q : Nat) (size : 4*(peak+226) ≤ q) (le : i ≤ q) :
    i*rate+(peak+226-i/4) ≤ q*rate := by
  have spare := Nat.mul_le_mul_left (q-i) ok.speed
  rw [Nat.sub_mul,Nat.sub_mul] at spare
  have := Nat.mul_le_mul_right rate le
  omega

end Supply

private def reserveAt (s : Spool) (e : Slice.Entry) (rate peak : Nat) (w : Bool)
    (u : Nat → Nat) : Budget where
  bank := s
  base := Slice.base e
  last := Slice.base e+Slice.size e
  wide := w
  delay a := peak+226-(a/64-Slice.base e/64)/4
  debt a := u ((a-Slice.base e)/128)
  endAt := s.clock.atTick 0+lines e*rate+fill rate peak

variable {s : Spool} {e : Slice.Entry} {rate peak : Nat} {w : Bool} {u : Nat → Nat}

private theorem funded (ok : Supply s rate peak) (large : 512 ≤ Slice.size e)
    (size : 4*(peak+226) ≤ lines e)
    (fit : Fit w (Slice.base e)) (fast : 2*clearCost w+7 ≤ 8*rate)
    (valid : Purse (content e) (Slice.size e) w rate peak u) :
    (reserveAt s e rate peak w u).Covered e.data := by
  let c := reserveAt s e rate peak w u
  have due (a : Nat) :
      c.due a = s.clock.atTick 0+c.rank a*rate+32*rate+(peak+226-c.rank a/4) := by
    change s.clock.atTick (c.rank a+32)+_ = _
    rw [ok.price,Nat.add_mul,← Nat.add_assoc]; rfl
  have rank (a : Nat) : c.rank a = a/64-Slice.base e/64 := rfl
  have here {a : Nat} (eligible : c.test a) :
      Mosaic.eligible (Slice.size e) ((a-Slice.base e)/128) ∧
      a = Slice.base e+128*((a-Slice.base e)/128)+64 := by
    simp only [Budget.test,Budget.grid,c,reserveAt] at eligible
    unfold Mosaic.eligible
    omega
  have step {a j : Nat} (le : Slice.base e ≤ a) :
      c.rank (a+j*64) = c.rank a+j := by
    rw [rank,rank]; omega
  change c.Covered _
  refine ⟨fit,?_,?_,?_,?_,?_,?_⟩
  · intro a b le
    have mono : c.rank a ≤ c.rank b := by rw [rank,rank];omega
    have space := Nat.mul_le_mul_left (c.rank b-c.rank a) ok.speed
    rw [Nat.sub_mul,Nat.sub_mul] at space
    have := Nat.mul_le_mul_right rate mono
    rw [due,due];omega
  · intro a inside
    have bound : c.rank a ≤ lines e := by
      change a/64-Slice.base e/64 ≤ _
      have h : a ≤ Slice.base e+Slice.size e := inside.2
      rw [lines,sectors,List.length_range',if_neg (by omega : Slice.size e ≠ 0)]
      omega
    have := ok.remaining _ _ size bound
    rw [due]
    have cap : c.debt a ≤ peak := valid.cap _
    change _ ≤ s.clock.atTick 0+lines e*rate+fill rate peak
    unfold fill;omega
  · intro a _
    have cap : c.debt a ≤ peak := valid.cap _
    have later : c.expiry a = s.clock.atTick 0+c.rank a*rate+32*rate+(s.room-33)*rate := by
      change s.clock.atTick (c.rank a+s.room-1) = _
      rw [ok.price,show c.rank a+s.room-1 = c.rank a+32+(s.room-33) by
        have := ok.space;omega,Nat.add_mul,Nat.add_mul];omega
    have := ok.room
    rw [due,later];omega
  · intro a above _
    have next : c.rank (a+512) = c.rank a+8 := step (j:=8) above
    change c.due a+2+(2*clearCost w+5) ≤ c.due (a+512)+2
    rw [due,due,next,Nat.add_mul];omega
  · intro a h
    obtain ⟨cell,pos⟩ := here h
    have next : c.rank (a+256) = c.rank a+4 := step (j:=4) (by omega)
    have more := valid.step _ cell
    have eq : c.debt (a+256) = u ((a-Slice.base e)/128+2) := by
      change u _ = _
      congr 1;omega
    change c.due a+114+u ((a-Slice.base e)/128)+(clearCost w+2) ≤ c.due _+114+_
    rw [due,due,next,Nat.add_mul,eq];omega
  intro a b h high
  obtain ⟨cell,pos⟩ := here h
  let i := (a-Slice.base e)/128
  have offset : a = Slice.base e+128*i+64 := pos
  have lit : shines (content e) (i+b.toNat) := by
    obtain ⟨j,x,y,z⟩ := high
    have d : extra b = b.toNat*128 := by cases b <;> decide
    refine ⟨j-Slice.base e,by omega,by omega,?_⟩
    unfold content
    rw [Nat.add_sub_of_le (by omega : Slice.base e ≤ j)]
    exact z
  have aliased : c.debt (a+extra b+256) = u (i+2+b.toNat) := by
    change u _ = _
    have d : extra b = b.toNat*128 := by cases b <;> decide
    congr 1;omega
  change c.due a+114+u i+80 ≤ c.due (a+extra b+256)+114+c.debt (a+extra b+256)
  rw [due,due,aliased]
  cases b
  · have more := valid.first i cell lit
    have next : c.rank (a+extra false+256) = c.rank a+4 := step (j:=4) (by omega)
    rw [next,Nat.add_mul,Bool.toNat_false,show i+2+0=i+2 by rfl];omega
  have more := valid.second i cell lit
  have next : c.rank (a+extra true+256) = c.rank a+6 := by rw [rank,rank]; simp [extra]; omega
  rw [next,Nat.add_mul,Bool.toNat_true,show i+2+1=i+3 by rfl];omega

theorem reserveTicket (ok : Supply s rate peak) (paid : Profile e rate peak) :
    Ticket s e (s.clock.atTick 0+fill rate peak)
      (s.clock.atTick 0+lines e*rate+fill rate peak) := by
  obtain ⟨legal,large,size,w,u,fit,fast,valid⟩ := paid
  refine ⟨legal,large,reserveAt s e rate peak w u,rfl,rfl,rfl,?_,rfl,
    funded ok large size fit fast valid⟩
  simp only [Budget.due,Budget.rank,reserveAt,Nat.sub_self,Nat.zero_div,Nat.sub_zero,Nat.zero_add]
  rw [ok.price,Nat.add_assoc]
  rfl

end Accelerando.Utf8.Mosaic
