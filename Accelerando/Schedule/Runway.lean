import Accelerando.Core.Slope
import Accelerando.Schedule.Grant
import Accelerando.Schedule.Order
import Accelerando.Schedule.Duel

namespace Accelerando.Joint.Scoreboard

/-- The same instruction path for every call, started at any tick.
    Dispatch may finish before the final pipeline stages drain. -/
structure Runway (K R : Type) where
  capacity : Supply R
  rail : Rail R
  code : List (Instruction K R)
  interval : Nat
  age : Nat
  drain : Nat
  place : Nat → Tile K R

namespace Runway
variable {K R : Type} [DecidableEq K] [DecidableEq R] (w : Runway K R)

def stage : Service.Stage Nat R :=
  ⟨1,w.drain,w.capacity,w.rail,fun _ => jobs w.code,
   fun _ => ⟨w.interval, plan ∘ w.place⟩⟩

def timeline (arrivals : List Nat) :=
  (w.stage.bookings id arrivals).flatMap fun q => w.place q.1

def Valid :=
  w.rail.Valid w.capacity 1 1 ∧
  ∀ a, ∃ out, Grant w.rail w.age w.drain a w.interval (empty 0) out (w.place a) w.code

variable {w}

theorem Valid.book (ok : w.Valid) : w.stage.Valid where
  positive := Nat.zero_lt_one
  valid := ok.1
  charged _ a := (ok.2 a).choose_spec.paid.cash
  legal _ a := (ok.2 a).choose_spec.seats
  starts _ a := by rw [show w.stage.width = 1 from rfl,Nat.div_one]; exact (ok.2 a).choose_spec.ready
  ends _ a := by
    change Done _ ((a + w.interval + 0)/1 + w.drain)
    rw [Nat.div_one]
    exact (ok.2 a).choose_spec.done

/-- One calendar for the whole stream. One dispatch token per operation
    and no late dispatch draws suffice even when calls overlap. -/
theorem Valid.retirement (ok : w.Valid) (dispatch : R) (width : Nat)
    (rate : ∀ t, w.capacity dispatch t ≤ width)
    (tagged : ∀ op ∈ w.code, 0 < load op.front.uses dispatch 0)
    (locality : ∀ i t, i+1 ≤ t → load (footprint .single (w.rail i)) dispatch t = 0)
    (arrivals : List Nat) :
    let z := w.timeline arrivals
    Dwell w.age z ∧ z.Pairwise (fun b c => b.enter + w.age ≤ c.enter + w.age) ∧
    ∀ t, retire w.age t z ≤ width ∧ active w.age t z ≤ w.age*width := by
  have paid (a : Nat) : Stamped dispatch (w.place a) := by
    intro b hb
    apply tagged
    rw [← (ok.2 a).choose_spec.path]
    exact List.mem_map_of_mem hb
  refine ⟨?_,?_,?_⟩
  · intro b hb
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp hb
    exact (ok.2 p.1).choose_spec.dwell b mem
  · have ord := Service.sequence (w:=1) (charge:=w.stage.cost) (atTime:=id)
      (fun a (_ : Nat) => w.place a) Beat.enter
    suffices h : (w.timeline arrivals).Pairwise (fun a b => a.enter ≤ b.enter) from
      h.imp fun e => Nat.add_le_add_right e _
    apply And.left (ord ?_ ?_ 0 arrivals)
    · intro a _
      exact (ok.2 a).choose_spec.order.retirement 0
    intro a _ b hb
    simp only [Nat.div_one]
    have h := (ok.2 a).choose_spec
    refine ⟨h.ready b.front (List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩),?_⟩
    change b.enter < a + w.interval
    simpa only [Nat.div_one] using admission (paid a) h.paid.cash (emptyAfter (width:=1) dispatch
      (by simpa only [Nat.div_one] using locality)) b hb
  · have pool := (ok.book.complete id arrivals).pooled
    have same : plan (w.timeline arrivals) =
        (w.stage.bookings id arrivals).flatMap w.stage.atSlot := by
      simp only [plan,timeline,List.flatMap_assoc]
      rfl
    rw [← same] at pool
    apply queue dispatch width (cap:=w.capacity) _ rate pool w.age
    intro b hb
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp hb
    exact paid p.1 b mem

variable (w)
omit [DecidableEq R] in
theorem charge (x : Nat) : w.stage.cost x = w.interval := rfl

omit [DecidableEq R] in
theorem simultaneous (n : Nat) : w.stage.target id (List.replicate n 0) = n*w.interval := by
  have total (a : Nat) : Service.finish 1 id w.stage.cost a (List.replicate n 0) = a+n*w.interval := by
    induction n generalizing a with
    | zero => simp [Service.finish]
    | succ n ih =>
      rw [List.replicate_succ,Service.finish,ih,charge]
      simp [Service.beginAt,Nat.succ_mul,Nat.add_assoc,Nat.add_comm]
  change (Service.finish 1 id w.stage.cost 0 _ + (1-1))/1 = _
  simp [total]

/-- The actual path and the actual bookings; the deadline can be loose. -/
def Runs (n d : Nat) :=
  Batch w.capacity (fun _ => jobs w.code) w.stage.atSlot
    (w.stage.bookings id (List.replicate n 0)) d

/-- A rival need not use the same instructions or even the same
    algorithm twice. Retain just one priced resource and its draws. -/
def Rival (r : R) (amount n d : Nat) :=
  ∃ p : Plan R, Fits w.capacity (footprint .single p) ∧ Done p d ∧
    Clearance r 0 p ∧ n*amount ≤ demand (meter r) p

variable {w} {r : R} {amount n d : Nat}

omit [DecidableEq K] in
theorem admit {I : Type} {js : I → List (Job R)} {place : I → Plan R} {xs : List I}
    (ok : Batch w.capacity js place xs d)
    (clear : ∀ x ∈ xs, ∀ j ∈ js x, Trails r 0 j)
    (paid : ∀ x ∈ xs, amount ≤ demand (meter r) (place x)) :
    w.Rival r amount xs.length d := by
  refine ⟨_,ok.pooled,ok.done,?_,?_⟩
  · intro s hs
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hs
    exact (ok.localFit i hi).clearance (clear i hi) s h
  rw [demand_bind]
  have count : demand (fun _ => amount) xs = xs.length*amount := by
    clear ok clear paid
    induction xs with
    | nil => simp [demand]
    | cons i tail ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,← ih]
      rfl
  rw [← count]
  exact demand_mono paid

/-- A joint calendar saturating one mandatory resource certifies the
    exact slope, including against nonperiodic and clairvoyant plans. -/
theorem Valid.saturates (ok : w.Valid) {rate : Nat} (pos : 0 < rate)
    (cap : ∀ t, w.capacity r t ≤ rate)
    (clear : ∀ j ∈ jobs w.code, Trails r 0 j)
    (paid : ∀ p, Legal w.capacity .single (jobs w.code) p →
      w.interval*rate ≤ demand (meter r) p) :
    Slope w.Runs (w.Rival r (w.interval*rate)) w.interval 1 w.drain 0 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro n
    have ok' := ok.book.complete id (List.replicate n 0)
    change w.Runs n (w.stage.target id (List.replicate n 0) + w.drain) at ok'
    rw [simultaneous] at ok'
    exact ⟨_,ok',by simp⟩
  · intro n d ran
    have h := admit ran (fun _ _ => clear) (fun i hi => paid _ (ran.localFit i hi))
    have count (a : Nat) (xs : List Nat) :
        (Service.book 1 id w.stage.cost a xs).length = xs.length := by
      induction xs generalizing a with
      | nil => rfl
      | cons i xs ih => simp [Service.book,ih]
    simpa only [Service.Stage.bookings,show w.stage.width = 1 from rfl,
      count,List.length_replicate] using h
  · rintro n d ⟨p,fits,done,trail,work⟩
    have h := Nat.le_trans work (trail.volume cap fits done)
    rw [← Nat.mul_assoc,Nat.sub_zero] at h
    simpa using Nat.le_of_mul_le_mul_right h pos

end Runway
end Accelerando.Joint.Scoreboard
