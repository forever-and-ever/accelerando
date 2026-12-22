import Accelerando.Bounds.Sluice

namespace Accelerando.Joint

/-- Nominal core ticks between launches and lookahead measured
    in launch opportunities. Neither one is a physical price. -/
structure Gear where
  gap : Nat
  reach : Nat
  steps : 0 < gap
  room : 0 < reach

namespace Gear
variable (g : Gear) (s : Sluice)

def reference : Pool := ⟨g.reach,g.gap*g.reach,g.room,Nat.mul_pos g.steps g.room⟩

def spacing : Pool := ⟨1,g.gap,by decide,g.steps⟩
def reachLimit : Pool := ⟨g.reach,s.transit,g.room,s.flight⟩

def guard : Sluice where
  transit := max s.transit g.gap
  flight := Nat.lt_of_lt_of_le s.flight (Nat.le_max_left ..)
  rules := g.spacing :: g.reachLimit s :: s.rules
  returns := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|more
    · exact Nat.le_max_right ..
    rcases List.mem_cons.mp more with rfl|old
    · exact Nat.le_max_left ..
    exact Nat.le_trans (s.returns _ old) (Nat.le_max_left ..)

end Gear

/-- Offers may be lost to stalls, even when the execution could
    have used them. Unused offers do not accumulate as credits. -/
structure Pacer (g : Gear) (s : Sluice) where
  offer : Nat → Nat
  holds : ∀ b ∈ (g.guard s).rules, ∀ i, offer i + b.latency ≤ offer (i+b.channels)

namespace Pacer
variable {g : Gear} {s : Sluice} (v : Pacer g s)

def eager (g : Gear) (s : Sluice) : Pacer g s where
  offer := (g.guard s).fire (fun _ => 0)
  holds := by
    intro b hb i
    simpa only [Nat.add_sub_cancel] using
      ((g.guard s).tick (fun _ => 0) (i+b.channels)).2.2 b hb (Nat.le_add_left ..)

theorem step (i : Nat) : v.offer i + g.gap ≤ v.offer (i+1) :=
  v.holds g.spacing List.mem_cons_self i

theorem reserve (i : Nat) : v.offer i + s.transit ≤ v.offer (i+g.reach) :=
  v.holds (g.reachLimit s) (List.mem_cons_of_mem _ List.mem_cons_self) i

theorem sorted {i j : Nat} (le : i ≤ j) : v.offer i ≤ v.offer j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right ..) (v.step j))

theorem spaced {i j : Nat} {b : Pool} (hb : b ∈ s.rules) (le : i+b.channels ≤ j) :
    v.offer i + b.latency ≤ v.offer j :=
  Nat.le_trans (v.holds b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) i) (v.sorted le)

theorem earliest (i : Nat) : (eager g s).offer i ≤ v.offer i := by
  have chain {m t : Nat} (c : (g.guard s).Chain m t) : t ≤ v.offer m := by
    induction c with
    | nil => exact Nat.zero_le _
    | @cons a m _ ha _ ih =>
      rw [Nat.add_comm,Nat.add_comm a.channels]
      exact Nat.le_trans (Nat.add_le_add_right ih _) (v.holds a ha m)
  obtain ⟨j,m,t,path,h,eq⟩ := (g.guard s).tight (fun _ => 0) i
  change (g.guard s).fire _ _ ≤ _
  rw [eq,Nat.zero_add]
  exact Nat.le_trans (chain path) (v.sorted (by omega))

def clock : Cadence where
  atTick t := v.offer (t / g.gap) + t % g.gap
  step t := by
    have h : t / g.gap ≤ (t+1) / g.gap := Nat.div_le_div_right (by omega)
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · have x := Nat.mod_add_div t g.gap
      have y := Nat.mod_add_div (t+1) g.gap
      rw [eq] at x ⊢
      omega
    have later := Nat.le_trans (v.step _) (v.sorted lt)
    have rem := Nat.mod_lt t g.steps
    omega

theorem mark (i : Nat) : v.clock.atTick (i*g.gap) = v.offer i := by
  change v.offer (i*g.gap/g.gap) + i*g.gap%g.gap = _
  rw [Nat.mul_div_cancel _ g.steps,Nat.mul_mod_left,Nat.add_zero]

/-- Phase may oscillate. The upper and lower deviations are each paid
    once across the entire observation interval. -/
structure Phase (p : Pool) (delay advance : Nat) : Prop where
  late : ∀ i, v.offer i * p.channels ≤ i*p.latency + delay
  early : ∀ i, i*p.latency ≤ v.offer i*p.channels + advance

variable {p : Pool}

theorem pace (rate : (g.guard s).Rate p) : g.gap*p.channels ≤ p.latency := by
  have h := rate.space g.spacing List.mem_cons_self
  simpa [Gear.spacing] using h

theorem phase (rate : (g.guard s).Rate p) {b : Pool} (rule : b ∈ (g.guard s).rules)
    (tight : p.latency*b.channels ≤ b.latency*p.channels) :
    (eager g s).Phase p 0 ((b.channels-1)*(p.latency-g.gap*p.channels)) := by
  constructor
  · intro i
    obtain ⟨j,m,t,path,le,eq⟩ := (g.guard s).tight (fun _ => 0) i
    change (g.guard s).fire _ i * _ ≤ _
    rw [eq,Nat.zero_add,Nat.add_zero]
    exact Nat.le_trans (rate.path path) (Nat.mul_le_mul_right _ (by omega))
  intro i
  have base (k : Nat) : k*g.gap ≤ (eager g s).offer k := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      exact Nat.le_trans (Nat.add_le_add_right ih _) ((eager g s).step j)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases inside : i < b.channels
    · have width := Nat.mul_le_mul_right (p.latency-g.gap*p.channels)
        (show i ≤ b.channels-1 by omega)
      have earn := Nat.mul_le_mul_right p.channels (base i)
      have price := Nat.mul_le_mul_left i (pace rate)
      rw [Nat.mul_sub] at width
      rw [Nat.mul_assoc] at earn
      omega
    let j := i-b.channels
    have eq : j+b.channels = i := by unfold j; omega
    have grow := Nat.mul_le_mul_right p.channels ((eager g s).holds b rule j)
    rw [eq,Nat.add_mul] at grow
    have old := ih j (by have := b.openLane; omega)
    have sum := congrArg (· * p.latency) eq
    rw [Nat.add_mul,Nat.mul_comm b.channels] at sum
    omega

end Pacer
end Accelerando.Joint
