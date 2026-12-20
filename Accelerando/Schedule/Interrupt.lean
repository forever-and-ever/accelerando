import Accelerando.Schedule.Governor

namespace Accelerando.Joint.Cadence
open Service
variable {X Y R : Type}

def cursor (c : Cadence) (g : Stage X R) (release : X → Nat) :=
  g.bookings (c.count ∘ release)

def placeAt (c : Cadence) (g : Stage X R) (p : Nat × X) := (g.atSlot p).map c.warp

def dispatch (c : Cadence) (g : Stage X R) (release : X → Nat) (xs : List X) :=
  (c.cursor g release xs).flatMap (c.placeAt g)

def floor (c : Cadence) (g : Stage X R) (release : X → Nat) :=
  g.target (c.count ∘ release)

variable [DecidableEq R] (c : Cadence) (g : Stage X R) (limit : Supply R) (unit : R)

/-- Only the bottleneck needs to close. Other resources can operate
    continuously, with arbitrary extra capacity even on open ticks. -/
structure Envelope : Prop where
  funded : ∀ u i, g.supply u i ≤ limit u (c.atTick i)
  scarce : ∀ t, limit unit t ≤ if c.live t then g.width else 0

/-- Every arrival is represented by its booking. The actual plan, with
    stable job numbers, is the output of the same online governor. -/
structure Served (release : X → Nat) (xs : List X) (d : Nat) : Prop where
  legal : Batch limit (g.jobs ∘ Prod.snd) (c.placeAt g) (c.cursor g release xs) d
  available : ∀ p ∈ c.cursor g release xs, From (release p.2) (c.placeAt g p)
  follows : (governor g release).follows (hear release) (c,xs) (c.dispatch g release xs)

/-- Only remove the unavailable service. A concrete envelope exists
    for every cadence and constant supply with this bottleneck. -/
def interrupt (u : R) (t : Nat) :=
  if u = unit ∧ ¬ c.live t then 0 else g.supply u t

theorem concrete (flat : ∀ u t, g.supply u t = g.supply u 0)
    (width : g.supply unit 0 = g.width) :
    c.Envelope g (c.interrupt g unit) unit := by
  constructor
  · intro u i
    have openAt := (c.atLive (k:=i) (t:=c.atTick i)).mp rfl
    rw [interrupt,if_neg (fun h => h.2 openAt.1),flat u i,flat u (c.atTick i)]
    exact Nat.le_refl _
  intro t
  rw [interrupt,flat unit t,width]
  cases c.live t <;> simp

variable {c g limit unit} {release : X → Nat} {xs : List X} {d lag : Nat}

omit [DecidableEq R] in
theorem gain (h : c.Envelope g limit unit) (t : Nat) :
    c.count t*g.width + limit unit t ≤ c.count (t+1)*g.width := by
  rw [c.unit,Nat.add_mul]
  have := h.scarce t
  cases h : c.live t <;> simp [h] at * <;> omega

theorem serveAt (fund : ∀ u i, g.supply u i ≤ limit u (c.atTick i)) (ok : g.Valid)
    (simple : ∀ x, Instant (g.jobs x)) (sorted : Ordered release xs)
    (time : c.floor g release xs + g.lag ≤ c.count d) :
    c.Served g limit release xs d := by
  have ok' := c.batch (ok.complete (c.count ∘ release) xs) (fun x _ => simple x.2) fund
  constructor
  · exact ⟨ok'.localFit,ok'.pooled,fun s mem =>
      Nat.le_trans (ok'.done _ mem) (c.deadline.mpr time)⟩
  · intro p mem
    exact c.activeRelease (ok.started mem)
  unfold dispatch placeAt
  rw [← List.map_flatMap]
  exact c.causal ok sorted

theorem serve (h : c.Envelope g limit unit) (ok : g.Valid)
    (simple : ∀ x, Instant (g.jobs x)) (sorted : Ordered release xs)
    (time : c.floor g release xs + g.lag ≤ c.count d) :
    c.Served g limit release xs d :=
  serveAt h.funded ok simple sorted time

/-- Clairvoyant rivals may schedule on every wall tick. They only
    owe the individual jobs, release times and actual supply. -/
theorem cut (h : c.Envelope g limit unit) (ok : g.Valid)
    {jobs : Y → List (Job R)} {plan : Y → Plan R} {ys : List Y}
    (view : Y → X) (rival : Batch limit jobs plan ys d)
    (order : Ordered release (ys.map view))
    (start : ∀ y ∈ ys, From (release (view y)) (plan y))
    (trail : ∀ y ∈ ys, ∀ j ∈ jobs y, Trails unit lag j)
    (paid : ∀ y ∈ ys, 0 < g.cost (view y) ∧ g.cost (view y) ≤ demand (meter unit) (plan y)) :
    c.floor g release (ys.map view) ≤ c.count (d-lag) := by
  have ord : Ordered (release ∘ view) ys := by
    unfold Ordered at order
    rw [List.pairwise_map] at order
    exact order
  have lo := gradient g.width (release ∘ view) (g.cost ∘ view) c.count unit rival
    (gain h) ord start trail paid
  unfold floor Stage.target Stage.bound
  rw [Service.map]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul ok.positive,Nat.succ_mul]
  have := ok.positive
  unfold Function.comp at lo ⊢
  omega

/-- If another calendar finishes this prefix at d, wait only for
    enough additional service to cover the pipeline depth. -/
theorem chase (h : c.Envelope g limit unit) (ok : g.Valid)
    (simple : ∀ x, Instant (g.jobs x)) (sorted : Ordered release xs)
    (bound : c.floor g release xs ≤ c.count (d-lag)) {extra : Nat}
    (supply : c.count (d-lag) + g.lag ≤ c.count (d+extra)) :
    c.Served g limit release xs (d+extra) :=
  serve h ok simple sorted (Nat.le_trans (Nat.add_le_add_right bound _) supply)

end Accelerando.Joint.Cadence
