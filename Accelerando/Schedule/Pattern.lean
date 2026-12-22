import Accelerando.Schedule.Probe

namespace Accelerando.Joint

variable {K R : Type} {p : Plan R}

instance (p : Plan R) : Decidable (Cadence.Immediate p) := by
  unfold Cadence.Immediate; infer_instance

variable [DecidableEq R]

theorem Cadence.Immediate.idle (h : Cadence.Immediate p) {t : Nat}
    (none : ∀ s ∈ p, s.start ≠ t) (r : R) : load (footprint .single p) r t = 0 := by
  apply load_zero
  intro d mem hit
  obtain ⟨s,hs,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp here
  exact none s hs (by simpa only [Workload.phase,h s hs u hu,Nat.add_zero] using hit.2)

namespace Scoreboard
variable [DecidableEq K] {a b c age : Nat} {cap : Supply R} {x y z : Tile K R}

/-- A tile between two drained boundaries. -/
structure Strip (cap : Supply R) (age a b : Nat) (z : Tile K R) : Prop where
  order : Run (empty a) (empty b) z
  quick : Dwell age z
  paid : Fits cap (footprint .single (plan z))
  instant : Cadence.Immediate (plan z)
  drain : Done (plan z) b

omit [DecidableEq R] in
theorem Run.opening {s t : File K Nat} (h : Run s t z) : Service.From s.door (plan z) := by
  induction z generalizing s with
  | nil => exact fun _ mem => nomatch mem
  | cons b z ih =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl
      · exact h.1.2.2.1
      exact Nat.le_trans h.1.2.2.1 h.1.2.2.2.1
    exact Nat.le_trans h.1.2.2.1 (ih h.2 v right)

omit [DecidableEq R] in
theorem Run.live {s t : File K Nat} (h : Run s t z) :
    ∀ v ∈ plan z, 0 < v.route.duration := by
  induction z generalizing s with
  | nil => simp [plan]
  | cons b z ih =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl
      · exact h.1.1.1
      exact h.1.2.1.1
    exact ih h.2 v right

omit [DecidableEq R] in
theorem Run.loosen {s t u : File K Nat} (ok : Run s t z) (le : t.LE u) : Run s u z := by
  induction z generalizing s with
  | nil => exact ⟨Nat.le_trans ok.1 le.1,fun k => Nat.le_trans (ok.2 k) (le.2 k)⟩
  | cons b z ih => exact ⟨ok.1,ih ok.2⟩

theorem Strip.append (l : Strip cap age a b x) (r : Strip cap age b c y) (h : b ≤ c) :
    Strip cap age a c (x++y) := by
  refine ⟨l.order.append r.order,l.quick.append r.quick,?_,?_,?_⟩
  · intro u t
    rw [plan_append,footprint,List.flatMap_append,load_append]
    change load (footprint .single (plan x)) u t + load (footprint .single (plan y)) u t ≤ _
    by_cases before : t < b
    · rw [r.instant.idle (fun s mem => Nat.ne_of_gt
        (Nat.lt_of_lt_of_le before (r.order.opening s mem))) u,Nat.add_zero]
      exact l.paid _ _
    have endBy : ∀ s ∈ plan x, s.start ≠ t := by
      intro s mem
      have k := l.drain s mem
      have := l.order.live s mem
      unfold Slot.finish at k
      omega
    rw [l.instant.idle endBy,Nat.zero_add]
    exact r.paid _ _
  · rw [plan_append]
    exact fun s mem => (List.mem_append.mp mem).elim (l.instant s) (r.instant s)
  rw [plan_append]
  exact fun s mem => (List.mem_append.mp mem).elim (fun v => Nat.le_trans (l.drain _ v) h)
    (r.drain s)

def reel (z : Tile K R) (period a : Nat) : Nat → Tile K R
  | 0 => []
  | i+1 => stretch a a z ++ reel z period (a+period) i

private def row (z : Tile K R) (p : Nat) : Rail R :=
  fun i => (plan z).map (Slot.delay (i*p))

omit [DecidableEq R] [DecidableEq K] in
private theorem portion (period n : Nat) :
    plan (reel z period 0 n) = (row z period).segment 0 n := by
  have more (i : Nat) :
      plan (reel z period (i*period) n) = (row z period).segment i n := by
    induction n generalizing i with
    | zero => simp [Rail.segment,reel,plan]
    | succ n ih =>
      rw [reel,plan_append,translatedPlan,← Nat.succ_mul,ih,Nat.add_comm n,Rail.split]
      simp [Rail.segment,row]
  simpa only [Nat.zero_mul] using more 0

/-- A finite modulo certificate. A copy may remain active across
    several subsequent copies; only the final one pays a drain. -/
structure Pattern (cap : Supply R) (age period pad : Nat) (s : File K Nat) (z : Tile K R) :
    Prop where
  positive : 0 < period
  fixed : ∀ r t, cap r t = cap r 0
  seam : s.LE (empty pad)
  run : Run s (advance period period s) z
  quick : Dwell age z
  paid : Fits cap (footprint (.periodic period) (plan z))
  instant : Cadence.Immediate (plan z)
  drain : Done (plan z) (period+pad)

namespace Pattern
variable {s : File K Nat} {period pad : Nat} (h : Pattern cap age period pad s z)
include h

theorem rail : Rail.Valid (row z period) cap 1 period where
  positive := h.positive
  cycle i := by simp [row,Slot.delay,Nat.succ_mul,Nat.add_left_comm,Nat.add_comm]
  fixed := h.fixed
  fits := by
    have id : (Slot.delay 0 : Slot R → Slot R) = id := by funext v; simp [Slot.delay]
    simpa only [show (row z period).segment 0 1 = plan z by simp [Rail.segment,row,id]]
      using h.paid

theorem paidAt (a n : Nat) :
    Fits cap (footprint .single (plan (reel z period a n))) := by
  have shift : plan (reel z period a n) = (plan (reel z period 0 n)).map (Slot.delay a) := by
    suffices move : ∀ b, plan (reel z period (a+b) n) =
        (plan (reel z period b n)).map (Slot.delay a) from move 0
    intro b
    induction n generalizing b with
      | zero => simp [reel,plan]
      | succ k ih =>
        rw [reel,reel,plan_append,plan_append,List.map_append,translatedPlan,translatedPlan,
          Nat.add_assoc,ih]
        simp [Slot.delay,Function.comp_def,Nat.add_assoc]
  rw [shift,portion]
  have full := h.rail.fold (k:=n+1) (Under.refl ((row z period).segment 0 n)) (by omega)
  have ok := Pays.shift_fits a
    (Fits.unfold (Nat.mul_pos (Nat.succ_pos _) h.positive) h.fixed full)
  intro r t
  apply Nat.le_trans (ok r t)
  unfold Pays.shift
  split
  · rw [h.fixed r (t-a),h.fixed r t]; exact Nat.le_refl _
  exact Nat.zero_le _

theorem wind (a n : Nat) : Strip cap age a (a+n*period+pad) (reel z period a n) := by
  have loop (k t : Nat) :
      let y := reel z period t k
      let b := t+k*period
      Run (advance t t s) (advance b b s) y ∧ Dwell age y ∧ Cadence.Immediate (plan y) ∧
        Done (plan y) (b+pad) := by
    induction k generalizing t with
    | zero =>
      simp [reel,plan,Run,File.LE,Dwell,Cadence.Immediate,Done]
    | succ k ih =>
      dsimp only
      rw [reel,plan_append,Nat.succ_mul,show t+(k*period+period) = t+period+k*period by omega]
      obtain ⟨ok,fast,now,endBy⟩ := ih (t+period)
      have buy := h.run.delay t
      have ready : advance t t (advance period period s) = advance (t+period) (t+period) s := by
        simp [advance,Nat.add_assoc]
      rw [ready] at buy
      refine ⟨buy.append ok,(h.quick.move (Nat.le_refl _) (Nat.le_refl _)).append fast,?_,?_⟩
      · intro b mem
        rcases List.mem_append.mp mem with left|right
        · rw [translatedPlan] at left
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp left
          exact h.instant v hv
        exact now b right
      intro b mem
      rcases List.mem_append.mp mem with left|right
      · have le := located t _ h.drain b left
        omega
      exact endBy b right
  obtain ⟨ord,ageOK,instant,drain⟩ := loop n a
  exact ⟨(ord.weaken ⟨Nat.le_add_right ..,fun _ => Nat.le_add_right ..⟩).loosen
    ⟨Nat.add_le_add_left h.seam.1 _,fun k => Nat.add_le_add_left (h.seam.2 k) _⟩,
    ageOK,h.paidAt a n,instant,drain⟩

end Pattern
end Scoreboard
end Accelerando.Joint
