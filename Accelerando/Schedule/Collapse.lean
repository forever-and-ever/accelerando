import Accelerando.Schedule.Caption

namespace Accelerando.Joint.Scoreboard.Caption
open Station

variable {I K G R : Type} [DecidableEq R]

def charged (unit : R) (s : Station K G R) : Bool :=
  decide (0 < load s.op.front.uses unit 0)

/-- Group pieces by rename. Only the first piece may carry I/O. -/
def faithful (unit : R) (xs : Tape K G R) :=
  ∀ s ∈ xs, charged unit s = false → s.probe = .quiet

private theorem align (unit : R) (c : Cadence) (xs : Tape K G R) (z : Tile G R)
    (same : path z = core xs) (aux : faithful unit xs) :
    ((xs.filter (charged unit)).map fun s => s.op.execute.duration) =
      (bundles unit z).map (fun b => b.op.execute.duration) ∧
    log c ((xs.filter (charged unit)).map Station.probe) (bundles unit z) =
      Station.log xs ((plan z).map c.warp) := by
  induction xs generalizing z with
  | nil =>
    cases z with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons a xs ih =>
    cases z with
    | nil => contradiction
    | cons b z =>
      have eq := List.cons.inj same
      obtain ⟨age,trace⟩ := ih z eq.2 (fun s mem => aux s (List.mem_cons_of_mem a mem))
      have coin : starts unit b = charged unit a := by rw [starts,charged,eq.1]
      have part : Station.log (a::xs) ((plan (b::z)).map c.warp) =
          if a.probe.active then (a.probe,c.atTick b.issue) :: Station.log xs ((plan z).map c.warp)
          else Station.log xs ((plan z).map c.warp) := by
        change List.filter _ ((Probe.quiet,c.atTick b.enter) :: (a.probe,c.atTick b.issue) ::
          ((marks xs).zip (((plan z).map c.warp).map Slot.start))) = _
        rw [List.filter_cons_of_neg (by simp [Probe.active]),List.filter_cons]
        rfl
      rw [part,← trace]
      unfold bundles at age ⊢
      cases h : charged unit a
      · rw [aux a List.mem_cons_self h]
        simp only [List.filter_cons,coin,h,Bool.false_eq_true,if_false,Probe.active]
        exact ⟨age,True.intro⟩
      simp only [List.filter_cons,coin,h,if_true,List.map_cons,age,eq.1,true_and]
      unfold log
      rw [List.zipWith_cons_cons,List.filter_cons]
      rfl

variable {xs : List I} {z : Tile G R} {c : Cadence} {unit : R}
  {age width span cap transit d : Nat} {send : K → Nat} {need : K → Prop}

omit [DecidableEq R] in
private theorem issuer [DecidableEq G] {a u : File G Nat}
    (h : Run a u z) : ∀ b ∈ z, b.enter ≤ b.issue := by
  induction z generalizing a with
  | nil => simp
  | cons x xs ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl|later
    · exact h.1.2.2.2.1
    exact ih h.2 _ later

/-- Extract the optimistic one-instruction ledger from a checked
    schedule. No requests may be added by contracting split jobs. -/
theorem collapse [DecidableEq G] {a u : File G Nat} (code : I → Caption K)
    (tape : Tape K G R) (same : path z = core tape) (aux : faithful unit tape)
    (record : xs.map code = (tape.filter (charged unit)).map
      fun s => ⟨s.probe,s.op.execute.duration⟩)
    (order : Run a u z) (queue : Retires c unit age span width z)
    (space : ∀ t, live c age t (bundles unit z) ≤ cap)
    (done : ∀ k, need k → send k + transit ≤ d)
    (permit : ∀ k, need k → ∃ t, (.request k,t) ∈ Station.log tape ((plan z).map c.warp) ∧ t < send k)
    (wait : ∀ ls t, (.demand ls,t) ∈ Station.log tape ((plan z).map c.warp) →
      ∀ k ∈ ls, send k + transit ≤ t) :
    Nonempty (Leash xs need (asks code) (uses code) cap transit d) := by
  obtain ⟨duration,trace⟩ := align unit c tape z same aux
  have ok : Account xs code (bundles unit z) c age cap := by
    refine ⟨?_,queue.capacity.ordered,space,?_⟩
    · rw [← List.map_map,record,List.map_map]
      exact duration
    intro b mem
    exact ⟨issuer order b (List.mem_filter.mp mem).1,(queue.capacity.clears b mem).2⟩
  apply ok.project done
  · rw [← List.map_map,record,List.map_map]
    rw [← trace] at permit
    exact permit
  rw [← List.map_map,record,List.map_map]
  rw [← trace] at wait
  exact wait

end Accelerando.Joint.Scoreboard.Caption
