import Accelerando.Results.Lathe.Odds

namespace Accelerando.Lathe
open Joint Embargo X86.AVX2 Zen2.Mill

/-- The advice wheel may depend even on all earlier private data.
    No policy for choosing a wheel is privileged. -/
structure Round where
  r : Request
  table : r.Forecast
  x : r.Input

def Round.lost (v : Round) := ¬ v.table.wheel.Lucky 1 v.x

abbrev Dealer := List Round → (r : Request) → r.Forecast

noncomputable def answer (r : Request) (table : r.Forecast) : Round :=
  ⟨r,table,(table.wheel.spoil table.short).choose⟩

noncomputable def deal (opponent : Dealer) (past : List Round) : List Request → List Round
  | [] => []
  | r::rs =>
    let card := answer r (opponent past r)
    card :: deal opponent (past ++ [card]) rs

variable (opponent : Dealer) (past : List Round)

theorem exactDeal (rs : List Request) :
    (deal opponent past rs).map Round.r = rs ∧
      ∀ v ∈ deal opponent past rs, v.lost := by
  induction rs generalizing past with
  | nil => simp [deal]
  | cons r rs ih =>
    let g := opponent past r
    obtain ⟨eq,cards⟩ := ih (past ++ [answer r g])
    rw [deal,List.map_cons,List.forall_mem_cons]
    exact ⟨congrArg (List.cons r) eq,(g.wheel.spoil g.short).choose_spec,cards⟩

theorem continuation (rs ys : List Request) :
    deal opponent past (rs++ys) =
      deal opponent past rs ++ deal opponent (past ++ deal opponent past rs) ys := by
  induction rs generalizing past with
  | nil => simp [deal]
  | cons r rs ih => simp only [List.cons_append,deal,ih,List.append_assoc,List.nil_append]

/-- A lower projection: let a rival choose any result state satisfying
    the postcondition and any job graph, even after seeing the input. -/
def Round.Valid (v : Round) (p : Plan Port) :=
  ∃ t, (contract v.r.slice).post (v.r.input v.x) t ∧ v.r.Paid v.table (v.r.input v.x) t p

theorem Round.project {T : Type} (v : Round) {f : Behavior Entry T}
    (impl : Implements f (contract v.r.slice)) :
    ∃ t tr, f.returns (v.r.input v.x) t tr ∧
      ∀ p, v.r.Paid v.table (v.r.input v.x) t p → v.Valid p := by
  have start := v.r.starts (v.r.cols.seed v.x)
  obtain ⟨t,tr,h⟩ := (impl.total _ start).2
  exact ⟨t,tr,h,fun _ paid => ⟨t,impl.result start h,paid⟩⟩

structure Attempt where
  card : Round
  graph : List (Job Port)
  plan : Plan Port

def Attempt.task (u : Attempt) := u.card.r

def Due (xs : List Round) (d : Nat) :=
  ∃ us : List Attempt, us.map Attempt.card = xs ∧
    Batch supply Attempt.graph Attempt.plan us d ∧ ∀ u ∈ us, u.card.Valid u.plan

theorem exclusion (rs : List Request) (order : Service.Ordered Request.tick rs)
    (busy : rs ≠ []) {d : Nat} (due : Due (deal opponent past rs) d) :
    deadline rs ≤ d := by
  obtain ⟨us,eq,batch,ok⟩ := due
  have ⟨dealt,bad⟩ := exactDeal opponent past rs
  have same : us.map Attempt.task = rs := by
    rw [← dealt,← eq,List.map_map];rfl
  have nonempty : us ≠ [] := fun e => busy (by rw [← same,e];rfl)
  have price (u) (m : u ∈ us) : 0 < line.cost u.task ∧ line.cost u.task ≤
      demand (meter Port.write) (Service.mature (u.task.tick+5) u.plan) := by
    obtain ⟨t,post,paid⟩ := ok u m
    have lost := bad u.card (by rw [← eq];exact List.mem_map_of_mem m)
    exact ⟨Nat.lt_of_lt_of_le (by decide) u.task.size,Request.forced post paid lost⟩
  have h := Service.stagger (g:=line) (clock:=Request.tick) .write Attempt.task batch
    equipped.positive (fun _ => Nat.le_refl _) (by rwa [same]) nonempty
    (fun u m => (batch.localFit u m).drains .write) price
  rw [same] at h
  exact h

theorem enters (rs : List Request) :
    ∀ m ∈ line.bookings Request.tick rs, ∀ s, (contract m.2.slice).pre s →
      ∃ t, (cpu m.2.slice (program m.2.slice.mode)).returns s t m.2.path ∧
        (contract m.2.slice).post s t ∧ ∀ w, m.2.Paid w s t (line.atSlot m) := by
  intro m mem s start
  have ready : m.2.tick ≤ m.1 := by
    have h := (Service.booked _ _ _ mem).1
    change m.2.tick*1 ≤ m.1 at h
    simpa using h
  have ok := correct m.2.fit
  obtain ⟨t,_,h⟩ := (ok.total _ start).2
  cases ok.only start h
  exact ⟨_,h,ok.result start h,fun w => m.2.supplied w _ _ ready⟩

end Accelerando.Lathe
