import Accelerando.Results.Lathe.Minimax
import Accelerando.Results.Lathe.Isolate

namespace Accelerando.Lathe
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

theorem parts {m : Mode} (shared : Bool) :
    (block m).map (project shared) = (block main).map expand := by
  obtain ⟨size,sign⟩ := m
  cases size <;> cases sign <;> cases shared <;> decide +kernel

theorem booked (m : Mode) (k : Nat) (shared : Bool) :
    let ops := (trace (block m) k).map (project shared)
    demand (Scoreboard.fee Port.write) ops = 4*k ∧ ops.length = 12*k+2 ∧
    ops = (trace (block m) k).map expand := by
  simp only [trace,List.map_append,List.map_flatten,List.map_replicate,parts shared,shape m,
    demand_append,demand_repeat,List.length_append,List.length_flatten,List.sum_replicate_nat]
  change k*4+0 = 4*k ∧ k*12+2 = 12*k+2 ∧ _
  exact ⟨by omega,by omega,rfl⟩

abbrev Admit (r : Request) (p : List (Job Port)) :=
  ∀ {w : Workload} {z : Plan Port}, Legal supply w p z → ∀ s t, r.Covers s t z

theorem admits {r : Request} {ops : List (Instruction Reg Port)}
    (amount : demand (Scoreboard.fee Port.write) ops = r.cells) :
    Admit r (Scoreboard.jobs ops) := by
  intro w z ok s t
  refine ⟨List.finRange _,fun i no => absurd (List.mem_finRange _) no,?_⟩
  rw [List.length_finRange,Nat.one_mul,← amount]
  exact debit ok _

def implementation (r : Request) (code : List Nat) := cpu r.slice code

structure Certificate (r : Request) (code : List Nat) : Prop where
  function : Uniform (implementation r code) (contract r.slice) r.path
  admissible : Admit r r.offer
  schedule : Repeats supply r.offer r.cells [r.ticket.place 0]
  lower : ∀ {T : Type} {f : Behavior Entry T}, Implements f (contract r.slice) →
    ∀ (a : r.Input) (lift : T → List (Job Port)),
      ∃ t tr, f.returns (r.input a) t tr ∧
        ∀ {p : Nat} {ps : Train Port}, Repeats supply (lift tr) p ps →
          (∀ row ∈ ps, r.Covers (r.input a) t row) → ps.length*r.cells ≤ p
  dispatch : Online [r]
  feasible : ∀ s, (contract r.slice).pre s → ∃ t, (implementation r code).returns s t r.path ∧
    ∀ w, r.Paid w s t (r.ticket.place r.tick)
  duration : Minimax [r] (r.tick+r.cells+5)
  odds : ∀ w : r.Forecast, w.messages = 1 →
    Census.Density (r.Faster w 1) (r.cols.labels^r.cells) 5 (2^32)

theorem optimal (r : Request) : Certificate r (program r.slice.mode) where
  function := correct r.fit
  admissible := admits (booked r.slice.mode r.t true).1
  schedule := r.repeats
  lower proof a lift := interval proof a lift
  dispatch := causal (by simp [Service.Ordered])
  feasible := by
    intro s ok
    have z := correct r.fit
    obtain ⟨t,_,h⟩ := (z.total _ ok).2
    cases z.only ok h
    exact ⟨_,h,fun w => r.supplied w _ _ (Nat.le_refl _)⟩
  duration := price r
  odds := Request.one

namespace Clang

def work (r : Request) := tickets (record r.slice.mode r.t)
def rival (r : Request) := Isolate.jobsFor r.slice.mode r.t

structure Edge (r : Request) (ours theirs : List Nat) : Prop where
  optimum : Certificate r ours
  compiled : Uniform (indexed r.slice theirs) (contract r.slice) (record r.slice.mode r.t)
  eligible : Admit r (work r)
  paired : Repeats supply (work r) 513 (train r.t)
  minimal : ∀ {d : Nat} {orders : Train Port}, Repeats supply (work r) d orders →
    orders.length * 513 ≤ d*2
  gap : 2*r.cells+1 = 513
  insensitive : (r.path.map (project false)) = r.path.map expand
  isolated : Admit r (rival r)
  tied : Repeats supply (rival r) r.cells [plan (play .solo true 0 r.t)]
  shorter : (record r.slice.mode r.t).length + 62 = r.path.length

theorem edge (r : Request) (fixed : r.t = 64) :
    Edge r (program r.slice.mode) (code r.slice.mode) where
  optimum := optimal _
  compiled := by have f := r.fit;rw [fixed] at f ⊢; exact correct f
  eligible := admits (invoice r.slice.mode r.t).2.1
  paired := by rw [show 513 = period r.t by rw [fixed];rfl];exact attainable _ (by omega)
  minimal := by rw [show 513 = period r.t by rw [fixed];rfl];exact fun h => minimum h
  gap := by rw [Request.cells,fixed]
  insensitive := (booked r.slice.mode r.t false).2.2
  isolated := admits ((Isolate.equalWrites _).trans (invoice r.slice.mode r.t).2.1)
  tied := Isolate.attainable _ (by omega)
  shorter := by
    have a := (invoice r.slice.mode r.t).2.2
    have b := (booked r.slice.mode r.t true).2.1
    rw [List.length_map] at a b
    rw [Request.path,a,b]
    omega

private def sample (m : Mode) : Slice :=
  ⟨m,0x10000,0x20000,512*m.lanes,
    by obtain ⟨sz,b⟩ := m; cases sz <;> cases b <;> decide,
    by obtain ⟨sz,b⟩ := m; cases sz <;> cases b <;> decide,
    by obtain ⟨sz,b⟩ := m; cases sz <;> cases b <;> decide,
    by obtain ⟨sz,b⟩ := m; cases sz <;> cases b <;> decide⟩

theorem nonempty (m : Mode) (a : Nat) :
    ∃ r : Request, r.slice.mode = m ∧ r.t = 64 ∧ r.tick = a ∧
      r.slice.n*r.slice.mode.dst = 8192 := by
  have legal : Fit (sample m) 64 := by
    obtain ⟨sz,b⟩ := m
    cases sz <;> cases b <;> exact ⟨by decide,by decide,by decide⟩
  exact ⟨⟨_,_,legal,a⟩,rfl,rfl,rfl,legal.output⟩

end Clang
end Accelerando.Lathe
