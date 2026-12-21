import Accelerando.Results.Lathe.Receipt

namespace Accelerando.Lathe.Request
open Joint Embargo Census X86.AVX2 Zen2.Mill

/-- Relax even the path and result to arbitrary choices for each word.
    A success is existential in both the run and its legal schedule. -/
def Faster (r : Request) (w : r.Forecast) (k : Nat) (x : r.Input) :=
  ∃ (t : Entry) (jobs : List (Job Port)) (p : Plan Port) (d : Nat),
    (contract r.slice).post (r.input x) t ∧ Legal supply .single jobs p ∧
    r.Paid w (r.input x) t p ∧ Done p d ∧ d+k ≤ r.tick+r.cells+5

variable {r : Request} {w : r.Forecast} {k : Nat}

theorem luck {x : r.Input} (small : k ≤ r.cells) (fast : r.Faster w k x) :
    w.wheel.Lucky k x := by
  obtain ⟨t,js,p,d,out,legal,paid,done,win⟩ := fast
  let tail := Service.mature (r.tick+5) p
  have sub : tail.Sublist p := List.filter_sublist
  have clear := legal.drains .write
  have room := Service.room (r:=Port.write) (p:=tail) (a:=r.tick+5)
    (d:=d) (lag:=0) id
    (fun s m => of_decide_eq_true (List.mem_filter.mp m).2)
    (fun _ m => done _ (sub.subset m)) (fun _ m => clear _ (sub.subset m))
    (legal.resources.thin (footprint_sublist sub _)) (fun _ => Nat.le_refl _)
  change demand (meter Port.write) tail ≤ d-(r.tick+5) at room
  apply winning out paid
  change demand (meter Port.write) tail + k ≤ r.cells
  omega

theorem risk (w : r.Forecast) (small : k ≤ r.cells) :
    Density (r.Faster w k) (r.cols.labels^r.cells)
      (w.messages*prizes r.cols.labels w.seats k) (r.cols.labels^w.seats) :=
  (w.wheel.odds k).narrow (fun _ => luck small)

theorem hostile (w : r.Forecast) :
    ∃ x, ¬ r.Faster w 1 x := by
  obtain ⟨x,avoid⟩ := w.wheel.spoil w.short
  exact ⟨x,fun h => avoid (luck (by have := r.size;omega) h)⟩

theorem chance (w : r.Forecast) :
    Density (r.Faster w 1) (r.cols.labels^r.cells) (w.messages*w.seats) r.cols.labels := by
  have each (j) :
      Density (fun x => 1 ≤ (hits x (w.wheel.showAt j)).length)
        (r.cols.labels^r.cells) w.seats r.cols.labels := by
    have union := Density.someOf
      (P:=fun (p : Fin r.cells × Fin r.cols.labels) (x : r.Input) => x p.1 = p.2)
      (s:=r.cols.labels^r.cells) (a:=1) (b:=r.cols.labels) (w.wheel.showAt j) (by
        intro p _
        have h := column (q:=r.cells) [p.2] p.1
        exact h.narrow (fun _ hit => List.mem_singleton.mpr hit))
    rw [w.wheel.length,Nat.mul_one] at union
    apply union.narrow
    intro x ok
    obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil (l:=hits x (w.wheel.showAt j))
      (fun e => by rw [e] at ok;contradiction)
    have := List.mem_filter.mp mem
    exact ⟨p,this.1,of_decide_eq_true this.2⟩
  have union := Density.someOf
    (P:=fun j x => 1 ≤ (hits x (w.wheel.showAt j)).length)
    (List.finRange w.messages) (fun j _ => each j)
  rw [List.length_finRange] at union
  apply union.narrow
  intro x h
  obtain ⟨i,lucky⟩ := luck (by have := r.size;omega) h
  exact ⟨i,List.mem_finRange _,lucky⟩

theorem one (w : r.Forecast) (closed : w.messages = 1) :
    Density (r.Faster w 1) (r.cols.labels^r.cells) 5 (2^32) := by
  intro size f unique inside
  have h := chance w f unique inside
  rw [closed,Nat.one_mul] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ r.distinct)
    (Nat.le_trans h (Nat.mul_le_mul_left _ w.fits))

end Accelerando.Lathe.Request
