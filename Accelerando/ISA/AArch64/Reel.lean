import Accelerando.ISA.AArch64.Tape

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c k : Nat} {V S A B : Type} {x y : Input n c V} {p : Code n c V S A B}
    {g : Read n c V S} {r : File S}

def unread (n k : Nat) := (List.finRange n).drop k
def slice (n k w : Nat) := (unread n k).take w

def Load.next (l : Load) (k : Nat) := k + space l.form
def Load.page (l : Load) (n k : Nat) (b : Bool) :=
  slice n (if b then k+l.width false else k) (l.width b)

def Reel (x y : Input n c V) (p : Code n c V S A B) (r : File S) (k : Nat) :=
  k + traffic (run x p r).path = n ∧ Tight (run x p r).path ∧
  ∀ j, visits x p r j = (unread n k).map (y j)

theorem Once.reel (h : Once p r x) : Reel x (tape p r x) p r 0 :=
  ⟨by rw [h.used,Nat.zero_add],h.full,fun j => by rw [unread,List.drop_zero,h.contents]⟩

theorem Load.partition (l : Load) (n k : Nat) :
    (l.page n k false ++ l.page n k true) ++ unread n (l.next k) = unread n k := by
  have total : space l.form = l.width false + l.width true := by cases l <;> rfl
  have split (t w) : slice n t w ++ unread n (t+w) = unread n t := by
    unfold slice unread
    rw [← List.drop_drop,List.take_append_drop]
  simp only [page,next,total,← Nat.add_assoc,List.append_assoc,Bool.false_eq_true,if_false,if_true]
  rw [split,split]

theorem Reel.pop (h : Reel x y (.load g p) r k) :
    (∀ b j, ((g.event r).rows b j).map (x j) = (g.kind.page n k b).map (y j)) ∧
    Reel x y p (g.step x r) (g.kind.next k) := by
  obtain ⟨size,full,rest⟩ := h
  have total : space g.kind.form = g.kind.width false + g.kind.width true := by
    cases g.kind <;> rfl
  have count : g.kind.next k + traffic (run x p (g.step x r)).path = n := by
    rw [Load.next,Nat.add_assoc]
    exact size
  have parts (j) : (∀ b, ((g.event r).rows b j).length = g.kind.width b) ∧
      (fetched j (run x p (g.step x r)).path).length = traffic (run x p (g.step x r)).path := by
    have eq : ((g.event r).rows false j).length + ((g.event r).rows true j).length +
        (fetched j (run x p (g.step x r)).path).length =
      space g.kind.form + traffic (run x p (g.step x r)).path := by
      have := full j
      simp only [run,Execution.prepend,fetched,List.flatMap_cons,List.length_append,traffic,
        List.map_cons,List.sum_cons,Read.event] at this ⊢
      exact this
    have tail := slots p x (g.step x r) j
    have bound (b) : ((g.event r).rows b j).length ≤ g.kind.width b := by
      simp only [Read.event,Read.select,List.length_take]
      exact Nat.min_le_left _ _
    have a := bound false
    have b := bound true
    exact ⟨fun bit => by cases bit <;> omega,by omega⟩
  have head (j) :
      (∀ b, ((g.event r).rows b j).map (x j) = (g.kind.page n k b).map (y j)) ∧
      visits x p (g.step x r) j = (unread n (g.kind.next k)).map (y j) := by
    have wide := count
    rw [Load.next,total] at wide
    have side (b) : ((g.event r).rows b j).length = (g.kind.page n k b).length := by
      simp only [(parts j).1,Load.page,slice,unread,List.length_take,List.length_drop,
        List.length_finRange]
      cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega
    have stamp := rest j
    rw [← g.kind.partition n k] at stamp
    simp only [visits,run,Execution.prepend,fetched,List.flatMap_cons,List.map_append] at stamp
    obtain ⟨both,tail⟩ := List.append_inj stamp (by simp only [List.length_append,List.length_map,side])
    obtain ⟨l,h⟩ := List.append_inj both (by simp only [List.length_map,side])
    exact ⟨fun b => by cases b; exact l; exact h,tail⟩
  exact ⟨fun b j => (head j).1 b,count,fun j => (parts j).2,fun j => (head j).2⟩

theorem Reel.op {g : Gate S A} (h : Reel x y (.op g p) r k) : Reel x y p (g.step r) k := by
  cases eq : g.vector <;>
    simpa [Reel,Tight,visits,run,Execution.prepend,Gate.event,eq,fetched,space,traffic] using h

theorem Reel.fuse {g : Compound S A} (h : Reel x y (.fuse g p) r k) : Reel x y p (g.step r) k := by
  simpa [Reel,Tight,visits,run,Execution.prepend,Compound.event,fetched,space,traffic] using h

theorem Reel.test {u v : Nat} {pick : S → S → B} {next : B → Code n c V S A B}
    (h : Reel x y (.test u v pick next) r k) : Reel x y (next (pick (r u) (r v))) r k := by
  simpa [Reel,Tight,visits,run,Execution.prepend,fetched,space,traffic] using h

end Accelerando.AArch64.Anvil
