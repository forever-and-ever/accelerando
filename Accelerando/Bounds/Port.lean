import Accelerando.Bounds.Store

namespace Accelerando.Store

/-- A machine interface is a change of representation, not a correctness
    oracle. Its projection sees the events, not the program's answer. -/
structure Port (I T S K V E : Type) where
  machine : Machine S K V E
  enter : I → S
  load : I → K → V
  leave : S → (K → V) → I
  trace : List E → T

namespace Port

variable {I T S K V E : Type} [DecidableEq K] (p : Port I T S K V E)

/-- Pass through caller state omitted from the machine representation.
    The exit observation still has to be independent of unread cells. -/
def framed (restore : I → I → I) : Behavior I T where
  returns s t tr := ∃ u y es, p.machine.Returns (p.enter s) (p.load s) u y es ∧
    t = restore s (p.leave u y) ∧ tr = p.trace es
  fails s := ¬p.machine.Must (p.enter s) (p.load s)

def behavior := p.framed (fun _ t => t)

theorem total {s : I} (h : p.machine.Must (p.enter s) (p.load s)) :
    p.behavior.Total s := by
  obtain ⟨⟨u,y⟩,es,ran⟩ := h.total.2
  exact ⟨fun bad => bad h,_,_,u,y,es,ran,rfl,rfl⟩

/-- Project a machine's paid observations to keys of an experiment.
    It suffices to determine each covered cell, not the whole store. -/
theorem covered {X A J W Q : Type} {c : Contract I} {a : X → A}
    (e : Experiment c a) (o : X → J → W) (h : X)
    {read write : E → Nat} {budget : T → Nat}
    (restore : I → I → I)
    {covers : Q → K → Prop} (paid : p.machine.Funds covers read write)
    (cost : ∀ es, demand read es ≤ budget (p.trace es))
    (context : ∀ z, p.enter (e.start z) = p.enter (e.start h))
    (key : Q → J)
    (cell : ∀ z q, o h (key q) = o z (key q) →
      ∀ k, covers q k → p.load (e.start h) k = p.load (e.start z) k)
    (exit : ∀ z u edits,
      e.extract (restore (e.start h) (p.leave u (overlay (p.load (e.start h)) edits))) =
      e.extract (restore (e.start z) (p.leave u (overlay (p.load (e.start z)) edits)))) :
    e.Replay o h budget (p.framed restore) := by
  rintro _ _ ⟨u,y,es,run,rfl,rfl⟩
  obtain ⟨seen,edits,rd,_,rfl,again⟩ := run.covered paid
  refine ⟨seen.map key, ?_, ?_⟩
  · rw [List.length_map]; exact Nat.le_trans rd (cost es)
  intro z same
  refine ⟨_,_,⟨u,overlay (p.load (e.start z)) edits,es,?_,rfl,rfl⟩,exit z u edits⟩
  rw [context]
  exact again _ fun k hk => cell z k (same _ (List.mem_map_of_mem hk))

/-- A local charge law and one key per cell suffice. In particular this
    theorem does not assume a lower bound, or even a correct program. -/
theorem replay {X A J W : Type} {c : Contract I} {a : X → A}
    (e : Experiment c a) (o : X → J → W) (h : X)
    {read write : E → Nat} {budget : T → Nat}
    (paid : p.machine.Pays read write)
    (cost : ∀ es, demand read es ≤ budget (p.trace es))
    (context : ∀ z, p.enter (e.start z) = p.enter (e.start h))
    (key : K → J)
    (cell : ∀ z k, o h (key k) = o z (key k) → p.load (e.start h) k = p.load (e.start z) k)
    (exit : ∀ z u edits, e.extract (p.leave u (overlay (p.load (e.start h)) edits)) =
      e.extract (p.leave u (overlay (p.load (e.start z)) edits))) :
    e.Replay o h budget p.behavior := by
  apply p.covered e o h (fun _ t => t) paid.singleton cost context key _ exit
  rintro z k eq _ rfl
  exact cell z k eq

end Port

/-- The identity port exposes a machine directly, without a calling convention. -/
theorem Machine.replay {S K V E X A J W : Type} [DecidableEq K]
    {c : Contract (S × (K → V))} {a : X → A} {m : Machine S K V E}
    (e : Experiment c a) (o : X → J → W) (h : X)
    {read write : E → Nat} (paid : m.Pays read write)
    (context : ∀ z, (e.start z).1 = (e.start h).1)
    (key : K → J)
    (cell : ∀ z k, o h (key k) = o z (key k) → (e.start h).2 k = (e.start z).2 k)
    (exit : ∀ z u edits,
      e.extract (u,overlay (e.start h).2 edits) = e.extract (u,overlay (e.start z).2 edits)) :
    e.Replay o h (demand read) m.behavior := by
  let p : Port (S × (K → V)) (List E) S K V E := ⟨m,Prod.fst,Prod.snd,Prod.mk,id⟩
  intro t tr ran
  obtain ⟨ks,le,again⟩ := p.replay e o h (budget := demand read) paid
    (fun _ => Nat.le_refl _) context key cell exit t tr ⟨t.1,t.2,tr,ran,rfl,rfl⟩
  refine ⟨ks,le,?_⟩
  intro y same
  obtain ⟨_,_,⟨u,w,es,run,rfl,rfl⟩,out⟩ := again y same
  exact ⟨(u,w),_,run,out⟩

end Accelerando.Store
