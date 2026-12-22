import Accelerando.Bounds.Fresh
import Accelerando.Bounds.Port

namespace Accelerando.Store
variable {S K V E I T : Type} [DecidableEq K]

/-- Liveness at the entry of a trace. A coarse label keeps the union
    of the live-ins of its possible footprints. -/
inductive Machine.Exposes (m : Machine S K V E) (k : K) : List E → Prop where
  | now {s e ks edits tr} : m.permit s e ks edits → k ∈ ks → Exposes m k (e::tr)
  | later {s e ks edits tr} : m.permit s e ks edits → k ∉ edits.map Prod.fst →
      Exposes m k tr → Exposes m k (e::tr)

theorem Machine.Returns.simulate {m : Machine S K V E} {s t : S} {x y : K → V} {es : List E}
    (run : m.Returns s x t y es) :
    ∃ edits, y = overlay x edits ∧ ∀ z, (∀ k, m.Exposes k es → x k = z k) →
      m.Returns s z t (overlay z edits) es := by
  induction run with
  | stop h => exact ⟨[],rfl,fun _ _ => .stop h⟩
  | @issue s x e ks f edits u t y tr chosen answer allowed _ ih =>
    obtain ⟨rest,rfl,again⟩ := ih
    refine ⟨edits ++ rest,by simp [overlay],?_⟩
    intro z eq
    have replies : ks.map z = ks.map x :=
      List.map_congr_left fun k mem => (eq _ (.now allowed mem)).symm
    rw [show overlay z (edits ++ rest) = overlay (overlay z edits) rest from List.foldl_append]
    refine .issue chosen (by rw [replies]; exact answer) allowed (again _ ?_)
    intro k live
    exact agree edits fun untouched => eq k (.later allowed untouched live)

variable {A X : Type} {c : Contract I} {a : X → A} {p : Port I T S K V E}
  {restore : I → I → I}

/-- No size, trace or store budget. Only the initial live-ins can
    influence the exposed result, including across spilt temporaries. -/
theorem Port.determine (e : Experiment c a) (ok : Implements (p.framed restore) c)
    {x : X} {t y es} (run : p.machine.Returns (p.enter (e.start x)) (p.load (e.start x)) t y es)
    (z : X) (context : p.enter (e.start z) = p.enter (e.start x))
    (agree : ∀ k, p.machine.Exposes k es → p.load (e.start x) k = p.load (e.start z) k)
    (exit : ∀ edits,
      e.extract (restore (e.start x) (p.leave t (overlay (p.load (e.start x)) edits))) =
      e.extract (restore (e.start z) (p.leave t (overlay (p.load (e.start z)) edits)))) :
    a x = a z := by
  obtain ⟨edits,rfl,sim⟩ := run.simulate
  have first := e.result x _ (ok.result (e.legal x)
    (show (p.framed restore).returns _ _ (p.trace es) from ⟨_,_,_,run,rfl,rfl⟩))
  have next := sim _ agree
  rw [← context] at next
  have last := e.result z _ (ok.result (e.legal z)
    (show (p.framed restore).returns _ _ (p.trace es) from ⟨_,_,_,next,rfl,rfl⟩))
  exact first.symm.trans ((exit edits).trans last)

open Joint

variable {J W : Type} {n : Nat} {need : Nat × J → Prop}
    {read : Nat → X → J → W} {answer : Nat → X → A}
    (e : Experiment c (fun z : Nat → X => fun i : Fin n => answer i (z i)))
    (ok : Implements (p.framed restore) c)
    {x : Nat → X} {t y es}
    (run : p.machine.Returns (p.enter (e.start x)) (p.load (e.start x)) t y es)
    (context : ∀ z, p.enter (e.start z) = p.enter (e.start x))
    (source : ∀ k, p.machine.Exposes k es →
      (∀ z, p.load (e.start x) k = p.load (e.start z) k) ∨
      ∃ i j, need (i,j) ∧ ∀ z, read i (x i) j = read i (z i) j →
        p.load (e.start x) k = p.load (e.start z) k)
    (exit : ∀ z edits,
      e.extract (restore (e.start x) (p.leave t (overlay (p.load (e.start x)) edits))) =
      e.extract (restore (e.start z) (p.leave t (overlay (p.load (e.start z)) edits))))

include ok run context source exit

/-- Charge exposed input cells locally. No constraint on issue order,
    spill traffic or how the machine interleaves its calls. The same
    transcript can be priced by any service law on the paid keys. -/
theorem Port.replays : Pool.Replays read answer x n need := by
  intro z same i hi
  refine congrFun (determine e ok run z (context z) ?_ (exit z)) (⟨i,hi⟩ : Fin n)
  intro k live
  rcases source k live with fixed|⟨a,j,h,known⟩
  · exact fixed z
  exact known z (same (a,j) h)

theorem Port.rival {pool : Pool} {r : Nat → Nat} {d : Nat} {fills}
    (budget : pool.Ledger r n d need fills) : pool.Rival r read answer x n d :=
  ⟨need,fills,budget,replays e ok run context source exit⟩

end Accelerando.Store
