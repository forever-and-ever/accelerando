import Accelerando.Bounds.Port

namespace Accelerando.Store
variable {S K V E I T : Type} [DecidableEq K]

/-- Verification rule for an implementation of the relaxed machine.
    Prove the permission check at the point where the replies are known. -/
def Machine.Ensures (m : Machine S K V E) (s : S) (x : K → V)
    (post : S → (K → V) → List E → Prop) :=
  m.Must s x ∧ ∀ u y tr, m.Returns s x u y tr → post u y tr

namespace Machine.Ensures
variable {m : Machine S K V E} {s : S} {x : K → V} {post : S → (K → V) → List E → Prop}

theorem mono {q : S → (K → V) → List E → Prop}
    (h : m.Ensures s x post) (le : ∀ u y tr, post u y tr → q u y tr) : m.Ensures s x q :=
  ⟨h.1,fun u y tr ran => le u y tr (h.2 u y tr ran)⟩

theorem stop (choice : ∀ a, m.choose s a ↔ .stop = a)
    (done : post s x []) : m.Ensures s x post := by
  constructor
  · refine .step ⟨_, (choice _).mpr rfl⟩ (by simp [choice]) ?_ ?_ <;> simp [choice]
  intro _ _ _ ran
  cases ran with
  | stop => exact done
  | issue h => cases (choice _).mp h

theorem issue {e : E} {ks : List K} {f : List V → List (K × V) × S}
    (choice : ∀ a, m.choose s a ↔ .issue e ks f = a)
    (legal : m.permit s e ks (f (ks.map x)).1)
    (next : m.Ensures (f (ks.map x)).2 (overlay x (f (ks.map x)).1)
      (fun u y tr => post u y (e::tr))) :
    m.Ensures s x post := by
  constructor
  · refine .step ⟨_, (choice _).mpr rfl⟩ (by simp [choice]) ?_ ?_
    · intro _ _ _ h; cases (choice _).mp h; exact legal
    · intro _ _ _ h; cases (choice _).mp h; exact next.1
  intro _ _ _ ran
  cases ran with
  | stop h => cases (choice _).mp h
  | issue h step _ rest =>
    cases (choice _).mp h
    rw [step] at next
    exact next.2 _ _ _ rest

end Machine.Ensures

theorem Port.implements {p : Port I T S K V E} {c : Contract I}
    (run : ∀ s, c.pre s → p.machine.Ensures (p.enter s) (p.load s)
      (fun u y _ => c.post s (p.leave u y))) : Implements p.behavior c := by
  refine ⟨fun s ok => p.total (run s ok).1,?_⟩
  rintro s _ _ ok ⟨u,y,es,ran,rfl,rfl⟩
  exact (run s ok).2 u y es ran

/-- A total deterministic specification can also be discharged by
    exhibiting a machine, including its complete projected trace. -/
theorem Port.graph {p : Port I T S K V E} {out : I → I} {log : I → T}
    (run : ∀ s, p.machine.Ensures (p.enter s) (p.load s)
      (fun u y es => p.leave u y = out s ∧ p.trace es = log s)) :
    p.behavior = Behavior.graph (fun s t tr => t = out s ∧ tr = log s) := by
  have unique (s t tr) (ran : p.behavior.returns s t tr) : t = out s ∧ tr = log s := by
    obtain ⟨u,y,es,h,rfl,rfl⟩ := ran
    exact (run s).2 u y es h
  unfold behavior framed Behavior.graph
  congr 1
  · funext s t tr
    apply propext
    refine ⟨unique s t tr,?_⟩
    rintro ⟨rfl,rfl⟩
    obtain ⟨u,r,h⟩ := (p.total (run s).1).2
    obtain ⟨rfl,rfl⟩ := unique s u r h
    exact h
  · funext s
    apply propext
    exact iff_of_false (fun bad => bad (run s).1)
      (fun bad => bad ⟨_,_,⟨rfl,rfl⟩,fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩)

/-- Reading a batch of distinct locations after a scatter sees the new
    values. Other locations are unchanged. -/
def scatter {n : Nat} (loc : Fin n → K) (data : Fin n → V) :=
  (List.finRange n).map fun i => (loc i,data i)

theorem scatter_hit {n : Nat} {loc : Fin n → K}
    (inj : ∀ i j, loc i = loc j → i = j) (x : K → V) (data : Fin n → V) (i : Fin n) :
    overlay x (scatter loc data) (loc i) = data i := by
  suffices ∀ l : List (Fin n), i ∈ l →
      overlay x (l.map fun j => (loc j,data j)) (loc i) = data i from
    this _ (List.mem_finRange _)
  intro l
  induction l generalizing x with
  | nil => simp
  | cons j js ih =>
    intro mem
    simp only [List.map_cons,overlay,List.foldl_cons]
    by_cases later : i ∈ js
    · exact ih _ later
    have same := (List.mem_cons.mp mem).resolve_right later
    subst j
    refine (untouched _ _ ?_).trans (if_pos rfl)
    simp only [List.map_map,List.mem_map,Function.comp_apply]
    rintro ⟨k,h,eq⟩
    exact later (inj k i eq ▸ h)

theorem scatter_miss {n : Nat} (x : K → V) {loc : Fin n → K}
    (data : Fin n → V) {k : K} (away : ∀ i, loc i ≠ k) :
    overlay x (scatter loc data) k = x k := by
  apply untouched
  simp [scatter,Function.comp_def,away]

end Accelerando.Store
