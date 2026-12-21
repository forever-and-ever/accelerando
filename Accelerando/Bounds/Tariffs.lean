import Accelerando.Bounds.Lease
import Accelerando.Bounds.Opacity

namespace Accelerando.Inventory.Order
variable {K V I U : Type} [DecidableEq K] [DecidableEq V] [DecidableEq I] [DecidableEq U]
  {q : Order K V} {x : State K V} {p : Order I U} {y : State I U}

/-- Recover the price at every slope from the feasible integer budgets. -/
theorem infer (noDearer : ∀ W M, p.Feasible y W M → q.Feasible x W M) (h) :
    q.debt x h ≤ p.debt y h := by
  obtain ⟨z,i,ok,pay,exactFee⟩ := p.tight y h
  have legal : p.Feasible y i.touches.length i.mints.length :=
    ⟨z,i,ok,pay,Nat.le_refl _,Nat.le_refl _⟩
  exact Nat.le_trans ((q.frontier x).mp (noDearer _ _ legal) h) (Nat.le_of_eq exactFee)

/-- Coarsest invariant of the two-resource feasibility problem. -/
theorem indistinguishable :
    (∀ W M, q.Feasible x W M ↔ p.Feasible y W M) ↔
      (q.wrong x).length = (p.wrong y).length ∧
      ∀ h, Bands.width (q.n x) q.labels h = Bands.width (p.n y) p.labels h := by
  rw [← Bands.separates]
  constructor
  · intro same h
    exact Nat.le_antisymm (infer (fun w m => (same w m).mpr) h) (infer (fun w m => (same w m).mp) h)
  intro same W M
  simp only [frontier,debt,same]

variable {b : Nat}

omit [DecidableEq K] in
theorem mass (limit : q.keys.length ≤ b*b) : demand (q.n x) q.labels ≤ b*b := by
  have eq := q.extra_bill x []
  simp only [Bands.due,List.not_mem_nil,if_false] at eq
  have c : (q.claims x).length ≤ (q.wrong x).length := List.filter_sublist.length_le
  have w : (q.wrong x).length ≤ q.keys.length := List.filter_sublist.length_le
  rw [← eq]
  exact Nat.le_trans List.filter_sublist.length_le (Nat.le_trans c (Nat.le_trans w limit))

omit [DecidableEq K] in
noncomputable def insignia (q : Order K V) (x : State K V) (limit : q.keys.length ≤ b*b) :
    Fin (2^(8*b)) :=
  let a := Bands.packet b (q.n x) q.labels
  let ok := Bands.packet.fits (mass (x:=x) limit)
  let code := Census.Code.index (2^(4*b))
  let e : 2^(4*b)*2^(4*b) = 2^(8*b) := by rw [← Nat.pow_add,show 4*b+4*b = 8*b by omega]
  ((code.pair code).rank (⟨a.1,ok.1⟩,⟨a.2,ok.2⟩)).cast e

theorem substitute (u : q.keys.length ≤ b*b) (v : p.keys.length ≤ b*b)
    (same : (q.wrong x).length = (p.wrong y).length) (eq : q.insignia x u = p.insignia y v) :
    ∀ W M, q.Feasible x W M ↔ p.Feasible y W M := by
  have parts : Bands.packet b (q.n x) q.labels = Bands.packet b (p.n y) p.labels := by
    let code := Census.Code.index (2^(4*b))
    have e : 2^(4*b)*2^(4*b) = 2^(8*b) := by rw [← Nat.pow_add,show 4*b+4*b = 8*b by omega]
    have h := congrArg (fun i => (code.pair code).read (Fin.cast e.symm i)) eq
    simp only [insignia,Fin.cast_cast,Fin.cast_refl,id_eq,code,(Census.Code.pair _ _).left] at h
    exact congrArg (fun z => (z.1.val,z.2.val)) h
  have fee := Bands.recover (mass (x:=x) u) (mass (x:=y) v) parts
  simp only [frontier,debt,fee,same,implies_true]

end Accelerando.Inventory.Order
