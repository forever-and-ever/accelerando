import Accelerando.Bounds.Store
import Accelerando.Core.Demand

namespace Accelerando
variable {K V P I : Type}

/-- A patch need not name an instruction. Different stores in a
    helper may share one. Exemptions depend on the final value. -/
structure Paint (K V P : Type) where
  reaches : P → K → Prop
  exempt : K → V → Prop
  price : P → Nat

namespace Paint
variable {p : Paint K V P} {x y z : K → V} {xs ys : List P}

def Covers (p : Paint K V P) (x y : K → V) (xs : List P) :=
  ∀ a, x a ≠ y a → ¬p.exempt a (y a) → ∃ j ∈ xs, p.reaches j a

theorem Covers.join (u : p.Covers x y xs) (v : p.Covers y z ys) :
    p.Covers x z (xs++ys) := by
  intro a diff cost
  by_cases final : y a = z a
  · rw [← final] at diff cost
    obtain ⟨j,h,r⟩ := u a diff cost
    exact ⟨j,List.mem_append_left _ h,r⟩
  obtain ⟨j,h,r⟩ := v a final cost
  exact ⟨j,List.mem_append_right _ h,r⟩

/-- A dual certificate: each row collects its value, each column
    fits one patch. The same key can have many possible payers. -/
structure Packing (p : Paint K V P) (addr : I → K) (keys : List I)
    (value : I → Nat) (levy : I → P → Nat) : Prop where
  onHit : ∀ i ∈ keys, ∀ j, p.reaches j (addr i) → value i ≤ levy i j
  fits : ∀ j, demand (fun i => levy i j) keys ≤ p.price j

theorem Packing.cut {addr : I → K} {keys : List I} {value : I → Nat} {levy : I → P → Nat}
    (packing : p.Packing addr keys value levy) (cover : p.Covers x y xs)
    (due : ∀ i ∈ keys, x (addr i) ≠ y (addr i) ∧ ¬p.exempt (addr i) (y (addr i))) :
    demand value keys ≤ demand p.price xs := by
  have row (i) (mem : i ∈ keys) : value i ≤ demand (levy i) xs := by
    obtain ⟨j,m,h⟩ := cover _ (due i mem).1 (due i mem).2
    have lo := packing.onHit i mem _ h
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp m
    simp only [demand,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have bound := demand_mono row
  rw [demand_swap] at bound
  exact Nat.le_trans bound (demand_mono (fun j _ => packing.fits j))

end Paint

namespace Store
variable {S E : Type} [DecidableEq K] {m : Machine S K V E}
    {s t : S} {x y : K → V} {events : List E} {p : Paint K V P}

theorem Machine.Returns.receipt (run : m.Returns s x t y events) (charge : E → Nat)
    (paid : ∀ state e reads edits, m.permit state e reads edits → ∀ initial,
      ∃ ps, p.Covers initial (overlay initial edits) ps ∧ demand p.price ps ≤ charge e) :
    ∃ ps, p.Covers x y ps ∧ demand p.price ps ≤ demand charge events := by
  induction run with
  | stop => exact ⟨[],fun _ h => (h rfl).elim,Nat.le_refl _⟩
  | @issue _ x _ _ _ _ _ _ _ _ _ _ allowed _ ih =>
    obtain ⟨b,v,d⟩ := ih
    obtain ⟨a,u,c⟩ := paid _ _ _ _ allowed x
    exact ⟨a++b,u.join v,by rw [demand_append]; exact Nat.add_le_add c d⟩

end Store
end Accelerando
