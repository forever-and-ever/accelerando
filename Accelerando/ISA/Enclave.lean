import Accelerando.ISA.Entrance

namespace Accelerando.ISA.Cursor

variable {I S E : Type} {c : Cursor I S} {observe : S → I → E}
  {old image : List I} {pc j : Nat} {s t : S} {a : List E} {xs : List I}

/-- Patching arbitrary code outside a closed region of instruction
    addresses cannot change a run that starts inside. -/
structure Enclave (c : Cursor I S) (old image : List I) (keep : Nat → Bool) : Prop where
  preserve : ∀ pc i, keep pc → old[pc]? = some i → image[pc]? = some i
  closed : ∀ pc i, keep pc → old[pc]? = some i → i ≠ c.ret → ∀ s, keep (c.next s pc i)

variable {keep : Nat → Bool}

theorem Enclave.path (safe : Enclave c old image keep) (path : c.Path old pc s xs j t)
    (inside : keep pc) : c.Path image pc s xs j t ∧ keep j := by
  induction path with
  | nil => exact ⟨.nil ..,inside⟩
  | cons fetch live ok _ ih =>
    obtain ⟨leg,last⟩ := ih (safe.closed _ _ inside fetch live _)
    exact ⟨.cons (safe.preserve _ _ inside fetch) live ok leg,last⟩

theorem Enclave.run (safe : Enclave c old image keep) (start : keep pc)
    (run : c.From observe old pc s a t) : c.From observe image pc s a t := by
  obtain ⟨xs,j,go,last,log⟩ := run
  obtain ⟨leg,inside⟩ := safe.path go start
  exact ⟨xs,j,leg,safe.preserve _ _ inside last,log⟩

/-- Open fragments can instead justify each instruction by the log,
    even if an untraversed alternative would escape the region. -/
theorem Track.unaffected (path : c.Track observe old pc s a j t)
    (protect : ∀ (p : Nat) u i, observe u i ∈ a → old[p]? = some i → image[p]? = some i) :
    c.Track observe image pc s a j t := by
  obtain ⟨xs,p,rfl⟩ := path
  refine ⟨xs,?_,rfl⟩
  induction p with
  | nil => exact .nil ..
  | cons fetch live ok _ ih =>
    exact .cons (protect _ _ _ List.mem_cons_self fetch) live ok
      (ih fun p u i mem => protect p u i (List.mem_cons_of_mem _ mem))

theorem Enclave.reverse (h : Enclave c old image keep) (le : image.length ≤ old.length) :
    Enclave c image old keep := by
  have matchAt (pc : Nat) (i : I) (inBox : keep pc) (found : image[pc]? = some i) :
      old[pc]? = some i := by
    have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose le
    have hit : old[pc]? = some old[pc] := List.getElem?_eq_getElem lt
    exact hit.trans ((h.preserve _ _ inBox hit).symm.trans found)
  exact ⟨matchAt,fun p i ok seen => h.closed p i ok (matchAt p i ok seen)⟩

theorem Enclave.equal (h : Enclave c old image keep) (le : image.length ≤ old.length)
    (inBox : keep pc) :
    c.From observe old pc s a t ↔ c.From observe image pc s a t :=
  ⟨h.run inBox,(h.reverse le).run inBox⟩

end Accelerando.ISA.Cursor
