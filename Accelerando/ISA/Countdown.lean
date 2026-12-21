import Accelerando.ISA.Cursor

namespace Accelerando.ISA.Cursor
variable {I S : Type} {c : Cursor I S} {straight : I → Bool}

private theorem replay {s : S} {pc exit : Nat} {img body : List I}
    (inv : Nat → S → Prop)
    (once : ∀ j a, inv (j+1) a →
      ∃ z, c.Path img pc a body (if j = 0 then exit else pc) z ∧ inv j z)
    {t : Nat} (trips : 0 < t) (start : inv t s) :
    ∃ z, c.Path img pc s (List.replicate t body).flatten exit z ∧ inv 0 z := by
  induction t generalizing s with
  | zero => contradiction
  | succ j ih =>
    obtain ⟨a,first,ok⟩ := once _ _ start
    rw [List.replicate_succ,List.flatten_cons]
    by_cases last : j = 0
    · subst j
      exact ⟨a,by simpa using first,ok⟩
    rw [if_neg last] at first
    obtain ⟨z,rest,valid⟩ := ih (Nat.pos_of_ne_zero last) ok
    exact ⟨z,first.thenDo rest,valid⟩

/-- One shared proof of all fetches, exact trip count and return.
    The invariant counts down logical iterations. It need not be
    represented by a register or even visible to the machine. -/
theorem countdown (regular : ∀ i, straight i → ∀ a pc, i ≠ c.ret ∧ c.next a pc i = pc+1)
    {front body : List I} {test jump : I} {t : Nat} {s : S}
    (fixed : front.all straight) (row : body.all straight)
    (control : straight test) (live : jump ≠ c.ret) (trips : 0 < t)
    (inv : Nat → S → Prop)
    (start : c.Safe s front ∧ inv t (front.foldl c.step s))
    (once : ∀ j a, inv (j+1) a →
      let b := body.foldl c.step a
      let d := c.step b test
      c.Safe a body ∧ c.permits b test ∧ c.permits d jump ∧
      inv j (c.step d jump) ∧
      c.next d (front.length+body.length+1) jump =
        if j = 0 then front.length+body.length+2 else front.length) :
    ∃ z, c.Runs (front ++ (body++[test,jump]) ++ [c.ret]) s
      (front ++ (List.replicate t (body++[test,jump])).flatten ++ [c.ret]) z ∧ inv 0 z := by
  let img := front ++ (body++[test,jump]) ++ [c.ret]
  let pc := front.length + body.length
  have atTest : img[pc]? = some test ∧ img[pc+1]? = some jump ∧ img[pc+2]? = some c.ret := by
    have e : img = (front++body)++[test,jump,c.ret] := by simp [img]
    rw [e,show pc = (front++body).length from (List.length_append).symm]
    simp only [List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_add_right ..),Nat.sub_self,Nat.add_sub_cancel_left]
    exact ⟨rfl,rfl,rfl⟩
  have introRow : Linear straight img 0 front :=
    ⟨fixed,by rw [show img = front ++ (body++[test,jump]) ++ [c.ret] from rfl,
      List.append_assoc,List.drop_zero,List.take_left]⟩
  have main : Linear straight img front.length body := by
    refine ⟨row,?_⟩
    rw [show img = front ++ (body++[test,jump]) ++ [c.ret] from rfl,
      List.append_assoc,List.drop_left,List.append_assoc,List.take_left]
  have enter := introRow.run regular start.1
  rw [Nat.zero_add] at enter
  have lap (j : Nat) (a : S) (ok : inv (j+1) a) :
      ∃ d, c.Path img front.length a (body++[test,jump]) (if j = 0 then pc+2 else front.length) d ∧
        inv j d := by
    obtain ⟨safe,u,v,done,branch⟩ := once j a ok
    have turn := (main.run regular safe).advance atTest.1 (regular test control a pc).1 u
    rw [(regular test control _ _).2] at turn
    have past := turn.advance atTest.2.1 live v
    rw [branch,List.append_assoc] at past
    exact ⟨_,past,done⟩
  obtain ⟨z,ran,out⟩ := replay inv lap trips start.2
  exact ⟨_,⟨_,_,enter.thenDo ran,atTest.2.2,rfl⟩,out⟩

end Accelerando.ISA.Cursor
