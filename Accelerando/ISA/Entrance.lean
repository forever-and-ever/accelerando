import Accelerando.ISA.Log

namespace Accelerando.ISA.Cursor
variable {I S E : Type} {c : Cursor I S}
  {observe : S → I → E} {image extra xs ys : List I} {pc j k : Nat}
  {s t u : S} {a b : List E}

/-- Several externally callable entries can share one linked image.
    A transfer is not a return and carries no extra link. -/
def From (c : Cursor I S) (observe : S → I → E) (image : List I) (pc : Nat)
    (s : S) (a : List E) (t : S) :=
  ∃ xs j, c.Path image pc s xs j t ∧ image[j]? = some c.ret ∧
    log c.step observe s (xs ++ [c.ret]) = a

theorem Observed.fromZero (ran : c.Observed observe image s a t) :
    c.From observe image 0 s a t := by
  obtain ⟨_,⟨xs,j,h,stop,rfl⟩,rfl⟩ := ran
  exact ⟨xs,j,h,stop,rfl⟩

theorem From.unique (x : c.From observe image pc s a t) (y : c.From observe image pc s b u) :
    a = b ∧ t = u := by
  obtain ⟨_,_,p,i,rfl⟩ := x
  obtain ⟨_,_,q,j,rfl⟩ := y
  obtain ⟨rfl,rfl⟩ := p.unique q i j
  exact ⟨rfl,rfl⟩

theorem Track.returnAt (run : c.Track observe image pc s a j t)
    (stop : image[j]? = some c.ret) :
    c.From observe image pc s (a ++ [observe t c.ret]) t := by
  obtain ⟨xs,h,rfl⟩ := run
  exact ⟨xs,j,h,stop,by rw [log_append,h.result]; rfl⟩

theorem Track.transfer (head : c.Track observe image pc s a j t)
    (tail : c.From observe image j t b u) :
    c.From observe image pc s (a++b) u := by
  obtain ⟨xs,h,rfl⟩ := head
  obtain ⟨ys,k,body,stop,rfl⟩ := tail
  exact ⟨_,k,h.thenDo body,stop,by rw [List.append_assoc,log_append,h.result]⟩

theorem firstFetch {i : I} (hit : image[pc]? = some i) : (image++extra)[pc]? = some i := by
  rw [List.getElem?_append_left,hit]
  exact List.getElem?_eq_some_iff.mp hit |>.choose

/-- Extend an image and widen access rights without relocating the
    running routine. -/
theorem Path.extend {check : S → I → Prop}
    (law : ∀ s i, c.permits s i → check s i)
    (run : c.Path image pc s xs j t) :
    ({c with permits := check} : Cursor I S).Path (image++extra) pc s xs j t := by
  induction run with
  | nil => exact .nil ..
  | cons hit live ok _ ih => exact .cons (firstFetch hit) live (law _ _ ok) ih

theorem Safe.left (run : c.Safe s (xs ++ ys)) : c.Safe s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons _ _ ih => exact ⟨run.1,ih run.2⟩

theorem From.extend (run : c.From observe image pc s a t) (later : List I) :
    c.From observe (image ++ later) pc s a t := by
  obtain ⟨_,j,h,stop,rfl⟩ := run
  exact ⟨_,j,h.extend (check:=c.permits) (fun _ _ ok => ok),firstFetch stop,rfl⟩

end Accelerando.ISA.Cursor
