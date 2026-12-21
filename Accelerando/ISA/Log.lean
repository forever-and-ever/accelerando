import Accelerando.ISA.Cursor

namespace Accelerando.ISA.Cursor
variable {I S E : Type} {c : Cursor I S}
  {observe : S → I → E} {image xs ys : List I} {pc j k : Nat}
  {s t u : S} {a b : List E}

def log (step : S → I → S) (observe : S → I → E) (s : S) : List I → List E
  | [] => []
  | i::rest => observe s i :: log step observe (step s i) rest

theorem log_append (step : S → I → S) :
    log step observe s (xs ++ ys) =
      log step observe s xs ++ log step observe (xs.foldl step s) ys := by
  induction xs generalizing s <;> simp_all [log]

theorem Path.result (h : c.Path image pc s xs k t) : xs.foldl c.step s = t := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

/-- Log what each instruction sees before its own effects. -/
def Track (c : Cursor I S) (observe : S → I → E) (image : List I)
    (pc : Nat) (s : S) (a : List E) (k : Nat) (t : S) :=
  ∃ ops, c.Path image pc s ops k t ∧ log c.step observe s ops = a

theorem Track.link (x : c.Track observe image pc s a j t)
    (y : c.Track observe image j t b k u) :
    c.Track observe image pc s (a++b) k u := by
  obtain ⟨xs,p,rfl⟩ := x
  obtain ⟨ys,q,rfl⟩ := y
  exact ⟨_,p.thenDo q,by rw [log_append,p.result]⟩

theorem Track.one {i : I} (fetch : image[pc]? = some i) (live : i ≠ c.ret)
    (valid : c.permits s i) :
    c.Track observe image pc s [observe s i] (c.next s pc i) (c.step s i) :=
  ⟨_,Path.one fetch live valid,rfl⟩

theorem Path.track (h : c.Path image pc s xs j t) :
    c.Track observe image pc s (log c.step observe s xs) j t := ⟨_,h,rfl⟩

def Observed (c : Cursor I S) (observe : S → I → E) (image : List I) (s : S)
    (a : List E) (t : S) :=
  ∃ ops, c.Runs image s ops t ∧ log c.step observe s ops = a

theorem Track.finish (h : c.Track observe image 0 s a j t)
    (stop : image[j]? = some c.ret) :
    c.Observed observe image s (a ++ [observe t c.ret]) t := by
  obtain ⟨xs,h,rfl⟩ := h
  exact ⟨xs++[c.ret],⟨xs,j,h,stop,rfl⟩,by rw [log_append,h.result]; rfl⟩

theorem Observed.unique (x : c.Observed observe image s a t)
    (y : c.Observed observe image s b u) : a = b ∧ t = u := by
  obtain ⟨_,p,rfl⟩ := x
  obtain ⟨_,q,rfl⟩ := y
  obtain ⟨rfl,rfl⟩ := p.unique q
  exact ⟨rfl,rfl⟩

end Accelerando.ISA.Cursor
