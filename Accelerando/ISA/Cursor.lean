import Std

namespace Accelerando.ISA

/-- Instruction addresses are relative word indices. The return word
    is fetched and charged; the platform supplies its final effect. -/
structure Cursor (I S : Type) where
  ret : I
  next : S → Nat → I → Nat
  permits : S → I → Prop
  step : S → I → S

namespace Cursor
variable {I S : Type} (c : Cursor I S)

def Safe (s : S) : List I → Prop
  | [] => True
  | i::is => c.permits s i ∧ Safe (c.step s i) is

inductive Path (image : List I) :
    Nat → S → List I → Nat → S → Prop where
  | nil (pc s) : Path image pc s [] pc s
  | cons {pc s i is last t} (atPc : image[pc]? = some i) (live : i ≠ c.ret)
      (valid : c.permits s i)
      (tail : Path image (c.next s pc i) (c.step s i) is last t) :
      Path image pc s (i::is) last t

def Runs (image : List I) (s : S) (trace : List I) (t : S) :=
  ∃ path last, c.Path image 0 s path last t ∧
    image[last]? = some c.ret ∧ trace = path ++ [c.ret]

variable {c} {pc j k : Nat} {s t u : S} {image path front back : List I}

theorem Path.fetched (a : c.Path image pc s front j t) : front ⊆ image := by
  induction a with
  | nil => simp
  | cons atPc _ _ _ ih =>
    exact List.cons_subset.mpr ⟨List.mem_iff_getElem?.mpr ⟨_,atPc⟩,ih⟩

theorem Runs.fetched (a : c.Runs image s front t) : front ⊆ image := by
  obtain ⟨_,_,p,last,rfl⟩ := a
  exact List.append_subset.mpr ⟨p.fetched,List.cons_subset.mpr
    ⟨List.mem_iff_getElem?.mpr ⟨_,last⟩,by simp⟩⟩

theorem Path.thenDo (a : c.Path image pc s front j t) (b : c.Path image j t back k u) :
    c.Path image pc s (front ++ back) k u := by
  induction a with
  | nil => exact b
  | cons atPc live valid _ ih => exact .cons atPc live valid (ih b)

theorem Path.one {i : I} (fetch : image[pc]? = some i)
    (live : i ≠ c.ret) (valid : c.permits s i) :
    c.Path image pc s [i] (c.next s pc i) (c.step s i) :=
  .cons fetch live valid (.nil ..)

private theorem Path.unique (a : c.Path image pc s front j t)
    (b : c.Path image pc s back k u)
    (first : image[j]? = some c.ret) (second : image[k]? = some c.ret) :
    front = back ∧ t = u := by
  induction a generalizing back with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons fetch live => exact absurd (Option.some.inj (fetch.symm.trans first)) live
  | cons fetch live valid tail ih =>
    cases b with
    | nil => exact absurd (Option.some.inj (fetch.symm.trans second)) live
    | cons fetch' _ _ rest =>
      cases Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl,rfl⟩ := ih rest first
      exact ⟨rfl,rfl⟩

theorem Runs.unique (a : c.Runs image s front t) (b : c.Runs image s back u) :
    front = back ∧ t = u := by
  obtain ⟨_,_,x,r,rfl⟩ := a
  obtain ⟨_,_,y,w,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := x.unique y r w
  exact ⟨rfl,rfl⟩

theorem Path.frame {α : Type} (view : S → α)
    (h : c.Path image pc s path j t)
    (fixed : ∀ i ∈ image, ∀ a, view (c.step a i) = view a) :
    view t = view s := by
  induction h with
  | nil => rfl
  | cons atPc _ _ _ ih => exact ih.trans (fixed _ (List.mem_iff_getElem?.mpr ⟨_,atPc⟩) _)

theorem Path.advance {i : I} (h : c.Path image pc s front j t)
    (fetch : image[j]? = some i) (live : i ≠ c.ret) (valid : c.permits t i) :
    c.Path image pc s (front ++ [i]) (c.next t j i) (c.step t i) :=
  h.thenDo (one fetch live valid)

def Linear (straight : I → Bool) (image : List I) (pc : Nat) (path : List I) :=
  path.all straight ∧ (image.drop pc).take path.length = path

variable {straight : I → Bool}

instance [DecidableEq I] : Decidable (Linear straight image pc path) := by
  unfold Linear; infer_instance

theorem Linear.run (regular : ∀ i, straight i → ∀ s pc, i ≠ c.ret ∧ c.next s pc i = pc+1)
    (line : Linear straight image pc path) (safe : c.Safe s path) :
    c.Path image pc s path (pc+path.length) (path.foldl c.step s) := by
  induction path generalizing pc s with
  | nil => exact .nil ..
  | cons i path ih =>
    obtain ⟨linear,fetch⟩ := line
    rw [List.all_cons,Bool.and_eq_true_iff] at linear
    have yes := regular i linear.1 s pc
    have ⟨here,after⟩ : image[pc]? = some i ∧ Linear straight image (pc+1) path := by
      rw [← List.head?_drop]
      refine ⟨?_,linear.2,?_⟩
      · cases e : image.drop pc <;> simp [e] at fetch ⊢
        exact fetch.1
      rw [← List.tail_drop]
      cases e : image.drop pc <;> simp [e] at fetch ⊢
      exact fetch.2
    apply Path.cons here yes.1 safe.1
    rw [yes.2,List.length_cons,show pc+(path.length+1)=pc+1+path.length by omega]
    exact ih after safe.2

/-- A compositional safety and effect summary for a linear block. -/
def Block (c : Cursor I S) (ops : List I) (start stop : S → Prop) :=
  ∀ s, start s → c.Safe s ops ∧ stop (ops.foldl c.step s)

variable {a b d : S → Prop}

theorem Safe.append (h : c.Safe s front) (t : c.Safe (front.foldl c.step s) back) :
    c.Safe s (front++back) := by
  induction front generalizing s with
  | nil => exact t
  | cons i xs ih => exact ⟨h.1,ih h.2 t⟩

theorem Block.thenDo (left : c.Block front a b) (right : c.Block back b d) :
    c.Block (front++back) a d := by
  intro s atS
  obtain ⟨u,w⟩ := left _ atS
  obtain ⟨v,t⟩ := right _ w
  exact ⟨u.append v,by rwa [List.foldl_append]⟩

theorem Block.fetched (h : c.Block path a b) (start : a s)
    (regular : ∀ i, straight i → ∀ state j, i ≠ c.ret ∧ c.next state j i = j+1)
    (line : Linear straight image pc path) :
    ∃ t, c.Path image pc s path (pc+path.length) t ∧ b t :=
  ⟨_,Linear.run regular line (h s start).1,(h s start).2⟩

end Cursor
end Accelerando.ISA
