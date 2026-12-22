import Accelerando.Results.Dense.Stream

namespace Accelerando.Dense
open AArch64.Block Mask Joint V3.Weave

theorem small {n : Nat} (hi : n < 65536) : 512*n ≤ 2^26 := by omega

/-- The input experiment is required on all contents, including the
    one that forces both operands. The trace vocabulary stays open. -/
def projects {I : Type} (f : Op) {n : Nat} (hi : n < 65536) (q : Behavior Entry (Stream I)) :=
  (∀ t, q.Run (contract (512*n) f) t → t.Well) ∧
  ∀ x, (trial (small hi) f).Contacts id x Stream.frame Stream.width q

abbrev admits {I : Type} (f : Logic) {n : Nat} (hi : n < 65536) := projects (I := I) (eval f) hi

def touched : Id → List Key
  | (p,.beat .left i) => (List.range 16).map fun j => (false,512*p + 16*i + j)
  | (p,.beat .right i) => (List.range 16).map fun j => (true,512*p + 16*i + j)
  | _ => []

theorem read_width (φ : Phase) (n : Nat) (key : Id) :
    (touched key).length ≤ (stream φ n).width key := by
  obtain ⟨_,v⟩ := key
  cases v with
  | beat k _ => cases k <;> exact Nat.le_refl _
  | _ => exact Nat.zero_le _

/-- Addresses are fixed on the contact experiment. A wrapper can
    retain the proof by transporting each byte to a paying name. -/
theorem cover {I : Type} {f : Op} {n : Nat} {hi : n < 65536} {q : Behavior Entry (Stream I)}
    (ok : Implements q (contract (512*n) f))
    (well : ∀ t, q.Run (contract (512*n) f) t → t.Well)
    (tr : Stream I) (constant : ∀ x t r, q.returns ((trial (small hi) f).start x) t r → r = tr)
    (seen : I → List Key) (width : ∀ i ∈ tr.order, (seen i).length ≤ tr.width i)
    (reach : ∀ b j, j < 512*n → ∃ i ∈ tr.order, (b,j) ∈ seen i) :
    projects f hi q := by
  refine ⟨well,?_⟩
  intro x t r ran
  obtain rfl := constant x t r ran
  let e := trial (small hi) f
  refine ⟨seen,width,?_⟩
  intro y same
  obtain ⟨u,r,other⟩ := (ok.total _ (e.legal y)).2
  obtain rfl := constant y u r other
  refine ⟨_,other,?_⟩
  rw [e.result x _ (ok.result (e.legal x) ran),e.result y _ (ok.result (e.legal y) other)]
  have agree (b) (j : Fin (512*n)) : x (b,j.val) = y (b,j.val) := by
    obtain ⟨i,mem,yes⟩ := reach b _ j.isLt
    exact same i mem _ yes
  funext j
  rw [answer,atByte,agree false j,agree true j]
  rfl

theorem reach {seq : Strip.Order} (h : seq.Perm sweep) (φ : Phase) (n : Nat)
    (b : Bool) (j : Nat) (lt : j < 512*n) :
    ∃ i ∈ (stream φ n seq).order, (b,j) ∈ touched i := by
  refine ⟨(j/512,.beat (if b then .right else .left) (j%512/16)),?_,?_⟩
  · rw [(Strip.perm h _ _).mem_iff,occurrence,live]
    omega
  cases b <;> simp [touched] <;> exact ⟨j%16,by omega,by omega⟩

theorem admission {f : Logic} {n : Nat} {d : AArch64.Panel.Deck} {code : List Nat}
    (matchCode : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536) :
    admits f hi (routine record code) := by
  refine cover (I := Id) (f := eval f) (n := n) (hi := hi) (q := routine record code)
    (correct record matchCode lo hi) ?_ (record baseCase n d) ?_ touched
    (fun i _ => read_width (phase baseCase) n i) (reach matchCode.2.1 (phase baseCase) n)
  · rintro tr ⟨s,t,pre,h⟩
    obtain rfl := emitted record matchCode lo hi pre.2 h
    exact Strip.formed matchCode.2.1 _ _
  intro x t tr ran
  let e := trial (small hi) (eval f)
  exact emitted record (s := e.start x) matchCode lo hi (e.legal x).2 ran

/-- The hard trace need not be the longest in any syntactic metric.
    It alone excludes every smaller interval. -/
theorem bottleneck {I : Type} [DecidableEq I] {f : Op} (pivot : Pivot f) {n : Nat} {hi : n < 65536} {q : Behavior Entry (Stream I)}
    (project : projects f hi q) (ok : Implements q (contract (512*n) f)) :
    ∃ t, q.Run (contract (512*n) f) t ∧
      ∀ plan, Legal supply .single ((model I).lower t) plan →
        64*n ≤ demand (meter .load) plan := by
  obtain ⟨t,h,all⟩ := (project.2 pivot.input).force (Mask.unique _)
    (pivot.essential _) 16 .load read supply ok
  refine ⟨_,h,?_⟩
  intro plan legal
  have cost := all plan legal
  rw [Mask.length] at cost
  omega

theorem lower {I : Type} [DecidableEq I] {f : Op} (pivot : Pivot f) {n : Nat} {hi : n < 65536} {q : Behavior Entry (Stream I)}
    (project : projects f hi q) (ok : Implements q (contract (512*n) f)) :
    ∃ t, q.Run (contract (512*n) f) t ∧
      ∀ p tr, Repeats supply ((model I).lower t) p tr → 64*n*tr.length ≤ p*3 := by
  obtain ⟨t,ran,heavy⟩ := bottleneck pivot project ok
  refine ⟨_,ran,?_⟩
  intro p tr h
  rw [Nat.mul_comm]
  exact h.capacity .load 3 (64*n) (fun _ => Nat.le_refl _) fun a ha => heavy _ (h.copies _ ha)

end Accelerando.Dense
