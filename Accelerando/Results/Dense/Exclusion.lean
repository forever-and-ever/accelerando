import Accelerando.Results.Dense.Stream

namespace Accelerando.Dense
open AArch64.Block Mask Joint V3.Weave

theorem small {n : Nat} (hi : n < 65536) : 512*n ≤ 2^26 := by omega

/-- The input experiment is required on all contents, including the
    one that forces both operands. The trace vocabulary stays open. -/
def projects (f : Op) {n : Nat} (hi : n < 65536) (q : Behavior Entry (Stream Id)) :=
  (∀ t, q.Run (contract (512*n) f) t → t.Well) ∧
  ∀ x, (trial (small hi) f).Contacts id x Stream.frame Stream.width q

abbrev admits (f : Logic) {n : Nat} (hi : n < 65536) := projects (eval f) hi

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

theorem replay {n : Nat} (φ : Phase) {x y : Input}
    (agree : ∀ label ∈ (stream φ n).order, ∀ k ∈ touched label, id x k = id y k)
    (b : Bool) {j : Nat} (lt : j < 512*n) : x (b,j) = y (b,j) := by
  apply agree (j/512,.beat (if b then .right else .left) (j%512/16))
  · rw [occurrence,live]
    omega
  cases b <;> simp [touched] <;> exact ⟨j%16,by omega,by omega⟩

theorem admission {f : Logic} {n : Nat} {d : AArch64.Panel.Deck} {code : List Nat}
    (matchCode : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536) :
    admits f hi (routine record code) := by
  constructor
  · rintro tr ⟨s,t,pre,h⟩
    obtain rfl := emitted record matchCode lo hi pre.2 h
    exact Strip.formed matchCode.2.1 _ _
  intro x t tr ran
  let e := trial (small hi) (eval f)
  obtain rfl := emitted record matchCode lo hi (e.legal x).2 ran
  have regs (z : Input) : (e.start z).regs = baseCase := rfl
  refine ⟨touched,?_,?_⟩
  · exact fun i _ => read_width (phase baseCase) n i
  intro y same
  have ok := correct record matchCode lo hi
  obtain ⟨u,tr,other⟩ := (ok.total _ (e.legal y)).2
  have eq := emitted record matchCode lo hi (e.legal y).2 other
  rw [regs] at eq
  subst tr
  refine ⟨_,other,?_⟩
  rw [e.result x _ (ok.result (e.legal x) ran),e.result y _ (ok.result (e.legal y) other)]
  have agree : ∀ label ∈ (stream (phase baseCase) n).order,
      ∀ k ∈ touched label, id x k = id y k :=
    fun i hi => same i ((Strip.perm matchCode.2.1 _ _).mem_iff.mpr hi)
  funext j
  rw [answer,atByte,replay (phase baseCase) agree false j.isLt,replay (phase baseCase) agree true j.isLt]
  rfl

/-- The hard trace need not be the longest in any syntactic metric.
    It alone excludes every smaller interval. -/
theorem bottleneck {f : Op} (pivot : Pivot f) {n : Nat} {hi : n < 65536} {q : Behavior Entry (Stream Id)}
    (project : projects f hi q) (ok : Implements q (contract (512*n) f)) :
    ∃ t, q.Run (contract (512*n) f) t ∧
      ∀ plan, Legal supply .single ((model Id).lower t) plan →
        64*n ≤ demand (meter .load) plan := by
  obtain ⟨t,h,all⟩ := (project.2 pivot.input).force (Mask.unique _)
    (pivot.essential _) 16 .load read supply ok
  refine ⟨_,h,?_⟩
  intro plan legal
  have cost := all plan legal
  rw [Mask.length] at cost
  omega

theorem lower {f : Op} (pivot : Pivot f) {n : Nat} {hi : n < 65536} {q : Behavior Entry (Stream Id)}
    (project : projects f hi q) (ok : Implements q (contract (512*n) f)) :
    ∃ t, q.Run (contract (512*n) f) t ∧
      ∀ p tr, Repeats supply ((model Id).lower t) p tr → 64*n*tr.length ≤ p*3 := by
  obtain ⟨t,ran,heavy⟩ := bottleneck pivot project ok
  refine ⟨_,ran,?_⟩
  intro p tr h
  rw [Nat.mul_comm]
  exact h.capacity .load 3 (64*n) (fun _ => Nat.le_refl _) fun a ha => heavy _ (h.copies _ ha)

end Accelerando.Dense
