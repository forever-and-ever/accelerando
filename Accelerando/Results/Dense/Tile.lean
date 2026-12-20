import Accelerando.ISA.AArch64.Segments
import Accelerando.Results.Dense.Image

namespace Accelerando.Dense.Tiles
open AArch64 AArch64.Block AArch64.Panel

/-- One self-contained pair in five words. Only the displacement
    field of the memory operations and the two opcodes vary. -/
def code (op : Logic) (j : Nat) : List Nat :=
  [0xad400420 + 65536*j,0xad400c42 + 65536*j,
   opcode op + 0x20000,opcode op + 0x30021,0xad000400 + 65536*j].flatMap le

def tile (op : Logic) (j : Nat) : Groups :=
  [[.load .q 0 1 (32*j),.load .q 1 1 (32*j+16)],
   [.load .q 2 2 (32*j),.load .q 3 2 (32*j+16)],
   [.mix true op 0 0 2],[.mix true op 1 1 3],
   [.store .q 0 0 (32*j),.store .q 1 0 (32*j+16)]]

def row (j : Nat) : List Panel.Name :=
  [(.left,2*j),(.left,2*j+1),(.right,2*j),(.right,2*j+1),
   (.mix,2*j),(.mix,2*j+1),(.write,2*j),(.write,2*j+1)]

def writes (op : Logic) (j : Nat) :=
  [(2*j,expression op (2*j)),(2*j+1,expression op (2*j+1))]

def vacant (s : Machine) (j : Nat) :=
  ∀ v ∈ s.deck.output, v.1/2 ≠ j

theorem decodes (op : Logic) : ∀ j : Fin 16,
    instructions (code op j ++ AAPCS64.ret) = some (tile op j) := by
  cases op <;> decide +kernel

theorem one (op : Logic) (s : Machine) (j : Nat) (small : j < 16) (unused : vacant s j) :
    ∃ t, (tile op j).foldlM (Machine.next 32) s = some t ∧
      t.deck.order = (row j).reverse ++ s.deck.order ∧
      t.deck.output = (writes op j).reverse ++ s.deck.output := by
  have free (k : Nat) (eq : k/2 = j) :
      (s.deck.output.all fun p => p.1 != k) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have := unused p hp
    simp only [bne_iff_ne]
    omega
  have a := free (2*j) (by omega)
  have b := free (2*j+1) (by omega)
  have fit : 2*j+1 < 32 := by omega
  have scale : 32*j/16 = 2*j := by omega
  have aligned : 32*j%32 = 0 := by omega
  simp [tile,Machine.next,Machine.load,Machine.store,Machine.put,guard,allowed,
    scale,aligned,fit,a,b]
  exact ⟨rfl,rfl⟩

variable {js : List Nat}

theorem size (op : Logic) (j : Nat) : (code op j).length = 20 := by simp [code,le]

theorem parse (op : Logic) (small : ∀ j ∈ js, j < 16) :
    instructions (js.flatMap (code op) ++ AAPCS64.ret) = some (js.flatMap (tile op)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.forall_mem_cons] at small
    rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc]
    exact concatenate (show (code op j).length%4 = 0 by rw [size])
      (decodes op ⟨j,small.1⟩) (ih small.2)

theorem sweep_tiles (op : Logic) (s : Machine) (small : ∀ j ∈ js, j < 16)
    (unique : js.Nodup) (unused : ∀ j ∈ js, vacant s j) :
    ∃ t, (js.flatMap (tile op)).foldlM (Machine.next 32) s = some t ∧
      t.deck.order = (js.flatMap row).reverse ++ s.deck.order ∧
      t.deck.output = (js.flatMap (writes op)).reverse ++ s.deck.output := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,rfl,rfl⟩
  | cons j js ih =>
    rw [List.forall_mem_cons] at unused small
    rw [List.nodup_cons] at unique
    obtain ⟨m,first,order,out⟩ := one op s j small.1 unused.1
    have clear : ∀ i ∈ js, vacant m i := by
      intro i hi v hv
      rw [out] at hv
      rcases List.mem_append.mp hv with head | old
      · have : i ≠ j := fun e => unique.1 (e ▸ hi)
        simp [writes] at head
        rcases head with rfl | rfl <;> simp only <;> omega
      exact unused.2 _ hi _ old
    obtain ⟨t,ran,b,c⟩ := ih m small.2 unique.2 clear
    refine ⟨t,?_,?_,?_⟩
    · rw [List.flatMap_cons,List.foldlM_append,first]
      exact ran
    · simp [b,order]
    simp [c,out]

def summary (op : Logic) (js : List Nat) : Deck :=
  ⟨js.flatMap row,(js.flatMap (writes op)).reverse⟩

theorem computed (op : Logic) (ok : js.Perm (List.range 16)) :
    computes op (summary op js) := by
  have get {k : Nat} (ys : List (Nat × Panel.Expr))
      (has : ∃ x, (k,x) ∈ ys) (valid : ∀ x ∈ ys, x.2 = expression op x.1) :
      ys.lookup k = some (expression op k) := by
    induction ys with
    | nil => simp at has
    | cons p ps ih =>
      rw [List.forall_mem_cons] at valid
      obtain ⟨k₀,value⟩ := p
      simp only at valid
      rw [List.lookup_cons]
      by_cases found : k = k₀
      · simp [found,valid.1]
      have next : ∃ x, (k,x) ∈ ps := by
        obtain ⟨x,h⟩ := has
        rcases List.mem_cons.mp h with eq | rest
        · exact False.elim (found (Prod.mk.inj eq).1)
        exact ⟨x,rest⟩
      have bad : (k == k₀) = false := by simp [found]
      rw [bad]; exact ih next valid.2
  intro i
  apply get
  · refine ⟨expression op i.val,List.mem_reverse.mpr (List.mem_flatMap.mpr
      ⟨i.val/2,ok.mem_iff.mpr (List.mem_range.mpr (by omega)),?_⟩)⟩
    rcases show i.val = 2*(i.val/2) ∨ i.val = 2*(i.val/2)+1 by omega with even | odd
    · exact List.mem_cons.mpr (.inl (by rw [← even]))
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by rw [← odd]))
  intro x hx
  obtain ⟨i,_,here⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hx)
  simp [writes] at here
  rcases here with rfl | rfl <;> rfl

end Accelerando.Dense.Tiles
