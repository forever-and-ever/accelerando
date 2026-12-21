import Accelerando.Core.Demand

namespace Accelerando.Embargo
variable {q n w lag d cap : Nat}

/-- One catalogue per output cell. Intentionally no correlation
    constraints across columns. Repeated predictions still cost. -/
abbrev Book (q n : Nat) := Fin q → List (Fin n)
abbrev Word (q n : Nat) := Fin q → Fin n

def price (book : Book q n) := demand (fun i => (book i).length) (List.finRange q)

theorem missing {column : List (Fin n)} (short : column.length < n) :
    ∃ v, v ∉ column := by
  apply Classical.byContradiction
  intro full
  have all : List.finRange n ⊆ column := fun v _ =>
    Classical.byContradiction fun h => full ⟨v,h⟩
  have := (List.nodup_finRange n).length_le_of_subset all
  simp only [List.length_finRange] at this
  omega

def Hostile (book : Book q n) (x : Word q n) :=
  ∀ i, x i ∈ book i → n ≤ (book i).length

theorem choose (pos : 0 < n) (book : Book q n) : ∃ x, Hostile book x := by
  have each (i) : ∃ v, v ∈ book i → n ≤ (book i).length := by
    by_cases short : (book i).length < n
    · obtain ⟨v,h⟩ := missing short
      exact ⟨v,fun m => (h m).elim⟩
    exact ⟨⟨0,pos⟩,fun _ => by omega⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

structure Seating (book : Book q n) (x : Word q n) (w lag d : Nat)
    (seat : Fin q → Nat) : Prop where
  room : ∀ i, seat i < d*w
  unique : ∀ i j, seat i = seat j → i = j
  early : ∀ i, seat i < lag*w → x i ∈ book i

/-- The book precedes the input. The schedule need not. -/
def Can (q n w lag d cap : Nat) :=
  ∃ book : Book q n, price book ≤ cap ∧
    ∀ x, ∃ seat, Seating book x w lag d seat

variable {book : Book q n} {x : Word q n} {seat : Fin q → Nat}

theorem Seating.total (p : Seating book x w lag d seat) : q ≤ d*w := by
  have le := demand_embed (g:=fun _ => 1) (f:=fun _ => 1) (ys:=List.range (d*w))
    seat (List.nodup_finRange q) (fun i _ _ => ⟨List.mem_range.mpr (p.room i),Nat.le_refl _⟩)
    (fun i _ _ j _ _ => p.unique i j)
  simpa [demand,List.map_const',List.sum_replicate_nat] using le

theorem Seating.cut (p : Seating book x w lag d seat) (bad : Hostile book x) :
    (q - (d-lag)*w)*n ≤ price book := by
  let cost (i : Fin q) := n - (book i).length
  have bound : demand cost (List.finRange q) ≤ (d-lag)*w*n := by
    let ys := List.range' (lag*w) ((d-lag)*w)
    have member (i) (_ : i ∈ List.finRange q) (h : 0 < cost i) :
        seat i ∈ ys ∧ cost i ≤ n := by
      have lo := Nat.le_of_not_gt fun a => Nat.not_lt_of_ge (bad i (p.early i a))
        (Nat.lt_of_sub_pos h)
      have hi := p.room i
      refine ⟨List.mem_range'.mpr ⟨seat i-lag*w,?_,?_⟩,Nat.sub_le ..⟩
      · rw [Nat.sub_mul]; omega
      simp;omega
    have le := demand_embed (g:=fun _ => n) seat (List.nodup_finRange q) member
      (fun i _ _ j _ _ => p.unique i j)
    simpa only [ys,demand,List.map_const',List.length_range',List.sum_replicate_nat] using le
  have combine (xs : List (Fin q)) :
      xs.length*n ≤ demand (fun i => (book i).length) xs + demand cost xs := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [demand,cost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  have b := combine (List.finRange q)
  rw [List.length_finRange] at b
  rw [price,Nat.sub_mul]
  omega

theorem sharp (q n w lag d : Nat) (room : q ≤ d*w) :
    Can q n w lag d ((q - (d-lag)*w)*n) := by
  let k := q - (d-lag)*w
  let book : Book q n := fun i => if i.val < k then List.finRange n else []
  refine ⟨book,?_,?_⟩
  · have le := demand_embed (f:=fun i => (book i).length) (g:=fun _ => n) (ys:=List.range k)
      Fin.val (List.nodup_finRange q) (by
        intro i _ h
        simp only [book] at h ⊢
        split at h
        · rename_i lt
          simp [lt]
        contradiction) (fun _ _ _ _ _ _ => Fin.ext)
    simpa [price,demand,List.map_const',List.sum_replicate_nat,k] using le
  intro x
  refine ⟨fun i => d*w-q+i.val,fun i => ?_,fun i j h => Fin.ext ?_,?_⟩
  · omega
  · omega
  intro i early
  have h : i.val < k := by
    unfold k
    rw [Nat.sub_mul]
    omega
  simp [book,h]

theorem frontier (pos : 0 < n) :
    Can q n w lag d cap ↔ q ≤ d*w ∧ (q - (d-lag)*w)*n ≤ cap := by
  constructor
  · rintro ⟨bs,le,go⟩
    obtain ⟨input,bad⟩ := choose pos bs
    obtain ⟨_,ok⟩ := go input
    exact ⟨ok.total,Nat.le_trans (ok.cut bad) le⟩
  rintro ⟨fits,bound⟩
  obtain ⟨bs,le,go⟩ := sharp _ _ _ _ _ fits
  exact ⟨bs,Nat.le_trans le bound,go⟩

end Accelerando.Embargo
