import Std

namespace Accelerando

/-- A local law, not a size bound on the desired answer. A hit cannot
    introduce a previously absent key. Misses may also evict keys. -/
structure Admission (K S : Type) where
  contains : S → K → Prop
  advance : S → K → S
  paid : S → K → Bool
  cold : ∀ s k, ¬contains s k → paid s k
  only : ∀ s k j, contains (advance s k) j → j = k ∨ contains s j

namespace Admission
variable {K S : Type} (a : Admission K S)

def charges (s : S) : List K → List K
  | [] => []
  | k :: rest => (if a.paid s k then [k] else []) ++ charges (a.advance s k) rest

theorem cover (s : S) (keys : List K) : ∀ k ∈ keys, a.contains s k ∨ k ∈ a.charges s keys := by
  induction keys generalizing s with
  | nil => simp
  | cons x xs ih =>
    intro k mem
    by_cases h : a.contains s k
    · exact .inl h
    right
    rw [charges,List.mem_append]
    by_cases same : k = x
    · subst x; simp [a.cold s k h]
    have rest := (List.mem_cons.mp mem).resolve_left same
    exact Or.inr ((ih _ k rest).resolve_left fun old => (a.only _ _ _ old).elim same h)

theorem compulsory (s : S) {keys required initial : List K}
    (entry : ∀ k, a.contains s k → k ∈ initial) (must : required ⊆ keys)
    (different : required.Nodup) :
    required.length ≤ initial.length + (a.charges s keys).length := by
  rw [← List.length_append]
  exact different.length_le_of_subset fun k hk =>
    List.mem_append.mpr ((a.cover s keys k (must hk)).imp_left (entry k))

theorem append (s : S) (xs ys : List K) :
    a.charges s (xs ++ ys) = a.charges s xs ++ a.charges (xs.foldl a.advance s) ys := by
  induction xs generalizing s with
  | nil => simp [charges]
  | cons x xs ih => simp [charges,ih]

theorem repeat_bill {s : S} {xs : List K} (steady : xs.foldl a.advance s = s) (n : Nat) :
    (a.charges s (List.replicate n xs).flatten).length = n * (a.charges s xs).length := by
  induction n with
  | zero => simp [charges]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,a.append,steady,List.length_append,ih,Nat.succ_mul]
    omega

end Admission

namespace Recency
variable {K : Type} [DecidableEq K]

def touch (c : Nat) (s : List K) (k : K) := (k :: s.erase k).take c

def gate (c : Nat) : Admission K (List K) where
  contains s k := k ∈ s
  advance := touch c
  paid s k := !s.contains k
  cold _ _ h := by simp [h]
  only _ _ _ h := (List.mem_cons.mp (List.mem_of_mem_take h)).imp_right List.mem_of_mem_erase

def stack (keys : List K) := keys.foldl (fun s k => k :: s.erase k) []

theorem last (ks : List K) (k : K) : stack (ks ++ [k]) = k :: (stack ks).erase k := by
  simp [stack]

private theorem clipped (ks : List K) (n : Nat) (x : K) :
    ((ks.take (n+1)).erase x).take n = (ks.erase x).take n := by
  induction n generalizing ks with
  | zero => simp
  | succ n ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      by_cases same : k = x
      · simp [same,List.take_take]
      simp only [List.take_succ_cons,List.erase_cons_tail (by simpa using same : ¬(k == x) = true)]
      rw [ih]

omit [DecidableEq K] in
private theorem suffix {P : List K → Prop} (keys : List K) (nil : P [])
    (append_singleton : ∀ ks k, P ks → P (ks ++ [k])) : P keys := by
  rw [← List.reverse_reverse keys]
  generalize keys.reverse = xs
  induction xs with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem bounded (c : Nat) (keys : List K) :
    keys.foldl (touch c) [] = (stack keys).take c := by
  induction keys using suffix with
  | nil => simp [stack]
  | append_singleton ks k ih =>
    rw [List.foldl_append,ih,last]
    cases c with
    | zero => simp [touch]
    | succ c => simp only [List.foldl_cons,List.foldl_nil,touch,List.take_succ_cons,clipped]

theorem member (ks : List K) (k : K) : k ∈ stack ks ↔ k ∈ ks := by
  induction ks using suffix with
  | nil => simp [stack]
  | append_singleton xs x ih =>
    by_cases eq : k = x
    · simp [last,eq]
    simp [last,List.mem_erase_of_ne eq,ih,eq]

theorem unique (ks : List K) : (stack ks).Nodup := by
  induction ks using suffix with
  | nil => simp [stack]
  | append_singleton xs x ih =>
    rw [last,ih.erase_eq_filter]
    exact List.nodup_cons.mpr ⟨by simp,ih.filter _⟩

theorem combine (xs ys : List K) :
    stack (xs ++ ys) = stack ys ++ (stack xs).filter (fun k => !ys.contains k) := by
  induction ys using suffix with
  | nil =>
    rw [List.filter_eq_self.mpr (by simp),List.append_nil]
    rfl
  | append_singleton ks k ih =>
    rw [← List.append_assoc,last,last,(unique _).erase_eq_filter,(unique _).erase_eq_filter,
      ih,List.filter_append,List.filter_filter]
    have matchKey (a : K) : (a == k) = decide (a = k) := by
      by_cases eq : a = k
      · simp [eq]
      simp [eq,beq_eq_false_iff_ne.mpr eq]
    simp [bne,Bool.not_or,matchKey,Bool.and_comm]

theorem hit (c : Nat) (past gap : List K) (k : K) (recent : k ∉ gap) :
    k ∈ (past ++ [k] ++ gap).foldl (touch c) [] ↔ (stack gap).length < c := by
  rw [bounded,combine,last,List.filter_cons_of_pos (by simp [recent])]
  by_cases le : c ≤ (stack gap).length
  · rw [List.take_append_of_le_length le]
    exact iff_of_false (fun mem => recent ((member gap k).mp <| List.mem_of_mem_take mem))
      (by omega)
  rw [List.take_append]
  obtain ⟨n,eq⟩ : ∃ n, c - (stack gap).length = n+1 :=
    ⟨c - (stack gap).length - 1,by omega⟩
  simp [eq,show (stack gap).length < c by omega]

def warm (c : Nat) (keys : List K) := keys.foldl (touch c) []

theorem stationary (c : Nat) (word : List K) :
    word.foldl (touch c) (warm c word) = warm c word := by
  unfold warm
  rw [← List.foldl_append,bounded,bounded,combine,
    List.filter_eq_nil_iff.mpr (by intro k mem; simp [(member word k).mp mem]),List.append_nil]

/-- Exact periodic bill without guessing a simulation burn-in. -/
def recurring (c : Nat) (word : List K) := (gate c).charges (warm c word) word

theorem repeated (c n : Nat) (word : List K) :
    ((gate c).charges (warm c word) (List.replicate n word).flatten).length =
      n * (recurring c word).length :=
  (gate c).repeat_bill (stationary c word) n

end Recency
end Accelerando
