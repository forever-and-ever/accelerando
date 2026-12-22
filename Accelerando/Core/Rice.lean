import Accelerando.Core.Demand

namespace Accelerando.Rice
variable {i m x y : Nat}

/-- For position i (zero-based), pick a block width so that the
    entire drop in a block weighs more than one side of the square. -/
def low (m i : Nat) := if i < m then (m/(i+1)).log2 + 1 else 0

theorem block (m i) : m < 2^(low m i)*(i+1) := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.succ_pos i),low]
  split
  · have : m/(i+1) ≠ 0 := by
      have : 1 ≤ m/(i+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr (by rw [Nat.one_mul];omega)
      omega
    exact (Nat.log2_lt this).mp (Nat.lt_succ_self _)
  rw [Nat.div_eq_of_lt (by omega),Nat.pow_zero]
  decide

private theorem halve (lt : i < m) : low m i = 1 + low (m/2) i := by
  have p : 1 ≤ m/(i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rw [Nat.one_mul];omega)
  rw [low,if_pos lt,low,Nat.div_div_eq_div_mul,Nat.mul_comm 2,← Nat.div_div_eq_div_mul]
  split
  · have two : 2 ≤ m/(i+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by omega)
    have a := (Nat.log2_lt (n:=m/(i+1)) (k:=(m/(i+1)/2).log2+2) (by omega)).2
      (by
        rw [Nat.pow_succ,← Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))
    have b := (Nat.le_log2 (n:=m/(i+1)) (k:=(m/(i+1)/2).log2+1) (by omega)).2
      (by
        rw [Nat.pow_succ,← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        exact Nat.log2_self_le (by omega))
    omega
  have : m/(i+1) < 2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by omega)
  rw [show m/(i+1) = 1 by omega]
  rfl

theorem reserve (m) : demand (low m) (List.range m) ≤ 2*m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases z : m = 0
    · subst m; exact Nat.le_refl _
    have paid := ih (m/2) (by omega)
    have extend : demand (low (m/2)) (List.range m) ≤ m := by
      have more := @List.range_add (m/2) (m-m/2)
      rw [Nat.add_sub_of_le (by omega)] at more
      rw [more,demand_append]
      have no (xs : List Nat) : demand (low (m/2)) (xs.map (fun i => m/2+i)) = 0 := by
        induction xs with
        | nil => rfl
        | cons i xs h =>
          change low (m/2) (m/2+i) + _ = 0
          rw [low,if_neg (by omega),Nat.zero_add]; exact h
      rw [no];omega
    have peel (xs : List Nat) (sub : xs ⊆ List.range m) :
        demand (low m) xs = xs.length + demand (low (m/2)) xs := by
      induction xs with
      | nil => rfl
      | cons i xs h =>
        obtain ⟨hi,rest⟩ := List.cons_subset.mp sub
        specialize h rest
        simp only [demand,List.map_cons,List.sum_cons,List.length_cons] at h ⊢
        rw [halve (List.mem_range.mp hi)]
        omega
    rw [peel _ (fun _ a => a),List.length_range]
    omega

/-- Encode the quotient q as q zeros followed by one. -/
def fuse (q tail : Nat) := 2^q*(2*tail+1)

private theorem unmix {a b : Nat} (h : fuse x a = fuse y b) : x = y ∧ a = b := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => simp [fuse] at h;omega
    | succ y => simp only [fuse,Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at h;omega
  | succ x ih =>
    cases y with
    | zero => simp only [fuse,Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at h;omega
    | succ y =>
      simp only [fuse,Nat.pow_succ',Nat.mul_assoc] at h
      have eq := ih (y:=y) (by unfold fuse;omega)
      omega

def join (b x tail : Nat) := x % 2^b + 2^b * fuse (x / 2^b) tail

theorem split {b a c : Nat} (h : join b x a = join b y c) : x = y ∧ a = c := by
  have rest := congrArg (· / 2^b) h
  have rem := congrArg (· % 2^b) h
  have lt (w) := Nat.mod_lt w (Nat.two_pow_pos b)
  simp only [join,Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
    Nat.div_eq_of_lt (lt _),Nat.zero_add] at rest
  simp only [join,Nat.add_mul_mod_self_left,Nat.mod_mod] at rem
  obtain ⟨eq,rfl⟩ := unmix rest
  rw [← Nat.mod_add_div x (2^b),← Nat.mod_add_div y (2^b),eq,rem]
  exact ⟨rfl,rfl⟩

theorem fits {a c b : Nat} (small : a < 2^c) :
    join b x a < 2^(b+((x/2^b+1)+c)) := by
  have r : 2*a+1 < 2^1*2^c := by rw [Nat.pow_one];omega
  have lo := Nat.mul_lt_mul_of_pos_left r (Nat.two_pow_pos (x/2^b))
  rw [← Nat.pow_add,← Nat.pow_add] at lo
  have hi := Nat.mul_le_mul_left (2^b) lo
  rw [Nat.mul_succ] at hi
  have := Nat.mod_lt x (Nat.two_pow_pos b)
  rw [join,fuse,Nat.pow_add 2 b,Nat.add_assoc (x/2^b)]
  omega

/-- A code for arrays whose weighted mass fits the square. -/
def pack (b : Nat) (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i::is => join (low b i) (f i) (pack b f is)

theorem injective {f g : Nat → Nat} {is : List Nat} (eq : pack m f is = pack m g is) :
    ∀ j ∈ is, f j = g j := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [pack,pack] at eq
    obtain ⟨here,tail⟩ := split eq
    rw [List.forall_mem_cons]
    exact ⟨here,ih tail⟩

theorem budget (f : Nat → Nat)
    (mass : demand (fun i => f i*(i+1)) (List.range m) ≤ m*m) :
    pack m f (List.range m) < 2^(4*m) := by
  let q i := f i / 2^(low m i)
  have total (is : List Nat) :
      pack m f is < 2^(demand (low m) is + demand q is + is.length) ∧
      demand q is*m ≤ demand (fun i => f i*(i+1)) is := by
    induction is with
    | nil => exact ⟨Nat.lt_succ_self 0,by simp [demand]⟩
    | cons i is ih =>
      have localCap : q i*m ≤ f i*(i+1) := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (block m i))) ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      rw [pack]
      have ok := fits (x:=f i) (b:=low m i) ih.1
      change join _ _ _ < 2^((low m i + demand (low m) is) + (q i + demand q is) + (is.length+1)) ∧
        (q i + demand q is)*m ≤ f i*(i+1) + demand (fun i => f i*(i+1)) is
      refine ⟨Nat.lt_of_lt_of_eq ok (congrArg (2^·) ?_),?_⟩
      · unfold q;omega
      rw [Nat.add_mul]; exact Nat.add_le_add localCap ih.2
  obtain ⟨p,u⟩ := total (List.range m)
  by_cases z : m = 0
  · subst m; exact Nat.lt_succ_self 0
  have used := Nat.le_of_mul_le_mul_right (Nat.le_trans u mass) (Nat.pos_of_ne_zero z)
  have := reserve m
  refine Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) ?_)
  rw [List.length_range];omega

end Accelerando.Rice
