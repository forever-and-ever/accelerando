import Accelerando.Schedule.Retirement

namespace Accelerando.Joint.Scoreboard

variable {G R : Type} [DecidableEq G] [DecidableEq R]
  {cap : Supply R} {unit : R} {age price pad period : Nat}
  {xs ys : List (Instruction G R)}

/-- A drained interval at any origin. The retirement lag is shared
    across seams, not charged once per component. -/
def Fare (cap : Supply R) (unit : R) (age : Nat) (xs : List (Instruction G R)) (price : Nat) :=
  ∀ a, ∃ z, path z = xs ∧ Strip cap age a (a+price) z ∧ Bounded unit age (a+price+age) z

namespace Fare

theorem nil : Fare cap unit age ([] : List (Instruction G R)) price := by
  intro a
  exact ⟨[],rfl,⟨⟨Nat.le_add_right ..,fun _ => Nat.le_add_right ..⟩,by simp [Dwell],
    fun _ _ => Nat.zero_le _,by simp [Cadence.Immediate,plan],by simp [Done,plan]⟩,
    ⟨rfl,by simp⟩⟩

theorem append {a b} (x : Fare cap unit age xs a) (y : Fare cap unit age ys b) :
    Fare cap unit age (xs++ys) (a+b) := by
  intro k
  obtain ⟨z,rfl,left,lh⟩ := x k
  obtain ⟨w,rfl,right,rh⟩ := y (k+a)
  rw [← Nat.add_assoc]
  exact ⟨z++w,List.map_append,left.append right (by omega),lh.append rh (by omega)⟩

theorem raise {a b} (x : Fare cap unit age xs a) (h : a ≤ b) :
    Fare cap unit age xs b := by
  simpa only [List.append_nil,Nat.add_sub_of_le h] using
    x.append (nil (price:=b-a))

theorem realize {width} (x : Fare cap unit age xs price) (rate : ∀ t, cap unit t ≤ width)
    (clock : Cadence) :
    ∃ z : Tile G R, Retires clock unit age (price+age) width z ∧
      Legal cap .single (jobs xs) (plan z) ∧ Done (plan z) price := by
  obtain ⟨z,rfl,ok,bound⟩ := x 0
  rw [Nat.zero_add] at ok bound
  exact ⟨z,reclaimBundles ok.quick clock (ok.order.retirement 0) bound rate ok.paid,
    ⟨by simp,ok.order.placed,ok.paid⟩,ok.drain⟩

/-- An arbitrarily long clear prefix can precede this path.
    Its outstanding work is covered by the price of the suffix. -/
def Prefix (cap : Supply R) (unit : R) (age : Nat) (xs : List (Instruction G R))
    (period : Nat) (ys : List (Instruction G R)) (price : Nat) :=
  ∀ n, Fare cap unit age ((List.replicate n xs).flatten ++ ys) (n*period+price)

theorem Prefix.take (h : Prefix cap unit age xs period ys price) :
    Fare cap unit age ys price := by
  simpa only [List.replicate_zero,List.flatten_nil,List.nil_append,Nat.zero_mul,Nat.zero_add]
    using h 0

theorem Prefix.step (h : Prefix cap unit age xs period ys price) :
    Prefix cap unit age xs period (xs++ys) (period+price) := by
  intro n
  have r := h (n+1)
  rw [List.replicate_succ',List.flatten_append,List.flatten_singleton,List.append_assoc,
    Nat.succ_mul,Nat.add_assoc] at r
  exact r

theorem Prefix.raise {a b} (x : Prefix cap unit age xs period ys a) (h : a ≤ b) :
    Prefix cap unit age xs period ys b :=
  fun n => (x n).raise (Nat.add_le_add_left h _)

def Loop (cap : Supply R) (unit : R) (age : Nat) (xs : List (Instruction G R))
    (period pad : Nat) :=
  ∀ n, Fare cap unit age (List.replicate n xs).flatten (n*period+pad)

theorem Loop.start (h : Loop cap unit age xs period pad) (y : Fare cap unit age ys price) :
    Prefix cap unit age xs period ys (pad+price) := by
  intro n
  rw [← Nat.add_assoc]
  exact (h n).append y

theorem Loop.once (h : Loop cap unit age xs period 0) :
    Fare cap unit age xs period := by
  simpa only [List.replicate_one,List.flatten_singleton,Nat.one_mul,Nat.add_zero] using h 1

theorem loop {s : File G Nat} {z : Tile G R}
    (ok : Pattern cap age period pad s z)
    (bound : Bounded unit age (period+(pad+age)) z) :
    Loop cap unit age (path z) period pad := by
  intro n a
  have eq : path (reel z period a n) = (List.replicate n (path z)).flatten := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [reel,List.replicate_succ,List.flatten_cons,← ih (a+period),← path_stretch a a z]
      exact List.map_append
  rw [← Nat.add_assoc]
  exact ⟨_,eq,ok.wind a n,by simpa only [Nat.add_assoc] using bound.repeatAt a n⟩

/-- A finite kernel check for the infinite family in Loop. -/
theorem inspect {s : File G Nat} {z : Tile G R} {names : List G}
    (all : ∀ k, k ∈ names) (fixed : ∀ r t, cap r t = cap r 0)
    (ok : 0 < period ∧ s.door ≤ pad ∧ (∀ r ∈ names, s.atName r ≤ pad) ∧ path z = xs ∧
      check names s (advance period period s) z ∧ Dwell age z ∧
      Fits cap (footprint (.periodic period) (plan z)) ∧ Cadence.Immediate (plan z) ∧
      Done (plan z) (period+pad) ∧ Bounded unit age (period+(pad+age)) z) :
    Loop cap unit age xs period pad := by
  obtain ⟨pos,start,last,rfl,run,quick,fits,now,done,closed⟩ := ok
  exact loop (s:=s) ⟨pos,fixed,⟨start,fun i => last i (all i)⟩,(checked all).mp run,quick,
    fits,now,done⟩ closed

end Fare
end Accelerando.Joint.Scoreboard
