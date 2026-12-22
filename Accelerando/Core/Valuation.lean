import Std

namespace Accelerando

/-- A move x → y claims w units of work and spends c units of funding. -/
abbrev Move (X : Type) := X → X → Nat → Nat → Prop

namespace Move
variable {X S : Type} {e : Move X} {x y z : X} {w c u v : Nat}

inductive Path (e : Move X) : Move X
  | empty (x : X) : Path e x x 0 0
  | step {x y z : X} {w c u v : Nat} : e x y w c → Path e y z u v → Path e x z (w+u) (c+v)

theorem Path.link (p : Path e x y w c) (q : Path e y z u v) :
    Path e x z (w+u) (c+v) := by
  induction p with
  | empty => simpa using q
  | step a _ ih => simpa only [Nat.add_assoc] using Path.step a (ih q)

def price (e : Move X) (d a : Nat) : Move X :=
  fun x y w c => ∃ i j, e x y i j ∧ w = i*d ∧ c = j*a

theorem Path.price (d a : Nat) (p : Path e x y w c) :
    Path (e.price d a) x y (w*d) (c*a) := by
  induction p with
  | empty => simp only [Nat.zero_mul]; exact .empty _
  | step h _ ih =>
    rw [Nat.add_mul,Nat.add_mul]
    exact .step ⟨_,_,h,rfl,rfl⟩ ih

/-- After projection, *any* two consecutive moves with matching summaries
    may be spliced. Their concrete middle states need not agree. -/
def see (e : Move X) (read : X → S) : Move S :=
  fun s t w c => ∃ x y, read x = s ∧ read y = t ∧ e x y w c

theorem Path.see (read : X → S) (p : Path e x y w c) :
    Path (e.see read) (read x) (read y) w c := by
  induction p with
  | empty => exact .empty _
  | step a _ ih => exact .step ⟨_,_,rfl,rfl,a⟩ ih

def Funds (e : Move X) (φ : X → Nat) :=
  ∀ ⦃x y w c⦄, e x y w c → w + φ y ≤ c + φ x

variable {φ ψ lo hi : X → Nat}

theorem Funds.path (localLaw : Funds e φ) (p : Path e x y w c) :
    w + φ y ≤ c + φ x := by
  induction p with
  | empty => exact Nat.le_refl _
  | step h _ ih => have := localLaw h; omega

theorem Funds.project {read : X → S} {f : S → Nat} :
    Funds (e.see read) f ↔ Funds e (f ∘ read) := by
  constructor
  · exact fun a _ _ _ _ m => a ⟨_,_,rfl,rfl,m⟩
  rintro a _ _ _ _ ⟨_,_,rfl,rfl,m⟩
  exact a m

theorem Funds.max (a : Funds e φ) (b : Funds e ψ) :
    Funds e (fun x => Max.max (φ x) (ψ x)) := by
  intro _ _ _ _ h
  dsimp only
  have := a h; have := b h
  omega

theorem Funds.min (a : Funds e φ) (b : Funds e ψ) :
    Funds e (fun x => Min.min (φ x) (ψ x)) := by
  intro _ _ _ _ h
  dsimp only
  have := a h; have := b h
  omega

/-- A proof may pass through a hidden currency. The two accounts
    need agree only on the payment across each individual move. -/
theorem Funds.clear {f g : Move X} (a : Funds f φ) (b : Funds g ψ)
    (paid : ∀ ⦃x y w c⦄, e x y w c → ∃ n, f x y w n ∧ g x y n c) :
    Funds e (fun x => φ x + ψ x) := by
  intro _ _ _ _ h
  dsimp only
  obtain ⟨_,l,r⟩ := paid h
  have := a l; have := b r
  omega

def Safe (e : Move X) (lo hi : X → Nat) :=
  ∀ ⦃x y w c⦄, Path e x y w c → w + lo y ≤ c + hi x

def Between (e : Move X) (lo hi φ : X → Nat) :=
  Funds e φ ∧ ∀ x, lo x ≤ φ x ∧ φ x ≤ hi x

theorem Between.safe (h : Between e lo hi φ) : Safe e lo hi := by
  intro x y _ _ p
  have := h.1.path p
  have := (h.2 y).1; have := (h.2 x).2
  omega

private theorem top {p : Nat → Prop} (zero : p 0) (b : Nat) (limit : ∀ n, p n → n ≤ b) :
    ∃ n, p n ∧ ∀ k, p k → k ≤ n := by
  induction b with
  | zero => exact ⟨_,zero,limit⟩
  | succ b ih =>
    by_cases cap : p (b+1)
    · exact ⟨_,cap,limit⟩
    exact ih fun n hn => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (limit n hn)
      fun h => cap (Eq.mp (congrArg p h) hn))

/-- A bounded family of future deficits has an attained maximum,
    even with infinitely many states and arbitrarily long runs. -/
theorem Safe.least (ok : Safe e lo hi) :
    ∃ φ, Between e lo hi φ ∧ ∀ ψ, Funds e ψ → (∀ x, lo x ≤ ψ x) → ∀ x, φ x ≤ ψ x := by
  let owed (x : X) (n : Nat) := ∃ y w c, Path e x y w c ∧ n ≤ w + lo y - c
  have reserve (x : X) : ∃ n, owed x n ∧ ∀ k, owed x k → k ≤ n := by
    refine top ⟨x,0,0,.empty x,Nat.zero_le _⟩ (hi x) ?_
    rintro k ⟨_,_,_,path,h⟩
    have := ok path; omega
  let φ x := (reserve x).choose
  have attains (x) : owed x (φ x) := (reserve x).choose_spec.1
  have peak (x k) (m : owed x k) : k ≤ φ x := (reserve x).choose_spec.2 k m
  refine ⟨φ,⟨?_,?_⟩,?_⟩
  · intro x y _ _ h
    obtain ⟨z,u,v,p,deficit⟩ := attains y
    have := peak x _ ⟨z,_,_,.step h p,Nat.le_refl _⟩
    have := peak x _ ⟨y,_,_,.step h (.empty y),Nat.le_refl _⟩
    omega
  · intro x
    obtain ⟨_,_,_,p,b⟩ := attains x
    have := ok p
    exact ⟨peak x _ ⟨x,0,0,.empty x,by omega⟩,by omega⟩
  intro ψ paid floor x
  obtain ⟨y,_,_,p,b⟩ := attains x
  have := paid.path p; have := floor y
  omega

theorem complete : (∃ φ, Between e lo hi φ) ↔ Safe e lo hi :=
  ⟨fun ⟨_,f⟩ => f.safe,fun h => ⟨_,h.least.choose_spec.1⟩⟩

theorem splice (read : X → S) (a b : S → Nat) :
    (∃ φ, Funds e (φ ∘ read) ∧ ∀ s, a s ≤ φ s ∧ φ s ≤ b s) ↔ Safe (e.see read) a b := by
  simp only [← complete,Between,Funds.project]

/-- The dual of excluding every successful path cheaper than K.
    There may be many sources, many targets and no bound on path length. -/
theorem excludes (start goal : X → Bool) (K : Nat)
    (spend : ∀ ⦃x y w c⦄, e x y w c → w = 0) :
    (∀ ⦃x y w c⦄, Path e x y w c → start x → goal y → K ≤ c) ↔
    ∃ φ, Funds e φ ∧ (∀ x, start x → φ x = 0) ∧ (∀ y, goal y → φ y = K) ∧ ∀ x, φ x ≤ K := by
  constructor
  · intro costly
    have safe : Safe e (fun x => if goal x then K else 0) (fun x => if start x then 0 else K) := by
      intro x y w c path
      have none : w = 0 := by
        induction path with
        | empty => rfl
        | step h _ ih => rw [spend h,ih]
      have := costly path
      dsimp only
      split <;> split <;> simp_all
    obtain ⟨φ,⟨paid,range⟩,_⟩ := safe.least
    refine ⟨φ,paid,?_,?_,?_⟩
    · intro x h
      simpa [h] using (range x).2
    · intro y h
      have := range y
      simp only [h, ↓reduceIte] at this
      split at this <;> omega
    intro x
    have := (range x).2
    dsimp only at this
    split at this <;> omega
  rintro ⟨φ,paid,init,last,_⟩ x y _ _ p s g
  have := paid.path p
  rw [init x s,last y g] at this
  omega

/-- Reverse the observation direction, not the currency. A bound on
    future deficits becomes a bound on accumulated debt. -/
def reverse (e : Move X) : Move X := fun x y w c => e y x w c

theorem Path.reverse (p : Path e x y w c) : Path e.reverse y x w c := by
  induction p with
  | empty => exact .empty _
  | @step x y z w c u v h _ ih =>
    have one : Path e.reverse y x w c := Path.step (e:=e.reverse) (x:=y) (y:=x) h (.empty _)
    rw [Nat.add_comm w,Nat.add_comm c]
    exact ih.link one

theorem bursts {peak : Nat} :
    (∀ ⦃x y w c⦄, Path e x y w c → w ≤ c+peak) ↔
    ∃ u : X → Nat, (∀ x, u x ≤ peak) ∧ (∀ ⦃x y w c⦄, e x y w c → u x+w ≤ u y+c) := by
  constructor
  · intro ok
    have safe : Safe e.reverse (fun _ => 0) (fun _ => peak) :=
      fun _ _ _ _ p => ok p.reverse
    obtain ⟨u,⟨paid,limit⟩,_⟩ := safe.least
    exact ⟨u,fun i => (limit i).2,fun x y w c h => by have := @paid y x w c h; omega⟩
  rintro ⟨u,bounded,paid⟩ x y w c p
  have ok : Funds e.reverse u :=
    fun x y w c h => by have := @paid y x w c h; omega
  have := ok.path p.reverse
  have := bounded y
  omega

/-- Project any inductive bound on running debt to a scalar
    Lyapunov function. A transition may forget its entire history. -/
theorem compress {peak : Nat} (inv : X → Nat → Prop)
    (reset : ∀ x, inv x 0) (cap : ∀ x k, inv x k → k ≤ peak)
    (advance : ∀ ⦃x y w c⦄, e x y w c → ∀ k, inv x k → ∃ j, inv y j ∧ k+w ≤ j+c) :
    ∃ u : X → Nat, (∀ x, u x ≤ peak) ∧ (∀ ⦃x y w c⦄, e x y w c → u x+w ≤ u y+c) := by
  apply bursts.mp
  intro x y w c path
  suffices ∀ k, inv x k → k+w ≤ c+peak by simpa using this 0 (reset x)
  induction path with
  | empty => intro k h; simpa using cap _ _ h
  | step edge _ ih =>
    intro k h
    obtain ⟨j,after,paid⟩ := advance edge _ h
    have := ih j after
    omega

end Move
end Accelerando
