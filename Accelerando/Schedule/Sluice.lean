import Accelerando.Schedule.Concurrency

namespace Accelerando.Joint

/-- All lanes are reserved at one common launch tick. Each kind of
    lane can be reused after its own hold, before delivery. -/
structure Sluice where
  transit : Nat
  flight : 0 < transit
  rules : List Pool
  returns : ∀ b ∈ rules, b.latency ≤ transit

namespace Sluice

variable {s : Sluice} {K : Type} {need : K → Prop} {start : K → Nat}
  {d n a m t : Nat} {r : Nat → Nat}

structure Fits (s : Sluice) (need : K → Prop) (start : K → Nat) (d : Nat) : Prop where
  done : ∀ k, need k → start k + s.transit ≤ d
  holds : ∀ b ∈ s.rules, ∃ f, b.Fits need f d ∧ ∀ k, need k → (f k).start = start k

/-- The launch order and the lane assignments are arbitrary. -/
def Serves (s : Sluice) (r : Nat → Nat) (n d : Nat) (start : Nat → Nat) :=
  s.Fits (· < n) start d ∧ ∀ i, i < n → r i ≤ start i

inductive Chain (s : Sluice) : Nat → Nat → Prop
  | nil : Chain s 0 0
  | cons {b : Pool} {m t : Nat} :
      b ∈ s.rules → Chain s m t → Chain s (b.channels+m) (b.latency+t)

def Cuts (s : Sluice) (r : Nat → Nat) (n d : Nat) :=
  ∀ i m t, s.Chain m t → i+m < n → r i+t+s.transit ≤ d

private theorem splitCount (f : K → Bool) (xs : List K) :
    (xs.filter f).length + (xs.filter (!f ·)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e] <;> omega

theorem Fits.window (ok : s.Fits need start d) {b : Pool} (rule : b ∈ s.rules)
    (xs : List K) (unique : xs.Nodup)
    (use : ∀ x ∈ xs, need x ∧ a ≤ start x ∧ start x < a+b.latency) :
    xs.length ≤ b.channels := by
  obtain ⟨f,paid,same⟩ := ok.holds b rule
  let seat := fun i => (f (xs.get i)).lane
  open Census.Code in
    refine count (index _) (index _) seat ?_
  have apart (i j : Fin xs.length) (eq : seat i = seat j)
      (le : start (xs.get i) ≤ start (xs.get j)) : i = j := by
    have hi := use _ (List.get_mem xs i)
    have hj := use _ (List.get_mem xs j)
    have x := same _ hi.1
    have y := same _ hj.1
    apply Fin.ext
    apply (List.getElem_inj (h₀:=i.isLt) (h₁:=j.isLt) unique).mp
    apply Classical.byContradiction
    intro ne
    have h := paid.separate _ _ hi.1 hj.1 eq (by rw [x,y]; exact le) ne
    rw [Pool.Fill.ready,x,y] at h
    omega
  intro i j eq
  rcases Nat.le_total (start (xs.get i)) (start (xs.get j)) with le|le
  · exact apart i j eq le
  exact (apart j i eq.symm le).symm

/-- Spend one window at a time. Nothing requires jobs left over
    after each cut to be a suffix in release or program order. -/
theorem Fits.cost (ok : s.Fits need start d) (path : s.Chain m t)
    (xs : List K) (unique : xs.Nodup) (more : m < xs.length)
    (late : ∀ x ∈ xs, need x ∧ a ≤ start x) :
    a+t+s.transit ≤ d := by
  induction path generalizing a xs with
  | nil =>
    cases xs with
    | nil => simp at more
    | cons x xs =>
      have h := late x List.mem_cons_self
      exact Nat.le_trans (Nat.add_le_add_right h.2 _) (ok.done x h.1)
  | @cons b m t rule tail ih =>
    let early := fun x => decide (start x < a+b.latency)
    have few := ok.window rule (a:=a) (xs.filter early) (List.Pairwise.filter _ unique)
      (fun x hx => by
        obtain ⟨mem,lt⟩ := List.mem_filter.mp hx
        exact ⟨(late x mem).1,(late x mem).2,of_decide_eq_true lt⟩)
    rw [← Nat.add_assoc]
    apply ih (xs.filter (!early ·)) (List.Pairwise.filter _ unique)
    · have := splitCount early xs; omega
    intro x hx
    obtain ⟨mem,ge⟩ := List.mem_filter.mp hx
    exact ⟨(late x mem).1,by simpa [early] using ge⟩

theorem Serves.cuts {f : Nat → Nat} (ok : s.Serves r n d f)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) : s.Cuts r n d := by
  intro i m t path fit
  refine ok.1.cost path (List.range' i (n-i)) (List.nodup_range' 1) (by simp; omega) ?_
  intro j hj
  obtain ⟨k,lt,eq⟩ := List.mem_range'.mp hj
  rw [Nat.one_mul] at eq
  exact ⟨by omega,Nat.le_trans (sorted i j (by omega)) (ok.2 j (by omega))⟩

/-- One ranking may assign different, independent seats to a key
    under every rule. Holes in the rank sequence are harmless. -/
theorem rank (done : ∀ k, need k → start k + s.transit ≤ d)
    (idx : K → Nat)
    (unique : ∀ x y, need x → need y → idx x = idx y → x = y)
    (space : ∀ b ∈ s.rules, ∀ x y, need x → need y →
      idx x + b.channels ≤ idx y → start x + b.latency ≤ start y) :
    s.Fits need start d := by
  refine ⟨done,fun b hb => ?_⟩
  let f := fun k => (⟨⟨idx k % b.channels,Nat.mod_lt _ b.openLane⟩,start k⟩ : b.Fill)
  refine ⟨f,⟨fun k hk => Nat.le_trans (Nat.add_le_add_left (s.returns _ hb) _) (done k hk),?_⟩,
    fun _ _ => rfl⟩
  intro x y hx hy lane le ne
  have eq : idx x % b.channels = idx y % b.channels := congrArg Fin.val lane
  rcases Nat.lt_or_gt_of_ne (mt (unique x y hx hy) ne) with lt|gt
  · exact space b hb x y hx hy (Pool.pitch eq lt)
  have := space b hb y x hy hx (Pool.pitch eq.symm gt)
  change start x ≤ start y at le
  have := b.delayed
  omega

end Sluice
end Accelerando.Joint
