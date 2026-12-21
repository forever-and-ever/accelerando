import Accelerando.Schedule.Concurrency

namespace Accelerando.Joint.Pool

abbrev Key := Nat × Nat

/-- Call number and key offset inside a fresh call. -/
def active (w : Nat → Nat) (n : Nat) (x : Key) := x.1 < n ∧ x.2 < w x.1

def frontier (p : Pool) (r w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (frontier p r w i) (r i*p.channels) + w i*p.latency

variable {p : Pool} {r w : Nat → Nat} {n d a : Nat}

theorem closed (p : Pool) (q n : Nat) :
    p.frontier (fun _ => 0) (fun _ => q) n = n*(q*p.latency) := by
  induction n with
  | zero => simp [frontier]
  | succ n ih => simp [frontier,ih,Nat.succ_mul]

private theorem critical (p : Pool) (sorted : ∀ i j, i ≤ j → r i ≤ r j) (w : Nat → Nat)
    (n : Nat) :
    ∃ (a : Nat) (xs : List Key), p.frontier r w n = a*p.channels+xs.length*p.latency ∧
      a ≤ r n ∧ (n = 0 → a = 0) ∧ (n ≠ 0 → a ≤ r (n-1)) ∧
      xs.Nodup ∧ ∀ k ∈ xs, active w n k ∧ a ≤ r k.1 := by
  induction n with
  | zero => exact ⟨0,[],by simp [frontier],Nat.zero_le _,fun _ => rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,xs,eq,lo,_,_,unique,valid⟩ := ih
    let more := (List.range (w n)).map (n,·)
    have count : more.length = w n := by simp [more]
    have fresh : more.Nodup :=
      List.pairwise_map.mpr ((List.nodup_range).imp fun h e => h (Prod.mk.inj e).2)
    have tail : ∀ k ∈ more, active w (n+1) k ∧ k.1 = n := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      exact ⟨⟨Nat.lt_succ_self _,List.mem_range.mp hj⟩,rfl⟩
    have later := sorted n (n+1) (by omega)
    rw [frontier]
    rcases Nat.le_total (p.frontier r w n) (r n*p.channels) with now | busy
    · refine ⟨r n,more,by rw [Nat.max_eq_right now,count],later,by simp,by simp,fresh,?_⟩
      intro k mem
      exact ⟨(tail k mem).1,by rw [(tail k mem).2]; exact Nat.le_refl _⟩
    refine ⟨a,xs++more,?_,Nat.le_trans lo later,by simp,fun _ => lo,
      List.pairwise_append.mpr ⟨unique,fresh,?_⟩,?_⟩
    · rw [Nat.max_eq_left busy,eq,List.length_append,count,Nat.add_mul,Nat.add_assoc]
    · intro x hx y hy same
      subst y
      exact (Nat.ne_of_lt (valid x hx).1.1) (tail x hy).2
    intro k mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨⟨u,v⟩,g⟩ := valid k old
      exact ⟨⟨Nat.lt_succ_of_lt u,v⟩,g⟩
    exact ⟨(tail k new).1,by rw [(tail k new).2]; exact lo⟩

variable {K : Type} {need : K → Prop} {f : K → p.Fill}

/-- Crop a selection of live reservations to a later origin. -/
theorem Fits.window (ok : p.Fits need f d) (xs : List K) (unique : xs.Nodup)
    (use : ∀ x ∈ xs, need x ∧ a ≤ (f x).start) :
    xs.length*p.latency ≤ (d-a)*p.channels := by
  let g := fun k => {f k with start := (f k).start-a}
  have paid : p.Fits (· ∈ xs) g (d-a) := by
    constructor
    · intro k h
      have low := (use k h).2
      have hi := ok.done k (use k h).1
      simp only [g,Fill.ready] at hi ⊢; omega
    intro i j hi hj lane order ne
    have u := (use i hi).2
    have v := (use j hj).2
    simp only [g] at order
    have h := ok.separate i j (use i hi).1 (use j hj).1 lane (by omega) ne
    simp only [g,Fill.ready] at h ⊢; omega
  exact paid.floor (Census.Code.index _) xs.get (List.get_mem xs)
    (fun i j eq => Fin.ext ((List.getElem_inj (h₀ := i.isLt) (h₁ := j.isLt) unique).mp eq))

/-- Even a clairvoyant scheduler cannot erase the last busy suffix. -/
theorem Fits.bound (ok : p.Fits need f d) (sorted : ∀ i j, i ≤ j → r i ≤ r j)
    (last : ∀ i, i < n → r i ≤ d)
    (key : Key → K) (used : ∀ x, active w n x → need (key x) ∧ r x.1 ≤ (f (key x)).start)
    (distinct : ∀ x y, active w n x → active w n y → key x = key y → x = y) :
    p.frontier r w n ≤ d*p.channels := by
  obtain ⟨a,xs,eq,_,zero,pos,unique,valid⟩ := critical p sorted w n
  have cut : a ≤ d := by
    by_cases h : n = 0
    · rw [zero h]; omega
    exact Nat.le_trans (pos h) (last _ (by omega))
  have apart : (xs.map key).Nodup := by
    exact List.pairwise_map.mpr (unique.imp_of_mem fun hx hy ne eq =>
      ne (distinct _ _ (valid _ hx).1 (valid _ hy).1 eq))
  have h := ok.window (xs.map key) apart (a:=a) (by
    intro k mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have fresh := used x (valid x hx).1
    exact ⟨fresh.1,Nat.le_trans (valid x hx).2 fresh.2⟩)
  rw [List.length_map,Nat.sub_mul] at h
  rw [eq]
  have := Nat.mul_le_mul_right p.channels cut
  omega

end Accelerando.Joint.Pool
