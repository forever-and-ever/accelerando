import Accelerando.Core.Valuation

namespace Accelerando.Move
variable {X : Type} {e : Move X} {x y z : X} {w n : Nat} {xs : List X}

/-- Remember the colours on departure, not on arrival. -/
private inductive Trail (e : Move X) : X → List X → X → Nat → Prop
  | stop (x : X) : Trail e x [] x 0
  | go {x y z : X} {u v : Nat} {xs : List X} :
      e x y u 1 → Trail e y xs z v → Trail e x (x::xs) z (u+v)

private theorem Trail.path (p : Trail e x xs z w) : Path e x z w xs.length := by
  induction p with
  | stop => exact .empty _
  | go step _ ih => simpa only [List.length_cons,Nat.add_comm 1] using Path.step step ih

private theorem Trail.cut (p : Trail e x xs z w) (seen : y ∈ xs) :
    ∃ a b u v, Path e x y u a ∧ Trail e y b z v ∧ w = u+v ∧
      xs.length = a+b.length ∧ 0 < b.length ∧ b.Sublist xs := by
  induction p with
  | stop => contradiction
  | @go x t z u v xs step rest ih =>
    rcases List.mem_cons.mp seen with rfl|mem
    · exact ⟨_,_,_,_,.empty _,.go step rest,by omega,by simp,by simp,.refl _⟩
    obtain ⟨a,b,i,j,f,g,rfl,len,pos,sub⟩ := ih mem
    exact ⟨_,_,_,_,.step step f,g,by omega,by rw [List.length_cons];omega,pos,sub.cons _⟩

variable {m r T : Nat} {g : Move (Fin m)} {i j : Fin m}

private theorem thin (short : ∀ ⦃x h k⦄, Path g x x h k → 0 < k → k ≤ m →
      h*T + k ≤ k*r) (p : Path g i j w n)
    (unit : ∀ ⦃x y a b⦄, g x y a b → b = 1) :
    ∃ ys h, Trail g i ys j h ∧ ys.Nodup ∧ w*T + n + ys.length*r ≤ h*T + ys.length + n*r := by
  induction p with
  | empty => exact ⟨_,_,.stop _,.nil,by simp⟩
  | @step x y z u c v d h _ ih =>
    obtain ⟨ys,a,q,f,save⟩ := ih
    have one := unit h
    subst c
    by_cases loop : x ∈ ys
    · obtain ⟨l,b,i,j,part,last,rfl,len,pos,sub⟩ := q.cut loop
      have live : ys.length ≤ m := by
        simpa using f.length_le_of_subset (l₂:=List.finRange m) fun x _ => List.mem_finRange x
      have cost := short (.step h part) (by omega) (by omega)
      refine ⟨_,_,last,f.sublist sub,?_⟩
      simp only [len,Nat.add_mul,Nat.one_mul] at save cost ⊢
      omega
    refine ⟨_,_,.go h q,List.nodup_cons.mpr ⟨loop,f⟩,?_⟩
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- If every short circuit falls strictly below a proposed rate,
    *all* long runs do. A splice can create a circuit that never
    occurs in any concrete execution. -/
theorem circuitMean {cap : Nat} (unit : ∀ ⦃x y a b⦄, g x y a b → b = 1 ∧ a ≤ cap)
    (drive : ∀ bound, ∃ x y w n, Path g x y w n ∧ bound < n ∧ n*r ≤ w*T) :
    ∃ x h k, Path g x x h k ∧ 0 < k ∧ k ≤ m ∧ k*r ≤ h*T := by
  apply Classical.byContradiction
  intro none
  have short : ∀ ⦃x h k⦄, Path g x x h k → 0 < k → k ≤ m →
      h*(T*m) + k ≤ k*(r*m) := by
    intro x h k cycle pos small
    have lose := Nat.lt_of_not_ge fun more => none ⟨x,h,k,cycle,pos,small,more⟩
    have p := Nat.mul_le_mul_right m lose
    rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at p
    omega
  obtain ⟨x,y,w,n,p,len,hi⟩ := drive (m*cap*(T*m)+m)
  obtain ⟨ys,h,q,f,save⟩ := thin short p fun _ _ _ _ z => (unit z).1
  have size : ys.length ≤ m := by
    simpa using f.length_le_of_subset (l₂:=List.finRange m) fun i _ => List.mem_finRange i
  have bound : ∀ ⦃u v w n⦄, Path g u v w n → w ≤ n*cap := by
    intro _ _ _ _ trail
    induction trail with
    | empty => simp
    | step edge _ ih =>
      have := unit edge
      rw [Nat.add_mul,this.1,Nat.one_mul]
      omega
  have wmax := Nat.mul_le_mul_right (T*m) (Nat.le_trans (bound q.path) (Nat.mul_le_mul_right cap size))
  have win := Nat.mul_le_mul_right m hi
  rw [Nat.mul_assoc,Nat.mul_assoc] at win
  omega

end Accelerando.Move
