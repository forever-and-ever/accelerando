import Accelerando.Bounds.Kraft

namespace Accelerando.Cone.Tree
open Mass

variable {P A : Type} {k d : Nat} {x y : Tree P A}

def frame : Tree P A → Tree P Unit
  | .fixed => .fixed
  | .tap p ps => .tap p ps
  | .join l r _ ps => .join l.frame r.frame () ps

def tape : Tree P A → Nat → List A
  | .join l r a _,k+1 => a::(l.tape k ++ r.tape k)
  | _,_ => []

theorem tape_length (x : Tree P A) (k : Nat) : (x.tape k).length = x.joins k := by
  induction k generalizing x with
  | zero => cases x <;> rfl
  | succ k ih => cases x <;> simp [tape,joins,ih]

theorem frame_joins (x : Tree P A) (k : Nat) : x.frame.joins k = x.joins k := by
  induction k generalizing x with
  | zero => cases x <;> rfl
  | succ k ih => cases x <;> simp [frame,joins,ih]

/-- Only hint supports below the cut are charged separately. -/
def mute : Tree P A → Nat → List P
  | .join l r _ ps,0 => ps ++ (l.mute 0 ++ r.mute 0)
  | .join l r _ _,k+1 => l.mute k ++ r.mute k
  | _,_ => []

theorem past {due : P → Nat} (ready : x.Ready due d) {p : P} (mem : p ∈ x.mute k) :
    due p+k < d := by
  induction x generalizing d k with
  | fixed => cases k <;> contradiction
  | tap => cases k <;> contradiction
  | join l r _ ps left right =>
    obtain ⟨t,lt,a,b,aux⟩ := ready
    cases k with
    | zero =>
      rcases List.mem_append.mp mem with direct|below
      · exact Nat.lt_of_le_of_lt (aux _ direct) lt
      rcases List.mem_append.mp below with h|h
      · exact Nat.lt_trans (left a h) lt
      exact Nat.lt_trans (right b h) lt
    | succ k =>
      rcases List.mem_append.mp mem with h|h
      · have := left a h; omega
      have := right b h; omega

theorem audible {moved : P → Prop} (same : x.frame = y.frame)
    (equal : x.tape k = y.tape k) (change : x.Rift moved y) :
    changed moved (x.taps ++ x.mute k) := by
  induction x generalizing y k with
  | fixed => contradiction
  | tap p ps =>
    rcases change with now | ⟨q,m,c⟩
    · exact ⟨p,List.mem_append_left _ List.mem_cons_self,now⟩
    exact ⟨q,List.mem_append_left _ (List.mem_cons_of_mem p m),c⟩
  | join l r a ps left right =>
    cases y with
    | join u v b qs =>
      simp only [frame,join.injEq] at same
      have step (i : Nat) (bridge : l.mute i ++ r.mute i ⊆ (join l r a ps).mute k)
          (lh : l.tape i = u.tape i) (rh : r.tape i = v.tape i)
          (why : l.Rift moved u ∨ r.Rift moved v) :
          changed moved ((join l r a ps).taps ++ (join l r a ps).mute k) := by
        rcases why with first|second
        · obtain ⟨p,mem,h⟩ := left same.1 lh first
          refine ⟨p,?_,h⟩
          rcases List.mem_append.mp mem with seen|muted
          · exact List.mem_append_left _ (List.mem_append_left _ seen)
          exact List.mem_append_right _ (bridge (List.mem_append_left _ muted))
        obtain ⟨p,mem,h⟩ := right same.2.1 rh second
        refine ⟨p,?_,h⟩
        rcases List.mem_append.mp mem with seen|muted
        · exact List.mem_append_left _ (List.mem_append_right _ seen)
        exact List.mem_append_right _ (bridge (List.mem_append_right _ muted))
      cases k with
      | zero =>
        rcases change with ⟨_,p,mem,h⟩|why
        · exact ⟨p,List.mem_append_right _ (List.mem_append_left _ mem),h⟩
        have nil (z : Tree P A) : z.tape 0 = [] := by cases z <;> rfl
        exact step 0 (fun _ h => List.mem_append_right _ h)
          ((nil l).trans (nil u).symm) ((nil r).trans (nil v).symm) why
      | succ i =>
        obtain ⟨eq,rest⟩ := List.cons.inj equal
        have len : (l.tape i).length = (u.tape i).length := by
          rw [tape_length,tape_length,← frame_joins,← frame_joins u,same.1]
        obtain ⟨lh,rh⟩ := List.append_inj rest len
        exact step i (List.Subset.refl _) lh rh (change.resolve_left fun h => h.1 eq)
    | _ => contradiction

end Accelerando.Cone.Tree
