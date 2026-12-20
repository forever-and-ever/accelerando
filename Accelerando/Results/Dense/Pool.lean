import Accelerando.Results.Dense.Calendar

namespace Accelerando.Dense
open AArch64.Panel Joint V3.Weave

/-- Every slot in a call has a name (stage and dynamic occurrence).
    Use three calls, even when the panel count is divisible by three. -/
def tickets (φ : Phase) (n : Nat) :=
  (stream φ n).order.map (false,·) ++ (stream φ n).order.map (true,·)

def origins (n : Nat) := [0,n,2*n]

def pool (φ : Phase) (n : Nat) : Loom (Nat × Bool × Id) V3.Unit :=
  ⟨(origins n).flatMap fun base => (tickets φ n).map (base,·),
    fun (base,exec,i) =>
      if exec then (marks φ base i).issue
      else (stream φ n).frame.dispatch (marks φ base) i⟩

def train (φ : Phase) (n : Nat) :=
  ((origins n).map (marks φ)).map (stream φ n).frame.plan

theorem pool_plan (φ : Phase) (n : Nat) : (pool φ n).plan = (train φ n).flatten := by
  simp only [pool,Loom.plan,tickets,train,origins,Joint.Frame.plan,List.flatMap_cons,
    List.flatMap_nil,List.map_append,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.map_map,Function.comp_def]
  rfl

theorem tickets_unique (φ : Phase) (n : Nat) : (tickets φ n).Nodup := by
  refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ((unique_order φ n).imp ?_),
    List.pairwise_map.mpr ((unique_order φ n).imp ?_),?_⟩
  · intro a b ne eq; exact ne (congrArg Prod.snd eq)
  · intro a b ne eq; exact ne (congrArg Prod.snd eq)
  simp

theorem pool_unique (φ : Phase) {n : Nat} (pos : 0 < n) : (pool φ n).keys.Nodup := by
  have distinct : (origins n).Nodup := by simp [origins]; omega
  rw [List.Nodup,pool,List.pairwise_flatMap]
  refine ⟨fun base _ => List.pairwise_map.mpr ((tickets_unique φ n).imp ?_),distinct.imp ?_⟩
  · intro a b ne eq; exact ne (congrArg Prod.snd eq)
  intro _ _ ne x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq)

theorem in_pool (φ : Phase) {n a p : Nat} {b : Bool} {v : Part}
    (mem : (a,b,p,v) ∈ (pool φ n).keys) :
    a ∈ origins n ∧ p < n ∧ live (p == 0) (p+1 == n) v := by
  cases b <;> simpa [pool,List.mem_flatMap,tickets,occurrence] using mem

def shifted (x : Nat × Bool × Id) := (x.1+x.2.2.1,x.2.1,x.2.2.2)

theorem shift_inj {φ : Phase} {n : Nat} (x : Nat × Bool × Id) (hx : x ∈ (pool φ n).keys)
    (y : Nat × Bool × Id) (hy : y ∈ (pool φ n).keys) (eq : shifted x = shifted y) :
    x = y := by
  obtain ⟨a,b,p,v⟩ := x
  obtain ⟨c,d,q,w⟩ := y
  obtain ⟨ha,hp,_⟩ := in_pool φ hx
  obtain ⟨hc,hq,_⟩ := in_pool φ hy
  simp only [shifted,Prod.mk.injEq] at eq
  obtain ⟨off,rfl,rfl⟩ := eq
  simp [origins] at ha hc
  have : a = c := by omega
  subst c
  rw [Nat.add_left_cancel off]

/-- Only service uses the virtual column. Dispatch always follows
    the instruction in its actual program position. -/
def tag (φ : Phase) : Nat × Bool × Part →
    (Nat × Bool × Part) ⊕ (Nat × AArch64.Panel.Name)
  | (p,true,.beat k i) =>
    let z := 32*p + column φ k i
    .inr (z/24,k,z%24)
  | x => .inl x

private theorem location (φ : Phase) (k : Kind) {p i : Nat} (lt : i < 32) :
    (32*p + column φ k i)/32 = p := by
  have := same_line φ k i
  omega

private theorem tag_inj (φ : Phase) {x y : Nat × Bool × Part}
    (okx : live true true x.2.2) (oky : live true true y.2.2)
    (eq : tag φ x = tag φ y) : x = y := by
  unfold tag at eq
  split at eq <;> split at eq
  all_goals try solve | contradiction | exact Sum.inl.inj eq
  next _ p k i _ q l j =>
    simp only [Sum.inr.injEq,Prod.mk.injEq] at eq
    obtain ⟨a,rfl,b⟩ := eq
    have same : 32*p + column φ k i = 32*q + column φ k j := by omega
    have first := location φ k (p := p) (i := i) okx
    have second := location φ k (p := q) (i := j) oky
    rw [same,second] at first
    subst q
    rw [column_inj φ k i j (Nat.add_left_cancel same)]

private theorem always {a b : Bool} {v : Part} (h : live a b v) : live true true v := by
  cases v <;> simp [live] at h ⊢ <;> assumption

private theorem booked {φ : Phase} {n : Nat} (x : Nat × Bool × Id) (hx : x ∈ (pool φ n).keys) :
    tag φ (shifted x) ∈ (calendar n).keys := by
  obtain ⟨a,b,p,v⟩ := x
  obtain ⟨ha,hp,ok⟩ := in_pool φ hx
  have full := always ok
  have inside : a+p < 3*n := by simp [origins] at ha; omega
  have head : v ∈ parts sweep true true := (parts_mem ..).mpr full
  cases b with
  | false =>
    change Sum.inl (a+p,false,v) ∈ _
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact Loom.key_repeat.mpr ⟨inside,List.mem_append_left _ (List.mem_map_of_mem head)⟩
  | true =>
    cases v with
    | beat k i =>
      let z := 32*(a+p)+column φ k i
      have atPanel : z/32 = a+p := location _ _ full
      have lt : z/24 < 4*n := by omega
      apply List.mem_append_right
      apply List.mem_map_of_mem
      exact Loom.key_repeat.mpr ⟨lt,fabric_mem k (Nat.mod_lt _ (by decide))⟩
    | _ =>
      apply List.mem_append_left
      apply List.mem_map_of_mem
      apply Loom.key_repeat.mpr
      refine ⟨inside,List.mem_append_right _ (List.mem_map_of_mem ?_)⟩
      all_goals simp [parts,live] at full ⊢ <;> omega

private theorem tiled (k : Kind) (z : Nat) :
    serviceSlot k z =
    {(serviceSlot k (z%24)) with start := z/24*16 + (serviceSlot k (z%24)).start} := by
  have h8 : z%24%8 = z%8 := by omega
  have h6 : z%24%6 = z%6 := by omega
  have h2 : z%24%2 = z%2 := by omega
  cases k <;> simp [serviceSlot,time,service,h2,h6,h8] <;> omega

private theorem equal_slot (φ : Phase) (n : Nat) (x : Nat × Bool × Id) :
    (pool φ n).slot x = (calendar n).slot (tag φ (shifted x)) := by
  obtain ⟨a,b,p,v⟩ := x
  cases b with
  | false =>
    change Slot.mk _ (V3.dispatch (operation φ (p,v)).form) = _
    rw [launch_form]
    rfl
  | true =>
    cases v with
    | beat k i => exact tiled k (32*(a+p)+column φ k i)
    | _ => rfl

theorem pooled (φ : Phase) {n : Nat} (pos : 0 < n) :
    Fits supply (footprint (.periodic (64*n)) (train φ n).flatten) := by
  rw [← pool_plan]
  apply Loom.embed (paid n) (fun x => tag φ (shifted x)) (pool_unique φ pos) booked
  · intro x hx y hy eq
    apply shift_inj x hx y hy
    exact tag_inj φ (always (in_pool φ hx).2.2) (always (in_pool φ hy).2.2) eq
  exact fun x _ => equal_slot φ n x

end Accelerando.Dense
