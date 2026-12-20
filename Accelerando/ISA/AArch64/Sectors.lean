import Accelerando.ISA.AArch64.Panel

namespace Accelerando.AArch64.Panel

/-- A single byte-addressed memory, including every possible alias.
    No source snapshots in the execution semantics. -/
structure File where
  mem : Memory
  q : Nat → Memory

abbrev Pointers := Nat → Nat

def File.define (s : File) (r : Nat) (value : Memory) :=
  {s with q := fun j => if j = r then value else s.q j}

def vector (v : Memory) : Memory := fun i => if i < 16 then v i else 0

def issue (ptr : Pointers) (s : File) : Block.Insn → File
  | .load .q r b off => s.define r (vector fun i => s.mem (ptr b + off + i))
  | .mix true op r a b => s.define r (vector fun i => Block.eval op (s.q a i) (s.q b i))
  | .store .q r b off => {s with mem := write s.mem (ptr b + off) 16 (s.q r)}
  | _ => s

def execute (ptr : Pointers) (code : Groups) (s : File) :=
  code.flatten.foldl (issue ptr) s

def access (ptr : Pointers) (n b off : Nat) :=
  off + 16 ≤ 16*n ∧ (ptr b + off)%16 = 0 ∧ ptr b + off + 16 ≤ 2^64

def legal (ptr : Pointers) (n : Nat) : Block.Insn → Prop
  | .load .q r b off => (b = 1 ∨ b = 2) ∧ allowed r ∧ access ptr n b off
  | .mix true _ r a b => allowed r ∧ a < 32 ∧ b < 32
  | .store .q r b off => b = 0 ∧ r < 32 ∧ access ptr n b off
  | _ => False

structure Region (ptr : Pointers) (n : Nat) : Prop where
  room : ∀ b ∈ [0,1,2], ptr b % 16 = 0 ∧ ptr b + 16*n ≤ 2^64
  separate : ∀ b ∈ [1,2], ptr 0 = ptr b ∨ ptr 0 + 16*n ≤ ptr b ∨ ptr b + 16*n ≤ ptr 0

variable {ptr : Pointers} {n : Nat} {old s : File} {m m' : Machine}

theorem Region.permits (reg : Region ptr n) {b i : Nat} (src : b ∈ [0,1,2]) (lt : i < n) :
    access ptr n b (16*i) := by
  have := reg.room b src
  unfold access; omega

def original (ptr : Pointers) (m : Memory) (b : Bool) (i : Nat) :=
  m (ptr (if b then 2 else 1) + i)

def meaning (ptr : Pointers) (m : Memory) (e : Expr) (j : Nat) :=
  e.eval Block.eval fun k => original ptr m k.1 (16*k.2+j)

def render (ptr : Pointers) (n : Nat) (m : Memory) (d : Deck) : Memory :=
  write m (ptr 0) (16*n) (d.run (original ptr m) (fun i => m (ptr 0+i)))

structure Agrees (ptr : Pointers) (n : Nat) (old : File) (m : Machine) (s : File) : Prop where
  registers : ∀ r t e, m.regs r = some (t,e) →
    r < 32 ∧ ∀ j < 16, s.q r j = meaning ptr old.mem e j
  data : s.mem = render ptr n old.mem m.deck
  preserved : ∀ r, 8 ≤ r → r < 16 → s.q r = old.q r

theorem start (ptr : Pointers) (n : Nat) (s : File) : Agrees ptr n s {} s := by
  refine ⟨by simp,?_,fun _ _ _ => rfl⟩
  funext j
  simp [render,write,Deck.run]
  intro h _
  rw [Nat.add_sub_of_le h]

private theorem gated {p : Prop} [Decidable p] {α : Type} {k : Unit → Option α} {v : α} :
    (guard (f := Option) p >>= k) = some v ↔ p ∧ k () = some v := by
  by_cases h : p
  · simp [guard,h]
  simp only [guard,h,false_and]
  exact iff_of_false (by exact nofun) (by exact nofun)

theorem Agrees.put (ok : Agrees ptr n old m s)
    {r : Nat} {tag : Name} {expr : Expr} (wrote : m.put r tag expr = some m')
    {v : Memory} (value : ∀ j < 16, v j = meaning ptr old.mem expr j) :
    allowed r ∧ Agrees ptr n old m' (s.define r (vector v)) := by
  simp only [Machine.put,gated,Option.pure_def,Option.some.injEq] at wrote
  obtain ⟨valid,rfl⟩ := wrote
  refine ⟨valid,?_,ok.data,?_⟩
  · intro a b e h
    by_cases eq : a = r
    · subst a
      simp only [if_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by unfold allowed at valid; omega,fun j h => by simp [File.define,vector,h,value j h]⟩
    simpa [File.define,eq] using ok.registers _ b e (by simpa [eq] using h)
  intro a lo hi
  have ne : a ≠ r := by unfold allowed at valid; omega
  simp [File.define,ne,ok.preserved a lo hi]

private theorem current (reg : Region ptr n) (ok : Agrees ptr n old m s)
    {i j b : Nat} (fromAB : b ∈ [1,2]) (lt : i < n) (small : j < 16)
    (unwritten : m.deck.output.lookup i = none) :
    s.mem (ptr b + 16*i + j) = old.mem (ptr b + (16*i+j)) := by
  rw [ok.data,render,write]
  rcases reg.separate b fromAB with alias | left | right
  · rw [alias,if_pos (by omega),Deck.run,
      show ptr b + 16*i + j - ptr b = 16*i+j by omega,
      show (16*i+j)/16 = i by omega,unwritten]
  · rw [if_neg (by omega),Nat.add_assoc]
  rw [if_neg (by omega),Nat.add_assoc]

theorem Agrees.loaded (reg : Region ptr n) (ok : Agrees ptr n old m s)
    {r b i : Nat} (lt : i < n) (h : m.load r b i = some m') :
    legal ptr n (.load .q r b (16*i)) ∧
    Agrees ptr n old m' (issue ptr s (.load .q r b (16*i))) := by
  simp only [Machine.load,gated,List.all_eq_true,bne_iff_ne] at h
  obtain ⟨ab,prior,wrote⟩ := h
  have src : b ∈ [1,2] := by simpa using ab
  have none : m.deck.output.lookup i = none :=
    List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr (prior p hp).symm
  have val : ∀ j < 16, s.mem (ptr b + 16*i+j) =
      meaning ptr old.mem (.read (b == 2,i)) j := by
    intro j small
    rw [current reg ok src lt small none]
    rcases ab with rfl | rfl <;> rfl
  have got := ok.put wrote val
  exact ⟨⟨ab,got.1,reg.permits (by simp; omega) lt⟩,got.2⟩

private theorem update {i : Nat} (lt : i < n) (e : Expr) (r : Memory)
    (value : ∀ j < 16, r j = meaning ptr old.mem e j) (d : Deck) :
    write (render ptr n old.mem d) (ptr 0+16*i) 16 r =
    render ptr n old.mem ⟨(.write,i)::d.order,(i,e)::d.output⟩ := by
  funext x
  by_cases hit : ptr 0 + 16*i ≤ x ∧ x < ptr 0 + 16*i + 16
  · rw [write,if_pos hit,render,write,if_pos (by omega),Deck.run]
    have lane : (x-ptr 0)/16 = i := by omega
    rw [lane,List.lookup_cons_self,value _ (by omega)]
    simp only [meaning,show (x-ptr 0)%16 = x-(ptr 0+16*i) by omega]
  rw [write,if_neg hit]
  unfold render write
  split
  · have neq : (x-ptr 0)/16 ≠ i := by omega
    simp [Deck.run,List.lookup_cons,beq_eq_false_iff_ne.mpr neq]
  rfl

theorem Agrees.stored (reg : Region ptr n) (ok : Agrees ptr n old m s)
    {r i : Nat} (lt : i < n) (h : m.store r i = some m') :
    legal ptr n (.store .q r 0 (16*i)) ∧
    Agrees ptr n old m' (issue ptr s (.store .q r 0 (16*i))) := by
  unfold Machine.store at h
  obtain ⟨⟨tag,e⟩,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,next⟩ := gated.mp h
  cases next
  obtain ⟨bound,value⟩ := ok.registers r tag e found
  refine ⟨⟨rfl,bound,reg.permits (by simp) lt⟩,ok.registers,?_,ok.preserved⟩
  simp only [issue,ok.data]
  exact update lt e _ value m.deck

theorem Agrees.next (reg : Region ptr n) (ok : Agrees ptr n old m s)
    {group : List Block.Insn} (h : m.next n group = some m') :
    (∀ op ∈ group, legal ptr n op) ∧
    Agrees ptr n old m' (group.foldl (issue ptr) s) := by
  unfold Machine.next at h
  split at h
  · rename_i x b p y c r
    rw [gated] at h
    obtain ⟨⟨div,lt,rfl,rfl⟩,pair⟩ := h
    obtain ⟨w,a,z⟩ := Option.bind_eq_some_iff.mp pair
    obtain ⟨one,t⟩ := ok.loaded reg (by omega) a
    obtain ⟨two,u⟩ := t.loaded reg lt z
    rw [show 16*(p/16+1) = p+16 by omega] at two u
    rw [show 16*(p/16) = p by omega] at one u
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨⟨one,two⟩,u⟩
  · rename_i op d x y
    obtain ⟨⟨a,u⟩,l,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,v⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,wrote⟩ := gated.mp h
    obtain ⟨bx,left⟩ := ok.registers _ _ _ l
    obtain ⟨by',right⟩ := ok.registers _ _ _ r
    have val : ∀ j < 16, Block.eval op (s.q x j) (s.q y j) =
        meaning ptr old.mem (.binary op u v) j := by
      intro j small
      rw [left j small,right j small]
      rfl
    have hit := ok.put wrote val
    exact ⟨by simpa only [List.mem_singleton,forall_eq] using
      (show legal ptr n (.mix true op d x y) from ⟨hit.1,bx,by'⟩),hit.2⟩
  · rename_i x p y r
    rw [gated] at h
    obtain ⟨⟨div,lt,rfl⟩,pair⟩ := h
    obtain ⟨w,a,z⟩ := Option.bind_eq_some_iff.mp pair
    obtain ⟨one,t⟩ := ok.stored reg (by omega) a
    obtain ⟨two,u⟩ := t.stored reg lt z
    rw [show 16*(p/16+1) = p+16 by omega] at two u
    rw [show 16*(p/16) = p by omega] at one u
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨⟨one,two⟩,u⟩
  contradiction

private theorem follow (reg : Region ptr n) (ok : Agrees ptr n old m s)
    {code : Groups} (h : code.foldlM (Machine.next n) m = some m') :
    (∀ op ∈ code.flatten, legal ptr n op) ∧ Agrees ptr n old m' (execute ptr code s) := by
  induction code generalizing m s with
  | nil =>
    cases h
    exact ⟨by simp,ok⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨t,first,last⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨one,step⟩ := ok.next reg first
    obtain ⟨two,done⟩ := ih step last
    simp only [List.flatten_cons,List.mem_append,execute,List.foldl_append]
    exact ⟨fun k h => h.elim (one k) (two k),done⟩

/-- The accepted summary describes actual sequential execution.
    The source data is read from the original memory only on the
    right hand side of this theorem, never in the interpreter. -/
theorem sound {code : Groups} {d : Deck} (parsed : summarize n code = some d)
    (reg : Region ptr n) (s : File) :
    (∀ op ∈ code.flatten, legal ptr n op) ∧
    (execute ptr code s).mem = render ptr n s.mem d ∧
    ∀ r, 8 ≤ r → r < 16 → (execute ptr code s).q r = s.q r := by
  unfold summarize at parsed
  obtain ⟨m,ran,h⟩ := Option.bind_eq_some_iff.mp parsed
  cases h
  obtain ⟨safe,endState⟩ := follow reg (start _ _ s) ran
  exact ⟨safe,endState.data,endState.preserved⟩

end Accelerando.AArch64.Panel
