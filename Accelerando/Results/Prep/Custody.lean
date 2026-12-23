import Accelerando.Results.Prep.Tract

namespace Accelerando.Prep
open AArch64 (Memory write)
open AArch64.Shove
open AArch64.Extend (State)
open AArch64.Stencil (File qload)

/-- What a vector register holds. Rows count from the first row of the lap. -/
inductive Lane where
  | raw (row col : Nat)       -- sixteen source bytes
  | wide (row col : Nat)      -- eight pixels as sixteen answer bytes

/-- A lap in progress. X0, X1 and X2 are destination, source and pitch. -/
structure Custody where
  row : Nat := 0                              -- rows the source pointer has passed
  dst : Nat := 0                              -- bytes the destination pointer has passed
  v : Nat → Option Lane := fun _ => none
  done : List Nat := []                       -- lap offsets of the 16-byte stores

namespace Custody
variable (c : Custody)

def hold (r : Nat) (l : Lane) : Custody :=
  {c with v := fun j => if j = r then some l else c.v j}

def widen (first d n k : Nat) : Option Custody :=
  match c.v n with
  | some (.raw r col) => if k = 4 then some (c.hold d (.wide r (col+first))) else none
  | _ => none

/-- Only the answer for the addressed bytes may be stored. -/
def store (rows a n off : Nat) : Option Custody :=
  match c.v a with
  | some (.wide r col) =>
    if n = 0 ∧ r < rows ∧ col + 8 ≤ 64 ∧ 128*r + 2*col = c.dst + 16*off then
      some {c with done := (c.dst + 16*off) :: c.done} else none
  | _ => none

def step (rows : Nat) : Insn → Option Custody
  | .ldp a b n off =>
    if n = 1 ∧ c.row < rows ∧ 16*off + 32 ≤ 64 then
      some ((c.hold a (.raw c.row (16*off))).hold b (.raw c.row (16*off+16))) else none
  | .ushll d n k => c.widen 0 d n k
  | .ushll2 d n k => c.widen 8 d n k
  | .str a n off => c.store rows a n off
  | .stp a b n off => (c.store rows a n off).bind (·.store rows b n (off+1))
  | .plus d n m => if d = 1 ∧ n = 1 ∧ m = 2 then some {c with row := c.row+1} else none
  | .add d n k => if d = 0 ∧ n = 0 then some {c with dst := c.dst+k} else none
  | _ => none

def Complete (rows : Nat) : Prop :=
  c.row = rows ∧ c.dst = 128*rows ∧ ∀ k < 8*rows, 16*k ∈ c.done

instance (rows : Nat) : Decidable (c.Complete rows) := by unfold Complete; infer_instance

end Custody

/-- A lap of whole rows: each store holds the answer for its address
    and together the stores cover the lap's output. -/
def Audited (rows : Nat) (body : List Insn) : Prop :=
  match body.foldlM (·.step rows) ({} : Custody) with
  | some c => c.Complete rows
  | none => False

instance (rows : Nat) (body : List Insn) : Decidable (Audited rows body) := by
  unfold Audited; split <;> infer_instance

def Lane.bytes (t : Tract) (old : Memory) (y : Nat) : Lane → Memory
  | .raw r col => qload old (t.p + (y+r)*t.s + col) 16
  | .wide r col => shove (fun k => old (t.p + (y+r)*t.s + (col+k))) 0 4

/-- The machine agrees with the custody of a lap whose first row is y.
    Pointers wrap: the source pointer is dead after the last row. -/
structure Holds (t : Tract) (old : Memory) (y : Nat) (c : Custody) (s : State) : Prop where
  src : s.reg.num 1 = (t.p + (y+c.row)*t.s) % 2^64
  dst : s.reg.num 0 = (t.d + 128*y + c.dst) % 2^64
  pitch : s.reg.num 2 = t.s
  lanes : ∀ r l, c.v r = some l → s.reg.v r = l.bytes t old y
  frame : ∀ a, a < t.d ∨ t.d + 8192 ≤ a → s.mem a = old a
  past : ∀ j < 128*y, s.mem (t.d + j) = t.answer old j
  done : ∀ e ∈ c.done, ∀ i < 16, s.mem (t.d + 128*y + e + i) = t.answer old (128*y + e + i)

variable {t : Tract} {old : Memory} {y rows : Nat} {c c' : Custody} {s : State}

private theorem held {f : File} {d : Nat} {l : Lane} {w : Memory}
    (lanes : ∀ r l, c.v r = some l → f.v r = l.bytes t old y) (e : w = l.bytes t old y) :
    ∀ r l', (c.hold d l).v r = some l' → (f.setV d w).v r = l'.bytes t old y := by
  intro r l' got
  change (if r = d then some l else c.v r) = some l' at got
  show (if r = d then w else f.v r) = _
  by_cases same : r = d
  · rw [if_pos same] at got ⊢
    rw [e,Option.some.inj got]
  · rw [if_neg same] at got ⊢
    exact lanes r l' got

private theorem source (h : Holds t old y c s) {r col : Nat} (row : y + r < 64)
    (fit : col + 16 ≤ 64) :
    qload s.mem (t.p + (y+r)*t.s + col) 16 = qload old (t.p + (y+r)*t.s + col) 16 := by
  funext i
  by_cases small : i < 16
  · simp only [qload,if_pos small]
    have last := t.row_end row
    have apart := t.apart
    exact h.frame _ (by omega)
  · simp only [qload,if_neg small]

private theorem flare (m : Memory) (a first : Nat) (fit : first + 8 ≤ 16) :
    shove (qload m a 16) first 4 = shove (fun k => m (a + (first + k))) 0 4 := by
  funext i
  by_cases small : i < 16
  · have inside : first + i/2 < 16 := by omega
    simp only [shove,if_pos small,qload,if_pos inside,Nat.zero_add]
  · simp only [shove,if_neg small]

private theorem wide_bytes (t : Tract) (old : Memory) (y : Nat) {r col k : Nat}
    (fit : col + 8 ≤ 64) (small : k < 16) :
    (Lane.wide r col).bytes t old y k = t.answer old (128*(y+r) + 2*col + k) := by
  rw [t.answer_at old (show col + k/2 < 64 by omega)]
  simp only [Lane.bytes,shove,if_pos small,Nat.zero_add,Nat.reducePow]

private theorem widened {first d n k : Nat} (fit : first + 8 ≤ 16)
    (ok : c.widen first d n k = some c') (h : Holds t old y c s) :
    Holds t old y c' {s with reg := s.reg.setV d (shove (s.reg.v n) first k)} := by
  unfold Custody.widen at ok
  split at ok
  · rename_i r col got
    split at ok
    · rename_i four
      subst four
      cases ok
      refine ⟨h.src,h.dst,h.pitch,held h.lanes ?_,h.frame,h.past,h.done⟩
      rw [h.lanes n _ got]
      simp only [Lane.bytes]
      rw [flare _ _ _ fit]
      simp only [Nat.add_assoc]
    · cases ok
  · cases ok

private theorem stored {a n off spot : Nat} (fits : y + rows ≤ 64)
    (ok : c.store rows a n off = some c') (h : Holds t old y c s)
    (here : spot = s.reg.num n + 16*off) :
    (∀ i < 16, t.rights.write (spot + i)) ∧
      Holds t old y c' {s with mem := write s.mem spot 16 (s.reg.v a)} := by
  subst here
  unfold Custody.store at ok
  split at ok
  · rename_i r col got
    split at ok
    · rename_i fact
      obtain ⟨rfl,low,fit,place⟩ := fact
      cases ok
      have room := t.room
      have base : s.reg.num 0 + 16*off = t.d + 128*y + (c.dst + 16*off) := by
        rw [h.dst]; omega
      have value : ∀ k < 16, s.reg.v a k = t.answer old (128*y + (c.dst + 16*off) + k) := by
        intro k small
        rw [h.lanes a _ got,wide_bytes t old y fit small]
        congr 1; omega
      refine ⟨fun i small => ?_,h.src,h.dst,h.pitch,h.lanes,fun x out => ?_,fun j early => ?_,
        fun e mem i small => ?_⟩
      · show t.d ≤ s.reg.num 0 + 16*off + i ∧ s.reg.num 0 + 16*off + i < t.d + 8192
        omega
      · show write s.mem (s.reg.num 0 + 16*off) 16 (s.reg.v a) x = old x
        rw [base,write,if_neg (by omega)]
        exact h.frame x out
      · show write s.mem (s.reg.num 0 + 16*off) 16 (s.reg.v a) (t.d + j) = t.answer old j
        rw [base,write,if_neg (by omega)]
        exact h.past j early
      · show write s.mem (s.reg.num 0 + 16*off) 16 (s.reg.v a) (t.d + 128*y + e + i) = _
        rw [base,write]
        split
        · rw [value _ (by omega)]
          congr 1; omega
        · cases List.mem_cons.mp mem with
          | inl same => omega
          | inr before => exact h.done e before i small
    · cases ok
  · cases ok

/-- One instruction, checked symbolically, is permitted and keeps the
    custody. X3 and above are untouched. -/
theorem Custody.sound (fits : y + rows ≤ 64) {i : Insn} (ok : c.step rows i = some c')
    (h : Holds t old y c s) :
    permits t.rights s i ∧ Holds t old y c' (eval s i) ∧
      ∀ j, 3 ≤ j → (eval s i).reg.x j = s.reg.x j := by
  cases i with
  | ldp a b n off =>
    simp only [Custody.step] at ok
    split at ok
    · rename_i fact
      obtain ⟨rfl,low,fit⟩ := fact
      cases ok
      have row : y + c.row < 64 := by omega
      have last := t.row_end row
      have room := t.room
      have base : s.reg.num 1 = t.p + (y+c.row)*t.s := by
        rw [h.src]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fun i small => ?_,
        ⟨h.src,h.dst,h.pitch,held (held h.lanes ?_) ?_,h.frame,h.past,h.done⟩,fun _ _ => rfl⟩
      · show ∃ r, r < 64 ∧ t.p + r*t.s ≤ s.reg.num 1 + 16*off + i ∧
          s.reg.num 1 + 16*off + i < t.p + r*t.s + 64
        exact ⟨_,row,by omega,by omega⟩
      · show qload s.mem (s.reg.num 1 + 16*off) 16 = qload old (t.p + (y+c.row)*t.s + 16*off) 16
        rw [base]
        exact source h row (by omega)
      · show qload s.mem (s.reg.num 1 + 16*off + 16) 16 =
          qload old (t.p + (y+c.row)*t.s + (16*off+16)) 16
        rw [base,Nat.add_assoc]
        exact source h row (by omega)
    · cases ok
  | ushll d n k => exact ⟨trivial,widened (by decide) ok h,fun _ _ => rfl⟩
  | ushll2 d n k => exact ⟨trivial,widened (by decide) ok h,fun _ _ => rfl⟩
  | str a n off => exact ⟨(stored fits ok h rfl).1,(stored fits ok h rfl).2,fun _ _ => rfl⟩
  | stp a b n off =>
    obtain ⟨c1,first,second⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨low,h1⟩ := stored fits first h rfl
    obtain ⟨high,h2⟩ := stored (spot := s.reg.num n + 16*off + 16) fits second h1
      (show _ = s.reg.num n + 16*(off+1) by omega)
    refine ⟨fun i small => ?_,h2,fun _ _ => rfl⟩
    by_cases first : i < 16
    · exact low i first
    · have := high (i-16) (by omega)
      rwa [show s.reg.num n + 16*off + 16 + (i-16) = s.reg.num n + 16*off + i by omega] at this
  | plus d n m =>
    simp only [Custody.step] at ok
    split at ok
    · rename_i fact
      obtain ⟨rfl,rfl,rfl⟩ := fact
      cases ok
      have turn : (y + (c.row+1))*t.s = (y+c.row)*t.s + t.s := by
        rw [← Nat.add_assoc,Nat.add_one_mul]
      refine ⟨trivial,⟨?_,?_,?_,h.lanes,h.frame,h.past,h.done⟩,fun j big => ?_⟩
      · show (s.reg.setX 1 _).num 1 = (t.p + (y + (c.row+1))*t.s) % 2^64
        rw [File.num_setX,if_pos rfl,BitVec.toNat_ofNat,h.src,h.pitch,turn]
        omega
      · show (s.reg.setX 1 _).num 0 = _
        rw [File.num_setX,if_neg (by decide)]
        exact h.dst
      · show (s.reg.setX 1 _).num 2 = _
        rw [File.num_setX,if_neg (by decide)]
        exact h.pitch
      · show (if j = 1 then _ else s.reg.x j) = _
        rw [if_neg (by omega)]
    · cases ok
  | add d n k =>
    simp only [Custody.step] at ok
    split at ok
    · rename_i fact
      obtain ⟨rfl,rfl⟩ := fact
      cases ok
      refine ⟨trivial,⟨?_,?_,?_,h.lanes,h.frame,h.past,h.done⟩,fun j big => ?_⟩
      · show (s.reg.setX 0 _).num 1 = _
        rw [File.num_setX,if_neg (by decide)]
        exact h.src
      · show (s.reg.setX 0 _).num 0 = (t.d + 128*y + (c.dst+k)) % 2^64
        rw [File.num_setX,if_pos rfl,BitVec.toNat_ofNat,h.dst]
        omega
      · show (s.reg.setX 0 _).num 2 = _
        rw [File.num_setX,if_neg (by decide)]
        exact h.pitch
      · show (if j = 0 then _ else s.reg.x j) = _
        rw [if_neg (by omega)]
    · cases ok
  | movz | subs | bne | ret => cases ok

theorem Holds.finish (h : Holds t old y c s) (full : c.Complete rows) :
    Holds t old (y+rows) {} s := by
  obtain ⟨row,dst,cover⟩ := full
  refine ⟨?_,?_,h.pitch,fun _ _ no => (by cases no),h.frame,fun j lt => ?_,
    fun _ no => (by cases no)⟩
  · have src := h.src
    rw [row] at src
    exact src
  · show s.reg.num 0 = (t.d + 128*(y+rows) + 0) % 2^64
    rw [h.dst,dst]
    congr 1; omega
  · by_cases early : j < 128*y
    · exact h.past j early
    · have mem := cover ((j-128*y)/16) (by omega)
      have got := h.done _ mem ((j-128*y)%16) (Nat.mod_lt _ (by decide))
      rwa [show t.d + 128*y + 16*((j-128*y)/16) + (j-128*y)%16 = t.d + j by omega,
        show 128*y + 16*((j-128*y)/16) + (j-128*y)%16 = j by omega] at got

theorem Holds.enter (d : s.reg.num 0 = t.d) (p : s.reg.num 1 = t.p) (pitch : s.reg.num 2 = t.s) :
    Holds t s.mem 0 {} s := by
  have room := t.room
  refine ⟨?_,?_,pitch,fun _ _ no => (by cases no),fun _ _ => rfl,fun _ no => (by omega),
    fun _ no => (by cases no)⟩
  · show s.reg.num 1 = (t.p + (0+0)*t.s) % 2^64
    rw [p,Nat.add_zero,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  · show s.reg.num 0 = (t.d + 128*0 + 0) % 2^64
    rw [d]
    omega

/-- Nothing outside X0–X2, the vectors and memory is in custody. -/
theorem Holds.transfer (h : Holds t old y c s) {u : State} (x : ∀ j < 3, u.reg.x j = s.reg.x j)
    (v : u.reg.v = s.reg.v) (mem : u.mem = s.mem) : Holds t old y c u := by
  refine ⟨?_,?_,?_,v ▸ h.lanes,mem ▸ h.frame,mem ▸ h.past,mem ▸ h.done⟩
  · unfold File.num
    rw [x 1 (by decide)]
    exact h.src
  · unfold File.num
    rw [x 0 (by decide)]
    exact h.dst
  · unfold File.num
    rw [x 2 (by decide)]
    exact h.pitch

theorem Custody.walk (fits : y + rows ≤ 64) {code : List Insn}
    (ran : code.foldlM (·.step rows) c = some c') (h : Holds t old y c s) :
    (cpu t.rights).Safe s code ∧ Holds t old y c' (code.foldl eval s) ∧
      ∀ j, 3 ≤ j → (code.foldl eval s).reg.x j = s.reg.x j := by
  induction code generalizing c s with
  | nil =>
    obtain rfl : c = c' := Option.some.inj ran
    exact ⟨trivial,h,fun _ _ => rfl⟩
  | cons i rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨c1,first,later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨may,h1,keep⟩ := Custody.sound fits first h
    obtain ⟨safe,h2,kept⟩ := ih later h1
    exact ⟨⟨may,safe⟩,h2,fun j big => (kept j big).trans (keep j big)⟩

/-- An audited body runs one lap from any row with room below it. -/
theorem Audited.lap {body : List Insn} (ok : Audited rows body) (fits : y + rows ≤ 64)
    (h : Holds t old y {} s) :
    (cpu t.rights).Safe s body ∧ Holds t old (y+rows) {} (body.foldl eval s) ∧
      ∀ j, 3 ≤ j → (body.foldl eval s).reg.x j = s.reg.x j := by
  unfold Audited at ok
  split at ok
  · rename_i final ran
    obtain ⟨safe,done,kept⟩ := Custody.walk fits ran h
    exact ⟨safe,done.finish ok,kept⟩
  · exact ok.elim

/-- Checked code that leaves both pointers where a lap expects them. -/
def Inert (rows : Nat) (code : List Insn) : Prop :=
  match code.foldlM (·.step rows) ({} : Custody) with
  | some c => c.row = 0 ∧ c.dst = 0
  | none => False

instance (rows : Nat) (code : List Insn) : Decidable (Inert rows code) := by
  unfold Inert; split <;> infer_instance

theorem Inert.pass {code : List Insn} (ok : Inert rows code) (fits : y + rows ≤ 64)
    (h : Holds t old y {} s) :
    (cpu t.rights).Safe s code ∧ Holds t old y {} (code.foldl eval s) := by
  unfold Inert at ok
  split at ok
  · rename_i final ran
    obtain ⟨safe,held,-⟩ := Custody.walk fits ran h
    have src := held.src
    have dst := held.dst
    rw [ok.1] at src
    rw [ok.2] at dst
    exact ⟨safe,src,dst,held.pitch,fun _ _ no => (by cases no),held.frame,held.past,
      fun _ no => (by cases no)⟩
  · exact ok.elim

end Accelerando.Prep
