import Accelerando.Results.Sieve.Function
import Accelerando.Schedule.Batch

namespace Accelerando.Sieve
open AArch64.Stencil V3.Conveyor Joint
open AArch64.Tile (Entry base)

variable {K : Type} {q : Slice} {b : Behavior Entry (List (Op K))} {s t : Entry}
  {ops : List (Op K)}

/-- No dependence on the witness's register names, instruction
    vocabulary, block layout, evaluation order or termination test. -/
def Accounts (q : Slice) (b : Behavior Entry (List (Op K))) :=
  ∀ s t ops, (contract q).pre s → b.returns s t ops →
    ∃ keys : List Nat, keys.length ≤ demand Op.reads ops ∧
      ∀ y : AArch64.Memory, (∀ i ∈ keys, sector 16 s.data i = sector 16 y i) →
        ∃ u, b.returns {s with data := y} u ops ∧ value t = value u

theorem mandatory (paid : Accounts q b) (right : Implements b (contract q))
    (legal : (contract q).pre s) (white : Scan.ascii q.p q.n s.data)
    (ran : b.returns s t ops) :
    q.sectors ≤ demand Op.reads ops := by
  obtain ⟨keys,room,replay⟩ := paid _ _ _ legal ran
  let sensitive := Scan.basis (w := 16) (by decide) (base := q.p)
    (hit := Scan.high) (of_decide_eq_true white) ⟨255,rfl⟩
    (fun i => decide (i = q.n)) (by simp)
  have need : DeterminesAt (sector 16) (Scan.ascii q.p q.n) s.data keys := by
    intro y same
    obtain ⟨u,also,eq⟩ := replay y same
    have left := (right.result legal ran).2.2
    have other : (contract q).pre {s with data := y} := legal
    have rhs := (right.result other also).2.2
    have : (Scan.ascii q.p q.n s.data).toNat = (Scan.ascii q.p q.n y).toNat :=
      left.symm.trans (eq.trans rhs)
    cases l : Scan.ascii q.p q.n s.data <;> cases r : Scan.ascii q.p q.n y <;>
      simp_all only [Bool.toNat_false,Bool.toNat_true,Nat.one_ne_zero]
  rw [← q.charged]
  exact Nat.le_trans (need.count sensitive.distinct sensitive.essential) room

def reads (z : List Insn) := demand Op.reads (z.map Insn.op)

theorem volume (q : Slice) : demand Op.reads (path q) = q.sectors := by
  have regular (n : Nat) : reads (List.replicate n turn).flatten = 12*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have plus (a b : List Insn) : reads (a++b) = reads a + reads b := by simp [reads,demand]
      rw [List.replicate_succ,List.flatten_cons,plus,ih,show reads turn = 12 by decide +kernel]
      omega
  have tail : reads (ending q.rest) = q.rest :=
    (show ∀ r : Fin 12, reads (ending r.val) = r.val by decide +kernel) ⟨_,q.small⟩
  unfold reads at regular tail
  simp only [path,trace,List.map_append,demand_append,regular,tail]
  exact q.shape.symm

/-- Exact-fit entry, loop and fringe. The constructed function is
    itself inside the class over which the lower bound quantifies. -/
theorem accounted (q : Slice) : Accounts q (function program) := by
  intro s t ops legal ran
  have ok := correct q
  cases ok.only legal ran
  refine ⟨sectors 16 q.p q.n,by rw [q.charged,volume]; exact Nat.le_refl _,?_⟩
  intro y same
  have eq : Scan.ascii q.p q.n s.data = Scan.ascii q.p q.n y := by
    have entry (i : Fin q.n) : s.data (q.p+i.val) = y (q.p+i.val) := by
      let a := q.p+i.val
      have cell := congrFun (same (a/16) ((mem_sectors (by decide : 0<16) _).mpr ⟨i,rfl⟩))
        (⟨a%16, Nat.mod_lt _ (by decide)⟩ : Fin 16)
      simpa only [sector, Nat.mul_comm (a/16), Nat.div_add_mod] using cell
    apply Bool.eq_iff_iff.mpr
    simp only [Scan.ascii,decide_eq_true_eq,Scan.miss,entry]
  have permit : (contract q).pre {s with data := y} := legal
  obtain ⟨u,tr,returned⟩ := (ok.total _ permit).2
  cases ok.only permit returned
  exact ⟨u,returned,(ok.result legal ran).2.2.trans
    ((congrArg Bool.toNat eq).trans (ok.result permit returned).2.2.symm)⟩

variable [DecidableEq K]

theorem lower (paid : Accounts q b) (right : Implements b (contract q))
    (legal : (contract q).pre s) (white : Scan.ascii q.p q.n s.data)
    (ran : b.returns s t ops) {period : Nat} {train : Train Port}
    (placed : Repeats supply ((clock K).lower ops) period train) :
    train.length * q.sectors ≤ period * 3 :=
  placed.capacity .read _ _ (fun _ => Nat.le_refl _)
    fun _ h => Nat.le_trans (mandatory paid right legal white ran) (service _ (placed.copies _ h))

/-- Each entry can select a different implementation over one
    unbounded name space. No common period is imposed on the scheduler. -/
structure Trial (K : Type) where
  slice : Slice
  code : Behavior Entry (List (Op K))
  admitted : Accounts slice code
  correct : Implements code (contract slice)
  input : Entry
  output : Entry
  ops : List (Op K)
  legal : (contract slice).pre input
  white : Scan.ascii slice.p slice.n input.data
  returned : code.returns input output ops

def Trial.jobs (x : Trial K) := (clock K).lower x.ops

theorem limit (xs : List (Trial K × Plan Port)) (busy : 0 < xs.length) (d : Nat)
    (ok : Batch supply (Trial.jobs ∘ Prod.fst) Prod.snd xs d) :
    (demand (fun x => x.1.slice.sectors) xs + 2)/3 + 3 ≤ d := by
  have h := ok.cut .read 3 3 (fun x => x.1.slice.sectors) (fun _ => Nat.le_refl _)
    (fun x _ => drain x.1.ops) (by
      intro x _ valid
      have count := mandatory x.1.admitted x.1.correct x.1.legal x.1.white x.1.returned
      exact Nat.le_trans count (service x.1.ops valid))
  have pos : 0 < demand (fun x => x.1.slice.sectors) xs := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have large : 176 ≤ x.1.slice.sectors := x.1.slice.large
      exact Nat.add_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 176) large) _
  omega

end Accelerando.Sieve
