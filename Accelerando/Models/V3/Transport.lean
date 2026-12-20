import Accelerando.Models.V3.Shadow

namespace Accelerando.V3.Anvil
open AArch64.Anvil

variable {n d i : Nat} {t : Table n} {x : Scalar.Input n} {S A B : Type}
    {r : File S} {a : File Nat} {s : Terms n 8 (BitVec 8) S A} {m : Issue}

def Table.carries (t : Table n) (i : Nat) (es : List (Op n)) :=
  ∀ j e, es[j]? = some e → t.events[i+j]? = some e

theorem Table.carries.step {e : Op n} {es : List (Op n)} (h : t.carries i (e::es)) :
    t.events[i]? = some e ∧ t.carries (i+1) es := by
  refine ⟨h 0 e rfl,?_⟩
  intro j a hit
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact h (j+1) a hit

abbrev Machine (n : Nat) (S A B : Type) := Code n 8 (BitVec 8) S A B

structure Paid (t : Table n) (q : Scalar.Rival n S A B) (x : Scalar.Input n)
    (d i : Nat) : Prop where
  reads : q.served x t.served
  choices : (q.path x).length ≤ unspent t.choices i
  deadline : (q.output x).ready t.reply ≤ d

theorem transport {finish : Nat} (placed : (backend m).Run t.path t.slots finish)
    (p : Machine n S A B) (values : Shadow t x r a s)
    (stream : t.carries i (run x p r).path)
    (valid : t.allows d i a (run x p r).path) :
    Paid t (lower p i s) x d i := by
  induction p generalizing i r a s with
  | ret reg =>
    refine ⟨values.reads _,Nat.zero_le _,?_⟩
    exact Nat.le_trans (values.time reg) (valid.1 _ List.mem_cons_self)
  | load g next ih =>
    obtain ⟨ev,later⟩ := stream.step
    have tail := ih (values.probe g ev valid.1) later valid.2
    exact ⟨tail.reads,Nat.le_trans tail.choices (debit _ i).1,tail.deadline⟩
  | op g next ih =>
    have tail := ih (values.compute g valid.1) stream.step.2 valid.2
    exact ⟨tail.reads,Nat.le_trans tail.choices (debit _ i).1,tail.deadline⟩
  | fuse g next ih =>
    have tail := ih (values.fuse g valid.1) stream.step.2 valid.2
    exact ⟨tail.reads,Nat.le_trans tail.choices (debit _ i).1,tail.deadline⟩
  | test reg other pick next ih =>
    obtain ⟨ev,later⟩ := stream.step
    have tail := ih (pick (r reg) (r other)) values later valid.2
    simp only [lower]
    constructor
    · rw [Spur.Program.served,values.values reg,values.values other]
      exact ⟨values.reads _,values.reads _,tail.reads⟩
    · simp only [Spur.Program.path,values.values reg,values.values other,List.length_append]
      have count := tail.choices
      have credit := debit t.choices i
      by_cases active : ((s reg).live || (s other).live) = true
      · have late : 4 ≤ t.issued i := by
          rcases Bool.or_eq_true_iff.mp active with l|r
          · exact Nat.le_trans ((s reg).floor t.reply l)
              (Nat.le_trans (values.time reg) (valid.1 _ List.mem_cons_self))
          exact Nat.le_trans ((s other).floor t.reply r)
            (Nat.le_trans (values.time other) (valid.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have := credit.2 (claim placed ev rfl late)
        simp only [if_pos active,List.length_cons,List.length_nil]
        omega
      simp only [if_neg active,List.length_nil,Nat.zero_add]
      exact Nat.le_trans count credit.1
    rw [Spur.Program.output,values.values reg,values.values other]
    exact tail.deadline

theorem execute {finish : Nat} {p : Machine n S A B} {plan : Scalar.Plan}
    (placed : (backend m).Run (Table.path ⟨(run x p r).path,plan⟩) plan finish)
    (valid : Table.allows ⟨(run x p r).path,plan⟩ d 0 (fun _ => 0) (run x p r).path) :
    Paid ⟨(run x p r).path,plan⟩ (compile p r) x d 0 := by
  let t : Table n := ⟨(run x p r).path,plan⟩
  have init : Shadow (A := A) t x r (fun _ => 0) (Spur.Expr.lit ∘ r) :=
    ⟨fun _ => rfl,fun _ => trivial,fun _ => Nat.le_refl _⟩
  have same : t.carries 0 (run x p r).path := fun j _ hit => by rw [Nat.zero_add]; exact hit
  exact transport placed p init same valid

theorem Paid.count {q : Scalar.Rival n S A B}
    (paid : Paid t q x d i) (placed : (backend m).Run t.path t.slots d) :
    (q.path x).length ≤ (d-4)*3 :=
  Nat.le_trans paid.choices (Nat.le_trans (List.length_filter_le _ _) (tickets placed))

theorem passes {p : Machine n S A B}
    (small : n ≤ 16) (mass : 2^d < Scalar.demand m n)
    (h : meets m (run x p r).path d) :
    ∃ u, (compile p r).Deficit x d ((d-4)*3) u := by
  obtain ⟨plan,placed,valid⟩ := h
  let t : Table n := ⟨(run x p r).path,plan⟩
  have endAt : Paid t (compile p r) x d 0 := execute placed valid
  exact ⟨_,Scalar.deficit small mass placed t.fits endAt.reads (endAt.count placed) endAt.deadline⟩

/-- Only the actual interpreter and actual calendar occur in the
    statement. In particular no influence or control ledger is assumed. -/
theorem excludes [Inhabited A] [Inhabited B] {f h : Nat} {Y : Type}
    (hint : Census.Code A h) (fan : Census.Code B f)
    {target : Scalar.Input n → Y} (recover : Puncture.Recovers target)
    (p : Machine n S A B) (initial : File S) (answer : S → Y)
    (correct : ∀ x, answer (run x p initial).value = target x)
    (small : n ≤ 16) (mass : 2^d < Scalar.demand m n)
    (short : f^((d-4)*3)*h^(n-2) < 256^8) :
    ∃ x, ¬ meets m (run x p initial).path d := by
  have ok (x) : answer ((compile p initial).run x) = target x := by
    rw [AArch64.Anvil.correct,correct]
  exact Classical.not_forall.mp (fun hits =>
    Scalar.blocks hint fan recover answer ok short (fun x => passes small mass (hits x)))

end Accelerando.V3.Anvil
