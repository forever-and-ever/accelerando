import Accelerando.Bounds.Spool

namespace Accelerando.AArch64.Anvil
open Spur Mass

variable {n c i k b d : Nat} {V S A B Y : Type}
    {x y : Input n c V} {w : Weight n} {due : Ports → Nat}
    {s : Terms n c V S A} {z : Deck n c V S A} {r : File S}

structure Foldback (x y : Input n c V) (due : Ports → Nat) (w : Weight n)
    (q : Program n c V S Ports A B) (u : Program n c V S (Strip n) A B) : Prop where
  control : q.path x = u.path y
  serves : u.served y (face n c)
  output : Thread x y due w (q.output x) (u.output y)

theorem reduce (p : Code n c V S A B) (closed : Sealed p) (line : Ribbon x y due w s z)
    (values : holds s x r) (stock : Reel x y p r k)
    (paid : Funded w due k (loads i (run x p r).path)) (blank : S) :
    Foldback x y due w (lower p i s) (deal blank p k z) := by
  induction p generalizing k i s z r with
  | ret reg => exact ⟨rfl,(line reg).serves,line reg⟩
  | load g next ih =>
    rw [run,Execution.prepend,loads.read,Funded] at paid
    exact ih closed.2 (line.draw values closed.1 stock paid.1 blank)
      (values.load g i) stock.pop.2 paid.2
  | op g next ih =>
    rw [run,Execution.prepend,loads.op] at paid
    exact ih closed (line.op g) (values.op g) stock.op paid
  | fuse g next ih =>
    exact ih closed (line.fuse g) (values.fuse g) stock.fuse paid
  | test a b pick next ih =>
    have part := ih (pick (r a) (r b)) (closed _) (i := i+1) line values stock.test paid
    have align (j) : (z j).eval y = r j := (line j).eval.symm.trans (values j)
    constructor
    · simp only [lower,deal,Program.path,values a,values b,align,(line a).live,(line b).live,part.control]
    · simp only [deal,Program.served,align]
      exact ⟨(line a).serves,(line b).serves,part.serves⟩
    simp only [lower,deal,Program.output,values a,values b,align]
    exact part.output

theorem Once.result (p : Code n c V S A B) (closed : Sealed p) (h : Once p r x)
    (paid : Funded w due 0 (loads 0 (run x p r).path)) :
    Foldback x (tape p r x) due w (compile p r) (stream p r) := by
  have line : Ribbon (A := A) x (tape p r x) due w (Expr.lit ∘ r) (Expr.lit ∘ r) :=
    fun _ => ⟨rfl,rfl,trivial,trivial,by intro _ mem; contradiction⟩
  exact reduce p closed line (fun _ => rfl) h.reel paid (r 0)

/-- One interpretation across runs, even if the pricing is chosen
    independently for each input. Neither the tape permutation nor the
    price vector is a side message. -/
theorem overdrawn [Inhabited A] [Inhabited B] {f h : Nat}
    (data : Census.Code V b) (hint : Census.Code A h) (keys : Census.Code B f)
    (p : Code n c V S A B) (initial : File S) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p initial).value))
    (invariant : ∀ x y, (∀ j, ((List.finRange n).map (x j)).Perm ((List.finRange n).map (y j))) →
      answer (run x p initial).value = answer (run y p initial).value)
    (closed : Sealed p) {m : Nat} (read : Fin m → Input n c V)
    (unique : ∀ i j, read i = read j → i = j)
    (once : ∀ i, Once p initial (read i))
    (control : ∀ i, ((compile p initial).path (read i)).length ≤ k)
    (price : ∀ i, let x := read i
                  ∃ clock, ∃ weight : Weight n,
                    Funded weight clock 0 (loads 0 (run x p initial).path) ∧
                    ((compile p initial).output x).ready clock ≤ d ∧ 2^d < total weight) :
    m*b^c ≤ (b^n)^c * (f^k * h^(n-2)) := by
  let q := stream p initial
  let u i := tape p initial (read i)
  have sim (i) : answer (q.run (u i)) = answer (run (u i) p initial).value ∧
      q.Deficit (u i) d k (face n c) := by
    obtain ⟨clock,weight,paid,early,short⟩ := price i
    have same := Once.result p closed (once i) paid
    refine ⟨?_,?_,?_,fun _ => ⟨weight,same.output.tariff.later early,short⟩⟩
    · rw [← invariant (read i) _ (once i).shuffle,← correct]
      exact congrArg _ same.output.eval.symm
    · exact same.serves
    rw [← same.control]
    exact control i
  exact Program.subset (Census.Code.index m) data hint keys (q := q) (d := d) answer useful u
    (fun i j eq => unique i j ((once i).unique (once j) eq))
    (fun i => (sim i).1) (fun i => ⟨_,(sim i).2⟩)

end Accelerando.AArch64.Anvil
