import Accelerando.Models.V3.Rack
import Accelerando.Bounds.Ransom

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

structure Sale where
  jobs : Nat
  branches : Nat
  cut : Nat → Nat
  depth : Nat

namespace Sale

variable (a : Sale) {S Y : Type} (p : Contender 16 S) (r : File S)
    {x y : Record} {j m i b c : Nat}

abbrev ledger (x : Record) := first p r x a.jobs
abbrev signal (x : Record) := (compile p r).output x
abbrev keys := Census.Code.index 2
abbrev hints := Census.Code.index 8
abbrev limit (x : Record) := a.cut (a.ledger p r x).loads.length

def bid (x : Record) (i : Nat) :=
  let h := a.ledger p r x
  keys.pack h.choices (ransom hints h.gates (signal p r x) x (a.limit p r x) a.depth i)

def ceiling (a : Sale) (l g : Nat) :=
  2^(a.jobs-l-g) * menu 8 (a.cut l) g

def Funded (a : Sale) (budget : Nat) :=
  ∀ l g, 8 ≤ l → l + g ≤ a.jobs → a.ceiling l g ≤ budget

theorem price (funded : a.Funded b) (loads : 8 ≤ (a.ledger p r x).loads.length)
    (hit : (a.ledger p r x).gates[i]? = some (signal p r x)) :
    a.bid p r x i < b := by
  let h := a.ledger p r x
  have size : h.size ≤ a.jobs := within p a.jobs 0 (Expr.lit ∘ r) x
  unfold Book.size at size
  have cap := funded h.loads.length h.gates.length loads (by omega)
  apply Nat.lt_of_lt_of_le _ cap
  have before : i < h.gates.length := (List.getElem?_eq_some_iff.mp hit).choose
  have price := Nat.lt_of_lt_of_le (ransom.bound hints (e := signal p r x)
    (gs := h.gates) (x := x) i (a.limit p r x) a.depth) (menu.le 8 _ before)
  exact Nat.lt_of_lt_of_le (keys.capacity price h.choices)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

inductive Receipt (x : Record) : Nat → Nat → Nat → Prop where
  | all (small : keys.pack (report x p r).choices 0 < 2^a.branches) :
      Receipt x (keys.pack (report x p r).choices 0) 16 0
  | pick (i : Nat) (hit : (a.ledger p r x).gates[i]? = some (signal p r x)) :
      Receipt x (2^a.branches + a.bid p r x i) (a.limit p r x) a.depth

theorem decode {u v : Nat}
    (one : a.Receipt p r x m b c) (two : a.Receipt p r y m u v) :
    b = u ∧ c = v ∧ signal p r x = signal p r y ∧
      ((signal p r x).wire x).broadcast b c = ((signal p r y).wire y).broadcast b c := by
  generalize eqn : m = w at two
  cases one <;> cases two
  · have eq := (sync (i := 0) keys p (s := Expr.lit ∘ r) (x := x) (y := y)
      (r := r) (t := r) (fun _ => rfl) (fun _ => rfl)
      (l := 0) (h := 0) eqn).output
    have silent (tree : Cone.Tree Ports (Fin 8)) : tree.broadcast 16 0 = fun _ => default := by
      cases tree <;> rfl
    exact ⟨rfl,rfl,eq,by rw [silent,silent]⟩
  · omega
  · omega
  next i left j right =>
    have same := Nat.add_left_cancel eqn
    unfold bid at same
    obtain ⟨text,payload⟩ := recognized (p := p) (x := x) (y := y) (i := 0)
      (s := Expr.lit ∘ r) (limit := a.jobs) keys same
    change a.ledger p r x = a.ledger p r y at text
    have ends : a.limit p r x = a.limit p r y := by unfold limit; rw [text]
    rw [← text] at right
    rw [← text,← ends] at payload
    exact ⟨ends,rfl,ransom.unique hints p r rfl left right payload⟩

structure Packet (x : Record) (budget : Nat) where
  label : Fin (2^a.branches + budget)
  z : Nat
  height : Nat
  rows : Replies 16 8 Ports
  bill : a.Receipt p r x label.val z height
  served : (signal p r x).served x rows
  hole : Puncture.Free ((signal p r x).screen x rows z height)

theorem demand {target : Record → Y} (answer : S → Y)
    (correct : ∀ x, answer (run x p r).value = target x)
    (recover : Puncture.Recovers target)
    (offers : ∀ x, Nonempty (a.Packet p r x b)) :
    (2^8)^8 ≤ 2^a.branches + b := by
  let send := fun x => Classical.choice (offers x)
  let view := fun x => (signal p r x).screen x (send x).rows (send x).z (send x).height
  refine Puncture.cylinder (Census.Code.bits 8) (Census.Code.index _) recover (by decide)
    (fun x => (send x).label) view (fun x => (send x).hole) ?_
  intro x y same agree
  have bill := (send y).bill
  rw [← same] at bill
  obtain ⟨cut,depth,eq,hints⟩ := a.decode p r (send x).bill bill
  have right := (send y).served
  have ok (v) : answer ((signal p r v).eval v) = target v := by
    change answer ((compile p r).run v) = _
    rw [AArch64.Anvil.correct,correct]
  rw [← ok,← ok]
  unfold view at agree ⊢
  rw [← cut,← depth] at agree ⊢
  rw [← eq] at right agree hints ⊢
  exact And.imp_right (congrArg answer) (Expr.pin (send x).served right agree hints)

theorem funded (all : ∀ g, g ≤ a.jobs-8 →
    a.ceiling 8 g ≤ b ∧ a.ceiling 9 g ≤ b)
    (steady : ∀ l, 9 ≤ l → a.cut l = a.cut 9) : a.Funded b := by
  intro l g eight enough
  have ok := all g (by omega)
  rcases Nat.eq_or_lt_of_le eight with atEight|above
  · subst l; exact ok.1
  apply Nat.le_trans _ ok.2
  rw [ceiling,steady l above,ceiling]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem stock {target : Record → Y} {d k w : Nat}
    (answer : S → Y) (correct : ∀ x, answer (run x p r).value = target x)
    (recover : Puncture.Recovers target)
    (enough : a.Funded b) (slots : w*d ≤ a.jobs) (length : w*(d+1) ≤ a.branches + 9)
    (rate : k ≤ 4) (early : d ≤ 10)
    (hit : Aperture w k (run x p r).path d)
    (missing : ∀ (t : Table 16) f, Issued t f k → t.events = (run x p r).path →
      (∀ i s, t.slots[i]? = some s → a.jobs ≤ i → d ≤ s.start) →
      (signal p r x).ready t.reply ≤ d →
      ¬ Puncture.Free ((signal p r x).fence x t.served 0) →
      Puncture.Free ((signal p r x).screen x t.served (a.limit p r x) a.depth)) :
    Nonempty (a.Packet p r x b) := by
  obtain ⟨len,plan,f,jobs,live,posted⟩ := hit
  let t : Table 16 := ⟨(run x p r).path,plan⟩
  have paid : Paid t (compile p r) x d 0 := execute jobs.jobs live
  have served := Program.reads paid.reads
  by_cases short : Puncture.Free ((signal p r x).fence x t.served 0)
  · have mass := compulsory p r 0 changeByte answer (by simpa only [correct] using recover) x
    have count : (report x p r).choices.length ≤ a.branches := by dsimp only at mass; omega
    have fits := keys.capacity (show 0 < 1 by decide) (report x p r).choices
    rw [Nat.mul_one] at fits
    have lt := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) count)
    exact ⟨⟨⟨_,Nat.lt_add_right _ lt⟩,16,0,_,.all lt,served,short⟩⟩
  have late (j : Nat) (s : Joint.Slot V3.Unit) (atJob : t.slots[j]? = some s) (after : a.jobs ≤ j) : d ≤ s.start := by
    apply Nat.le_of_not_gt
    intro soon
    exact Nat.not_le_of_gt (posted j s atJob)
      (Nat.le_trans (Nat.mul_le_mul_left _ soon) (Nat.le_trans slots after))
  have coverage := missing t f jobs rfl late paid.deadline short
  have gate := origin jobs rate (Nat.le_trans paid.deadline early) short
  have loads := box jobs paid.deadline late short
  have lock : Frozen t a.jobs d 0 (run x p r).path := by
    intro j _ hi after
    have before : j < t.slots.length := by
      rw [jobs.jobs.size,Table.path,List.length_map]
      simpa using hi
    have slot := List.getElem?_eq_getElem before
    unfold Table.issued
    rw [slot]
    exact late j _ slot after
  rcases shelf p (s := Expr.lit ∘ r) (fun _ => rfl) lock live gate with old|written
  · obtain ⟨j,_,eq⟩ := old
    exact False.elim ((congrArg generated eq).mpr gate)
  obtain ⟨j,writer⟩ := List.mem_iff_getElem?.mp written
  have cap := a.price p r enough loads writer
  exact ⟨⟨⟨_,Nat.add_lt_add_left cap _⟩,_,_,_,.pick j writer,served,coverage⟩⟩

end Sale

def booth : Sale := ⟨63,61,fun _ => 5,4⟩

theorem booth.funded : booth.Funded (2^63) := by
  have check : ∀ g : Fin 56, booth.ceiling 8 g.val ≤ 2^63 ∧
      booth.ceiling 9 g.val ≤ 2^63 := by decide +kernel
  exact Sale.funded booth (fun g h => check ⟨g,Nat.lt_succ_of_le h⟩) (fun _ _ => rfl)

theorem seven {S Y : Type} {target : Record → Y} {k u : Nat}
    (useful : Puncture.Recovers target) (p : Contender 16 S) (r : File S)
    (answer : S → Y) (ok : ∀ x, answer (run x p r).value = target x)
    (rate : k = 3 ∨ k = 4)
    (attain : ∀ x, Aperture 7 k (run x p r).path u) : 10 ≤ u := by
  apply Nat.le_of_not_gt
  intro fast
  apply Nat.not_le_of_gt (by decide +kernel : 2^booth.branches + 2^63 < (2^8)^8)
  apply booth.demand p r answer ok useful
  intro x
  apply booth.stock p r answer ok useful booth.funded (by change 7*u ≤ 63; omega)
    (by change 7*(u+1) ≤ 61+9; omega) (by omega) (by omega) (attain x)
  intro t f issued _ _ early _
  exact silence issued rate (Nat.le_trans early (by unfold horizon; split <;> omega))

end Accelerando.V3.Anvil
