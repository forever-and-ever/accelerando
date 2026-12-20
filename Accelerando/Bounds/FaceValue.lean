import Accelerando.Bounds.Density
import Accelerando.Bounds.Traceback

namespace Accelerando.AArch64.Anvil
open Mass Spur

variable {n c k i : Nat} {due : Ports → Nat} {w : Weight n}
    {items : List (Nat × Load)} {rates : List Nat}

/-- Price one row for each kind. The two outputs of a pair may
    spend a full tap each; the two rows of a wide tap share one. -/
def Buys (due : Ports → Nat) (i : Nat) (l : Load) (rate : Nat) :=
  ∀ b, l.width b * rate ≤ 2^(due (i,b))

def Quotes (due : Ports → Nat) : List (Nat × Load) → List Nat → Prop
  | [],[] => True
  | (i,l)::xs,g::rs => Buys due i l g ∧ Quotes due xs rs
  | _,_ => False

def price : List Load → List Nat → List Nat
  | l::ls,rate::rates => List.replicate (space l.form) rate ++ price ls rates
  | _,_ => []

def places (ls : List Load) := (ls.map (space ∘ Load.form)).sum

theorem places.loads (es : List (Event n c)) (i : Nat) :
    places ((loads i es).map Prod.snd) = traffic es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (i+1)
    simp only [places,traffic,List.map_map] at tail
    cases eq : e.form <;> simp [Anvil.loads,places,traffic,eq,ofForm,space,tail,Load.form]

theorem Quotes.length (h : Quotes due items rates) :
    (price (items.map Prod.snd) rates).length = places (items.map Prod.snd) := by
  induction items generalizing rates with
  | nil => cases rates <;> first | rfl | contradiction
  | cons item rest ih =>
    obtain ⟨i,l⟩ := item
    cases rates with
    | nil => contradiction
    | cons g rs =>
      rw [Quotes] at h
      rw [List.map_cons,price,List.length_append,List.length_replicate,ih h.2]; rfl

private theorem paid {l : Load} {v : Nat} {xs : List Nat} (h : Buys due i l v)
    (stamp : (unread n k).map w = List.replicate (space l.form) v ++ xs) :
    Funds w due k i l ∧ (unread n (l.next k)).map w = xs := by
  have size : k + space l.form ≤ n := by
    have len := congrArg List.length stamp
    simp only [List.length_map,unread,List.length_drop,List.length_finRange,List.length_append,
      List.length_replicate] at len
    have pos : 0 < space l.form := by cases l <;> decide
    omega
  have eq : space l.form = l.width false + l.width true := by cases l <;> rfl
  have lengths (b) : ((l.page n k b).map w).length = (List.replicate (l.width b) v).length := by
    simp only [Load.page,slice,unread,List.length_map,List.length_take,List.length_drop,
      List.length_finRange,List.length_replicate]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  have split : List.replicate (l.width false + l.width true) v =
      List.replicate (l.width false) v ++ List.replicate (l.width true) v := by
    cases l <;> rfl
  rw [← l.partition n k,List.map_append,List.map_append,List.append_assoc,eq,
    split,List.append_assoc] at stamp
  obtain ⟨left,both⟩ := List.append_inj stamp (lengths false)
  obtain ⟨right,tail⟩ := List.append_inj both (lengths true)
  refine ⟨fun b => ?_,tail⟩
  have val : (l.page n k b).map w = List.replicate (l.width b) v := by cases b; exact left; exact right
  have view : Cone.view id [l.page n k b] = (· ∈ l.page n k b) := by funext; simp [Cone.view]
  rw [packet,view]
  refine Nat.le_trans (Mass.list _ _) ?_
  rw [val,List.sum_replicate_nat]
  exact h b

theorem Quotes.spread (h : Quotes due items rates)
    (stamp : (unread n k).map w = price (items.map Prod.snd) rates) :
    Funded w due k items := by
  induction items generalizing rates k with
  | nil => trivial
  | cons item rest ih =>
    obtain ⟨i,l⟩ := item
    cases rates with
    | nil => contradiction
    | cons g rs =>
      rw [Quotes] at h
      obtain ⟨spot,tail⟩ := paid h.1 stamp
      exact ⟨spot,ih h.2 tail⟩

theorem Quotes.assign (h : Quotes due items rates) (filled : places (items.map Prod.snd) = n) :
    ∃ w : Weight n, Funded w due 0 items ∧ total w = (price (items.map Prod.snd) rates).sum := by
  let labels := price (items.map Prod.snd) rates
  let tariff := fun i : Fin n => labels[i.val]?.getD 0
  have count : labels.length = n := h.length.trans filled
  have eq : (List.finRange n).map tariff = labels := by
    apply List.ext_getElem (by rw [List.length_map,List.length_finRange,count])
    intro i _ hi
    simp only [List.getElem_map,List.getElem_finRange,tariff,Fin.val_cast,
      List.getElem?_eq_getElem hi,Option.getD_some]
  exact ⟨tariff,h.spread (by rw [unread,List.drop_zero]; exact eq),congrArg List.sum eq⟩

/-- The lower-bound API for a time-restricted, read-once machine.
    The clock need only supply a price per instruction, even on
    programs that select and permute all the rows at runtime. -/
theorem barrier {f h d b : Nat} {V S A B Y : Type} [Inhabited A] [Inhabited B]
    {target : Input n c V → Y}
    (data : Census.Code V b) (hint : Census.Code A h) (keys : Census.Code B f)
    (p : Code n c V S A B) (initial : File S) (answer : S → Y)
    (correct : ∀ x, answer (run x p initial).value = target x)
    (useful : Puncture.Recovers target)
    (invariant : ∀ x y, (∀ j, ((List.finRange n).map (x j)).Perm ((List.finRange n).map (y j))) →
      target x = target y)
    (col : Fin c) (varies : ∀ a : V, ∃ b, a ≠ b) (closed : Sealed p)
    {P : Input n c V → Prop}
    (limited : ∀ x, P x → traffic (run x p initial).path ≤ n)
    (control : ∀ x, P x → ((compile p initial).path x).length ≤ k)
    (offer : ∀ x, P x → let path := (run x p initial).path
                        traffic path = n → ∃ clock rates,
                          Quotes clock (loads 0 path) rates ∧
                          ((compile p initial).output x).ready clock ≤ d ∧
                          2^d < (price ((loads 0 path).map Prod.snd) rates).sum) :
    Census.Density P ((b^n)^c) (f^k * h^(n-2)) (b^c) := by
  intro m read unique inside
  have law : Puncture.Recovers (fun x => answer (run x p initial).value) := by
    simpa only [correct] using useful
  have onceThrough (i) := once col varies answer law (limited _ (inside i))
  refine overdrawn (d := d) data hint keys p initial answer law
    (fun x y same => by rw [correct,correct]; exact invariant _ _ same)
    closed read unique onceThrough (fun i => control _ (inside i)) ?_
  intro i
  have used := (onceThrough i).used
  obtain ⟨clock,rs,paid,early,cost⟩ := offer _ (inside i) used
  obtain ⟨w,ok,total⟩ := paid.assign ((places.loads _ _).trans used)
  exact ⟨clock,w,ok,early,by rw [total]; exact cost⟩

end Accelerando.AArch64.Anvil
