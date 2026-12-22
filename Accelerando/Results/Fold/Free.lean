import Accelerando.Results.Fold.Match
import Accelerando.Results.Fold.Emit
import Accelerando.Models.V3.Transport

namespace Accelerando.Fold
open Words V3

variable {n d : Nat} {op : Op} {m : Issue} {test : Bool} {bytes : List Nat}

/-- Direct execution in the rival machine. Arbitrary intermediate
    values, initial register contents, and output interpretations. -/
def Defeats (m : Issue) (n : Nat) (op : Op) (cost : Nat) :=
  ∀ {S : Type} (p : Anvil.Machine n S (Fin 8) (Fin 2)) (initial : AArch64.Anvil.File S)
    (answer : S → Word),
    (∀ x, answer (AArch64.Anvil.run x p initial).value = result op x) →
    ∃ x, ∀ t, Anvil.meets m (AArch64.Anvil.run x p initial).path t → cost ≤ t

def Serial (m : Issue) (n : Nat) (op : Op) (d a f : Nat) :=
  ∀ {S : Type} (p : Scalar.Rival n S (Fin a) (Fin f)) (answer : S → Word),
    (∀ x, answer (p.run x) = result op x) → ∃ x, ¬ Scalar.rents m p x d

def Contest (m : Issue) (n : Nat) (op : Op) (test : Bool) (bytes : List Nat)
    (d : Nat) :=
  ∃ code, AArch64.Harvest.body bytes = some code ∧ ∀ x : Scalar.Input n,
    let exec := AArch64.Anvil.run x (Translate.branch n test code) AArch64.Tile.caller.x
    exec.value = result op x ∧ Anvil.Arrival m (rate m .result) exec.path (d+1)

structure Free (m : Issue) (n : Nat) (op : Op) (test : Bool) (bytes : List Nat)
    (d : Nat) : Prop where
  witness : Contest m n op test bytes d
  parallel : Defeats m n op (d+1)
  passage : ∀ {S : Type} (p : Anvil.Contender n S) (initial : AArch64.Anvil.File S)
    (answer : S → Word), (∀ x, answer (AArch64.Anvil.run x p initial).value = result op x) →
    ∃ x, ∀ t, Anvil.Passage m (rate m .result) (AArch64.Anvil.run x p initial).path t → d+1 ≤ t
  flags : Serial m n op d 16 3
  jumps : Serial m n op d 8 45

theorem challenge (small : n ≤ 16) (limit : d ≤ 9) (mass : 2^d < Scalar.demand m n)
    (attain : Contest m n op test bytes d) :
    Free m n op test bytes d := by
  have gates := show n-2 ≤ 14 by omega
  have serial := show d-5 ≤ 4 by omega
  have parallel := show (d-4)*3 ≤ 15 by omega
  refine ⟨attain,?_,?_,?_,?_⟩
  · intro S p r read right
    obtain ⟨x,no⟩ := Anvil.excludes (Census.Code.index _) (Census.Code.index _)
      (recovers op n) p r read right small mass
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) parallel)
        (Nat.pow_le_pow_right (by decide) gates)) (by decide +kernel))
    exact ⟨x,fun t hit => Nat.le_of_not_gt fun less => no (Anvil.later hit (by omega))⟩
  · intro S p r read right
    exact Anvil.excludes_passage (recovers op n) p r read right small (by omega) mass
  · intro S p read right
    exact Scalar.ban (Census.Code.index _) (Census.Code.index _)
      (recovers op n) read right small mass
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) serial)
        (Nat.pow_le_pow_right (by decide) gates)) (by decide +kernel))
  intro S p read right
  exact Scalar.ban (Census.Code.index _) (Census.Code.index _)
    (recovers op n) read right small mass
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) serial)
      (Nat.pow_le_pow_right (by decide) gates)) (by decide +kernel))

theorem free (small : n ≤ 16) (limit : d ≤ 9) (mass : 2^d < Scalar.demand m n)
    (ok : check m n op (d+1) test bytes) :
    Free m n op test bytes d :=
  challenge small limit mass (Translate.attained ok)

theorem transfer (win : Free .ports n op test bytes d)
    (small : n ≤ 16) (limit : d ≤ 9) (mass : 2^d < Scalar.demand m n) :
    Free m n op test bytes d := by
  refine challenge small limit mass ?_
  obtain ⟨code,found,all⟩ := win.witness
  refine ⟨code,found,fun x => ?_⟩
  obtain ⟨value,p,h,_,live,served⟩ := all x
  suffices jobs : (backend m).Run (Anvil.Table.path ⟨(AArch64.Anvil.run x (Translate.branch n test code) AArch64.Tile.caller.x).path,p⟩) p (d+1) from
    ⟨value,p,jobs,(fun t => jobs.legal.resources .result t),live,served⟩
  refine ⟨⟨h.legal.valid,h.legal.covers,?_⟩,h.done⟩
  intro r tick
  refine Nat.le_trans (h.legal.resources r tick) ?_
  change rate .ports r ≤ rate m r
  cases m <;> cases r <;> first | exact Nat.le_refl _ | decide

namespace Emit
theorem depth_limit (m : Issue) : ∀ i : Fin 16, depth m (i.val+1) ≤ 9 := by
  cases m <;> decide +kernel

theorem rivals (m : Issue) (op : Op) (n : Nat) (pos : 0 < n) (small : n ≤ 16) :
    Free m n op false (Emit.bytes m n op) (depth m n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let i : Fin 16 := ⟨n,by omega⟩
    exact free small (depth_limit m i) (pressure m i).1 (covers m op i)
end Emit

theorem both {z : Size} (ok : accepts z op bytes) (m : Issue) (odd : Bool) :
    Free m z.n op true (arm z bytes (pc z odd)) (z.groups+5) := by
  have mass (p : Issue) : 2^(z.groups+5) < Scalar.demand p z.n := by
    obtain ⟨g,lo,hi⟩ := z
    rcases (show g = 2 ∨ g = 3 ∨ g = 4 by omega) with rfl|rfl|rfl <;>
      cases p <;> simp only [Size.n] <;> decide +kernel
  have winner := free z.small (by have := z.hi; omega) (mass .ports)
    (show check .ports z.n op (z.groups+5+1) true (arm z bytes (pc z odd)) from (ok.2 odd).2)
  exact transfer winner z.small (by have := z.hi; omega) (mass m)

end Accelerando.Fold
