import Accelerando.Models.V3.Flight
import Accelerando.Results.Fold.Hedge
import Accelerando.Results.Fold.Free

namespace Accelerando.Fold
open AArch64 Words V3.Anvil

namespace Translate

variable {A : Type} {n : Nat}

theorem unchanged (hint : A) (xs : List Harvest.Insn) (x : V3.Scalar.Input n)
    (r : Anvil.File Word) :
    Anvil.run x (express hint n xs) r = Anvil.run x (project n xs) r ∧
    controls (Anvil.run x (express hint n xs) r).path = 1 := by
  induction xs generalizing r with
  | nil => simp [project,express,Anvil.run,controls,Joint.Ingress.tokens,V3.Anvil.control]
  | cons ins xs ih =>
    cases ins
    all_goals
      simp only [project,express,Anvil.run,Anvil.Execution.prepend,controls,Joint.Ingress.tokens,V3.Anvil.control]
      unfold controls at ih
      rw [(ih _).2,(ih _).1]
      exact ⟨rfl,rfl⟩

theorem control (hint : A) (xs : List Harvest.Insn) (x : V3.Scalar.Input n)
    (r : Anvil.File Word) :
    Anvil.run x (entry hint n true xs) r = Anvil.run x (branch n true xs) r ∧
    controls (Anvil.run x (entry hint n true xs) r).path = 2 := by
  obtain ⟨eq,count⟩ := unchanged hint xs x r
  simp only [branch,entry,if_true,Anvil.run,Anvil.Execution.prepend,controls,Joint.Ingress.tokens,V3.Anvil.control]
  unfold controls at count
  rw [count,eq]
  exact ⟨rfl,rfl⟩

theorem spare (hint : A) (test : Bool) (xs : List Harvest.Insn) (x : V3.Scalar.Input n)
    (r : Anvil.File Word) :
    Anvil.run x (entry hint n test xs) r = Anvil.run x (branch n test xs) r ∧
    controls (Anvil.run x (entry hint n test xs) r).path ≤ 2 := by
  cases test
  · obtain ⟨eq,one⟩ := unchanged hint xs x r
    exact ⟨eq,Nat.le_trans (Nat.le_of_eq one) (by decide)⟩
  obtain ⟨eq,two⟩ := control hint xs x r
  exact ⟨eq,Nat.le_of_eq two⟩

end Translate

namespace Hedge
variable {op : Op} {h w u v : Nat} {rake brace : List Nat}

/-- A rival need only deliver the result and predict return. -/
def Usable (op : Op) (h w u v : Nat) :=
  ∃ (S : Type) (p : Machine 16 S (Fin (h+1)) (Fin 2))
    (initial : Anvil.File S) (answer : S → Word), ∀ x,
    let out := Anvil.run x p initial
    answer out.value = result op x ∧ Flight .ports w 4 out.path u ∧ Flight .ports w 3 out.path v

theorem Enters.handoff {bytes : List Nat} {i j : Nat} (paid : Enters op bytes i j)
    (width : 2 ≤ w) (first : i ≤ u) (second : j ≤ v) : Usable op h w u v := by
  obtain ⟨xs,_,bound⟩ := paid
  let hint : Fin (h+1) := 0
  refine ⟨Word,Translate.entry hint 16 true xs,Tile.caller.x,id,fun x => ?_⟩
  obtain ⟨same,two⟩ := Translate.control hint xs x Tile.caller.x
  obtain ⟨ok,fast,cap⟩ := bound x
  obtain ⟨p,placed,_,live,_⟩ := fast
  obtain ⟨q,reduced,quota,valid,_⟩ := cap
  change _ ∧ _ ∧ _
  rw [same] at two ⊢
  exact ⟨ok,⟨p,i,placed,(fun t => placed.legal.resources .result t),Table.later live first,
    Joint.Ingress.instant (by unfold controls at two; omega)⟩,
    q,j,reduced,quota,Table.later valid second,Joint.Ingress.instant (by unfold controls at two; omega)⟩

theorem Frontier.pursuit (win : Frontier op rake brace) (width : 2 ≤ w)
    (gap : 2^(11*w-1)*(h+1)^14 < 256^8) :
    ∀ u v, Usable op h w u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) := by
  intro u v
  constructor
  · rintro ⟨_,p,r,out,proof⟩
    obtain ⟨x,limit⟩ := V3.Anvil.pursuit (recovers op 16) gap p r out (fun x => (proof x).1)
    have := limit u v (proof x).2.1 (proof x).2.2
    unfold pair at this
    omega
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact (win.left.transported false).handoff width a b
  exact (win.right.transported false).handoff width a b

/-- Coordinates are delivery width and largest hint index. -/
def envelope := [(2,7),(3,3),(4,1),(5,0)]

theorem envelope.sufficient (mem : (w,h) ∈ envelope) :
    2 ≤ w ∧ 2^(11*w-1)*(h+1)^14 < 256^8 := by
  simp [envelope] at mem
  rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

theorem Frontier.instant (win : Frontier op rake brace) (mem : (w,h) ∈ envelope) :
    ∀ u v, Usable op h w u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) :=
  win.pursuit (envelope.sufficient mem).1 (envelope.sufficient mem).2

def Streaming (op : Op) (u v : Nat) :=
  ∃ (S : Type) (p : Contender 16 S) (initial : Anvil.File S) (answer : S → Word),
    ∀ x, let out := Anvil.run x p initial
         answer out.value = result op x ∧ Passage .ports 4 out.path u ∧ Passage .ports 3 out.path v

theorem Frontier.crossing (win : Frontier op rake brace) :
    ∀ u v, Streaming op u v ↔ (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v) := by
  intro u v
  constructor
  · rintro ⟨_,p,r,out,proof⟩
    obtain ⟨x,limit⟩ := V3.Anvil.crossing (recovers op 16) p r out (fun x => (proof x).1)
    have := limit u v (proof x).2.1 (proof x).2.2
    unfold pair at this
    omega
  have winner {i j} {bytes : List Nat} (paid : Enters op bytes i j)
      (fast : i ≤ u) (slow : j ≤ v) : Streaming op u v := by
    obtain ⟨xs,_,all⟩ := paid
    refine ⟨Word,Translate.branch 16 true xs,Tile.caller.x,id,fun x => ?_⟩
    obtain ⟨value,left,right⟩ := all x
    exact ⟨value,left.passage.later fast,right.passage.later slow⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact winner (win.left.transported false) a b
  exact winner (win.right.transported false) a b

end Hedge

variable {n h w d : Nat} {test : Bool} {op : Op} {bytes : List Nat} {m : V3.Issue}

def Soonest (m : V3.Issue) (n : Nat) (op : Op) (test : Bool) (bytes : List Nat) (d : Nat) :=
  ∀ w h, (w,h) ∈ Hedge.envelope →
    let within := Flight m w (V3.rate m .result)
    (∃ code, Harvest.body bytes = some code ∧ ∀ x,
      let exec := Anvil.run x (Translate.entry (0 : Fin (h+1)) n test code) Tile.caller.x
      exec.value = result op x ∧ within exec.path d) ∧
    (∀ {S : Type} (p : Machine n S (Fin (h+1)) (Fin 2)) (r : Anvil.File S) (read : S → Word),
      (∀ x, read (Anvil.run x p r).value = result op x) →
      ∃ x, ∀ t, within (Anvil.run x p r).path t → d ≤ t)

theorem soonest (small : n ≤ 16) (limit : d ≤ 9) (mass : 2^d < V3.Scalar.demand m n)
    (ok : Contest m n op test bytes d) : Soonest m n op test bytes (d+1) := by
  intro w h mem within
  obtain ⟨width,gap⟩ := Hedge.envelope.sufficient mem
  constructor
  · obtain ⟨xs,found,hit⟩ := ok
    refine ⟨xs,found,fun x => ?_⟩
    obtain ⟨eq,count⟩ := Translate.spare (0 : Fin (h+1)) test xs x Tile.caller.x
    obtain ⟨val,p,placed,_,live,_⟩ := hit x
    change _ ∧ _
    rw [eq] at count ⊢
    exact ⟨val,p,d+1,placed,(fun t => placed.legal.resources .result t),live,
      Joint.Ingress.instant (by unfold controls at count; omega)⟩
  intro S p r read right
  have code : 2^((d+1)*w-1)*(h+1)^(n-2) < 256^8 := by
    have a := Nat.mul_le_mul_right w (show d+1 ≤ 11 by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))) gap
  exact first_use (recovers op n) code p r read right small mass

theorem handoff {z : Size} (ok : accepts z op bytes) (m : V3.Issue) (odd : Bool) :
    Soonest m z.n op true (arm z bytes (pc z odd)) (z.groups+6) := by
  refine soonest z.small (by have := z.hi; omega) ?_ (both ok m odd).witness
  obtain ⟨g,lo,hi⟩ := z
  rcases (show g = 2 ∨ g = 3 ∨ g = 4 by omega) with rfl|rfl|rfl <;>
    cases m <;> simp only [Size.n] <;> decide +kernel

theorem Emit.earliest (m : V3.Issue) (op : Op) (n : Nat) (pos : 0 < n) (small : n ≤ 16) :
    Soonest m n op false (Emit.bytes m n op) (Emit.latency m n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let i : Fin 16 := ⟨n,by omega⟩
    exact soonest small (Emit.depth_limit m i) (Emit.pressure m i).1
      (Emit.rivals m op _ pos small).witness
end Accelerando.Fold
