import Accelerando.Core.Fuse

namespace Accelerando.Cascade
variable {A V : Type}

structure Pass (A : Type) where
  live : List A
  pairs : List (A × A) := []
  deriving Repr

abbrev Wave (A : Type) := List A × Nat

def pair (mix : A → A → A) : Nat → List A → Pass A
  | g+1,a::b::xs =>
    let tail := pair mix g xs
    ⟨mix a b::tail.live,(a,b)::tail.pairs⟩
  | _,xs => ⟨xs,[]⟩

def drive (mix : A → A → A) (ready : List A) : List (Wave A) → Pass A
  | [] => ⟨ready,[]⟩
  | (xs,g)::ws =>
    let head := pair mix g (ready++xs)
    let tail := drive mix head.live ws
    ⟨tail.live,head.pairs ++ tail.pairs⟩

def next (q g : Nat) := max ((q+1)/2) (q-g)

theorem count (mix : A → A → A) (g : Nat) (xs : List A) :
    (pair mix g xs).live.length = next xs.length g ∧
    (pair mix g xs).pairs.length = xs.length - next xs.length g := by
  induction g generalizing xs with
  | zero => simp [pair,next]; omega
  | succ g ih =>
    match xs with
    | [] | [_] => simp [pair,next]
    | a::b::ys =>
      obtain ⟨len,steps⟩ := ih ys
      simp only [pair,List.length_cons,len,steps,next]
      omega

/-- A competitor can choose any disjoint pairs or idle any gates. -/
inductive Plays : List (Wave A) → Nat → Nat → Prop
  | done (q : Nat) : Plays [] q q
  | step {ws : List (Wave A)} {xs : List A} {q g hits r : Nat}
      (supply : hits ≤ g) (ready : 2*hits ≤ q+xs.length)
      (tail : Plays ws (q+xs.length-hits) r) : Plays ((xs,g)::ws) q r

variable (mix : A → A → A)

theorem plays (ready : List A) (ws : List (Wave A)) :
    Plays ws ready.length (drive mix ready ws).live.length := by
  induction ws generalizing ready with
  | nil => exact .done _
  | cons wave ws ih =>
    obtain ⟨xs,g⟩ := wave
    let p := pair mix g (ready++xs)
    have step : p.live.length = next (ready.length+xs.length) g := by
      rw [← List.length_append]; exact (count ..).1
    have h := ih p.live
    rw [step] at h
    let q := ready.length + xs.length
    apply Plays.step (hits := q - next q g)
    · unfold next; omega
    · unfold next q; omega
    rwa [show ready.length+xs.length-(q-next q g) = next q g by unfold next q; omega]

theorem fastest {ws : List (Wave A)} {q r : Nat} (run : Plays ws q r)
    {ready : List A} (short : ready.length ≤ q) :
    (drive mix ready ws).live.length ≤ r := by
  induction run generalizing ready with
  | done => exact short
  | @step _ xs _ g _ _ supply enough tail ih =>
    apply ih (ready := (pair mix g (ready++xs)).live)
    rw [(count ..).1,List.length_append]
    unfold next
    omega

/-- Free gates: use one gate per active value as a harmless overestimate
    of capacity, including the values carried in from the previous tick. -/
def unbounded (ready : List A) : List (List A) → List (Wave A)
  | [] => []
  | xs::ws =>
    let full := ready++xs
    (xs,full.length)::unbounded (pair mix full.length full).live ws

def mass : List (List A) → Nat
  | [] => 0
  | xs::ws => xs.length + 2*mass ws

def drain (ready : List A) (ws : List (List A)) := drive mix ready (unbounded mix ready ws)

/-- Exact capacity for every target number of remaining streams.
    Include empty waves when waiting after the last arrival. -/
theorem kraft (ready : List A) (ws : List (List A)) (k : Nat) :
    (drain mix ready ws).live.length ≤ k ↔
      ready.length + mass ws ≤ 2^ws.length*k := by
  induction ws generalizing ready with
  | nil => simp [drain,unbounded,drive,mass]
  | cons xs ws ih =>
    let all := ready++xs
    change (drain mix (pair mix all.length all).live ws).live.length ≤ k ↔ _
    rw [ih,(count ..).1,next,mass,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
        Nat.mul_assoc]
    unfold all
    rw [List.length_append]
    omega

theorem one (ready : List A) (ws : List (List A)) :
    (drain mix ready ws).live.length = 1 ↔
      0 < ready.length + mass ws ∧ ready.length + mass ws ≤ 2^ws.length := by
  have pos := kraft mix ready ws 0
  have upper := kraft mix ready ws 1
  rw [Nat.mul_zero] at pos
  rw [Nat.mul_one] at upper
  omega

variable {mix} (f : Fuse V) (value : A → V)
    (sound : ∀ a b, value (mix a b) = f.mix (value a) (value b))
include sound

theorem pair_value (g : Nat) (xs : List A) :
    f.gather value (pair mix g xs).live = f.gather value xs := by
  induction g generalizing xs with
  | zero => rfl
  | succ g ih =>
    match xs with
    | [] | [_] => rfl
    | a::b::ys =>
      simp only [pair,Fuse.gather,sound,ih,f.assoc]

theorem value_preserved (ready : List A) (ws : List (Wave A)) :
    f.gather value (drive mix ready ws).live =
      f.gather value (ready ++ ws.flatMap Prod.fst) := by
  induction ws generalizing ready with
  | nil => simp [drive]
  | cons wave ws ih =>
    obtain ⟨xs,g⟩ := wave
    rw [drive,List.flatMap_cons,← List.append_assoc]
    dsimp only
    rw [ih,f.append,f.append (xs := ready++xs),pair_value f value sound]

end Accelerando.Cascade
