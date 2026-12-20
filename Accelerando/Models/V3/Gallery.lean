import Accelerando.Models.V3.Aperture
import Accelerando.Specs.Words

namespace Accelerando.V3.Anvil.Gallery
open AArch64.Anvil Words

abbrev Slice := Fin 8 → List Byte
abbrev Register := Word × Slice
abbrev Test := Contender 16 Register
abbrev View := Fin 16 × Fin 16
abbrev Job := Anvil.Op 16

def bank (seen : Slice) : File Register
  | 0 => (0,seen)
  | i+1 => (BitVec.ofNat 64 i,fun _ => [])

def decode (s : Slice) : Record := fun j i => (s j)[i.val]?.getD 0

def initial := bank (fun _ => [])

def digit (answer : Record → Word) (v : Register) (n : Nat) : Fin 2 :=
  ⟨(answer (decode v.2)).toNat / 2^n % 2, Nat.mod_lt _ (by decide)⟩

/-- Test the bits most significant first. Every leaf returns an
    initially available constant, not the computed value. -/
def gallery (f : Record → Word) : Nat → Nat → Test
  | 0,u => .ret (u+1)
  | n+1,u => .test 0 0 (fun s _ => digit f s n) fun b => gallery f n (2*u+b.val)

def decision : Job := {form := .choice,args := [0,0]}
def leave (u : Nat) : Job := {form := .ret,args := [u+1]}

theorem choose (f : Record → Word) (x : Record) (s : Slice) (n : Nat) :
    let y := f (decode s)
    run x (gallery f n (y.toNat / 2^n)) (bank s) =
      ⟨bank s (y.toNat+1),List.replicate n decision ++ [leave y.toNat]⟩ := by
  induction n with
  | zero => simp [gallery,run,bank,leave]
  | succ n ih =>
    let y := f (decode s)
    have eq : 2 * (y.toNat / 2^(n+1)) + (digit f (bank s 0) n).val =
        y.toNat / 2^n := by
      simp only [digit,bank,Nat.pow_succ,← Nat.div_div_eq_div_mul,y]
      omega
    change run x (gallery f (n+1) (y.toNat / 2^(n+1))) (bank s) = _
    rw [gallery,run,eq]
    dsimp only at ih
    rw [ih,List.replicate_succ]
    rfl

def observe (v : View) : Probe 16 Register :=
  {kind := .wide,base := 0,index := 0,dst := fun _ => 0,
    pick := fun _ _ _ _ => [v.1,v.2],
    take := fun _ s _ data => (0,fun j => data j ++ s.2 j)}

def arrive (x : Record) (s : Slice) (v : View) : Slice :=
  fun j => x j v.1 :: x j v.2 :: s j

def read (tail : Test) : List View → Test
  | [] => tail
  | v::vs => .load (observe v) (read tail vs)

theorem change (x : Record) (s : Slice) (v : View) :
    (observe v).step x (bank s) = bank (arrive x s v) := by
  funext i
  cases i <;> rfl

theorem sweep (f : Test) (x : Record) (s : Slice) (vs : List View) :
    let last := run x f (bank (vs.foldl (arrive x) s))
    run x (read f vs) (bank s) =
      ⟨last.value,(vs.map fun v => (observe v).event initial) ++ last.path⟩ := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [read,run,change]
    dsimp only at ih
    rw [ih]
    rfl

def views : List View := [(14,15),(12,13),(10,11),(8,9),(6,7),(4,5),(2,3),(0,1)]

theorem complete (x : Record) :
    decode (views.foldl (arrive x) (fun _ => [])) = x := by
  funext j i
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩

def strategy (f : Record → Word) := read (gallery f 64 0) views

def script (u : Nat) := (views.map fun v => (observe v).event initial) ++
  (List.replicate 64 decision ++ [leave u])

theorem computed (f : Record → Word) (x : Record) :
    (run x (strategy f) initial).value.1 = f x ∧
    (run x (strategy f) initial).path = script (f x).toNat := by
  have last := choose f x (views.foldl (arrive x) (fun _ => [])) 64
  dsimp only at last
  rw [complete,Nat.div_eq_of_lt (f x).isLt] at last
  have first := sweep (gallery f 64 0) x (fun _ => []) views
  dsimp only at first
  rw [last] at first
  rw [strategy,show initial = bank (fun _ => []) from rfl,first]
  exact ⟨by change BitVec.ofNat 64 (f x).toNat = _; simp,rfl⟩

end Accelerando.V3.Anvil.Gallery
