import Accelerando.Core.Switch
import Accelerando.ISA.AArch64.Fork
import Accelerando.Results.Fold.Optimal

namespace Accelerando.Fold
open AArch64 Harvest Words Tile V3 V3.Scalar

structure Size where
  groups : Nat
  lo : 2 ≤ groups
  hi : groups ≤ 4
  deriving DecidableEq, Repr

namespace Size
def n (z : Size) := 4*z.groups
def latency (z : Size) := z.groups + 6
def landing (z : Size) := 8*z.groups

theorem small (z : Size) : z.n ≤ 16 := by
  have := z.hi
  unfold n; omega
end Size

def enter (code : List Nat) (s : Entry) : Option (Nat × Entry × _root_.Unit) := do
  let [op] ← AArch64.Fork.parse (code.take 4) | none
  let step := AArch64.Fork.exec ⟨0,s.regs,[]⟩ op
  return (step.pc,⟨step.regs,s.data⟩,())

def bit (s : Entry) := (s.regs.x 0).getLsbD 3
def pc (z : Size) (odd : Bool) := if odd then z.landing else 1
def arm (z : Size) (code : List Nat) (pos : Nat) := (code.drop (4*pos)).take (28*z.groups)

def run (z : Size) (code : List Nat) :=
  Behavior.switch (enter code) (fun k => program z.n true (arm z code k)) (fun _ tr => tr)

def header (z : Size) (code : List Nat) :=
  AArch64.Fork.parse (code.take 4) = some [.test 0 3 true z.landing]

def evenPair (odd : Bool) : Harvest.Insn → Bool
  | .pair _ _ i => decide (i%2 = odd.toNat)
  | _ => true

def aligned (odd : Bool) (code : List Nat) :=
  (body code).any fun ins => ins.all (evenPair odd)

def accepts (z : Size) (op : Op) (code : List Nat) :=
  header z code ∧ ∀ odd, aligned odd (arm z code (pc z odd)) ∧
    reaches z.n op z.latency true (arm z code (pc z odd))

instance {z : Size} {op : Op} {code : List Nat} : Decidable (accepts z op code) := by
  unfold accepts header
  infer_instance

variable {z : Size} {op : Op} {code : List Nat}

theorem enters (ok : header z code) (s : Entry) :
    enter code s = some (pc z (bit s),s,()) := by
  unfold enter
  rw [ok]
  simp [AArch64.Fork.exec,pc,bit]

theorem aligned_pair (ok : accepts z op code) {s : Entry}
    (pre : (Harvest.contract z.n op).pre s) {ins : List Harvest.Insn}
    (dec : body (arm z code (pc z (bit s))) = some ins)
    {a b i : Nat} (hit : Harvest.Insn.pair a b i ∈ ins) :
    (base s.regs 0 + 8*i)%16 = 0 := by
  have h := (ok.2 (bit s)).1
  rw [aligned,dec] at h
  have index := List.all_eq_true.mp (show ins.all (evenPair (bit s)) = true from h) _ hit
  rw [evenPair,decide_eq_true_eq,bit,← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq] at index
  have input := pre.2.1
  unfold base at input ⊢
  by_cases e : (s.regs.x 0).toNat / 8 % 2 = 1 <;> simp [e] at index <;> omega

theorem wins (ok : accepts z op code) : Victory .ports z.n op (run z code) z.latency := by
  have live := fun k => victory (m := .ports) z.small (ok.2 k).2
  constructor
  · refine Behavior.dispatch (fun _ => Harvest.contract z.n op) ?_
    intro s pre
    exact ⟨_,s,(),enters ok.1 s,(live (bit s)).correct,pre,fun _ h => h⟩
  · obtain ⟨d,full,covers,exec⟩ := (live false).live
    refine ⟨d,full,covers,fun x => ?_⟩
    obtain ⟨t,ran⟩ := exec x
    have even : bit (mount x) = false := by
      change (caller.x 0).getLsbD 3 = false
      decide
    refine ⟨t,pc z false,mount x,(),_,?_,ran,rfl⟩
    rw [enters ok.1,even]
  rintro _ ⟨s,t,pre,k,m,a,b,hit,ran,rfl⟩
  rw [enters ok.1] at hit
  cases hit
  exact (live (bit s)).attain _ ⟨_,_,pre,ran⟩

theorem causal (ok : accepts z op code) :
    Clock.Duel model Relay.clock (Harvest.contract z.n op) (eligible op z.n z.small)
      (run z code) z.latency :=
  (wins ok).duel rfl z.lo z.hi

theorem optimal (ok : accepts z op code) :
    model.Optimal (Harvest.contract z.n op) (eligible op z.n z.small)
      (run z code) z.latency :=
  (causal ok).between (causal ok).refines (fun _ _ h => h)

end Accelerando.Fold
