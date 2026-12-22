import Accelerando.Results.Bitset.Contract
import Accelerando.Models.V3.Cuts

namespace Accelerando.Bitset
open Palette Joint V3

def admits := Accounts experiment alphabet full

def scalar : Point := ⟨7,2,1⟩
def split : Point := ⟨7,7,4⟩
def mixed : Point := ⟨10,3,2⟩
def free : Point := ⟨7,3,2⟩

def frontier : Issue → List Point
  | .openPipe => [free]
  | .pairs => [split,mixed]
  | .ports => [scalar,mixed]

variable {p : Issue} {q : Behavior Entry V3.Trace} {t : Entry} {tr : V3.Trace} {z : Point}

/-- At most three fast probes can make the first deadline. This uses
    neither an X-pair rate nor a load result limit. -/
theorem latency (allowed : admits q) (ok : Implements q contract)
    (ran : q.returns (experiment.start full) t tr)
    {d : Nat} (fits : (backend p).model.clock.meets tr d) : 7 ≤ d := by
  apply Nat.le_of_not_lt
  intro short
  obtain ⟨plan,legal,_,done⟩ := (backend p).model.clock.later fits (show d ≤ 6 by omega)
  obtain ⟨l,law,_,replay⟩ := allowed _ _ ran
  have run : (backend p).Run tr plan six.deadline := ⟨legal,done⟩
  have need := Cut.required (six_valid p) run law (fun _ => rfl) experiment ok replay unique
    (fun k _ => variety rfl k)
  have paid : keys.length ≤ 48 := Nat.le_trans need (Cut.fewKeys (six_valid p) run law)
  rw [size] at paid
  contradiction

theorem pressure (allowed : admits q) (ok : Implements q contract)
    (ran : q.returns (experiment.start full) t tr)
    (fits : (backend p).model.attains tr z) :
    Limits p tr z.calls z.ticks ∧ 4 ≤ work loads tr ∧ 2 ≤ work stores tr ∧
      (z.latency < 10 → work stores tr ≤ 3 → 8 ≤ work loads tr + work pairs tr) := by
  obtain ⟨l,law,init,replay⟩ := allowed _ _ ran
  obtain ⟨byTime,batch,len,rep⟩ := fits
  have capacity := limits rep
  rw [len] at capacity
  obtain ⟨plan,legal,_,done⟩ := byTime
  have run : (backend p).Run tr plan z.latency := ⟨legal,done⟩
  have change : ∀ j ∈ cells, experiment.extract (experiment.start full) j ≠ difference full j := by
    intro j _
    rw [initial]
    simp [difference,full]
  obtain ⟨read,write⟩ := run.traffic law init ok replay unique (fun k _ => essential k)
    (List.nodup_finRange 32) change
  rw [size] at read
  rw [List.length_finRange] at write
  have src := V3.input tr
  have dst := V3.output tr
  refine ⟨capacity,by omega,by omega,?_⟩
  intro short few
  have byNine : (backend p).Run tr plan nine.deadline :=
    ⟨legal,fun s h => Nat.le_trans (done s h) (Nat.le_of_lt_succ short)⟩
  have same : ∃ v, ∀ j, l.initial j = v := ⟨0xaa,fun j => (congrFun init j).trans (initial _ j)⟩
  have spill := Cut.spill (nine_valid p) byNine law rfl same experiment ok replay fast early
  have count := collective rfl (by omega) spill
  have := earlyBytes tr
  omega

theorem dominates (allowed : admits q) (ok : Implements q contract)
    (ran : q.returns (experiment.start full) t tr)
    (fits : (backend p).model.attains tr z) : ∃ a ∈ frontier p, a.dominates z := by
  have floor := latency allowed ok ran fits.1
  obtain ⟨limits,rd,wr,tight⟩ := pressure allowed ok ran fits
  have rateBound (n : Nat) (enough : n ≤ work loads tr + work stores tr) :
      z.calls * n ≤ z.ticks * 4 := Nat.le_trans (Nat.mul_le_mul_left _ enough) limits.memory
  have ordinary := rateBound 6 (by omega)
  by_cases openPipe : p = .openPipe
  · subst p
    exact ⟨free,List.mem_cons_self,floor,by simp only [free]; omega⟩
  by_cases late : 10 ≤ z.latency
  · refine ⟨mixed,?_,late,by simp only [mixed]; omega⟩
    cases p <;> first | contradiction | decide +kernel
  have adverse : 8 ≤ work loads tr + work stores tr ∨ 8 ≤ work loads tr + work pairs tr := by
    by_cases high : work stores tr ≤ 3
    · exact Or.inr (tight (by omega) high)
    exact Or.inl (by omega)
  cases p with
  | openPipe => contradiction
  | ports =>
    refine ⟨scalar,List.mem_cons_self,floor,?_⟩
    have least : z.calls * 8 ≤ z.ticks * 4 := adverse.elim (rateBound _) fun h =>
      Nat.le_trans (Nat.mul_le_mul_left _ h) limits.result
    simp only [scalar]
    omega
  | pairs =>
    refine ⟨split,List.mem_cons_self,floor,?_⟩
    simp only [split]
    by_cases many : 7 ≤ work loads tr + work stores tr
    · have := rateBound 7 many
      omega
    have enough : 4 ≤ work pairs tr := by omega
    have least : z.calls * 4 ≤ z.ticks * 2 :=
      Nat.le_trans (Nat.mul_le_mul_left _ enough) limits.pair
    omega

theorem excludes (p : Issue) :
    Covers (backend p).model contract admits (frontier p) := by
  intro other allowed ok _
  obtain ⟨t,tr,ran⟩ := (ok.total _ (experiment.legal full)).2
  exact ⟨tr,⟨_,_,experiment.legal full,ran⟩,fun _ fits => dominates allowed ok ran fits⟩

theorem bounds (p : Issue) : Covers (V3.clock p) contract admits (frontier p) :=
  (excludes p).transport (erase p)

theorem clean (p : Issue) : Antichain (frontier p) := by cases p <;> decide +kernel

end Accelerando.Bitset
