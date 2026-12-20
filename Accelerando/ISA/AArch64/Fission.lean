import Accelerando.ISA.AArch64.Lift
import Accelerando.ISA.Rewrite

namespace Accelerando.AArch64.Extend.Fission
open ISA.Layout

variable (code : List Insn) (split : Nat → Bool)

def get (i : Nat) := (code[i]?).getD ret

def width (pc : Nat) : Nat := match get code pc with
  | .pair .. => if split pc then 2 else 1
  | _ => 1

def loc := mark (width code split)

def emit (pc : Nat) : List Insn :=
  let toAddr := loc code split
  match get code pc with
  | .pair v w n k => if split pc then [.write v n k,.write w n (k+1)] else [.pair v w n k]
  | .core (.again d) =>
    [.core (.again (toAddr pc - toAddr (pc-d) + (d-pc)))]
  | .core (.skip n b d) =>
    [.core (.skip n b (toAddr (pc+d) - toAddr pc))]
  | i => [i]

def image := paste (emit code split) code.length

def short : Insn → Bool
  | .core (.again d) => d ≤ 2^17
  | .core (.skip _ _ d) => d < 2^12
  | _ => true

theorem bounds (i : Nat) : 1 ≤ width code split i ∧ width code split i ≤ 2 := by
  cases h : split i <;> simp only [width,h] <;> split <;> decide

theorem exactly (i : Nat) : (emit code split i).length = width code split i := by
  simp only [emit,width]
  cases get code i <;> first | rfl | skip
  · rename_i c; cases c <;> rfl
  cases split i <;> rfl

theorem move (m n : Nat) (le : m ≤ n) :
    loc code split m + (n-m) ≤ loc code split n ∧
    loc code split n ≤ loc code split m + 2*(n-m) :=
  span _ _ _ le 2 (bounds code split)

variable {code}
private theorem atWord {pc : Nat} {i : Insn} (hit : code[pc]? = some i) :
    get code pc = i := by simp [get,hit]

theorem fetch {pc : Nat} {i : Insn} (hit : code[pc]? = some i) (j : Nat)
    (inside : j < width code split pc) :
    (image code split)[loc code split pc+j]? = (emit code split pc)[j]? :=
  here _ _ (List.getElem?_eq_some_iff.mp hit).choose (fun i _ => exactly code split i) _
    (by rwa [exactly])

private theorem proper {pc : Nat} {i : Insn} (read : code[pc]? = some i)
    (ok : i.valid) (near : short i) :
    (emit code split pc).all Insn.valid := by
  simp only [emit,atWord read]
  cases i <;> try exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩
  case pair v w n k =>
    cases split pc <;> simp [Insn.valid] at ok ⊢ <;> omega
  case core i =>
    cases i <;> try exact Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩
    case again d =>
      have := move code split (pc-d) pc (by omega)
      simp [Insn.valid,Stencil.Insn.valid,short] at ok near ⊢
      omega
    case skip n b d =>
      have := move code split pc (pc+d) (by omega)
      simp [Insn.valid,Stencil.Insn.valid,short] at ok near ⊢
      omega

theorem valid (ok : code.all Insn.valid) (near : code.all short) :
    (image code split).all Insn.valid := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨pc,live,mem⟩ := List.mem_flatMap.mp hj
  have fetch := List.getElem?_eq_getElem (List.mem_range.mp live)
  have member := List.mem_iff_getElem?.mpr ⟨_,fetch⟩
  exact List.all_eq_true.mp (proper split fetch (List.all_eq_true.mp ok _ member)
    (List.all_eq_true.mp near _ member)) j mem

variable {pc : Nat} {s : State} {r : Region}

def Simulate (code : List Insn) (pc : Nat) (r : Region) (s : State) (i : Insn) :=
  ∃ z, (cpu r).Path (image code split) (loc code split pc) s z (loc code split (next s pc i))
    (eval s i) ∧ z.flatMap Insn.ops = i.ops ∧ 1 ≤ z.length

private theorem unchanged {i : Insn} (hit : code[pc]? = some i) (live : i ≠ ret)
    (ok : permits r s i) (same : emit code split pc = [i])
    (linear : ∀ p, next s p i = p+1) :
    Simulate split code pc r s i := by
  have atPc := fetch split hit 0 (bounds code split pc).1
  have step : width code split pc = 1 := (exactly code split pc).symm.trans (by rw [same]; rfl)
  rw [same,Nat.add_zero] at atPc
  refine ⟨[i],?_,by simp,by simp⟩
  have h := ISA.Cursor.Path.one (c:=cpu r) (s:=s) (i:=i) atPc live ok
  rw [linear,loc,mark,step]
  change (cpu r).Path _ _ _ _ (next s _ i) _ at h
  rw [linear] at h
  exact h

private theorem duo {d e n k : Nat} (hit : code[pc]? = some (.pair d e n k))
    (ok : permits r s (.pair d e n k)) : Simulate split code pc r s (.pair d e n k) := by
  by_cases h : split pc = true
  · have size : width code split pc = 2 := by simp [width,atWord hit,h]
    have left := fetch split hit 0 (by omega)
    have right := fetch split hit 1 (by omega)
    simp only [emit,atWord hit,h,ite_true,Nat.add_zero] at left right
    have a : permits r s (.write d n k) := ok.1
    have b : permits r (eval s (.write d n k)) (.write e n (k+1)) := by
      simp only [permits,eval,Nat.mul_succ,← Nat.add_assoc]
      exact ok.2
    have first := ISA.Cursor.Path.one (c:=cpu r) (s:=s) (i:=.write d n k) left
      (by simp [cpu,ret]) a
    have second := ISA.Cursor.Path.one (c:=cpu r) (s:=eval s (.write d n k))
      (i:=.write e n (k+1)) right (by simp [cpu,ret]) b
    refine ⟨[.write d n k,.write e n (k+1)],?_,rfl,by simp⟩
    have pair := first.thenDo second
    change (cpu r).Path _ _ _ _ (loc code split pc+2)
      (eval (eval s (.write d n k)) (.write e n (k+1))) at pair
    change (cpu r).Path _ _ _ _ (loc code split (pc+1)) _
    rw [show loc code split (pc+1) = loc code split pc+2 by unfold loc; rw [mark,size]]
    simp only [eval,Nat.mul_succ,← Nat.add_assoc,List.cons_append,List.nil_append] at pair ⊢
    exact pair
  exact unchanged split hit (by simp [ret]) ok (by simp [emit,atWord hit,h]) fun _ => rfl

private theorem back {d : Nat} (hit : code[pc]? = some (.core (.again d))) :
    Simulate split code pc r s (.core (.again d)) := by
  let f := loc code split
  let dist := f pc - f (pc-d) + (d-pc)
  have atPc := fetch split hit 0 (bounds code split pc).1
  simp only [emit,atWord hit,Nat.add_zero] at atPc
  have one := ISA.Cursor.Path.one (c:=cpu r) (s:=s) (i:=.core (.again dist)) atPc
    (by simp [cpu,ret]) trivial
  refine ⟨[.core (.again dist)],?_,rfl,by simp⟩
  have diff : f pc - dist = f (pc-d) := by
    have lo : f (pc-d) + (pc-(pc-d)) ≤ f pc := (move code split _ _ (by omega)).1
    by_cases h : pc < d
    · have zero : f (pc-d) = 0 := by rw [Nat.sub_eq_zero_of_le (by omega)]; rfl
      unfold dist; omega
    unfold dist; omega
  have step : f (pc+1) = f pc + 1 := by simp [f,loc,mark,width,atWord hit]
  change (cpu r).Path _ _ _ _ (if s.reg.carry then f pc-dist else f pc+1) s at one
  change (cpu r).Path _ _ _ _ (f (if s.reg.carry then pc-d else pc+1)) s
  rw [diff,← step] at one
  rw [apply_ite f]; exact one

private theorem forward {n b d : Nat} (hit : code[pc]? = some (.core (.skip n b d))) :
    Simulate split code pc r s (.core (.skip n b d)) := by
  let f := loc code split
  let dist := f (pc+d)-f pc
  have atPc := fetch split hit 0 (bounds code split pc).1
  simp only [emit,atWord hit,Nat.add_zero] at atPc
  have one := ISA.Cursor.Path.one (c:=cpu r) (s:=s) (i:=.core (.skip n b dist)) atPc
    (by simp [cpu,ret]) trivial
  refine ⟨[.core (.skip n b dist)],?_,rfl,by simp⟩
  have diff : f pc + dist = f (pc+d) := by
    have lo : f pc + (pc+d-pc) ≤ f (pc+d) := (move code split _ _ (by omega)).1
    unfold dist; omega
  have step : f (pc+1) = f pc + 1 := by simp [f,loc,mark,width,atWord hit]
  change (cpu r).Path _ _ _ _ (if s.reg.num n / 2^b % 2 = 0 then f pc+dist else f pc+1) s at one
  change (cpu r).Path _ _ _ _ (f (if s.reg.num n / 2^b % 2 = 0 then pc+d else pc+1)) s
  rw [diff,← step] at one
  rw [apply_ite f]; exact one

theorem rewrite (code : List Insn) (r : Region) :
    ISA.Cursor.Rewrite (cpu r) (cpu r) code (image code split) (loc code split)
      Insn.ops Insn.ops := by
  refine ⟨rfl,?_,rfl,?_⟩
  · intro pc hit
    have h := fetch split hit 0 (bounds code split pc).1
    rw [Nat.add_zero,emit,atWord hit] at h
    exact h
  intro pc i hit live s ok
  change Simulate split code pc r s i
  cases i
  case pair => exact duo split hit ok
  case core i =>
    cases i
    case again => exact back split hit
    case skip => exact forward split hit
    all_goals exact unchanged split hit live ok (by simp [emit,atWord hit]) fun _ => rfl
  all_goals exact unchanged split hit live ok (by simp [emit,atWord hit]) fun _ => rfl

end Accelerando.AArch64.Extend.Fission
