import Accelerando.Core.Switch
import Accelerando.ISA.AArch64.Fork
import Accelerando.Models.V3.Splice
import Accelerando.Results.Dense.Exclusion

namespace Accelerando.Dense.Fork
open AArch64.AAPCS64 AArch64.Panel AArch64.Block AArch64.Fork V3.Weave

def tree : List Op :=
  [.xor 3 0 1,.xor 4 0 2,.test 3 6 true 3,.test 4 6 false 4,.jump 109,
   .test 4 6 false 3,.jump 299,.jump 10,.jump 201]

def landing (j : Fin 4) := 17 + 96*j.val
def leaf (code : List Nat) (pc : Nat) := (code.drop (4*pc)).take 348

def Ready (code : List Nat) :=
  code.length = 1576 ∧ parse (code.take 36) = some tree ∧
    ∀ j, parse ((code.drop (4*landing j)).take 8) = some [.nop,.nop]

def Checked (f : Logic) (n : Nat) (code : List Nat) :=
  Ready code ∧ ∀ j, let bytes := leaf code (landing j+2)
                    Recognizes f n bytes (scan bytes)

instance (code : List Nat) : Decidable (Ready code) := by unfold Ready; infer_instance

instance (f : Logic) (n : Nat) (code : List Nat) : Decidable (Checked f n code) := by
  unfold Checked; infer_instance

def select (r : Registers) : Fin 4 :=
  let a := (r.x 0 ^^^ r.x 1).getLsbD 6
  let b := (r.x 0 ^^^ r.x 2).getLsbD 6
  if a then if b then 3 else 2 else if b then 1 else 0

def scratch (r : Registers) :=
  {r with x := fun i => if i = 4 then r.x 0 ^^^ r.x 2
    else if i = 3 then r.x 0 ^^^ r.x 1 else r.x i}

def path : List Use := [.xor 3 0 1,.xor 4 0 2,.test 3,.test 4,.jump]

def runHeader (code : List Nat) (r : Registers) : Option AArch64.Fork.Cursor := do
  let x ← run (← parse (code.take 36)) 5 ⟨0,r,[]⟩
  let tail ← parse ((code.drop (4*x.pc)).take 8)
  let y ← run tail 2 {x with pc := 0}
  return {y with pc := x.pc+y.pc}

theorem decision (r : Registers) :
    run tree 5 ⟨0,r,[]⟩ = some ⟨landing (select r),scratch r,path⟩ := by
  cases a : (r.x 0)[6] <;> cases b : (r.x 1)[6] <;>
    cases c : (r.x 2)[6] <;> simp [tree,run,exec,select,a,b,c,landing,path,scratch] <;> rfl

theorem arrives {code : List Nat} (h : Ready code) (r : Registers) :
    runHeader code r = some ⟨landing (select r)+2,scratch r,path ++ [.nop,.nop]⟩ := by
  unfold runHeader
  simp [h.2.1,decision,h.2.2]
  rfl

inductive Gate where
  | left | right | first | second | go | pad | pad'
  deriving DecidableEq, Repr

def header : Stream Gate where
  order := [.left,.right,.first,.second,.go,.pad,.pad']
  beat
    | .first => {form := .choice,inputs := [.left]}
    | .second => {form := .choice,inputs := [.right]}
    | .go => {form := .choice}
    | _ => {form := .integer}

def enter (code : List Nat) (s : Entry) : Option (Nat × Entry × Stream Gate) := do
  let h ← runHeader code s.regs
  guard (h.log = path ++ [.nop,.nop])
  return (h.pc,⟨h.regs,s.data⟩,header)

abbrev Label := Gate ⊕ Id

def route (code : List Nat) : Behavior Entry (Stream Label) :=
  .switch (enter code) (fun pc => routine record (leaf code pc)) Stream.splice

def stepIn (s : Entry) : Entry := ⟨scratch s.regs,s.data⟩

private theorem starts {code : List Nat} (h : Ready code) (s : Entry) :
    enter code s = some (landing (select s.regs)+2,stepIn s,header) := by
  unfold enter
  rw [arrives h]
  rfl

private theorem valid_after {n : Nat} {s : Entry} (h : valid n s.regs) :
    valid n (stepIn s).regs := by
  constructor
  · intro i hi
    have lt : i < 3 := by simp at hi; omega
    simpa [stepIn,scratch,addr,show i ≠ 3 by omega,show i ≠ 4 by omega] using h.1 i hi
  intro i hi
  have lt : i < 3 := by simp at hi; omega
  simpa [stepIn,scratch,addr,show i ≠ 3 by omega,show i ≠ 4 by omega] using h.2 i hi

variable {code : List Nat} {f : Logic} {n : Nat}

theorem correct (ok : Checked f n code) (lo : 0 < n) (hi : n < 65536) :
    Implements (route code) (contract (512*n) (eval f)) := by
  apply Behavior.dispatch (fun _ => contract (512*n) (eval f))
  intro s pre
  refine ⟨_,_,_,starts ok.1 s,Dense.correct record (ok.2 _) lo hi,
    ⟨pre.1,valid_after pre.2⟩,?_⟩
  intro t post
  have kept : abi.expect (stepIn s).regs = abi.expect s.regs := by
    simp [abi,view,stepIn,scratch]
    funext i
    rw [if_neg (by omega),if_neg (by omega)]
  have reads : inputs (stepIn s) = inputs s := by
    funext k
    cases h : k.1 <;> simp [inputs,stepIn,addr,scratch,h]
  refine ⟨post.1.trans kept,post.2.trans ?_⟩
  change written (stepIn s) _ _ = written s _ _
  rw [written,reads]
  rfl

def order (code : List Nat) (r : Registers) :=
  (scan (leaf code (landing (select r)+2))).order

def combined (seq : Strip.Order) (φ : Phase) (n : Nat) := header.splice (stream φ n seq)

theorem emitted {s t : Entry} {tr : Stream Label} (ok : Checked f n code)
    (lo : 0 < n) (hi : n < 65536) (pre : valid (512*n) s.regs)
    (ran : (route code).returns s t tr) :
    tr = combined (order code s.regs) (phase s.regs) n := by
  obtain ⟨k,m,a,b,found,ret,rfl⟩ := ran
  rw [starts ok.1] at found
  cases found
  rw [Dense.emitted record (ok.2 _) lo hi (valid_after pre) ret]
  have same : phase (stepIn s).regs = phase s.regs := by
    funext b
    cases b <;> rfl
  simp only [record,same]
  rfl

theorem header_well : header.Well := by
  refine ⟨by decide,?_⟩
  intro i _
  cases i <;> simp [header,Beat.well,V3.loads,V3.stores]

def reads : Label → List Mask.Key := Sum.elim (fun _ => []) touched

theorem admission (ok : Checked f n code) (lo : 0 < n) (hi : n < 65536) :
    admits f hi (route code) := by
  refine cover (I := Label) (f := eval f) (n := n) (hi := hi) (q := route code)
    (correct ok lo hi) ?_ (combined (order code baseCase) (phase baseCase) n) ?_ reads ?_ ?_
  · rintro tr ⟨s,t,pre,h⟩
    obtain rfl := emitted ok lo hi pre.2 h
    exact header_well.splice (Strip.formed (ok.2 (select s.regs)).2.1 _ _)
  · intro x t tr ran
    let e := trial (small hi) (eval f)
    exact emitted (s := e.start x) ok lo hi (e.legal x).2 ran
  · rintro (i|i) _
    · exact Nat.zero_le _
    exact read_width (phase baseCase) n i
  intro b j lt
  obtain ⟨i,mem,h⟩ := reach (ok.2 (select baseCase)).2.1 (phase baseCase) n b j lt
  exact ⟨.inr i,List.mem_append_right _ (List.mem_map_of_mem mem),h⟩

end Accelerando.Dense.Fork
