import Accelerando.Models.V3.Weave
import Accelerando.Results.Dense.Concrete

namespace Accelerando.Dense
open AArch64.Panel AArch64.AAPCS64 V3.Weave

/-- The name space is infinite. Rival streams need not respect the
    witness naming convention or even contain a loop. -/
inductive Part where
  | enter
  | beat (k : Kind) (i : Nat)
  | add (r : Nat)
  | sub | branch | leave
  deriving Repr, DecidableEq

abbrev Id := Nat × Part
abbrev Phase := Bool → Fin 8

def phase (r : Registers) : Phase := fun b =>
  ⟨(addr r (if b then 2 else 1) / 16 + 8 - addr r 0 / 16 % 8) % 8,
    Nat.mod_lt _ (by decide)⟩

def column (φ : Phase) (k : Kind) (i : Nat) :=
  let origin := match k with
    | .left => (φ false).val
    | .right => (φ true).val
    | _ => 0
  i/8*8 + (origin+i)%8

theorem same_line (φ : Phase) (k : Kind) (i : Nat) :
    column φ k i / 8 = i/8 := by simp only [column]; omega

theorem column_inj (φ : Phase) (k : Kind) (i j : Nat)
    (same : column φ k i = column φ k j) : i = j := by
  have line := same_line φ k i
  rw [same,same_line] at line
  simp only [column] at same
  omega

def twin (i : Nat) := 2*(i/2)+(1-i%2)
def back (p : Nat) (a : Part) : List Id := if p = 0 then [] else [(p-1,a)]

def data (φ : Phase) (p : Nat) (k : Kind) (i : Nat) : Beat Id :=
  let banks := [column φ k i % 8]
  match k with
  | .left => {form := .wide,inputs := back p (.add 1),banks}
  | .right => {form := .wide,inputs := back p (.add 2),banks}
  | .mix => {form := .vector,inputs := [(p,.beat .left i),(p,.beat .right i)]}
  | .write =>
    {form := .vectorStore,inputs := (p,.beat .mix i) :: back p (.add 0),
     banks,twin := some ((p,.beat .write (twin i)),i%2 == 0)}

def operation (φ : Phase) : Id → Beat Id
  | (_, .enter) => {form := .integer}
  | (p, .beat k i) => data φ p k i
  | (p, .add r) => {form := .integer,inputs := back p (.add r)}
  | (p, .sub) => {form := .integer,inputs := [if p = 0 then (0,.enter) else (p-1,.sub)]}
  | (p, .branch) => {form := .choice,inputs := [(p,.sub)]}
  | (_, .leave) => {form := .ret}

def parts (seq : List AArch64.Panel.Name) (first last : Bool) : List Part :=
  (if first then [.enter] else []) ++ seq.map (fun v => .beat v.1 v.2) ++
    [.add 1,.add 2,.add 0,.sub,.branch] ++ (if last then [.leave] else [])

def block (n p : Nat) := parts sweep (p == 0) (p+1 == n)

def stream (φ : Phase) (n : Nat) (seq : List AArch64.Panel.Name := sweep) : Stream Id where
  order := (List.range n).flatMap fun p =>
    (parts seq (p == 0) (p+1 == n)).map (p,·)
  beat := operation φ

def record (r : Registers) (n : Nat) (d : Deck) := stream (phase r) n d.order

theorem recorded (r : Registers) (n : Nat) (f : AArch64.Block.Logic) :
    record r n (deck f) = stream (phase r) n := by rw [record,(sectors f).2.1]

def mask (f : AArch64.Block.Logic) (n : Nat) := routine record (image f n)

def live (first last : Bool) : Part → Prop
  | .enter => first = true
  | .beat _ i => i < 32
  | .add i => i < 3
  | .sub | .branch => True
  | .leave => last = true

theorem sweep_mem (k : Kind) (i : Nat) : (k,i) ∈ sweep ↔ i < 32 := by
  have small : ∀ v ∈ sweep, v.2 < 32 := by decide +kernel
  constructor
  · exact small (k,i)
  intro lt
  have all (t : Kind) : ∀ j : Fin 32, (t,j.val) ∈ sweep := by cases t <;> decide +kernel
  exact all k ⟨i,lt⟩

theorem parts_mem (a b : Bool) (v : Part) : v ∈ parts sweep a b ↔ live a b v := by
  cases v <;> cases a <;> cases b <;>
    simp [parts,live,List.mem_map,sweep_mem] <;> try omega

theorem unique_parts (a b : Bool) : (parts sweep a b).Nodup := by
  cases a <;> cases b <;> decide +kernel

theorem occurrence (φ : Phase) (n p : Nat) (v : Part) :
    (p,v) ∈ (stream φ n).order ↔ p < n ∧ live (p == 0) (p+1 == n) v := by
  simp [stream,List.mem_flatMap,parts_mem]

theorem unique_order (φ : Phase) (n : Nat) : (stream φ n).order.Nodup := by
  rw [List.Nodup,stream,List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_map.mpr ((unique_parts _ _).imp ?_),
    List.pairwise_lt_range.imp ?_⟩
  · intro x y ne eq
    exact ne (congrArg Prod.snd eq)
  intro p q lt x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Nat.ne_of_lt lt (congrArg Prod.fst eq)

theorem formed (φ : Phase) (n : Nat) : (stream φ n).Well := by
  refine ⟨unique_order _ _,?_⟩
  rintro ⟨p,v⟩ mem
  rw [occurrence] at mem
  cases v with
  | beat k i =>
    have small : i < 32 := mem.2
    cases k <;> simp [Beat.well,show (stream φ n).beat = operation φ from rfl,operation,
      data,V3.loads,V3.stores,occurrence,live,mem.1]
    all_goals try omega
    have partner : ∀ j : Fin 32, twin j < 32 ∧ twin (twin j) = j.val ∧
        (twin j % 2 == 0) = !(j.val%2 == 0) := by decide +kernel
    exact ⟨by omega,partner ⟨i,small⟩⟩
  | _ => simp [Beat.well,show (stream φ n).beat = operation φ from rfl,operation,
      V3.loads,V3.stores]

namespace Strip

abbrev Order := List AArch64.Panel.Name

variable {seq : Order}

theorem local_perm (h : seq.Perm sweep) (a b : Bool) :
    (parts seq a b).Perm (parts sweep a b) := by
  unfold parts
  exact (((h.map _).append_left _).append_right _).append_right _

theorem perm (h : seq.Perm sweep) (φ : Phase) (n : Nat) :
    (stream φ n seq).order.Perm (stream φ n).order := by
  simp only [stream]
  generalize List.range n = xs
  induction xs with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [List.flatMap_cons]
    exact ((local_perm h _ _).map _).append ih

theorem formed (h : seq.Perm sweep) (φ : Phase) (n : Nat) :
    (stream φ n seq).Well := by
  have same := perm h φ n
  refine ⟨same.nodup_iff.mpr (unique_order ..),?_⟩
  intro i hi
  have ok := (Dense.formed φ n).2 i (same.mem_iff.mp hi)
  simp only [Beat.well,same.mem_iff] at ok ⊢
  exact ok

end Strip
end Accelerando.Dense
