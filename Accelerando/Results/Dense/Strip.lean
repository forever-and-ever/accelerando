import Accelerando.Models.V3.Ribbon
import Accelerando.Schedule.Retiming
import Accelerando.Results.Dense.Optimal

namespace Accelerando.Dense.Strip
open AArch64.Panel V3.Weave Joint

variable {seq : Order}

def full (seq : Order) := parts seq true true

theorem subset (seq : Order) (a b : Bool) : (parts seq a b).Sublist (full seq) := by
  unfold full parts
  apply List.Sublist.append
  · apply List.Sublist.append
    · apply List.Sublist.append
      · cases a <;> simp
      exact .refl _
    exact .refl _
  cases b <;> simp

def form (v : Part) := (operation (uniformPhase 0) (0,v)).form
def strip := V3.Rename.pack form

def ticket (seq : Order) (v : Part) := strip.tick (full seq) v

theorem compressed (h : seq.Perm sweep) :
    demand strip.width (full seq) = 543 := by
  unfold full
  rw [demand_perm _ (local_perm h true true)]
  decide +kernel

theorem bounds (h : seq.Perm sweep) {v : Part} (mem : v ∈ full seq) :
    ticket seq v ≤ 18 ∧ (5 ≤ strip.width v → ticket seq v ≤ 17) := by
  have len := strip.within mem
  rw [compressed h] at len
  have small : 3 ≤ strip.width v := by
    change 3 ≤ V3.Rename.width (form v)
    cases form v <;> decide
  change strip.rank _ _ / 30 ≤ 18 ∧ (5 ≤ _ → strip.rank _ _ / 30 ≤ 17)
  omega

def gate (seq : Order) (a : Nat) : Id → Nat
  | (p,v) => beginAt (a+p) + ticket seq v

theorem unique (h : seq.Perm sweep) : (full seq).Nodup :=
  (local_perm h true true).nodup_iff.mpr (unique_parts true true)

theorem sorted (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (stream φ n seq).order.Pairwise fun x y => gate seq a x ≤ gate seq a y := by
  rw [stream,List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_map.mpr
    (((strip.order (unique h)).sublist (subset seq _ _)).imp ?_),
    List.pairwise_lt_range.imp ?_⟩
  · exact fun {_ _} le => Nat.add_le_add_left le _
  intro p q lt x hx y hy
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
  have sep := spacing (a+p) (a+q) (by omega)
  have small := (bounds h ((subset ..).subset mem)).1
  simp only [gate]
  omega

private theorem short (h : seq.Perm sweep) :
    ∀ d ∈ footprint .single (strip.loom (full seq)).plan, d.tick < 21 := by
  intro d hd
  obtain ⟨s,slot,used⟩ := List.mem_flatMap.mp hd
  obtain ⟨v,inSeq,rfl⟩ := List.mem_map.mp slot
  obtain ⟨u,billed,rfl⟩ := List.mem_map.mp used
  have now := (V3.Rename.accounts (form v) u billed).2
  change ticket seq v + u.tick < 21
  have bound := (bounds h inSeq).1
  omega

def front (seq : Order) (φ : Phase) (n a : Nat) :=
  (stream φ n seq).order.map fun i =>
    (⟨gate seq a i,(stream φ n).frame.front i⟩ : Slot V3.Unit)

private theorem within (seq : Order) (φ : Phase) (n a : Nat) :
    (front seq φ n a).Sublist
      ((strip.loom (full seq)).copies n (fun p => beginAt (a+p))).plan := by
  simp only [front,stream,Loom.plan,Loom.copies,Ribbon.loom,List.map_flatMap,
    List.map_map,Function.comp_def,gate,Stream.frame,launch_form]
  generalize List.range n = xs
  induction xs with
  | nil => exact .refl _
  | cons p ps ih =>
    simp only [List.flatMap_cons]
    apply List.Sublist.append _ ih
    exact (subset seq _ _).map _

private theorem headroom (seq : Order) (φ : Phase) (n : Nat) :
    ((origins n).flatMap (front seq φ n)).Sublist
      ((strip.loom (full seq)).copies (3*n) beginAt).plan := by
  have rows : List.range (3*n) = List.range n ++
      (List.range n).map (n+·) ++ (List.range n).map (2*n+·) := by
    rw [show 3*n = n+n+n by omega,List.range_add,List.range_add (n := n),Nat.two_mul]
  simp only [origins,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [← List.append_assoc]
  have inc := ((within seq φ n 0).append (within seq φ n n)).append (within seq φ n (2*n))
  simpa only [Loom.plan,Loom.copies,rows,List.flatMap_append,List.flatMap_map,List.map_append,
    List.map_flatMap,List.map_map,Function.comp_def,Nat.zero_add] using inc

theorem ready (h : seq.Perm sweep) (φ : Phase) (n : Nat) :
    Fits supply (footprint (.periodic (64*n)) ((origins n).flatMap (front seq φ n))) := by
  apply Fits.thin _ (footprint_sublist (headroom seq φ n) _)
  have first := strip.pack (V3.Rename.budget form) (unique h)
  exact Loom.space (fun _ _ => rfl) first (short h)
    (by unfold beginAt; intros; omega) (by unfold beginAt; intros; omega)

end Accelerando.Dense.Strip
