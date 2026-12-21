import Accelerando.Bounds.Planes
import Accelerando.Results.Utf8.Solver

namespace Accelerando.Utf8.Factor
open Accelerando.Planes

abbrev Point := Planes.Point Byte Byte Byte
abbrev Masks (w : Nat) := Planes.Tables Byte Byte Byte w

def index (a x : Byte) : Point := (a >>> 4, a &&& 15, x >>> 4)

def Fits {w : Nat} (t : Masks w) (target : Byte → Byte → Fin w → Bool) :=
  ∀ c b a x, t.bits (index a x) = target c b ↔ gate c b a x

def bit (b : Byte) (i : Fin 8) := b.getLsbD i.val

theorem fits (h : mismatch.Closed) :
    Fits (w:=8) ⟨bit ∘ high,bit ∘ low,bit ∘ current⟩
      (fun c b => bit (-(correction c b))) := by
  intro c b a x
  have zero (x y : Byte) : x+y = 0 ↔ x = -y := by
    have eq : -y+y = 0 := by revert y; decide +kernel
    rw [← eq,BitVec.add_left_inj]
  rw [← mismatch.sound h,alarm,zero]
  have form : (⟨bit ∘ high,bit ∘ low,bit ∘ current⟩ : Masks 8).bits (index a x) =
      bit (masks a x) := by
    funext i
    simp [Planes.Tables.bits,index,bit,masks]
  rw [form]
  exact ⟨fun eq => BitVec.eq_of_getLsbD_eq fun i hi => congrFun eq ⟨i,hi⟩,congrArg bit⟩

private def sample (i : Fin 8) : Byte × Byte :=
  match i.val with
  | 0 => (0xc0,0xa0)
  | 1 => (0xc2,0)
  | 2 => (0xe0,0x80)
  | 3 => (0xed,0xa0)
  | 4 => (0xf4,0x90)
  | 5 => (0xf5,0x80)
  | 6 => (0x82,0x80)
  | _ => (0x02,0x80)

private def point (i : Fin 8) := index (sample i).1 (sample i).2

private def group (i : Fin 8) := min i.val 6

private instance (c b a x : Byte) : Decidable (gate c b a x) := by
  unfold gate gateTail
  split <;> first | infer_instance | split <;> infer_instance

private def corner (p q : Point) (u v z : Bool) :=
  let h := if u then p.1 else q.1
  let l := if v then p.2.1 else q.2.1
  let x := if z then p.2.2 else q.2.2
  (h <<< 4 ||| l, x <<< 4)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem splitGroup : ∀ i j : Fin 8, group i ≠ group j →
    ∃ u v z : Bool, let m := corner (point i) (point j) u v z
                    gate 0 0 m.1 m.2 ∧ Planes.Tables.mix (point i) (point j) (index m.1 m.2) := by
  decide +kernel

/-- Each coordinate comes from some ordinary hit. Hence coordinates
    forced on by the ordinary target carry no information here. -/
private theorem anchors : ∀ i : Fin 8,
    let a := (sample i).1
    let x := (sample i).2
    let h := (a &&& 0xf0) ||| 2
    let l := a &&& 15
    let y := if a < 0xc0 then 0 else (0x80 : Byte)
    let z := if 0x80 ≤ x ∧ x < 0xc0 then 0xc2 else (0 : Byte)
    gate 0 0 h y ∧ gate 0 0 l 0 ∧ gate 0 0 z x ∧
      (index h y).1 = (point i).1 ∧ (index l 0).2.1 = (point i).2.1 ∧
      (index z x).2.2 = (point i).2.2 := by decide +kernel

private def ordinary (i : Fin 6) : Fin 8 := ⟨i.val,by omega⟩
private def extra (j : Fin 3) : Fin 8 := ⟨5+j.val,by omega⟩

/-- Even arbitrary (c,b)-dependent targets need all eight bits.
    Six independent error boxes pack alongside *three* states of the
    adjacent-tail test: silence, adjacent tails, stray tail. -/
theorem width {w : Nat} {t : Masks w} {target : Byte → Byte → Fin w → Bool}
    (valid : Fits t target) : 8 ≤ w := by
  let base := target 0 0
  let sig := fun i => t.residual base (point i)
  have restore (i : Fin 8) (k : Fin w) : (base k || sig i k) = t.bits (point i) k := by
    obtain ⟨a,b,c,cover⟩ := anchors i
    exact t.restore _ _ _ ((valid ..).mpr a) ((valid ..).mpr b) ((valid ..).mpr c) cover k
  have used (i : Fin 8) : ∃ k, sig i k := by
    have bad : ¬gate 0 0 (sample i).1 (sample i).2 := by revert i; decide +kernel
    apply Classical.byContradiction
    intro none
    apply bad
    apply (valid ..).mp
    funext k
    change t.bits (point i) k = base k
    have unlit : sig i k = false := Bool.not_eq_true _ |>.mp (fun h => none ⟨k,h⟩)
    rw [← restore,unlit,Bool.or_false]
  have aside (i j : Fin 8) (apart : group i ≠ group j) (k : Fin w)
      (a : sig i k) (b : sig j k) : False := by
    obtain ⟨_,_,_,hit,cut⟩ := splitGroup i j apart
    exact t.clash ((valid ..).mpr hit) cut k a b
  have different : sig 6 ≠ sig 7 := by
    intro eq
    have same : t.bits (point 6) = t.bits (point 7) := by
      funext k; rw [← restore,← restore 7,eq]
    have yes : t.bits (point 6) = target 0 0xe0 := (valid ..).mpr (by decide)
    have no : ¬gate 0 0xe0 (sample 7).1 (sample 7).2 := by decide
    exact no ((valid ..).mp (same.symm.trans yes))
  let variants := fun j : Fin 3 => if j.val = 0 then (fun _ => false) else sig (extra j)
  have distinct (i j : Fin 3) (eq : variants i = variants j) : i = j := by
    have lit (j : Fin 3) (pos : j.val ≠ 0) : variants j ≠ (fun _ => false) := by
      obtain ⟨k,hk⟩ := used (extra j)
      intro blank
      unfold variants at blank
      rw [if_neg pos] at blank
      rw [blank] at hk
      contradiction
    have two : variants 1 ≠ variants 2 := different
    have one := lit 1 (by decide)
    have twice := lit 2 (by decide)
    have zero : variants 0 = (fun _ => false) := rfl
    have cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;> grind
  have room := bank (Census.Code.index 3) (fun i => sig (ordinary i)) variants
    (fun i => used _) (by
      intro i j k a b
      exact Classical.byContradiction (fun ne => aside _ _ (by unfold group ordinary; dsimp; omega) k a b))
    (by
      intro i j k a b
      simp only [variants] at b
      split at b
      · contradiction
      exact aside _ _ (by unfold group ordinary extra; dsimp; omega) k a b) distinct
  exact Nat.le_of_not_gt (fun short => by
    have tiny := Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ 7 by omega)
    omega)

end Accelerando.Utf8.Factor
