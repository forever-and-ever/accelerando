import Accelerando.Core.Orders
import Accelerando.Results.Dense.Tile
import Accelerando.Results.Dense.Launch

namespace Accelerando.Dense.Tiles
open AArch64 AArch64.Block AArch64.Panel Joint V3.Weave

def emit (op : Logic) (js : List Nat) (n : Nat) :=
  le (0xd2800003 + 32*n) ++ (js.flatMap (code op) ++ end512 320)

variable {js ks : List Nat} {op : Logic} {n : Nat}

theorem body (op : Logic) (ok : js.Perm (List.range 16)) :
    split512 (js.flatMap (code op) ++ end512 320) = some (js.flatMap (tile op)) := by
  have length : (js.flatMap (code op)).length = 320 := by
    simp [List.length_flatMap,size,List.map_const',ok.length_eq]
  have endLen : (end512 320).length = 24 := by decide
  unfold split512
  simp only [List.length_append,endLen,length,Nat.add_sub_cancel]
  have cut : (js.flatMap (code op) ++ end512 320).drop 320 = end512 320 :=
    by rw [← length, List.drop_left]
  have take : (js.flatMap (code op) ++ end512 320).take 320 = js.flatMap (code op) :=
    by rw [← length, List.take_left]
  simp [cut,take,guard]
  exact parse op fun _ mem => List.mem_range.mp (ok.mem_iff.mp mem)

theorem accepts (op : Logic) (ok : js.Perm (List.range 16)) (lo : 0 < n) (hi : n < 65536) :
    Recognizes op n (emit op js n) (summary op js) := by
  refine ⟨?_,?_,computed op ok⟩
  · rw [emit,movz lo hi,open512,body op ok]
    obtain ⟨t,run,order,writes⟩ := sweep_tiles (js := js) op {}
      (fun _ mem => List.mem_range.mp (ok.mem_iff.mp mem))
      (ok.nodup_iff.mpr List.nodup_range) (by simp [vacant])
    simp [summarize,run,order,writes,summary]
  have base : ((List.range 16).flatMap row).Perm sweep := by decide +kernel
  exact (ok.flatMap_right row).trans base

theorem certified (op : Logic) (ok : js.Perm (List.range 16))
    (lo : 0 < n) (hi : n < 65536) : Peak op n 5 hi (emit op js n) :=
  specialize (accepts op ok lo hi) lo hi

private theorem order_inj (h : js.flatMap row = ks.flatMap row) : js = ks := by
  induction js generalizing ks with
  | nil => cases ks <;> simp [row] at h ⊢
  | cons j js ih =>
    cases ks with
    | nil => simp [row] at h
    | cons k ks =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      have eq : 2*j = 2*k := congrArg Prod.snd (List.cons.inj h).1
      have : j = k := by omega
      subst k
      rw [ih (List.append_cancel_left h)]

theorem distinct (a : js.Perm (List.range 16)) (b : ks.Perm (List.range 16))
    (lo : 0 < n) (hi : n < 65536) (same : emit op js n = emit op ks n) : js = ks := by
  have left := (accepts op a lo hi).1
  rw [same,(accepts op b lo hi).1,Option.some.injEq,Prod.mk.injEq] at left
  exact order_inj (congrArg Deck.order left.2.symm)

def count := 20922789888000

def indexed (op : Logic) (n : Nat) (k : Fin count) := emit op (Orders.unpack 16 k) n

theorem family (op : Logic) (lo : 0 < n) (hi : n < 65536) :
    (∀ i, Peak op n 5 hi (indexed op n i)) ∧
    (∀ i j, indexed op n i = indexed op n j → i = j) := by
  refine ⟨fun i => certified op (Orders.perm 16 i) lo hi,?_⟩
  intro i j eq
  have factor : count = Orders.count 16 := by decide
  apply Fin.ext
  apply Orders.distinct (n := 16) (factor ▸ i.isLt) (factor ▸ j.isLt)
  exact distinct (op := op) (Orders.perm 16 i) (Orders.perm 16 j) lo hi eq

/-- No two specializations can share an encoding, including across
    operations and lengths. Recover both parameters from the decoder. -/
theorem injective {f g : Logic} {m : Nat} {i j : Fin count}
    (small : 0 < n) (bound : n < 65536) (other : 0 < m) (endAt : m < 65536)
    (eq : indexed f n i = indexed g m j) : f = g ∧ n = m ∧ i = j := by
  have a := accepts f (Orders.perm 16 i) small bound
  have b := accepts g (Orders.perm 16 j) other endAt
  have left := a.1
  unfold indexed at eq
  rw [eq,b.1,Option.some.injEq,Prod.mk.injEq] at left
  obtain ⟨rfl,deckEq⟩ := left
  have hit := a.2.2 0
  rw [← deckEq,b.2.2,Option.some.injEq] at hit
  have opEq : f = g := by cases f <;> cases g <;> first | rfl | contradiction
  subst g
  exact ⟨rfl,rfl,(family f small bound).2 i j eq⟩

end Accelerando.Dense.Tiles
