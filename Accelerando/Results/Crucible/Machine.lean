import Accelerando.Results.Crucible.Cursor

namespace Accelerando.Crucible
open Widen (Slice Mode contract)
open AArch64 (Memory)
open AArch64.Extend
open AArch64.Stencil (initial returned)
open AArch64.Tile (Entry)

def cond (m : Mode) (g : Nat) := 9 + (frame m g).length
def leave (m : Mode) (g : Nat) := cond m g + 2

theorem fetch (m : Mode) (g : Nat) :
    (image m g)[cond m g]? = some (subtract m g) ∧
    (image m g)[cond m g+1]? = some (back g) ∧
    (image m g)[leave m g]? = some ret := by
  have e : image m g = (setup m g ++ frame m g) ++ [subtract m g,back g,ret] := by
    simp [image,lap]
  have length : cond m g = (setup m g ++ frame m g).length := by simp [cond,setup_size]
  rw [e,leave,length]
  simp only [List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_add_right ..),Nat.sub_self,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl,rfl⟩

theorem row {m : Mode} {g : Nat} (ok : Sound m g) :
    ISA.Cursor.Linear straight (image m g) 0 (setup m g) ∧
    ISA.Cursor.Linear straight (image m g) 9 (frame m g) := by
  refine ⟨⟨ok.2.2.1,?_⟩,⟨ok.2.2.2,?_⟩⟩
  · rw [image,List.append_assoc,List.drop_zero,List.take_left]
  rw [image,List.append_assoc,← setup_size m g,List.drop_left,lap,List.append_assoc,List.take_left]

variable (x : Slice) {g : Nat}

private theorem jump (s : State) :
    x.bank.Path (image x.mode g) (cond x.mode g+1) s [back g]
      (if s.reg.carry then 9 else leave x.mode g) s := by
  have ok := ISA.Cursor.Path.one (c:=x.bank) (s:=s) (fetch x.mode g).2.1
    (by simp [back,Slice.bank,cpu,ret]) trivial
  change x.bank.Path _ _ _ _ (if s.reg.carry then cond x.mode g+1-(13*g+2)
    else cond x.mode g+1+1) s at ok
  rw [show cond x.mode g+1-(13*g+2) = 9 by rw [cond,frame_size]; omega] at ok
  exact ok

private theorem one {old : Memory} {i n : Nat} (s : State) (start : At x old n i 0 s)
    (ok : Sound x.mode g) (room : i+amount x.mode g ≤ x.n) :
    ∃ t, x.bank.Path (image x.mode g) 9 s (lap x.mode g)
      (if amount x.mode g ≤ n then 9 else leave x.mode g) t ∧
      At x old ((2^64+n-amount x.mode g)%2^64) (i+amount x.mode g) 0 t := by
  obtain ⟨safe,done⟩ := body x g room _ start
  have a := walk (row ok).2 safe
  let z := (frame x.mode g).foldl x.bank.step s
  have b : x.bank.Path (image x.mode g) 9 s (frame x.mode g ++ [subtract x.mode g])
      (cond x.mode g+1) (eval z (subtract x.mode g)) :=
    a.advance (fetch x.mode g).1 (by simp [cpu,subtract,ret]) trivial
  have c := jump x (g:=g) (eval z (subtract x.mode g))
  obtain ⟨valid,again⟩ := x.decrease old z _ _ (amount x.mode g) done
  change (eval z (subtract x.mode g)).reg.carry = true ↔ _ at again
  simp only [again] at c
  refine ⟨_,?_,valid⟩
  exact (show lap x.mode g = (frame x.mode g ++ [subtract x.mode g]) ++ [back g] by
    rw [List.append_assoc]; rfl) ▸ b.thenDo c

private theorem loop {old : Memory} (ok : Sound x.mode g)
    (step : 0 < amount x.mode g) (j i : Nat) (s : State)
    (start : At x old (j*amount x.mode g) i 0 s)
    (room : i+(j+1)*amount x.mode g = x.n) :
    ∃ t, x.bank.Path (image x.mode g) 9 s (List.replicate (j+1) (lap x.mode g)).flatten
      (leave x.mode g) t ∧ t.mem = x.render old x.n := by
  induction j generalizing s i with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at room
    obtain ⟨u,a,z⟩ := one x s start ok (Nat.le_of_eq room)
    rw [Nat.zero_mul,if_neg (by omega)] at a
    have last := z.wrote
    rw [Nat.zero_mul,Nat.add_zero,room] at last
    exact ⟨_,by simpa using a,last⟩
  | succ j ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨u,a,z⟩ := one x s start ok (by omega)
    rw [Nat.succ_mul,if_pos (by omega)] at a
    have small : (j+1)*amount x.mode g < 2^64 := by rw [← start.count]; exact (s.reg.x 1).isLt
    rw [Nat.succ_mul] at small
    rw [Nat.succ_mul,show (2^64+(j*amount x.mode g+amount x.mode g)-amount x.mode g)%2^64 =
      j*amount x.mode g by omega] at z
    obtain ⟨t,b,last⟩ := ih _ _ z (by omega)
    rw [List.replicate_succ,List.flatten_cons]
    exact ⟨_,a.thenDo b,last⟩

theorem machine {t : Nat} (fit : Fit x g t) (s : Entry) (legal : (contract x).pre s) :
    ∃ u, x.bank.Runs (image x.mode g) ⟨initial s.regs,s.data⟩ (trace x.mode g t) u ∧
      (contract x).post s ⟨returned s.regs u.reg,u.mem⟩ := by
  obtain ⟨p,n,d⟩ := legal.2
  have ok := sound x.mode g fit.range
  obtain ⟨safe,inv⟩ := opening x fit ⟨initial s.regs,s.data⟩ p n d rfl rfl
  have enter := walk (row ok).1 safe
  rw [setup_size,Nat.zero_add] at enter
  have step := Nat.mul_pos fit.stepped (Nat.mul_pos (by decide : 0 < 8) x.mode.l)
  have nt : t-1+1=t := by have := fit.trips;omega
  obtain ⟨u,z,out⟩ := loop x ok step (t-1) _ _ inv (by rw [nt,Nat.zero_add,fit.total])
  rw [nt] at z
  have ran : x.bank.Runs (image x.mode g) ⟨initial s.regs,s.data⟩ (trace x.mode g t) u :=
    ⟨_,_,enter.thenDo z,(fetch _ _).2.2,rfl⟩
  exact ⟨_,ran,(restores ran ok.2.1).restores,out⟩

end Accelerando.Crucible
