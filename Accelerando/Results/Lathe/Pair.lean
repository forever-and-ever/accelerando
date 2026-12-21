import Accelerando.Results.Lathe.Broker

namespace Accelerando.Lathe.Clang
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

def play (p : Phase) (f : Bool) (a : Nat) : Nat → Script
  | 0 => []
  | k+1 => stretch a a (fixed p f (k == 0)) ++ play p false (a+4) k

def chain (m : Mode) (first : Bool) (k : Nat) :=
  (if first then start else []) ++ trace (group m) k

def span (p : Phase) (k : Nat) := 4*k+p.carry

theorem checked (m : Mode) (p : Phase) (f : Bool) (a : Nat) {k : Nat} (pos : 0 < k) :
    Grant (allowance p.shared) 12 11 a (span p k) seam (output true) (play p f a k)
      ((chain m f k).map (project p.shared)) (debt p f a) (debt p.next true (a+4*k)) := by
  induction k generalizing f a with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      have eq : chain m f 1 = text m f true := by
        simp [chain,trace,text,List.append_assoc]
      rw [play,play,List.append_nil,eq]
      have price : span p 1 = cost p true := by cases p <;> rfl
      rw [price]
      exact buy a p f true m
    | succ k =>
      have eq : chain m f (k+1+1) = text m f false ++ chain m false (k+1) := by
        unfold chain text trace
        rw [List.replicate_succ,List.flatten_cons]
        simp [List.append_assoc]
      rw [play,eq,List.map_append,show span p (k+1+1) = 4+span p (k+1)
        by unfold span; omega,show a+4*(k+1+1) = a+4+4*(k+1) by omega]
      have head := buy a p f false m
      rw [show cost p false = 4 by cases p <;> rfl] at head
      exact head.thenDo (ih false (a+4) (by omega))

def train (k : Nat) : Train Port :=
  [plan (play .open true 0 k),plan (play .close true (4*k) k)]

def period (k : Nat) := 8*k+1

theorem attainable (m : Mode) {k : Nat} (h : 0 < k) :
    Repeats supply (tickets (record m k)) (period k) (train k) := by
  have a := checked m .open true 0 h
  have b := checked m .close true (4*k) h
  let p := plan (play .open true 0 k)
  let q := plan (play .close true (4*k) k)
  have left : Voucher rail 0 (4*k) (note true (4*k)) [] p := by
    simpa only [span,Nat.zero_add] using! a.paid
  have right : Voucher rail (0+4*k) (4*k+1) [] (note true (4*k)) q := by
    rw [Nat.zero_add]
    exact b.paid
  have money : Under (train k).flatten (Rail.segment rail 0 (period k)) := by
    rw [show (train k).flatten = p++q by simp [train,p,q],
      show period k = 4*k + (4*k+1) by unfold period;omega]
    exact (left.borrow right).cash
  have pool : Fits supply (footprint (.periodic (period k)) (train k).flatten) := by
    simpa only [Nat.mul_one] using (funded true).fold money (k:=period k) (by simp)
  have more : 0 < period k := Nat.zero_lt_succ _
  refine ⟨more,by exact Nat.zero_lt_succ _,?_,pool⟩
  intro z hz
  refine ⟨by decide,?_,?_⟩
  · rcases List.mem_cons.mp hz with rfl|last
    · exact a.seats
    obtain rfl := List.mem_singleton.mp last
    exact b.seats
  exact (Fits.unfold more (funded true).fixed pool).thin
    (footprint_sublist (List.sublist_flatten_of_mem hz) _)

theorem invoice (m : Mode) (k : Nat) :
    let ops := (record m k).map expand
    demand (Scoreboard.fee Port.read) ops = period k ∧
    demand (Scoreboard.fee Port.write) ops = 4*k ∧ ops.length = 11*k+4 := by
  simp only [record,trace,List.map_append,List.map_flatten,List.map_replicate,shape m true,
    demand_append,demand_repeat,List.length_append,List.length_flatten,List.sum_replicate_nat]
  change 0 + (k*8+1) = 8*k+1 ∧ 0 + (k*4+0) = 4*k ∧ 2 + (k*11+2) = 11*k+4
  omega

theorem minimum {m : Mode} {k d : Nat} {orders : Train Port}
    (h : Repeats supply (tickets (record m k)) d orders) :
    orders.length * period k ≤ d * 2 := by
  apply h.capacity .read 2 _ (fun _ => Nat.le_refl _)
  intro y mem
  rw [← (invoice m k).1]
  exact Scoreboard.debit (h.copies _ mem) _

end Accelerando.Lathe.Clang
