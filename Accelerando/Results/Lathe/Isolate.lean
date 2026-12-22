import Accelerando.Results.Lathe.Pair

namespace Accelerando.Lathe.Clang.Isolate
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

abbrev lite := project false

def jobsFor (m : Mode) (k : Nat) := jobs ((record m k).map lite)

def coupon (k : Nat) : Rail.Ticket Port := ⟨4*k,fun a => plan (play .solo true a k)⟩

theorem attainable (m : Mode) {k : Nat} (h : 0 < k) :
    Repeats supply (jobsFor m k) (4*k) [plan (play .solo true 0 k)] := by
  have paid := Rail.Valid.repeat coupon (funded false) (n:=1) (k:=4*k) (x:=k)
    (jobs:=jobsFor m k) (by decide) (by omega) (fun a => (checked m .solo true a h).paid.cash)
    (fun a => (checked m .solo true a h).seats)
    (show 1*(coupon k).count ≤ 4*k*1 by simp [coupon])
  simpa only [Nat.mul_one,Rail.placedAt,Rail.number,List.replicate_succ,List.replicate_zero,List.map_cons,
    List.map_nil] using! paid

theorem equalWrites (tr : Image) :
    demand (Scoreboard.fee Port.write) (tr.map lite) =
    demand (Scoreboard.fee Port.write) (tr.map expand) := by
  induction tr with
  | nil => rfl
  | cons op tr ih =>
    have same : Scoreboard.fee Port.write (lite op) = Scoreboard.fee Port.write (expand op) := by
      cases op <;> rfl
    simp only [List.map_cons,demand,List.sum_cons] at ih ⊢
    rw [same,ih]

end Accelerando.Lathe.Clang.Isolate
