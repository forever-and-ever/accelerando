import Accelerando.Schedule.Embargo
import Accelerando.Schedule.Voucher

namespace Accelerando.Joint
variable {R : Type} [DecidableEq R] {unit : R} {p q : Plan R}
    {a b m n : Nat} {cap : Supply R} {js : List (Job R)}

theorem Legal.drains (h : Legal cap .single js p) (r : R) : Clearance r 0 p := by
  intro s mem u use _
  obtain ⟨i,hp⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,allow,_⟩ := h.slot hp
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp allow).2 u use)

/-- Conservation and release checked together on a specific calendar.
    A reservation after the deadline is not a late issue. -/
def Issued (u : R) (a n : Nat) (p : Plan R) :=
  demand (meter u) p = n ∧ ∀ s ∈ p, 0 < meter u s → a ≤ s.start

namespace Issued

instance : Decidable (Issued unit a n p) := by unfold Issued;infer_instance

theorem earlier (ok : Issued unit b n p) (le : a ≤ b) : Issued unit a n p :=
  ⟨ok.1,fun s m h => Nat.le_trans le (ok.2 s m h)⟩

theorem count (ok : Issued unit a n p) :
    demand (meter unit) (Service.mature a p) = n := by
  rw [← ok.1]
  have later := ok.2
  clear ok
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [List.forall_mem_cons] at later
    rw [Service.mature,List.filter_cons]
    have tail := ih later.2
    change demand _ (p.filter _) = _ at tail
    split
    · rw [show ∀ (t : Plan R), demand (meter unit) (s::t) =
        meter unit s+demand (meter unit) t from fun _ => rfl,tail];rfl
    next no =>
      have free : meter unit s = 0 := Nat.eq_zero_of_not_pos
        (fun h => no (decide_eq_true (later.1 h)))
      rw [tail]
      simp [demand,free]

theorem append (x : Issued unit a n p) (y : Issued unit b m q) (le : a ≤ b) :
    Issued unit a (n+m) (p++q) := by
  refine ⟨by rw [demand_append,x.1,y.1],?_⟩
  intro s mem
  exact (List.mem_append.mp mem).elim (x.2 s) ((y.earlier le).2 s)

theorem shift (x : Issued unit a n p) (k : Nat) :
    Issued unit (k+a) n (p.map (Slot.delay k)) := by
  constructor
  · rw [demand,List.map_map]
    exact x.1
  intro s mem
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp mem
  exact fun h => Nat.add_le_add_left (x.2 b m h) _

end Issued
end Accelerando.Joint
