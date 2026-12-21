import Accelerando.Bounds.Ambush
import Accelerando.Results.Utf8.Dual.Saturation

namespace Accelerando.Utf8.Dual
open Joint
open Fresh (ready uniform Layout)

variable {s : Sluice} {p : Pool} {q b n m t : Nat}

abbrev Test (s : Sluice) (b q : Nat) :=
  Acquisition (K:=Nat) (X:=Fresh.Data) (V:=Fin 64 → Byte) (A:=Nat)
    s (fun data j => sector 64 data (b+j)) (answer (b*64) (q*64))

/-- The real driver's launches and completion are themselves in
    the causal class used to compare faulty inputs. -/
theorem enters {v : Pacer gear s}
    (run : Adaptive v ready (uniform b) (uniform q) 1 t) :
    ∃ a : Test s b q, ∀ x, a.deadline x = t ∧ a.keys x = List.range q := by
  obtain ⟨tr,taken⟩ := run.inhabited (fun _ _ => 0)
  obtain ⟨plan,fills,_,_,paid⟩ := run.acts
  have cover := (paid tr taken.actual).ledger.paid
  refine ⟨⟨fun _ => List.range q,fun _ => List.nodup_range,
    fun _ j => (fills (0,j)).start,fun _ => t,?_,?_,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
  · exact fun _ => cover.pull (fun j => (0,j))
      (fun _ hj => ⟨Nat.zero_lt_one,List.mem_range.mp hj⟩) (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro x y eq
    refine Fresh.enough (uniform b) (uniform q) (fun _ => x) 1 (fun _ => y)
      ?_ 0 (by decide)
    exact fun k hk => eq _ (List.mem_range.mpr hk.2)
  exact fun _ _ _ _ _ mem _ => ⟨mem,rfl⟩

def hidden (b q : Nat) (x : Fresh.Data) (fault : Nat → Fresh.Data) :=
  Ambush (fun data j => sector 64 data (b+j)) (answer (b*64) (q*64))
    x fault (List.range q)

theorem faults {x : Fresh.Data} (yes : answer (b*64) (q*64) x = 1) :
    ∃ fault, hidden b q x fault := by
  have change (i : Nat) : ∃ y : Fresh.Data, i < q →
      (∀ j, j ≠ i → sector 64 x (b+j) = sector 64 y (b+j)) ∧
      answer (b*64) (q*64) x ≠ answer (b*64) (q*64) y := by
    by_cases h : i < q
    · have key := Fresh.essential (b:=uniform b) (w:=uniform q)
        (x:=fun _ => x) (i:=0) (j:=i) yes h
      obtain ⟨y,rest⟩ := key
      exact ⟨y,fun _ => rest⟩
    exact ⟨x,fun h' => (h h').elim⟩
  exact ⟨fun i => (change i).choose,List.nodup_range,
    fun i hi => ((change i).choose_spec (List.mem_range.mp hi)).1,
    fun i hi => ((change i).choose_spec (List.mem_range.mp hi)).2⟩

private theorem budget {z : Nat} (good : z*9 ≤ n) (long : 1168 ≤ q) :
    10*(n+z)*(q+52)*2 ≤ 11*(2*n*q+z*(q+1)) := by
  have room := Nat.mul_le_mul_left n long
  have volume := Nat.mul_le_mul_left z long
  have grow := Nat.mul_le_mul_right q good
  rw [Nat.mul_right_comm] at grow
  rw [Nat.mul_assoc 10,Nat.mul_add (n+z),Nat.add_mul n,Nat.add_mul n,
    Nat.mul_assoc 2,Nat.mul_add z,Nat.mul_one]
  omega

/-- n units of mass on a valid call, m on each designated corruption.
    The strategy may use all earlier values in its choice of the next load. -/
theorem hiddenRisk (proof : mismatch.Closed) (rate : s.Rate p)
    (cover : (gear.guard s).Rate p) (long : 1168 ≤ q)
    {e : X86.SysV.Slice.Entry} (host : Layout b q e)
    (good : q*m*9 ≤ n) :
    ∃ t, Eager s ready (uniform b) (uniform q) 1 t ∧
      ∀ x fault, hidden b q x fault → ∀ a : Test s b q,
        10*(n+q*m)*t ≤ 11*(n*a.deadline x + m*demand (a.deadline ∘ fault) (List.range q)) := by
  obtain ⟨ok,hi⟩ := burst proof cover (b:=uniform b) (w:=uniform q) (n:=1)
    (fun _ _ => ⟨by change 512 ≤ q; omega,e,host⟩)
  refine ⟨_,ok,?_⟩
  generalize (Pacer.eager gear s).horizon 52 ready (uniform q) 1 = time at hi ⊢
  change time*p.channels ≤ (q+52)*p.latency at hi
  intro x fault key a
  obtain ⟨base,all⟩ := Ambush.volumeCost key a rate
  rw [List.length_range] at base all
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) p.openLane)
  have left := Nat.mul_le_mul_left (10*(n+q*m)*2) hi
  have mid := Nat.mul_le_mul_right p.latency (budget good long)
  have right := Nat.mul_le_mul_left 11 (Nat.add_le_add
    (Nat.mul_le_mul_left (2*n) base) (Nat.mul_le_mul_left m all))
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    at left mid right ⊢
  omega

end Accelerando.Utf8.Dual
