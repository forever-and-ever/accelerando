import Accelerando.Results.Lathe.Line
import Accelerando.Schedule.Issued
import Accelerando.Bounds.Write

namespace Accelerando.Lathe
open Joint Joint.Scoreboard Widen X86.AVX2 Zen2.Mill

theorem issues (a k : Nat) : Issued .write (a+5) (4*k) (plan (play a k)) := by
  have row (last : Bool) : Issued .write 5 4 (plan (fixed last)) := by
    revert last
    decide +kernel
  induction k generalizing a with
  | zero => exact ⟨rfl,fun _ m => nomatch m⟩
  | succ k ih =>
    rw [play,plan_append,translatedPlan,show 4*(k+1) = 4+4*k by omega]
    exact ((row _).shift a).append (ih (a+4)) (by omega)

namespace Request
variable (r : Request)

abbrev cols := r.fit.cols
abbrev Input := Embargo.Word r.cells r.cols.labels

def call (old : X86.Memory) : Entry :=
  ⟨⟨fun i => BitVec.ofNat 64 (if i = 7 then r.slice.p else if i = 6 then r.slice.n
        else if i = 2 then r.slice.d else 0x10008),
      fun _ _ => 0,0x400000,0x800000,false,false,true,0,0⟩,old⟩

theorem starts (old : X86.Memory) : (contract r.slice).pre (r.call old) := by
  have p : r.slice.p < 2^64 := by have := r.slice.room;omega
  have d : r.slice.d < 2^64 := by have := r.slice.room;omega
  exact ⟨⟨by change 128 ≤ (0x10008:BitVec 64).toNat;decide,
    by change (0x10008:BitVec 64).toNat%16 = 8;decide,
    by change (0x10008:BitVec 64).toNat+8 < 2^64;decide,rfl,rfl⟩,
    Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt r.fit.range,Nat.mod_eq_of_lt d⟩

def cell (s : Entry) (i : Fin r.cells) := fun j : Fin r.cols.width =>
  s.data (r.cols.address i j.val)

def Covers (s t : Entry) (p : Plan Port) :=
  Written (r.cell s) (r.cell t) 1 (meter Port.write) p

theorem everything (s t : Entry) (a : Nat) : r.Covers s t (r.ticket.place a) := by
  refine ⟨List.finRange _,fun i no => absurd (List.mem_finRange _) no,?_⟩
  rw [List.length_finRange,Nat.one_mul]
  exact Nat.le_of_eq (issues a r.t).1.symm

def input (a : r.Input) := r.call (r.cols.seed a)

theorem volume {a : r.Input} {t : Entry} {p : Plan Port}
    (out : (contract r.slice).post (r.input a) t) (cost : r.Covers (r.input a) t p) :
    r.cells ≤ demand (meter Port.write) p := by
  have h := cost.work (List.nodup_finRange _) (by
    intro i _ same
    obtain ⟨j,hj,ne⟩ := r.cols.changed a i
    have eq := congrFun same ⟨j,hj⟩
    have value : t.data = r.slice.render (r.cols.seed a) r.slice.n := out.2
    simp only [cell,value] at eq
    exact ne eq.symm)
  simpa only [List.length_finRange,Nat.one_mul] using h

end Request

variable {T : Type} {r : Request} {f : Behavior Entry T}

theorem interval (right : Implements f (contract r.slice)) (a : r.Input)
    (lift : T → List (Job Port)) :
    ∃ t tr, f.returns (r.input a) t tr ∧
      ∀ {p : Nat} {ps : Train Port}, Repeats supply (lift tr) p ps →
        (∀ row ∈ ps, r.Covers (r.input a) t row) → ps.length*r.cells ≤ p := by
  have allow := r.starts (r.cols.seed a)
  obtain ⟨t,tr,h⟩ := (right.total _ allow).2
  refine ⟨t,tr,h,?_⟩
  intro p ps legal paid
  simpa using legal.capacity .write 1 r.cells (fun _ => Nat.le_refl _)
    (fun row m => r.volume (a:=a) (right.result allow h) (paid row m))

end Accelerando.Lathe
