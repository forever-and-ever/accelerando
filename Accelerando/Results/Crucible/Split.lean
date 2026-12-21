import Accelerando.ISA.AArch64.Fission
import Accelerando.Results.Crucible.Pressure

namespace Accelerando.Crucible
open Joint V3.Conveyor
open Widen (Slice Mode contract)
open AArch64.Extend
open AArch64.Stencil (Reg)

namespace Split

def change (m : Mode) (g : Nat) := Fission.image (image m g) (fun _ => true)
def code (m : Mode) (g : Nat) := bytes (change m g)
def call (x : Slice) (g : Nat) := native x (change x.mode g)

variable {K : Type}

def apart (t : Stamped K) := { t with paired := false }

def path (r : Request) := r.path.map apart

private def single (o : Op Reg) : Stamped Reg := ⟨o,false,0⟩

private theorem tagged (xs : List Insn) :
    (enrich xs).map apart = (xs.flatMap Insn.ops).map single := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [enrich,List.flatMap_cons,List.map_append,tag,List.map_map] at ih ⊢
    rw [ih]; rfl

private theorem bare (m : Mode) (g : Nat) (xs : List Insn) (sub : xs ⊆ change m g) :
    enrich xs = (xs.flatMap Insn.ops).map single := by
  suffices ∀ i ∈ change m g, tag i = i.ops.map single by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      obtain ⟨m,ms⟩ := List.cons_subset.mp sub
      rw [enrich,List.flatMap_cons,this i m,List.flatMap_cons,List.map_append]
      exact congrArg (_ ++ ·) (ih ms)
  intro i hi
  obtain ⟨pc,_,mem⟩ := List.mem_flatMap.mp hi
  simp only [Fission.emit,if_true] at mem
  cases eq : Fission.get (image m g) pc <;> rw [eq] at mem <;>
    try (simp only [List.mem_singleton] at mem; rw [mem];rfl)
  case pair =>
    rcases List.mem_cons.mp mem with rfl|h
    · rfl
    rw [List.mem_singleton] at h;rw [h];rfl
  case core j =>
    cases j <;> simp only [List.mem_singleton] at mem <;> rw [mem] <;> rfl

private theorem simple (m : Mode) (g : Nat) (small : g ≤ 8) :
    (image m g).all Fission.short := by
  have body (k : Nat) : (strip m k).all Fission.short := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [strip,List.all_append,ih];rfl
  have b : Fission.short (back g) := decide_eq_true (by change 13*g+2 ≤ 2^17;omega)
  simp only [image,List.all_append,lap,frame,body,List.all_cons,b]
  exact rfl

variable (r : Request)

theorem correct : Uniform (call r.slice r.g (code r.slice.mode r.g)) (contract r.slice)
    (path r) := by
  apply Uniform.graph
  intro s legal
  obtain ⟨u,z,out⟩ := machine _ r.fit s legal
  obtain ⟨raw,ran,eq,_⟩ := (Fission.rewrite (fun _ => true) _ r.slice.region).replay z
  have same : path r = enrich raw := by
    rw [path,Request.path,← universal r.slice.mode,tagged,← eq]
    exact (bare _ _ _ ran.fetched).symm
  have ok := Fission.valid (fun _ => true) (sound _ _ r.fit.range).1
    (simple r.slice.mode r.g r.fit.range)
  refine ⟨_,⟨rfl,ok,_,_,ran,rfl,same⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,other,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := ran.unique other
  exact ⟨rfl,same⟩

theorem structural : tickets (path r) = tickets r.path := by
  rw [tickets,tickets,path,List.map_map];rfl

theorem solo : demand Stamped.single (path r) = r.slice.units := by
  rw [path,demand,List.map_map]
  exact (writes ..).trans r.fit.sectors.symm

theorem admitted : Accounts r.slice (call r.slice r.g (code r.slice.mode r.g)) := by
  apply accounted (correct r)
  · rw [path,demand,List.map_map]
    exact (writes ..).trans r.fit.sectors.symm
  rw [path,demand,List.map_map]
  exact (mints ..).trans r.fit.sectors.symm

theorem eligible : Eligible r (path r) := by
  obtain ⟨u,_,ran⟩ := ((correct r).total _ (legal r.slice)).2
  cases (correct r).only (legal r.slice) ran
  exact ⟨_,u,admitted r,(correct r).toImplements,ran⟩

end Split
end Accelerando.Crucible
