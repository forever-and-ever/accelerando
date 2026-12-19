import Accelerando.ISA.X86.Slice
import Accelerando.Specs.Sweep

namespace Accelerando.Json

open Scan X86.SysV Slice

def contract := function jsonPrefix
def index (s : Entry) := (size s,jsonPrefix (base s) (size s) s.data)
def cost (k : Nat × Nat) := pressure (extent k.1 k.2) 32 + 1
def allowed := Admitted 32 jsonPrefix contract.pre

variable {domain : Entry → Prop}

theorem required {p : Behavior Entry Trace} (ok : Implements p (under jsonPrefix domain))
    {n : Nat} (place : Placement 32 domain n) (m : Memory)
    (paid : (trial place jsonPrefix).Replay (reveal 32) (m,false) List.length p)
    {t tr} (ran : p.returns (seed place.regs (m,false)) t tr) :
    cost (n,jsonPrefix place.origin n m) ≤ tr.length := by
  obtain ⟨ks,det,le⟩ := paid.determines ok ran
  let basis := (least escape place.origin n m).basis ⟨34,rfl⟩ ⟨97,rfl⟩
  have bound := ReadWindow.separate basis returnBasis (by decide : 0 < 32) det
  simp only [basis,FirstAt.basis,List.length_range'] at bound
  exact Nat.le_trans bound le

/-- Exhibit a caller in each class, independently of the rival. -/
theorem realize (origin : Nat) {n i : Nat} (h : i ≤ n) :
    ∃ m, jsonPrefix origin n m = i := by
  let m : Memory := fun k => if k = origin+i then 34 else 97
  refine ⟨m,FirstAt.eq (hit := escape) ⟨h,?_,?_⟩⟩
  · intro j lt
    rw [show m (origin+j) = 97 from if_neg (by omega)]
    rfl
  · intro _
    rw [show m (origin+i) = 34 from if_pos rfl]
    rfl

/-- Offer exactly the decoded addresses. A repeated byte in the
    ragged final window is observed twice and charged both times. -/
theorem replay {p : Behavior Entry Trace} (ok : Implements p contract)
    (subset : ∀ s, domain s → contract.pre s) (rich : Rich 32 domain)
    (cover : ∀ s t tr, contract.pre s → p.returns s t tr →
      ∃ starts, tr = withReturn starts () ∧
        ReadWindow.Covers 32 (base s) (extent (size s) (index s).2) starts) :
    Admitted 32 jsonPrefix domain p := by
  intro s h
  obtain ⟨place⟩ := rich s h
  refine ⟨place,?_⟩
  intro z t tr ran
  let e := trial place jsonPrefix
  have valid (x) := subset _ (e.legal x)
  obtain ⟨starts,rfl,covers⟩ := cover _ _ _ (valid z) ran
  refine ⟨_,Nat.le_refl _,?_⟩
  intro y same
  obtain ⟨u,r,other⟩ := (ok.total _ (valid y)).2
  refine ⟨u,r,other,?_⟩
  change e.extract t = e.extract u
  rw [e.result _ _ (ok.result (valid z) ran), e.result _ _ (ok.result (valid y) other)]
  apply Prod.ext
  · have agree (k : Nat) (hk : k ∈ starts) : readWindow 32 z.1 k = readWindow 32 y.1 k :=
      Sum.inl.inj (same (.inl k) (List.mem_append_left _ (List.mem_map_of_mem hk)))
    change ReadWindow.Covers 32 place.origin (extent (size (seed place.regs z))
      (jsonPrefix place.origin (size (seed place.regs z)) z.1)) starts at covers
    rw [place.size_eq] at covers
    exact ((least escape place.origin (size s) z.1).congr (covers.same agree)).eq.symm
  · exact congrArg continuation (Sum.inr.inj (same (.inr ()) (by simp [withReturn])))

def record (s : Entry) (tr : List Nat) :=
  ReadWindow.Tight 32 (base s) (extent (size s) (index s).2) tr

theorem certify {p : Behavior Entry Trace} (ok : Implements p contract)
    (subset : ∀ s, domain s → contract.pre s) (rich : Rich 32 domain)
    (paths : ∀ s t tr, contract.pre s → p.returns s t tr →
      ∃ ps, record s ps ∧ tr = withReturn ps ()) :
    ProfileOptimal (under jsonPrefix domain) (Admitted 32 jsonPrefix domain)
      List.length p index cost := by
  refine ⟨ok.weaken subset (fun _ _ _ post => post),replay ok subset rich ?_,?_,?_⟩
  · intro s t tr h ran
    obtain ⟨ps,facts,rfl⟩ := paths s t tr h ran
    exact ⟨_,rfl,facts.covers⟩
  · intro s t tr h ran
    have pre := subset s h
    obtain ⟨ps,facts,rfl⟩ := paths s t tr pre ran
    simp only [withReturn,List.length_append,List.length_map,facts.length]
    exact Nat.le_refl _
  intro q paid correct s h
  obtain ⟨place,account⟩ := paid s h
  obtain ⟨m,answer⟩ := realize place.origin (i := (index s).2)
    (least escape (base s) (size s) s.data).bound
  have pre := (trial place jsonPrefix).legal (m,false)
  obtain ⟨t,tr,ran⟩ := (correct.total _ pre).2
  refine ⟨_,t,tr,pre,?_,ran,?_⟩
  · change index (seed place.regs (m,false)) = index s
    unfold index
    rw [place.size_eq]
    exact Prod.ext rfl answer
  have lower := required correct place m (account _) ran
  rw [answer] at lower
  exact lower

end Accelerando.Json
