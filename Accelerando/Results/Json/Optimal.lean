import Accelerando.Results.Json.Blocks

namespace Accelerando.Json
open Scan X86.Block X86.SysV Slice

private theorem sweep {s : Entry} {p i : Nat} {c : CPU} {ps : List Nat}
    (ok : legal s) (answer : FirstAt escape (base s) (size s) s.data i)
    (plan : Sweep 32 (size s) i p ps) (h : Live s p c) (before : p ≤ i)
    (fits : p+32 ≤ size s) :
    ∃ t, ISA.Path (machine s) 128 42 c t (ps.map (base s + ·)) ∧
      Saved s t ∧ (t.g 0).toNat = i := by
  have bound := answer.bound
  induction plan generalizing c with
  | @hit p matchHere =>
    obtain ⟨d,read,loaded,word⟩ := loadFull h fits ok
    obtain ⟨u,load,live,pos⟩ := inspect loaded word (Nat.le_refl _)
    have lane := (answer.block before fits).eq
    have short : min 32 (i-p) < 32 := by omega
    rw [lane,if_pos short] at load
    rw [lane] at pos
    obtain ⟨t,stop,saved,ax⟩ := stopHit live (by omega) ok (by omega)
    exact ⟨t,.next (by decide) read (.next (by decide) load (.next (by decide) stop (.done t))),saved,by omega⟩
  | @miss p clean last =>
    obtain ⟨d,read,loaded,word⟩ := loadFull h fits ok
    obtain ⟨u,load,live,_⟩ := inspect loaded word (Nat.le_refl _)
    rw [(answer.block before fits).eq,if_neg (by omega)] at load
    obtain ⟨v,test,still⟩ := compareLast live fits
    rw [if_pos last] at test
    obtain ⟨t,stop,saved,ax⟩ := stopMiss still last ok
    exact ⟨t,.next (by decide) read (.next (by decide) load (.next (by decide) test
      (.next (by decide) stop (.done t)))),saved,by omega⟩
  | @next p tail clean more _ ih =>
    obtain ⟨d,read,loaded,word⟩ := loadFull h fits ok
    obtain ⟨u,load,live,_⟩ := inspect loaded word (Nat.le_refl _)
    rw [(answer.block before fits).eq,if_neg (by omega)] at load
    obtain ⟨v,test,still⟩ := compareLast live fits
    rw [if_neg (by omega)] at test
    obtain ⟨w,jump,next⟩ := increment still fits ok
    obtain ⟨t,rest,result⟩ := ih next (by omega) (by omega)
    exact ⟨t,.next (by decide) read (.next (by decide) load (.next (by decide) test
      (.next (by decide) jump rest))),result⟩

def merge (s : Entry) (c : CPU) : Entry := ⟨commit s.regs c,s.data⟩

def exec (bytes : List Nat) (s : Entry) :=
  ISA.Path (step bytes cuts (input s)) bytes.length 0 (initial s.regs)

def region (bytes : List Nat) := ISA.decode (exec bytes) merge some

def run (code : ISA.Symbol) : Behavior Entry Trace :=
  (region code.region).seq (ABI.tail code.suffix cleanup resume) withReturn

private theorem execute {s : Entry} (ok : legal s) :
    ∃ t tr, ISA.Path (machine s) 128 0 (initial s.regs) t tr ∧
      Saved s t ∧ (t.g 0).toNat = (index s).2 ∧ record s tr := by
  obtain ⟨c,entry,ready,si⟩ := prime s
  have first := least escape (base s) (size s) s.data
  by_cases short : size s < 32
  · rw [if_pos short] at entry
    obtain ⟨d,add,back⟩ := restore ready si
    by_cases empty : size s = 0
    · rw [if_pos empty] at add
      refine ⟨d,[],.next (by decide) entry (.next (by decide) add (.done d)),
        back.saved,?_,?_⟩
      · have b : (index s).2 ≤ size s := first.bound
        exact back.cursor.trans (by omega)
      · unfold record extent
        rw [empty,Nat.zero_min]
        exact ReadWindow.Tight.empty (by decide)
    rw [if_neg empty] at add
    obtain ⟨e,read,fed,bytes⟩ := loadShort back ok (by omega) short
    obtain ⟨u,check,tested,pos⟩ := inspect fed bytes (Nat.le_of_lt short)
    have lt := Nat.lt_of_le_of_lt first.bound short
    rw [Nat.add_zero,if_pos lt] at check
    rw [Nat.add_zero] at pos
    obtain ⟨t,stop,frame,ax⟩ := stopHit tested (Nat.zero_le _) ok (pos.symm ▸ lt)
    refine ⟨t,[base s],.next (by decide) entry (.next (by decide) add
      (.next (by decide) read (.next (by decide) check (.next (by decide) stop (.done t))))),
      frame,?_,?_⟩
    · rw [ax,Nat.zero_add,pos]; rfl
    exact ReadWindow.Tight.single (by unfold extent; omega) (by unfold extent; omega)
  rw [if_neg short] at entry
  have fits : 0+32 ≤ size s := by omega
  obtain ⟨ps,plan⟩ := Sweep.existsFrom (by decide : 0 < 32) fits (index s).2
  obtain ⟨t,later,frame,ax⟩ := sweep ok first plan (live ready si (by omega) ok)
    (Nat.zero_le _) fits
  exact ⟨t,_,.next (by decide) entry later,frame,ax,plan.tight _ (by decide) (by omega)⟩

private theorem saved {s : Entry} {t : CPU} (ok : abi.ready s.regs) (frame : Saved s t) :
    abi.ready (merge s t).regs ∧ abi.expect (merge s t).regs = abi.expect s.regs := by
  have stack := frame 4 (by decide) (by decide) (by decide)
  have bx := frame 3 (by decide) (by decide) (by decide)
  have bp := frame 5 (by decide) (by decide) (by decide)
  have high (i : Fin 4) := frame (12+i.val) (by omega) (by omega) (by omega)
  simp [abi,sp,view,merge,commit,stack,bx,bp,high] at ok ⊢
  exact ok

theorem body :
    Implements (region image) (abi.prepare Call.regs (task jsonPrefix)) ∧
      ∀ {s t tr}, contract.pre s → (region image).returns s t tr → record s tr := by
  apply ISA.traced (exec := exec image) (lower := some) (merge := merge)
    (record := record) (c := abi.prepare Call.regs (task jsonPrefix))
  · intro s h
    obtain ⟨t,tr,ran,frame,ax,facts⟩ := execute h.2
    obtain ⟨ready,view⟩ := saved h.1 frame
    exact ⟨t,tr,tr,ran,rfl,⟨ready,view,Prod.ext rfl ax⟩,facts⟩
  · exact fun h g => ISA.Path.unique h g

theorem correct : Implements (run symbol) contract :=
  abi.returning body.1 (returning observe (fun _ => rfl)) withReturn

theorem replacement {T : Type} {q : Behavior Entry T} (ok : Implements q contract) :
    Agree contract.pre (fun s => (abi.observe s.regs,observe s)) (run symbol) q :=
  correct.agree ok (abi.preserves Call.regs
    (Contract.observing_determines legal (expect jsonPrefix) observe))

theorem exactCost {s t tr} (ok : contract.pre s) (ran : (run symbol).returns s t tr) :
    tr.length = cost (index s) := by
  obtain ⟨_,ps,_,path,_,rfl⟩ := ran
  have count := (body.2 ok path).length
  simp only [withReturn,List.length_append,List.length_map,count]
  rfl

theorem within (domain : Entry → Prop) (subset : ∀ s, domain s → contract.pre s)
    (rich : Rich 32 domain) :
    ProfileOptimal (under jsonPrefix domain) (Admitted 32 jsonPrefix domain)
      List.length (run symbol) index cost := by
  apply certify correct subset rich
  rintro s _ _ ok ⟨_,ps,_,ran,_,rfl⟩
  exact ⟨ps,body.2 ok ran,rfl⟩

theorem optimal : ProfileOptimal contract allowed List.length (run symbol) index cost :=
  within contract.pre (fun _ h => h) (ordinary jsonPrefix (by decide))

/-- A second input load plus a paid return already loses on a short
    slice, regardless of how a rival describes its own cost profile. -/
theorem shortGap {q : Behavior Entry Trace} {s t tr} (ok : contract.pre s)
    (short : size s ≤ 32) (run : q.returns s t tr) (extra : 3 ≤ tr.length)
    (profile : Nat × Nat → Nat) : ¬ ProfileOptimal contract allowed List.length q index profile := by
  intro best
  have cap : profile (index s) ≤ cost (index s) := by
    apply best.excludes optimal.admitted optimal.correct ok
    intro u v r pre same path
    exact Nat.le_of_eq ((exactCost pre path).trans (congrArg cost same))
  have upper : tr.length ≤ cost (index s) := Nat.le_trans (best.ceiling ok run) cap
  unfold cost pressure extent index at upper
  dsimp only at upper
  omega

/-- A deeper frame changes the common caller domain. Only one separated
    placement per feasible length is needed, even for a nonleaf rival. -/
theorem stack (depth : Nat) (rich : Rich 32 (contract.restrict (room depth)).pre) :
    ProfileOptimal (contract.restrict (room depth))
      (Admitted 32 jsonPrefix (contract.restrict (room depth)).pre)
      List.length (run symbol) index cost :=
  within _ (fun _ h => h.1) rich

end Accelerando.Json
