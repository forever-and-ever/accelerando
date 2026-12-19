import Accelerando.Results.Json.Lanes
import Accelerando.Specs.ScanRegion

namespace Accelerando.Json.Inline
open X86.Block ISA.Lanes

def image : List Nat := [
  0x48,0xb8,0x00,0x00,0x00,0x03,0x00,0x3d,0x00,0x00,0x62,0xe2,0xfd,0x28,0x7c,0xc0,
  0xb8,0x1f,0x00,0x00,0x00,0x62,0xe2,0x7d,0x28,0x7a,0xc8,
  0xb8,0xff,0xff,0xff,0xff,0xc4,0xe2,0x70,0xf5,0xc0,0xc5,0xfb,0x92,0xc8,
  0x62,0xe1,0x7f,0xa9,0x6f,0x12,
  0x62,0xa1,0x6d,0x20,0xd8,0xd1,0x62,0xa2,0x7d,0x20,0x00,0xda,
  0x62,0xb1,0x65,0x20,0x74,0xca,0xc5,0xfb,0x93,0xc1,0x0f,0xbc,0xc0]

def cuts : List Nat := [27,47]

theorem setup : fetch image cuts 0 = some
    ⟨[.imm 0 0x00003d0003000000,.broadcastGPR 8 16 0,
      .imm 0 31,.broadcastGPR 1 17 0],.go 27⟩ := by decide +kernel

theorem load : fetch image cuts 27 = some ⟨prefixOps 0 1 1 18 2,.go 47⟩ := by decide +kernel

theorem inspect : fetch image cuts 47 = some
    ⟨[.subs 18 18 17,.shuffle 19 16 18,.compareBytes 1 19 18,
      .fromPredicate 0 1,.bsf32 0 0],.go 72⟩ := by decide +kernel

def base (c : CPU) := (c.g 2).toNat
def size (c : CPU) := (c.g 1).toNat
def live (c : CPU) :=
  (fun i : {i : Nat // i ≠ 0} => c.g i.val,
   fun i : {i : Nat // i < 16 ∨ 19 < i} => c.v i.val,
   fun i : {i : Nat // i ≠ 1} => c.pred i.val)

def spec := Scan.Region.mk
  (fun c => size c < 32 ∧ base c + size c ≤ 2^64)
  base size Scan.escape (fun c => (c.g 0).toNat) live

abbrev State := CPU × Scan.Memory

def memory (s : State) : Region := ⟨s.2,base s.1,base s.1 + size s.1⟩
def exec (code : List Nat) (s : State) :=
  ISA.Path (step code cuts (memory s)) code.length 0 s.1

def run (code : List Nat) := ISA.decode (exec code) (fun s c => (c,s.2)) some

def prime (c : CPU) :=
  let lut := vector (put c 0 0x00003d0003000000) 16 table
  vector (put lut 0 31) 17 bias

def classify (c : CPU) :=
  let delta := saturate (c.v 18) (c.v 17)
  let lut := shuffle (c.v 16) delta
  let bits := signs (equal lut delta)
  let d := vector (vector c 18 delta) 19 lut
  put (setMask d 1 bits) 0 (bits.setWidth 64)

def stop (c : CPU) :=
  {put c 0 (BitVec.ofNat 64 (firstSet (low c 0))) with zero := false, carry := none}

def fed (s : State) := maskedState (prime s.1) 0 1 1 18 (readBytes s.2 (base s.1) (size s.1))
def result (s : State) := stop (classify (fed s))

theorem frame (s : State) : live (result s) = live s.1 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext ⟨i,ne⟩
    simp [live,result,stop,classify,fed,maskedState,prime,vector,setMask,predicate,cut,put,ne]
  · funext ⟨i,out⟩
    simp [live,result,stop,classify,fed,maskedState,prime,vector,setMask,predicate,cut,put,
      show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,show i ≠ 19 by omega]
  · funext ⟨i,ne⟩
    simp [live,result,stop,classify,fed,maskedState,prime,vector,setMask,predicate,cut,put,ne]

theorem accurate (s : State) (short : size s.1 < 32) :
    firstSet (low (classify (fed s)) 0) = spec.answer s.1 s.2 := by
  let bytes := readBytes s.2 (base s.1) (size s.1)
  change firstSet (((signs (flags bytes)).setWidth 64).setWidth 32) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  exact locate _ _ (Nat.le_of_lt short)

theorem body :
    Implements (run image) spec.contract ∧
      ∀ {s t tr}, spec.contract.pre s → (run image).returns s t tr → spec.tight 32 s tr := by
  apply ISA.traced (exec := exec image) (lower := some) (merge := fun s c => (c,s.2))
    (record := spec.tight 32)
  · intro s h
    obtain ⟨short,high⟩ : size s.1 < 32 ∧ base s.1 + size s.1 ≤ 2^64 := h
    let reads := if size s.1 = 0 then [] else [base s.1]
    let f := step image cuts (memory s)
    have enter : f 0 s.1 = some (27,prime s.1,[]) := by
      rw [show f = step image cuts (memory s) from rfl,step,setup]; rfl
    have feed : f 27 (prime s.1) = some (47,fed s,reads) := by
      have paid := maskedPrefix (mem := memory s) (tmp := 0) (len := 1) (k := 1)
        (dst := 18) (base := 2) (c := prime s.1) (by decide) (by decide)
        rfl rfl (Nat.le_of_lt short) (Nat.le_refl _) high
      simp only [f,step,load,Option.bind_eq_bind,Option.bind_some,paid]
      rfl
    have pos := accurate s short
    have bound : spec.answer s.1 s.2 < 32 :=
      Nat.lt_of_le_of_lt (Scan.least Scan.escape (base s.1) (size s.1) s.2).bound short
    have leave : f 47 (fed s) = some (72,result s,[]) := by
      let c := classify (fed s)
      have nz : low c 0 ≠ 0#32 := fun eq => Nat.ne_of_lt bound (pos.symm.trans ((all_clear _).mp eq))
      have bsf : issue (memory s) c (.bsf32 0 0) = some (stop c,[]) := by
        simp [issue,guard,nz,stop]
      have init : perform (memory s) (fed s)
          [.subs 18 18 17,.shuffle 19 16 18,.compareBytes 1 19 18,
            .fromPredicate 0 1] = some (c,[]) := rfl
      have final : perform (memory s) c [.bsf32 0 0] = some (stop c,[]) := by
        simp only [perform,bsf,Option.bind_eq_bind,Option.bind_some]; rfl
      have ran := perform_append init final
      simp only [List.cons_append,List.nil_append] at ran
      simp only [f,step,inspect,Option.bind_eq_bind,Option.bind_some,ran]
      rfl
    refine ⟨result s,reads,reads,?_,rfl,Prod.ext (frame s) (Prod.ext rfl ?_),?_⟩
    · have ran := ISA.Path.next (by decide) enter (.next (by decide) feed
        (.next (by decide) leave (.done _)))
      simp only [List.nil_append,List.append_nil] at ran
      exact ran
    · change (BitVec.ofNat 64 (firstSet (low (classify (fed s)) 0))).toNat = spec.answer s.1 s.2
      rw [pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · change ReadWindow.Tight 32 (base s.1) (Scan.extent (size s.1) (spec.answer s.1 s.2)) reads
      unfold reads Scan.extent
      split
      · rw [show min (size s.1) (spec.answer s.1 s.2 + 1) = 0 by omega]
        exact ReadWindow.Tight.empty (by decide)
      exact ReadWindow.Tight.single (by omega) (by omega)
  · exact fun h g => ISA.Path.unique h g

theorem optimal : ProfileOptimal spec.contract (spec.allowed 32)
    List.length (run image) spec.index (Scan.Region.cost 32) :=
  spec.certify (by decide) ⟨34,rfl⟩ ⟨97,rfl⟩ body

theorem exactCost {s t tr} (ok : spec.contract.pre s) (ran : (run image).returns s t tr) :
    tr.length = if size s.1 = 0 then 0 else 1 := by
  rw [(body.2 ok ran).length]
  have short : size s.1 < 32 := ok.1
  change pressure (Scan.extent (size s.1) (spec.index s).2) 32 = _
  unfold pressure Scan.extent
  split <;> omega

theorem replacement {T : Type} {q : Behavior State T} (ok : Implements q spec.contract) :
    Agree spec.contract.pre spec.view (run image) q :=
  optimal.correct.agree ok (Contract.observing_determines _ _ _)

end Accelerando.Json.Inline
