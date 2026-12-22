import Accelerando.Results.Lathe.Loop

namespace Accelerando.Lathe.Clang
open Widen X86.AVX2 X86.SysV

def code (m : Mode) : List Nat :=
  let n := 2*m.stride
  let op := opcode m
  let x := 64*m.a+7
  let y := 64*m.b+2
  startBytes ++
  [0xc4,0xe2,0x7d,op,4,x,0xc4,0xe2,0x7d,op,0x4c,x,n,
   0xc4,0xe2,0x7d,op,0x54,x,2*n,0xc4,0xe2,0x7d,op,0x5c,x,3*n,
   0xc5,0xfd,0x7f,4,y,0xc5,0xfd,0x7f,0x4c,y,32,
   0xc5,0xfd,0x7f,0x54,y,64,0xc5,0xfd,0x7f,0x5c,y,96,
   0x48,0x83,0xc0,8*m.lanes,0x48,0x3d,0,2*m.lanes,0,0,
   0x75,0xc2,0xc5,0xf8,0x77,0xc3]

def group (m : Mode) : Image :=
  let n := 2*m.stride
  [.indexedRead m 0 m.src 0,.indexedRead m 1 m.src n,.indexedRead m 2 m.src (2*n),
   .indexedRead m 3 m.src (3*n),
   .indexedWrite 0 m.dst 0,.indexedWrite 1 m.dst 32,
   .indexedWrite 2 m.dst 64,.indexedWrite 3 m.dst 96,
   .add 0 (8*m.lanes),.cmp (512*m.lanes),.jne]

def record (m : Mode) (t : Nat) := start ++ trace (group m) t

set_option maxRecDepth 8192

theorem parsed (m : Mode) :
    (code m).take startBytes.length = startBytes ∧
    body ((code m).drop startBytes.length) = some (group m) := by
  obtain ⟨s,b⟩ := m
  cases s <;> cases b <;> decide +kernel

variable {x : Slice} {old : X86.Memory} {i k : Nat} {s : Entry}

structure Indexed (x : Slice) (old : X86.Memory) (i : Nat) (s : Entry) : Prop where
  p : num s 7 = x.p
  d : num s 2 = x.d
  index : num s 0 = i
  aligned : x.output i%32 = 0
  data : s.data = x.render old i

/-- Eliminate indexed addressing by simulation. Reuse the full
    straight-address safety and result lemmas for the eight moves. -/
theorem equivalent (m : Mode) {u : Entry} (p : num u 7 = num s 7+num s 0*m.src)
    (d : num u 2 = num s 2+num s 0*m.dst) (same : u.data = s.data) :
    (safe x u (block m) ↔ safe x s (group m)) ∧
    (lap (block m) u).data = (lap (group m) s).data := by
  simp only [num] at p d
  simp +decide only [lap,block,group,List.foldl_cons,List.foldl_nil,safe,permits,
    step,num,p,d,same,ite_true,ite_false]

theorem moves (h : Indexed x old i s) (space : i+4*width x.mode ≤ x.n)
    (fit : Fit x 64) : safe x s (group x.mode) ∧
      (lap (group x.mode) s).data = x.render old (i+4*width x.mode) := by
  let atReg (r : Nat) := if r = 7 then x.input i else if r = 2 then x.output i else x.n-i
  let u : Entry := {s with regs := {s.regs with gpr := fun r => BitVec.ofNat 64 (atReg r)}}
  have lo : i ≤ x.n := by omega
  have inRange : x.input i < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) _) x.room.1
  have outRange : x.output i < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) _) x.room.2
  have a : At x old i u :=
    ⟨Nat.mod_eq_of_lt inRange,Nat.mod_eq_of_lt outRange,by
      change (x.n-i)%(2^64)+i = x.n
      rw [Nat.mod_eq_of_lt (by have := fit.range;omega)]
      omega,h.aligned,h.data⟩
  obtain ⟨ok,eq⟩ := equivalent x.mode (s:=s) (u:=u) (x:=x)
    (by rw [a.p,h.p,h.index];rfl) (by rw [a.d,h.d,h.index];rfl) rfl
  exact ⟨ok.mp (legal a space),eq.symm.trans (writes a space)⟩

theorem intact (m : Mode) (r : abi.ready s.regs) :
    let y := lap (group m) s
    abi.ready y.regs ∧ abi.expect y.regs = abi.expect s.regs := by
  refine ⟨r,?_⟩
  have same : (fun j : Fin 4 => (lap (group m) s).regs.gpr (12+j.val)) =
      fun j => s.regs.gpr (12+j.val) := by
    funext j
    change (if 12+j.val = 0 then _ else s.regs.gpr (12+j.val)) = _
    rw [if_neg (by omega)]
  change view _ _ _ = view _ _ _
  rw [view,view,same]
  rfl

theorem began (m : Entry) : abi.expect (lap start m).regs = abi.expect m.regs := by
  have same : (fun j : Fin 4 => (lap start m).regs.gpr (12+j.val)) =
      fun j => m.regs.gpr (12+j.val) := by
    funext j
    change (if 12+j.val = 0 then _ else m.regs.gpr (12+j.val)) = _
    rw [if_neg (by omega)]
  change view _ _ _ = view _ _ _
  rw [view,view,same]
  rfl

def Strong (x : Slice) (s : Entry) (k : Nat) (y : Entry) :=
  abi.ready y.regs ∧ abi.expect y.regs = abi.expect s.regs ∧
  ∃ i, i+k*(4*width x.mode) = x.n ∧ Indexed x s.data i y

theorem execute (f : Fit x 64) (ok : (contract x).pre s) :
    ∃ y, loop x (group x.mode) (lap start s) 64 y ∧
      (contract x).post s {y with regs := resume y.regs} := by
  have w : 4*width x.mode = 8*x.mode.lanes := by unfold width;omega
  have size : x.n = 512*x.mode.lanes := by rw [f.size];omega
  have tick (k : Nat) (y) (h : Strong x s (k+1) y) :
      safe x y (group x.mode) ∧ Strong x s k (lap (group x.mode) y) ∧
      ((lap (group x.mode) y).regs.zero = true ↔ k = 0) := by
    obtain ⟨ready,frame,i,eq,inv⟩ := h
    rw [Nat.succ_mul] at eq
    have ⟨go,wrote⟩ := moves inv (by omega) f
    have kept := intact x.mode ready
    have cursor : num (lap (group x.mode) y) 0 = i+4*width x.mode := by
      change (num y 0+8*x.mode.lanes)% (2^64) = _
      rw [inv.index,Nat.mod_eq_of_lt (by have := f.range;omega),w]
    refine ⟨go,⟨kept.1,kept.2.trans frame,_,by omega,inv.p,inv.d,cursor,?_,wrote⟩,?_⟩
    · rw [destAt]
      have := inv.aligned
      omega
    change ((num (lap (group x.mode) y) 0 == 512*x.mode.lanes) = true ↔ _)
    rw [cursor,beq_iff_eq,← size]
    have pos : 0 < 4*width x.mode := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) x.mode.l)
    constructor
    · intro last
      have z : k*(4*width x.mode) = 0 := by omega
      exact (Nat.mul_eq_zero.mp z).resolve_right (Nat.ne_of_gt pos)
    intro z;subst k;simp at eq;omega
  obtain ⟨pre,p,_,d⟩ := ok
  have initial : Strong x s 64 (lap start s) := by
    refine ⟨pre,began _,0,by omega,p,d,rfl,?_,(x.empty s.data).symm⟩
    simpa [Slice.output] using f.base
  obtain ⟨y,ran,ready,same,i,h,out⟩ :=
    ISA.Loop.countdown (safe:=fun y => safe x y (group x.mode))
      (step:=lap (group x.mode)) (done:=fun y => y.regs.zero)
      (Strong x s) tick (by decide : 0 < 64) initial
  have length : i = x.n := by simpa using h
  exact ⟨_,ran,(resumed _ ready).trans same,length ▸ out.data⟩

theorem correct (f : Fit x 64) :
    Uniform (indexed x (code x.mode)) (contract x) (record x.mode 64) := by
  apply Uniform.graph
  intro s ok
  obtain ⟨_,ran,out⟩ := execute f ok
  obtain ⟨lead,bytes⟩ := parsed x.mode
  refine ⟨_,⟨lead,_,_,_,bytes,ran,rfl,rfl⟩,out,?_⟩
  rintro _ _ ⟨_,_,_,_,read,other,rfl,rfl⟩
  obtain rfl := Option.some.inj (read.symm.trans bytes)
  obtain ⟨rfl,rfl⟩ := ISA.Loop.unique ran other
  exact ⟨rfl,rfl⟩

end Accelerando.Lathe.Clang
