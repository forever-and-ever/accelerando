import Accelerando.Results.Utf8.Signal

namespace Accelerando.Utf8.Buffer
open X86 X86.Vex X86.SysV X86.Packed ISA
variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State}

/-- k is the first byte not yet certified. Near EOF the next
    region starts *before* k, with its own true predecessors. -/
def atCut (d : Buffer e) (k : Nat) := min k (d.n-64)

structure Scanning (d : Buffer e) (s : Vex.State) (k : Nat) : Prop extends d.Fixed s where
  begun : 64 ≤ k
  more : k < d.n
  ptr : gpr s.cpu 7 = d.ptr + d.atCut k
  remaining : gpr s.cpu 6 = d.n-k
  aim : 1600 ≤ d.n-k → gpr s.cpu 2 = 1536
  passed : Clear (s.cpu.v 0) ↔ Seen d.bytes k

private theorem frontKeeps : Frozen [0,2,6,7,8] constantRegs Text.front := by decide +kernel

theorem frontSafe {minimum len : Nat} {v : Buffer e minimum} (r : v.Ready s len) (big : 32 ≤ v.n) : Safe e s Text.front := by
  have read : Read e s.cpu {base := 7} 32 :=
    v.read (Nat.zero_le _) r.origin (Nat.le_refl _) (by omega)
  refine ⟨read,?_⟩
  repeat' constructor

private theorem restSafe (row : d.Loaded s 32 32) : Safe e s Text.rest := by
  apply Cursor.Safe.append
  · exact row.safeWindow.append (by exact ⟨row.safe 1 (by decide),trivial⟩) |>.append
      (by repeat' constructor)
  repeat' constructor

theorem startSafe {len : Nat} (r : d.Ready s len) : Safe e s Text.first := by
  apply (frontSafe r (by have := d.long; omega)).append
  apply restSafe (d:=d)
  apply d.loadAt _ (frontKeeps.mem.trans r.same) (p:=d.ptr)
    ((frontKeeps.g (by decide : 7 ∈ [0,2,6,7,8])).trans r.origin)
  · omega
  · decide
  · have := d.long; omega

private theorem frontLog (s : Vex.State) :
    trace s Text.front = group (gpr s.cpu 7) 0 Text.front := by rfl

private theorem restLog (s : Vex.State) :
    trace s Text.rest = group (gpr s.cpu 7) 0 Text.rest := by rfl

theorem firstLog {len : Nat} (r : d.Ready s len) :
    trace s Text.first = group d.ptr 0 Text.first := by
  have loc : gpr (act s Text.front).cpu 7 = d.ptr :=
    (frontKeeps.g (by decide : 7 ∈ [0,2,6,7,8])).trans r.origin
  unfold trace Text.first
  rw [Cursor.log_append]
  change trace s Text.front ++ trace (act s Text.front) Text.rest = _
  rw [frontLog,restLog,loc,r.origin]
  exact List.map_append.symm

theorem firstFacts (s : Vex.State) :
    let t := act s Text.first
    gpr t.cpu 7 = (s.cpu.g 7 + 64).toNat ∧
    gpr t.cpu 6 = (s.cpu.g 6 - 64).toNat ∧ gpr t.cpu 2 = gpr s.cpu 2 := by
  simp [act,Text.first,Text.front,Text.rest,Text.window,Text.lastNibble,Text.bridge,
    Text.pack,step,registers,Block.put,Block.vector,Block.arithmetic,gpr]

theorem firstClear {len : Nat} (law : LaneLaw) (r : d.Ready s len) (f : d.Fixed s) :
    Clear ((act s Text.first).cpu.v 0) ↔ Seen d.bytes 64 := by
  have big := d.long
  have read := d.loadAt s r.same r.origin 32 32 (by omega) (by decide) (by omega)
  have clear0 : Clear (s.cpu.v 0) := by rw [r.clean]; exact fun _ _ => rfl
  rw [firstEq,clear,clear,and_iff_right clear0,r.eval law f.tables,read.eval law f.tables (by decide)]
  exact Stencil.adjacent (n:=32) (w:=32)

private theorem firstState (law : LaneLaw) (r : d.Ready s) (f : d.Fixed s)
    (lead : gpr s.cpu 2 = 1536) : d.Scanning (act s Text.first) 64 := by
  have big := d.long
  have fits := d.fits
  obtain ⟨pos,len,far⟩ := firstFacts s
  refine ⟨f.through (by decide +kernel),Nat.le_refl _,by omega,?_,?_,fun _ => far.trans lead,?_⟩
  · rw [pos,atCut,Nat.min_eq_left (by omega)]
    exact plus (b:=64) r.origin (by omega)
  · rw [len]
    exact minus (b:=64) r.count (by omega)
  exact firstClear law r f

theorem begin (law : LaneLaw) (ready : d.Ready s) :
    ∃ t, Path e 22 s (header d.ptr) 68 t ∧ d.Scanning t 64 := by
  obtain ⟨r,set,staged,fixed,far⟩ := install ready
  have go := line (pc:=31) (by decide) (startSafe staged)
  rw [firstLog staged] at go
  exact ⟨_,set.link go,firstState law staged fixed far⟩

end Accelerando.Utf8.Buffer
