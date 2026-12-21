import Accelerando.Results.Utf8.Window

namespace Accelerando.Utf8
open X86 X86.SysV X86.Vex X86.Packed Stencil

/-- Factor the register dataflow out of three interleavings of the same
    vector calculation with different pointer and control operations. -/
def signal (s : Vex.State) (x a b c : Stream) :=
  let v := s.cpu.v
  let xh := right (mask (v 14) x) 4
  let ah := right (mask (v 14) a) 4
  let al := mask (v 12) a
  let past := maximum (average (v 13) b) c
  let upper := mask (Block.shuffle (v 11) xh) (Block.shuffle (v 9) ah)
  Packed.add (mask upper (Block.shuffle (v 10) al)) (greater past (v 15))

def initialSignal (s : Vex.State) :=
  let x := Block.read32 s.mem (gpr s.cpu 7)
  let y := permute x x 8
  signal s x (align x y 15) (align x y 14) (align x y 13)

def signalAt (s : Vex.State) (δ : Int) (reg : Nat := 7) :=
  let fetch := fun j : Nat => Block.read32 s.mem (Addr.value {base := reg,disp := δ-j} s.cpu)
  signal s (fetch 0) (fetch 1) (fetch 2) (fetch 3)

variable {s : Vex.State} {e : Slice.Entry} {minimum : Nat} {d : Buffer e minimum} {i : Nat} {δ : Int}

theorem Tables.eval (t : Tables s) (x a b c : Stream) : signal s x a b c = mix x a b c := by
  unfold signal
  simp only [t.hi,t.lo,t.cur,t.nib,t.ones,t.top,t.limit]
  rfl

theorem Buffer.Loaded.eval {reg : Nat} (loaded : d.Loaded s i δ reg) (law : LaneLaw) (t : Tables s)
    (lo : 3 ≤ i) : Clear (signalAt s δ reg) ↔ Band (good d.bytes) i 32 := by
  unfold signalAt
  simp only [loaded.value 0 (by decide),loaded.value 1 (by decide),loaded.value 2 (by decide),
    loaded.value 3 (by decide),Nat.sub_zero,t.eval]
  exact batch law (loadBatch lo)

theorem Buffer.Ready.eval {len : Nat} (ready : d.Ready s len) (law : LaneLaw) (t : Tables s) :
    Clear (initialSignal s) ↔ Band (good d.bytes) 0 32 := by
  unfold initialSignal
  simp only [ready.same,ready.origin,t.eval]
  apply batch law
  apply firstBatch
  intro i h
  simp only [Block.read32,Block.readBytes,if_pos h,bytes]

set_option maxRecDepth 4096 in
theorem leftEq (s : Vex.State) :
    (act s Text.left).cpu.v 0 = union (s.cpu.v 0) (signalAt s 0) := by rfl

set_option maxRecDepth 4096 in
theorem rightEq (s : Vex.State) :
    (act s Text.right).cpu.v 0 = union (s.cpu.v 0) (signalAt s (-32)) := by rfl

set_option maxRecDepth 4096 in
theorem frontEq (s : Vex.State) :
    (act s Text.front).cpu.v 0 = union (s.cpu.v 0) (initialSignal s) := by rfl

set_option maxRecDepth 4096 in
private theorem restEq (s : Vex.State) :
    (act s Text.rest).cpu.v 0 = union (s.cpu.v 0) (signalAt s 32) := by rfl

theorem firstEq (s : Vex.State) :
    (act s Text.first).cpu.v 0 =
      union (union (s.cpu.v 0) (initialSignal s)) (signalAt s 32) := by
  have defn : act s Text.first = act (act s Text.front) Text.rest := List.foldl_append
  rw [defn,restEq,frontEq]
  have same : signalAt (act s Text.front) 32 = signalAt s 32 := by
    simp [signalAt,signal,Addr.value,Addr.top,gpr,act,Text.front,Text.pack,Text.bridge,
      List.foldl_cons,List.foldl_nil,step,store,registers,Block.vector]
  rw [same]

end Accelerando.Utf8
