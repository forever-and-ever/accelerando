import Accelerando.Results.Utf8.Dual.Seed

namespace Accelerando.Utf8.Dual
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

set_option maxRecDepth 16384
variable {z : Pitch} {e : Slice.Entry} {s : Vex.State} {d : Buffer e}

private theorem ready (h : Seeded z d s) :
    Seeded z d (act s Text.tables) ∧ d.Fixed (act s Text.tables) :=
  ⟨⟨h.big,⟨h.ready.same,h.ready.origin,h.ready.count,h.ready.zero,h.ready.clean⟩,
    h.stop,h.other,h.x,h.y⟩,h.ready.same,h.ready.zero,h.stop,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem openLog (h : Seeded z d s) : trace s head = group d.ptr 0 head := by
  have log := Buffer.firstLog h.ready
  rw [show Text.first = head ++ [.sub 6 64] from rfl,trace,Cursor.log_append,
    group,List.map_append] at log
  exact List.append_cancel_right log

private theorem initial (law : LaneLaw) (h : Seeded z d s) (f : d.Fixed s) :
    Flow d (act s head) 0 z := by
  have fit := d.fits
  have big := h.big
  have fixed : Frozen [1,2,6,9] [] head := by decide +kernel
  have stable (r : Nat) (mem : r ∈ [1,2,6,9]) :
      gpr (act s head).cpu r = gpr s.cpu r := fixed.g mem
  refine ⟨f.through (by decide +kernel),big,?_,(stable 1 (by decide)).trans h.other,
    (stable 6 (by decide)).trans h.ready.count,fun _ => (stable 9 (by decide)).trans (by rw [h.x,Nat.zero_add]; rfl),?_,?_⟩
  · have eq : act s Text.first = step Text.constants (act s head) (.sub 6 64) :=
      List.foldl_append (l:=head) (l':=[.sub 6 64])
    have p := (Buffer.firstFacts s).1
    rw [eq] at p
    have keep : gpr (step Text.constants (act s head) (.sub 6 64)).cpu 7 =
        gpr (act s head).cpu 7 := congrArg BitVec.toNat (unwritten (by decide))
    rw [keep] at p
    rw [p]
    exact plus (b:=64) h.ready.origin (by omega)
  · rw [stable 2 (by decide),h.y,lead,if_pos (by have := z.bounds; unfold depth; omega)]
    simp only [high,Nat.zero_add,Nat.add_assoc]
  have clear := Buffer.firstClear law h.ready f
  rw [show Text.first = head ++ [.sub 6 64] from rfl,act,List.foldl_append] at clear
  have keep : (step Text.constants (act s head) (.sub 6 64)).cpu.v 0 =
      (act s head).cpu.v 0 := untouched (by decide)
  change Clear ((step Text.constants (act s head) (.sub 6 64)).cpu.v 0) ↔ _ at clear
  rw [keep] at clear
  rw [clear]
  exact ⟨fun cleared => ⟨cleared,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩,And.left⟩

structure Opening (image : List Op) (z : Pitch) : Prop where
  setup : Cursor.Linear linear image 228 (point z)
  hints : Cursor.Linear linear image 238 (warm 0 (z.lead+1))
  tables : Cursor.Linear linear image (240+2*z.lead) Text.tables
  front : Cursor.Linear linear image (247+2*z.lead) head

theorem mount {image : List Op} (site : Opening image z)
    (law : LaneLaw) (big : 32768 ≤ d.n)
    (ptr : gpr s.cpu 7 = d.ptr) (len : gpr s.cpu 6 = d.n) (mem : s.mem = d.mem) :
    ∃ t, (cursor e Text.constants).Track observe image 228 s (start d.ptr d.n z) z.pc t ∧ Flow d t 0 z := by
  obtain ⟨u,go,ok⟩ := prime site.setup big ptr len mem
  have hint := preload site.hints ok
  have load : (cursor e Text.constants).Track observe image (240+2*z.lead) u (code Text.tables)
      (247+2*z.lead) (act u Text.tables) := by
    have through := segment site.tables (s:=u) (e:=e)
      ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    rw [show 240+2*z.lead+Text.tables.length = 247+2*z.lead by cases z <;> rfl] at through
    exact through
  obtain ⟨h,f⟩ := ready ok
  have safe : Safe e (act u Text.tables) head :=
    Cursor.Safe.left (xs:=head) (ys:=[Op.sub 6 64]) (Buffer.startSafe h.ready)
  have scan := segment site.front safe
  rw [openLog h,show 247+2*z.lead+head.length = z.pc by cases z <;> rfl] at scan
  exact ⟨_,((go.link hint).link load).link scan,initial law h f⟩

theorem begin (law : LaneLaw) (big : 32768 ≤ d.n)
    (ptr : gpr s.cpu 7 = d.ptr) (len : gpr s.cpu 6 = d.n) (mem : s.mem = d.mem) :
    ∃ t, Path e 228 s (start d.ptr d.n) 339 t ∧ Flow d t 0 :=
  mount (z:=.h28) (image:=program) (by constructor <;> decide +kernel) law big ptr len mem

end Accelerando.Utf8.Dual
