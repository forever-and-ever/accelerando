import Accelerando.Models.V3.Slice
import Accelerando.Specs.Symmetric

namespace Accelerando.Salvo
open AArch64 Block V3.Slice V3.Packets

def words : List Nat :=
  [0xad400420, 0xad410c22, 0xad401444, 0x6e241c00, 0x6e251c21, 0xad000400,
   0xad411c46, 0xad424430, 0xad434c32, 0x6e261c42, 0x6e271c63, 0xad010c02,
   0xad425454, 0xad435c56, 0xad446438, 0x6e341e10, 0x6e351e31, 0xad024410,
   0xad456c3a, 0xad44745c, 0xad457c5e, 0x6e361e52, 0x6e371e73, 0xad034c12,
   0xad460420, 0xad471424, 0xad460c42, 0x6e3c1f18, 0x6e3d1f39, 0xad046418,
   0xad471c46, 0xad484430, 0xad495434, 0x6e3e1f5a, 0x6e3f1f7b, 0xad056c1a,
   0xad484c52, 0xad495c56, 0xad4a6438, 0x6e221c00, 0x6e231c21, 0xad060400,
   0xad4b743c, 0xad4a6c5a, 0xad4b7c5e, 0x6e261c84, 0x6e271ca5, 0xad071404,
   0xad4c0420, 0xad4c0c42, 0x6e321e10, 0x6e331e31, 0xad084410, 0x6e361e94,
   0x6e371eb5, 0xad095414, 0x6e3a1f18, 0x6e3b1f39, 0xad0a6418, 0x6e3e1f9c,
   0x6e3f1fbd, 0xad0b741c, 0x6e221c00, 0x6e231c21, 0xad0c0400, 0xa95a1023,
   0xa95a1845, 0xca050063, 0xca060084, 0xa91a1003, 0xa95b2027, 0xa95b2849,
   0xca0900e7, 0xca0a0108, 0xa91b2007, 0xa95c302b, 0xa95c384d, 0xca0d016b,
   0xca0e018c, 0xa91c300b, 0xa95d1023, 0xa95d1845, 0xca050063, 0xca060084,
   0xa91d1003, 0xa95e2027, 0xa95e2849, 0xca0900e7, 0xca0a0108, 0xa91e2007,
   0xa95f302b, 0xa95f384d, 0xca0d016b, 0xca0e018c, 0xa91f300b, 0xd65f03c0]

def bytes := words.flatMap fun w => [w%256,w/256%256,w/65536%256,w/16777216]
def rows := (compile 512 bytes).getD []
def track := annotate bytes (Tape.path rows)
def answer : Tile.Contents 512 → Fin 512 → Tile.Byte := Symmetric.difference
def program := routine 512 bytes
def phase (swap : Bool) : Phase := if swap then (4,0) else (0,4)
def contract (swap : Bool) := slice (phase swap) answer
def eligible (swap : Bool) := admits (by decide) (phase swap) answer Symmetric.full

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem decoded : compile 512 bytes = some rows := by decide +kernel
theorem charged : complete 512 track := by
  unfold complete
  decide +kernel
theorem wired : Tape.check role rows := by decide +kernel

def wanted (i : Fin 512) : Tape.Term (Block.Input 512) Logic :=
  .binary .xor (.read (false,i)) (.read (true,i))

theorem replies : ∀ i : Fin 512, Tape.symbolic role rows i = some (wanted i) := by
  decide +kernel

theorem solved : Tile.Solves bytes rows answer :=
  ⟨decoded,wired,fun x init => funext fun j =>
    Tape.sound (a := alphabet) (x := x) init 0 eval (replies j)⟩

theorem correct (swap : Bool) : Uniform program (contract swap) track :=
  (solved.correct.annotate (annotate bytes)).restrict _

theorem accounted (swap : Bool) : eligible swap program :=
  admitted solved charged (by decide) _ _

end Accelerando.Salvo
