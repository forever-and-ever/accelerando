import Accelerando.Results.Dense.Budget

namespace Accelerando.Dense.Fork
open Joint V3.Weave AArch64.Block
open Strip (Order)

variable {seq : Order} {n : Nat}

theorem responsive (h : seq.Perm sweep) (φ : Phase) (lo : 0 < n) :
    ∃ rs, rs.length = 3 ∧ Pace supply ((model Label).lower (combined seq φ n))
      (64*n) (response n+6) rs := by
  let g := (combined seq φ n).frame
  refine ⟨_,rfl,Frame.launch (g := g) (fun _ _ => rfl) (origins n)
    (marks seq φ) beginAt ?_ (fun a _ => delay h φ n a)⟩
  apply Frame.train (g := g) (by omega) (fun _ _ => rfl) (by simp [origins])
  · intro m hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact (delay h φ n a).sound
  let x := ticket seq φ n
  have all : ∀ y ∈ [x,x,x], row.Honored y := by simpa using honored h φ lo
  have ok := guaranteed.mixed (k := n) all (by
    change n+(n+(n+0)) ≤ n*3
    omega)
  simp only [Rail.stream,x,ticket,Nat.zero_add,show n+n = 2*n by omega,Nat.mul_comm n 64] at ok
  exact ok

variable {f : Logic} {code : List Nat}

def Peak (f : Logic) (n : Nat) (hi : n < 65536) (code : List Nat) :=
  Fastest (model Label) (contract (512*n) (eval f)) (admits f hi) (route code)
    (64*n) 3 ∧
  Timely (model Label) (contract (512*n) (eval f)) (admits f hi) (route code)
    (goal n 6)

theorem optimal (ok : Checked f n code) (lo : 0 < n) (hi : n < 65536) :
    Peak f n hi code := by
  refine Joint.peak (m := model Label) (goal := goal n 6)
    (fun _ _ => rfl) (correct ok lo hi) (admission ok lo hi) (Nat.succ_pos 2)
    ?_ (fun _ a c => lower (pivot f) a c)
  rintro t ⟨s,u,pre,ran⟩
  obtain rfl := emitted ok lo hi pre.2 ran
  exact responsive (ok.2 (select s.regs)).2.1 (phase s.regs) lo

theorem bracket (ok : Checked f n code) (lo : 0 < n) (hi : n < 65536) :
    (model Label).clock.Sandwich (contract (512*n) (eval f)) (admits f hi) (route code)
      ((64*n+2)/3 + 3) (response n + 6) :=
  (optimal ok lo hi).2.bracket (cutoff f lo hi)

end Accelerando.Dense.Fork
