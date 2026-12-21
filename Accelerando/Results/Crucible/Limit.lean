import Accelerando.Results.Crucible.Trace

namespace Accelerando.Crucible
open Widen (Slice contract canonical)
open AArch64.Extend
open AArch64.Tile (Entry)
open V3.Conveyor

variable {K : Type} {x : Slice} {g k t : Nat} {s u : Entry}
    {f : Behavior Entry (List (Stamped K))} {ops : List (Stamped K)}

/-- No ordering information, no limit on fusion, branching, scratch
    state or the number of times a payload can be copied. -/
def Accounts (x : Slice) (f : Behavior Entry (List (Stamped K))) :=
  ∀ s u ops, (contract x).pre s → f.returns s u ops →
    ∃ inventory : Inventory Nat Block,
      inventory.Covers (free s) fresh (sector 16 s.data) (sector 16 u.data) ∧
      inventory.touches.length ≤ demand Stamped.writes ops ∧
      inventory.mints.length ≤ demand Stamped.mints ops

theorem invoice (paid : Accounts x f) (right : Implements f (contract x))
    (valid : (contract x).pre s) (novel : challenge x s) (ran : f.returns s u ops) :
    Inventory.Cut x.units (demand Stamped.writes ops) (demand Stamped.mints ops) := by
  obtain ⟨receipt,proof,w,m⟩ := paid _ _ _ valid ran
  rw [(right.result valid ran).2] at proof
  rw [← x.charged]
  exact (proof.cut novel).increase w m

theorem cost (p : Tariff) (paid : Accounts x f) (right : Implements f (contract x))
    (valid : (contract x).pre s) (novel : challenge x s) (ran : f.returns s u ops) :
    x.units*p.unit + demand Stamped.single ops*p.single ≤ (fees p ops).sum := by
  have bound := (invoice paid right valid novel ran).price p.transfer p.mint
  rw [Nat.min_eq_right p.favor,Nat.add_comm p.transfer] at bound
  rw [balance,Nat.add_comm (_ * p.mint)]
  exact Nat.add_le_add_right bound _

theorem rigid (p : Tariff) (paid : Accounts x f) (right : Implements f (contract x))
    (valid : (contract x).pre s) (novel : challenge x s) (ran : f.returns s u ops)
    (expensive : p.mint < p.transfer) (mint : 0 < p.mint) (tax : 0 < p.single)
    (tight : (fees p ops).sum ≤ x.units*p.unit) :
    demand Stamped.writes ops = x.units ∧ demand Stamped.mints ops = x.units ∧
      demand Stamped.single ops = 0 := by
  have fee := cost p paid right valid novel ran
  have none : demand Stamped.single ops = 0 := by
    have h := Nat.le_mul_of_pos_right (demand Stamped.single ops) tax
    omega
  rw [balance,none,Nat.zero_mul,Nat.add_zero,Nat.add_comm,Tariff.unit,Nat.add_comm p.mint] at tight
  have eq := (invoice paid right valid novel ran).rigid expensive tight
  exact ⟨eq.1,eq.2 mint,none⟩

private theorem activity (f : Stamped AArch64.Stencil.Reg → Nat) (n : Nat)
    (plain : ∀ i, demand f (enrich (setup canonical i)) = 0 ∧
      demand f (enrich [advance i,subtract canonical i,back i,ret]) = 0)
    (step : ∀ j, demand f (enrich (run canonical j)) = n) :
    demand f (through g t) = t*g*n := by
  have add (a b : List Insn) : demand f (enrich (a++b)) =
      demand f (enrich a) + demand f (enrich b) := by simp [enrich,demand]
  have cost (j : Nat) : demand f (enrich (strip canonical j)) = j*n := by
    induction j with
    | zero => simp [strip,enrich,demand]
    | succ j ih => rw [strip,add,ih,step,Nat.succ_mul]
  obtain ⟨a,b⟩ := plain g
  rw [show [advance g,subtract canonical g,back g,ret] =
    [advance g] ++ [subtract canonical g,back g] ++ [ret] from rfl,add,add] at b
  have body : demand f (enrich (lap canonical g)) = g*n := by
    rw [lap,frame,add,add,cost]
    omega
  have reps : demand f (enrich (List.replicate t (lap canonical g)).flatten) = t*g*n := by
    induction t with
    | zero => simp [enrich,demand]
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons,add,body,ih,Nat.succ_mul,Nat.add_mul,Nat.add_comm]
  rw [through,trace,add,add,reps,a]
  omega

private theorem plainRun (j : Nat) : enrich (run canonical j) = enrich (run canonical 0) := by
  simp [enrich,run,Slice.tandem,tag,Insn.ops]

theorem writes (g t : Nat) : demand Stamped.writes (through g t) = 8*(t*g) := by
  rw [Nat.mul_comm]; exact activity _ 8 (fun _ => ⟨rfl,rfl⟩) (fun j => by rw [plainRun j]; decide +kernel)

theorem mints (g t : Nat) : demand Stamped.mints (through g t) = 8*(t*g) := by
  rw [Nat.mul_comm]; exact activity _ 8 (fun _ => ⟨rfl,rfl⟩) (fun j => by rw [plainRun j]; decide +kernel)

theorem paired (g t : Nat) : demand Stamped.single (through g t) = 0 := by
  simpa only [Nat.mul_zero] using activity (g:=g) (t:=t) Stamped.single 0
    (fun _ => ⟨rfl,rfl⟩) (fun j => by rw [plainRun j]; decide +kernel)

theorem attained (p : Tariff) (fit : Fit x g t) :
    (fees p (through g t)).sum = x.units*p.unit := by
  rw [balance,mints,writes,paired,Nat.zero_mul,Nat.add_zero,← Nat.mul_add,fit.sectors];rfl

theorem accounted (ok : Uniform f (contract x) ops)
    (w : demand Stamped.writes ops = x.units) (m : demand Stamped.mints ops = x.units) :
    Accounts x f := by
  intro s u zs valid ran
  have eq := ok.only valid ran
  rw [eq,w,m]
  have size : (cells x).length = x.units := x.charged
  refine ⟨⟨cells x,(cells x).map (sector 16 u.data)⟩,⟨?_,?_⟩,
    Nat.le_of_eq size,by simpa only [List.length_map] using Nat.le_of_eq size⟩
  · intro z miss
    rw [(ok.result valid ran).2]
    funext j
    apply Eq.symm
    unfold sector Slice.render ByteBank.write
    apply if_neg
    intro h
    apply miss
    apply (mem_sectors (by decide : 0 < 16) z).mpr
    exact ⟨⟨z*16+j.val-x.d,by omega⟩,by dsimp;omega⟩
  intro z one _
  exact .inr (List.mem_map_of_mem (List.count_pos_iff.mp (by change 0 < (cells x).count z;rw [one];decide)))

theorem admitted (fit : Fit x g t) :
    Accounts x (execute x g (program x.mode g)) :=
  accounted (correct fit) ((writes ..).trans fit.sectors.symm) ((mints ..).trans fit.sectors.symm)

end Accelerando.Crucible
