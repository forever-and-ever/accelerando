import Accelerando.Results.Prep.Stamp
import Accelerando.Results.Prep.Heat

namespace Accelerando.Prep.Forge
open Joint V3.Conveyor V3.Kiln
open AArch64.Tile (Entry)
open Pipeline (bare)

variable {K : Type} {t : Tract} {f : Behavior Entry (List (Stamped K))}

/-- Projection of arbitrary code. Observation and production are
    independent obligations on the same run, not on two worst cases. -/
def Accounts (t : Tract) (f : Behavior Entry (List (Stamped K))) :=
  ∀ s u z, (contract t).pre s → f.returns s u z →
    (∃ seen, DeterminesAt id t.bytes s.data seen ∧
      seen.length ≤ 16 * demand V3.Kiln.read z) ∧
    ∃ inv : Inventory Nat Tract.Payload,
      inv.Covers (Tract.stock s) Tract.allChanged (sector 16 s.data) (sector 16 u.data) ∧
      inv.touches.length ≤ demand Stamped.writes z ∧ inv.mints.length ≤ demand made z

theorem admitted {b : Behavior Entry (List (Stamped AArch64.Stencil.Reg))}
    (ok : Uniform b (contract t) bare) : Accounts t b := by
  intro s u z legal run
  cases ok.only legal run
  let keys := sectors 16 t.d 8192
  refine ⟨⟨t.pixels,t.readAll _,?_⟩,⟨keys,keys.map (sector 16 u.data)⟩,⟨?_,?_⟩,?_,?_⟩
  · simp [Tract.pixels,Pipeline.loadCount]
  · intro k miss
    rw [(ok.result legal run).2]
    funext j
    apply Eq.symm
    unfold sector Tract.render AArch64.write
    apply if_neg
    intro h
    apply miss
    apply (mem_sectors (by decide : 0 < 16) k).mpr
    exact ⟨⟨k*16+j.val-t.d,by omega⟩,by dsimp;omega⟩
  · intro k one _
    change keys.count k = 1 at one
    exact .inr (List.mem_map_of_mem (List.count_pos_iff.mp (by rw [one]; decide)))
  · exact Nat.le_of_eq (t.sectors_eq.trans Pipeline.writtenCount.symm)
  · rw [List.length_map]
    exact Nat.le_of_eq (t.sectors_eq.trans Pipeline.minted.symm)

variable (p : Price)

theorem mandatory (paid : Accounts t f) (ok : Implements f (contract t))
    {u : Entry} {z : List (Stamped K)} (ran : f.returns t.hostile u z) :
    256*p.burn + demand Stamped.single z*p.single ≤ (bill p z).sum := by
  obtain ⟨⟨seen,det,readFee⟩,inv,cover,stores,mints⟩ := paid _ _ _ t.legal ran
  have reads := Nat.le_trans (det.count t.listed (t.necessary _)) readFee
  simp only [Tract.pixels,List.length_map,List.length_range] at reads
  rw [(ok.result t.legal ran).2] at cover
  have cut := (cover.cut t.rich).increase stores mints
  rw [t.sectors_eq] at cut
  exact cost p (by omega) cut

structure Bid (K : Type) where
  tract : Tract
  program : Behavior Entry (List (Stamped K))
  priced : Accounts tract program
  correct : Implements program (contract tract)
  result : Entry
  path : List (Stamped K)
  ran : program.returns tract.hostile result path
  plan : Plan Port

/-- The challenger cannot avoid the chosen input by refusing to
    return on it. Every possible successful path incurs the bill. -/
theorem enter (paid : Accounts t f) (ok : Implements f (contract t)) :
    ∃ u z, f.returns t.hostile u z ∧ 256*p.burn ≤ (bill p z).sum := by
  obtain ⟨u,z,ran⟩ := (ok.total _ t.legal).2
  exact ⟨u,z,ran,Nat.le_trans (Nat.le_add_right ..) (mandatory p paid ok ran)⟩

variable [DecidableEq K] {xs : List (Bid K)} {d : Nat}

def Bid.jobs (x : Bid K) := tickets x.path
def Bid.fees (x : Bid K) := bill p x.path

theorem rivals (v : Refill p.burn) (run : Batch supply Bid.jobs Bid.plan xs d)
    (paid : Metered v (Bid.fees p) Bid.plan xs) :
    Nonempty (Offer supply v (256*p.burn) xs.length d) :=
  ⟨⟨_,_,_,_,_,rfl,run,paid,fun x _ =>
    Nat.le_trans (Nat.le_add_right ..) (mandatory p x.priced x.correct x.ran)⟩⟩

theorem lower (run : Batch supply Bid.jobs Bid.plan xs d)
    (paid : Metered Pipeline.fuel (Bid.fees nominal) Bid.plan xs) :
    xs.length*288 ≤ d+1 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 by decide)
  rw [Nat.mul_assoc,Nat.succ_mul d]
  exact Pipeline.nominalRate.lower (rivals nominal _ run paid)

end Accelerando.Prep.Forge
