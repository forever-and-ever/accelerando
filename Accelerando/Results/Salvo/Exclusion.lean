import Accelerando.Results.Salvo.Image
import Accelerando.Models.V3.Response
import Accelerando.Schedule.Flow

namespace Accelerando.Salvo
open AArch64.Tile Joint Palette V3.Slice V3.Packets

def clock (swap : Bool) := model .ports (color (phase swap))

def sample (swap : Bool) := trial (by decide) (phase swap) answer

variable {swap : Bool} {p : Behavior Entry Track} {t : Entry} {tr : Track}
    (allowed : eligible swap p) (ok : Implements p (contract swap))
    (ran : p.returns ((sample swap).start Symmetric.full) t tr)

include allowed ok ran in
theorem invoice {h : Nat} {plan : Plan V3.Unit}
    (run : V3.Response.machine.Run tr.ops plan (h+9)) :
    1024 ≤ demand (V3.Response.tariff h).fee plan := by
  obtain ⟨_,l,localLaw,_,_,replay⟩ := allowed _ _ ran
  have account : ∀ y, SameChoices V3.alphabet tr.ops l Symmetric.full y →
      answer y = result V3.alphabet tr.ops l y := by
    intro y same
    obtain ⟨u,r,other,out⟩ := replay y same
    have proof := (sample swap).result y u (ok.result ((sample swap).legal y) other)
    exact proof.symm.trans out
  have need := V3.Response.value run localLaw account
    (Symmetric.volley rfl (by decide)) _ (List.nodup_finRange 512)
  rw [List.length_finRange] at need
  exact need

include allowed ok ran in
private theorem floor {plan : Plan V3.Unit}
    (legal : Legal V3.Response.machine.supply .single
      (V3.Response.machine.model.lower tr.ops) plan) : 28 ≤ elapsed plan := by
  apply Nat.le_of_not_lt
  intro short
  have run : V3.Response.machine.Run tr.ops plan (18+9) :=
    ⟨legal,elapsed_le.mp (by omega)⟩
  have demand := invoice allowed ok ran run
  have supply := (V3.Response.tariff 18).isolated (V3.Response.priced 18) run.legal
  change _ ≤ (18+4)*32+18*16 at supply
  omega

include allowed ok ran in
theorem isolated {d : Nat} (hit : (clock swap).clock.meets tr d) : 28 ≤ d := by
  obtain ⟨_,legal,_,done⟩ := (strip .ports (color (phase swap))).latency tr _ hit
  exact Nat.le_trans (floor allowed ok ran legal) (elapsed_le.mpr done)

private theorem lift {h : Nat} {plan : Plan V3.Unit}
    (ok : V3.Response.machine.Run tr.ops plan (h+9)) :
    ∀ s ∈ plan, (V3.Response.tariff h).low.fee s ≤ (V3.Response.tariff h).high.fee s := by
  intro s mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n,get⟩ := ok.named slot
  exact V3.Response.dominates _ _ _ (ok.valid get slot).1

private def span (r : Delivery V3.Unit) := elapsed r.plan - 9

private theorem unfold_price {rs : List (Delivery V3.Unit)}
    (le : ∀ r ∈ rs, 28 ≤ elapsed r.plan) :
    demand span rs + rs.length * 9 = flow rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at le
    specialize ih le.2
    have := le.1
    simp only [demand,flow,span,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul] at ih ⊢
    omega

include allowed ok ran in
private theorem tariff {per d : Nat} {rs : List (Delivery V3.Unit)}
    (h : Pace V3.Response.machine.supply (V3.Response.machine.model.lower tr.ops) per d rs) :
    73 * rs.length ≤ 2 * per + flow rs := by
  have le : ∀ r ∈ rs, 28 ≤ elapsed r.plan :=
    fun r hr => floor allowed ok ran (h.response r hr).1
  have active (r) (hr : r ∈ rs) : V3.Response.machine.Run tr.ops r.plan (span r + 9) := by
    refine ⟨(h.response r hr).1,elapsed_le.mp ?_⟩
    have := le r hr
    unfold span
    omega
  have pay := (V3.Response.tariff 0).shared (volume := 1024) span (V3.Response.priced 0) h
    (fun r hr => lift (h := span r) (tr := tr) (active r hr))
    (fun r hr => invoice (h := span r) allowed ok ran (active r hr))
  have eq := unfold_price le
  omega

include allowed ok ran in
theorem balance {per d : Nat} {rs : List (Delivery V3.Unit)}
    (paced : Pace (clock swap).supply ((clock swap).lower tr) per d rs) :
    73 * rs.length ≤ 2 * per + flow rs := by
  have one := Pace.erase (m := V3.Packets.base .ports) (f := layer (color (phase swap))) (t := tr) paced
  have two := Pace.erase (m := (core .ports).model) (f := V3.front) (t := tr.ops) one
  have price := tariff allowed ok ran two
  simp only [List.length_map] at price
  exact Nat.le_trans price (Nat.add_le_add_left
    (Nat.le_trans (flow_trim _ _) (flow_trim _ _)) _)

include allowed ok ran in
theorem steady {per : Nat} {plans : Train V3.Unit}
    (rep : Repeats (clock swap).supply ((clock swap).lower tr) per plans) :
    64 * plans.length ≤ per * 3 := by
  obtain ⟨ps,len,train⟩ := (strip .ports (color (phase swap))).train tr per plans rep
  have need (s : Plan V3.Unit) (hs : s ∈ ps) :
      64 ≤ demand (meter .load) s := by
    let h := elapsed s
    have run : V3.Response.machine.Run tr.ops s (h+9) :=
      ⟨train.copies _ hs,elapsed_le.mp (Nat.le_add_right _ _)⟩
    have enough := invoice allowed ok ran run
    have more : demand (V3.Response.tariff h).fee s ≤ 16 * demand (meter V3.Unit.load) s :=
      (V3.Response.tariff h).peak (lift (tr := tr) run)
    omega
  rw [Nat.mul_comm,← len]
  exact train.capacity .load 3 _ (fun _ => Nat.le_refl _) need

end Accelerando.Salvo
