import Accelerando.Results.Braid.Optimal
import Accelerando.Schedule.Duel

namespace Accelerando.Braid
open Joint Scoreboard V3.Conveyor
open AArch64.Stencil (Reg)

structure Request where
  tick : Nat
  word : List Bool
  live : 0 < word.length
  start : Nat

variable (H : Nat)

def feed (i : Nat) : List Request → List Request
  | [] => []
  | x::xs => {x with start:=i} :: feed ((Afterglow.meter H).run i x.word) xs

theorem online (xs ys : List Request) (i : Nat) :
    feed H i (xs++ys) = feed H i xs ++
      feed H ((Afterglow.meter H).run i (xs.flatMap Request.word)) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,feed,List.flatMap_cons,Accountant.run,List.foldl_append,ih]

def Request.time (r : Request) := (Afterglow.meter H).cost r.start r.word
def Request.ops (r : Request) := code H r.start r.word
def Request.pick (r : Request) : Rail.Ticket Port :=
  ⟨r.time H,fun a => plan (play H a r.start r.word)⟩

theorem Request.pos (r : Request) : 0 < r.time H :=
  Nat.lt_of_lt_of_le r.live (Afterglow.minimum ..)

theorem Request.ok (r : Request) (a : Nat) :
    Placed a (r.time H) (play H a r.start r.word) (r.ops H) := by
  obtain ⟨t,w,h,i⟩ := r
  cases w
  · contradiction
  exact composed ..

def stage : Service.Stage Request Port :=
  ⟨1,1,supply,rail,jobs ∘ Request.ops H,Request.pick H⟩

theorem valid : (stage H).Valid where
  positive := Nat.zero_lt_one
  valid := funded
  charged r a := (r.ok H a).paid.cash
  legal r a := (r.ok H a).seats
  starts r a := by
    change Service.From (a/1) _
    rw [Nat.div_one];exact (r.ok H a).ready
  ends r a := by
    change Done _ ((a+r.time H+0)/1+1)
    rw [Nat.div_one];exact (r.ok H a).done

def deadline (xs : List Request) := (stage H).target Request.tick xs + 1

theorem exactPlan (xs : List Request) (order : Service.Ordered Request.tick xs) :
    let g := stage H
    Batch supply (g.jobs ∘ Prod.snd) g.atSlot (g.bookings Request.tick xs) (deadline H xs) ∧
    (g.controller Request.tick).follows (Service.Stage.ready Request.tick) xs (g.runs Request.tick xs) :=
  ⟨(valid H).complete _ _,(valid H).follows order⟩

def Lingers (op : Instruction Reg Port) :=
  ∀ u ∈ [op.front,op.execute], ∀ x ∈ u.uses, x.unit = .write → x.tick+1 < u.duration

theorem linger (r : Request) : ∀ j ∈ (stage H).jobs r, Trails .write 1 j := by
  have one (b slow : Bool) : ∀ u ∈ block b slow, Lingers u := by
    unfold Lingers
    revert b slow;decide +kernel
  have body (i : Nat) (w : List Bool) : ∀ u ∈ code H i w, Lingers u := by
    induction w generalizing i with
    | nil =>
      change ∀ u ∈ exit, Lingers u
      unfold Lingers;decide +kernel
    | cons b w ih =>
      rw [script,List.forall_mem_append]
      exact ⟨one _ _,ih _⟩
  exact Scoreboard.trail (body _ _)

/-- Any interleaving, not just the constructive play, pays the
    accumulated backlog and the final drain. -/
theorem impossible {X : Type} (see : X → Request) {slot : X → Plan Port}
    {xs : List X} {d : Nat} (live : xs ≠ [])
    (fits : Batch supply ((stage H).jobs ∘ see) slot xs d)
    (order : Service.Ordered Request.tick (xs.map see))
    (starts : ∀ x ∈ xs, Service.From (see x).tick (slot x)) :
    deadline H (xs.map see) ≤ d := by
  have cut := Service.Stage.grouped (by decide : 0 < 2) (valid H) .write see fits
    (fun _ => Nat.le_refl _) order starts (fun x _ => linger H (see x)) (by
      intro x hx
      refine ⟨(see x).pos H,?_⟩
      have paid := Scoreboard.debit (code:=(see x).ops H) (fits.localFit x hx) .write
      rw [Request.ops,bill,Nat.mul_comm 2] at paid
      exact paid)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs live
  exact cut.regret (List.mem_map_of_mem hx)


/-- Give every competing trace a free initial choice of history.
    Addressing, register pressure and arithmetic are optional; a
    changed sector still requires a charged write. -/
structure Challenge (K : Type) where
  n : Nat
  page : Page n
  tick : Nat
  ops : List (Stamped K)
  right : Rival page ops
  start : Nat
  credit : Nat
  slots : Plan Port
  fromTick : Service.From tick slots

namespace Challenge
variable {K : Type} [DecidableEq K]

def jobs (x : Challenge K) :=
  Scoreboard.jobs ((StoreMode.toll H).issue StoreMode.extra x.credit x.ops)

def best (x : Challenge K) : Request :=
  ⟨x.tick,List.replicate x.n true,by rw [List.length_replicate];exact x.page.live,x.start⟩

omit [DecidableEq K] in
theorem amount (x : Challenge K) : (stage H).cost x.best = x.n := by
  change (Afterglow.meter H).cost x.start (List.replicate x.n true) = _
  exact Afterglow.pairs H x.start x.n

/-- Compare with the all-pair policy on every nonempty prefix,
    allowing scalar competitors to finish on their final write tick. -/
theorem regret {xs : List (Challenge K)} {d : Nat} (live : xs ≠ [])
    (fits : Batch supply (jobs H) slots xs d)
    (order : Service.Ordered Request.tick (xs.map best)) :
    deadline H (xs.map best) ≤ d + 1 := by
  have cut := Service.Stage.grouped (by decide : 0 < 2) (valid H) .write best fits
    (fun _ => Nat.le_refl _) order (fun x _ => x.fromTick)
    (fun x _ => StoreMode.clear H _ _) (by
      intro x hx
      rw [amount]
      refine ⟨x.page.live,?_⟩
      have paid := Scoreboard.debit (code:=(StoreMode.toll H).issue StoreMode.extra x.credit x.ops)
        (fits.localFit x hx) .write
      refine Nat.le_trans ?_ paid
      rw [Nat.mul_comm]
      exact Nat.le_trans (mandatory x.page x.right) <|
        Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq ((StoreMode.toll H).debit StoreMode.extra
          (Scoreboard.fee .write) Stamped.writes (fun _ _ => StoreMode.charge ..) _ x.ops).symm))
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs live
  exact cut.regret (List.mem_map_of_mem hx)

end Challenge

end Accelerando.Braid
