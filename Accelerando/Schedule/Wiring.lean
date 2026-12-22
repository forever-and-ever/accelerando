import Accelerando.Schedule.Meter
import Accelerando.Schedule.Convoy

namespace Accelerando.Joint

/-- A rank must not let a request outside the input masquerade
    as authorization for an input key. -/
structure Wiring (q : Nat) (slot : Nat → Nat) : Prop where
  range : ∀ k, slot k < q ↔ k < q
  unique : ∀ j k, j < q → k < q → slot j = slot k → j = k

theorem Tether.wire {q : Nat} {slot a b h : Nat → Nat} {io : Station.Record Nat}
    (w : Wiring q slot) (ok : Tether q a b id (io.map (Prod.map (Probe.rekey slot slot) id)))
    (sooner : ∀ k, h k ≤ b (slot k)) :
    Tether q (fun k => a (slot k)) h id io := by
  have same (j k : Nat) (inside : k < q) (eq : slot j = slot k) : j = k :=
    w.unique _ _ ((w.range j).mp (by rw [eq]; exact (w.range k).mpr inside)) inside eq
  constructor
  · intro k hk
    obtain ⟨t,mem,lt⟩ := ok.before _ ((w.range _).mpr hk)
    obtain ⟨⟨u,v⟩,here,hit⟩ := List.mem_map.mp mem
    cases u <;> simp [Probe.rekey] at hit
    obtain ⟨eq,rfl⟩ := hit
    rw [same _ _ hk eq] at here
    exact ⟨_,here,lt⟩
  · intro ks t mem j hit
    have paid := ok.wait (ks.map slot) t (List.mem_map.mpr ⟨_,mem,rfl⟩)
      (slot j) (List.mem_map_of_mem hit)
    exact ⟨(w.range _).mp paid.1,Nat.le_trans (sooner j) paid.2⟩
  intro k hk
  obtain ⟨ks,t,mem,hit⟩ := ok.seen _ ((w.range _).mpr hk)
  obtain ⟨⟨u,v⟩,here,mark⟩ := List.mem_map.mp mem
  cases u <;> simp [Probe.rekey] at mark
  obtain ⟨rfl,rfl⟩ := mark
  obtain ⟨j,there,eq⟩ := List.mem_map.mp hit
  rw [same _ _ hk eq] at there
  exact ⟨_,_,here,there⟩

namespace Sluice
variable {p : Pool} {s : Sluice} {r w : Nat → Nat} {n d : Nat}
  {slot : Nat → Nat → Nat} {a : Pool.Key → Nat}

def via (w : Nat → Nat) (slot : Nat → Nat → Nat) (k : Pool.Key) := (k.1,slot (w k.1) k.2)

theorem Fits.pull {K J : Type} {need : K → Prop} {useKey : J → Prop} {start : K → Nat}
    (ok : s.Fits need start d) (f : J → K)
    (source : ∀ k, useKey k → need (f k))
    (unique : ∀ i j, useKey i → useKey j → f i = f j → i = j) :
    s.Fits useKey (start ∘ f) d := by
  refine ⟨fun k hk => ok.done _ (source k hk),?_⟩
  intro b hb
  obtain ⟨pay,paid,same⟩ := ok.holds _ hb
  refine ⟨pay ∘ f,⟨fun k hk => paid.done _ (source k hk),?_⟩,fun k hk => same _ (source k hk)⟩
  exact fun i j hi hj lane le ne =>
    paid.separate _ _ (source i hi) (source j hj) lane le (mt (unique i j hi hj) ne)

theorem Ledger.wire (ok : s.Ledger r n d (Pool.active w n) a)
    (layout : ∀ i, i < n → Wiring (w i) (slot (w i))) :
    s.Ledger r n d (Pool.active w n) (a ∘ via w slot) := by
  have uses (k) (hk : Pool.active w n k) : Pool.active w n (via w slot k) :=
    ⟨hk.1,((layout _ hk.1).range _).mpr hk.2⟩
  refine ⟨ok.paid.pull (via w slot) uses ?_,ok.last,fun k hk => ok.fresh _ (uses k hk)⟩
  rintro ⟨i,j⟩ ⟨x,y⟩ hj hy eq
  obtain ⟨rfl,hit⟩ : i = x ∧ slot (w i) j = slot (w x) y := Prod.mk.inj eq
  exact Prod.ext rfl ((layout i hj.1).unique _ _ hj.2 hy.2 hit)

variable {G R : Type} [DecidableEq G] [DecidableEq R] {cap : Supply R}
    {tape : Nat → Station.Tape Nat G R} {plan : Nat → Plan R}

/-- A schedule on *physical* keys, with all reservations paid and
    every issued access matched to its real launch or delivery. -/
structure Coupled (s : Sluice) (cap : Supply R) (r w : Nat → Nat)
    (tape : Nat → Station.Tape Nat G R) (n d : Nat) (plan : Nat → Plan R)
    (start : Pool.Key → Nat) (consumed : Nat → Nat := w) : Prop where
  core : Batch cap (fun i => Station.tasks (tape i)) plan (List.range n) d
  released : ∀ i, i < n → Service.From (r i) (plan i)
  ledger : s.Ledger r n d (Pool.active w n) start
  link : ∀ i, i < n → Tether (w i) (fun j => start (i,j))
    (fun j => start (i,j)+s.transit) id (Station.log (tape i) (plan i)) (consumed i)

theorem couple (v : Convoy p) (layout : ∀ i, i < n → Wiring (w i) (slot (w i)))
    (rate : s.Rate p) (safe : s.transit ≤ p.latency)
    (ok : Dock p cap r w (fun i => (tape i).map (Station.relabel (slot (w i)) (slot (w i))))
      n d plan (v.fill r w)) :
    Coupled s cap r w tape n d plan (fun k => (v.fill r w (via w slot k)).start) := by
  have core := ok.core
  simp only [Station.tasks,Station.core,List.map_map,Function.comp_def,Station.relabel] at core
  have slots := rate.lift safe v.scale v.offset (idx:=v.index r w) ok.pool
  refine ⟨core,ok.openAt,slots.wire layout,?_⟩
  intro i hi
  have link := ok.link i hi
  rw [Station.log_rekey] at link
  exact Tether.wire (layout i hi) link (fun _ => Nat.add_le_add_left safe _)

end Sluice
end Accelerando.Joint
