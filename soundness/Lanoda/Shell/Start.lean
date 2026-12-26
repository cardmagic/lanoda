import Lanoda.Shell.Script
/-! The start of worker 0. The real function `start_worker` changes only the bases and the regions of the tables. After it, the state is ready for the first
declaration. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full
variable {W : World} {us : List Nat} {s t : State}

/-- The names of the regions of a worker, and the number of workers. No checking function reads them. -/
def regionCounts : List String := ["nodeLow", "nodeSpan", "pairLow", "pairSpan", "levelLow", "levelSpan", "naturalLow", "naturalSpan", "limbLow", "limbSpan", "workers"]

/-- The state after the loader, with the bases at the ends of the tables. -/
def based (s : State) : State :=
  { s with scalar := set (set (set s.scalar "temporaryBase" (s.scalar "nodeCount")) "pairBase" (s.scalar "pairCount")) "naturalBase" (s.scalar "naturalCount") }

/-- The numbers that `start_worker` reads are small, so no operation wraps. -/
structure Startable (s : State) : Prop where
  workers : 1 ≤ s.scalar "workers"
  small : ∀ x ∈ ["nodeCount", "pairCount", "levelCount", "naturalCount", "limbCount"], 0 ≤ s.scalar x ∧ s.scalar x ≤ 2 ^ 40

theorem start_worker_step {n} (h : Startable s) : Runs program n "start_worker" [0] s fun _ u => Outside [] regionCounts (based s) u := by
  obtain ⟨w, c⟩ := h
  have c1 := c "nodeCount" (by decide)
  have c2 := c "pairCount" (by decide)
  have c3 := c "levelCount" (by decide)
  have c4 := c "naturalCount" (by decide)
  have c5 := c "limbCount" (by decide)
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_start_worker) rfl rfl ?_
    have z : wrap 0 = 0 := wrap_small (by omega) (by omega)
    have keep : ∀ {n : Int}, 0 ≤ n ∧ n ≤ 2 ^ 40 → wrap (n + wrap 0) = n := fun h => by rw [z, Int.add_zero]; exact wrap_small (by omega) (by omega)
    simp only [f_start_worker, binary]
    simp [binary, keep c1, keep c2, keep c3, keep c4, keep c5]
    intro _
    refine ⟨fun _ _ => rfl, fun x q => ?_⟩
    simp only [regionCounts, List.mem_cons, List.not_mem_nil, or_false, not_or] at q
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := q
    simp only [based, set]
    repeat' split
    all_goals simp_all

/-- A change of the regions keeps all facts about the state before a declaration. -/
theorem Filed.region (f : Filed W s) (o : Outside [] regionCounts s t) : Filed W t ∧ Grow s t := by
  have ar : ∀ a, t.array a = s.array a := fun a => o.arrays a (by simp)
  have sc : ∀ x, x ∉ regionCounts → t.scalar x = s.scalar x := o.scalars
  have al : Outside aloofNames loopCounts s t := ⟨fun a _ => ar a, fun x q => sc x fun m => q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))⟩
  obtain ⟨re, gr⟩ := f.rested.beside al
  have cd := sc "currentDeclaration" (by decide)
  have we := sc "walkEpoch" (by decide)
  have fl := sc "fuelLimit" (by decide)
  have fe := sc "failureEpoch" (by decide)
  have ea : ∀ {c}, Earlier t c → Earlier s c := fun h => by unfold Earlier at h ⊢; rwa [ar, cd] at h
  have ae : ∀ {c}, Earlier s c → Earlier t c := fun h => by unfold Earlier at h ⊢; rwa [ar, cd]
  exact ⟨{
    rested := re
    zeroed := fun i => by rw [ar]; exact f.zeroed i
    stamps := fun i => by rw [ar, we]; exact f.stamps i
    epoch := by rw [we]; exact f.epoch
    limit := by rw [fl]; exact f.limit
    cost := by rw [we, fl]; exact f.cost
    positive := by rw [cd]; exact f.positive
    epochs := by rw [fe, cd]; exact f.epochs
    unfolded := fun i => by rw [ar, cd]; exact f.unfolded i
    idle := fun i => by rw [ar, cd]; exact f.idle i
    stage := fun c => by rw [ar, ar]; exact f.stage c
    typed := fun c => by
      rw [ar, ar]
      obtain ⟨⟨ns, a⟩, b⟩ := f.typed c
      exact ⟨⟨ns, a.grow gr⟩, b.imp id fun ⟨x, h⟩ => ⟨x, gr.holds h⟩⟩
    listed := fun k => by rw [ar]; exact f.listed k
    stated := fun c h => (f.stated c (ea h)).same gr fun a _ => ar a
    kinds := fun g => (f.kinds g).imp (fun h => h.same fun a _ => ar a) fun h => ⟨by rw [ar]; exact h.1, ae h.2⟩
    unnamed := fun g => by rw [ar]; exact f.unnamed g
    special := fun k m h => f.special k m (ea (by rwa [ar] at h))
    names := by rw [ar]; exact f.names
    count := fun c => by rw [ar, ar]; exact f.count c
    bounds := fun c => by simp only [ar]; exact f.bounds c
    family := fun c h => by rw [ar] at h ⊢; exact (f.family c h).same gr fun a _ => ar a
    ruled := fun c k h => by
      obtain ⟨a, b, x, y, z⟩ := h
      simp only [rulePlace, ar] at a x y z
      exact (f.ruled c k ⟨a, ea b, x, y, z⟩).same gr fun a _ => ar a
    singled := fun c h j q => by
      rw [ar] at h j
      unfold Singular at q
      rw [ar] at q
      exact f.singled c h j ⟨q.1, (ea ⟨by rw [ar]; exact j, q.2⟩).2⟩
    cached := fun i h => by
      rw [ar] at h
      obtain ⟨a, b, h1, h2, h3⟩ := f.cached i h
      exact ⟨a, b, by rw [ar]; exact gr.level _ _ h1, by rw [ar]; exact gr.level _ _ h2, h3⟩
    proposition := by rw [sc _ (by decide)]; exact gr.holds f.proposition
    one := by rw [sc _ (by decide)]; exact gr.level _ _ f.one }, gr⟩

theorem Script.moved {n U'} (f : Filed bare t) (gr : Grow s t) (ar : ∀ a ∈ steadyNames, t.array a = s.array a)
    (cd : t.scalar "currentDeclaration" = s.scalar "currentDeclaration") (p : Script s W n U') : Script t W n U' := by
  have beside : ∀ k, Outside aloofNames loopCounts t (atJob t k) := fun k => ⟨fun _ _ => rfl, fun x q => set_other _ fun e => q (by rw [e]; decide)⟩
  have step : ∀ k, Grow (atJob s k) (atJob t k) := fun k => (atJob_grow gr).trans (f.rested.beside (beside k)).2
  induction p with
  | none => exact .none
  | define _ pe ih => exact .define ih (by rw [cd]; exact pe.moved (step _) ar (by simp [atJob]))
  | group _ co ih => exact .group ih (by rw [cd]; exact co.moved (step _) ar (by simp [atJob]))

/-- Soundness for a file that worker 0 checks. The facts are about the state after the loader. The real function `start_worker` makes the first state of the job
loop from it. -/
theorem worker_sound (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) (r : Startable s) (f : Filed bare (based s)) {n U u w k a}
    (p : Script (based s) bare n U) (e : call program k "start_worker" [0] s = some (a, u)) (l : Loops u n w) :
    ∃ W, W.constants = U.constants ∧ Assembled W ∧ Typed W ∧ Filed W w := by
  have o := start_worker_step r a u e
  obtain ⟨g, gr⟩ := f.region o
  exact script_sound theory g (p.moved g gr (fun a _ => o.arrays a (by simp)) (o.scalars _ (by decide))) l
end Lanoda.Shell
