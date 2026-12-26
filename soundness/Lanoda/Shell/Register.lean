import Lanoda.Shell.Match
/-! `register_group`: the families of an earlier declaration join the table for a nested type. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R}

/-- A step of the kernel that can also write the table of families. -/
structure Widened (R : Setting) (base : Int) (s t : State) : Prop where
  inv : Inv R t
  grow : Grow s t
  low : ∀ j < base, t.array "stack" j = s.array "stack" j
  arrays : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → t.array a = s.array a
  scalars : ∀ x ∈ fixedCounts, x ≠ "familyCount" → t.scalar x = s.scalar x
  cost : cost t ≤ cost s
  top : t.scalar "stackTop" = s.scalar "stackTop"

theorem Widened.of {s t} (c : Calmly R s t) : Widened R (s.scalar "stackTop") s t :=
  ⟨c.1.inv, c.1.grow, c.1.low, fun a m _ _ => c.1.arrays a m, fun a m _ => c.1.scalars a m, c.1.cost, c.2⟩

theorem Widened.trans {b c s t u} (h : Widened R b s t) (k : Widened R c t u) (l : b ≤ c) : Widened R b s u :=
  ⟨k.inv, h.grow.trans k.grow, fun j q => (k.low j (by omega)).trans (h.low j q),
    fun a m p q => (k.arrays a m p q).trans (h.arrays a m p q), fun a m p => (k.scalars a m p).trans (h.scalars a m p),
    Int.le_trans k.cost h.cost, k.top.trans h.top⟩

/-- The kernel writes only a set of tables that no other step reads. -/
theorem widen {b s t} (w : Inv R s) (ar : ∀ a, a ≠ "familyHead" → a ≠ "familyName" → t.array a = s.array a)
    (sc : ∀ x, x ≠ "familyCount" → x ≠ "matchedFamily" → t.scalar x = s.scalar x) : Widened R b s t := by
  obtain ⟨c1, c2, c3⟩ := stores_grow (t := t) w.core w.tables
    (fun a m => ar a (by rintro rfl; revert m; decide) (by rintro rfl; revert m; decide))
    (fun x m => sc x (by revert x; decide) (by revert x; decide)) fun q => Unmoved.both
      ⟨fun a m => ar a (by revert a; decide) (by revert a; decide), fun x m => sc x (by revert x; decide) (by revert x; decide)⟩ q
  have num := w.numbers
  have e1 := sc "fuel" (by decide) (by decide)
  have e2 := sc "walkEpoch" (by decide) (by decide)
  have e3 := sc "stackTop" (by decide) (by decide)
  have ec : cost t = cost s := by simp only [cost, e1, e2]
  exact ⟨w.regroup c3 c1 c2 (fun a m => ar a (by rintro rfl; revert m; decide) (by rintro rfl; revert m; decide))
    (sc "failureEpoch" (by decide) (by decide)) (by rw [e2, ar "walkStamp" (by decide) (by decide)]; exact w.stamps)
    ⟨by rw [e1]; exact num.fuel, by rw [e2]; exact num.epoch, by rw [ec]; exact num.cost, by rw [e3]; exact num.stack⟩
    ⟨fun a m => ar a (by rintro rfl; revert m; decide) (by rintro rfl; revert m; decide),
      fun x m => sc x (by rintro rfl; revert m; decide) (by rintro rfl; revert m; decide)⟩, c3,
    fun j _ => by rw [ar "stack" (by decide) (by decide)], fun a _ p q => ar a p q,
    fun x m p => sc x p (by rintro rfl; revert m; decide), Int.le_of_eq ec, e3⟩

/-- The kernel writes to the stack above its top. -/
theorem Calmly.above {s x} (c : Calmly R s x) {j v : Int} (h : s.scalar "stackTop" ≤ j) :
    Calmly R s { x with array := set x.array "stack" (setAt (x.array "stack") j v) } := by
  have ne : Near x { x with array := set x.array "stack" (setAt (x.array "stack") j v) } :=
    ⟨fun _ m => set_other _ m, fun _ _ _ => rfl⟩
  have num := c.1.inv.numbers
  exact ⟨c.1.paid (soft_near c.1.inv.core c.1.inv.tables ne) ⟨num.fuel, num.epoch, num.cost, num.stack⟩
    (fun k hk => by simp only [set_same, setAt]; rw [if_neg (by omega)]) c.1.cost, c.2⟩

/-- The names of the families of a declaration. -/
def members (s : State) (job : Int) : List Int :=
  (List.range (s.array "declarationTypes" job).toNat).map fun i => s.array "constructorList" (wrap (s.array "declarationStart" job + (i : Nat)))

/-- The first loop of `register_group`. -/
def spreadLoop : Stmt := match dropParts 6 f_register_group.body with
  | .seq l _ => l
  | _ => .skip

/-- The first loop puts the parameters above the top of the stack. -/
theorem spread_loop {n s c ls us vs i} {f : Frame} (w : Inv R s) (fb : f "base" = s.scalar "stackTop") (fi : f "index" = us.length)
    (hp : Holds s (f "prefix") (applied (.const c ls) us)) (few : us.length ≤ 65535) (fn : f "name" = i) (ev : vs = us.reverse) :
    Wp program n spreadLoop f s fun r g x => r = .next ∧ Calmly R s x ∧ Holds x (g "prefix") (.const c ls) ∧ s.scalar "stackTop" + us.length ≤ 2 ^ 28 ∧
      (∀ k (h : k < vs.length), Holds x (x.array "stack" (s.scalar "stackTop" + k)) vs[k]) ∧
      (∀ y ∈ ["name", "base", "count", "job"], g y = f y) := by
  have n4 := w.numbers.stack
  have lv : vs.length = us.length := by simp [ev]
  simp only [spreadLoop, dropParts, f_register_group]
  refine wp_loop (fun g x => ∃ us1 us2, us = us2 ++ us1 ∧ g "index" = us1.length ∧ Holds x (g "prefix") (applied (.const c ls) us1) ∧
      Calmly R s x ∧ (us2 ≠ [] → s.scalar "stackTop" + us.length ≤ 2 ^ 28) ∧ (∀ k (h : k < vs.length), us1.length ≤ k → Holds x (x.array "stack" (s.scalar "stackTop" + k)) vs[k]) ∧
      (∀ y ∈ ["name", "base", "count", "job"], g y = f y))
    ⟨us, [], rfl, fi, hp, .refl w, fun q => absurd rfl q, fun k h l => by omega, fun _ _ => rfl⟩ ?_
  rintro m g x _ ⟨us1, us2, eu, gi, hx, cx, room, val, keep⟩
  have gb : g "base" = s.scalar "stackTop" := by rw [keep _ (by simp)]; exact fb
  have ll : us.length = us2.length + us1.length := by rw [eu]; simp
  simp [binary, truth, gi, gb]
  refine ⟨fun done => ?_, fun more => ?_⟩
  · have : us1 = [] := by cases us1 with
      | nil => rfl
      | cons a l => simp at done
    subst this
    refine ⟨cx, hx, ?_, fun k h => val k h (by simp), keep _ (by simp), by rw [fb], keep _ (by simp), keep _ (by simp)⟩
    by_cases e : us2 = []
    · subst e; simp at ll; simp [ll]; omega
    · exact room e
  · cases us1 with
    | nil => simp at more
    | cons a us1 =>
      have hx' : Holds x (g "prefix") (.app (applied (.const c ls) us1) a) := hx
      obtain ⟨hl, hr⟩ : Holds x (x.array "nodeLeft" (g "prefix")) (applied (.const c ls) us1) ∧
          Holds x (x.array "nodeRight" (g "prefix")) a := by
        cases hx' with
        | app v e q1 q2 => exact ⟨q1, q2⟩
      simp only [List.length_cons] at ll ⊢
      have cap : (program.width "stack").capacity = 268435456 := rfl
      rw [wrap_small (n := (us1.length + 1 : Nat) - 1) (by omega) (by omega)]
      rw [wrap_small (by omega) (by omega)]
      intros
      have ca := cx.above (j := s.scalar "stackTop" + ((us1.length + 1 : Nat) - 1)) (v := x.array "nodeRight" (g "prefix")) (by omega)
      have ne : Near x { x with array := set x.array "stack" (setAt (x.array "stack") (s.scalar "stackTop" + ((us1.length + 1 : Nat) - 1))
          (x.array "nodeRight" (g "prefix"))) } := ⟨fun _ m => set_other _ m, fun _ _ _ => rfl⟩
      have gr := (soft_near cx.1.inv.core cx.1.inv.tables ne).grow
      refine ⟨us1, us2 ++ [a], by simp [eu], by omega, gr.holds hl, ca, fun _ => ?_, fun k h l => ?_, ?_⟩
      · by_cases e : us2 = []
        · subst e; simp at ll; omega
        · exact room e
      · by_cases e : k = us1.length
        · subst e
          have : vs[us1.length] = a := by simp [ev, eu]
          rw [this]
          simp only [set_same, setAt]
          rw [if_pos (by omega)]
          exact gr.holds hr
        · simp only [set_same, setAt]
          rw [if_neg (by omega)]
          exact gr.holds (val k h (by simp; omega))
      · exact ⟨keep _ (by simp), by rw [fb], keep _ (by simp), keep _ (by simp)⟩

theorem Heads.add {y y' Hs m h r} (a : Heads y Hs) (g : Grow y y') (few : Hs.length + 1 ≤ 2 ^ 40) (hr : Holds y' r h) (cl : Closes h)
    (e1 : y'.array "familyHead" = setAt (y.array "familyHead") Hs.length r)
    (e2 : y'.array "familyName" = setAt (y.array "familyName") Hs.length m)
    (e3 : y'.scalar "familyCount" = Hs.length + 1) : Heads y' (Hs ++ [(m, h)]) := by
  refine ⟨by simp [e3], by simpa using few, fun k q => ?_, fun k q => ?_, fun x hx => ?_⟩
  · simp only [List.length_append, List.length_singleton] at q
    rw [e2, setAt]
    by_cases e : k = Hs.length
    · subst e; simp
    · rw [if_neg (by omega), List.getElem_append_left (by omega)]; exact a.name k (by omega)
  · simp only [List.length_append, List.length_singleton] at q
    rw [e1, setAt]
    by_cases e : k = Hs.length
    · subst e; simpa using hr
    · rw [if_neg (by omega), List.getElem_append_left (by omega)]; exact g.holds (a.head k (by omega))
  · rcases List.mem_append.1 hx with q | q
    · exact a.closed x q
    · simp at q; subst q; exact cl

def buildCalls : List String := ["apply_stack", "list_open", "make_node", "note_node"]
def buildArrays : List String := ["nodeBound", "nodeFree", "nodeLeft", "nodeRight", "nodeTag", "permanentTable", "temporaryHead", "temporaryNext"]
def buildScalars : List String := ["nodeCount", "result"]

/-- The text of `make_node` and `apply_stack` shows that they do not write `matchedFamily`. -/
theorem Runs.unmatched {n g vs s} {Q : Int → State → Prop} (hg : g ∈ buildCalls)
    (h : Runs program n g vs s fun r t => t.scalar "matchedFamily" = s.scalar "matchedFamily" → Q r t) : Runs program n g vs s Q :=
  fun r t e => h r t e ((runs_writes (P := program) (gs := buildCalls) (as := buildArrays) (cs := buildScalars) (by decide) n g hg _ _ _ _ e).scalars
    "matchedFamily" (by decide))

/-- The kernel moves the top of the stack. -/
theorem Inv.lifted {s} (w : Inv R s) {b c : Int} (h : 0 ≤ b ∧ b ≤ 2 ^ 28) :
    Went R c s { s with scalar := set s.scalar "stackTop" b } := by
  have num := w.numbers
  have ec : cost { s with scalar := set s.scalar "stackTop" b } = cost s := by simp [cost]
  exact (Went.refl w).paid (soft_near w.core w.tables (near_top s b)) ⟨by simpa using num.fuel, by simpa using num.epoch,
    by rw [ec]; exact num.cost, by simpa using h⟩ (fun _ _ => rfl) (Int.le_of_eq ec)

theorem Heads.calm {Hs s u} (h : Heads s Hs) (w : Calmly R s u) : Heads u Hs := h.went w.1

/-- The real function `register_group`. Each family of the declaration of `c` gets the levels `ls` and the parameters `us` of the term. The
result `matchedFamily` is the place of the family `c`. -/
theorem register_group_step {n v Hs c ls us j} {Q : Int → State → Prop} (w : Inv R v) (hh : Heads v Hs)
    (hp : Holds v j (applied (.const c ls) us)) (cl : Closes (applied (.const c ls) us)) (few : us.length ≤ 65535)
    (pc : v.array "inductiveParameters" c = us.length) (own : c ∈ members v (v.array "constantJob" c))
    (h : ∀ x (k : Nat), Widened R (v.scalar "stackTop") v x →
      Heads x (Hs ++ (members v (v.array "constantJob" c)).map fun m => (m, applied (.const m ls) us)) →
      x.scalar "matchedFamily" = k → (Hs ++ (members v (v.array "constantJob" c)).map fun m => (m, applied (.const m ls) us))[k]? =
        some (c, applied (.const c ls) us) → Q 0 x) :
    Runs program n "register_group" [c, j] v Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_register_group) rfl rfl ?_
    have n4 := w.numbers.stack
    simp [f_register_group]
    intros
    have loop := spread_loop (n := n) (c := c) (ls := ls) (us := us) (i := c) (f := set (set (set (set (set (set (set (set (fun x => 0) "prefix" j) "name" c) "job" (v.array "constantJob" c)) "base" (v.scalar "stackTop")) "count" (v.array "inductiveParameters" c)) "index" (v.array "inductiveParameters" c)) "levels" 0) "member" 0) w (by simp) (by simpa using pc) (by simpa using hp) few (by simp) rfl
    simp only [spreadLoop, dropParts, f_register_group] at loop
    refine loop.mono fun r g x ⟨er, cx, hx, room, val, keep⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have kn : g "name" = c := by rw [keep _ (by simp)]; simp
    have kb : g "base" = v.scalar "stackTop" := by rw [keep _ (by simp)]; simp
    have kc : g "count" = us.length := by rw [keep _ (by simp)]; simp [pc]
    have kj : g "job" = v.array "constantJob" c := by rw [keep _ (by simp)]; simp
    have hl : Lists x (x.array "nodeRight" (g "prefix")) ls := by cases hx with | const _ _ e y => exact y
    simp [binary]
    intros
    rw [kb, kc, wrap_small (by omega) (by omega)]
    have w0 := cx.1.inv.lifted (c := v.scalar "stackTop" + us.length) (b := v.scalar "stackTop" + us.length) (by omega)
    generalize ey : ({ scalar := set x.scalar "stackTop" (v.scalar "stackTop" + us.length), array := x.array } : State) = y0 at w0
    have t0 : y0.scalar "stackTop" = v.scalar "stackTop" + us.length := by subst ey; simp
    have cy : ∀ a ∈ fixedNames, y0.array a = v.array a := fun a m => (w0.arrays a m).trans (cx.1.arrays a m)
    have cs : ∀ a ∈ fixedCounts, y0.scalar a = v.scalar a := fun a m => (w0.scalars a m).trans (cx.1.scalars a m)
    have h0 : Heads y0 Hs := (hh.calm cx).went w0
    generalize ems : members v (v.array "constantJob" c) = ms at h own
    have lm : ms.length = (v.array "declarationTypes" (v.array "constantJob" c)).toNat := by subst ems; simp [members]
    have gm : ∀ k (q : k < ms.length), ms[k] = v.array "constructorList" (wrap (v.array "declarationStart" (v.array "constantJob" c) + (k : Nat))) := by
      intro k q; subst ems; simp [members]
    have fw := hh.few
    refine Wp.mono (wp_loop (fun f y => ∃ k : Nat, k ≤ ms.length ∧ f "index" = k ∧ f "name" = c ∧ f "base" = v.scalar "stackTop" ∧
        f "count" = us.length ∧ f "job" = v.array "constantJob" c ∧ f "levels" = x.array "nodeRight" (g "prefix") ∧
        Widened R (v.scalar "stackTop" + us.length) y0 y ∧
        Heads y (Hs ++ (ms.take k).map fun m => (m, applied (.const m ls) us)) ∧
        (c ∈ ms.take k → ∃ i : Nat, y.scalar "matchedFamily" = i ∧ (Hs ++ (ms.take k).map fun m => (m, applied (.const m ls) us))[i]? =
          some (c, applied (.const c ls) us)))
      (Q := fun r f y => r = .next ∧ f "base" = v.scalar "stackTop" ∧ Widened R (v.scalar "stackTop" + us.length) y0 y ∧
        Heads y (Hs ++ ms.map fun m => (m, applied (.const m ls) us)) ∧
        ∃ i : Nat, y.scalar "matchedFamily" = i ∧ (Hs ++ ms.map fun m => (m, applied (.const m ls) us))[i]? = some (c, applied (.const c ls) us))
      ⟨0, by omega, by simp, by simpa using kn, by simpa using kb, by simpa using kc, by simpa using kj, by simp,
        t0 ▸ Widened.of (.refl w0.inv), by simpa using h0, by simp⟩ ?_) ?_
    rotate_left
    · rintro r f y ⟨er, fb, wd, hs, i, mi, si⟩
      refine ⟨fun _ => ?_, fun q => absurd er q⟩
      have wz := wd.inv.lifted (c := v.scalar "stackTop") (b := v.scalar "stackTop") n4
      rw [fb]
      refine h _ i ⟨wz.inv, (cx.1.grow.trans w0.grow).trans (wd.grow.trans wz.grow), fun j q => ?_, fun a m p q => ?_, fun a m p => ?_, ?_, by simp⟩
        (hs.went wz) (by simpa using mi) si
      · rw [wz.low j q, wd.low j (by omega), w0.low j (by omega), cx.1.low j q]
      · rw [wz.arrays a m, wd.arrays a m p q, cy a m]
      · rw [wz.scalars a m, wd.scalars a m p, cs a m]
      · have := wz.cost; have := wd.cost; have := w0.cost; have := cx.1.cost; omega
    rintro m f y _ ⟨k, le, fi, fn, fb, fc, fj, fl, wd, hs, mt⟩
    have c1 : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → y.array a = v.array a := fun a m p q => (wd.arrays a m p q).trans (cy a m)
    simp [binary, truth, fi, fj]
    rw [c1 "declarationTypes" (by decide) (by decide) (by decide)]
    intro _ _
    refine ⟨fun done => ?_, fun more => ?_⟩
    · obtain rfl : k = ms.length := by omega
      rw [List.take_length] at hs mt
      exact ⟨fb, wd, hs, mt own⟩
    have lk : k < ms.length := by omega
    intros
    rw [c1 "constructorList" (by decide) (by decide) (by decide), c1 "declarationStart" (by decide) (by decide) (by decide), ← gm k lk]
    have ty := wd.top
    have lv : us.reverse.length = us.length := List.length_reverse
    have gy := w0.grow.trans wd.grow
    refine Runs.unmatched (by decide) (cell_step wd.inv (.const (by rw [fl]; exact gy.lists hl)) fun u cu hu mu => ?_)
    rw [fb, fc, ← lv]
    refine Runs.unmatched (by decide) (apply_stack_step cu.1.inv hu (fun i q => ?_) (by omega) (by rw [cu.2]; omega) fun p cp hp mp => ?_)
    · rw [cu.1.low _ (by omega), wd.low _ (by omega), w0.low _ (by omega)]
      exact (gy.trans cu.1.grow).holds (val i q)
    rw [List.reverse_reverse] at hp
    have hq := (hs.calm cu).calm cp
    simp only [List.map_take] at hq mt
    have lt : (Hs ++ (ms.map fun m => (m, applied (.const m ls) us)).take k).length = Hs.length + k := by simp; omega
    have fcp := hq.count
    rw [lt] at fcp
    have tk : (ms.map fun m => (m, applied (.const m ls) us)).take (k + 1) =
        (ms.map fun m => (m, applied (.const m ls) us)).take k ++ [(ms[k], applied (.const ms[k] ls) us)] := by
      rw [List.take_succ_eq_append_getElem (by simpa using lk), List.getElem_map]
    have clo : Closes (applied (.const ms[k] ls) us) := closes_applied.2 ⟨rfl, (closes_applied.1 cl).2⟩
    have wp : Widened R (v.scalar "stackTop" + us.length) y0 p := by
      have a := wd.trans (.of cu) (by omega)
      exact a.trans (.of cp) (by rw [cu.2]; omega)
    have cf : (program.width "familyHead").capacity = 16777216 := rfl
    have fin : ∀ sc : String → Int, (∀ x, x ≠ "familyCount" → x ≠ "matchedFamily" → sc x = p.scalar x) → sc "familyCount" = Hs.length + k + 1 →
        p.scalar "familyCount" < (program.width "familyHead").capacity → ∀ ar : String → Int → Int,
        ar = set (set p.array "familyHead" (setAt (p.array "familyHead") (p.scalar "familyCount") (p.scalar "result"))) "familyName"
          (setAt (p.array "familyName") (p.scalar "familyCount") ms[k]) →
        Widened R (v.scalar "stackTop" + us.length) y0 ⟨sc, ar⟩ ∧
          Heads ⟨sc, ar⟩ (Hs ++ (ms.map fun m => (m, applied (.const m ls) us)).take (k + 1)) := by
      intro sc e1 e2 cap ar ea
      have a : Widened R (v.scalar "stackTop" + us.length) p ⟨sc, ar⟩ :=
        widen cp.1.inv (fun a m q => by subst ea; simp [set_other _ m, set_other _ q]) e1
      refine ⟨wp.trans a (Int.le_refl _), ?_⟩
      rw [tk, ← List.append_assoc]
      refine hq.add a.grow (by rw [lt]; omega) (a.grow.holds hp) clo ?_ ?_ ?_
      · subst ea; rw [lt]; simp [fcp]
      · subst ea; rw [lt]; simp [fcp]
      · rw [lt]; simpa using e2
    have wk : p.scalar "familyCount" < (program.width "familyHead").capacity → wrap ((k : Int) + 1) = (k + 1 : Nat) := by
      intro q; rw [wrap_small (by omega) (by omega)]; rfl
    have wf : p.scalar "familyCount" < (program.width "familyHead").capacity → wrap (p.scalar "familyCount" + 1) = Hs.length + k + 1 := by
      intro q; rw [wrap_small (by omega) (by omega), fcp]; simp
    simp only [lv] at *
    simp
    refine ⟨fun same => ?_, fun other => ?_⟩
    · intro _ cap _ _ _ _ _ _
      obtain ⟨f1, f2⟩ := fin (set (set p.scalar "matchedFamily" (p.scalar "familyCount")) "familyCount" (wrap (p.scalar "familyCount" + 1)))
        (fun x a b => by simp [set_other _ a, set_other _ b]) (by simp [wf cap]) cap _ rfl
      refine ⟨k + 1, by omega, wk cap, fn, fl, f1, f2, fun _ => ⟨Hs.length + k, by simpa using fcp, ?_⟩⟩
      rw [List.getElem?_append_right (by omega)]
      simp [lk, same, fn]
    · intro _ cap _ _ _ _ _ _
      obtain ⟨f1, f2⟩ := fin (set p.scalar "familyCount" (wrap (p.scalar "familyCount" + 1)))
        (fun x a _ => by simp [set_other _ a]) (by simp [wf cap]) cap _ rfl
      refine ⟨k + 1, by omega, wk cap, fn, fl, f1, f2, fun mem => ?_⟩
      rw [List.take_succ_eq_append_getElem lk] at mem
      have mem : c ∈ ms.take k := by
        rcases List.mem_append.1 mem with q | q
        · exact q
        · simp at q; exact absurd (q ▸ fn.symm) other
      obtain ⟨i, mi, si⟩ := mt mem
      refine ⟨i, ?_, ?_⟩
      · rw [mp, mu]; exact mi
      · rw [tk, ← List.append_assoc, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 si).1; exact this)]
        exact si
end Lanoda.Shell
