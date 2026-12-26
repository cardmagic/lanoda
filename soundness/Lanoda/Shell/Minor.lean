import Lanoda.Shell.Hypothesis
/-! `push_minor`: the minor premise of a constructor. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The induction hypotheses `Hy` for the first `j` fields. The fields `Fs` come after the context `Ts`. A field that is not recursive gets
no hypothesis. -/
inductive Premises (T : Typing R) (z : State) (Hs : List (Int × Term)) (P : Nat) (Ts Fs : List Term) : Nat → List Term → Prop
  | nil : Premises T z Hs P Ts Fs 0 []
  | absent {j Hy D} : Premises T z Hs P Ts Fs j Hy → Fs[j]? = some D → Absent R (Current z) (Ts ++ Fs ++ Hy).length D →
      Premises T z Hs P Ts Fs (j + 1) Hy
  | recursive {j Hy D Is m k ws M} : Premises T z Hs P Ts Fs j Hy → Fs[j]? = some D → Positive R (Current z) (Ts ++ Fs ++ Hy).length D Is m →
      Target T z m Hs k ws → Ts[P + k]? = some M →
      Premises T z Hs P Ts Fs (j + 1) (Hy ++ [hypothesisType (Ts ++ Fs ++ Hy).length (.free (Ts.length + j) D) Is ws (.free (P + k) M)])

/-- The conditions for a field in each context that has the variables of the fields. -/
def Fitting (T : Typing R) (ok : Nat → Term → Prop) (z : State) (Hs : List (Int × Term)) (L : Nat) (D : Term) : Prop :=
  Closes D ∧ ∀ N, L ≤ N → ok N D ∧ ∀ Is m, Positive R (Current z) N D Is m → Sound T z m Hs

/-- The loop of `push_minor`. -/
def premisesLoop : Stmt := match dropParts 8 f_push_minor.body with
  | .seq l _ => l
  | _ => .skip

theorem premises_loop {n base z s Ts Fs Hs} {P : Nat} {f : Frame} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 (Ts ++ Fs) s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 37 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : (Ts ++ Fs).length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "motiveBase" = base + P) (room : P + Hs.length ≤ Ts.length)
    (fit : ∀ D ∈ Fs, Fitting T ok z Hs (Ts ++ Fs).length D) (fb : f "base" = base + Ts.length) (fc : f "fields" = Fs.length) (fi : f "index" = 0) :
    Wp program n premisesLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → g y = f y) ∧ ∃ Hy, Opened R base z 0 (Ts ++ Fs ++ Hy) x ∧
      Grow s x ∧ cost x ≤ cost s + 2 ^ 20 * Fs.length ∧ (Ts ++ Fs ++ Hy).length ≤ 65535 ∧ Premises T z Hs P Ts Fs Fs.length Hy := by
  simp only [premisesLoop, dropParts, f_push_minor]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → g y = f y) ∧ ∃ (j : Nat) (Hy : List Term), g "index" = j ∧ j ≤ Fs.length ∧
      Opened R base z 0 (Ts ++ Fs ++ Hy) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 20 * j ∧ (Ts ++ Fs ++ Hy).length ≤ 65535 ∧ Premises T z Hs P Ts Fs j Hy)
    ⟨fun _ _ => rfl, 0, [], by simpa using fi, by omega, by simpa using o, .refl s, by simp, by simpa using few, .nil⟩ ?_
  rintro p g x _ ⟨keep, j, Hy, gi, le, ox, gx, cx, fx, pr⟩
  have gb : g "base" = base + Ts.length := by rw [keep _ (by decide)]; exact fb
  have gc : g "fields" = Fs.length := by rw [keep _ (by decide)]; exact fc
  have rg := ox.context.range
  have few' := few
  have fx' := fx
  simp only [List.length_append] at rg few' fx'
  simp [binary, truth, gi, gb, gc]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : j = Fs.length := by omega
    exact ⟨by simpa using keep, Hy, by simpa using ox, gx, by simpa using cx, by omega, pr⟩
  have lj : j < Fs.length := e
  have hx := ox.context.entry (Ts.length + j) (by simp; omega)
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at hx
  simp only [Nat.add_sub_cancel_left, Nat.zero_add] at hx
  obtain ⟨cD, fD⟩ := fit Fs[j] (List.getElem_mem lj)
  obtain ⟨oD, sD⟩ := fD (Ts ++ Fs ++ Hy).length (by simp)
  rw [wrap_small (n := base + Ts.length + j) (by omega) (by omega), show base + (Ts.length : Int) + j = base + (Ts.length + j : Nat) by omega,
    wrap_small (n := (j : Int) + 1) (by omega) (by omega)]
  intros
  refine push_hypothesis_step (P := P) F ox pb (by omega) zn fx hh sh mb (by simp; omega) hx cD oD sD ?_ ?_
  · intro v ab ov gv cv
    refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, j + 1, by omega, by omega, Hy, by simpa using ov, gx.trans gv, by omega, by omega,
      pr.absent (List.getElem?_eq_getElem lj) ab⟩
  · intro v Is m k ws M po tg hM ov gv cv fv
    rw [List.getElem?_append_left (by have := tg.place; simp; omega), List.getElem?_append_left (by have := tg.place; omega)] at hM
    simp only [List.length_append, List.length_singleton] at fv
    exact ⟨fun y q => by rw [set_other _ q]; exact keep y q, j + 1, by omega, by omega, _, by simpa using ov, gx.trans gv, by omega, by simp; omega,
      pr.recursive (List.getElem?_eq_getElem lj) po tg hM⟩

/-- `apply_stack` applies a term to variables from the middle of the stack. -/
theorem apply_middle {n base z s Ps Is Js i t} {b : Int} {Q : Int → State → Prop} (o : Opened R base z 0 (Ps ++ Is ++ Js) s) (hd : Holds s i t)
    (eb : b = base + Ps.length)
    (h : ∀ v, Opened R base z 0 (Ps ++ Is ++ Js) v → Calmly R s v → Holds v (v.scalar "result") (applied t (locals Ps.length Is)) → Q 0 v) :
    Runs program n "apply_stack" [i, b, Is.length] s Q := by
  have rg := o.context.range
  have tp := o.top
  simp only [List.length_append] at rg tp
  have go := apply_stack_step (n := n) (b := b) (vs := Is.mapIdx fun k t => .free (Ps.length + k) t) (Q := Q) o.went.inv hd (fun q lq => by
      simp only [List.length_mapIdx] at lq
      have := o.context.entry (Ps.length + q) (by simp; omega)
      rw [List.getElem_append_left (by simp; omega)] at this
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at this
      rw [show base + ((Ps.length + q : Nat) : Int) = b + q by omega] at this
      simpa using this) (by omega) (by simp; omega) fun u cu hu =>
    h u (o.later cu.1 (Int.le_refl _) cu.2) cu hu
  simpa using go

/-- The type of a minor premise: a function of the fields `Fs` and the hypotheses `Hy`. Its result is the motive applied to the indices `ws`
and to the constructor `k` with the parameters `us` and the fields. -/
def minorType (L : Nat) (Fs Hy ws us : List Term) (motive : Term) (k : Int) (ls : List Level) : Term :=
  telescope 6 L 0 (Fs ++ Hy) ((Term.app (applied motive ws) (applied (made k ls us us.length) (locals L Fs))).abs L (Fs ++ Hy).length)

/-- The real function `push_minor`. -/
theorem push_minor_step {n base z s Ts Hs c ls us ns t k M} {fam count P : Nat} {Q : Int → State → Prop} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 38 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "motiveBase" = base + P) (room : P + Hs.length ≤ Ts.length)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (hM : Ts[P + fam]? = some M)
    (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535) (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535)
    (en : Entry s "constantType" k ns t)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
      ∀ Fs m, Binders Ts.length m0 Fs m → ∀ D ∈ Fs, Fitting T ok z Hs (Ts ++ Fs).length D)
    (h : ∀ v a m0 Fs m Hy p ws, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders Ts.length m0 Fs m → (∀ D b, m ≠ .pi D b) →
      Premises T z Hs P Ts Fs Fs.length Hy → applied p ws = m → ws.length = count →
      Opened R base z 0 (Ts ++ [minorType Ts.length Fs Hy ws us (.free (P + fam) M) k ls]) v → Grow s v → cost v ≤ cost s + 2 ^ 37 →
      (Ts ++ [minorType Ts.length Fs Hy ws us (.free (P + fam) M) k ls]).length ≤ 65535 → Q 0 v) :
    Runs program n "push_minor" [k, fam] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push_minor) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨lp, rfl⟩ := List.getElem?_eq_some_iff.1 hM
    have ot := o.top
    have rg := o.context.range
    simp [f_push_minor, binary, truth]
    refine open_fields_step (fam := fam) o pb (by omega) zn few (hh.went o.went) hk pc fu en (fun a m0 lk st => (ready a m0 lk st).1)
      fun u a m0 Fs m ou gu cu fw lk' st bi np hm cm => ?_
    have ut := ou.top
    have fw' := fw
    simp only [List.length_append] at ut fw'
    rw [wrap_small (n := u.scalar "stackTop" - s.scalar "stackTop") (by omega) (by omega), show u.scalar "stackTop" - s.scalar "stackTop" = Fs.length by omega]
    have loop := fun (f : Frame) fb fc fi => premises_loop (n := n) (f := f) (P := P) F ou pb (by omega) zn fw hh sh mb room ((ready a m0 lk' st).2 Fs m bi) fb fc fi
    simp only [premisesLoop, dropParts, f_push_minor] at loop
    refine (loop _ (by simpa using ot) (by simp) (by simp)).mono fun r g x ⟨er, keep, Hy, ox, gx, cx, fx, pr⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have g1 : g "type" = u.scalar "result" := by rw [keep _ (by decide)]; simp
    have g2 : g "family" = fam := by rw [keep _ (by decide)]; simp
    have g3 : g "name" = k := by rw [keep _ (by decide)]; simp
    have g4 : g "base" = s.scalar "stackTop" := by rw [keep _ (by decide)]; simp
    have g5 : g "fields" = Fs.length := by rw [keep _ (by decide)]; simp
    have hx := gx.holds hm
    have names : ∀ {w Us}, Opened R base z 0 Us w → w.array "familyName" fam = c := fun ow => by
      have := hh.name fam lk
      rw [ek] at this
      rw [ow.went.arrays _ (by decide)]; exact this
    have old : ∀ {w Us}, Opened R base z 0 Us w → ∀ a ∈ fixedNames, w.array a = s.array a := fun ow a q =>
      (ow.went.arrays a q).trans (o.went.arrays a q).symm
    rw [g1, g2, g3, g4, g5, names ox, old ox "inductiveIndices" (by decide), ic]
    intros
    refine family_prefix_spec ox.went.inv.core.levels hx (by omega) (fun e => absurd e (by decide)) fun j p ws lw wh _ => fun _ => ?_
    have cr := (Calmly.refl ox.went.inv).result j
    have oy := ox.later cr.1 (Int.le_refl _) cr.2
    rw [names oy, old oy "inductiveParameters" (by decide), pc]
    intros
    have head : ∀ {w Us}, Opened R base z 0 Us w → Holds w (w.array "familyHead" fam) (applied (.const c ls) us) := fun ow => by
      have := (hh.went ow.went).head fam lk
      rwa [ek] at this
    refine apply_type_parameters_spec oy.went.inv (head oy) (by omega) fun q cq _ hq => ?_
    have oq := oy.later cq.1 (Int.le_refl _) cq.2
    refine apply_middle oq hq ot fun v ov cv hv => ?_
    have g6 := (cr.1.grow.trans cq.1.grow).trans cv.1.grow
    have vt := ov.top
    have rv := ov.context.range
    simp only [List.length_append] at vt rv
    have hMo : Holds v (v.array "stack" (base + (P + fam : Nat))) (.free (P + fam) Ts[P + fam]) := by
      have := ov.context.entry (P + fam) (by simp; omega)
      rwa [List.getElem_append_left (by simp; omega), List.getElem_append_left lp, Nat.zero_add] at this
    rw [names ov, old ov "inductiveIndices" (by decide), ic, ov.went.scalars "motiveBase" (by decide), mb,
      wrap_small (n := base + P + fam) (by omega) (by omega), show base + (P : Int) + fam = base + (P + fam : Nat) by omega, ← lw]
    intros
    refine apply_indices_step ov.went.inv hMo (m := p) (us := ws) (by rw [wh]; exact g6.holds hx) (by omega) fun w cw hw => ?_
    have ow := ov.later cw.1 (Int.le_refl _) cw.2
    refine cell_step ow.went.inv (.app hw (cw.1.grow.holds hv)) fun y cy hy => ?_
    have oy' := ow.later cy.1 (Int.le_refl _) cy.2
    have yt := oy'.top
    have a0 := cr.1.cost
    have a1 := cq.1.cost
    have a2 := cv.1.cost
    have a3 := cw.1.cost
    have a4 := cy.1.cost
    simp only [List.length_append] at yt fx
    rw [wrap_small (by omega) (by omega), show y.scalar "stackTop" - s.scalar "stackTop" = (Fs ++ Hy).length by simp; omega]
    rw [List.append_assoc] at oy'
    refine close_step oy' (.inr rfl) hy ot (by simp; omega) zn fun b ob gb' cb hb => ?_
    have back := ob.restore ot
    have wr := (soft_near ob.went.inv.core ob.went.inv.tables (near_top b (s.scalar "stackTop"))).grow
    have ec : cost { b with scalar := set b.scalar "stackTop" (s.scalar "stackTop") } = cost b := by simp [cost]
    simp only [List.length_append] at cb
    refine push_local_step back (by rw [back.went.scalars _ (by decide), pb]) (wr.holds hb) fun l ol gl cl fl => ?_
    exact h l a m0 Fs m Hy p ws lk' st bi np pr wh lw ol
      (((((gu.trans gx).trans g6).trans cw.1.grow).trans cy.1.grow).trans gb' |>.trans (wr.trans gl)) (by rw [cl, ec]; omega) fl
end Lanoda.Shell
