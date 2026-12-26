import Lanoda.Shell.Minor
/-! `check_rule`: the rule of a recursor for one constructor. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The recursive calls `cs` for the first `j` fields, with the last one first. A field that is not recursive gets no call. -/
inductive Calls (T : Typing R) (z : State) (Hs : List (Int × Term)) (ls : List Level) (Ts Fs : List Term) : Nat → List Term → Prop
  | nil : Calls T z Hs ls Ts Fs 0 []
  | absent {j cs D} : Calls T z Hs ls Ts Fs j cs → Fs[j]? = some D → Absent R (Current z) (Ts ++ Fs).length D → Calls T z Hs ls Ts Fs (j + 1) cs
  | recursive {j cs D Is m k ws} : Calls T z Hs ls Ts Fs j cs → Fs[j]? = some D → Positive R (Current z) (Ts ++ Fs).length D Is m →
      Target T z m Hs k ws →
      Calls T z Hs ls Ts Fs (j + 1) (recursiveCall (Ts ++ Fs).length (.free (Ts.length + j) D) Is ws Ts (z.array "recursorName" k) ls :: cs)

/-- The loop of `check_rule`. -/
def callsLoop : Stmt := match dropParts 10 f_check_rule.body with
  | .seq l _ => l
  | _ => .skip

theorem calls_loop {n base z s Ts Fs Hs lv ls t} {f : Frame} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 (Ts ++ Fs) s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 37 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : (Ts ++ Fs).length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (hl : Lists s lv ls)
    (fit : ∀ D ∈ Fs, Fitting T ok z Hs (Ts ++ Fs).length D) (fb : f "base" = base + Ts.length) (fc : f "fields" = Fs.length) (fi : f "index" = 0)
    (fs : f "shared" = Ts.length) (fl : f "levels" = lv) (hv : Holds s (f "value") t) :
    Wp program n callsLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → y ≠ "value" → g y = f y) ∧ ∃ cs, Opened R base z 0 (Ts ++ Fs) x ∧
      Grow s x ∧ cost x ≤ cost s + 2 ^ 20 * Fs.length ∧ Holds x (g "value") (applied t cs) ∧ Calls T z Hs ls Ts Fs Fs.length cs := by
  simp only [callsLoop, dropParts, f_check_rule]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → y ≠ "value" → g y = f y) ∧ ∃ (j : Nat) (cs : List Term), g "index" = j ∧ j ≤ Fs.length ∧
      Opened R base z 0 (Ts ++ Fs) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 20 * j ∧ Holds x (g "value") (applied t cs) ∧ Calls T z Hs ls Ts Fs j cs)
    ⟨fun _ _ _ => rfl, 0, [], by simpa using fi, by omega, o, .refl s, by simp, by simpa [applied] using hv, .nil⟩ ?_
  rintro p g x _ ⟨keep, j, cs, gi, le, ox, gx, cx, hx, pr⟩
  have gb : g "base" = base + Ts.length := by rw [keep _ (by decide) (by decide)]; exact fb
  have gc : g "fields" = Fs.length := by rw [keep _ (by decide) (by decide)]; exact fc
  have gs : g "shared" = Ts.length := by rw [keep _ (by decide) (by decide)]; exact fs
  have gl : g "levels" = lv := by rw [keep _ (by decide) (by decide)]; exact fl
  have rg := ox.context.range
  have few' := few
  simp only [List.length_append] at rg few'
  simp [binary, truth, gi, gb, gc, gs, gl]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : j = Fs.length := by omega
    exact ⟨by simpa using keep, ox, gx, by simpa using cx, cs, hx, pr⟩
  have lj : j < Fs.length := e
  have hf := ox.context.entry (Ts.length + j) (by simp; omega)
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at hf
  obtain ⟨cD, fD⟩ := fit Fs[j] (List.getElem_mem lj)
  obtain ⟨oD, sD⟩ := fD (Ts ++ Fs).length (Nat.le_refl _)
  rw [wrap_small (n := base + Ts.length + j) (by omega) (by omega), show base + (Ts.length : Int) + j = base + (Ts.length + j : Nat) by omega,
    wrap_small (n := (j : Int) + 1) (by omega) (by omega)]
  intros
  refine recursive_value_step F ox pb (by omega) zn few hh sh (by simp) (gx.lists hl) hf cD oD sD ?_ ?_
  · intro v ab ov gv cv
    exact ⟨fun q => absurd q (by decide), fun _ => ⟨fun y q1 q2 => by rw [set_other _ q1]; exact keep y q1 q2, j + 1, by omega, by omega, ov, gx.trans gv,
      by omega, cs, gv.holds hx, pr.absent (List.getElem?_eq_getElem lj) ab⟩⟩
  · intro v Is m k ws po tg ov gv cv hr
    rw [List.take_left] at hr
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    refine cell_step ov.went.inv (.app (gv.holds hx) hr) fun y cy hy => ?_
    have yc := cy.1.cost
    exact ⟨fun y q1 q2 => by rw [set_other _ q1, set_other _ q2]; exact keep y q1 q2, j + 1, by omega, by omega, ov.later cy.1 (Int.le_refl _) cy.2,
      (gx.trans gv).trans cy.1.grow, by omega, recursiveCall (Ts ++ Fs).length (.free (Ts.length + j) Fs[j]) Is ws Ts (z.array "recursorName" k) ls :: cs, hy, pr.recursive (List.getElem?_eq_getElem lj) po tg⟩

/-- The value of a rule: a function of the context `Ts` and the fields `Fs`. The minor premise is the variable `q` with the type `M`. -/
def ruleValue (Ts Fs cs : List Term) (q : Nat) (M : Term) : Term :=
  telescope 5 0 0 (Ts ++ Fs) ((applied (applied (.free q M) (locals Ts.length Fs)) cs).abs 0 (Ts ++ Fs).length)

/-- The real function `check_rule`. The rule in the file has the value `rv`. -/
theorem check_rule_step {A : Nat → Term → Term → Prop} {n base z s Ts Hs c ls us ns t k lv rls rule rv M} {fam minor P : Nat} {Q : Int → State → Prop}
    (F : ∀ m, ReopenSpec T ok base z Hs m) (C : RulePairs T A) (he : ∀ m, EqualSpec T m) (hi : ∀ m, InferSpec T m) (dz : Defines R z)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 38 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (mb : z.scalar "minorBase" + minor = base + P) (hM : Ts[P]? = some M)
    (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535) (en : Entry s "constantType" k ns t) (hl : Lists s lv rls)
    (hr : Holds s (s.array "ruleValue" rule) rv) (cr : Closes rv) (rr : T.ready 1 rv) (fb : functions rv ≤ 2 ^ 32)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
      ∀ Fs m, Binders Ts.length m0 Fs m → ∀ D ∈ Fs, Fitting T ok z Hs (Ts ++ Fs).length D)
    (built : ∀ a m0 Fs m cs, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders Ts.length m0 Fs m →
      Calls T z Hs rls Ts Fs Fs.length cs → Closes (ruleValue Ts Fs cs P M) ∧ T.ready 1 (ruleValue Ts Fs cs P M) ∧
        ∀ X Y, T.typed 1 rv X → T.typed 1 (ruleValue Ts Fs cs P M) Y → A Ts.length (ruleValue Ts Fs cs P M) rv)
    (h : ∀ v a m0 Fs m cs, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders Ts.length m0 Fs m → (∀ D b, m ≠ .pi D b) →
      Calls T z Hs rls Ts Fs Fs.length cs → Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 37 →
      s.array "ruleConstructor" rule = k → s.array "ruleFields" rule = Fs.length → Fs.length ≤ 2 ^ 28 →
      (ruleValue Ts Fs cs P M = rv ∨ (∃ X Y, T.typed 1 rv X ∧ T.typed 1 (ruleValue Ts Fs cs P M) Y) ∧ Agreed T Ts.length (ruleValue Ts Fs cs P M) rv) → Q 0 v) :
    Runs program n "check_rule" [rule, k, fam, minor, lv] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_rule) rfl rfl ?_
    obtain ⟨lp, rfl⟩ := List.getElem?_eq_some_iff.1 hM
    have ot := o.top
    have rg := o.context.range
    simp [f_check_rule, binary, truth]
    refine open_fields_step (fam := fam) o pb (by omega) zn few (hh.went o.went) hk pc fu en (fun a m0 lk st => (ready a m0 lk st).1)
      fun u a m0 Fs m ou gu cu fw lk' st bi np hm cm => ?_
    have ut := ou.top
    have fw' := fw
    simp only [List.length_append] at ut fw'
    have hMo : Holds u (u.array "stack" (base + P)) (.free P Ts[P]) := by
      have := ou.context.entry P (by simp; omega)
      rwa [List.getElem_append_left lp, Nat.zero_add] at this
    rw [wrap_small (n := u.scalar "stackTop" - s.scalar "stackTop") (by omega) (by omega), show u.scalar "stackTop" - s.scalar "stackTop" = Fs.length by omega,
      ou.went.scalars "minorBase" (by decide), wrap_small (n := z.scalar "minorBase" + minor) (by omega) (by omega), mb]
    intros
    refine apply_locals ou hMo ot fun v ov cv hv => ?_
    have loop := fun (f : Frame) fb fc fi fs fl held => calls_loop (n := n) (f := f) (lv := lv) (ls := rls) (t := applied (.free P (Ts[P]'lp)) (locals Ts.length Fs)) F ov pb (by have := cv.1.cost; omega) zn fw hh sh ((gu.trans cv.1.grow).lists hl)
      ((ready a m0 lk' st).2 Fs m bi) fb fc fi fs fl held
    simp only [callsLoop, dropParts, f_check_rule] at loop
    have ps : s.scalar "parameterBase" = base := by rw [o.went.scalars _ (by decide)]; exact pb
    refine (loop _ (by simpa using ot) (by simp) (by simp) (by simp [ps]; rw [wrap_small (by omega) (by omega)]; omega) (by simp) (by simpa using hv)).mono
      fun r g x ⟨er, keep, cs, ox, gx, cx, hx, ca⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have g1 : g "rule" = rule := by rw [keep _ (by decide) (by decide)]; simp
    have g2 : g "name" = k := by rw [keep _ (by decide) (by decide)]; simp
    have g4 : g "base" = s.scalar "stackTop" := by rw [keep _ (by decide) (by decide)]; simp
    have g5 : g "fields" = Fs.length := by rw [keep _ (by decide) (by decide)]; simp
    have g6 : g "shared" = Ts.length := by rw [keep _ (by decide) (by decide)]; simp [ps]; rw [wrap_small (by omega) (by omega)]; omega
    obtain ⟨cb, rb, pa⟩ := built a m0 Fs m cs lk' st bi ca
    rw [g1, g2, g4, g5, g6]
    have vc := cv.1.cost
    have xt := ox.top
    simp only [List.length_append] at xt
    have old : ∀ {w Us}, Opened R base z 0 Us w → w.array "constantType" = s.array "constantType" := fun ow =>
      (ow.went.arrays _ (by decide)).trans (o.went.arrays _ (by decide)).symm
    rw [ox.went.scalars "parameterBase" (by decide), pb, wrap_small (by omega) (by omega), show (Ts.length : Int) + Fs.length = (Ts ++ Fs).length by simp]
    refine close_step (Ps := []) (by simpa using ox) (.inl rfl) hx (by simp) (by simp; omega) zn fun y oy gy cy hy => ?_
    simp only [List.length_append, Int.natCast_add] at cy
    have oy' : Opened R base z 0 (Ts ++ Fs) y := by simpa using oy
    have hy' : Holds y (y.scalar "result") (ruleValue Ts Fs cs P Ts[P]) := hy
    have back := oy'.restore ot
    have wr := (soft_near oy'.went.inv.core oy'.went.inv.tables (near_top y (s.scalar "stackTop"))).grow
    have ec : cost { y with scalar := set y.scalar "stackTop" (s.scalar "stackTop") } = cost y := by simp [cost]
    have g7 := ((((gu.trans cv.1.grow).trans gx).trans gy).trans wr)
    have same : ∀ {w Us}, Opened R base z 0 Us w → ∀ a ∈ fixedNames, w.array a = s.array a := fun ow a q =>
      (ow.went.arrays a q).trans (o.went.arrays a q).symm
    have wy := wr.holds hy'
    simp only [show y.array "ruleConstructor" = s.array "ruleConstructor" from same oy' _ (by decide),
      show y.array "ruleFields" = s.array "ruleFields" from same oy' _ (by decide), show y.array "ruleValue" = s.array "ruleValue" from same oy' _ (by decide)]
    intro _ _ rc _ _ rf _ _
    refine ⟨fun _ _ _ => ?_, fun e => ?_⟩
    · refine hi n back.went.inv (dz.went back.went) (g7.holds hr) cr rr fun q X wq tq _ tX _ => ?_
      have oq := back.later wq (Int.le_refl _) tq
      refine hi n oq.went.inv (dz.went oq.went) (wq.grow.holds wy) cb rb fun w Y ww tw _ tY _ => ?_
      have ow := oq.later ww (Int.le_refl _) tw
      have g8 := (g7.trans wq.grow).trans ww.grow
      have c1 := wq.cost
      have c2 := ww.cost
      rw [ec] at c1
      rw [same ow "ruleValue" (by decide)]
      intros
      refine same_rule_step C he dz pb zn ow ((wq.grow.trans ww.grow).holds wy) (g8.holds hr) cb cr (pa X Y tX tY) (by omega)
        (fun _ q => absurd q (by decide)) fun x ox' gx' cx' ag => fun _ => ?_
      exact h x a m0 Fs m cs lk' st bi np ca ox' (g8.trans gx') (by omega) rc rf (by omega) (.inr ⟨⟨X, Y, tX, tY⟩, ag⟩)
    · refine h _ a m0 Fs m cs lk' st bi np ca back g7 (by rw [ec]; omega) rc rf (by omega) (.inl ?_)
      rw [← e] at wy
      exact wy.unique (g7.holds hr)
end Lanoda.Shell
