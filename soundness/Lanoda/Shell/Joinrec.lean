import Lanoda.Shell.Restart
/-! `check_recursors`: all recursors of a group. -/
namespace Lanoda.Shell
open Kernel
variable {R0 R R3 : Setting} {T : Typing R} {T3 : Typing R3} {ok : Nat → Term → Prop}

/-- The universe of the motives: a new universe parameter when the family eliminates into each universe, and `Prop` in the other case. -/
def eliminationOf (large : Int) (ns : List Nat) : Level := if large = 1 then .param (ns.headD 0) else .zero

/-- The state after the kernel makes the universe parameter of the motives active. -/
def activated (s : State) (large names : Int) : State :=
  if large = 1 then { s with array := set s.array "activeLevel" (setAt (s.array "activeLevel") (s.array "pairFirst" names) (s.scalar "currentDeclaration")) } else s

/-- The names of the universe parameters are correct for the kind of elimination. -/
def NamesFit (s : State) (large names : Int) : Prop :=
  if large = 1 then names ≠ 0 ∧ s.array "pairSecond" names = s.scalar "familyUniverses" ∧
    s.array "activeLevel" (s.array "pairFirst" names) ≠ s.scalar "currentDeclaration" else names = s.scalar "familyUniverses"

/-- One part of the function `check_recursors`. -/
theorem wp_at {k n a f s} {Q : Flow → Frame → State → Prop}
    (e : dropParts k f_check_recursors.body = .seq a (dropParts (k + 1) f_check_recursors.body))
    (h : Wp program n a f s fun r g x => r = .next ∧ Wp program n (dropParts (k + 1) f_check_recursors.body) g x Q) :
    Wp program n (dropParts k f_check_recursors.body) f s Q := by
  rw [e, wp_seq]
  exact h.mono fun r g x ⟨e, w⟩ => ⟨fun _ => w, fun q => absurd e q⟩

/-- The choice of the universe of the motives. -/
def choicePart : Stmt := firstPart (dropParts 9 f_check_recursors.body)

theorem choice_part {n base z0 s Ps ns names} {large : Int} {f : Frame} (o : Opened R0 base z0 0 Ps s) (nm : Names s names ns)
    (enter : NamesFit s large names → Inv R (activated s large names) ∧ Defines R (activated s large names))
    (fl : f "large" = large) (fn : f "names" = names) :
    Wp program n choicePart f s fun r g x => r = .next ∧ g = f ∧ NamesFit s large names ∧ Since s x ∧ Defines R x ∧ cost x ≤ cost s ∧
      Den x (x.scalar "eliminationLevel") (eliminationOf large ns) ∧ ∃ z, Opened R base z 0 Ps x := by
  have w := o.went.inv
  simp [choicePart, firstPart, dropParts, f_check_recursors, binary, truth, fl, fn]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    intro n0 _ _ ps _ _ _ _ na
    intros
    have fit : NamesFit s 1 names := by simpa [NamesFit] using ⟨n0, ps, na⟩
    obtain ⟨w1, d1⟩ := enter fit
    obtain ⟨k, ks, rfl, pp, fk, _⟩ := nm.some n0
    obtain ⟨_, _, g1⟩ := stores_keep (t := activated s 1 names) w.core w.tables
      (fun a q => by simp only [activated, if_true]; exact set_other _ (by rintro rfl; revert q; decide)) fun x _ => by simp [activated]
    have s1 : Since s (activated s 1 names) := ⟨g1, fun a q => by
      simp only [activated, if_true]; exact set_other _ (by rintro rfl; revert q; decide), fun x _ _ => by simp [activated]⟩
    have o1 := o.restart w1 g1 (by simp [activated]) (by simp [activated])
    have c1 : cost (activated s 1 names) = cost s := by simp [cost, activated]
    simp only [activated, if_true] at w1 d1 s1 o1 c1
    rw [fk] at w1 d1 s1 o1 c1 ⊢
    refine level_step w1 fun u cu du => ?_
    have o2 := o1.later cu.1 (Int.le_refl _) cu.2
    obtain ⟨a1, a2, a3, a4⟩ := o2.assign (d1.went cu.1) (u.scalar "result") (x := "eliminationLevel") (by decide)
    refine ⟨fit, s1.trans (cu.1.since.trans a1), a2, by rw [a3, ← c1]; exact cu.1.cost, ?_, _, a4⟩
    simpa [eliminationOf] using a1.grow.level _ _ du
  · intro ef
    have fit : NamesFit s large names := by simp only [NamesFit, if_neg e]; exact ef
    obtain ⟨w1, d1⟩ := enter fit
    simp only [activated, if_neg e] at w1 d1
    obtain ⟨a1, a2, a3, a4⟩ := (o.restart w1 (.refl s) rfl rfl).assign d1 1 (x := "eliminationLevel") (by decide)
    refine ⟨fit, a1, a2, Int.le_of_eq a3, ?_, _, a4⟩
    simp only [eliminationOf, if_neg e]
    exact a1.grow.level _ _ (.zero w.core.levels.zero)

/-- The state after the loop for the motives. The loop starts at `z1`, and `z2` is the start of the later loops. -/
structure MotivesMade (R : Setting) (s z1 z2 : State) (base : Int) (Hs : List (Int × Term)) (l : Level) (Ps Ms : List Term) : Prop where
  first : Since s z1
  second : Since z1 z2
  made : Motives R z1 Hs l Ps Ms
  all : Ms.length = Hs.length
  motives : z2.scalar "motiveBase" = base + Ps.length
  minors : z2.scalar "minorBase" = base + (Ps ++ Ms).length
  few : (Ps ++ Ms).length ≤ 65535
  defines : Defines R z2
  cheap : cost z2 ≤ 2 ^ 61

/-- When the flag `singleton` is 1, the group has one family. This family is a proposition with one constructor, and the constructor has no fields. -/
def SingletonFit (z : State) (Hs : List (Int × Term)) (l0 : Level) (singleton : Int) : Prop :=
  singleton = 1 → l0.Equiv .zero ∧ ∃ h, Hs = [h] ∧ z.array "inductiveConstructorCount" h.1 = 1 ∧
    z.array "constructorFields" (z.array "constructorList" (z.array "inductiveConstructorStart" h.1)) = 0

/-- The choice of the flag `singleton`. -/
def flagPart : Stmt := firstPart (dropParts 18 f_check_recursors.body)

theorem flag_part (P : Comparing R) {n base z x Ts Hs l0} {f : Frame} (o : Opened R base z 0 Ts x) (hh : Heads x Hs)
    (dl : Den x (x.scalar "familyLevel") l0) (f1 : f "owner" = x.array "familyName" 0) (f2 : f "singleton" = 0) (f3 : f "proposition" = 0) :
    Wp program n flagPart f x fun r g y => r = .next ∧ (∀ y, y ≠ "singleton" → y ≠ "proposition" → g y = f y) ∧ Calmly R x y ∧
      SingletonFit x Hs l0 (g "singleton") := by
  have w := o.went.inv
  have num := w.numbers
  have c0 := num.cost
  have e0 := num.epoch
  have none : SingletonFit x Hs l0 0 := fun q => absurd q (by decide)
  have cc := hh.count
  simp [flagPart, firstPart, dropParts, f_check_recursors, binary, truth, f1, f2, f3]
  refine ⟨fun _ => ⟨.refl w, none⟩, fun one _ _ => ⟨fun ec => ?_, fun _ => ⟨.refl w, none⟩⟩⟩
  have len : Hs.length = 1 := by omega
  obtain ⟨h, rfl⟩ := List.length_eq_one_iff.1 len
  have nm : x.array "familyName" 0 = h.1 := by simpa using hh.name 0 (by simp)
  have cu : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
  refine equal_levels_spec w.core.levels w.zeroed (P.cached w.good) dl (den_zero w.core.levels) num.fuel (by omega) fun r y cy q => ?_
  have wy : Calmly R x y := ⟨w.compared P cy, cy.scalars _ (by decide)⟩
  have ay := cy.arrays
  rw [nm, ay "inductiveConstructorStart" (by decide), ay "constructorList" (by decide), ay "constructorFields" (by decide)]
  refine ⟨fun e => ?_, fun _ => ⟨wy, fun q => absurd q (by decide)⟩⟩
  intros
  refine ⟨fun z => ⟨fun k q1 q2 => by rw [set_other _ q1, set_other _ q2], wy, fun _ => ⟨q e, h, rfl, by rw [← nm]; exact ec, z⟩⟩,
    fun _ => ⟨fun k _ q2 => set_other _ q2, wy, fun q => absurd q (by decide)⟩⟩

/-- The state when the kernel starts with the rules. The recursors are visible in `z3`. -/
structure TypesMade (T : Typing R) (s z1 z2 z3 : State) (base : Int) (Hs : List (Int × Term)) (l l0 : Level) (Ps Ms Ns : List Term) (names singleton : Int) :
    Prop where
  motives : MotivesMade R s z1 z2 base Hs l Ps Ms
  third : Since z2 z3
  stage : z3.scalar "currentStage" = 3
  cheap : cost z3 ≤ 2 ^ 61
  minors : Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns
  few : (Ps ++ Ms ++ Ns).length ≤ 65535
  flag : SingletonFit z2 Hs l0 singleton
  types : TypesDone T z2 (Ps ++ Ms ++ Ns) Hs Ps.length names singleton Ns.length Hs.length

/-- The first part of `check_recursors`: all steps before the recursors are visible. The rest of the function gets each fact in `rest`. -/
theorem check_recursors_front {n base z0 s Ps Hs ns r names l0} {large : Int} {Q : Int → State → Prop}
    (K : Limits R ok) (E : Families R) (P : Comparing R) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m)
    (o : Opened R0 base z0 0 Ps s) (e0 : s.array "recursorName" 0 = r) (en : s.array "constantLevels" r = names) (nm : Names s names ns)
    (pb : s.scalar "parameterBase" = base) (room : cost s + 2 ^ 58 ≤ 2 ^ 61) (few : Ps.length ≤ 65535) (hh : Heads s Hs) (sh : Shaped Hs)
    (dl : Den s (s.scalar "familyLevel") l0)
    (enter : NamesFit s large names → Inv R (activated s large names) ∧ Defines R (activated s large names))
    (families : ∀ z, Since s z → ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite ok z Ps.length h.1 ls us ns t count)
    (makers : ∀ z1 z2 Ms, MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms → (∀ m, ReopenSpec T ok base z2 Hs m) ∧
      ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T ok z2 Hs (Ps ++ Ms).length h ls us ks number count)
    (types : NamesFit s large names → ∀ z1 z2 Ms Ns, MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms → Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns →
      ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
        RecursorSite T ok z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt)
    (rest : ∀ n z1 z2 Ms Ns singleton v (g : Frame), NamesFit s large names → MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms →
      Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → (Ps ++ Ms ++ Ns).length ≤ 65535 → SingletonFit z2 Hs l0 singleton →
      TypesDone T z2 (Ps ++ Ms ++ Ns) Hs Ps.length names singleton Ns.length Hs.length → Opened R base z2 0 (Ps ++ Ms ++ Ns) v →
      Lists v (g "levels") (ns.map .param) → cost v + 2 ^ 56 ≤ 2 ^ 61 → Wp program n (dropParts 21 f_check_recursors.body) g v fun r _ u => Ends Q r u) :
    Runs program n "check_recursors" [large] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_recursors) rfl rfl ?_
    refine Wp.mono (Q := fun r _ u => Ends Q r u) ?_ fun r f u e => by cases r <;> exact e
    refine wp_at (k := 0) rfl ?_
    simp [e0]
    intros
    refine wp_at (k := 1) rfl ?_
    simp [en]
    intros
    iterate 7 (refine wp_at rfl ?_; simp)
    refine wp_at (k := 9) (a := choicePart) rfl ((choice_part (names := names) (large := large) o nm enter (by simp) (by simp)).mono ?_)
    rintro _ _ a ⟨rfl, rfl, fit, sa, da, ca, la, za, oa⟩
    refine ⟨rfl, ?_⟩
    have os := o.went.inv.core
    have na : Names a names ns := nm.grow sa.grow
    refine wp_at (k := 10) rfl ?_
    simp
    refine parameter_levels_step oa.went.inv na fun b cb hb => ?_
    have ob := oa.later cb.1 (Int.le_refl _) cb.2
    obtain ⟨p1, p2, p3, p4⟩ := ob.assign (da.went cb.1) (b.scalar "stackTop") (x := "motiveBase") (by decide)
    have s1 := (sa.trans cb.1.since).trans p1
    refine wp_at (k := 11) rfl ?_
    simp
    refine wp_at (k := 12) rfl ?_
    simp
    have cb1 := cb.1.cost
    have z1 := lavish_cost { b with scalar := set b.scalar "motiveBase" (b.scalar "stackTop") }
    refine wp_at (k := 13) (a := motivesLoop) rfl ((motives_loop (l := eliminationOf large ns) K hf p4 p2.lavish ?_ ?_ ?_ few (hh.since s1.lavish) ?_ (by simp)
      (families _ s1.lavish)).mono ?_)
    · rw [lavish_other (by decide)]
      exact (s1.scalars _ (by decide) (by decide)).trans pb
    · omega
    · omega
    · rw [lavish_other (by decide)]
      exact (lavish_up _).level _ _ (by
        simpa [cb.1.scalars "eliminationLevel" (by decide)] using p1.grow.level _ _ (cb.1.grow.level _ _ la))
    rintro _ g x ⟨rfl, keep, Ms, lm, ox, gx, cx, fx, mo⟩
    refine ⟨rfl, ?_⟩
    have g1 : g "names" = names := by rw [keep _ (by decide)]; simp
    have g2 : g "levels" = b.scalar "result" := by rw [keep _ (by decide)]; simp
    have g3 : g "singleton" = 0 := by rw [keep _ (by decide)]; simp
    have g4 : g "proposition" = 0 := by rw [keep _ (by decide)]; simp
    have dx := p2.lavish.went ox.went
    obtain ⟨q1, q2, q3, q4⟩ := ox.assign dx (x.scalar "stackTop") (x := "minorBase") (by decide)
    have z2 := lavish_cost { x with scalar := set x.scalar "minorBase" (x.scalar "stackTop") }
    have s2 := (ox.went.since.trans q1).lavish
    have sb := s1.lavish.trans s2
    have len : Hs.length ≤ 65535 := by simp only [List.length_append] at fx; omega
    have tb := ob.top
    have tx := ox.top
    have pl : Ps.length + Hs.length ≤ (Ps ++ Ms).length := by simp [lm]
    have mm : MotivesMade R s _ _ base Hs (eliminationOf large ns) Ps Ms := ⟨s1.lavish, s2, mo, lm, by
      rw [lavish_other (by decide)]
      show set x.scalar "minorBase" (x.scalar "stackTop") "motiveBase" = _
      rw [set_other _ (show "motiveBase" ≠ "minorBase" by decide), ox.went.scalars _ (by decide), lavish_other (by decide)]
      simpa using tb, by
      rw [lavish_other (by decide)]; simpa using tx, fx, q2.lavish, by omega⟩
    obtain ⟨rs, gs⟩ := makers _ _ Ms mm
    have pb2 := (sb.scalars "parameterBase" (by decide) (by decide)).trans pb
    refine wp_at (k := 14) rfl ?_
    simp
    refine wp_at (k := 15) rfl ?_
    simp
    refine wp_at (k := 16) (a := minorsLoop) rfl ((minors_loop (P := Ps.length) rs q4 pb2 (by omega) (by omega) fx (hh.since sb) sh mm.motives pl gs
      (by simp)).mono ?_)
    rintro _ g' y ⟨rfl, keep', Ns, oy, gy, cy, fy, mi⟩
    refine ⟨rfl, ?_⟩
    have ty := oy.top
    have fy' := fy
    simp only [List.length_append, Int.natCast_add] at ty fy' tx
    have my : y.scalar "minorBase" = base + (Ps ++ Ms).length := by rw [oy.went.scalars _ (by decide)]; exact mm.minors
    simp only [List.length_append, Int.natCast_add] at my
    have rg := oy.context.range
    have mn : wrap (y.scalar "stackTop" - y.scalar "minorBase") = Ns.length := by
      rw [wrap_small (by omega) (by omega)]; omega
    refine wp_at (k := 17) rfl ?_
    simp [binary, mn]
    intros
    have sy := sb.trans oy.went.since
    refine wp_at (k := 18) (a := flagPart) rfl ((flag_part (l0 := l0) P oy (hh.since sy)
      (by rw [sy.scalars _ (by decide) (by decide)]; exact sy.grow.level _ _ dl) (by simp)
      (by simp [keep' "singleton" (by decide) (by decide) (by decide), g3]) (by simp [keep' "proposition" (by decide) (by decide) (by decide), g4])).mono ?_)
    rintro _ g2' u ⟨rfl, keep2, cu, sf⟩
    refine ⟨rfl, ?_⟩
    have ou := oy.later cu.1 (Int.le_refl _) cu.2
    have cu1 := cu.1.cost
    refine wp_at (k := 19) rfl ?_
    simp
    refine wp_at (k := 20) (a := typesLoop) rfl ((types_loop (P := Ps.length) (names := names) (singleton := g2' "singleton") (minors := Ns.length) K E hf hs he ou
      (q2.lavish) pb2 (by omega) (by omega) fy (hh.since sb) mm.motives (by simp [lm]) (types fit _ _ Ms Ns mm mi) (by simp)
      (by simp [keep2 "names" (by decide) (by decide), keep' "names" (by decide) (by decide) (by decide), g1]) (by simp)
      (by simp [keep2 "minors" (by decide) (by decide)])).mono ?_)
    rintro _ g3' v ⟨rfl, keep3, ov, gv, cv, td⟩
    refine ⟨rfl, ?_⟩
    refine rest n _ _ Ms Ns _ v g3' fit mm mi fy ?_ td ov ?_ (by omega)
    · intro e
      obtain ⟨a1, h', a2, a3, a4⟩ := sf e
      rw [oy.went.arrays _ (by decide)] at a3
      rw [oy.went.arrays "constructorFields" (by decide), oy.went.arrays "constructorList" (by decide), oy.went.arrays "inductiveConstructorStart" (by decide)] at a4
      exact ⟨a1, h', a2, a3, a4⟩
    · have g6 : g3' "levels" = b.scalar "result" := by
        rw [keep3 _ (by decide) (by decide)]
        simp [keep2 "levels" (by decide) (by decide), keep' "levels" (by decide) (by decide) (by decide), g2]
      rw [g6]
      exact (((((p1.grow.trans gx).trans q1.grow).trans gy).trans cu.1.grow).trans gv).lists hb

/-- The real function `check_recursors`. The settings `R0`, `R` and `R3` are for the state before the function, for the state with the active
universe parameter, and for the state in which the recursors are visible. -/
theorem check_recursors_step {A : Nat → Term → Term → Prop} {n base z0 s Ps Hs ns r names l0} {large : Int} {number : Nat → Nat} {Q : Int → State → Prop}
    (K : Limits R ok) (E : Families R) (P : Comparing R) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m)
    (C3 : RulePairs T3 A) (he3 : ∀ m, EqualSpec T3 m) (hi3 : ∀ m, InferSpec T3 m)
    (o : Opened R0 base z0 0 Ps s) (e0 : s.array "recursorName" 0 = r) (en : s.array "constantLevels" r = names) (nm : Names s names ns)
    (pb : s.scalar "parameterBase" = base) (room : cost s + 2 ^ 58 ≤ 2 ^ 61) (few : Ps.length ≤ 65535) (hh : Heads s Hs) (sh : Shaped Hs)
    (dl : Den s (s.scalar "familyLevel") l0) (total : before number Hs.length ≤ 65535)
    (enter : NamesFit s large names → Inv R (activated s large names) ∧ Defines R (activated s large names))
    (families : ∀ z, Since s z → ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite ok z Ps.length h.1 ls us ns t count)
    (makers : ∀ z1 z2 Ms, MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms → (∀ m, ReopenSpec T ok base z2 Hs m) ∧
      ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T ok z2 Hs (Ps ++ Ms).length h ls us ks number count)
    (types : NamesFit s large names → ∀ z1 z2 Ms Ns, MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms → Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns →
      ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
        RecursorSite T ok z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt)
    (visible : NamesFit s large names → ∀ z1 z2 Ms Ns singleton x, MotivesMade R s z1 z2 base Hs (eliminationOf large ns) Ps Ms →
      Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → TypesDone T z2 (Ps ++ Ms ++ Ns) Hs Ps.length names singleton Ns.length Hs.length →
      Opened R base z2 0 (Ps ++ Ms ++ Ns) x →
      Inv R3 { x with scalar := set x.scalar "currentStage" 3 } ∧ Defines R3 { x with scalar := set x.scalar "currentStage" 3 })
    (rules : NamesFit s large names → ∀ z1 z2 z3 Ms Ns singleton, TypesMade T s z1 z2 z3 base Hs (eliminationOf large ns) l0 Ps Ms Ns names singleton → Defines R3 z3 →
      (∀ m, ReopenSpec T3 ok base z3 Hs m) ∧ ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us rs ks,
        RulesSite T3 ok A z3 (Ps ++ Ms ++ Ns) Hs h (z3.array "recursorName" j) ls (ns.map .param) us rs ks (number j) ((Ps ++ Ms).length + before number j))
    (h : ∀ z1 z2 z3 Ms Ns singleton v, NamesFit s large names → TypesMade T s z1 z2 z3 base Hs (eliminationOf large ns) l0 Ps Ms Ns names singleton →
      Opened R3 base z3 0 (Ps ++ Ms ++ Ns) v → RulesDone T3 z3 (Ps ++ Ms ++ Ns) Hs (Ps ++ Ms).length number (ns.map .param) Hs.length → Q 0 v) :
    Runs program n "check_recursors" [large] s Q := by
  refine check_recursors_front (T := T) K E P hf hs he o e0 en nm pb room few hh sh dl enter families makers types
    fun n z1 z2 Ms Ns singleton v g fit mm mi fy sf td ov hb paid => ?_
  have sb := mm.first.trans mm.second
  have pb2 := (sb.scalars "parameterBase" (by decide) (by decide)).trans pb
  have len : Hs.length ≤ 65535 := by have := mm.all; simp only [List.length_append] at fy; omega
  obtain ⟨w3, d3⟩ := visible fit _ _ Ms Ns _ v mm mi td ov
  obtain ⟨_, _, g5⟩ := stores_keep (t := { v with scalar := set v.scalar "currentStage" 3 }) ov.went.inv.core ov.went.inv.tables (fun _ _ => rfl)
    fun y q => set_other _ (by rintro rfl; revert q; decide)
  have o3 := ov.restart w3 g5 rfl (by simp)
  have z3 := lavish_cost { v with scalar := set v.scalar "currentStage" 3 }
  have ec : cost { v with scalar := set v.scalar "currentStage" 3 } = cost v := by simp [cost]
  have s3 : Since _ (lavish { v with scalar := set v.scalar "currentStage" 3 }) := (ov.went.since.trans (.assign g5 (by decide))).lavish
  have tm : TypesMade T s _ _ (lavish { v with scalar := set v.scalar "currentStage" 3 }) base Hs (eliminationOf large ns) l0 Ps Ms Ns names singleton :=
    ⟨mm, s3, by rw [lavish_other (by decide)]; simp, by omega, mi, fy, sf, td⟩
  obtain ⟨r3, l3⟩ := rules fit _ _ _ Ms Ns _ tm d3.lavish
  refine wp_at (k := 21) rfl ?_
  simp
  refine wp_at (k := 22) rfl ?_
  simp
  refine wp_at (k := 23) (a := rulesLoop) rfl ((rules_loop (P := (Ps ++ Ms).length) (lv := g "levels") (rls := ns.map .param) (number := number)
    r3 C3 he3 hi3 d3.lavish o3 ((s3.scalars "parameterBase" (by decide) (by decide)).trans pb2) (by omega) (by omega) fy (hh.since (sb.trans s3)) sh ?_ ?_
    total len l3 (by simp) (by simp) (by simp)).mono ?_)
  · rw [lavish_other (by decide)]
    have := (ov.went.scalars "minorBase" (by decide)).trans mm.minors
    simpa using this
  · exact g5.lists hb
  rintro _ g4' e ⟨rfl, oe, ge, rd⟩
  refine ⟨rfl, ?_⟩
  simp only [dropParts, f_check_recursors, wp_ret]
  exact h _ _ _ Ms Ns _ e fit tm oe rd
end Lanoda.Shell
