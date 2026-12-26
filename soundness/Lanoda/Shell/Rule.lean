import Lanoda.Shell.Motive
/-! `same_rule`: the comparison of a recursor rule with the rule that the kernel builds. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R}

/-- The number of functions that `same_rule` can open in a term. The domain of a function does not count, because `equal` compares it. -/
def functions : Term → Nat
  | .lam _ b => functions b + 1
  | .app f a | .pi f a => functions f + functions a
  | .letE t v b => functions t + functions v + functions b
  | .proj _ _ e => functions e
  | _ => 0

theorem functions_fill (n : Nat) (D : Term) : ∀ (t : Term) (k : Nat), functions (t.fill [.free n D] k) = functions t := by
  intro t
  induction t with
  | var i =>
    intro k
    simp only [Term.fill]
    repeat' split
    · rfl
    · rename_i h
      cases q : i - k with
      | zero => simp [functions]
      | succ m => simp [functions]
  | _ => intro k; simp_all [Term.fill, functions]

/-- Two rules agree. The domains of the functions are equal terms, and the other parts have the same form. -/
inductive Agreed (T : Typing R) : Nat → Term → Term → Prop
  | same {L a} : Agreed T L a a
  | app {L f g a b} : Agreed T L f g → Agreed T L a b → Agreed T L (.app f a) (.app g b)
  | lam {L D E b c} : T.same D E → Agreed T (L + 1) (b.fill [.free L D] 0) (c.fill [.free L D] 0) → Agreed T L (.lam D b) (.lam E c)

/-- The conditions for the terms that `same_rule` compares. One context gives each pair of domains a type. -/
structure RulePairs (T : Typing R) (P : Nat → Term → Term → Prop) : Prop where
  function : ∀ {L f g a b}, P L (.app f a) (.app g b) → P L f g
  argument : ∀ {L f g a b}, P L (.app f a) (.app g b) → P L a b
  domain : ∀ {L D E b c}, P L (.lam D b) (.lam E c) → T.both D E
  body : ∀ {L D E b c}, P L (.lam D b) (.lam E c) → T.same D E → P (L + 1) (b.fill [.free L D] 0) (c.fill [.free L D] 0)

/-- The real function `same_rule`. The second term limits the number of steps, because the function goes through both terms together. -/
theorem same_rule_step {P : Nat → Term → Term → Prop} (C : RulePairs T P) (he : ∀ m, EqualSpec T m) {base z} (dz : Defines R z)
    (pb : z.scalar "parameterBase" = base) (zn : cost z ≤ 2 ^ 61) :
    ∀ {n s i j a b Ts} {Q : Int → State → Prop}, Opened R base z 0 Ts s → Holds s i a → Holds s j b → Closes a → Closes b →
      P Ts.length a b → cost s + 2 * functions b ≤ cost z → (∀ v, Q 1 v) →
      (∀ v, Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 * functions b → Agreed T Ts.length a b → Q 0 v) →
      Runs program n "same_rule" [i, j] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i j a b Ts Q o ha hb ca cb p paid no yes
    refine runs_succ (k := f_same_rule) rfl rfl ?_
    simp [f_same_rule, binary, truth]
    intros
    refine ⟨fun e => ?_, fun _ => ?_⟩
    · subst e
      obtain rfl := ha.unique hb
      exact yes s o (.refl s) (by omega) .same
    intros
    refine ⟨fun tag => ⟨fun four => ?_, fun _ => ⟨fun five => ?_, fun _ => no _⟩⟩, fun _ => no _⟩
    · obtain ⟨f, x, rfl, hf, hx⟩ := ha.app_of four
      obtain ⟨g, y, rfl, hg, hy⟩ := hb.app_of (tag.symm.trans four)
      simp only [Closes, Term.bound] at ca cb
      simp only [functions, Int.natCast_add] at paid yes
      intros
      refine ih o hf hg (by simp only [Closes]; omega) (by simp only [Closes]; omega) (C.function p) (by omega)
        (fun v => ⟨fun q => absurd q (by decide), fun _ => no v⟩) fun v ov gv cv mv => ⟨fun _ => ?_, fun q => absurd rfl q⟩
      intros
      rw [gv.right ha.live, gv.right hb.live]
      exact ih ov (gv.holds hx) (gv.holds hy) (by simp only [Closes]; omega) (by simp only [Closes]; omega) (C.argument p) (by omega)
        (fun w => ⟨fun q => absurd q (by decide), fun _ => no w⟩) fun w ow gw cw mw =>
          ⟨fun _ => yes w ow (gv.trans gw) (by omega) (.app mv mw), fun q => absurd rfl q⟩
    · obtain ⟨D, x, rfl, hD, hx⟩ := ha.lam_of five
      obtain ⟨E, y, rfl, hE, hy⟩ := hb.lam_of (tag.symm.trans five)
      simp only [Closes, Term.bound] at ca cb
      simp only [functions, Int.natCast_add] at paid yes
      intros
      refine he n o.went.inv (dz.went o.went) hD hE (by simp only [Closes]; omega) (by simp only [Closes]; omega) (C.domain p)
        fun r1 v wv tv ev => ⟨fun r0 => ?_, fun _ => no v⟩
      have ov := o.later wv (Int.le_refl _) tv
      have vc := wv.cost
      intros
      rw [wv.grow.left ha.live]
      refine push_local_step ov (by rw [ov.went.scalars _ (by decide), pb]) (wv.grow.holds hD) fun u ou gu cu fu => ?_
      have g1 := wv.grow.trans gu
      have un := ou.went.inv.numbers.stack
      have ut := ou.top
      have rg := ou.context.range
      simp only [List.length_append, List.length_singleton] at ut
      intros
      rw [wrap_small (by omega) (by omega)]
      refine last_step ou (by omega) zn (by rw [g1.right ha.live]; exact g1.holds hx) fun w ow gw cw hw => ?_
      have g2 := g1.trans gw
      have wt := ow.top
      simp only [List.length_append, List.length_singleton] at wt
      intros
      rw [wrap_small (by omega) (by omega)]
      refine last_step ow (by omega) zn (by rw [g2.right hb.live]; exact g2.holds hy) fun q oq gq cq hq => ?_
      rw [Nat.zero_add] at hw hq
      have closed : ∀ e : Term, e.bound ≤ 1 → Closes (e.fill [.free Ts.length D] 0) := fun e l =>
        Nat.le_zero.1 (fill_bound (by simp [Term.bound]) e 0 (by simp; omega))
      refine ih oq (gq.holds hw) hq (closed x (by omega)) (closed y (by omega)) (by simpa using C.body p (ev r0))
        (by rw [functions_fill]; omega) (fun v => ⟨fun q => absurd q (by decide), fun _ => no v⟩) fun l ol gl cl ml => ⟨fun _ => ?_, fun q => absurd rfl q⟩
      rw [functions_fill] at cl
      have lt := ol.top
      simp only [List.length_append, List.length_singleton] at lt
      intros
      rw [wrap_small (by omega) (by omega)]
      have back := ol.restore (b := l.scalar "stackTop" - 1) (by omega)
      have cr : cost { l with scalar := set l.scalar "stackTop" (l.scalar "stackTop" - 1) } = cost l := by simp [cost]
      have wr := (soft_near ol.went.inv.core ol.went.inv.tables (near_top l (l.scalar "stackTop" - 1))).grow
      exact yes _ back (((g2.trans gq).trans gl).trans wr) (by rw [cr]; omega) (.lam (ev r0) (by simpa using ml))
end Lanoda.Shell
