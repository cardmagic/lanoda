import Lanoda.Shell.Checkrule
/-! `check_recursor_rules`: the rules of a recursor for all constructors of its family. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The conditions for the rule at `rule` for the constructor `k`. Its minor premise is the variable `P` of the context `Ts`. -/
structure RuleSite (T : Typing R) (ok : Nat → Term → Prop) (A : Nat → Term → Term → Prop) (z : State) (Ts : List Term) (Hs : List (Int × Term))
    (ls rls : List Level) (us : List Term) (rule k : Int) (P : Nat) (ns : List Nat) (t rv M : Term) : Prop where
  minor : Ts[P]? = some M
  entry : Entry z "constantType" k ns t
  value : Holds z (z.array "ruleValue" rule) rv
  closed : Closes rv
  ready : T.ready 1 rv
  small : functions rv ≤ 2 ^ 32
  fields : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
    ∀ Fs m, Binders Ts.length m0 Fs m → ∀ D ∈ Fs, Fitting T ok z Hs (Ts ++ Fs).length D
  built : ∀ a m0 Fs m cs, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders Ts.length m0 Fs m →
    Calls T z Hs rls Ts Fs Fs.length cs → Closes (ruleValue Ts Fs cs P M) ∧ T.ready 1 (ruleValue Ts Fs cs P M) ∧
      ∀ X Y, T.typed 1 rv X → T.typed 1 (ruleValue Ts Fs cs P M) Y → A Ts.length (ruleValue Ts Fs cs P M) rv

/-- The rule at `rule` for the constructor `k` agrees with the rule that the kernel builds. -/
structure RuleGood (T : Typing R) (z : State) (Ts : List Term) (Hs : List (Int × Term)) (ls rls : List Level) (us : List Term) (rule k : Int)
    (P : Nat) (ns : List Nat) (t rv M a m0 : Term) (Fs : List Term) (m : Term) (cs : List Term) : Prop where
  minor : Ts[P]? = some M
  entry : Entry z "constantType" k ns t
  value : Holds z (z.array "ruleValue" rule) rv
  like : Like a (t.instLevels (assign ns ls))
  strip : Strip a us.reverse m0
  binders : Binders Ts.length m0 Fs m
  result : ∀ D b, m ≠ .pi D b
  calls : Calls T z Hs rls Ts Fs Fs.length cs
  maker : z.array "ruleConstructor" rule = k
  count : z.array "ruleFields" rule = Fs.length
  few : Fs.length ≤ 2 ^ 28
  agrees : ruleValue Ts Fs cs P M = rv ∨
    (∃ X Y, T.typed 1 rv X ∧ T.typed 1 (ruleValue Ts Fs cs P M) Y) ∧ Agreed T Ts.length (ruleValue Ts Fs cs P M) rv

/-- The real function `check_recursor_rules`. The minor premises of the family are the variables from `P` of the context. -/
theorem check_recursor_rules_step {A : Nat → Term → Term → Prop} {n base z s Ts Hs c ls us lv rls r} {fam count first P : Nat} {rs ks : Int}
    {Q : Int → State → Prop}
    (F : ∀ m, ReopenSpec T ok base z Hs m) (C : RulePairs T A) (he : ∀ m, EqualSpec T m) (hi : ∀ m, InferSpec T m) (dz : Defines R z)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 37 * count + 2 ^ 38 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (hk : Hs[fam]? = some (c, applied (.const c ls) us))
    (mb : z.scalar "minorBase" + first = base + P) (pc : z.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (hl : Lists s lv rls) (er : z.array "recursorName" fam = r) (cc : z.array "inductiveConstructorCount" c = count) (small : count ≤ 65535)
    (ers : z.array "recursorRuleStart" r = rs) (eks : z.array "inductiveConstructorStart" c = ks) (l1 : 0 ≤ rs ∧ rs ≤ 2 ^ 40)
    (l2 : 0 ≤ ks ∧ ks ≤ 2 ^ 40) (l3 : first ≤ 2 ^ 40)
    (site : ∀ i : Nat, i < count → ∃ ns t rv M, RuleSite T ok A z Ts Hs ls rls us (rs + i) (z.array "constructorList" (ks + i)) (P + i) ns t rv M)
    (h : ∀ v, Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 37 * count →
      (∀ i : Nat, i < count → ∃ ns t rv M a m0 Fs m cs,
        RuleGood T z Ts Hs ls rls us (rs + i) (z.array "constructorList" (ks + i)) (P + i) ns t rv M a m0 Fs m cs) → Q 0 v) :
    Runs program n "check_recursor_rules" [fam, lv, first] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_recursor_rules) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have e1 := hh.name fam lk
    rw [ek] at e1
    simp only at e1
    have old : ∀ {w}, Opened R base z 0 Ts w → ∀ a ∈ fixedNames, w.array a = z.array a := fun ow a q => ow.went.arrays a q
    simp [f_check_recursor_rules, binary, truth, old o "recursorName" (by decide), old o "familyName" (by decide), er, e1,
      old o "inductiveConstructorCount" (by decide), cc]
    intros
    refine wp_loop (fun g x => (∀ y ∈ ["name", "owner", "count", "family", "levels", "firstMinor"], g y =
        (match y with | "name" => r | "owner" => c | "count" => (count : Int) | "family" => fam | "levels" => lv | _ => first)) ∧
        ∃ j : Nat, g "index" = j ∧ j ≤ count ∧ Opened R base z 0 Ts x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 37 * j ∧
          ∀ i : Nat, i < j → ∃ ns t rv M a m0 Fs m cs,
            RuleGood T z Ts Hs ls rls us (rs + i) (z.array "constructorList" (ks + i)) (P + i) ns t rv M a m0 Fs m cs)
      ⟨by simp, 0, by simp, by omega, o, .refl s, by simp, fun i q => absurd q (by omega)⟩ ?_
    rintro p g x _ ⟨keep, j, gi, le, ox, gx, cx, all⟩
    simp at keep
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := keep
    simp [binary, truth, gi, k1, k2, k3, k4, k5, k6]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain rfl : j = count := by omega
      exact h x ox gx cx all
    have lj : j < count := by omega
    rw [old ox "inductiveConstructorStart" (by decide), old ox "recursorRuleStart" (by decide), old ox "constructorList" (by decide), ers, eks,
      wrap_small (n := ks + j) (by omega) (by omega), wrap_small (n := rs + j) (by omega) (by omega), wrap_small (n := (first : Int) + j) (by omega) (by omega),
      wrap_small (n := (j : Int) + 1) (by omega) (by omega), show (first : Int) + j = (first + j : Nat) by omega]
    intros
    obtain ⟨ns, t, rv, M, st⟩ := site j lj
    refine check_rule_step (P := P + j) F C he hi dz ox pb (by omega) zn few hh sh hk (by omega) st.minor
      (by rw [old ox _ (by decide)]; exact pc) fu (st.entry.grow ox.went.grow (old ox _ (by decide)) (old ox _ (by decide))) (gx.lists hl)
      (by rw [old ox _ (by decide)]; exact ox.went.grow.holds st.value) st.closed st.ready st.small st.fields st.built
      fun v a m0 Fs m cs lk' sp bi np ca ov gv cv mk ct fw ag => ?_
    refine ⟨j + 1, by omega, by omega, ov, gx.trans gv, by omega, fun i li => ?_⟩
    by_cases q : i = j
    · subst q
      rw [old ox _ (by decide)] at mk ct
      exact ⟨ns, t, rv, M, a, m0, Fs, m, cs, st.minor, st.entry, st.value, lk', sp, bi, np, ca, mk, ct, fw, ag⟩
    · exact all i (by omega)
end Lanoda.Shell
