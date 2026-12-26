import Lanoda.Shell.Link
import Lanoda.Shell.Same
/-! `is_proposition` and `proof_equal`, when the functions that they call are correct. -/
namespace Lanoda.Shell
open Kernel

theorem tests_not {n t f s Q} : Tests program n (.not t) f s Q ↔
    Tests program n t f s fun c u => Q (!c) u := by
  simp only [Tests, test, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro h c u e; exact h _ _ ⟨(c, u), e, rfl, rfl⟩
  · rintro h c u ⟨⟨c', u'⟩, e, rfl, rfl⟩; exact h _ _ e

/-- A comparison of universe levels keeps the terms. -/
theorem Compared.kept {s t} (b : Compared s t) (hs : Core s) (ht : Tables s) :
    Core t ∧ Tables t ∧ Grow s t := by
  have sc : ∀ x, x ∉ levelScalars → t.scalar x = s.scalar x := b.scalars
  have ar := b.arrays
  have n1 : t.scalar "nodeCount" = s.scalar "nodeCount" := sc _ (by decide)
  have n2 : t.scalar "pairCount" = s.scalar "pairCount" := sc _ (by decide)
  have g : Grow s t := by
    refine ⟨b.keep, Int.le_of_eq n1.symm, Int.le_of_eq n2.symm, fun a ha i _ => ?_,
      fun a ha i _ => ?_, (Unmoved.apart ar sc).both⟩
    all_goals
      refine congrFun (ar a ?_) i
      revert a; decide
  have lv : ∀ i, Live t i → Live s i := fun i x => by rwa [Live, n1] at x
  have pr : ∀ i, Paired t i → Paired s i := fun i x => by rwa [Paired, n2] at x
  refine ⟨⟨b.store, by rw [n1]; exact hs.nodeCount, by rw [n2]; exact hs.pairCount,
    fun i x => ?_, by rw [n1, ar _ (by decide)]; exact hs.clean,
    by rw [ar _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [ar _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [ar _ (by decide), n1, sc _ (by decide)]; exact fun k a b => g.slot (ht.next k a b),
      by rw [ar _ (by decide), sc _ (by decide)]; exact ht.loading,
      by rw [n1, sc _ (by decide)]; exact ht.base⟩, g⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

/-- The facts about the state that a comparison of universe levels needs. -/
structure Comparing (R : Setting) : Prop where
  cached : ∀ {s}, R.good s → Cached s
  keep : ∀ {s t}, R.good s → Compared s t → Grow s t → R.good t
  proposition : ∀ {s}, R.good s → Holds s (s.scalar "propositionSort") (.sort .zero)

theorem Inv.compared {R : Setting} (P : Comparing R) {s t base} (w : Inv R s) (b : Compared s t) :
    Went R base s t := by
  obtain ⟨x, y, gr⟩ := b.kept w.core w.tables
  have ar := b.arrays
  have sc : ∀ x, x ∉ levelScalars → t.scalar x = s.scalar x := b.scalars
  have num := w.numbers
  have c1 := num.cost
  have f1 := b.fuel
  have e1 : t.scalar "walkEpoch" = s.scalar "walkEpoch" := sc _ (by decide)
  have e2 : t.scalar "stackTop" = s.scalar "stackTop" := sc _ (by decide)
  have ct : cost t ≤ cost s := by simp only [cost, e1]; omega
  refine ⟨⟨x, y, fun x => by rw [ar _ (by decide)]; exact w.zeroed x,
    by rw [ar _ (by decide), e1]; exact w.stamps,
    ⟨f1.1, by rw [e1]; exact num.epoch, by omega, by rw [e2]; exact num.stack⟩, fun k hk => ?_,
    fun b hb k hk => ?_, P.keep w.good b gr, (gr.numerals w.numerals).1⟩, gr, fun k _ => by rw [ar _ (by decide)],
    fun b hb => ar b (by revert b; decide), fun b hb => sc b (by revert b; decide), ct⟩
  · rw [ar _ (by decide), sc _ (by decide)] at hk
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded k hk
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [ar _ (by decide)]; exact y1.grow gr (ar _ (by decide)) (ar _ (by decide))
    · rw [ar _ (by decide)]; exact gr.lists y2
    · rw [ar _ (by decide)]; exact gr.holds y3
  · have e := ar b (by clear hk; revert b; decide)
    rw [e] at hk ⊢
    obtain ⟨t, m, x1, x2, x3⟩ := w.reduced b hb k hk
    exact ⟨t, m, gr.holds x1, gr.holds x2, x3⟩

/-- `is_proposition`: status 0 means that the type of `t` is the universe of propositions. -/
theorem is_proposition_step {R : Setting} (P : Comparing R) (T : Typing R) {n s i t}
    {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (w : Inv R s) (df : Defines R s)
    (hd : Holds s i t) (cl : Closes t) (rd : T.ready 0 t)
    (h : ∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ l : Level, T.typed 0 t (.sort l) ∧ l.Equiv .zero) → Q r u) :
    Runs program n "is_proposition" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_is_proposition) rfl rfl ?_
    have fin : ∀ {u m}, Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u (u.scalar "result") m →
        T.typed 0 t m →
        (u.scalar "result" = u.scalar "propositionSort" → Q 0 u) ∧ Q 1 u ∧
        (tagOf u (u.scalar "result") = 2 → Runs program n "equal_levels"
          [u.array "nodeLeft" (u.scalar "result"), 1] u fun r u => Q (if r = 0 then 0 else 1) u) := by
      intro u m wu tu hu ru
      refine ⟨fun e => h 0 u wu tu fun _ => ?_, h 1 u wu tu (by omega), fun z => ?_⟩
      · rw [e] at hu
        obtain rfl := hu.unique (P.proposition wu.inv.good)
        exact ⟨_, ru, fun _ => rfl⟩
      · obtain ⟨l, rfl, dl⟩ := hu.sort_of z
        have num := wu.inv.numbers
        have c1 := num.cost
        have c2 := num.epoch
        have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
        refine equal_levels_spec wu.inv.core.levels wu.inv.zeroed (P.cached wu.inv.good) dl
          (den_zero wu.inv.core.levels) num.fuel (by omega) fun r x cx q => ?_
        have wx := wu.trans (wu.inv.compared P cx) (Int.le_refl _)
        refine h _ x wx ((cx.scalars _ (by decide)).trans tu) fun z => ⟨l, ru, q ?_⟩
        by_cases e : r = 0
        · exact e
        · simp [e] at z
    simp [f_is_proposition, binary, truth]
    refine hi n (by omega) w df hd cl rd fun u A wu tu hu ru cu => ?_
    intros
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · refine hf n (by omega) wu.inv (df.went wu) hu cu (T.able (T.readyType rd ru)) fun x m wx tx hx rx cx => ?_
      rw [tu] at wx tx
      obtain ⟨a, b, c⟩ := fin (wu.trans wx (Int.le_refl _)) tx hx (T.conv ru rx)
      intros
      refine ⟨a, fun _ => ?_⟩
      intros
      refine ⟨fun z => ?_, fun _ => b⟩
      intros
      refine (c (by simpa [tagOf] using z)).mono fun r _ q => ?_
      by_cases e : r = 0 <;> simpa [e] using q
    · obtain ⟨a, b, c⟩ := fin wu tu hu ru
      intros
      refine ⟨a, fun _ => ?_⟩
      intros
      refine ⟨fun z => ?_, fun _ => b⟩
      intros
      refine (c (by simpa [tagOf] using z)).mono fun r _ q => ?_
      by_cases e : r = 0 <;> simpa [e] using q

/-- Two proofs of equal propositions are equal. -/
structure ProofRule {R : Setting} (T : Typing R) : Prop where
  left : ∀ {h k}, T.both h k → T.ready 0 h
  right : ∀ {h k}, T.both h k → T.ready 0 k
  type : ∀ {h k p q}, T.both h k → T.typed 0 h p → T.typed 0 k q → T.both p q
  same : ∀ {h k p q l}, T.both h k → T.typed 0 h p → T.typed 0 p (.sort l) → l.Equiv .zero →
    T.typed 0 k q → T.same p q → T.same h k

/-- `proof_equal` gives its answer in `result`: 1 means that the terms are equal. -/
theorem proof_equal_step {R : Setting} (P : Comparing R) (T : Typing R) (pr : ProofRule T)
    {n s i j t m} {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (he : ∀ m < n, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (ht : Holds s i t) (hm : Holds s j m)
    (ct : Closes t) (cm : Closes m) (bt : T.both t m)
    (h : ∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (u.scalar "result" = 1 → T.same t m) → Q 0 u) :
    Runs program n "proof_equal" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_proof_equal) rfl rfl ?_
    have rt := pr.left bt
    have rm := pr.right bt
    have fin : ∀ {u} (v : Int), Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → (v = 1 → T.same t m) →
        Q 0 { u with scalar := set u.scalar "result" v } := fun v wu tu q =>
      h _ (wu.trans (wu.inv.result (base := s.scalar "stackTop") v) (Int.le_refl _)) (by simpa using tu)
        (by simpa using q)
    simp [f_proof_equal, binary, truth]
    intros
    refine hi n (by omega) w df ht ct rt fun u A wu tu hu ru cu => ?_
    intros
    rw [tests_not]
    simp
    refine (is_proposition_step P T (n := n) (fun k hk => hi k (by omega)) (fun k hk => hf k (by omega))
      wu.inv (df.went wu) hu cu (T.readyType rt ru) (Q := fun r v =>
        Went R (s.scalar "stackTop") s v ∧ v.scalar "stackTop" = s.scalar "stackTop" ∧
        Holds v (u.scalar "result") A ∧
        (r = 0 → ∃ l : Level, T.typed 0 A (.sort l) ∧ l.Equiv .zero)) fun r v wv tv q => by
      rw [tu] at wv tv
      exact ⟨wu.trans wv (Int.le_refl _), tv, wv.grow.holds hu, q⟩).mono fun r v ⟨wv, tv, hv, q⟩ => ?_
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · intros
      exact fin 0 wv tv (by omega)
    · obtain ⟨l, tA, zero⟩ := q (by omega)
      intros
      refine hi n (by omega) wv.inv (df.went wv) (wv.grow.holds hm) cm rm fun x B wx tx hx rx cx => ?_
      rw [tv] at wx tx
      have wsx := wv.trans wx (Int.le_refl _)
      refine he n (by omega) wsx.inv (df.went wsx) (wx.grow.holds hv) hx cu cx (pr.type bt ru rx) fun r y wy ty e => ?_
      rw [tx] at wy ty
      have wsy := wsx.trans wy (Int.le_refl _)
      refine ⟨fun z => ?_, fun _ => ?_⟩
      · intros
        exact fin 1 wsy ty fun _ => pr.same bt ru tA zero rx (e z)
      · intros
        exact fin 2 wsy ty (by omega)

open Lanoda.Full Lanoda.Full.Form in
/-- The typed theory satisfies `ProofRule`, because it has proof irrelevance. -/
theorem typing_proof {W : World} {us} (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    ProofRule (typing sw inj uniq cons R e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro h k ⟨S, G, ag, ⟨x, A, p, r⟩, _⟩
    exact ⟨S, G, ag, ⟨x, p⟩, fun _ => ⟨x, A, p, r⟩⟩
  · rintro h k ⟨S, G, ag, _, ⟨x, A, p, r⟩⟩
    exact ⟨S, G, ag, ⟨x, p⟩, fun _ => ⟨x, A, p, r⟩⟩
  · rintro h k p q ⟨S, G, ag, th, tk⟩ hp kq
    obtain ⟨_, x, X, a, _, r⟩ := (hp S G ag (th.imp fun _ h => h.choose_spec.1) fun _ => th).type
    obtain ⟨_, y, Y, a', _, r'⟩ := (kq S G ag (tk.imp fun _ h => h.choose_spec.1) fun _ => tk).type
    exact ⟨S, G, ag, ⟨_, _, a, r⟩, ⟨_, _, a', r'⟩⟩
  rintro h k p q l ⟨S, G, ag, th, tk⟩ hp tp zero kq same
  obtain ⟨st, tt⟩ : (∃ x, Sees S 0 h x) ∧ ((0 : Int) ≠ 1 → Typable W us S G h) :=
    ⟨th.imp fun _ h => h.choose_spec.1, fun _ => th⟩
  obtain ⟨S', G', ag', st', tt'⟩ : ∃ S' G', Standing W us S' G' ∧ (∃ x, Sees S' 0 k x) ∧
      ((0 : Int) ≠ 1 → Typable W us S' G' k) := ⟨S, G, ag, tk.imp fun _ h => h.choose_spec.1, fun _ => tk⟩
  obtain ⟨⟨x, X, sx, sX, jx⟩, _⟩ := hp S G ag st tt
  obtain ⟨⟨y, Y, sy, sY, jy⟩, _⟩ := kq S' G' ag' st' tt'
  obtain ⟨m, X', _, i, _, r⟩ := (hp S G ag st tt).type
  have g := tp S G ag ⟨_, sX⟩ fun _ => ⟨X', _, i, r⟩
  obtain ⟨X2, Z, a, b, c⟩ := g.has
  cases b
  obtain rfl := a.unique sX
  have sl := sort_scoped g.type
  obtain ⟨_, _, Q, H, f, gr, mv, rn⟩ := ag
  obtain ⟨_, _, Q', H', f', gr', mv', rn'⟩ := ag'
  exact Alike.proof sw uniq gr (sx.views.move_top mv) (sX.views.move_top mv) (jx.ren sw rn)
    (c.ren sw rn) zero gr' (sy.views.move_top mv') (sY.views.move_top mv') (jy.ren sw rn') sl same

end Lanoda.Shell
