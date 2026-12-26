import Lanoda.Shell.Arguments
import Lanoda.Shell.Classes
/-! `quick_equal`, when its calls of `equal_binders` are correct. -/
namespace Lanoda.Shell
open Kernel

/-- The facts about the classes of equal terms that `equal` needs. -/
structure Classified {R : Setting} (T : Typing R) : Prop where
  parents : ∀ {s}, R.good s → Parents T.same s
  keep : ∀ {s t}, R.good s → Joins T.same s t → Grow s t → R.good t
  symm : ∀ {a b}, T.same a b → T.same b a
  trans : ∀ {a b c}, T.same a b → T.same b c → T.same a c
  sort : ∀ {l m : Level}, T.both (.sort l) (.sort m) → l.Equiv m →
    T.same (.sort l) (.sort m)

/-- A change of the classes keeps the invariant. -/
theorem Inv.joins {R : Setting} {T : Typing R} (K : Classified T) {s t base} (w : Inv R s)
    (b : Joins T.same s t) : Went R base s t := by
  obtain ⟨x, y, gr⟩ := stores_keep (t := t) w.core w.tables
    (fun b' hb => b.arrays b' (by rintro rfl; revert hb; decide) (by rintro rfl; revert hb; decide))
    (fun x hx => b.scalars x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide))
  have ar := b.arrays
  have sc := b.scalars
  have num := w.numbers
  have e0 : t.scalar "fuel" = s.scalar "fuel" := sc _ (by decide) (by decide)
  have e1 : t.scalar "walkEpoch" = s.scalar "walkEpoch" := sc _ (by decide) (by decide)
  have e2 : t.scalar "stackTop" = s.scalar "stackTop" := sc _ (by decide) (by decide)
  have ct : cost t = cost s := by simp only [cost, e0, e1]
  refine ⟨⟨x, y, fun x => by rw [ar _ (by decide) (by decide)]; exact w.zeroed x,
    by rw [ar _ (by decide) (by decide), e1]; exact w.stamps,
    ⟨by rw [e0]; exact num.fuel, by rw [e1]; exact num.epoch, by rw [ct]; exact num.cost,
      by rw [e2]; exact num.stack⟩, fun k hk => ?_,
    fun b hb k hk => ?_, K.keep w.good b gr, (gr.numerals w.numerals).1⟩, gr, fun k _ => by rw [ar _ (by decide) (by decide)],
    fun b hb => ar b (by rintro rfl; revert hb; decide) (by rintro rfl; revert hb; decide),
    fun b hb => sc b (by rintro rfl; revert hb; decide) (by rintro rfl; revert hb; decide), Int.le_of_eq ct⟩
  · rw [ar _ (by decide) (by decide), sc _ (by decide) (by decide)] at hk
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded k hk
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [ar _ (by decide) (by decide)]
      exact y1.grow gr (ar _ (by decide) (by decide)) (ar _ (by decide) (by decide))
    · rw [ar _ (by decide) (by decide)]; exact gr.lists y2
    · rw [ar _ (by decide) (by decide)]; exact gr.holds y3
  · have e := ar b (by rintro rfl; revert hb; decide) (by rintro rfl; revert hb; decide)
    rw [e] at hk ⊢
    obtain ⟨t, m, x1, x2, x3⟩ := w.reduced b hb k hk
    exact ⟨t, m, gr.holds x1, gr.holds x2, x3⟩

/-- `find_representative` as a step of the kernel. -/
theorem representative_step {R : Setting} {T : Typing R} (C : Congruent T) (K : Classified T)
    {n s i t} {Q : Int → State → Prop} (w : Inv R s) (hd : Holds s i t)
    (h : ∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → T.same t m → Q 0 u) :
    Runs program n "find_representative" [i] s Q :=
  find_representative_spec C.refl K.trans w.core.levels (K.parents w.good) hd fun u m ua us pu du ru =>
    h u m (w.joins K ⟨fun a p _ => ua a p, fun x p _ => us x p, pu⟩) (us _ (by decide)) du ru

/-- The stores only grow, and the kernel starts fewer walks than one quarter of a unit of fuel. -/
structure Short (s u : State) : Prop where
  cost : cost u ≤ cost s + 2 ^ 30
  grow : Grow s u

/-- What `equal_binders` must do. Earlier fuel pays for its walks. -/
def BindersSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {z s i j t m base} {Q : Int → State → Prop}, Went R base z s → cost s + 2 ^ 30 ≤ cost z →
    cost z ≤ 2 ^ 61 → base ≤ s.scalar "stackTop" → Defines R z → Holds s i t → Holds s j m →
    Fit T t m → tagOf s i = tagOf s j → tagOf s i = 5 ∨ tagOf s i = 6 →
    (∀ r u, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" → Short s u →
      (r = 0 → T.same t m) → Q r u) →
    Runs program n "equal_binders" [i, j] s Q

/-- `quick_equal` gives its answer in `result`: 1 means that the terms are equal. -/
def QuickSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {z s i j t m base} {Q : Int → State → Prop}, Went R base z s → cost s + 2 ^ 30 ≤ cost z →
    cost z ≤ 2 ^ 61 → base ≤ s.scalar "stackTop" → Defines R z → Holds s i t → Holds s j m →
    Fit T t m →
    (∀ u, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" → Short s u →
      (u.scalar "result" = 1 → T.same t m) → Q 0 u) →
    Runs program n "quick_equal" [i, j] s Q

theorem quick_equal_step {R : Setting} {T : Typing R} (P : Comparing R) (C : Congruent T)
    (K : Classified T) {n} (hb : ∀ m < n, BindersSpec T m) : QuickSpec T n := by
  intro z s i j t m base Q wz paid zn bs dz ht hm ft h
  have w := wz.inv
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_quick_equal) rfl rfl ?_
    have fin : ∀ {u} (v : Int), Went R base z u →
        u.scalar "stackTop" = s.scalar "stackTop" → Short s u → (v = 1 → T.same t m) →
        Q 0 { u with scalar := set u.scalar "result" v } := fun v wu tu cu q =>
      h _ (wu.trans (wu.inv.result (base := base) v) (Int.le_refl _)) (by simpa using tu)
        ⟨by simpa [cost] using cu.cost, cu.grow.trans (wu.inv.result (base := base) v).grow⟩ (by simpa using q)
    have w1 := w.result (base := s.scalar "stackTop") 0
    have w0 := wz.trans w1 bs
    have zero := fin 0 wz rfl ⟨by omega, .refl s⟩ (by omega)
    have two := fin 2 wz rfl ⟨by omega, .refl s⟩ (by omega)
    have one := fun (e : i = j) => fin 1 wz rfl ⟨by omega, .refl s⟩ fun _ => by
      subst e; rw [ht.unique hm]; exact C.refl _
    simp [f_quick_equal, binary, truth]
    simp only [set_set]
    generalize ex : State.mk (set s.scalar "result" 0) s.array = x at w0 w1 zero ⊢
    have xa : x.array = s.array := by rw [← ex]
    have xt : x.scalar "stackTop" = s.scalar "stackTop" := by rw [← ex]; simp
    have tg : ∀ k, tagOf x k = bits (· &&& ·) (s.array "nodeTag" k) 15 := fun k => by rw [tagOf, xa]
    have cx0 := w1.cost
    have hx := w1.grow.holds ht
    have hy := w1.grow.holds hm
    have binders : bits (· &&& ·) (s.array "nodeTag" i) 15 = bits (· &&& ·) (s.array "nodeTag" j) 15 →
        (bits (· &&& ·) (s.array "nodeTag" i) 15 = 5 ∨ bits (· &&& ·) (s.array "nodeTag" i) 15 = 6) →
        Runs program n "equal_binders" [i, j] x fun r u =>
          (r = 0 → Q 0 { u with scalar := set u.scalar "result" 1 }) ∧
            (¬r = 0 → Q 0 { u with scalar := set u.scalar "result" 2 }) := by
      intro e c
      have cx := w1.cost
      refine hb n (by omega) w0 (by omega) zn (by omega) dz hx hy ft (by rw [tg, tg]; exact e)
        (by rw [tg]; exact c) fun r u wsu tu cu k => ?_
      rw [xt] at tu
      exact ⟨fun z => fin 1 wsu tu ⟨by have := cu.cost; omega, w1.grow.trans cu.grow⟩ fun _ => k z,
        fun _ => fin 2 wsu tu ⟨by have := cu.cost; omega, w1.grow.trans cu.grow⟩ (by omega)⟩
    have levels : bits (· &&& ·) (s.array "nodeTag" i) 15 = bits (· &&& ·) (s.array "nodeTag" j) 15 →
        bits (· &&& ·) (s.array "nodeTag" i) 15 = 2 →
        Runs program n "equal_levels" [s.array "nodeLeft" i, s.array "nodeLeft" j] x fun r u =>
          (r = 0 → Q 0 { u with scalar := set u.scalar "result" 1 }) ∧
            (¬r = 0 → Q 0 { u with scalar := set u.scalar "result" 2 }) := by
      intro e c
      obtain ⟨a, rfl, da⟩ := hx.sort_of (by rw [tg]; exact c)
      obtain ⟨b, rfl, db⟩ := hy.sort_of (by rw [tg, ← e]; exact c)
      rw [xa] at da db
      have num := w0.inv.numbers
      have c1 := num.cost
      have c2 := num.epoch
      have cu : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
      refine equal_levels_spec w0.inv.core.levels w0.inv.zeroed (P.cached w0.inv.good) da db num.fuel
        (by omega) fun r u cx k => ?_
      have wu := w0.trans (w0.inv.compared (base := base) P cx) (Int.le_refl _)
      have tu := (cx.scalars _ (by decide)).trans xt
      have ku := (w0.inv.compared (base := base) P cx).cost
      have gu := w1.grow.trans (w0.inv.compared (base := base) P cx).grow
      exact ⟨fun z => fin 1 wu tu ⟨by omega, gu⟩ fun _ => K.sort ft.2.2 (k z), fun _ => fin 2 wu tu ⟨by omega, gu⟩ (by omega)⟩
    have classes : Runs program n "find_representative" [i] x fun _ u =>
        Runs program n "find_representative" [j] u fun _ v =>
          (¬u.scalar "result" = v.scalar "result" → Q 0 { v with scalar := set v.scalar "result" 0 }) ∧
            (u.scalar "result" = v.scalar "result" → Q 0 { v with scalar := set v.scalar "result" 1 }) := by
      refine representative_step C K w0.inv hx fun u a wu tu ha ka => ?_
      rw [xt] at wu tu
      have wsu := w0.trans wu bs
      refine representative_step C K wsu.inv (wu.grow.holds hy) fun v b wv tv hb' kb => ?_
      rw [tu] at wv tv
      have wsv := wsu.trans wv bs
      have k1 := wu.cost
      have k2 := wv.cost
      have gv := (w1.grow.trans wu.grow).trans wv.grow
      refine ⟨fun _ => fin 0 wsv tv ⟨by omega, gv⟩ (by omega), fun e => fin 1 wsv tv ⟨by omega, gv⟩ fun _ => ?_⟩
      have ab := (wv.grow.holds ha).unique (e ▸ hb')
      exact K.trans ka (ab ▸ K.symm kb)
    clear ex
    repeat' first
      | exact zero
      | exact two
      | exact one (by assumption)
      | exact (binders (by assumption) (.inl (by assumption))).mono fun _ _ e => by intros; exact e
      | exact (binders (by assumption) (.inr (by assumption))).mono fun _ _ e => by intros; exact e
      | exact (levels (by assumption) (by assumption)).mono fun _ _ e => by intros; exact e
      | exact classes.mono fun _ _ e => by intros; exact e.mono fun _ _ e => by intros; exact e
      | refine And.intro ?_ ?_
      | intro _

open Lanoda.Full Lanoda.Full.Form in
/-- Two universes with equivalent levels are equal. -/
theorem Alike.sort {W : World} {us} {l m : Level} (hl : Settled W us (.sort l))
    (hm : Settled W us (.sort m)) (e : l.Equiv m) : Alike W us (.sort l) (.sort m) := by
  obtain ⟨P, G, _, _, g, v, t⟩ := hl
  obtain ⟨_, _, _, _, _, v', t'⟩ := hm
  cases v
  cases v'
  have sl := sort_inv t
  have sm := sort_inv t'
  exact .inr ⟨P, G, _, _, _, g, .sort l, .sort m, .sort sl,
    .conv (.sort sm) (.sameSort (l := .succ m) (m := .succ l) sm sl fun v => by
      simp only [Level.eval, e v]), .sameSort sl sm e⟩

open Lanoda.Full in
/-- The typed theory satisfies the rules in `Classified`. The two facts about the state stay
conditions. -/
theorem typing_classified {W : World} {us} (sw : Sealed W) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (parents : ∀ {s}, R.good s → Parents (Alike W us) s)
    (keep : ∀ {s t}, R.good s → Joins (Alike W us) s t → Grow s t → R.good t) :
    Classified (typing sw inj uniq cons R e) where
  parents := parents
  keep := keep
  symm := .symm
  trans x y := x.trans sw uniq y
  sort := by
    rintro l m ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩ q
    exact Alike.sort (ag.settled sw v t) (ag.settled sw v' t') q

end Lanoda.Shell
