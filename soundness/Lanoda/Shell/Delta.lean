import Lanoda.Shell.Decide
import Lanoda.Shell.Constructor
/-! `delta_equal` and the functions that it uses, when the functions that they call are correct. -/
namespace Lanoda.Shell
open Kernel

/-- The term `t` is zero, as a constructor or as a numeral. -/
inductive NatZero (s : State) : Term → Prop
  | const {c ls} : s.array "nameKnown" c = 2 → NatZero s (.const c ls)
  | natural {l r} : NatZero s (.natural 0 l r)

/-- The term `t` is the successor of `a`, as a constructor or as a numeral. -/
inductive NatNext (s : State) : Term → Term → Prop
  | app {c ls a} : s.array "nameKnown" c = 3 → NatNext s (.app (.const c ls) a) a
  | natural {n l r j k} : Visible s (s.array "knownName" 3) → NatNext s (.natural (n + 1) l r) (.natural n j k)

/-- The rules for the natural numbers `zero` and `successor`, in a correct state. -/
structure Naturals {R : Setting} (T : Typing R) : Prop where
  zero : ∀ {s t m}, R.good s → NatZero s t → NatZero s m → T.both t m → T.same t m
  successor : ∀ {s t m a b}, R.good s → NatNext s t a → NatNext s m b → T.both t m →
    T.both a b ∧ (T.same a b → T.same t m)

theorem NatNext.closes {s t a} (h : NatNext s t a) (c : Closes t) : Closes a := by
  cases h <;> simp_all [Closes, Term.bound]

theorem NatNext.went {R : Setting} {b s u t a} (h : NatNext u t a) (w : Went R b s u) : NatNext s t a := by
  cases h with
  | app k => exact .app (by rwa [w.arrays _ (by decide)] at k)
  | natural v =>
    refine .natural ?_
    simp only [Visible] at v ⊢
    rwa [w.arrays "knownName" (by decide), w.arrays "constantJob" (by decide), w.arrays "constantStage" (by decide),
      w.scalars _ (by decide), w.scalars _ (by decide)] at v

/-- Status 0 of `natural_predecessor` means a successor. -/
theorem natural_predecessor_spec {R : Setting} {n s i t} {Q : Int → State → Prop} (w : Inv R s) (hd : Holds s i t)
    (h : ∀ r u, Calmly R s u → (r = 0 → ∃ a, NatNext s t a ∧ Holds u (u.scalar "result") a) → Q r u) :
    Runs program n "natural_predecessor" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_predecessor) rfl rfl ?_
    have no := h 1 s (.refl w) (by omega)
    have small : tagOf s i = 9 → ¬s.array "naturalSize" (s.array "nodeLeft" i) = 0 →
        Runs program n "natural_constructor" [i] s fun _ u =>
          Q 0 { u with scalar := set u.scalar "result" (u.array "nodeRight" (u.scalar "result")) } := by
      intro z p
      obtain ⟨k, a, b, rfl⟩ := hd.natural_of z
      have hk : Numeral s (s.array "nodeLeft" i) k := by cases hd with | natural _ _ x _ _ z => rw [x]; exact z
      have := hk.positive w.numerals p
      refine numeral_constructor_spec w hd (fun u e => by omega) fun u v m j e wu wv hu vis => ?_
      subst e
      have hy : Holds u (u.array "nodeRight" (u.scalar "result")) (.natural m j 0) := by
        cases hu with | app _ _ _ y => exact y
      refine h 0 _ (wu.trans ⟨wu.1.inv.result _, by simp⟩) fun _ => ⟨.natural m j 0, (NatNext.natural vis).went wv.1, ?_⟩
      simpa using (wu.1.inv.result (base := 0) _).grow.holds hy
    have yes : tagOf s i = 4 → tagOf s (s.array "nodeLeft" i) = 3 →
        s.array "nameKnown" (s.array "nodeLeft" (s.array "nodeLeft" i)) = 3 →
        Q 0 { s with scalar := set s.scalar "result" (s.array "nodeRight" i) } := by
      intro z1 z2 k
      obtain ⟨f, a, rfl, hf, ha⟩ := hd.app_of z1
      obtain ⟨ls, rfl, _⟩ := hf.const_of z2
      exact h 0 _ ⟨w.result _, by simp⟩ fun _ => ⟨a, .app k, by simpa using (w.result (base := 0) _).grow.holds ha⟩
    simp [f_natural_predecessor, binary, truth]
    repeat' first
      | exact no
      | exact small (by assumption) (by assumption)
      | exact small (by assumption) (by assumption) _ _ (by assumption)
      | exact yes (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- Status 0 of `is_natural_zero` means zero. -/
theorem is_natural_zero_spec {n s i t} {Q : Int → State → Prop} (hd : Holds s i t)
    (h : ∀ r, (r = 0 → NatZero s t) → Q r s) :
    Runs program n "is_natural_zero" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_is_natural_zero) rfl rfl ?_
    have no := h 1 (by omega)
    have none : tagOf s i = 9 → s.array "naturalSize" (s.array "nodeLeft" i) = 0 → Q 0 s := by
      intro z p
      obtain ⟨k, a, b, rfl⟩ := hd.natural_of z
      have hk : Numeral s (s.array "nodeLeft" i) k := by cases hd with | natural _ _ x _ _ z => rw [x]; exact z
      have := hk.zero p
      obtain rfl : k = 0 := by omega
      exact h 0 fun _ => .natural
    have yes : tagOf s i = 3 → s.array "nameKnown" (s.array "nodeLeft" i) = 2 → Q 0 s := by
      intro z k
      obtain ⟨ls, rfl, _⟩ := hd.const_of z
      exact h 0 fun _ => .const k
    simp [f_is_natural_zero, binary, truth]
    repeat' first
      | exact no
      | exact none (by assumption) (by assumption)
      | exact yes (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

variable {R : Setting} {T : Typing R} {n : Nat} {base B : Int} {z : State} {same : Prop}
  {Q : Int → State → Prop}

/-- `result` can change. -/
theorem Compares.result {i j t m v} (c : Compares T base B z i j t m v) (k : Int) :
    Compares T base B z i j t m { v with scalar := set v.scalar "result" k } :=
  c.later (c.went.inv.result k) (by simp)

/-- `offset_equal` gives its answer in `result`: 1 means that the terms are equal. -/
theorem offset_equal_step (N : Naturals T) (he : ∀ k < n, EqualSpec T k)
    (dz : Defines R z) {i j t m v} (c : Compares T base B z i j t m v)
    (h : ∀ u, Compares T base B z i j t m u → (u.scalar "result" = 1 → T.same t m) →
      (u.scalar "result" = 0 ∨ u.scalar "result" = 1 ∨ u.scalar "result" = 2) → Q 0 u) :
    Runs program n "offset_equal" [i, j] v Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_offset_equal) rfl rfl ?_
    have fin : ∀ {u} (k : Int), Compares T base B z i j t m u → (k = 1 → T.same t m) →
        (k = 0 ∨ k = 1 ∨ k = 2) → Q 0 { u with scalar := set u.scalar "result" k } := fun k c e o =>
      h _ (c.result k) (by simpa using e) (by simpa using o)
    have rest : Runs program n "natural_predecessor" [i] v fun r u =>
        (r = 0 → Runs program n "natural_predecessor" [j] u fun r' x =>
          (r' = 0 → Runs program n "equal" [u.scalar "result", x.scalar "result"] x fun r y =>
            (r = 0 → Q 0 { y with scalar := set y.scalar "result" 1 }) ∧
            (¬r = 0 → Q 0 { y with scalar := set y.scalar "result" 2 })) ∧
          (¬r' = 0 → Q 0 { x with scalar := set x.scalar "result" 0 })) ∧
        (¬r = 0 → Q 0 { u with scalar := set u.scalar "result" 0 }) := by
      refine natural_predecessor_spec c.went.inv c.left fun r u wu e1 => ?_
      have cu := c.later (by have := wu.1; exact this) wu.2
      refine ⟨fun z1 => ?_, fun _ => fin 0 cu (by omega) (by omega)⟩
      obtain ⟨a, k1, ha⟩ := e1 z1
      refine natural_predecessor_spec cu.went.inv cu.right fun r' x wx e2 => ?_
      have cx := cu.later wx.1 wx.2
      refine ⟨fun z2 => ?_, fun _ => fin 0 cx (by omega) (by omega)⟩
      obtain ⟨b, k2, hb⟩ := e2 z2
      obtain ⟨bo, sa⟩ := N.successor c.went.inv.good k1 (k2.went wu.1) c.fit.2.2
      refine he n (by omega) cx.went.inv (dz.went cx.went) (wx.1.grow.holds ha) hb
        (k1.closes c.fit.1) (k2.closes c.fit.2.1) bo fun r y wy ty e => ?_
      have cy := cx.later wy ty
      exact ⟨fun z3 => fin 1 cy (fun _ => sa (e z3)) (by omega), fun _ => fin 2 cy (by omega) (by omega)⟩
    have zeros : Runs program n "is_natural_zero" [i] v fun r u =>
        (r = 0 → Runs program n "is_natural_zero" [j] u fun r u =>
          (r = 0 → Q 0 { u with scalar := set u.scalar "result" 1 }) ∧ (¬r = 0 → u = v)) ∧
        (¬r = 0 → u = v) := by
      refine is_natural_zero_spec c.left fun r e1 => ⟨fun z1 => ?_, fun _ => rfl⟩
      refine is_natural_zero_spec c.right fun r e2 => ⟨fun z2 => ?_, fun _ => rfl⟩
      exact fin 1 c (fun _ => N.zero c.went.inv.good (e1 z1) (e2 z2) c.fit.2.2) (by omega)
    simp [f_offset_equal]
    refine zeros.mono fun r u ⟨e1, e2⟩ => ⟨fun z1 => ?_, fun z1 => ?_⟩
    · refine (e1 z1).mono fun r x ⟨e3, e4⟩ => ⟨e3, fun z2 => ?_⟩
      obtain rfl := e4 z2
      simpa using rest
    · obtain rfl := e2 z1
      simpa using rest

/-- The head of the term is a visible definition or theorem. -/
def Expandable (s : State) (c : Int) (t : Term) : Prop := ∃ ls vs, t = applied (.const c ls) vs ∧
  Visible s c ∧ (s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3)

theorem Expandable.went {R : Setting} {b s u c t} (h : Expandable s c t) (w : Went R b s u) :
    Expandable u c t := by
  obtain ⟨ls, vs, e, v, k⟩ := h
  refine ⟨ls, vs, e, ?_, by rw [w.arrays _ (by decide)]; exact k⟩
  simp only [Visible] at v ⊢
  rw [w.arrays _ (by decide), w.arrays _ (by decide), w.scalars _ (by decide),
    w.scalars _ (by decide)]
  exact v

/-- Two states that come from one state have the same visible constants. -/
theorem Expandable.across {R : Setting} {b b' z s u c t} (h : Expandable s c t) (w : Went R b z s)
    (w' : Went R b' z u) : Expandable u c t := by
  obtain ⟨ls, vs, e, v, k⟩ := h
  have ar : ∀ a ∈ fixedNames, u.array a = s.array a := fun a ha =>
    (w'.arrays a ha).trans (w.arrays a ha).symm
  have sc : ∀ a ∈ fixedCounts, u.scalar a = s.scalar a := fun a ha =>
    (w'.scalars a ha).trans (w.scalars a ha).symm
  refine ⟨ls, vs, e, ?_, by rw [ar _ (by decide)]; exact k⟩
  simp only [Visible] at v ⊢
  rw [ar _ (by decide), ar _ (by decide), sc _ (by decide), sc _ (by decide)]
  exact v

/-- `unfold_cheap` unfolds the head and reduces the result. -/
theorem unfold_cheap_step (rr : Reduces R.rel) (hc : ∀ k < n, CoreSpec R k) (dz : Defines R z)
    {i t v c} (w : Went R base z v) (bs : base ≤ v.scalar "stackTop") (paid : cost v + 3 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (hd : Holds v i t) (cl : Closes t) (ab : R.able t) (k : Expandable v c t)
    (h : ∀ u m, Went R base z u → u.scalar "stackTop" = v.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → cost u ≤ cost v + 3 → Grow v u → Q 0 u) :
    Runs program n "unfold_cheap" [i] v Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unfold_cheap) rfl rfl ?_
    obtain ⟨ls, vs, e, vi, kd⟩ := k
    simp [f_unfold_cheap, binary, truth]
    refine unfold_exact rr w paid zn bs (dz.went w) hd cl e vi kd fun u m wu tu hu ru cu ku gu => ?_
    refine hc n (by omega) wu.inv (dz.went wu) hu cu (R.ableStep ab ru) fun x m' wx tx hx rx cx => ?_
    have := wx.cost
    exact h x m' (wu.trans wx (by omega)) (tx.trans tu) hx (rr.trans ru rx) cx (by omega) (gu.trans wx.grow)

/-- `unfold_projection_head`: status 0 means that `result` holds a reduced term. -/
theorem unfold_projection_head_step (hc : ∀ k < n, CoreSpec R k) (dz : Defines R z)
    {i j t m v} {a b : Int} {Q : Int → State → Prop} (c : Compares T base B z i j t m v) {l x}
    (hd : Holds v l x) (cl : Closes x) (ab : R.able x)
    (h : ∀ r u, Went R (v.scalar "stackTop") v u → u.scalar "stackTop" = v.scalar "stackTop" →
      (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧ R x m ∧ Closes m) → Q r u) :
    Runs program n "unfold_projection_head" [l] v Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unfold_projection_head) rfl rfl ?_
    simp [f_unfold_projection_head, binary, truth]
    refine head_of_spec c.went.inv.core hd fun p _ _ _ _ _ => ?_
    have w1 := c.went.inv.result (base := v.scalar "stackTop") p
    intros
    refine ⟨fun _ => ?_, fun _ => h 1 _ w1 (by simp) (by omega)⟩
    refine hc n (by omega) w1.inv ((dz.went c.went).went w1) (w1.grow.holds hd) cl ab
      fun u m wu tu hu ru cu => ?_
    have wu : Went R (v.scalar "stackTop") { v with scalar := set v.scalar "result" p } u := by simpa using wu
    have tu : u.scalar "stackTop" = v.scalar "stackTop" := by simpa using tu
    have wv := w1.trans wu (Int.le_refl _)
    exact ⟨fun _ => h 0 u wv tu fun _ => ⟨m, hu, ru, cu⟩, fun _ => h 1 u wv tu (by omega)⟩

/-- `t'` and `m'` come from `t` and `m` by reductions, so the first two are equal when the others are. -/
structure Came {R : Setting} (T : Typing R) (t m t' m' : Term) : Prop where
  back : T.same t' m' → T.same t m
  left : R t t'
  right : R m m'

theorem Came.step (rr : Reduces R.rel) {t m t' m' t2 m2} (k : Came T t m t' m') (x : R t' t2)
    (y : R m' m2) (e : T.same t2 m2 → T.same t' m') : Came T t m t2 m2 :=
  ⟨fun q => k.back (e q), rr.trans k.left x, rr.trans k.right y⟩

theorem Came.start (rr : Reduces R.rel) {t m} : Came T t m t m := ⟨id, rr.refl _, rr.refl _⟩

/-- What `delta_step` must do. When the answer is not 1, it leaves two other terms. -/
def LeavesTerms {R : Setting} (T : Typing R) (base B : Int) (z : State) (t m : Term)
    (Q : Int → State → Prop) : Prop :=
  ∀ u, Went R base z u → u.scalar "stackTop" = B → (u.scalar "result" = 1 → T.same t m) →
    (u.scalar "result" ≠ 1 → ∃ t' m', Holds u (u.scalar "leftTerm") t' ∧
      Holds u (u.scalar "rightTerm") m' ∧ Fit T t' m' ∧ Came T t m t' m') → Q 0 u

/-- The kernel writes the two terms that are left. -/
theorem Went.terms {R : Setting} {b s} (w : Inv R s) (i j : Int) :
    Went R b s { s with scalar := set (set s.scalar "leftTerm" i) "rightTerm" j } := by
  have num := w.numbers
  have o : Outside [] ["leftTerm", "rightTerm"] s
      { s with scalar := set (set s.scalar "leftTerm" i) "rightTerm" j } :=
    ⟨fun _ _ => rfl, fun x hx => by
      simp only [List.mem_cons, not_or] at hx
      simp [hx]⟩
  obtain ⟨x, y, gr⟩ := stores_keep (t := { s with scalar := set (set s.scalar "leftTerm" i) "rightTerm" j })
    w.core w.tables (fun _ _ => rfl) (fun x hx => o.scalars x (by revert x; decide))
  exact (Went.refl w).paid ⟨x, y, gr, ⟨fun _ _ => rfl, fun x hx => o.scalars x (by
      simp only [quietCounts, List.cons_append, List.mem_cons, not_or] at hx ⊢; simp [hx])⟩,
      fun q => by simpa using q⟩
    ⟨by simpa using num.fuel, by simpa using num.epoch, by simpa [Shell.cost] using num.cost,
      by simpa using num.stack⟩ (fun _ _ => rfl) (by simp [Shell.cost])

def stepRest (k : Nat) : Stmt := dropParts k f_delta_step.body
def stepPart (k : Nat) : Stmt := firstPart (stepRest k)

/-- The end of `delta_step`: one more use of `quick_equal`. -/
theorem step_last (hq : QuickSpec T n) (dz : Defines R z) (zn : cost z ≤ 2 ^ 61) {t m}
    (a : LeavesTerms T base B z t m Q) {f v t' m'}
    (c : Compares T base B z (f "left") (f "right") t' m' v) (paid : cost v + 2 ^ 30 ≤ cost z)
    (k : Came T t m t' m') :
    Wp program n (stepRest 10) f v fun r _ u => Ends Q r u := by
  simp [stepRest, dropParts, f_delta_step, binary, truth]
  have lw := c.low
  have tp := c.top
  refine hq c.went paid zn (by omega) dz c.left c.right c.fit fun u wu tu g e => ?_
  have wt := Went.terms (b := B) wu.inv (f "left") (f "right")
  refine a _ (wu.trans wt lw) (by simpa using tu.trans tp) (by simpa using fun q => k.back (e q)) ?_
  intro _
  exact ⟨t', m', by simpa using wt.grow.holds (g.grow.holds c.left),
    by simpa using wt.grow.holds (g.grow.holds c.right), c.fit, k⟩

/-- The kernel unfolds the left side, the right side, or both. -/
theorem step_unfold (rr : Reduces R.rel) (F : Follows T) (K : Classified T) (hq : QuickSpec T n)
    (hc : ∀ k < n, CoreSpec R k) (dz : Defines R z) (zn : cost z ≤ 2 ^ 61) {t m}
    (a : LeavesTerms T base B z t m Q) {f v t' m'} {cl cr : Int}
    (c : Compares T base B z (f "left") (f "right") t' m' v) (paid : cost v + 2 ^ 31 ≤ cost z)
    (k : Came T t m t' m')
    (hl : bits (· &&& ·) (f "difference") 1 ≠ 0 → Expandable v cl t')
    (hr : bits (· &&& ·) (f "difference") 2 ≠ 0 → Expandable v cr m') :
    Wp program n (stepRest 8) f v fun r _ u => Ends Q r u := by
  rw [show stepRest 8 = .seq (stepPart 8) (.seq (stepPart 9) (stepRest 10)) from rfl]
  have lw := c.low
  have tp := c.top
  have last : ∀ g u t' m', Compares T base B z (g "left") (g "right") t' m' u →
      cost u + 2 ^ 30 ≤ cost z → Came T t m t' m' →
      Wp program n (stepRest 10) g u fun r _ u => Ends Q r u := fun g u t' m' c p k =>
    step_last hq dz zn a c p k
  generalize stepRest 10 = rest at last ⊢
  have right : ∀ g u t', g "right" = f "right" → g "difference" = f "difference" →
      Compares T base B z (g "left") (f "right") t' m' u → cost u ≤ cost v + 3 → Grow v u →
      (bits (· &&& ·) (f "difference") 2 ≠ 0 → Expandable u cr m') →
      Came T t m t' m' →
      (bits (· &&& ·) (f "difference") 2 ≠ 0 → Runs program n "unfold_cheap" [f "right"] u fun _ x =>
        Wp program n rest (set g "right" (x.scalar "result")) x fun r _ u => Ends Q r u) ∧
      (bits (· &&& ·) (f "difference") 2 = 0 → Wp program n rest g u fun r _ u => Ends Q r u) := by
    intro g u t' g1 g2 c' p gu un k'
    have tp' := c'.top
    refine ⟨fun b => ?_, fun _ => last g u t' m' (by rw [g1]; exact c') (by omega) k'⟩
    refine unfold_cheap_step rr hc dz c'.went (by omega) (by omega) zn c'.right c'.fit.2.1 (T.ableBoth c'.fit.2.2).2 (un b)
      fun x mx wx tx hx rx cx kx gx => ?_
    obtain ⟨f1, e1⟩ := c'.fit.reduce F K (rr.refl _) rx c'.fit.1 cx
    exact last _ x t' mx ⟨wx, tx.trans tp', lw, by simpa using gx.holds c'.left, by simpa using hx, f1⟩
      (by omega) (k'.step rr (rr.refl _) rx e1)
  simp [stepPart, firstPart, dropParts, f_delta_step, binary, truth,
    show ∀ k, stepRest k = dropParts k f_delta_step.body from fun _ => rfl]
  have stay := right f v t' rfl rfl c (by omega) (.refl v) hr k
  refine ⟨fun b => ?_, fun _ => stay⟩
  refine unfold_cheap_step rr hc dz c.went (by omega) (by omega) zn c.left c.fit.1 (T.ableBoth c.fit.2.2).1 (hl b)
    fun x mx wx tx hx rx cx kx gx => ?_
  obtain ⟨f1, e1⟩ := c.fit.reduce F K rx (rr.refl _) cx c.fit.2.1
  have cx : Compares T base B z (x.scalar "result") (f "right") mx m' x :=
    ⟨wx, tx.trans tp, lw, hx, gx.holds c.right, f1⟩
  exact right (set f "left" (x.scalar "result")) x mx (by simp) (by simp) (by simpa using cx) kx gx
    (fun b => (hr b).across c.went wx) (k.step rr rx (rr.refl _) e1)

theorem Holds.const_lists {s i c ls} (h : Holds s i (.const c ls)) :
    Lists s (s.array "nodeRight" i) ls := by
  cases h; assumption

/-- Equal heads, the same number of arguments, and equal arguments give equal terms. -/
theorem Spines.rebuild (C : Congruent T) {t m f g} (ft : Fit T t m) (sp : Spines T.same t m f g)
    (c : f = g ∨ f.isApp = false ∧ g.isApp = false) (e : T.same t.head m.head) : T.same t m := by
  refine sp.same C ft ?_
  rcases c with rfl | ⟨nf, ng⟩
  · exact C.refl _
  · obtain ⟨h1, h2⟩ := sp.head
    rw [Term.head_of nf] at h1
    rw [Term.head_of ng] at h2
    rwa [← h1, ← h2]

/-- The functions that `delta_step` calls. -/
structure Stepping {R : Setting} (T : Typing R) (n : Nat) : Prop where
  core : ∀ k ≤ n, CoreSpec R k
  quick : QuickSpec T n
  arguments : ArgumentsSpec T n

/-- The kernel compares the arguments of two uses of one constant before it unfolds them. -/
theorem step_arguments (P : Comparing R) (C : Congruent T) (F : Follows T) (D : Stepping T n)
    (dz : Defines R z) {i j t m v c0} (c : Compares T base B z i j t m v) (hl : Expandable v c0 t)
    (hr : Expandable v c0 m) {rest : Int → State → Prop} (more : ∀ p u, Compares T base B z i j t m u →
      cost u ≤ cost v → Went R (v.scalar "stackTop") v u → rest p u)
    (yes : ∀ u, Compares T base B z i j t m u → T.same t m → Q 0 { u with scalar := set u.scalar "result" 1 }) :
    Runs program n "head_of" [i] v fun _ x => Runs program n "head_of" [j] x fun _ y =>
      Runs program n "equal_level_lists" [y.array "nodeRight" (x.scalar "result"),
        y.array "nodeRight" (y.scalar "result")] y fun r u =>
        (r = 0 → Runs program n "same_spine_length" [i, j] u fun r u =>
          (r = 0 → Runs program n "equal_arguments" [i, j] u fun r u =>
            (r = 0 → Q 0 { u with scalar := set u.scalar "result" 1 }) ∧
            (¬r = 0 → Runs program n "record_failure" [i, j] u fun _ u => rest (x.scalar "result") u)) ∧
          (¬r = 0 → Runs program n "record_failure" [i, j] u fun _ u => rest (x.scalar "result") u)) ∧
        (¬r = 0 → Runs program n "record_failure" [i, j] u fun _ u => rest (x.scalar "result") u) := by
  obtain ⟨ls, vs, e1, _, _⟩ := hl
  obtain ⟨ms, ws, e2, _, _⟩ := hr
  have fail : ∀ p u, Compares T base B z i j t m u → cost u ≤ cost v →
      Went R (v.scalar "stackTop") v u →
      Runs program n "record_failure" [i, j] u fun _ u => rest p u := fun p u cu ku wu =>
    record_failure_spec fun x o => by
      have wx := cu.went.inv.failed (base := u.scalar "stackTop") (t := x)
        ⟨fun a ha => o.arrays a fun q => ha (by simp only [failureNames, List.mem_cons] at q ⊢; grind), o.scalars⟩
      have tx := o.scalars "stackTop" (by simp)
      have := wx.cost
      have tu := cu.top
      have tv := c.top
      exact more p x (cu.later wx tx) (by omega) (wu.trans wx (by omega))
  have tv := c.top
  refine head_of_spec c.went.inv.core c.left fun p a as da na ea => ?_
  obtain ⟨rfl, _⟩ := applied_inj na rfl (ea.trans e1)
  have w1 := c.went.inv.result (base := v.scalar "stackTop") p
  have c1 := c.result p
  refine head_of_spec c1.went.inv.core c1.right fun q b bs db nb eb => ?_
  obtain ⟨rfl, _⟩ := applied_inj nb rfl (eb.trans e2)
  have w2 := w1.trans (c1.went.inv.result (base := v.scalar "stackTop") q) (Int.le_refl _)
  have c2 := c1.result q
  have da := (c1.went.inv.result (base := 0) q).grow.holds da
  simp only [set_same, set_set] at c2 w2 da db ⊢
  generalize ex : State.mk (set v.scalar "result" q) v.array = y at *
  have ey : y.scalar "result" = q := by rw [← ex]; simp
  have ty : y.scalar "stackTop" = v.scalar "stackTop" := by rw [← ex]; simp
  have ky := w2.cost
  have num := c2.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.cost
  have n3 := num.epoch
  have ck : cost y = y.scalar "walkEpoch" + 2 ^ 32 * y.scalar "fuel" := rfl
  have ya : y.array = v.array := by rw [← ex]
  have la := da.const_lists
  have lb := db.const_lists
  rw [ya] at la lb
  refine equal_level_lists_spec c2.went.inv.core.levels c2.went.inv.zeroed (P.cached c2.went.inv.good)
    la lb n1 (by omega) fun r u cu e => ?_
  have wu := c2.went.inv.compared (base := y.scalar "stackTop") P cu
  have c3 := c2.later wu (cu.scalars _ (by decide))
  have ku := wu.cost
  have wvu := w2.trans wu (by omega)
  refine ⟨fun z1 => ?_, fun _ => fail _ u c3 (by omega) wvu⟩
  refine spine_length_spec c3.left c3.right fun r k => ⟨fun z2 => ?_, fun _ => fail _ u c3 (by omega) wvu⟩
  obtain ⟨f0, g0, sp0, k0⟩ := k z2
  refine D.arguments c3.went.inv (dz.went c3.went) c3.left c3.right c3.fit fun r x wx tx k => ?_
  have c4 := c3.later wx tx
  have kx := wx.cost
  have tu := c3.top
  refine ⟨fun z3 => yes x c4 ?_, fun _ => fail _ x c4 (by omega) (wvu.trans wx (by omega))⟩
  obtain ⟨f, g, sp, k1⟩ := k z3
  have hs := sp0.heads C c.fit k0
  refine sp.rebuild C c.fit k1 ?_
  rw [e1, e2, head_applied, head_applied] at hs ⊢
  exact F.constant hs.2.2 (e z1)

/-- The kernel knows which side it can unfold. -/
theorem step_choose (rr : Reduces R.rel) (P : Comparing R) (C : Congruent T) (F : Follows T)
    (K : Classified T) (D : Stepping T n) (dz : Defines R z) (zn : cost z ≤ 2 ^ 61) {t m}
    (a : LeavesTerms T base B z t m Q) {f v}
    (c : Compares T base B z (f "left") (f "right") t m v) (paid : cost v + 2 ^ 31 ≤ cost z)
    (hl : f "leftName" ≠ 0 → Expandable v (f "leftName") t)
    (hr : f "rightName" ≠ 0 → Expandable v (f "rightName") m)
    (some : ¬(f "leftName" = 0 ∧ f "rightName" = 0)) :
    Wp program n (stepRest 6) f v fun r _ u => Ends Q r u := by
  rw [show stepRest 6 = .seq (stepPart 6) (.seq (stepPart 7) (stepRest 8)) from rfl]
  have unfolds : ∀ g u t' m', Compares T base B z (g "left") (g "right") t' m' u → cost u ≤ cost v →
      Came T t m t' m' →
      (bits (· &&& ·) (g "difference") 1 ≠ 0 → Expandable u (f "leftName") t') →
      (bits (· &&& ·) (g "difference") 2 ≠ 0 → Expandable u (f "rightName") m') →
      Wp program n (stepRest 8) g u fun r _ u => Ends Q r u := fun g u t' m' c p k x y =>
    step_unfold rr F K D.quick (fun k hk => D.core k (Nat.le_of_lt hk)) dz zn a c (by omega) k x y
  have head : ∀ {l x}, Holds v l x → Closes x → R.able x → ∀ {Q' : Int → State → Prop},
      (∀ r u, Went R (v.scalar "stackTop") v u → u.scalar "stackTop" = v.scalar "stackTop" →
        (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧ R x m ∧ Closes m) → Q' r u) →
      Runs program n "unfold_projection_head" [l] v Q' := fun hd cl ab _ h =>
    unfold_projection_head_step (a := 0) (b := 0) (fun k hk => D.core k (Nat.le_of_lt hk)) dz c hd cl ab h
  generalize stepRest 8 = rest at unfolds ⊢
  have b0 : bits (· &&& ·) 0 1 = 0 ∧ bits (· &&& ·) 0 2 = 0 := by decide
  have b1 : bits (· &&& ·) 1 2 = 0 := by decide
  have b2 : bits (· &&& ·) 2 1 = 0 := by decide
  simp [stepPart, firstPart, dropParts, f_delta_step, binary, truth, tests_not,
    show ∀ k, stepRest k = dropParts k f_delta_step.body from fun _ => rfl]
  have one : ¬f "leftName" = 0 → ∀ u, Compares T base B z (f "left") (f "right") t m u →
      cost u ≤ cost v → Went R (v.scalar "stackTop") v u →
      Wp program n rest (set (set f "difference" 0) "difference" 1) u fun r _ u => Ends Q r u :=
    fun h u c k w => unfolds _ u t m (by simpa using c) k (.start rr) (fun _ => (hl h).went w)
      (by simp only [set_same]; exact fun q => absurd b1 q)
  have two : ¬f "rightName" = 0 → ∀ u, Compares T base B z (f "left") (f "right") t m u →
      cost u ≤ cost v → Went R (v.scalar "stackTop") v u →
      Wp program n rest (set (set f "difference" 0) "difference" 2) u fun r _ u => Ends Q r u :=
    fun h u c k w => unfolds _ u t m (by simpa using c) k (.start rr)
      (by simp only [set_same]; exact fun q => absurd b2 q) (fun _ => (hr h).went w)
  have three : ¬f "leftName" = 0 → ¬f "rightName" = 0 →
      ∀ u, Compares T base B z (f "left") (f "right") t m u →
      cost u ≤ cost v → Went R (v.scalar "stackTop") v u →
      Wp program n rest (set (set f "difference" 0) "difference" 3) u fun r _ u => Ends Q r u :=
    fun h h' u c k w => unfolds _ u t m (by simpa using c) k (.start rr) (fun _ => (hl h).went w)
      (fun _ => (hr h').went w)
  have wv := Went.refl (base := v.scalar "stackTop") c.went.inv
  have rr' := fun h => two h v c (Int.le_refl _) wv
  have ll' := fun h => one h v c (Int.le_refl _) wv
  have bb' := fun h h' => three h h' v c (Int.le_refl _) wv
  have hR : ¬f "leftName" = 0 → Runs program n "unfold_projection_head" [f "right"] v fun r u =>
      (r = 0 → Wp program n rest (set (set f "difference" 0) "right" (u.scalar "result")) u
        fun r _ u => Ends Q r u) ∧
      (¬r = 0 → Wp program n rest (set (set f "difference" 0) "difference" 1) u fun r _ u => Ends Q r u) := by
    intro h
    refine head c.right c.fit.2.1 (T.ableBoth c.fit.2.2).2 fun r u wu tu e => ?_
    have cu := c.later wu tu
    refine ⟨fun q => ?_, fun _ => one h u cu wu.cost wu⟩
    obtain ⟨m1, hm, rm, cm⟩ := e q
    obtain ⟨f1, e1⟩ := c.fit.reduce F K (rr.refl _) rm c.fit.1 cm
    exact unfolds _ u t m1 ⟨cu.went, cu.top, cu.low, by simpa using cu.left, by simpa using hm, f1⟩
      wu.cost (Came.start rr |>.step rr (rr.refl _) rm e1) (by simp [b0.1]) (by simp [b0.2])
  have hL : f "leftName" = 0 → Runs program n "unfold_projection_head" [f "left"] v fun r u =>
      (r = 0 → Wp program n rest (set (set f "difference" 0) "left" (u.scalar "result")) u
        fun r _ u => Ends Q r u) ∧
      (¬r = 0 → Wp program n rest (set (set f "difference" 0) "difference" 2) u fun r _ u => Ends Q r u) := by
    intro h
    refine head c.left c.fit.1 (T.ableBoth c.fit.2.2).1 fun r u wu tu e => ?_
    have cu := c.later wu tu
    refine ⟨fun q => ?_, fun _ => two (fun h' => some ⟨h, h'⟩) u cu wu.cost wu⟩
    obtain ⟨m1, hm, rm, cm⟩ := e q
    obtain ⟨f1, e1⟩ := c.fit.reduce F K rm (rr.refl _) cm c.fit.2.1
    exact unfolds _ u m1 m ⟨cu.went, cu.top, cu.low, by simpa using hm, by simpa using cu.right, f1⟩
      wu.cost (Came.start rr |>.step rr rm (rr.refl _) e1) (by simp [b0.1]) (by simp [b0.2])
  have short := fun (h : f "leftName" = f "rightName") (h1 : ¬f "leftName" = 0) =>
    step_arguments (rest := fun p u => Wp program n rest (set (set (set f "difference" 0) "difference" 3) "head" p) u
      fun r _ u => Ends Q r u) P C F D dz c (hl h1) (h ▸ hr (h ▸ h1))
      (fun p u c k w => unfolds _ u t m (by simpa using c) k (.start rr) (fun _ => (hl h1).went w)
        (fun _ => (hr (h ▸ h1)).went w)) (fun u cu e => a _ (cu.result 1).went (cu.result 1).top (fun _ => e)
        (by simp))
  repeat' first
    | contradiction
    | (refine failed_before_spec fun r => ⟨fun _ => bb' (by assumption) (by assumption), fun _ => ?_⟩
       refine (short (by assumption) (by assumption)).mono fun _ _ e => e.mono fun _ _ e => ?_
       intros
       exact e)
    | (refine failed_before_spec fun r => ⟨fun _ => ?_, fun _ => bb' (by assumption) (by assumption)⟩
       refine (short (by assumption) (by assumption)).mono fun _ _ e => e.mono fun _ _ e => ?_
       intros
       exact e)
    | exact rr' (by assumption)
    | exact ll' (by assumption)
    | exact bb' (by assumption) (by assumption)
    | exact hR (by assumption)
    | exact hL (by assumption)
    | refine And.intro ?_ ?_
    | intro _

/-- The state after `delta_step` when there is nothing to unfold. -/
@[reducible] def nothing (u : State) (i j : Int) : State :=
  ⟨set (set (set u.scalar "leftTerm" i) "rightTerm" j) "result" 3, u.array⟩

/-- The real function `delta_step`: it finds an answer, or it leaves two other terms. -/
theorem delta_step_step (rr : Reduces R.rel) (P : Comparing R) (C : Congruent T) (F : Follows T)
    (K : Classified T) (D : ∀ k < n, Stepping T k) (dz : Defines R z) (zn : cost z ≤ 2 ^ 61)
    {i j t m v} (a : LeavesTerms T base B z t m Q) (c : Compares T base B z i j t m v)
    (paid : cost v + 2 ^ 31 ≤ cost z) : Runs program n "delta_step" [i, j] v Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_delta_step) rfl rfl ?_
    have go : ∀ f u, f "left" = i → f "right" = j → Compares T base B z i j t m u → cost u ≤ cost v →
        (f "leftName" ≠ 0 → Expandable u (f "leftName") t) →
        (f "rightName" ≠ 0 → Expandable u (f "rightName") m) →
        ¬(f "leftName" = 0 ∧ f "rightName" = 0) →
        Wp program n (stepRest 6) f u fun r _ u => Ends Q r u := fun f u h1 h2 c' k x y e =>
      step_choose rr P C F K (D n (by omega)) dz zn a (by rw [h1, h2]; exact c') (by omega) x y e
    have stop : ∀ u, Compares T base B z i j t m u → Q 0 (nothing u i j) := fun u c' => by
      have w1 := Went.terms (b := B) c'.went.inv i j
      have w2 := w1.trans (w1.inv.result (base := B) 3) (Int.le_refl _)
      have tp := c'.top
      refine a _ (c'.went.trans w2 c'.low) (by simpa using tp) (by simp) fun _ => ?_
      exact ⟨t, m, by simpa using w2.grow.holds c'.left, by simpa using w2.grow.holds c'.right, c'.fit, .start rr⟩
    rw [show f_delta_step.body = .seq (stepPart 0) (.seq (stepPart 1) (.seq (stepPart 2)
      (.seq (stepPart 3) (.seq (stepPart 4) (.seq (stepPart 5) (stepRest 6)))))) from rfl]
    generalize stepRest 6 = rest at go ⊢
    simp [stepPart, firstPart, dropParts, f_delta_step, binary, truth,
      show ∀ k, stepRest k = dropParts k f_delta_step.body from fun _ => rfl]
    have names : ∀ {l x} {s : State}, Holds s l x → Inv R s → ∀ {Q' : Int → State → Prop},
        (∀ r k, (r = 0 → Expandable s k x) → Q' r { s with scalar := set s.scalar "result" k }) →
        Runs program n "unfoldable" [l] s Q' := fun hd w _ h =>
      unfoldable_spec w.core hd fun r k e => h r k fun q => by
        obtain ⟨c, ls, vs, e1, e2, e3, rfl⟩ := e q
        exact ⟨ls, vs, e1, e2, e3⟩
    refine names c.left c.went.inv fun r k e => ?_
    have c1 := c.result k
    have w1 := c.went.inv.result (base := 0) k
    have rest2 : ∀ g : Frame, g "left" = i → g "right" = j → g "rightName" = 0 →
        (g "leftName" ≠ 0 → Expandable v (g "leftName") t) →
        Runs program n "unfoldable" [j] { v with scalar := set v.scalar "result" k } fun r u =>
          (r = 0 → (g "leftName" = 0 ∧ u.scalar "result" = 0 → Q 0 (nothing u i j)) ∧
            (¬(g "leftName" = 0 ∧ u.scalar "result" = 0) →
              Wp program n rest (set g "rightName" (u.scalar "result")) u fun r _ u => Ends Q r u)) ∧
          (¬r = 0 → (g "leftName" = 0 → Q 0 (nothing u i j)) ∧
            (¬g "leftName" = 0 → Wp program n rest g u fun r _ u => Ends Q r u)) := by
      intro g g1 g2 g3 g4
      refine names c1.right c1.went.inv fun r k' e' => ?_
      have c2 := c1.result k'
      have w2 := w1.trans (c1.went.inv.result (base := 0) k') (Int.le_refl _)
      refine ⟨fun q => ⟨fun _ => stop _ c2, fun q' => ?_⟩, fun _ => ⟨fun _ => stop _ c2, fun q' => ?_⟩⟩
      · exact go _ _ (by simpa using g1) (by simpa using g2) c2 w2.cost
          (by simpa using fun q => (g4 q).went w2)
          (by simpa using fun _ => (e' q).went (c1.went.inv.result (base := 0) k')) (by simpa using q')
      · exact go _ _ g1 g2 c2 w2.cost (fun q => (g4 q).went w2) (fun q => absurd g3 q)
          (fun q => q' q.1)
    have last : ∀ {g : Frame} {u : State}, Wp program n rest g u (fun r _ u => Ends Q r u) →
        Wp program n rest g u fun r _ u => match r with
          | .ret v => Q v u
          | .next => Q 1 u
          | _ => True := fun h => h.mono fun r _ u e => by cases r <;> exact e
    simp only [set_same]
    let g0 : Frame := set (set (set (set (set (fun _ => 0) "right" j) "left" i) "head" 0) "leftName" 0) "rightName" 0
    refine ⟨fun q => ?_, fun _ => ?_⟩
    · refine (rest2 (set g0 "leftName" k) (by simp [g0]) (by simp [g0]) (by simp [g0]) (by simpa using fun _ => e q)).mono
        fun r u ⟨x, y⟩ => ⟨fun q => ⟨fun h => ?_, fun h => ⟨fun h' => ?_, fun h' => ?_⟩⟩,
          fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact last ((x q).2 (by simpa using fun h' => absurd h' h))
      · exact (x q).1 (by simpa using ⟨h, h'⟩)
      · exact last ((x q).2 (by simpa using fun _ => h'))
      · exact last ((y q).2 (by simpa using h))
      · exact (y q).1 (by simpa using h)
    · refine (rest2 g0 (by simp [g0]) (by simp [g0]) (by simp [g0]) (by simp [g0])).mono
        fun r u ⟨x, y⟩ => ⟨fun q => ⟨fun h => ?_, fun h => ?_⟩, fun q => ?_⟩
      · exact (x q).1 (by simpa [g0] using h)
      · exact last ((x q).2 (by simpa [g0] using h))
      · exact (y q).1 (by simp [g0])

/-- The real function `delta_equal`: one unit of fuel pays for each pass of its loop. -/
theorem delta_equal_step (rr : Reduces R.rel) (P : Comparing R) (C : Congruent T) (F : Follows T)
    (K : Classified T) (N : Naturals T) (D : ∀ k < n, Stepping T k) (he : ∀ k < n, EqualSpec T k)
    (hn : ∀ k < n, StepSpec R "reduce_natural" [] k) : DeltaSpec T n := by
  intro s i j t m Q w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_delta_equal) rfl rfl ?_
    simp [f_delta_equal, binary, truth]
    refine wp_loop (fun f u => ∃ t' m', Compares T (s.scalar "stackTop") (s.scalar "stackTop") s
      (f "left") (f "right") t' m' u ∧ (T.same t' m' → T.same t m))
      ⟨t, m, ⟨.refl w, rfl, Int.le_refl _, by simpa using ht, by simpa using hm, ft⟩, id⟩ ?_
    rintro k f u kn ⟨t1, m1, c, k1⟩
    have num := c.went.inv.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n3 := num.cost
    have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
    simp [binary, truth]
    refine spend_spec n1 (by omega) fun fu => ?_
    change Runs program k "offset_equal" [f "left", f "right"] (spent u) _
    have q1 := soft_spent c.went.inv.core c.went.inv.tables
    have cx : cost (spent u) + 2 ^ 32 = cost u := by simp [cost, spent]; omega
    have w1 : Went R (s.scalar "stackTop") u (spent u) := q1.went c.went.inv
      ⟨by simp [spent]; omega, by simp [spent]; omega, by omega, by simpa [spent] using num.stack⟩
      (fun _ _ => rfl) (by omega)
    have yt : (spent u).scalar "stackTop" = u.scalar "stackTop" := by simp [spent]
    generalize spent u = y at cx w1 yt ⊢
    have ty : y.scalar "stackTop" = s.scalar "stackTop" := by
      rw [← c.top]; exact yt
    have c1 : Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 y :=
      ⟨.refl w1.inv, ty, Int.le_refl _, w1.grow.holds c.left, w1.grow.holds c.right, c.fit⟩
    have dy := (df.went c.went).went w1
    have less : ∀ l < k, l < n + 1 := fun l hl => by omega
    have near : ∀ {v}, Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 v →
        Compares T (s.scalar "stackTop") (s.scalar "stackTop") u (f "left") (f "right") t1 m1 v :=
      fun c' => ⟨w1.trans c'.went (Int.le_refl _), c'.top, c'.low, c'.left, c'.right, c'.fit⟩
    have fin : ∀ {v} (r : Int), Went R (s.scalar "stackTop") y v →
        v.scalar "stackTop" = s.scalar "stackTop" → (r = 1 → T.same t1 m1) → (r = 1 ∨ r = 2) →
        Q 0 { v with scalar := set v.scalar "result" r } := fun {v} r w' t' e o => by
      have w2 := (c.went.trans (w1.trans w' (Int.le_refl _)) (Int.le_refl _)).trans
        ((w'.inv).result (base := s.scalar "stackTop") r) (Int.le_refl _)
      refine h _ _ w2 (by simpa using t') (by simpa using fun q => k1 (e q)) ?_
      simp; omega
    refine offset_equal_step N (fun l hl => he l (less l hl)) dy c1 fun v cv ev ov => ?_
    refine ⟨fun q => ?_, fun _ => ?_⟩
    · exact h _ _ (c.went.trans (near cv).went (Int.le_refl _)) cv.top (fun q => k1 (ev q))
        fun _ _ => by omega
    have step : ∀ v, Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 v →
        Runs program k "delta_step" [f "left", f "right"] v fun _ x =>
        (x.scalar "result" = 3 → Q 0 { x with scalar := set x.scalar "result" 0 }) ∧
        (¬x.scalar "result" = 3 → (¬x.scalar "result" = 0 → Q 0 x) ∧ (x.scalar "result" = 0 →
          ∃ t' m', Compares T (s.scalar "stackTop") (s.scalar "stackTop") s (x.scalar "leftTerm")
            (x.scalar "rightTerm") t' m' x ∧ (T.same t' m' → T.same t m))) := by
      intro v cv
      refine delta_step_step rr P C F K (fun l hl => D l (less l hl)) (df.went c.went) n3 ?_ (near cv)
        (by have := cv.went.cost; omega)
      intro x wx tx e1 e2
      have wsx := c.went.trans wx (Int.le_refl _)
      refine ⟨fun q => ?_, fun _ => ⟨fun q => ?_, fun q => ?_⟩⟩
      · obtain ⟨t2, m2, h1, h2, f2, k2⟩ := e2 (by omega)
        have w0 := wx.inv.result (base := s.scalar "stackTop") 0
        exact h _ _ (wsx.trans w0 (Int.le_refl _)) (by simpa using tx) (by simp) fun _ _ =>
          ⟨t2, m2, by simpa using w0.grow.holds h1, by simpa using w0.grow.holds h2, f2, fun q => k1 (k2.back q)⟩
      · refine h _ _ wsx tx (fun q => k1 (e1 q)) fun q1 q2 => ?_
        obtain ⟨t2, m2, h1, h2, f2, k2⟩ := e2 q1
        exact ⟨t2, m2, h1, h2, f2, fun q => k1 (k2.back q)⟩
      · obtain ⟨t2, m2, h1, h2, f2, k2⟩ := e2 (by omega)
        exact ⟨t2, m2, ⟨wsx, tx, Int.le_refl _, h1, h2, f2⟩, fun q => k1 (k2.back q)⟩
    have last : ∀ {a b t2 m2 v}, Went R (s.scalar "stackTop") y v →
        v.scalar "stackTop" = s.scalar "stackTop" → Holds v a t2 → Holds v b m2 → Fit T t2 m2 →
        (T.same t2 m2 → T.same t1 m1) → Runs program k "equal" [a, b] v fun r x =>
          (r = 0 → Q 0 { x with scalar := set x.scalar "result" 1 }) ∧
          (¬r = 0 → Q 0 { x with scalar := set x.scalar "result" 2 }) := fun wv tv ha hb f2 k2 => by
      refine he k (by omega) wv.inv (dy.went wv) ha hb f2.1 f2.2.1 f2.2.2 fun r x wx tx e => ?_
      have w3 := wv.trans wx (by omega)
      exact ⟨fun q => fin 1 w3 (tx.trans tv) (fun _ => k2 (e q)) (by omega),
        fun _ => fin 2 w3 (tx.trans tv) (by omega) (by omega)⟩
    have second : ∀ v, Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 v →
        Runs program k "reduce_natural" [f "right"] v fun r x =>
          (r = 0 → Runs program k "equal" [f "left", x.scalar "result"] x fun r x =>
            (r = 0 → Q 0 { x with scalar := set x.scalar "result" 1 }) ∧
            (¬r = 0 → Q 0 { x with scalar := set x.scalar "result" 2 })) ∧
          (¬r = 0 → Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 x) := by
      intro v cv
      refine hn k (by omega) cv.went.inv (dy.went cv.went) cv.right cv.fit.2.1 (T.ableBoth cv.fit.2.2).2 fun r x wx tx e => ?_
      have cx := cv.later wx tx
      refine ⟨fun q => ?_, fun _ => cx⟩
      obtain ⟨m2, hm2, r2, cl2⟩ := e q
      obtain ⟨f2, k2⟩ := cv.fit.reduce F K (rr.refl _) r2 cv.fit.1 cl2
      exact last cx.went cx.top cx.left hm2 f2 k2
    have first : Runs program k "reduce_natural" [f "left"] v fun r x =>
          (r = 0 → Runs program k "equal" [x.scalar "result", f "right"] x fun r x =>
            (r = 0 → Q 0 { x with scalar := set x.scalar "result" 1 }) ∧
            (¬r = 0 → Q 0 { x with scalar := set x.scalar "result" 2 })) ∧
          (¬r = 0 → Compares T (s.scalar "stackTop") (s.scalar "stackTop") y (f "left") (f "right") t1 m1 x) := by
      refine hn k (by omega) cv.went.inv (dy.went cv.went) cv.left cv.fit.1 (T.ableBoth cv.fit.2.2).1 fun r x wx tx e => ?_
      have cx := cv.later wx tx
      refine ⟨fun q => ?_, fun _ => cx⟩
      obtain ⟨m2, hm2, r2, cl2⟩ := e q
      obtain ⟨f2, k2⟩ := cv.fit.reduce F K r2 (rr.refl _) cl2 cv.fit.2.1
      exact last cx.went cx.top hm2 cx.right f2 k2
    intros
    refine ⟨fun _ => step v cv, fun _ => ?_⟩
    intros
    refine ⟨fun _ => ?_, fun _ => step v cv⟩
    refine first.mono fun r x e => ⟨e.1, fun q => ?_⟩
    exact (second x (e.2 q)).mono fun r x e => ⟨e.1, fun q => step x (e.2 q)⟩

end Lanoda.Shell
