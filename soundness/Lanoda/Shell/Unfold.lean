import Lanoda.Shell.Constant
namespace Lanoda.Shell
open Kernel

theorem applied_inj {h k : Term} : ∀ {vs ws : List Term}, h.isApp = false → k.isApp = false →
    applied h vs = applied k ws → h = k ∧ vs = ws
  | [], [], _, _, e => ⟨e, rfl⟩
  | [], _ :: _, x, _, e => by simp only [applied, List.foldr_nil, List.foldr_cons] at e; subst e; simp [Term.isApp] at x
  | _ :: _, [], _, y, e => by simp only [applied, List.foldr_nil, List.foldr_cons] at e; subst e; simp [Term.isApp] at y
  | a :: vs, b :: ws, x, y, e => by
    simp only [applied, List.foldr_cons, Term.app.injEq] at e
    obtain ⟨p, q⟩ := applied_inj x y e.1
    exact ⟨p, by rw [q, e.2]⟩

/-- Equal terms up to levels are equal in the typing theory. -/
theorem Like.conv {E m t} (l : Like m t) : ∀ {e}, Reads t e → ∃ x, Reads m x ∧ Conv E e x := by
  induction l with
  | refl a => exact fun r => ⟨_, r, .refl _⟩
  | sort q => intro e r; cases r; exact ⟨_, .sort _, .sort fun v => (q.1 v).symm⟩
  | @const ls ms c q =>
    intro e r; cases r
    exact ⟨_, .const _ _, .symm (.const _ q.equiv)⟩
  | app _ _ x y =>
    intro e r; cases r with
    | app a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .app a b, .app c d⟩
  | lam _ _ x y =>
    intro e r; cases r with
    | lam a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .lam a b, .lam c d⟩
  | pi _ _ x y =>
    intro e r; cases r with
    | pi a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .pi a b, .pi c d⟩
  | letE _ _ _ x y z =>
    intro e r; cases r with
    | letE a b q =>
      obtain ⟨_, a, c⟩ := x a
      obtain ⟨_, b, d⟩ := y b
      obtain ⟨_, q, f⟩ := z q
      exact ⟨_, .letE a b q, .letE c f d⟩
  | proj _ _ _ => intro e r; cases r

theorem Reads.instLevels {t e} (g : Nat → Level) (r : Reads t e) :
    Reads (t.instLevels g) (e.inst g) := by
  induction r with
  | var n => exact .var n
  | sort l => exact .sort _
  | const c ls => exact .const c _
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z

/-- The value of a constant follows the delta rule of the typing theory. -/
theorem constant_value_conv {E : Env} {c : Nat} {k v t m ls} (ek : E c = some k)
    (ev : k.value = some v) (r : Reads t v) (l : Like m (t.instLevels (assign k.params ls))) :
    ∃ x, Reads m x ∧ Conv E (.const c ls) x := by
  obtain ⟨x, a, b⟩ := l.conv (E := E) (r.instLevels _)
  exact ⟨x, a, (Conv.delta ls ek ev).trans b⟩

theorem Holds.const_of {s i t} (h : Holds s i t) (e : tagOf s i = 3) : ∃ ls,
    t = .const (s.array "nodeLeft" i) ls ∧ Lists s (s.array "nodeRight" i) ls := by
  cases h with
  | const v e x y => exact ⟨_, by rw [x], y⟩
  | _ => simp_all

/-- The real function `unfoldable` finds a visible definition or theorem at the head. -/
theorem unfoldable_spec {n s i t} {Q : Int → State → Prop} (hs : Core s) (hd : Holds s i t)
    (h : ∀ r j, (r = 0 → ∃ c ls vs, t = applied (.const c ls) vs ∧ Visible s c ∧
        (s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3) ∧ j = c) →
      Q r { s with scalar := set s.scalar "result" j }) :
    Runs program n "unfoldable" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unfoldable) rfl rfl ?_
    simp [f_unfoldable, binary, truth]
    refine head_of_spec hs hd fun j m vs dm na e => ?_
    simp
    have no : Q 1 { s with scalar := set s.scalar "result" j } := h 1 j (by omega)
    have go : tagOf s j = 3 → (s.array "constantKind" (s.array "nodeLeft" j) = 2 ∨
        s.array "constantKind" (s.array "nodeLeft" j) = 3) →
        Runs program n "visible" [s.array "nodeLeft" j] { s with scalar := set s.scalar "result" j }
          fun r u => (r = 0 → Q 0 { u with scalar := set u.scalar "result" (s.array "nodeLeft" j) }) ∧
            (¬r = 0 → Q 1 u) := fun a k => by
      obtain ⟨ls, x, _⟩ := dm.const_of a
      refine visible_spec fun r v => ⟨fun z => ?_, fun _ => no⟩
      rw [set_set]
      refine h 0 _ fun _ => ⟨_, ls, vs, by rw [← e, x], ?_, k, rfl⟩
      simpa [Visible] using v z
    intros
    refine ⟨fun a => ?_, fun _ => no⟩
    intros
    refine ⟨fun k => go a (.inl k), fun _ => ?_⟩
    intros
    exact ⟨fun k => go a (.inr k), fun _ => no⟩

/-- The state after `unfold`. -/
structure Unfolds (s t : State) (m : Term) : Prop where
  calm : Core t ∧ Tables t ∧ Zeroed t
  grow : Grow s t
  outside : Outside ("stack" :: unfoldNames ++ storeNames) ("stackTop" :: storeCounts ++
    ["walkEpoch", "walkBase", "walkCount", "walkLevel", "walkReversed"]) s t
  top : t.scalar "stackTop" = s.scalar "stackTop"
  low : ∀ j < s.scalar "stackTop", t.array "stack" j = s.array "stack" j
  stamps : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + 3
  cache : Unfolded t
  holds : Holds t (t.scalar "result") m

/-- The real function `unfold` does one delta step, and the beta steps that follow. -/
theorem unfold_spec {n s i c ls us v vs} {Q : Int → State → Prop} (w : Calm s)
    (ep : s.scalar "walkEpoch" < 2 ^ 61) (hu : Unfolded s)
    (hd : Holds s i (applied (.const c ls) vs)) (e : Entry s "constantValue" c us v)
    (room : 0 ≤ s.scalar "stackTop" ∧
      s.scalar "stackTop" ≤ 2 ^ 28)
    (h : ∀ u ds b ws xs, Like (lams ds b) (v.instLevels (assign us ls)) → vs = ws ++ xs →
      ds.length = xs.length → Unfolds s u (applied (b.fill xs 0) ws) → Q 0 u) :
    Runs program n "unfold" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unfold) rfl rfl ?_
    simp [f_unfold, binary, truth]
    refine unwind_spec (vs := []) (base := s.scalar "stackTop") w.core w.tables
      ⟨by simp, fun _ h => by simp at h, by simp; omega⟩ hd (by simpa using room.2)
      fun a m new na lo _ ca ta pa da nm ea => ?_
    obtain ⟨rfl, rfl⟩ := applied_inj nm rfl (by simpa [applied] using ea)
    simp only [List.nil_append] at pa
    have nk := na.keep w.core w.tables
    have ga := na.grow w.core.levels
    have ap := na.arrays
    have ws1 : a.scalar "walkEpoch" = s.scalar "walkEpoch" := na.scalars _ (by decide) (by decide)
    have wa : Calm a := ⟨ca, ta, fun x => by rw [ap _ (by decide)]; exact w.zeroed x,
      by rw [ap _ (by decide), ws1]; exact w.stamps, by rw [ws1]; exact w.epoch⟩
    have ha : Unfolded a := fun j hj => by
      rw [ap _ (by decide), na.scalars _ (by decide) (by decide)] at hj
      obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := hu j hj
      refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
      · rw [ap _ (by decide)]; exact y1.grow ga (ap _ (by decide)) (ap _ (by decide))
      · rw [ap _ (by decide)]; exact ga.lists y2
      · rw [ap _ (by decide)]; exact ga.holds y3
    obtain ⟨e1, e2⟩ : a.array "nodeLeft" (a.scalar "result") = c ∧
        Lists a (a.array "nodeRight" (a.scalar "result")) ls := by
      cases da; exact ⟨by assumption, by assumption⟩
    intros
    rw [e1]
    refine constant_value_spec wa ha (e.grow ga (ap _ (by decide)) (ap _ (by decide))) e2
      fun b m ub lb => ?_
    have eb := ub.epoch
    have pb : Pile b (s.scalar "stackTop") new := by
      refine ⟨by rw [ub.outside.scalars _ (by decide)]; exact pa.top, fun j hj => ?_, pa.range⟩
      rw [ub.outside.arrays _ (by decide)]; exact ub.grow.holds (pa.value j hj)
    refine contract_spec ub.calm.1 ub.calm.2.1 pb ub.holds ub.stamps
      ⟨by have := w.epoch; omega, by omega⟩ fun d ds body ws xs e3 e4 e5 pd => ?_
    refine rebuild_spec pd.core pd.tables pd.pile pd.holds fun f pf _ => ?_
    have ar : ∀ x, x ∉ "stack" :: unfoldNames ++ storeNames → f.array x = s.array x := fun x hx => by
      simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at hx
      rw [pf.outside.arrays x (by simp [hx]), pd.outside.arrays x (by simp [hx]),
        ub.outside.arrays x (by simp [hx]), ap x hx.1]
    have sc : ∀ x, x ∉ "stackTop" :: storeCounts ++ ["walkEpoch", "walkBase", "walkCount",
        "walkLevel", "walkReversed"] → f.scalar x = s.scalar x := fun x hx => by
      rw [pf.outside.scalars x hx, pd.outside.scalars x hx]
      simp only [List.cons_append, List.mem_cons, List.mem_append, not_or, storeCounts] at hx
      rw [ub.outside.scalars x (by simp [storeCounts, hx]), na.scalars x hx.1 hx.2.1]
    have gb := pd.grow.trans pf.grow
    have uf : ∀ x ∈ ["unfoldStamp", "unfoldName", "unfoldLevels", "unfoldResult", "constantLevels",
        "constantValue", "levelValue"], f.array x = b.array x := fun x hx => by
      have : x ∉ storeNames := by revert x; decide
      rw [pf.outside.arrays x this, pd.outside.arrays x this]
    refine h f ds body ws xs (e3 ▸ lb) e4 e5 ⟨⟨pf.core, pf.tables, fun x => ?_⟩,
      (ga.trans ub.grow).trans gb, ⟨ar, sc⟩, by simpa using pf.pile.top, fun j hj => ?_,
      pf.stamps (pd.stamps ub.stamps), ?_, fun j hj => ?_, pf.holds⟩
    · rw [uf _ (by decide)]; exact ub.calm.2.2 x
    · rw [pf.outside.arrays "stack" (by decide), pd.outside.arrays "stack" (by decide),
        ub.outside.arrays "stack" (by decide)]
      exact lo j hj
    · have := pd.epoch; have := pf.epoch; omega
    · rw [uf _ (by decide), pf.outside.scalars _ (by decide), pd.outside.scalars _ (by decide)] at hj
      obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := ub.cache j hj
      refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
      · rw [uf _ (by decide)]; exact y1.grow gb (uf _ (by decide)) (uf _ (by decide))
      · rw [uf _ (by decide)]; exact gb.lists y2
      · rw [uf _ (by decide)]; exact gb.holds y3

/-- The result of `unfold` is equal to its argument in the typing theory. -/
theorem unfold_conv {E : Env} {c : Nat} {k v t ls ds b ws xs e} (ek : E c = some k)
    (ev : k.value = some v) (r : Reads t v)
    (l : Like (lams ds b) (t.instLevels (assign k.params ls))) (len : ds.length = xs.length)
    (closed : ∀ x ∈ xs, x.bound = 0) (re : Reads (applied (.const c ls) (ws ++ xs)) e) :
    ∃ y, Reads (applied (b.fill xs 0) ws) y ∧ Conv E e y := by
  obtain ⟨x, rx, cx⟩ := applied_conv (E := E) (ws ++ xs) (u := lams ds b) re fun y ry => by
    cases ry; exact constant_value_conv ek ev r l
  obtain ⟨y, ry, cy⟩ := contract_conv (E := E) ws _ rfl len closed rx
  exact ⟨y, ry, cx.trans cy⟩

end Lanoda.Shell
