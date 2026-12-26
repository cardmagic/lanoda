import Lanoda.Shell.Telescope
namespace Lanoda.Shell
open Kernel

/-- The real function `list_length`. The length wraps at `2 ^ 63`. -/
theorem list_length_spec {n s p ls} {Q : Int → State → Prop} (hl : Lists s p ls)
    (small : (ls.length : Int) < 2 ^ 62)
    (h : Q 0 { s with scalar := set s.scalar "result" ls.length }) :
    Runs program n "list_length" [p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_list_length) rfl rfl ?_
    simp [f_list_length, binary, truth]
    refine wp_loop (fun f t => t = s ∧ ∃ rest, Lists s (f "list") rest ∧
      f "length" + rest.length = ls.length ∧ 0 ≤ f "length")
      ⟨rfl, ls, by simpa using hl, by simp, by simp⟩ ?_
    rintro m f t _ ⟨rfl, rest, lr, e, pos⟩
    simp [binary, truth]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [lr.none z] at e
      simp at e
      rw [e]; exact h
    · obtain ⟨l, ks, rfl, _, _, dr⟩ := lr.some z
      simp only [List.length_cons] at e
      have w : wrap (f "length" + 1) = f "length" + 1 := wrap_small (by omega) (by omega)
      intros
      rw [w]
      exact ⟨ks, dr, by omega, by omega⟩

/-- The real function `push`. -/
theorem push_spec {n s v} {Q : Int → State → Prop}
    (top : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" < 2 ^ 62)
    (h : Q 0 { scalar := set s.scalar "stackTop" (s.scalar "stackTop" + 1),
               array := set s.array "stack" (setAt (s.array "stack") (s.scalar "stackTop") v) }) :
    Runs program n "push" [v] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push) rfl rfl ?_
    have w : wrap (s.scalar "stackTop" + 1) = s.scalar "stackTop" + 1 :=
      wrap_small (by omega) (by omega)
    simp [f_push, binary, w]
    intros
    exact h

/-- The real function `make_projection`. -/
theorem make_projection_spec {R n s i e a b} {Q : Int → State → Prop} (w : Memo R s)
    (hd : Holds s i e) (hb : 0 ≤ b ∧ b < 2 ^ 60)
    (h : ∀ t, Memo R t → Step s t → Holds t (t.scalar "result") (.proj a b e) → Q 0 t) :
    Runs program n "make_projection" [a, b, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_projection) rfl rfl ?_
    simp [f_make_projection]
    refine memo_pair w fun t wt mt pt x y => ?_
    refine memo_node wt (.proj (mt.grow.holds hd) pt (by rw [y]; exact hb)) fun u wu mu hu => ?_
    rw [x, y] at hu
    exact h u wu (mt.trans mu) hu

/-- The real function `level_never_zero` accepts only levels that are never zero. -/
theorem level_never_zero_spec {n s i l} {Q : Int → State → Prop} (hs : Store s) (hz : Zeroed s)
    (one : Den s (s.scalar "oneLevel") (.succ .zero)) (hd : Den s i l)
    (f0 : 0 ≤ s.scalar "fuel") (f1 : s.scalar "fuel" ≤ 2 ^ 62)
    (h : ∀ r t, After s t → (r = 0 → ∀ v, l.eval v ≠ 0) → Q r t) :
    Runs program n "level_never_zero" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_never_zero) rfl rfl ?_
    simp [f_level_never_zero, binary, truth]
    refine (level_specs n).1 hs hz one hd (by unfold Room; omega) fun r t k q =>
      ⟨fun z => h 0 t k fun _ v e => ?_, fun z => h 1 t k (by omega)⟩
    have := q z v
    simp [Level.eval, e] at this

theorem Compared.trans {s t u} (h : Compared s t) (k : Compared t u) : Compared s u :=
  ⟨k.store, k.cached, fun i l d => k.keep i l (h.keep i l d),
    fun a m => (k.arrays a m).trans (h.arrays a m), fun x m => (k.scalars x m).trans (h.scalars x m),
    k.fuel.1, Int.le_trans k.fuel.2 h.fuel.2⟩

theorem Compared.lists {s t p ls} (h : Compared s t) (l : Lists s p ls) : Lists t p ls := by
  have e1 := h.arrays "pairFirst" (by decide)
  have e2 := h.arrays "pairSecond" (by decide)
  have e3 := h.scalars "pairCount" (by decide)
  induction l with
  | nil => exact .nil
  | cons p d _ ih =>
    exact .cons (by rwa [Paired, e3]) (by rw [e1]; exact h.keep _ _ d) (by rw [e2]; exact ih)

/-- The real function `equal_level_lists` accepts only equivalent lists. -/
theorem equal_level_lists_spec {n s i j as bs} {Q : Int → State → Prop} (hs : Store s)
    (hz : Zeroed s) (hc : Cached s) (ha : Lists s i as) (hb : Lists s j bs)
    (f0 : 0 ≤ s.scalar "fuel") (f1 : s.scalar "fuel" ≤ 2 ^ 62)
    (h : ∀ r t, Compared s t → (r = 0 → LevelsEquiv as bs) → Q r t) :
    Runs program n "equal_level_lists" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_level_lists) rfl rfl ?_
    simp [f_equal_level_lists, binary, truth]
    refine wp_loop (fun f t => Compared s t ∧ ∃ xs ys, Lists t (f "left") xs ∧
      Lists t (f "right") ys ∧ (LevelsEquiv xs ys → LevelsEquiv as bs))
      ⟨⟨hs, hc, fun _ _ d => d, fun _ _ => rfl, fun _ _ => rfl, f0, Int.le_refl _⟩,
        as, bs, by simpa using ha, by simpa using hb, id⟩ ?_
    rintro m f t _ ⟨k, xs, ys, lx, ly, e⟩
    simp [binary, truth]
    refine ⟨fun z => h 0 t k fun _ => e ?_, fun _ => ⟨fun _ => h 1 t k (by omega), fun z1 =>
      ⟨fun _ => h 1 t k (by omega), fun z2 => ?_⟩⟩⟩
    · rw [lx.unique (z ▸ ly)]; exact levels_refl _
    · obtain ⟨x, xr, rfl, _, dx, rx⟩ := lx.some z1
      obtain ⟨y, yr, rfl, _, dy, ry⟩ := ly.some z2
      have zt : Zeroed t := fun q => by rw [k.arrays "levelValue" (by decide)]; exact hz q
      intros
      refine equal_levels_spec k.store zt k.cached dx dy k.fuel.1 (by have := k.fuel.2; omega)
        fun r u ku q => ⟨fun z => ?_, fun _ => h 1 u (k.trans ku) (by omega)⟩
      intros
      rw [ku.arrays "pairSecond" (by decide)]
      exact ⟨k.trans ku, xr, ku.lists rx, yr, ku.lists ry, fun w => e (.cons (q z) w)⟩

end Lanoda.Shell
