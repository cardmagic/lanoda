import Lanoda.Shell.Occurs
/-! The small functions that `check_inductive` calls. -/
namespace Lanoda.Shell
open Kernel

/-- `family_prefix` removes `c` arguments. With the result 0, the term has at least `c` arguments. -/
theorem family_prefix_spec {n s i t} {c : Nat} {Q : Int → State → Prop} (hs : Store s) (hd : Holds s i t) (small : c < 2 ^ 60)
    (no : Q 1 s)
    (yes : ∀ j m vs, vs.length = c → applied m vs = t → Holds { s with scalar := set s.scalar "result" j } j m →
      Q 0 { s with scalar := set s.scalar "result" j }) :
    Runs program n "family_prefix" [i, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_family_prefix) rfl rfl ?_
    simp [f_family_prefix, binary, truth]
    refine wp_loop (fun f u => u = s ∧ ∃ m vs, vs.length ≤ c ∧ f "count" = (c : Int) - vs.length ∧
      Holds s (f "term") m ∧ applied m vs = t) ⟨rfl, t, [], by simp, by simp, by simpa using hd, rfl⟩ ?_
    rintro k f u _ ⟨rfl, m, vs, le, fc, du, eu⟩
    simp [binary, truth, fc]
    refine ⟨fun z => yes _ m vs (by omega) eu (((near_result u _).grow hs).holds du), fun z => ?_⟩
    intros
    refine ⟨fun e => ?_, fun _ => no⟩
    obtain ⟨g, a, rfl, dg, da⟩ := du.app_of e
    intros
    exact ⟨g, vs ++ [a], by simp; omega, by rw [wrap_small (by omega) (by omega)]; simp; omega, dg, by simpa [applied] using eu⟩

/-- `result_has_index` gives 0 only when one of the last `c` arguments is the node `l`. -/
theorem result_has_index_spec {n s i l t v} {c : Nat} {Q : Int → State → Prop} (hd : Holds s i t) (hl : Holds s l v)
    (small : c < 2 ^ 60) (no : Q 1 s) (yes : ∀ m vs, applied m vs = t → v ∈ vs → vs.length ≤ c → Q 0 s) (args : ∃ m vs, applied m vs = t ∧ vs.length = c) :
    Runs program n "result_has_index" [i, c, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_result_has_index) rfl rfl ?_
    simp [f_result_has_index, binary, truth]
    refine wp_loop (fun f u => u = s ∧ f "local" = l ∧ ∃ m vs, vs.length ≤ c ∧ f "count" = (c : Int) - vs.length ∧
      Holds s (f "type") m ∧ applied m vs = t ∧ ∃ m' ws, applied m' ws = m ∧ ws.length + vs.length = c)
      ⟨rfl, by simp, t, [], by simp, by simp, by simpa using hd, rfl, by simpa using args⟩ ?_
    rintro k f u _ ⟨rfl, fl, m, vs, le, fc, du, eu, m', ws, ew, lw⟩
    simp [binary, truth, fc, fl]
    refine ⟨fun _ => no, fun z => ?_⟩
    cases ws with
    | nil => simp at lw; omega
    | cons a ws =>
      have ew' : m = .app (applied m' ws) a := ew.symm
      subst ew'
      cases du with
      | app _ _ dg da =>
        intros
        refine ⟨fun e => ?_, fun _ => ?_⟩
        · rw [e] at da
          obtain rfl := da.unique hl
          exact yes (applied m' ws) (vs ++ [a]) (by simpa [applied] using eu) (by simp) (by simp at lw ⊢; omega)
        · intros
          exact ⟨_, vs ++ [a], by simp; omega, by rw [wrap_small (by omega) (by omega)]; simp; omega, dg,
            by simpa [applied] using eu, m', ws, rfl, by simp at lw ⊢; omega⟩

/-- `apply_stack` applies a term to the values on the stack. -/
theorem apply_stack_step {R : Setting} {n s i t b} {vs : List Term} {Q : Int → State → Prop} (w : Inv R s) (hd : Holds s i t)
    (val : ∀ k (h : k < vs.length), Holds s (s.array "stack" (b + k)) vs[k]) (lo : 0 ≤ b)
    (top : b + vs.length ≤ s.scalar "stackTop")
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (applied t vs.reverse) → Q 0 u) :
    Runs program n "apply_stack" [i, b, vs.length] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have n4 := w.numbers.stack
    refine runs_succ (k := f_apply_stack) rfl rfl ?_
    simp [f_apply_stack]
    have c0 := (Calmly.refl w).result i
    refine wp_loop (fun f v => f "base" = b ∧ f "count" = vs.length ∧ ∃ k : Nat, k ≤ vs.length ∧ f "index" = k ∧
      Calmly R s v ∧ Holds v (v.scalar "result") (applied t (vs.take k).reverse))
      ⟨by simp, by simp, 0, by simp, by simp, c0, by simpa [applied] using c0.1.grow.holds hd⟩ ?_
    rintro m f v _ ⟨fb, fc, k, le, fi, cv, hv⟩
    simp [binary, truth, fb, fc, fi]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl : k = vs.length := by omega
      rw [List.take_length] at hv
      exact h v cv hv
    · rw [wrap_small (by omega) (by omega)]
      intros
      have hx : Holds v (v.array "stack" (b + k)) vs[k] := by
        rw [cv.1.low _ (by omega)]; exact cv.1.grow.holds (val k z)
      refine cell_step cv.1.inv (.app hv hx) fun x cx hx => ?_
      refine ⟨k + 1, by omega, by rw [wrap_small (by omega) (by omega)]; simp, cv.trans cx, ?_⟩
      rw [List.take_succ_eq_append_getElem z, List.reverse_append]
      exact hx

/-- A pair of a level and a list of levels. -/
theorem levels_step {R : Setting} {n s i p l ls} {Q : Int → State → Prop} (w : Inv R s) (dl : Den s i l) (ds : Lists s p ls)
    (h : ∀ u, Calmly R s u → Lists u (u.scalar "result") (l :: ls) → Q 0 u) :
    Runs program n "make_pair" [i, p] s Q := by
  refine pair_step w.core w.tables fun u cu tu mu ku pu x y => ?_
  have st := mu.step
  have num := w.numbers
  have y1 : u.scalar "stackTop" = s.scalar "stackTop" := st.outside.scalars _ (by decide)
  have y2 : u.scalar "walkEpoch" = s.scalar "walkEpoch" := st.outside.scalars _ (by decide)
  have y3 : u.scalar "fuel" = s.scalar "fuel" := st.outside.scalars _ (by decide)
  have ys : u.array "stack" = s.array "stack" := st.outside.arrays _ (by decide)
  have cy : cost u = cost s := by simp only [cost, y2, y3]
  have so : Soft s u := ⟨cu, tu, st.grow, ⟨fun a m => st.outside.arrays a fun e => m (by simp [quietNames, e]),
    fun a m => st.outside.scalars a fun e => m ((by decide : ∀ x ∈ storeCounts, x ∈ quietCounts) a e)⟩,
    fun q => by rw [ku _ (by decide), y2]; exact q⟩
  exact h u ⟨so.went w ⟨by rw [y3]; exact num.fuel, by rw [y2]; exact num.epoch, by rw [cy]; exact num.cost,
      by rw [y1]; exact num.stack⟩ (fun j _ => by rw [ys]) (Int.le_of_eq cy), y1⟩
    (.cons pu (by rw [x]; exact st.grow.level _ _ dl) (by rw [y]; exact st.grow.lists ds))

theorem level_step {R : Setting} {n s} {k : Nat} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ u, Calmly R s u → Den u (u.scalar "result") (.param k) → Q 0 u) :
    Runs program n "make_level" [5, k, 0] s Q := by
  refine make_level_spec w.core.levels .param fun v a b c e => ?_
  have bt : Built s v (.param k) := ⟨a, b, c, e.means⟩
  have q := soft_built bt w.core w.tables
  have num := w.numbers
  have sc : ∀ x ∈ ["stackTop", "walkEpoch"], v.scalar x = s.scalar x := fun x hx => bt.outside.scalars x (by revert hx x; decide)
  have ec : cost v = cost s := by simp only [cost, sc "walkEpoch" (by decide), c]
  exact h v ⟨(Went.refl w).paid q ⟨by rw [c]; exact num.fuel, by rw [sc _ (by decide)]; exact num.epoch, by rw [ec]; exact num.cost,
    by rw [sc _ (by decide)]; exact num.stack⟩ (fun _ _ => by rw [bt.outside.arrays _ (by decide)]) (Int.le_of_eq ec), sc _ (by decide)⟩ e

/-- `parameter_levels` gives the universe parameters as levels, in the same order. -/
theorem parameter_levels_step {R : Setting} : ∀ {n s p ns} {Q : Int → State → Prop}, Inv R s → Names s p ns →
    (∀ u, Calmly R s u → Lists u (u.scalar "result") (ns.map .param) → Q 0 u) →
    Runs program n "parameter_levels" [p] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s p ns Q w nm h
    refine runs_succ (k := f_parameter_levels) rfl rfl ?_
    simp [f_parameter_levels, binary, truth]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl := nm.none z
      exact h _ ((Calmly.refl w).result 0) (by simpa using .nil)
    · obtain ⟨k, ks, rfl, pp, f, r⟩ := nm.some z
      intros
      refine ih w r fun u cu hu => ?_
      intros
      have e : u.array "pairFirst" p = k := by rw [cu.1.grow.pair _ (by decide) _ pp, f]
      rw [e]
      refine level_step cu.1.inv fun v cv dv => ?_
      refine levels_step cv.1.inv dv (cv.1.grow.lists hu) fun x cx hx => ?_
      exact h x ((cu.trans cv).trans cx) (by simpa using hx)

end Lanoda.Shell
