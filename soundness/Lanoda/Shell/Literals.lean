import Lanoda.Shell.Writes
import Lanoda.Shell.Major
import Lanoda.Shell.Numbering
/-! `natural_constructor` and `string_constructor`. The theory gives no meaning to a string, so each
result of `string_constructor` is correct. -/
namespace Lanoda.Shell
open Kernel

theorem character_closed : closedUnder program ["string_character"] [] ["result"] = true := by
  decide +kernel

theorem single_step {R : Setting} {n s i l} {Q : Int → State → Prop} (w : Inv R s) (d : Den s i l)
    (h : ∀ u, Calmly R s u → Lists u (u.scalar "result") [l] → Q 0 u) :
    Runs program n "make_pair" [i, 0] s Q := by
  refine pair_step w.core w.tables fun u cu tu mu ku p x y => ?_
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
    (.cons p (by rw [x]; exact st.grow.level _ _ d) (by rw [y]; exact .nil))

theorem list_step {R : Setting} {n s} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ u, Calmly R s u → Lists u (u.scalar "result") [.zero] → Q 0 u) :
    Runs program n "make_pair" [1, 0] s Q := single_step w (den_zero w.core.levels) h

/-- A text has no meaning, so the relation permits each step from it. -/
def Mute (R : Setting) : Prop := ∀ l r m, R (.text l r) m

theorem character_step {R : Setting} {n s vs} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ r u, Calmly R s u → Q r u) : Runs program n "string_character" vs s Q := by
  intro r u e
  have o := runs_writes character_closed n _ (by decide) vs s r u e
  have m : Unmoved s u := .apart o.arrays o.scalars
  exact h r u (calm_of w ⟨fun a _ => o.arrays a (by simp), fun a q => o.scalars a (by simp only [List.mem_singleton]; rintro rfl; exact q (by decide))⟩
    (m.numerals w.numerals) m.swells)

theorem natural_constructor_step {R : Setting} (M : Counting R) (n) : LiteralSpec R n := by
  intro s i t Q w _ hd tag _ h
  obtain ⟨k, l, r, rfl⟩ := hd.natural_of tag
  refine numeral_constructor_spec w hd (fun u z wu hu v => ?_) fun u v m j z wu wv hu e => ?_
  · subst z; exact h u _ wu.1 wu.2 hu (M.zero w.good v) rfl
  · subst z; exact h u _ wu.1 wu.2 hu (M.successor wv.1.inv.good e) rfl

theorem string_constructor_step {R : Setting} (M : Mute R) (n) : TextSpec R n := by
  intro s i t Q w _ hd tag _ h
  obtain ⟨l, r, rfl⟩ := hd.text_of tag
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_string_constructor) rfl rfl ?_
    have main : ∀ (f : Frame) (u1 u2 : State) (c1 : Int), Calmly R s u1 →
        Holds u1 (u1.scalar "result") (.const c1 []) → Calmly R u1 u2 → f "character" = u1.scalar "result" →
        ((∃ c, Holds u2 (f "maker") (.const c [])) ∨ f "position" ≤ f "start") →
        Wp program n (dropParts 11 f_string_constructor.body) f u2 fun r _ u => Ends Q r u := by
      intro f u1 u2 c1 w1 h1 w2 fc hm
      have h1 := w2.1.grow.holds h1
      simp [f_string_constructor, dropParts, binary, truth, fc]
      refine list_step w2.1.inv fun u3 w3 l3 => ?_
      intros
      refine cell_step w3.1.inv (.const l3) fun u4 w4 h4 => ?_
      refine cell_step w4.1.inv (.app h4 ((w3.trans w4).1.grow.holds h1)) fun u5 w5 h5 => ?_
      intros
      refine cell_step w5.1.inv (.const ((w4.trans w5).1.grow.lists l3)) fun u6 w6 h6 => ?_
      refine cell_step w6.1.inv (.app h6 ((((w3.trans w4).trans w5).trans w6).1.grow.holds h1)) fun u7 w7 h7 => ?_
      have w27 := (((w3.trans w4).trans w5).trans w6).trans w7
      have w07 := (w1.trans w2).trans w27
      refine wp_loop (fun g v => Calmly R s v ∧ (∃ L, Holds v (g "list") L ∧ Closes L) ∧
        (∃ C, Holds v (g "cell") C ∧ Closes C) ∧
        ((∃ c, Holds v (g "maker") (.const c [])) ∨ g "position" ≤ g "start"))
        ⟨w07, ⟨_, by simpa using (w6.trans w7).1.grow.holds h5, by rfl⟩, ⟨_, by simpa using h7, by rfl⟩,
          hm.imp (fun ⟨c, x⟩ => ⟨c, by simpa using w27.1.grow.holds x⟩) (by simp)⟩ ?_
      rintro k g v _ ⟨wv, ⟨L, hL, cL⟩, ⟨C, hC, cC⟩, hk⟩
      simp [binary, truth]
      refine ⟨fun _ => ?_, fun lt => ?_⟩
      · refine known_step wv.1.inv fun v1 x1 y1 _ => ?_
        refine cell_step x1.1.inv (.app y1 (x1.1.grow.holds hL)) fun v2 x2 y2 => ?_
        have a := (wv.trans x1).trans x2
        exact h v2 _ a.1 a.2 y2 (M _ _ _) (by simp only [Closes, Term.bound] at cL ⊢; omega)
      · obtain ⟨c, hk⟩ := hk.resolve_right (by omega)
        intros
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        rotate_left
        · exact ⟨wv, ⟨L, hL, cL⟩, ⟨C, hC, cC⟩, .inl ⟨c, hk⟩⟩
        refine character_step wv.1.inv fun _ v1 x1 => ?_
        refine small_step x1.1.inv fun v2 x2 y2 => ?_
        rw [← Int.toNat_of_nonneg (show 0 ≤ max (v1.scalar "result") 0 by omega)] at y2
        refine cell_step x2.1.inv (.natural x2.1.inv.numerals y2) fun v3 x3 y3 => ?_
        have x03 := (x1.trans x2).trans x3
        refine cell_step x3.1.inv (.app (x03.1.grow.holds hk) y3) fun v4 x4 y4 => ?_
        have x04 := x03.trans x4
        refine cell_step x4.1.inv (.app (x04.1.grow.holds hC) y4) fun v5 x5 y5 => ?_
        have x05 := x04.trans x5
        refine cell_step x5.1.inv (.app y5 (x05.1.grow.holds hL)) fun v6 x6 y6 => ?_
        have x06 := x05.trans x6
        exact ⟨wv.trans x06, ⟨_, y6, by simp only [Closes, Term.bound] at cL cC ⊢; omega⟩,
          ⟨C, x06.1.grow.holds hC, cC⟩, .inl ⟨c, x06.1.grow.holds hk⟩⟩
    suffices w : Wp program n (dropParts 0 f_string_constructor.body) (set (fun _ => 0) "literal" i) s
        fun r _ u => Ends Q r u by
      refine w.mono fun r f u e => ?_
      cases r <;> exact e
    let p := fun k => firstPart (dropParts k f_string_constructor.body)
    rw [show dropParts 0 f_string_constructor.body = .seq (p 0) (.seq (p 1) (.seq (p 2) (.seq (p 3) (.seq (p 4)
      (.seq (p 5) (.seq (p 6) (.seq (p 7) (.seq (p 8) (.seq (p 9) (.seq (p 10)
      (dropParts 11 f_string_constructor.body))))))))))) from rfl]
    generalize dropParts 11 f_string_constructor.body = rest at main ⊢
    simp [p, f_string_constructor, firstPart, dropParts, binary, truth]
    intros
    refine known_step w fun u1 w1 h1 _ => ⟨fun _ => ?_, fun le => ?_⟩
    · refine known_step w1.1.inv fun u2 w2 h2 _ => ?_
      exact main _ u1 u2 _ w1 h1 w2 (by simp) (.inl ⟨_, by simpa using h2⟩)
    · exact main _ u1 u1 _ w1 h1 (.refl w1.1.inv) (by simp) (.inr (by simpa using le))

open Lanoda.Full in
theorem typing_mute {W : World} {us} (R : Setting) (e : Meant W us R) : Mute R := by
  intro l r m
  rw [e.rel]
  intro S G _ x _ h
  cases h

end Lanoda.Shell
