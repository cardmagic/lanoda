import Lanoda.Shell.Eta
import Lanoda.Shell.Division
/-! `natural_constructor` gives the constructor form of a numeral. -/
namespace Lanoda.Shell
open Kernel

theorem Holds.natural_of {s i t} (h : Holds s i t) (e : tagOf s i = 9) : ∃ n a b, t = .natural n a b := by
  cases h with
  | natural => exact ⟨_, _, _, rfl⟩
  | _ => simp_all

/-- A step of the kernel that keeps the height of the stack. -/
def Calmly (R : Setting) (s u : State) : Prop :=
  Went R (s.scalar "stackTop") s u ∧ u.scalar "stackTop" = s.scalar "stackTop"

theorem Calmly.refl {R : Setting} {s} (w : Inv R s) : Calmly R s s := ⟨.refl w, rfl⟩
theorem Calmly.trans {R : Setting} {s t u} (h : Calmly R s t) (k : Calmly R t u) : Calmly R s u :=
  ⟨h.1.trans k.1 (by rw [h.2]; exact Int.le_refl _), k.2.trans h.2⟩

theorem calm_of {R : Setting} {s u} (w : Inv R s) (o : Outside numeralNames numeralCounts s u)
    (k : Numerals u) (sw : Swells s u) : Calmly R s u := by
  obtain ⟨cu, tu, gu⟩ := stores_grow (t := u) w.core w.tables
    (fun a q => o.arrays a (by revert a; decide)) (fun a q => o.scalars a (by revert a; decide)) fun _ => ⟨k, sw⟩
  have num := w.numbers
  have c1 := o.scalars "fuel" (by decide)
  have c2 := o.scalars "walkEpoch" (by decide)
  have c3 := o.scalars "stackTop" (by decide)
  have c4 : cost u = cost s := by simp only [cost, c1, c2]
  have so : Soft s u := ⟨cu, tu, gu, ⟨fun a q => o.arrays a fun e => q (by simp [quietNames, e]),
    fun a q => o.scalars a fun e => q ((by decide : ∀ x ∈ numeralCounts, x ∈ quietCounts) a e)⟩,
    fun q => by rw [o.arrays _ (by decide), c2]; exact q⟩
  exact ⟨so.went w ⟨by rw [c1]; exact num.fuel, by rw [c2]; exact num.epoch, by rw [c4]; exact num.cost,
    by rw [c3]; exact num.stack⟩ (fun _ _ => by rw [o.arrays _ (by decide)]) (Int.le_of_eq c4), c3⟩

theorem cell_step {R : Setting} {n s j l r m} {Q : Int → State → Prop} (w : Inv R s) (cell : Cell s j l r m)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") m → Q 0 u) :
    Runs program n "make_node" [j, l, r] s Q := node_step w cell fun u a b c => h u ⟨a, b⟩ c

theorem known_step {R : Setting} {n s k} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.const (s.array "knownName" k) []) → Visible s (s.array "knownName" k) → Q 0 u) :
    Runs program n "known_constant" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_known_constant) rfl rfl ?_
    simp [f_known_constant, binary, truth]
    intros
    refine visible_spec fun _ v => ?_
    intros
    exact cell_step w (.const .nil) fun u wu hu => h u wu hu (v (by assumption))

theorem small_step {R : Setting} {n s} {v : Int} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ u, Calmly R s u → Numeral u (u.scalar "result") (max v 0) → Q 0 u) : Runs program n "small_natural" [v] s Q :=
  small_natural_any w.numerals fun u a b c o => h u (calm_of w o a b) c

/-- The result is `Nat.zero`, or `Nat.succ` with the numeral that is one less. -/
theorem numeral_constructor_spec {R : Setting} {n s i k l r} {Q : Int → State → Prop} (w : Inv R s) (hd : Holds s i (.natural k l r))
    (hz : ∀ u, k = 0 → Calmly R s u → Holds u (u.scalar "result") (.const (s.array "knownName" 2) []) →
      Visible s (s.array "knownName" 2) → Q 0 u)
    (hs : ∀ u v m j, k = m + 1 → Calmly R s u → Calmly R s v →
      Holds u (u.scalar "result") (.app (.const (v.array "knownName" 3) []) (.natural m j 0)) →
      Visible v (v.array "knownName" 3) → Q 0 u) :
    Runs program n "natural_constructor" [i] s Q := by
  have hk : Numeral s (s.array "nodeLeft" i) k := by cases hd with | natural _ _ x _ _ z => rw [x]; exact z
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_constructor) rfl rfl ?_
    simp [f_natural_constructor, binary, truth]
    intros
    refine ⟨fun z => known_step w fun u wu hu v => ?_, fun z => ?_⟩
    · exact hz u (by have := hk.zero z; omega) wu hu v
    have pos := hk.positive w.numerals z
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine small_step w fun u1 w1 h1 => ?_
    refine natural_subtract_spec w1.1.inv.numerals (hk.swells w.numerals (w1.1.grow.numerals w.numerals).2) h1 fun u2 a b c o => ?_
    have w2 := calm_of w1.1.inv o a b
    have c : Numeral u2 (u2.scalar "result") (m : Nat) := by
      rwa [show max (((m + 1 : Nat) : Int) - max 1 0) 0 = m by omega] at c
    refine cell_step w2.1.inv (.natural a c) fun u3 w3 h3 => ?_
    have w03 := (w1.trans w2).trans w3
    refine known_step w3.1.inv fun u4 w4 h4 v4 => ?_
    refine cell_step w4.1.inv (.app h4 (w4.1.grow.holds h3)) fun u5 w5 h5 => ?_
    exact hs u5 u3 m _ rfl ((w03.trans w4).trans w5) w03 h5 v4

/-- The value of a numeral is zero or a successor. -/
structure Counting (R : Setting) : Prop where
  zero : ∀ {s l r}, R.good s → Visible s (s.array "knownName" 2) → R (.natural 0 l r) (.const (s.array "knownName" 2) [])
  successor : ∀ {s n l r j k}, R.good s → Visible s (s.array "knownName" 3) →
    R (.natural (n + 1) l r) (.app (.const (s.array "knownName" 3) []) (.natural n j k))

end Lanoda.Shell
