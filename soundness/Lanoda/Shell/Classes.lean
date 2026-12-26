import Lanoda.Shell.Reduce
import Lanoda.Shell.Wide
namespace Lanoda.Shell
open Kernel

/-- What a change of the classes of equal terms keeps. -/
structure Joins (R : Term → Term → Prop) (s u : State) : Prop where
  arrays : ∀ a, a ≠ "equalParent" → a ≠ "cacheTouched" → u.array a = s.array a
  scalars : ∀ x, x ≠ "result" → x ≠ "cacheCount" → u.scalar x = s.scalar x
  parents : Parents R u

theorem Joins.grow {R s u} (j : Joins R s u) (hs : Core s) (ht : Tables s) : Grow s u :=
  (stores_keep hs ht (fun a ha => j.arrays a (by rintro rfl; revert ha; decide)
    (by rintro rfl; revert ha; decide)) fun x hx => j.scalars x (by rintro rfl; revert hx; decide)
    (by rintro rfl; revert hx; decide)).2.2

/-- `record_equal` puts a new edge between two representatives. -/
theorem link_step {R : Term → Term → Prop} {n s u i j a b} {Q : Int → State → Prop}
    (hs : Core s) (ht : Tables s) (w : Joins R s u) (hi : Holds u i a) (hj : Holds u j b)
    (r : R a b) (h : ∀ v, Joins R s v → Q 0 v) :
    Runs program n "remember" [i] u fun _ y => Q 0 (joined y i j) := by
  refine remember_spec fun y o => h _ ?_
  have ar : ∀ a, a ≠ "equalParent" → a ≠ "cacheTouched" → (joined y i j).array a = u.array a :=
    fun a p q => (set_other _ p).trans (o.arrays a (by simpa using q))
  have sc : ∀ x, x ≠ "cacheCount" → (joined y i j).scalar x = u.scalar x :=
    fun x q => o.scalars x (by simpa using q)
  have wv : ∀ a, a ≠ "equalParent" → a ≠ "cacheTouched" → (joined y i j).array a = s.array a :=
    fun a p q => (ar a p q).trans (w.arrays a p q)
  have sv : ∀ x, x ≠ "result" → x ≠ "cacheCount" → (joined y i j).scalar x = s.scalar x :=
    fun x p q => (sc x q).trans (w.scalars x p q)
  obtain ⟨cu, tu, _⟩ := stores_keep (t := u) hs ht (fun a ha => w.arrays a
    (by rintro rfl; revert ha; decide) (by rintro rfl; revert ha; decide))
    fun x hx => w.scalars x (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)
  have g : Grow u (joined y i j) := (stores_keep cu tu (fun a ha => ar a
    (by rintro rfl; revert ha; decide) (by rintro rfl; revert ha; decide))
    fun x hx => sc x (by rintro rfl; revert hx; decide)).2.2
  refine ⟨wv, sv, fun k hk => ?_⟩
  have ep : y.array "equalParent" = u.array "equalParent" := o.arrays _ (by decide)
  by_cases q : k = i
  · subst q
    exact ⟨a, b, g.holds hi, by simpa [setAt] using g.holds hj, r⟩
  · simp only [set_same, setAt, q, ite_false, ep] at hk ⊢
    obtain ⟨a', b', x, z, r'⟩ := w.parents k hk
    exact ⟨a', b', g.holds x, g.holds z, r'⟩

/-- The real function `record_equal` joins the classes of two terms. `R` can be each equivalence
relation that holds for the two terms. -/
theorem record_equal_spec {R : Term → Term → Prop} (refl : ∀ a, R a a)
    (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    {n s i j a b} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s) (hp : Parents R s)
    (hi : Holds s i a) (hj : Holds s j b) (r : R a b) (h : ∀ v, Joins R s v → Q 0 v) :
    Runs program n "record_equal" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_record_equal) rfl rfl ?_
    simp [f_record_equal, binary, truth]
    refine find_representative_spec refl trans hs.levels hp hi fun u m ua us pu du ru => ?_
    have w1 : Joins R s u := ⟨fun a p _ => ua a p, fun x p _ => us x p, pu⟩
    have g1 := w1.grow hs ht
    obtain ⟨cu, tu, _⟩ := stores_keep (t := u) hs ht
      (fun a ha => ua a (by rintro rfl; revert ha; decide))
      fun x hx => us x (by rintro rfl; revert hx; decide)
    intros
    refine find_representative_spec refl trans cu.levels pu (g1.holds hj) fun v k va vs pv dv rv => ?_
    have w2 : Joins R s v := ⟨fun a p q => (va a p).trans (ua a p),
      fun x p q => (vs x p).trans (us x p), pv⟩
    have g2 : Grow u v := (stores_keep cu tu
      (fun a ha => va a (by rintro rfl; revert ha; decide))
      fun x hx => vs x (by rintro rfl; revert hx; decide)).2.2
    have mk : R m k := trans (symm ru) (trans r rv)
    have one := link_step (n := n) (Q := Q) hs ht w2 dv (g2.holds du) (symm mk) h
    have two := link_step (n := n) (Q := Q) hs ht w2 (g2.holds du) dv mk h
    have same := h v w2
    intros
    refine ⟨fun _ => ?_, fun _ => ⟨fun _ => ?_, fun _ => same⟩⟩
    · exact one.mono fun _ _ q => by intros; exact q
    · exact two.mono fun _ _ q => by intros; exact q

/-- `record_equal` keeps the classes correct for the typed theory. -/
theorem record_alike {W : Lanoda.Full.World} {us} (sw : Lanoda.Full.Sealed W) (uniq : Unique W us)
    {n s i j a b} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s) (hp : Parents (Alike W us) s)
    (hi : Holds s i a) (hj : Holds s j b) (r : Alike W us a b)
    (h : ∀ v, Joins (Alike W us) s v → Q 0 v) : Runs program n "record_equal" [i, j] s Q :=
  record_equal_spec (fun _ => .inl rfl) .symm (fun x y => x.trans sw uniq y) hs ht hp hi hj r h

end Lanoda.Shell
