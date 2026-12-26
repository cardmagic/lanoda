import Lanoda.Shell.Delta
/-! `same_projection` and `equal_records`: the same field of two equal structures. -/
namespace Lanoda.Shell
open Kernel

/-- The rules for `equal` on projections. -/
structure RecordRule {R : Setting} (T : Typing R) : Prop where
  both : ∀ {c i a b}, T.both (.proj c i a) (.proj c i b) → T.both a b
  same : ∀ {c i a b}, T.both (.proj c i a) (.proj c i b) → T.same a b →
    T.same (.proj c i a) (.proj c i b)
  inside : ∀ c i {a b}, R a b → R (.proj c i a) (.proj c i b)

variable {R : Setting} {T : Typing R} {n : Nat}

/-- The functions that `equal_records` calls. -/
structure Recording {R : Setting} (T : Typing R) (n : Nat) : Prop where
  stepping : ∀ k < n, Stepping T k
  full : ∀ k < n, TotalSpec R "reduce_full" [] k
  text : ∀ k < n, TextSpec R k
  equal : ∀ k < n, EqualSpec T k

/-- The real function `equal_records`: status 0 means that the two projections are equal. -/
theorem equal_records_step (rr : Reduces R.rel) (P : Comparing R) (C : Congruent T) (F : Follows T)
    (K : Classified T) (A : RecordRule T) (pj : ∀ s, R.good s → Projects R s) (D : ∀ k < n, Recording T k)
    (he : ∀ k < n, EqualSpec T k)
    {s l r p a b k} {Q : Int → State → Prop} (w : Inv R s) (df : Defines R s) (hl : Holds s l a)
    (hr : Holds s r b) (pp : Paired s p) (ek : s.array "pairSecond" p = k) (kr : 0 ≤ k ∧ k < 2 ^ 60)
    (ft : Fit T (.proj (s.array "pairFirst" p) k a) (.proj (s.array "pairFirst" p) k b))
    (h : ∀ q u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (q = 0 → T.same (.proj (s.array "pairFirst" p) k a) (.proj (s.array "pairFirst" p) k b)) → Q q u) :
    Runs program n "equal_records" [l, r, p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_records) rfl rfl ?_
    have fab : Fit T a b := ⟨ft.1, ft.2.1, A.both ft.2.2⟩
    generalize ec : s.array "pairFirst" p = c at ft h
    simp [f_equal_records, binary, truth]
    let I : Frame → State → Prop := fun f u => f "pair" = p ∧ ∃ a' b',
      Compares T (s.scalar "stackTop") (s.scalar "stackTop") s (f "left") (f "right") a' b' u ∧
        Came T a b a' b'
    have done : ∀ {u x y v1 v2}, Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u x v1 → Holds u y v2 → Fit T v1 v2 →
        (T.same v1 v2 → T.same (.proj c k a) (.proj c k b)) →
        Runs program n "equal" [x, y] u fun r v => (r = 0 → Q 0 v) ∧ (¬r = 0 → Q 1 v) :=
      fun wu tu hx hy f1 k1 => by
        refine he n (by omega) wu.inv (df.went wu) hx hy f1.1 f1.2.1 f1.2.2 fun r v wv tv e => ?_
        have w2 := wu.trans wv (by omega)
        exact ⟨fun z => h 0 v w2 (tv.trans tu) fun _ => k1 (e z), fun _ => h 1 v w2 (tv.trans tu) (by omega)⟩
    have finish : ∀ f u, I f u → Runs program n "select_field" [f "left", f "pair"] u fun r v =>
        (r = 0 → Runs program n "select_field" [f "right", f "pair"] v fun r x =>
          (r = 0 → Runs program n "equal" [v.scalar "result", x.scalar "result"] x fun r u =>
            (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u)) ∧
          (¬r = 0 → Runs program n "equal" [f "left", f "right"] x fun r u =>
            (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u))) ∧
        (¬r = 0 → Runs program n "equal" [f "left", f "right"] v fun r u =>
          (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u)) := by
      rintro f u ⟨fp, a', b', cu, ca⟩
      rw [fp]
      have plain : ∀ {v}, Compares T (s.scalar "stackTop") (s.scalar "stackTop") s (f "left") (f "right") a' b' v →
          Runs program n "equal" [f "left", f "right"] v fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u) :=
        fun cv => done cv.went cv.top cv.left cv.right cv.fit fun q => A.same ft.2.2 (ca.back q)
      have field : ∀ {v x t}, Compares T (s.scalar "stackTop") (s.scalar "stackTop") s (f "left") (f "right") a' b' v →
          Holds v x t → Closes t → R.able t → ∀ {Q' : Int → State → Prop},
          (∀ r y, Compares T (s.scalar "stackTop") (s.scalar "stackTop") s (f "left") (f "right") a' b' y → Grow v y →
            (r = 0 → ∃ o, Holds y (y.scalar "result") o ∧ R (.proj c k t) o ∧ Closes o) → Q' r y) →
          Runs program n "select_field" [x, p] v Q' := fun {v x t} cv hx cx ax _ hh => by
        refine select_field_spec rr (fun m q => (D n (by omega)).full m q) (fun m q => (D n (by omega)).text m q)
          pj cv.went.inv (df.went cv.went) hx cx ax (cv.went.grow.paired pp)
          ((cv.went.grow.second pp).trans ek) kr fun r y wy ty e => ?_
        refine hh r y (cv.later wy ty) wy.grow fun z => ?_
        obtain ⟨o, m, ho, r1, r2, co⟩ := e z
        rw [cv.went.grow.first pp, ec] at r2
        exact ⟨o, ho, rr.trans (A.inside c k r1) r2, co⟩
      refine field cu cu.left cu.fit.1 (T.ableBoth cu.fit.2.2).1 fun r v cv _ e1 => ⟨fun z => ?_, fun _ => plain cv⟩
      obtain ⟨o1, h1, r1, c1⟩ := e1 z
      refine field cv cv.right cv.fit.2.1 (T.ableBoth cv.fit.2.2).2 fun r x cx gx e2 => ⟨fun z => ?_, fun _ => plain cx⟩
      obtain ⟨o2, h2, r2, c2⟩ := e2 z
      obtain ⟨f1, k1⟩ := ft.reduce F K (rr.trans (A.inside c k ca.left) r1)
        (rr.trans (A.inside c k ca.right) r2) c1 c2
      exact done cx.went cx.top (gx.holds h1) h2 f1 k1
    refine wp_loop I ⟨by simp, a, b, ⟨.refl w, rfl, Int.le_refl _, by simpa using hl, by simpa using hr, fab⟩,
      .start rr⟩ ?_
    rintro m f u mn ⟨fp, a', b', cu, ca⟩
    have num := cu.went.inv.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n3 := num.cost
    have ku : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
    simp [binary, truth]
    refine spend_spec n1 (by omega) fun fu => ?_
    change Runs program m "delta_step" [f "left", f "right"] (spent u) _
    have q1 := soft_spent cu.went.inv.core cu.went.inv.tables
    have cx : cost (spent u) + 2 ^ 32 = cost u := by simp [cost, spent]; omega
    have w1 : Went R (s.scalar "stackTop") u (spent u) := q1.went cu.went.inv
      ⟨by simp [spent]; omega, by simp [spent]; omega, by omega, by simpa [spent] using num.stack⟩
      (fun _ _ => rfl) (by omega)
    have c1 : Compares T (s.scalar "stackTop") (s.scalar "stackTop") u (f "left") (f "right") a' b'
        (spent u) := ⟨w1, by simpa [spent] using cu.top, Int.le_refl _, q1.grow.holds cu.left,
          q1.grow.holds cu.right, cu.fit⟩
    refine delta_step_step rr P C F K (fun l hl => (D n (by omega)).stepping l (by omega))
      (df.went cu.went) n3 ?_ c1 (by omega)
    intro x wx tx e1 e2
    have wsx := cu.went.trans wx (Int.le_refl _)
    refine ⟨fun q => h 0 x wsx tx fun _ => A.same ft.2.2 (ca.back (e1 q)), fun q => ?_⟩
    obtain ⟨t2, m2, h1, h2, f2, k2⟩ := e2 q
    have next : ∀ g : Frame, g "pair" = p → g "left" = x.scalar "leftTerm" →
        g "right" = x.scalar "rightTerm" → I g x := fun g g1 g2 g3 =>
      ⟨g1, t2, m2, ⟨wsx, tx, Int.le_refl _, by rw [g2]; exact h1, by rw [g3]; exact h2, f2⟩,
        fun z => ca.back (k2.back z), rr.trans ca.left k2.left, rr.trans ca.right k2.right⟩
    refine ⟨fun _ => ?_, fun _ => next _ (by simpa using fp) (by simp) (by simp)⟩
    simpa using finish _ x (next (set (set f "left" (x.scalar "leftTerm")) "right" (x.scalar "rightTerm"))
      (by simpa using fp) (by simp) (by simp))

/-- The real function `same_projection`, when the functions that it calls are correct. -/
theorem same_projection_step (rr : Reduces R.rel) (P : Comparing R) (C : Congruent T) (F : Follows T)
    (K : Classified T) (A : RecordRule T) (pj : ∀ s, R.good s → Projects R s)
    (D : ∀ k < n, Recording T k) (he : ∀ k < n, EqualSpec T k) : TrySpec T "same_projection" n := by
  intro s i j t m Q w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_same_projection) rfl rfl ?_
    have no := h 1 s (.refl w) rfl (by omega)
    have go : tagOf s i = 8 → tagOf s j = 8 → s.array "nodeRight" i = s.array "nodeRight" j →
        Runs program n "equal_records" [s.array "nodeLeft" i, s.array "nodeLeft" j, s.array "nodeRight" i] s
          fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u) := by
      intro z1 z2 z3
      obtain ⟨k, a, rfl, ek, pp, k0, k1, ha⟩ := ht.proj_of z1
      obtain ⟨k', b, rfl, ek', _, _, _, hb⟩ := hm.proj_of z2
      rw [← z3] at ek' ft h
      obtain rfl : k = k' := ek.symm.trans ek'
      exact equal_records_step rr P C F K A pj (fun l hl => D l (by omega)) (fun l hl => he l (by omega))
        w df ha hb pp ek ⟨k0, k1⟩ ft fun r u wu tu e =>
          ⟨fun z => h 0 u wu tu fun _ => e z, fun _ => h 1 u wu tu (by omega)⟩
    simp only [tagOf] at go
    simp [f_same_projection, binary, truth]
    repeat' first
      | exact no
      | exact go (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem Sees.of_proj {S : Scope} {k t e} {c i : Int} (h : Sees S k (.proj c i t) e) : ∃ (c' i' : Nat) (x : _),
    c = c' ∧ i = i' ∧ e = .proj c' i' x ∧ Sees S k t x := by
  generalize r : Term.proj c i t = u at h
  cases h <;> cases r
  exact ⟨_, _, _, rfl, rfl, rfl, by assumption⟩

/-- The typed theory satisfies the rules in `RecordRule`. -/
theorem typing_records (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    RecordRule (typing sw inj uniq cons R e) where
  both := by
    rintro c i a b ⟨S, G, ag, ⟨_, _, v, h⟩, ⟨_, _, v', h'⟩⟩
    obtain ⟨_, _, x, _, _, rfl, sx⟩ := v.of_proj
    obtain ⟨_, _, y, _, _, rfl, sy⟩ := v'.of_proj
    obtain ⟨_, _, _, _, _, _, _, _, _, _, tx, _, _⟩ := proj_inv h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ty, _, _⟩ := proj_inv h'
    exact ⟨S, G, ag, ⟨x, _, sx, tx⟩, ⟨y, _, sy, ty⟩⟩
  same := by
    rintro c i a b ⟨S, G, ag, ⟨_, _, v, h⟩, ⟨_, _, v', h'⟩⟩ q
    obtain ⟨c1, i1, x, rfl, rfl, rfl, sx⟩ := v.of_proj
    obtain ⟨c2, i2, y, e1, e2, rfl, sy⟩ := v'.of_proj
    obtain rfl := Int.ofNat.inj e1
    obtain rfl := Int.ofNat.inj e2
    obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5, tx, p, _⟩ := proj_inv h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ty, _, _⟩ := proj_inv h'
    exact ag.alike sw lw v v' (.sameProj h1 h2 h3 h4 h5 (q.at sw cons S G ag _ _ _ sx sy tx ⟨_, ty⟩).1 p)
  inside := fun c i {_ _} h => by rw [e.rel] at h ⊢; exact h.proj sw cons c i

end Lanoda.Shell
