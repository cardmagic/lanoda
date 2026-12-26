import Lanoda.Shell.Reduce
namespace Lanoda.Shell
open Kernel

/-- The rule for projections: a field of a constructor application is the matching argument. The
last argument comes first in `vs`. -/
structure Projects (R : Setting) (s : State) : Prop where
  count : ∀ c, s.array "constantKind" c = 7 →
    0 ≤ s.array "constructorParameters" c ∧ s.array "constructorParameters" c < 2 ^ 60
  field : ∀ c ls vs k (j : Nat) v, s.array "constantKind" c = 7 → 0 ≤ k → vs[j]? = some v →
    (vs.length : Int) = j + 1 + s.array "constructorParameters" c + k →
    R (.proj (s.array "constructorInductive" c) k (applied (.const c ls) vs)) v

/-- What `string_constructor` must do. -/
def TextSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {s i t} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → tagOf s i = 10 → R.able t →
    (∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) →
    Runs program n "string_constructor" [i] s Q

theorem Holds.proj_of {s i t} (h : Holds s i t) (e : tagOf s i = 8) : ∃ k r,
    t = .proj (s.array "pairFirst" (s.array "nodeRight" i)) k r ∧
    s.array "pairSecond" (s.array "nodeRight" i) = k ∧ Paired s (s.array "nodeRight" i) ∧
    0 ≤ k ∧ k < 2 ^ 60 ∧ Holds s (s.array "nodeLeft" i) r := by
  cases h with
  | proj v e p x y z q => exact ⟨_, _, by rw [y], z, p, q.1, q.2, x⟩
  | _ => simp_all

theorem Holds.height {s i t} (hs : Core s) (ht : Tables s) (h : Holds s i t) :
    t.height ≤ 2 ^ 40 := by
  obtain ⟨m, d, f⟩ := hs.facts i h.live
  obtain rfl := h.unique d
  have a := f.height
  have b := h.live
  have c := ht.base
  simp only [Live] at b
  omega

def fieldRest : Stmt := match f_select_field.body with
  | .seq _ (.seq _ (.seq _ r)) => r
  | _ => .skip

theorem applied_get {h : Term} : ∀ {vs : List Term} {j : Nat} {v}, vs[j]? = some v →
    applied h (vs.drop j) = .app (applied h (vs.drop (j + 1))) v
  | a :: vs, 0, v, e => by simp at e; subst e; simp [applied]
  | a :: vs, j + 1, v, e => by simpa using applied_get (h := h) (vs := vs) (j := j) (by simpa using e)

set_option maxHeartbeats 1000000 in
/-- The part of `select_field` that finds the argument. -/
theorem field_rest {R : Setting} {n s i p t k f} {Q : Int → State → Prop} (w : Inv R s)
    (pj : Projects R s) (hd : Holds s i t) (fr : f "record" = i) (fp : f "pair" = p)
    (ek : s.array "pairSecond" p = k) (kr : 0 ≤ k ∧ k < 2 ^ 60)
    (h : ∀ r j, (r = 0 → ∃ v, Holds s j v ∧ R (.proj (s.array "pairFirst" p) k t) v ∧
      (Closes t → Closes v)) → Q r { s with scalar := set s.scalar "result" j }) :
    Wp program n fieldRest f s fun r _ u => match r with
      | .ret v => Q v u
      | .next => Q 1 u
      | _ => True := by
  have high := hd.height w.core w.tables
  simp [fieldRest, f_select_field, binary, truth, fr, fp]
  refine head_of_spec w.core hd fun q m vs dm na e => ?_
  simp
  have no : ∀ j, Q 1 { s with scalar := set s.scalar "result" j } := fun j => h 1 j (by omega)
  intros
  refine ⟨fun z => ?_, fun _ => no _⟩
  intros
  refine ⟨fun _ => no _, fun kc => ?_⟩
  intros
  refine ⟨fun ei => ?_, fun _ => no _⟩
  obtain ⟨ls, rfl, _⟩ := dm.const_of (by simpa [tagOf] using z)
  have hd' := ((near_result s q).grow w.core.levels).holds hd
  refine argument_count_spec hd' high fun m' vs' nm e' => ?_
  obtain ⟨rfl, rfl⟩ := applied_inj nm na (e'.trans e.symm)
  have pc := pj.count _ (by simpa using kc)
  have long : vs'.length ≤ 2 ^ 40 := by
    have : ∀ (h : Term) (vs : List Term), vs.length ≤ (applied h vs).height := by
      intro h vs
      induction vs with
      | nil => simp
      | cons a vs ih => simp only [applied, List.foldr_cons, Term.height, List.length_cons] at *; omega
    have := this (.const (s.array "nodeLeft" q) ls) vs'
    simp only [set_same, set_other, ne_eq] at e'
    rw [← e] at high
    simp at this high
    omega
  simp only [set_set]
  simp [ek]
  change applied (.const (s.array "nodeLeft" q) ls) vs' = t at e
  generalize ec : s.array "constructorParameters" (s.array "nodeLeft" q) = count at *
  have w1 : wrap (wrap (wrap ((vs'.length : Int) - 1) - count) - k) = vs'.length - 1 - count - k := by
    rw [wrap_small (n := (vs'.length : Int) - 1) (by omega) (by omega),
      wrap_small (n := (vs'.length : Int) - 1 - count) (by omega) (by omega),
      wrap_small (by omega) (by omega)]
  rw [w1]
  intros
  refine ⟨fun ge => ?_, fun _ => by first | exact no _ | (rw [set_set]; exact no _)⟩
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ge
  have lt : j < vs'.length := by omega
  obtain ⟨v, hv⟩ : ∃ v, vs'[j]? = some v := ⟨_, List.getElem?_eq_getElem lt⟩
  refine wp_loop (fun g u => u = { s with scalar := set s.scalar "result" vs'.length } ∧
    ∃ b : Nat, b ≤ j ∧ g "skip" = b ∧
      Holds s (g "record") (applied (.const (s.array "nodeLeft" q) ls) (vs'.drop (j - b)))) ?_ ?_
  · exact ⟨by simp [set_set], j, Nat.le_refl _, by simp [hj], by simpa [fr, e] using hd⟩
  · rintro m g u le ⟨rfl, b, bj, gb, hb⟩
    simp [binary, truth, gb]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl : b = 0 := by omega
      rw [Nat.sub_zero, applied_get hv] at hb
      cases hb with
      | app _ _ _ hr =>
        intros
        rw [set_set]
        refine h 0 _ fun _ => ⟨v, hr, ?_, fun ct => ?_⟩
        · rw [← ei, ← e]
          exact pj.field _ _ _ _ j v kc kr.1 hv (by rw [ec]; omega)
        · rw [← e] at ct
          exact (closes_applied.1 ct).2 v (List.mem_of_getElem? hv)
    · obtain ⟨x, hx⟩ : ∃ x, vs'[j - b]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [applied_get hx] at hb
      cases hb with
      | app _ _ hl _ =>
        intros
        refine ⟨b - 1, by omega, by rw [wrap_small (by omega) (by omega)]; omega, ?_⟩
        rwa [show j - (b - 1) = j - b + 1 by omega]

set_option maxHeartbeats 1000000 in
/-- The real function `select_field`, when `reduce_full` and `string_constructor` are correct. -/
theorem select_field_spec {R : Setting} (rr : Reduces R.rel) {n s i p t k}
    {Q : Int → State → Prop} (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (hx : ∀ m < n, TextSpec R m) (pj : ∀ s, R.good s → Projects R s) (w : Inv R s)
    (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (ab : R.able t) (pp : Paired s p)
    (ek : s.array "pairSecond" p = k) (kr : 0 ≤ k ∧ k < 2 ^ 60)
    (h : ∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ v m, Holds u (u.scalar "result") v ∧ R t m ∧
        R (.proj (s.array "pairFirst" p) k m) v ∧ Closes v) → Q r u) :
    Runs program n "select_field" [i, p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_select_field) rfl rfl ?_
    have rest : ∀ {f u m}, f "record" = u.scalar "result" → f "pair" = p →
        Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
        Holds u (u.scalar "result") m → R t m → Closes m →
        Wp program n fieldRest f u fun r _ x => match r with
          | .ret v => Q v x
          | .next => Q 1 x
          | _ => True := fun {f u m} a b wu tu hu ru cu => by
      refine field_rest wu.inv (pj _ wu.inv.good) hu a b ((wu.grow.second pp).trans ek) kr
        fun r j e => ?_
      have wj := wu.inv.result (base := s.scalar "stackTop") j
      refine h r _ (wu.trans wj (Int.le_refl _)) (by simpa using tu) fun z => ?_
      obtain ⟨v, x, y, c⟩ := e z
      rw [wu.grow.first pp] at y
      exact ⟨v, m, by simpa using wj.grow.holds x, ru, y, c cu⟩
    have w0 := w.result (base := s.scalar "stackTop") i
    have h0 := w0.grow.holds hd
    simp [f_select_field, binary, truth]
    intros
    refine ⟨fun z => ?_, fun _ => ?_⟩
    · refine hx n (by omega) w0.inv (df.went w0) h0 (by simpa [tagOf] using z) ab
        fun u m wu tu hu ru cu => ?_
      refine hf n (by omega) wu.inv ((df.went w0).went wu) hu cu (R.ableStep ab ru) fun x m' wx tx hx rx cx => ?_
      simp only [set_other _ (show "stackTop" ≠ "result" by decide)] at wu tu
      rw [tu] at wx tx
      have a := rest (f := set (set (set (fun _ => 0) "pair" p) "record" i) "record"
        (x.scalar "result")) (by simp) (by simp) ((w0.trans wu (Int.le_refl _)).trans wx
        (Int.le_refl _)) tx hx (rr.trans ru rx) cx
      simp [fieldRest, f_select_field, binary, truth] at a
      exact a
    · have a := rest (f := set (set (set (fun _ => 0) "pair" p) "record" i) "record" i)
        (u := { s with scalar := set s.scalar "result" i }) (by simp) (by simp) w0 (by simp)
        (by simpa using h0) (rr.refl t) cl
      simp [fieldRest, f_select_field, binary, truth] at a
      exact a

/-- The real function `reduce_projection`, when the functions that it calls are correct. -/
theorem projection_step {R : Setting} (rr : Reduces R.rel) {n}
    (hc : ∀ m < n, CoreSpec R m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (hx : ∀ m < n, TextSpec R m) (pj : ∀ s, R.good s → Projects R s)
    (inside : ∀ f k {a b}, R a b → R (.proj f k a) (.proj f k b)) : ProjectionSpec R n := by
  intro s i t c Q w df hd tag cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_reduce_projection) rfl rfl ?_
    obtain ⟨k, m, rfl, ek, pp, k0, k1, hm⟩ := hd.proj_of tag
    have cm : Closes m := cl
    have am := R.ableProj ab
    have rest : ∀ u m', Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u (u.scalar "result") m' → R m m' →
        Closes m' → Runs program n "select_field" [u.scalar "result", s.array "nodeRight" i] u
          fun r x => (r = 0 → Q 0 x) ∧ (¬r = 0 → Q 1 x) := fun u m' wu tu hu ru cu => by
      refine select_field_spec rr (fun m q => hf m (by omega)) (fun m q => hx m (by omega)) pj
        wu.inv (df.went wu) hu cu (R.ableStep am ru) (wu.grow.paired pp) ((wu.grow.second pp).trans ek) ⟨k0, k1⟩
        fun r x wx tx e => ?_
      rw [tu] at wx tx
      have wt := wu.trans wx (Int.le_refl _)
      refine ⟨fun z => h 0 x wt tx fun _ => ?_, fun _ => h 1 x wt tx (by omega)⟩
      obtain ⟨v, m2, hv, r1, r2, cv⟩ := e z
      rw [wu.grow.first pp] at r2
      exact ⟨v, hv, rr.trans (inside _ k ru) (rr.trans (inside _ k r1) r2), cv⟩
    simp [f_reduce_projection, binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · intros
      refine hc n (by omega) w df hm cm am fun u m' a b d e f => ?_
      intros
      rw [a.grow.right hd.live]
      exact rest u m' a b d e f
    · intros
      refine hf n (by omega) w df hm cm am fun u m' a b d e f => ?_
      intros
      rw [a.grow.right hd.live]
      exact rest u m' a b d e f

/-- All functions with a proof here, and the others, are correct with fuel `n`. -/
structure Correct (R : Setting) (others : Nat → Prop) (n : Nat) : Prop where
  core : CoreSpec R n
  full : TotalSpec R "reduce_full" [] n
  projection : ProjectionSpec R n
  others : others n

/-- What is left to prove. `others n` is the specification of the other functions that call the
reductions and that the reductions call, such as `infer` and `equal`, with fuel `n`. Each function
can use all correct functions with less fuel. -/
structure Missing (R : Setting) (others : Nat → Prop) : Prop where
  projects : ∀ s, R.good s → Projects R s
  text : ∀ n, TextSpec R n
  recursor : ∀ n, (∀ m < n, Correct R others m) → RecursorSpec R n
  natural : ∀ n, (∀ m < n, Correct R others m) → StepSpec R "reduce_natural" [] n
  rest : ∀ n, (∀ m < n, Correct R others m) → others n

/-- The induction on the fuel that joins the proofs of functions that call each other. -/
theorem reductions {R : Setting} {others} (rr : Reduces R.rel)
    (inside : ∀ f k {a b}, R a b → R (.proj f k a) (.proj f k b)) (mi : Missing R others) (n) :
    Correct R others n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have below : ∀ m < n, ∀ k < m, Correct R others k := fun _ q k a => ih k (Nat.lt_trans a q)
    exact ⟨core_step rr (fun m q => (ih m q).projection) fun m q => mi.recursor m (below m q),
      reduce_full_step rr (fun m q => (ih m q).core) fun m q => mi.natural m (below m q),
      projection_step rr (fun m q => (ih m q).core) (fun m q => (ih m q).full)
        (fun m _ => mi.text m) mi.projects inside, mi.rest n ih⟩

open Lanoda.Full in
/-- `reduce_core` and `reduce_full` give a term that is equal in the typed theory, in each context,
when the functions in `Missing` are correct. `Sees` has no meaning for strings, so this says
nothing about a term that contains one. -/
theorem reductions_equal {W : World} {us others} (sw : Sealed W) (inj : Injective W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) (mi : Missing R others) (n) :
    CoreSpec R n ∧ TotalSpec R "reduce_full" [] n :=
  have := reductions (e.rel ▸ reduces_equal sw inj)
    (fun c i {_ _} h => by rw [e.rel] at h ⊢; exact h.proj sw cons c i) mi n
  ⟨this.core, this.full⟩

end Lanoda.Shell
