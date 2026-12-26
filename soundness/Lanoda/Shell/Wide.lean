import Lanoda.Rename
import Lanoda.Shell.Locals
/-! A meaning of equality that does not depend on one context. Two local variables with one number
and different types are different variables here, so two contexts always have a common extension. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

/-- The place of each local variable, by its number and its type. -/
abbrev Places := Nat → Term → Option Nat

open Classical in
noncomputable def Places.push (P : Places) (n : Nat) (D : Term) : Places := fun m T =>
  if m = n ∧ T = D then some 0 else (P m T).map (· + 1)

inductive Views (P : Places) : Nat → Term → Expr → Prop
  | var {k n} : n < k → Views P k (.var n) (.bvar n)
  | free {k n i t} : P n t = some i → Views P k (.free n t) (.bvar (k + i))
  | sort {k} (l) : Views P k (.sort l) (.sort l)
  | const {k} (c : Nat) (ls) : Views P k (.const c ls) (.const c ls)
  | app {k f a x y} : Views P k f x → Views P k a y → Views P k (.app f a) (.app x y)
  | lam {k f a x y} : Views P k f x → Views P (k + 1) a y → Views P k (.lam f a) (.lam x y)
  | pi {k f a x y} : Views P k f x → Views P (k + 1) a y → Views P k (.pi f a) (.pi x y)
  | letE {k t v b x y z} : Views P k t x → Views P k v y → Views P (k + 1) b z →
      Views P k (.letE t v b) (.letE x z y)
  | proj {k t x} (c i : Nat) : Views P k t x → Views P k (.proj c i t) (.proj c i x)
  | natural {k} (n l r) : Views P k (.natural n l r) (.const (Full.literal n) [])

theorem Views.unique {P k t e} (h : Views P k t e) : ∀ {f}, Views P k t f → e = f := by
  induction h with
  | var | sort => intro f q; cases q; rfl
  | free a => intro f q; cases q with | free b => rw [a] at b; cases b; rfl
  | const c ls =>
    intro f q
    generalize r : Term.const c ls = t at q
    cases q <;> cases r
    rfl
  | app _ _ x y => intro f q; cases q with | app a b => rw [x a, y b]
  | lam _ _ x y => intro f q; cases q with | lam a b => rw [x a, y b]
  | pi _ _ x y => intro f q; cases q with | pi a b => rw [x a, y b]
  | letE _ _ _ x y z => intro f q; cases q with | letE a b c => rw [x a, y b, z c]
  | @proj k t x c i _ ih =>
    intro f q
    generalize r : Term.proj c i t = m at q
    cases q <;> cases r
    rename_i q
    rw [ih q]
  | natural => intro f q; cases q; rfl

/-- `f` moves each place of `P` to the place of the same variable in `Q`. -/
def Moves (f : Nat → Nat) (P Q : Places) : Prop := ∀ {n T i}, P n T = some i → Q n T = some (f i)

theorem Views.move {f P Q k t e} (h : Views P k t e) (m : Moves f P Q) :
    Views Q k t (e.ren (under k f)) := by
  induction h with
  | var l => simpa [Expr.ren, under, l] using Views.var (P := Q) l
  | @free k n i t q =>
    have := Views.free (k := k) (m q)
    simpa [Expr.ren, under, show ¬k + i < k by omega, Nat.add_comm] using this
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | natural n l r => exact .natural n l r
  | app _ _ x y => exact .app x y
  | lam _ _ x y => simp only [Expr.ren, under_under]; exact .lam x y
  | pi _ _ x y => simp only [Expr.ren, under_under]; exact .pi x y
  | letE _ _ _ x y z => simp only [Expr.ren, under_under]; exact .letE x y z
  | proj c i _ x => exact .proj c i x

theorem Views.move_top {f P Q t e} (h : Views P 0 t e) (m : Moves f P Q) : Views Q 0 t (e.ren f) := by
  simpa [under_zero] using h.move m

/-- Each variable has the type that the context gives it. -/
def Fits (P : Places) (G : List Expr) : Prop := ∀ {n T i}, P n T = some i →
  ∃ A, G[i]? = some A ∧ Views P 0 T (A.lift (i + 1) 0)

/-- A context that is built from closed types, one variable at a time. -/
inductive Grown (W : World) (us : List Nat) : Places → List Expr → Prop
  | nil : Grown W us (fun _ _ => none) []
  | push {P G n D A l} : Grown W us P G → P n D = none → Views P 0 D A →
      Judge W us G (typed A (.sort l)) → Grown W us (P.push n D) (A :: G)

variable {W : World} {us : List Nat}

theorem push_moves {P : Places} {n D} (h : P n D = none) : Moves (· + 1) P (P.push n D) := by
  intro m T i q
  have : ¬(m = n ∧ T = D) := by rintro ⟨rfl, rfl⟩; rw [h] at q; cases q
  simp [Places.push, this, q]

theorem succ_ren (e : Expr) : e.ren (· + 1) = e.lift 1 0 := by rw [Expr.lift_ren, under_zero]

theorem push_renames (A : Expr) (G : List Expr) : Renames (· + 1) G (A :: G) := by
  intro i B q
  exact ⟨B, by simpa using q, by
    rw [succ_ren, Expr.lift_merge B (i + 1) 1 0 0 (by omega) (by omega)]⟩

theorem Fits.push {P G n D A} (h : Fits P G) (new : P n D = none) (r : Views P 0 D A) :
    Fits (P.push n D) (A :: G) := by
  intro m T i q
  by_cases e : m = n ∧ T = D
  · obtain ⟨rfl, rfl⟩ := e
    simp only [Places.push, and_self, ite_true, Option.some.injEq] at q
    subst q
    exact ⟨A, by simp, by simpa [succ_ren] using r.move_top (push_moves new)⟩
  · simp only [Places.push, e, ite_false, Option.map_eq_some_iff] at q
    obtain ⟨j, a, rfl⟩ := q
    obtain ⟨B, x, y⟩ := h a
    refine ⟨B, by simpa using x, ?_⟩
    have := y.move_top (push_moves new)
    rwa [succ_ren, Expr.lift_merge B (j + 1) 1 0 0 (by omega) (by omega)] at this

theorem Grown.fits {P G} (h : Grown W us P G) : Fits P G := by
  induction h with
  | nil => intro n T i q; cases q
  | push _ new r _ ih => exact ih.push new r

/-- Two contexts have a common extension. -/
theorem merge (sw : Sealed W) {P G Q H} (hp : Fits P G) (hq : Grown W us Q H) :
    ∃ (R : Places) (K : List Expr) (f g : Nat → Nat), Fits R K ∧ Moves f P R ∧ Renames f G K ∧
      Moves g Q R ∧ Renames g H K ∧ (Grown W us P G → Grown W us R K) := by
  induction hq with
  | nil =>
    have idle : ∀ e : Expr, e.ren id = e := fun e => by
      have := Expr.lift_ren e 0 0
      rw [Expr.lift_zero, under_zero] at this
      exact this.symm
    refine ⟨P, G, id, id, hp, ?_, ?_, ?_, ?_, fun h => h⟩
    · intro n T i q; exact q
    · intro i A q; exact ⟨A, q, by rw [idle]; rfl⟩
    · intro n T i q; exact absurd q (by simp)
    · intro i A q; exact absurd q (by simp)
  | @push Q H n D A l hq new r jA ih =>
    obtain ⟨R, K, f, g, fr, mf, rf, mg, rg, bu⟩ := ih
    have rA := r.move_top mg
    cases q : R n D with
    | some i =>
      let g' : Nat → Nat := fun j => match j with | 0 => i | j + 1 => g j
      have shift : ∀ e : Expr, (e.lift 1 0).ren g' = e.ren g := fun e => by
        rw [← succ_ren, Expr.ren_ren]
      refine ⟨R, K, f, g', fr, mf, rf, ?_, ?_, bu⟩
      · intro m T j z
        by_cases e : m = n ∧ T = D
        · obtain ⟨rfl, rfl⟩ := e
          simp only [Places.push, and_self, ite_true, Option.some.injEq] at z
          subst z; exact q
        · simp only [Places.push, e, ite_false, Option.map_eq_some_iff] at z
          obtain ⟨j, a, rfl⟩ := z
          exact mg a
      · intro j B z
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at z
          subst z
          obtain ⟨C, x, y⟩ := fr q
          exact ⟨C, x, by rw [Nat.zero_add, shift]; exact y.unique rA⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at z
          obtain ⟨C, x, y⟩ := rg z
          refine ⟨C, x, y.trans ?_⟩
          rw [← shift, Expr.lift_merge B (j + 1) 1 0 0 (by omega) (by omega)]
    | none =>
      refine ⟨R.push n D, A.ren g :: K, fun i => f i + 1, under 1 g, fr.push q rA,
        fun z => push_moves q (mf z), fun z => ?_, ?_, rg.under A,
        fun h => (bu h).push q rA (jA.ren sw rg)⟩
      · obtain ⟨C, x, y⟩ := rf z
        obtain ⟨C', x', y'⟩ := push_renames (A.ren g) K x
        exact ⟨C', x', by rw [y', y, Expr.ren_ren]⟩
      · intro m T j z
        by_cases e : m = n ∧ T = D
        · obtain ⟨rfl, rfl⟩ := e
          simp only [Places.push, and_self, ite_true, Option.some.injEq] at z
          subst z; simp [Places.push, under]
        · simp only [Places.push, e, ite_false, Option.map_eq_some_iff] at z
          obtain ⟨j, a, rfl⟩ := z
          simpa [under] using push_moves q (mg a)

/-- Two types of one term are equal. This is a property of the theory, and not of the kernel. No
proof of it is here. -/
def Unique (W : World) (us : List Nat) : Prop := ∀ {G e A B}, Sound W us G →
  Judge W us G (typed e A) → Judge W us G (typed e B) → Types W us G A B

theorem Grown.sound {P G} (h : Grown W us P G) : Sound W us G := by
  induction h with
  | nil => exact .nil
  | push _ _ _ t ih => exact ih.cons t

/-- Two terms are equal in some context. -/
def Joined (W : World) (us : List Nat) (a b : Term) : Prop := ∃ P G x y A, Grown W us P G ∧
  Views P 0 a x ∧ Views P 0 b y ∧ Judge W us G (typed x A) ∧ Judge W us G (typed y A) ∧
  Judge W us G (same x y A)

/-- A term that has a type in some context. -/
def Settled (W : World) (us : List Nat) (a : Term) : Prop := ∃ P G x A, Grown W us P G ∧
  Views P 0 a x ∧ Judge W us G (typed x A)

theorem Joined.refl {a} (h : Settled W us a) : Joined W us a a :=
  let ⟨P, G, x, A, b, v, t⟩ := h; ⟨P, G, x, x, A, b, v, v, t, t, .refl t⟩

theorem Joined.symm {a b} (h : Joined W us a b) : Joined W us b a :=
  let ⟨P, G, x, y, A, g, v, w, s, t, e⟩ := h; ⟨P, G, y, x, A, g, w, v, t, s, .symm e⟩

/-- Equality in some context is transitive, although the two contexts can be different. -/
theorem Joined.trans (sw : Sealed W) (uniq : Unique W us) {a b c} (h : Joined W us a b)
    (k : Joined W us b c) : Joined W us a c := by
  obtain ⟨P, G, x, y, A, gp, va, vb, tx, ty, e⟩ := h
  obtain ⟨Q, H, y', z, B, gq, vb', vc, ty', tz, e'⟩ := k
  obtain ⟨R, K, f, g, _, mf, rf, mg, rg, gr⟩ := merge sw gp.fits gq
  obtain q := (vb.move_top mf).unique (vb'.move_top mg)
  have t1 := ty.ren sw rf
  have t2 := ty'.ren sw rg
  have e2 := e'.ren sw rg
  simp only [Form.ren, ← q] at t1 t2 e2
  have c := uniq (gr gp).sound t2 t1
  exact ⟨R, K, _, _, _, gr gp, va.move_top mf, vc.move_top mg, tx.ren sw rf, c.typed (tz.ren sw rg),
    (e.ren sw rf).trans (c.same e2)⟩

open Classical in
/-- The places of the variables in a scope. -/
noncomputable def placed (S : Scope) : Places := fun n T => match S n with
  | some (i, T') => if T = T' then some i else none
  | none => none

theorem placed_of {S : Scope} {n i T} (h : S n = some (i, T)) : placed S n T = some i := by
  simp [placed, h]

theorem placed_inv {S : Scope} {n i T} (h : placed S n T = some i) : S n = some (i, T) := by
  simp only [placed] at h
  split at h
  · split at h
    · next q e => subst e; cases h; exact q
    · cases h
  · cases h

theorem Sees.views {S k t e} (h : Sees S k t e) : Views (placed S) k t e := by
  induction h with
  | var l => exact .var l
  | free q => exact .free (placed_of q)
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | natural n l r => exact .natural n l r
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | proj c i _ x => exact .proj c i x

theorem Agrees.fits {S G} (h : Agrees W us S G) : Fits (placed S) G := fun q => by
  obtain ⟨_, A, _, x, y, _⟩ := h (placed_inv q)
  exact ⟨A, x, y.views⟩

/-- A context of the kernel that agrees with its scope and that is a part of a grown context. -/
def Standing (W : World) (us : List Nat) (S : Scope) (G : List Expr) : Prop := Agrees W us S G ∧ Sound W us G ∧
  ∃ Q H f, Grown W us Q H ∧ Moves f (placed S) Q ∧ Renames f G H

/-- More local variables do not make more terms equal, and equal terms have the same types. This is a property of the theory, and not of
the kernel. No proof of it is here. The two terms use only variables of the scope `S`. The map `f` keeps these variables apart.
Without the scope, the property is false: `unscoped_conservative` proves that. -/
def Conservative (W : World) (us : List Nat) : Prop := ∀ {S G Q H f a b x y A B C},
  Standing W us S G → Grown W us Q H → Moves f (placed S) Q → Renames f G H → Sees S 0 a x → Sees S 0 b y →
  Judge W us G (typed x A) → Judge W us G (typed y B) →
  Judge W us H (same (x.ren f) (y.ren f) C) →
    Judge W us G (same x y A) ∧ Judge W us G (typed y A)

theorem empty_standing : Standing W us (fun _ => none) [] :=
  ⟨empty_agrees, .nil, _, _, id, .nil, fun {n T i} q => absurd q (by simp [placed]),
    fun {i A} q => absurd q (by simp)⟩

theorem Standing.push (sw : Sealed W) {S G L D A l} (h : Standing W us S G) (low : D.top ≤ L)
    (sD : Sees S 0 D A) (hA : Judge W us G (typed A (.sort l))) :
    Standing W us (S.push L D) (A :: G) := by
  refine ⟨Agrees.push sw h.1 low sD hA, h.2.1.cons hA, ?_⟩
  obtain ⟨_, _, Q, H, f, gr, mv, rn⟩ := h
  have rD := sD.views.move_top mv
  have old : ∀ {m T j}, placed (S.push L D) m T = some j →
      (m = L ∧ T = D ∧ j = 0) ∨ ∃ k, j = k + 1 ∧ placed S m T = some k := by
    intro m T j z
    have z := placed_inv z
    simp only [Scope.push] at z
    split at z
    · next e => cases z; exact .inl ⟨e, rfl, rfl⟩
    · split at z
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at z
        obtain ⟨⟨k, T'⟩, a, rfl, rfl⟩ := z
        exact .inr ⟨k, rfl, placed_of a⟩
      · cases z
  cases q : Q L D with
  | some i =>
    let g : Nat → Nat := fun j => match j with | 0 => i | j + 1 => f j
    have shift : ∀ e : Expr, (e.lift 1 0).ren g = e.ren f := fun e => by
      rw [← succ_ren, Expr.ren_ren]
    refine ⟨Q, H, g, gr, ?_, ?_⟩
    · intro m T j z
      rcases old z with ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, a⟩
      · exact q
      · exact mv a
    · intro j B z
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at z
        subst z
        obtain ⟨C, x, y⟩ := gr.fits q
        exact ⟨C, x, by rw [Nat.zero_add, shift]; exact y.unique rD⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at z
        obtain ⟨C, x, y⟩ := rn z
        refine ⟨C, x, y.trans ?_⟩
        rw [← shift, Expr.lift_merge B (j + 1) 1 0 0 (by omega) (by omega)]
  | none =>
    refine ⟨Q.push L D, A.ren f :: H, under 1 f, gr.push q rD (hA.ren sw rn), ?_, rn.under A⟩
    intro m T j z
    rcases old z with ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, a⟩
    · simp [Places.push, under]
    · simpa [under] using push_moves q (mv a)

theorem Standing.settled (sw : Sealed W) {S G t x A} (h : Standing W us S G) (v : Sees S 0 t x)
    (ty : Judge W us G (typed x A)) : Settled W us t :=
  let ⟨_, _, Q, H, _, gr, mv, rn⟩ := h
  ⟨Q, H, _, _, gr, v.views.move_top mv, ty.ren sw rn⟩

/-- Two typed terms are equal at each type of the first one. -/
def SameAt (W : World) (us : List Nat) (t m : Term) : Prop := ∀ S G, Standing W us S G →
  ∀ x y A, Sees S 0 t x → Sees S 0 m y → Judge W us G (typed x A) →
    (∃ B, Judge W us G (typed y B)) → Judge W us G (same x y A) ∧ Judge W us G (typed y A)

/-- Equality in some context gives equality in each context where the two terms have types. -/
theorem Joined.at (sw : Sealed W) (cons : Conservative W us) {a b} (h : Joined W us a b) :
    SameAt W us a b := by
  intro S G ag x y A sx sy tx ⟨B, ty⟩
  obtain ⟨Q, H, x', y', C, gq, va, vb, _, _, e⟩ := h
  have st := ag
  obtain ⟨_, _, P, F, p, gp, mp, rp⟩ := ag
  obtain ⟨R, K, f, g, _, mf, rf, mg, rg, gr⟩ := merge sw gp.fits gq
  have qx := ((sx.views.move_top mp).move_top mf).unique (va.move_top mg)
  have qy := ((sy.views.move_top mp).move_top mf).unique (vb.move_top mg)
  have e2 := e.ren sw rg
  simp only [Form.ren, ← qx, ← qy, Expr.ren_ren] at e2
  exact cons st (gr gp) (fun q => mf (mp q)) (rp.comp rf) sx sy tx ty e2

/-- What status 0 of `equal` means: the terms are the same, or they are equal in some context. -/
def Alike (W : World) (us : List Nat) (a b : Term) : Prop := a = b ∨ Joined W us a b

theorem Alike.symm {a b} (h : Alike W us a b) : Alike W us b a := h.imp Eq.symm Joined.symm

theorem Alike.trans (sw : Sealed W) (uniq : Unique W us) {a b c} (h : Alike W us a b)
    (k : Alike W us b c) : Alike W us a c := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  · exact .inr (h.trans sw uniq k)

theorem Alike.at (sw : Sealed W) (cons : Conservative W us) {a b} (h : Alike W us a b) :
    SameAt W us a b := by
  rcases h with rfl | h
  · intro S G _ x y A sx sy tx _
    obtain rfl := sx.unique sy
    exact ⟨.refl tx, tx⟩
  · exact h.at sw cons

end Lanoda.Shell
