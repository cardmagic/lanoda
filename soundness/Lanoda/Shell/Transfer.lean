import Lanoda.Shell.Phase
import Lanoda.Shell.Enlarge
/-! A larger theory keeps the equalities of the terms that have a type in the smaller theory. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form
variable {W W' : World} {us : List Nat}

/-- A term that has a type in a longer context has a type in the shorter context. This is a property of the theory, and not of the kernel.
No proof of it is here. The term uses only variables of the scope `S`. -/
def Strengthens (W : World) (us : List Nat) : Prop := ∀ {S G Q H f a y C}, Standing W us S G → Grown W us Q H → Moves f (placed S) Q →
  Renames f G H → Sees S 0 a y → Judge W us H (typed (y.ren f) C) → ∃ B, Judge W us G (typed y B)

/-- `Conservative` without the scope. An earlier version of this proof used this form as an assumption. -/
def Unscoped (W : World) (us : List Nat) : Prop := ∀ {f G H x y A B C}, (∃ P, Grown W us P H) → Renames f G H →
  Judge W us G (typed x A) → Judge W us G (typed y B) → Judge W us H (same (x.ren f) (y.ren f) C) →
    Judge W us G (same x y A) ∧ Judge W us G (typed y A)

/-- The form without the scope is false for each consistent theory: when one proposition has a proof, all have one.
A map can send two variables to one variable. -/
theorem unscoped_conservative (sw : Sealed W) (h : Unscoped W us) {p q e} (tp : Judge W us [] (typed p (.sort .zero)))
    (tq : Judge W us [] (typed q (.sort .zero))) (te : Judge W us [] (typed e p)) : Judge W us [] (typed e q) := by
  have s : ∀ {G}, Judge W us G (typed (.sort .zero) (.sort (.succ .zero))) := .sort trivial
  have v : ∀ {G i}, G[i]? = some (.sort .zero) → Judge W us G (typed (.bvar i) (.sort .zero)) := fun q => .bvar (A := .sort .zero) q
  have g : Grown W us (Places.push (fun _ _ => none) 0 (.sort .zero)) [.sort .zero] := .push .nil rfl (.sort _) s
  have all : Judge W us [.sort .zero, .sort .zero] (same (.bvar 0) (.bvar 1) (.sort .zero)) := by
    refine (h (f := fun _ => 0) (H := [.sort .zero]) (x := .bvar 0) (y := .bvar 1) (B := .sort .zero) (C := .sort .zero) ⟨_, g⟩ ?_
      (v rfl) (v rfl) (.refl (v rfl))).1
    intro i A q
    match i with
    | 0 => cases q; exact ⟨.sort .zero, rfl, rfl⟩
    | 1 => cases q; exact ⟨.sort .zero, rfl, rfl⟩
    | i + 2 => simp at q
  have a := Judge.sameApp (.sameApp (.sameLam (.refl s) (.sameLam (.refl s) all)) (.refl tq)) (.refl tp)
  have l0 := Judge.sameApp (.beta (a := q) (.lam (l := .succ .zero) s (v (i := 0) rfl)) tq) (.refl tp)
  have l1 := Judge.beta (W := W) (us := us) (G := []) (a := p) (v (G := [.sort .zero]) (i := 0) rfl) tp
  have r0 := Judge.sameApp (.beta (a := q) (.lam (l := .succ .zero) s (v (i := 1) rfl)) tq) (.refl tp)
  have r1 := Judge.beta (tq.weaken sw (D := [.sort .zero]) .zero) tp
  have cancel : (q.lift 1 0).subst p 0 = q := by
    have := Expr.subst_cancel q p 0
    simpa [Expr.lift_zero] using this 0 0 (Nat.le_refl _) (Nat.le_refl _)
  simp [Expr.subst, Expr.lift, Expr.lift_zero] at a l0 l1 r0 r1
  rw [cancel] at r1
  exact .conv te ((l1.symm.trans l0.symm).trans (a.trans (r0.trans r1)))

open Classical in
/-- The variables that two scopes have with the same type. The places come from the first scope. -/
noncomputable def meet (S S' : Scope) : Scope := fun n => match S n, S' n with
  | some (i, T), some (_, T') => if T = T' then some (i, T) else none
  | _, _ => none

theorem meet_inv {S S' : Scope} {n i T} (h : meet S S' n = some (i, T)) : S n = some (i, T) ∧ ∃ j, S' n = some (j, T) := by
  simp only [meet] at h
  split at h
  · next a b =>
    split at h
    · next e => subst e; cases h; exact ⟨a, _, b⟩
    · cases h
  · cases h

theorem meet_of {S S' : Scope} {n i j T} (a : S n = some (i, T)) (b : S' n = some (j, T)) : meet S S' n = some (i, T) := by
  simp [meet, a, b]

/-- A term that both scopes see has only common variables. -/
theorem Sees.meet {S S' : Scope} {k t x} (h : Sees S k t x) : ∀ {x'}, Sees S' k t x' → Sees (meet S S') k t x := by
  induction h with
  | var l => intro _ _; exact .var l
  | free q => intro _ v; cases v with | free q' => exact .free (meet_of q q')
  | sort l => intro _ _; exact .sort l
  | const c ls => intro _ _; exact .const c ls
  | natural n l r => intro _ _; exact .natural n l r
  | app _ _ x y => intro _ v; cases v with | app a b => exact .app (x a) (y b)
  | lam _ _ x y => intro _ v; cases v with | lam a b => exact .lam (x a) (y b)
  | pi _ _ x y => intro _ v; cases v with | pi a b => exact .pi (x a) (y b)
  | letE _ _ _ x y z => intro _ v; cases v with | letE a b c => exact .letE (x a) (y b) (z c)
  | proj c i _ x => intro _ v; cases v with | proj _ _ a => exact .proj c i (x a)

/-- The second scope sees each term that has only common variables. -/
theorem Sees.other {S S' : Scope} {k t x} (h : Sees (Shell.meet S S') k t x) : ∃ x', Sees S' k t x' := by
  induction h with
  | var l => exact ⟨_, .var l⟩
  | free q => obtain ⟨_, j, b⟩ := meet_inv q; exact ⟨_, .free b⟩
  | sort l => exact ⟨_, .sort l⟩
  | const c ls => exact ⟨_, .const c ls⟩
  | natural n l r => exact ⟨_, .natural n l r⟩
  | app _ _ x y => obtain ⟨_, a⟩ := x; obtain ⟨_, b⟩ := y; exact ⟨_, .app a b⟩
  | lam _ _ x y => obtain ⟨_, a⟩ := x; obtain ⟨_, b⟩ := y; exact ⟨_, .lam a b⟩
  | pi _ _ x y => obtain ⟨_, a⟩ := x; obtain ⟨_, b⟩ := y; exact ⟨_, .pi a b⟩
  | letE _ _ _ x y z => obtain ⟨_, a⟩ := x; obtain ⟨_, b⟩ := y; obtain ⟨_, c⟩ := z; exact ⟨_, .letE a b c⟩
  | proj c i _ x => obtain ⟨_, a⟩ := x; exact ⟨_, .proj c i a⟩

/-- The common part of two scopes agrees with the first context. The theories can be different. -/
theorem Standing.meet {S S' G G'} (h : Standing W us S G) (k : Agrees W' us S' G') : Standing W us (meet S S') G := by
  obtain ⟨ag, sd, Q, H, f, gr, mv, rn⟩ := h
  refine ⟨fun {n i T} q => ?_, sd, Q, H, f, gr, fun {m T j} q => mv (placed_of (meet_inv (placed_inv q)).1), rn⟩
  obtain ⟨a, j, b⟩ := meet_inv q
  obtain ⟨lt, A, l, p, s, t⟩ := ag a
  obtain ⟨_, _, _, _, s', _⟩ := k b
  exact ⟨lt, A, l, p, s.meet s', t⟩

theorem Joined.larger (b : Smaller W W') {t m} (h : Joined W us t m) : Joined W' us t m :=
  let ⟨P, G, x, y, A, g, v, w, s, u, e⟩ := h
  ⟨P, G, x, y, A, Grown.larger b g, v, w, Judge.larger b s, Judge.larger b u, Judge.larger b e⟩

/-- A term that is equal to another term in some context has a type in each context that sees it. -/
theorem Joined.typed (sw : Sealed W) (st : Strengthens W us) {a b S G y} (h : Joined W us a b) (ag : Standing W us S G) (sy : Sees S 0 b y) :
    ∃ B, Judge W us G (typed y B) := by
  obtain ⟨Q, H, x', y', C, gq, _, vb, _, ty, _⟩ := h
  have ag' := ag
  obtain ⟨_, _, P, F, p, gp, mp, rp⟩ := ag
  obtain ⟨R, K, f, g, _, mf, rf, mg, rg, gr⟩ := merge sw gp.fits gq
  have qy := ((sy.views.move_top mp).move_top mf).unique (vb.move_top mg)
  have t := ty.ren sw rg
  simp only [Form.ren, ← qy, Expr.ren_ren] at t
  exact st ag' (gr gp) (fun q => mf (mp q)) (rp.comp rf) sy t

/-- The larger theory keeps an equality when the first term has a type in the smaller theory. `equal_not_kept` shows that this is false
for all terms. -/
theorem Equal.larger (b : Smaller W W') (sw : Sealed W) (sw' : Sealed W') (cons : Conservative W' us) (st : Strengthens W' us) {t m}
    (a : Able W us t) (h : Equal W us t m) : Equal W' us t m := by
  intro S' G' ag' x' T' v' _
  obtain ⟨S, G, x, T, ag, v, k⟩ := a
  have am := ag.meet ag'.1
  have vm := v.meet v'
  obtain ⟨y, w, e⟩ := h _ G am x T vm k
  obtain ⟨y', w'⟩ := w.other
  obtain ⟨ty, sm⟩ := e T k
  have j : Joined W us t m := by
    obtain ⟨_, _, Q, H, f, gr, mv, rn⟩ := am
    exact ⟨Q, H, _, _, _, gr, vm.views.move_top mv, w.views.move_top mv, k.ren sw rn, ty.ren sw rn, sm.ren sw rn⟩
  have j' := j.larger b
  refine ⟨y', w', fun U u => ?_⟩
  exact (j'.at sw' cons S' G' ag' x' y' U v' w' u (j'.typed sw' st ag' w')).symm

/-- The larger theory keeps the equalities of a constant of the smaller theory. -/
theorem Equal.larger_const (b : Smaller W W') (sw : Sealed W) (sw' : Sealed W') (cons : Conservative W' us) (st : Strengthens W' us) {c ls m k}
    (known : W.constants c = some k) (h : Equal W us (.const c ls) m) : Equal W' us (.const c ls) m := by
  intro S G ag x T v t
  cases v
  obtain ⟨k', q, len, sc⟩ := const_inv t
  rw [b.constants known] at q
  cases q
  exact Equal.larger b sw sw' cons st ⟨_, _, _, _, empty_standing, .const c ls, .const known len sc⟩ h S G ag _ T (.const c ls) t

/-- The name of each definition that is visible in the state is a constant of the theory. -/
def Covers (W : World) (s : State) : Prop := ∀ c : Nat, Visible s c → s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 →
  ∃ k, W.constants c = some k

/-- The larger theory keeps each reduction that the state uses. Thus `Carried` is not an assumption. -/
theorem Carried.larger {R R' : Setting} {s} (e : Meant W us R) (e' : Meant W' us R') (b : Smaller W W') (sw : Sealed W) (sw' : Sealed W')
    (cons : Conservative W' us) (st : Strengthens W' us) (names : Covers W s) : Carried R R' s where
  reduced := by
    intro a _ i t m _ _ _ r ab
    rw [e.rel] at r
    rw [e.able] at ab
    rw [e'.rel, e'.able]
    exact ⟨Equal.larger b sw sw' cons st ab r, Able.larger b ab⟩
  defined := by
    intro c us' v vs k _ ls m _ r
    rw [e.rel] at r
    rw [e'.rel]
    by_cases neg : c < 0
    · intro S G _ x T v _
      cases v
      omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.1 neg)
    obtain ⟨k', known⟩ := names n vs k
    exact Equal.larger_const b sw sw' cons st known r
end Lanoda.Shell
