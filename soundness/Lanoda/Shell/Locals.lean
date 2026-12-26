import Lanoda.Shell.Typed
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

/-- The meaning of each local variable of the kernel: its place in the context, and its type. -/
abbrev Scope := Nat → Option (Nat × Term)

/-- The scope after the kernel opens a binder with the local variable `L` of type `D`. Only the
older variables stay in scope. -/
def Scope.push (S : Scope) (L : Nat) (D : Term) : Scope := fun n =>
  if n = L then some (0, D) else if n < L then (S n).map fun p => (p.1 + 1, p.2) else none

/-- The kernel term under `k` binders is this expression. Each local variable must carry the type
that the scope gives it. -/
inductive Sees (S : Scope) : Nat → Term → Expr → Prop
  | var {k n} : n < k → Sees S k (.var n) (.bvar n)
  | free {k n i t} : S n = some (i, t) → Sees S k (.free n t) (.bvar (k + i))
  | sort {k} (l) : Sees S k (.sort l) (.sort l)
  | const {k} (c : Nat) (ls) : Sees S k (.const c ls) (.const c ls)
  | app {k f a x y} : Sees S k f x → Sees S k a y → Sees S k (.app f a) (.app x y)
  | lam {k f a x y} : Sees S k f x → Sees S (k + 1) a y → Sees S k (.lam f a) (.lam x y)
  | pi {k f a x y} : Sees S k f x → Sees S (k + 1) a y → Sees S k (.pi f a) (.pi x y)
  | letE {k t v b x y z} : Sees S k t x → Sees S k v y → Sees S (k + 1) b z →
      Sees S k (.letE t v b) (.letE x z y)
  | proj {k t x} (c i : Nat) : Sees S k t x → Sees S k (.proj c i t) (.proj c i x)
  | natural {k} (n l r) : Sees S k (.natural n l r) (.const (Full.literal n) [])

theorem Sees.unique {S k t e} (h : Sees S k t e) : ∀ {f}, Sees S k t f → e = f := by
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

theorem Sees.of_app {S k f a e} (h : Sees S k (.app f a) e) : ∃ x y, e = .app x y ∧ Sees S k f x ∧
    Sees S k a y := by
  cases h with | app x y => exact ⟨_, _, rfl, x, y⟩

theorem Sees.of_lam {S k D b e} (h : Sees S k (.lam D b) e) : ∃ x y, e = .lam x y ∧ Sees S k D x ∧
    Sees S (k + 1) b y := by
  cases h with | lam x y => exact ⟨_, _, rfl, x, y⟩

theorem Sees.of_pi {S k D b e} (h : Sees S k (.pi D b) e) : ∃ x y, e = .pi x y ∧ Sees S k D x ∧
    Sees S (k + 1) b y := by
  cases h with | pi x y => exact ⟨_, _, rfl, x, y⟩

theorem Sees.of_let {S k D v b e} (h : Sees S k (.letE D v b) e) : ∃ x y z, e = .letE x z y ∧
    Sees S k D x ∧ Sees S k v y ∧ Sees S (k + 1) b z := by
  cases h with | letE x y z => exact ⟨_, _, _, rfl, x, y, z⟩

theorem Sees.bound {S k t e} (h : Sees S k t e) : t.bound ≤ k := by
  induction h <;> simp only [Term.bound] at * <;> omega

/-- More binders move the local variables. -/
theorem Sees.shift {S j t e} (h : Sees S j t e) (k) : Sees S (j + k) t (e.lift k j) := by
  induction h with
  | @var j n l => simpa [Expr.lift, l] using Sees.var (S := S) (show n < j + k by omega)
  | @free j n i t l =>
    have := Sees.free (k := j + k) l
    rw [show j + k + i = j + i + k by omega] at this
    simpa [Expr.lift, show ¬j + i < j by omega] using this
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | natural n l r => exact .natural n l r
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x (by rw [Nat.add_right_comm]; exact y)
  | pi _ _ x y => exact .pi x (by rw [Nat.add_right_comm]; exact y)
  | letE _ _ _ x y z => exact .letE x y (by rw [Nat.add_right_comm]; exact z)
  | proj c i _ x => exact .proj c i x

/-- A new local variable moves the others, when its number is new. -/
theorem Sees.grow {S L D k t e} (h : Sees S k t e) (low : t.top ≤ L) :
    Sees (S.push L D) k t (e.lift 1 k) := by
  induction h with
  | @var k n l => simpa [Expr.lift, l] using Sees.var (S := S.push L D) l
  | @free k n i t l =>
    simp only [Term.top] at low
    have := Sees.free (S := S.push L D) (k := k) (n := n) (i := i + 1) (t := t)
      (by simp [Scope.push, l, show n ≠ L by omega, show n < L by omega])
    simpa [Expr.lift, show ¬k + i < k by omega, Nat.add_assoc] using this
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | natural n l r => exact .natural n l r
  | app _ _ x y => simp only [Term.top] at low; exact .app (x (by omega)) (y (by omega))
  | lam _ _ x y => simp only [Term.top] at low; exact .lam (x (by omega)) (y (by omega))
  | pi _ _ x y => simp only [Term.top] at low; exact .pi (x (by omega)) (y (by omega))
  | letE _ _ _ x y z =>
    simp only [Term.top] at low; exact .letE (x (by omega)) (y (by omega)) (z (by omega))
  | proj c i _ x => simp only [Term.top] at low; exact .proj c i (x (by omega))

/-- The substitution of the kernel is the substitution of the theory. -/
theorem Sees.fill {S a x} (ha : Sees S 0 a x) {j t e} (h : Sees S j t e) : ∀ {k}, j = k + 1 →
    Sees S k (t.fill [a] k) (e.subst x k) := by
  induction h with
  | @var j n l =>
    rintro k rfl
    simp only [Term.fill, Expr.subst]
    by_cases q : n < k
    · simp only [q, ite_true]; exact .var q
    · obtain rfl : n = k := by omega
      have := ha.shift n
      simpa using this
  | @free j n i t l =>
    rintro k rfl
    have := Sees.free (k := k) l
    simp only [Term.fill, Expr.subst, show ¬k + 1 + i < k by omega, ite_false,
      show ¬k + 1 + i = k by omega]
    rwa [show k + 1 + i - 1 = k + i by omega]
  | sort l => rintro k rfl; exact .sort l
  | const c ls => rintro k rfl; exact .const c ls
  | natural n l r => rintro k rfl; exact .natural n l r
  | app _ _ x y => rintro k rfl; exact .app (x rfl) (y rfl)
  | lam _ _ x y => rintro k rfl; exact .lam (x rfl) (y rfl)
  | pi _ _ x y => rintro k rfl; exact .pi (x rfl) (y rfl)
  | letE _ _ _ x y z => rintro k rfl; exact .letE (x rfl) (y rfl) (z rfl)
  | proj c i _ x => rintro k rfl; exact .proj c i (x rfl)

/-- A new local variable in place of a bound variable does not change the expression. -/
theorem Sees.open {S L D j t e} (h : Sees S j t e) (low : t.top ≤ L) : ∀ {k}, j = k + 1 →
    Sees (S.push L D) k (t.fill [.free L D] k) e := by
  induction h with
  | @var j n l =>
    rintro k rfl
    simp only [Term.fill]
    by_cases q : n < k
    · simp only [q, ite_true]; exact .var q
    · obtain rfl : n = k := by omega
      have := Sees.free (S := S.push L D) (k := n) (n := L) (i := 0) (t := D) (by simp [Scope.push])
      simpa using this
  | @free j n i t l =>
    rintro k rfl
    simp only [Term.top] at low
    have := Sees.free (S := S.push L D) (k := k) (n := n) (i := i + 1) (t := t)
      (by simp [Scope.push, l, show n ≠ L by omega, show n < L by omega])
    rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | sort l => rintro k rfl; exact .sort l
  | const c ls => rintro k rfl; exact .const c ls
  | natural n l r => rintro k rfl; exact .natural n l r
  | app _ _ x y =>
    rintro k rfl; simp only [Term.top] at low; exact .app (x (by omega) rfl) (y (by omega) rfl)
  | lam _ _ x y =>
    rintro k rfl; simp only [Term.top] at low; exact .lam (x (by omega) rfl) (y (by omega) rfl)
  | pi _ _ x y =>
    rintro k rfl; simp only [Term.top] at low; exact .pi (x (by omega) rfl) (y (by omega) rfl)
  | letE _ _ _ x y z =>
    rintro k rfl; simp only [Term.top] at low
    exact .letE (x (by omega) rfl) (y (by omega) rfl) (z (by omega) rfl)
  | proj c i _ x => rintro k rfl; simp only [Term.top] at low; exact .proj c i (x (by omega) rfl)

/-- The abstraction of the last local variable does not change the expression. -/
theorem Sees.close {S : Scope} {L D k t e} (h : Sees (S.push L D) k t e) :
    Sees S (k + 1) (t.bind L 1 k) e := by
  induction h with
  | @var k n l => exact .var (by omega)
  | @free k n i t l =>
    simp only [Term.bind]
    by_cases q : n = L
    · subst q
      simp only [Scope.push, ite_true, Option.some.injEq, Prod.mk.injEq] at l
      rw [← l.1]
      have := Sees.var (S := S) (show k < k + 1 by omega)
      simpa using this
    · simp only [Scope.push, q, ite_false] at l
      by_cases o : n < L
      · rw [if_pos o] at l ⊢
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at l
        obtain ⟨⟨j, t'⟩, a, b, c⟩ := l
        simp only at b c
        subst b c
        have := Sees.free (S := S) (k := k + 1) a
        rwa [show k + 1 + j = k + (j + 1) by omega] at this
      · simp [o] at l
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | natural n l r => exact .natural n l r
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | proj c i _ x => exact .proj c i x

/-- A term that has a meaning after a substitution had one before it. -/
theorem Sees.unfill {S v x} (hv : Sees S 0 v x) : ∀ {t : Term} {k y}, Sees S k (t.fill [v] k) y →
    ∃ z, Sees S (k + 1) t z := by
  intro t
  induction t with
  | var n =>
    intro k y h
    simp only [Term.fill] at h
    split at h
    · exact ⟨_, .var (by omega)⟩
    · by_cases q : n = k
      · subst q; exact ⟨_, .var (by omega)⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at h
        cases h with
        | var l => simp at l; omega
  | sort l => intro k y _; exact ⟨_, .sort l⟩
  | const c ls => intro k y h; cases h with | const c ls => exact ⟨_, .const c ls⟩
  | natural n l r => intro k y _; exact ⟨_, .natural n l r⟩
  | app f a p q =>
    intro k y h; cases h with
    | app r s => obtain ⟨_, r⟩ := p r; obtain ⟨_, s⟩ := q s; exact ⟨_, .app r s⟩
  | lam f a p q =>
    intro k y h; cases h with
    | lam r s => obtain ⟨_, r⟩ := p r; obtain ⟨_, s⟩ := q s; exact ⟨_, .lam r s⟩
  | pi f a p q =>
    intro k y h; cases h with
    | pi r s => obtain ⟨_, r⟩ := p r; obtain ⟨_, s⟩ := q s; exact ⟨_, .pi r s⟩
  | letE t u b p q r =>
    intro k y h; cases h with
    | letE i j l =>
      obtain ⟨_, i⟩ := p i; obtain ⟨_, j⟩ := q j; obtain ⟨_, l⟩ := r l; exact ⟨_, .letE i j l⟩
  | free n T _ => intro k y h; cases h with | free l => exact ⟨_, .free l⟩
  | proj c i e p =>
    intro k y h; cases h with
    | proj c i r => obtain ⟨_, r⟩ := p r; exact ⟨_, .proj c i r⟩
  | _ => intro k y h; cases h

/-- The scope agrees with the context of the theory. Each type mentions only older variables, and
it is a type. -/
def Agrees (W : World) (us : List Nat) (S : Scope) (G : List Expr) : Prop :=
  ∀ {n i T}, S n = some (i, T) → T.top ≤ n ∧ ∃ A l, G[i]? = some A ∧
    Sees S 0 T (A.lift (i + 1) 0) ∧ Judge W us G (typed (A.lift (i + 1) 0) (.sort l))

/-- The kernel term `t` has the kernel type `T`. -/
def Has (W : World) (us : List Nat) (S : Scope) (G : List Expr) (t T : Term) : Prop :=
  ∃ e A, Sees S 0 t e ∧ Sees S 0 T A ∧ Judge W us G (typed e A)

/-- The kernel terms `t` and `m` are equal at each type of `t`, in this context. -/
def Here (W : World) (us : List Nat) (S : Scope) (G : List Expr) (t m : Term) : Prop :=
  ∀ e, Sees S 0 t e → ∃ y, Sees S 0 m y ∧ Steps W us G e y


variable {W : World} {us : List Nat} {S : Scope} {G : List Expr}

theorem empty_agrees : Agrees W us (fun _ => none) [] := fun h => by simp at h

/-- The scope and the context agree after the kernel opens a binder. -/
theorem Agrees.push (sw : Sealed W) (h : Agrees W us S G) {L D A l} (low : D.top ≤ L)
    (sD : Sees S 0 D A) (hA : Judge W us G (typed A (.sort l))) :
    Agrees W us (S.push L D) (A :: G) := by
  intro n i T q
  by_cases e : n = L
  · subst e
    simp only [Scope.push, ite_true, Option.some.injEq, Prod.mk.injEq] at q
    obtain ⟨rfl, rfl⟩ := q
    have := hA.weaken sw (D := [A]) .zero
    simp only [Form.lift, List.length_singleton, Expr.lift, List.singleton_append] at this
    exact ⟨low, A, l, by simp, by simpa using sD.grow low, by simpa using this⟩
  · by_cases o : n < L
    · simp only [Scope.push, e, o, ite_true, ite_false, Option.map_eq_some_iff, Prod.mk.injEq] at q
      obtain ⟨⟨j, T'⟩, a, b, c⟩ := q
      simp only at b c
      subst b c
      obtain ⟨x, B, m, y, z, w⟩ := h a
      have g := z.grow (L := L) (D := D) (by omega)
      have e2 := w.weaken sw (D := [A]) .zero
      have e1 := Expr.lift_merge B (j + 1) 1 0 0 (by omega) (by omega)
      simp only [Form.lift, List.length_singleton, Expr.lift, List.singleton_append] at e2
      rw [e1] at g e2
      exact ⟨x, B, m, by simpa using y, g, e2⟩
    · simp [Scope.push, e, o] at q

/-- The rule of `infer` for a local variable. -/
theorem Has.free (h : Agrees W us S G) {n T i} (q : S n = some (i, T)) :
    Has W us S G (.free n T) T := by
  obtain ⟨_, A, _, x, y, _⟩ := h q
  exact ⟨_, _, .free q, y, by simpa using Judge.bvar x⟩

/-- The rule of `infer` for a universe. -/
theorem Has.sort {l} (h : l.Scoped us) : Has W us S G (.sort l) (.sort (.succ l)) :=
  ⟨_, _, .sort l, .sort _, .sort h⟩

/-- The rule of `infer` for a lambda. The kernel opens the body with a new variable. -/
theorem Has.lam {L D b B l} (low : b.top ≤ L) (hD : Has W us S G D (.sort l)) (sb : ∃ y, Sees S 1 b y)
    (hb : ∀ A, Sees S 0 D A → Has W us (S.push L D) (A :: G) (b.fill [.free L D] 0) B) :
    Has W us S G (.lam D b) (.pi D (B.bind L 1 0)) := by
  obtain ⟨A, S, x, s, t⟩ := hD
  cases s
  obtain ⟨y, sy⟩ := sb
  obtain ⟨e, C, p, q, r⟩ := hb A x
  obtain rfl := p.unique (sy.open low rfl)
  exact ⟨_, _, .lam x sy, .pi x q.close, .lam t r⟩

/-- The rule of `infer` for a function type. -/
theorem Has.pi {L D b l m} (low : b.top ≤ L) (hD : Has W us S G D (.sort l)) (sb : ∃ y, Sees S 1 b y)
    (hb : ∀ A, Sees S 0 D A → Has W us (S.push L D) (A :: G) (b.fill [.free L D] 0) (.sort m)) :
    Has W us S G (.pi D b) (.sort (.imax l m)) := by
  obtain ⟨A, S, x, s, t⟩ := hD
  cases s
  obtain ⟨y, sy⟩ := sb
  obtain ⟨e, C, p, q, r⟩ := hb A x
  cases q
  obtain rfl := p.unique (sy.open low rfl)
  exact ⟨_, _, .pi x sy, .sort _, .pi t r⟩

/-- The rule of `infer` for an application. -/
theorem Has.app {f a D b} (hf : Has W us S G f (.pi D b)) (ha : Has W us S G a D) :
    Has W us S G (.app f a) (b.fill [a] 0) := by
  obtain ⟨x, P, p, q, r⟩ := hf
  cases q with
  | pi qd qb =>
    obtain ⟨y, A, s, t, u⟩ := ha
    obtain rfl := t.unique qd
    exact ⟨_, _, .app p s, s.fill qb rfl, .app r u⟩

/-- The rule of `infer` for `let`. The kernel puts the value into the body. -/
theorem Has.letE {D v b B l} (hD : Has W us S G D (.sort l)) (hv : Has W us S G v D)
    (sb : ∃ y, Sees S 1 b y) (hb : Has W us S G (b.fill [v] 0) B) :
    Has W us S G (.letE D v b) B := by
  obtain ⟨A, S, x, s, t⟩ := hD
  cases s
  obtain ⟨y, C, p, q, r⟩ := hv
  obtain rfl := q.unique x
  obtain ⟨z, sz⟩ := sb
  obtain ⟨e, E, i, j, k⟩ := hb
  obtain rfl := i.unique (p.fill sz rfl)
  exact ⟨_, _, .letE x p sz, j, .letE t r k⟩

/-- An equal type can replace a type. -/
theorem Has.conv {t A B l} (h : Has W us S G t A) (e : Here W us S G A B)
    (hA : Has W us S G A (.sort l)) : Has W us S G t B := by
  obtain ⟨x, X, p, q, r⟩ := h
  obtain ⟨y, sy, c⟩ := e X q
  obtain ⟨z, S, i, j, k⟩ := hA
  cases j
  obtain rfl := i.unique q
  exact ⟨x, y, p, sy, .conv r (c _ k).2⟩

theorem Here.refl (t) : Here W us S G t t := fun e h => ⟨e, h, .refl _ _⟩
theorem Here.trans {a b c} (h : Here W us S G a b) (k : Here W us S G b c) :
    Here W us S G a c := fun e s => by
  obtain ⟨y, p, q⟩ := h e s
  obtain ⟨z, r, t⟩ := k y p
  exact ⟨z, r, q.trans t⟩

/-- A step keeps the type of a kernel term. -/
theorem Here.has {t m T} (h : Here W us S G t m) (k : Has W us S G t T) : Has W us S G m T := by
  obtain ⟨e, A, p, q, r⟩ := k
  obtain ⟨y, s, c⟩ := h e p
  exact ⟨y, A, s, q, (c _ r).1⟩

theorem Here.app {f g a} (h : Here W us S G f g) : Here W us S G (.app f a) (.app g a) := by
  intro e s
  cases s with
  | app p q => obtain ⟨y, r, c⟩ := h _ p; exact ⟨_, .app r q, c.app⟩

theorem Here.applied {t u} (h : Here W us S G t u) : ∀ ws : List Term,
    Here W us S G (applied t ws) (applied u ws)
  | [] => h
  | _ :: ws => (Here.applied h ws).app

theorem Here.zeta {D v b} : Here W us S G (.letE D v b) (b.fill [v] 0) := by
  intro e s
  cases s with
  | letE p q r => exact ⟨_, q.fill r rfl, .zeta _ _ _ _⟩

/-- The kernel function `contract`, for terms with local variables. -/
theorem Here.contract (sw : Sealed W) (inj : Injective W us) (sd : Sound W us G) (ws : List Term) {b : Term} :
    ∀ (n) {ds xs : List Term}, ds.length = n → ds.length = xs.length → (∀ x ∈ xs, x.bound = 0) →
    Here W us S G (Shell.applied (lams ds b) (ws ++ xs)) (Shell.applied (b.fill xs 0) ws) := by
  intro n ds xs hn hl hc
  have split : Shell.applied (lams ds b) (ws ++ xs) =
      Shell.applied (Shell.applied (lams ds b) xs) ws := by simp [Shell.applied]
  rw [split]
  refine Here.applied ?_ ws
  clear split
  induction n generalizing ds xs b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.length_eq_zero_iff.1 (hl.symm.trans hn)
    simpa [Shell.applied, lams, fill_nil] using Here.refl b
  | succ n ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have ne : xs ≠ [] := by rintro rfl; simp at hl
    obtain ⟨vs, a, rfl⟩ : ∃ vs a, xs = vs ++ [a] :=
      ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      Nat.add_right_cancel_iff] at hn hl
    have ca : a.bound = 0 := hc a (by simp)
    obtain ⟨es, le, ee⟩ := fill_lams ds b [a] 0
    have first : Shell.applied (lams (d :: ds) b) (vs ++ [a]) =
        Shell.applied (.app (.lam d (lams ds b)) a) vs := by simp [Shell.applied, lams]
    have one : Here W us S G (.app (.lam d (lams ds b)) a) ((lams ds b).fill [a] 0) := by
      intro e s
      cases s with
      | app p q => cases p with
        | lam r t => exact ⟨_, q.fill t rfl, .beta sw inj sd _ _ _⟩
    rw [first, fill_concat ca vs b 0]
    refine (one.applied vs).trans ?_
    rw [ee, hl]
    exact ih (by omega) (by omega) fun q hq => hc q (by simp [hq])

end Lanoda.Shell
