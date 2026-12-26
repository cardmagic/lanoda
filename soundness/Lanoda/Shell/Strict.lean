import Lanoda.Shell.Headers
/-! Positivity in the theory, and the contexts of the fields of a constructor. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem Sees.unused {S : Scope} {C : Int → Prop} {N : Nat → Prop} (sub : ∀ c : Nat, N c → C c) (big : ∀ c, N c → c < 2 ^ 64) {k t e}
    (h : Sees S k t e) (q : ¬t.Mentions C) : ¬e.Uses N := by
  induction h with
  | var | free | sort => exact id
  | const c ls => exact fun u => q (sub c u)
  | natural n _ _ => exact fun u => by have := big _ u; simp only [Full.literal] at this; omega
  | app _ _ x y | lam _ _ x y | pi _ _ x y =>
    simp only [Term.Mentions, not_or] at q
    exact fun u => u.elim (x q.1) (y q.2)
  | letE _ _ _ x y z =>
    simp only [Term.Mentions, not_or] at q
    exact fun u => u.elim (x q.1) fun u => u.elim (y q.2.1) (z q.2.2)
  | proj c i _ x =>
    simp only [Term.Mentions, not_or] at q
    exact fun u => u.elim (x q.1) fun u => q.2 (sub c u)

theorem Like.fill {a b : Term} (h : Like a b) (xs) : ∀ k, Like (a.fill xs k) (b.fill xs k) := by
  induction h with
  | refl a => exact fun k => .refl _
  | sort q => exact fun k => .sort q
  | const c q => exact fun k => .const c q
  | app _ _ x y => exact fun k => .app (x k) (y k)
  | lam _ _ x y => exact fun k => .lam (x k) (y _)
  | pi _ _ x y => exact fun k => .pi (x k) (y _)
  | letE _ _ _ x y z => exact fun k => .letE (x k) (y k) (z _)
  | proj c i _ x => exact fun k => .proj c i (x k)

theorem Strip.done {t C} (h : Strip t [] C) : C = t := by cases h; rfl

theorem Strip.last {t as x C} (h : Strip t (as ++ [x]) C) : ∃ D b, Strip t as (.pi D b) ∧ C = b.fill [x] 0 := by
  generalize e : as ++ [x] = cs at h
  induction h generalizing as with
  | nil => simp at e
  | @cons D b a cs C h ih =>
    cases as with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨D, b, .nil, h.done⟩
    | cons a' as =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨D', b', h', q⟩ := ih e
      exact ⟨D', b', .cons h', q⟩

/-- The kernel strips the parameters of the type of a constructor. The result is the rest that the check of the header found. -/
theorem stripped {T : Typing R} {t Ps P} (h : Matches T t Ps P) {a} (l : Like a t) : ∀ {m0}, Strip a (locals 0 Ps).reverse m0 → Like m0 P := by
  induction h with
  | nil => intro m0 s; cases s; exact l
  | @snoc Ps D b E _ _ ih =>
    intro m0 s
    rw [locals_snoc, List.reverse_cons, Nat.zero_add] at s
    obtain ⟨D', b', s', rfl⟩ := s.last
    cases ih s' with
    | refl => exact .refl _
    | pi _ q => exact q.fill _ 0

theorem Opens.matches {T : Typing R} (refl : ∀ t, T.same t t) {t Ps P} (h : Opens 0 t Ps P) : Matches T t Ps P := by
  induction h with
  | nil => exact .nil
  | snoc _ _ _ ih => simpa using ih.snoc (refl _)

theorem Laid.length {Rs S G} (h : Laid W us Rs S G) : G.length = Rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Laid.place {Rs S G} (h : Laid W us Rs S G) : ∀ {i D}, Rs.reverse[i]? = some D → S i = some (Rs.length - 1 - i, D) := by
  induction h with
  | nil => intro i D q; simp at q
  | @cons Rs S G E A l _ _ _ _ ih =>
    intro i D q
    rw [List.reverse_cons] at q
    by_cases lt : i < Rs.length
    · rw [List.getElem?_append_left (by simpa using lt)] at q
      simp only [Scope.push, ite_eq_right (show ¬i = Rs.length by omega), ite_eq_left lt, ih q, Option.map_some, List.length_cons]
      congr 2; omega
    · rw [List.getElem?_append_right (by simpa using lt)] at q
      have e : i = Rs.length := by
        have := (List.getElem?_eq_some_iff.1 q).1
        simp at this lt; omega
      subst e
      simp at q
      simp [Scope.push, q]

theorem Laid.prior {Xs Rs S G} (h : Laid W us (Xs ++ Rs) S G) : ∃ S G, Laid W us Rs S G := by
  induction Xs generalizing S G with
  | nil => exact ⟨_, _, h⟩
  | cons _ _ ih => cases h with | cons f _ _ _ => exact ih f

theorem Shared.wide (sw : Sealed W) {Rs t} (h : Shared W us Rs t) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → Shared W us (Xs ++ Rs) t
  | [], _ => h
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, T, g, v, k⟩ := Shared.wide sw h (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have tp := v.top (f'.standing sw).1 f'.none
      exact ⟨_, _, _, _, f'.cons lo sD hD, v.grow tp, k.weaken (D := [_]) sw .zero⟩

theorem Shared.step {Rs t m} (sw : Sealed W) (h : Shared W us Rs t) (e : Equal W us t m) : Shared W us Rs m := by
  obtain ⟨S, G, x, T, f, v, k⟩ := h
  obtain ⟨y, w, q⟩ := e S G (f.standing sw) x T v k
  exact ⟨S, G, y, T, f, w, (q T k).1⟩

theorem Shared.like (sw : Sealed W) (lw : Lawful W us) {Rs m t} (h : Shared W us Rs t) (l : Like m t) : Shared W us Rs m := by
  obtain ⟨S, G, x, T, f, v, k⟩ := h
  obtain ⟨y, w, q⟩ := l.sees v
  have e := Judge.alikened sw lw k (f.standing sw).2.1 rfl q
  exact ⟨S, G, y, T, f, w, (e.regular sw lw (f.standing sw).2.1).2.1⟩

theorem Shared.closed {Rs t} (h : Shared W us Rs t) : Closes t :=
  let ⟨_, _, _, _, _, v, _⟩ := h
  Nat.le_zero.1 v.bound

theorem Shared.head {Rs : List Term} {p : Term} : ∀ {ws}, Shared W us Rs (applied p ws) → Shared W us Rs p
  | [], h => h
  | w :: ws, h => by
    obtain ⟨S, G, x, T, f, v, k⟩ := h
    obtain ⟨y, z, rfl, sy, _⟩ := Sees.of_app (f := applied p ws) (a := w) v
    obtain ⟨_, _, ty, _⟩ := app_inv k
    exact Shared.head (ws := ws) ⟨S, G, y, _, f, sy, ty⟩

theorem Sees.applied {S : Scope} {p : Term} : ∀ {ws x}, Sees S 0 (applied p ws) x → ∃ h es, x = apps h es ∧ Sees S 0 p h ∧ SeesAll S ws.reverse es
  | [], x, v => ⟨x, [], rfl, v, .nil⟩
  | w :: ws, _, v => by
    obtain ⟨y, z, rfl, sy, sz⟩ := Sees.of_app (f := Shell.applied p ws) (a := w) v
    obtain ⟨h, es, rfl, sh, q⟩ := Sees.applied sy
    refine ⟨h, es ++ [z], apps_snoc.symm, sh, ?_⟩
    rw [List.reverse_cons]
    exact q.append (.cons sz .nil)

theorem SeesAll.all {S : Scope} {ts es} (h : SeesAll S ts es) : ∀ e ∈ es, ∃ t ∈ ts, Sees S 0 t e := by
  induction h with
  | nil => intro e m; cases m
  | cons a _ ih =>
    intro e m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_cons_self .., a⟩
    · obtain ⟨t, q, s⟩ := ih e m
      exact ⟨t, List.mem_cons_of_mem _ q, s⟩

theorem sees_locals {S : Scope} {n : Nat} {Ps : List Term} : (∀ i D, Ps[i]? = some D → S i = some (n - 1 - i, D)) →
    SeesAll S (locals 0 Ps).reverse ((List.range Ps.length).map fun i => .bvar (n - 1 - i)) := by
  generalize e : Ps.reverse = Rs
  obtain rfl : Ps = Rs.reverse := by rw [← e, List.reverse_reverse]
  clear e
  induction Rs with
  | nil => intro _; exact .nil
  | cons D Rs ih =>
    intro h
    rw [List.reverse_cons] at h ⊢
    generalize Rs.reverse = Ps at h ih ⊢
    rw [locals_snoc, List.reverse_cons, List.length_append, List.length_singleton, List.range_succ, List.map_append]
    refine (ih fun i E q => h i E ?_).append (.cons ?_ .nil)
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1]; exact q
    · have := Sees.free (k := 0) (h Ps.length D (by simp))
      simpa using this

/-- The meaning of the head of a family, in each context that starts with the parameters. -/
theorem sees_own {Ps Xs : List Term} {S G} (f : Laid W us (Ps ++ Xs).reverse S G) (c : Nat) :
    Sees S 0 (applied (.const c (us.map .param)) (locals 0 Ps)) (ownHead us c Ps.length G) := by
  have q := sees_locals (S := S) (n := G.length) (Ps := Ps) fun i D q => by
    have lt := (List.getElem?_eq_some_iff.1 q).1
    have := f.place (i := i) (D := D) (by rw [List.reverse_reverse, List.getElem?_append_left lt]; exact q)
    rwa [f.length]
  have := q.apply (.const (S := S) (k := 0) c (us.map .param))
  rwa [List.reverse_reverse] at this
end Lanoda.Shell
