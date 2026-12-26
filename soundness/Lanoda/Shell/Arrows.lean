import Lanoda.Shell.Folded
/-! The parts of the type of a rule. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- The meaning of a telescope of products. -/
theorem Lays.telescope {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {m y}, Sees S' 0 m y →
    Sees S 0 (Shell.telescope 6 L 0 Is (m.abs L Is.length)) (pis As y) := by
  induction h with
  | nil => intro m y v; simpa [Shell.telescope, abs_zero, pis] using v
  | @snoc Is As S' G' D A l _ _ sD _ ih =>
    intro m y v
    have := ih (.pi sD v.close)
    rw [abs_pi] at this
    simp only [telescope_snoc, pis_snoc, List.length_append, List.length_singleton, Nat.zero_add]
    simpa [binder] using this

/-- The meaning of a telescope of functions. -/
theorem Lays.functions {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {m y}, Sees S' 0 m y →
    Sees S 0 (Shell.telescope 5 L 0 Is (m.abs L Is.length)) (funs As y) := by
  induction h with
  | nil => intro m y v; simpa [Shell.telescope, abs_zero, funs] using v
  | @snoc Is As S' G' D A l _ _ sD _ ih =>
    intro m y v
    have := ih (.lam sD v.close)
    rw [abs_lam] at this
    simp only [telescope_snoc, funs_snoc, List.length_append, List.length_singleton, Nat.zero_add]
    simpa [binder] using this

/-- The function type with the domains `Es`. No domain and no result uses an argument. -/
def arrows : List Expr → Expr → Expr
  | [], x => x
  | e :: es, x => .pi e ((arrows es x).lift 1 0)

theorem subst_lift_one (x a : Expr) : (x.lift 1 0).subst a 0 = x := by
  have := Expr.subst_cancel x a 0 0 0 (by omega) (by omega)
  simpa [Expr.lift_zero] using this

/-- Each term of `rs` has the type at the same position in `es`. -/
inductive Fills (W : World) (us : List Nat) (G : List Expr) : List Expr → List Expr → Prop
  | nil : Fills W us G [] []
  | cons {e r es rs} : Judge W us G (typed r e) → Fills W us G es rs → Fills W us G (e :: es) (r :: rs)

/-- Arguments of the correct types give the result type. -/
theorem arrows_apply {G es rs} (h : Fills W us G es rs) : ∀ {f x}, Judge W us G (typed f (arrows es x)) → Judge W us G (typed (apps f rs) x) := by
  induction h with
  | nil => exact id
  | cons a _ ih =>
    intro f x k
    have := k.app a
    rw [subst_lift_one] at this
    exact ih this

/-- `t` is the type of the family `y`, and `u` is the type of a recursor after the shared arguments. The domains of the two types are the same. The result of the
recursor is the motive `f` applied to the indices and to the major premise. -/
inductive Tracks : Nat → Expr → Expr → Expr → Expr → Prop
  | done {y f i} : Tracks 0 y f (.sort i) (.pi y (.app (f.lift 1 0) (.bvar 0)))
  | more {n y f A B U} : Tracks n (.app (y.lift 1 0) (.bvar 0)) (.app (f.lift 1 0) (.bvar 0)) B U → Tracks (n + 1) y f (.pi A B) (.pi A U)

theorem Tracks.subst {n y f t u} (h : Tracks n y f t u) (a : Expr) : ∀ k, Tracks n (y.subst a k) (f.subst a k) (t.subst a k) (u.subst a k) := by
  induction h with
  | @done y f i =>
    intro k
    have e : (f.lift 1 0).subst a (k + 1) = (f.subst a k).lift 1 0 := Expr.subst_lift f a 1 0 k (by omega)
    simpa [Expr.subst, e] using Tracks.done (y := y.subst a k) (f := f.subst a k) (i := i)
  | @more n y f A B U _ ih =>
    intro k
    refine .more ?_
    have e : ∀ x : Expr, (x.lift 1 0).subst a (k + 1) = (x.subst a k).lift 1 0 := fun x => Expr.subst_lift x a 1 0 k (by omega)
    simpa [Expr.subst, e] using ih (k + 1)

/-- A recursor with its indices and its major premise has the type that the motive gives. -/
theorem Tracks.spine (inj : Injective W us) (uniq : Unique W us) {G} (sd : Lanoda.Full.Sound W us G) : ∀ {es : List Expr} {n y f t u g x C}, Tracks n y f t u →
    es.length = n → Judge W us G (typed y t) → Judge W us G (typed g u) → Judge W us G (typed (apps y es) C) → Judge W us G (typed x (apps y es)) →
    Judge W us G (typed (apps g (es ++ [x])) (apps f (es ++ [x])))
  | [], _, _, _, _, _, _, x, _, tr, len, _, kg, _, kx => by
    simp only [List.length_nil] at len
    subst len
    cases tr with
    | @done _ f i =>
      have := kg.app kx
      simpa [apps, Expr.subst, subst_lift_one, Expr.lift_zero] using this
  | a :: es, _, y, f, _, _, g, x, C, tr, len, ky, kg, k, kx => by
    simp only [List.length_cons] at len
    subst len
    cases tr with
    | @more _ _ _ A B U tr =>
      have k' : Judge W us G (typed (apps (.app y a) es) C) := k
      obtain ⟨_, h⟩ := apps_head k'
      obtain ⟨A1, B1, ky1, ka, _⟩ := app_inv h
      have ka' := (inj sd (uniq sd ky1 ky)).1.typed ka
      have tr' := tr.subst a 0
      have eq : ∀ z : Expr, (Expr.app (z.lift 1 0) (.bvar 0)).subst a 0 = .app z a := fun z => by simp [Expr.subst, subst_lift_one, Expr.lift_zero]
      rw [eq, eq] at tr'
      exact Tracks.spine inj uniq sd (es := es) tr' rfl (ky.app ka') (kg.app ka') k' kx

/-- A type with a family as its result is not equal to a type that does not use the family. The family must be inert, and no rule can have it in its result.
This is a property of the theory, and not of the kernel. No proof of it is here. -/
def Present (W : World) (us : List Nat) : Prop := ∀ {G : List Expr} {c : Nat} {ls : List Level} {As as : List Expr} {y : Expr} {l : Level}, Lanoda.Full.Sound W us G →
  Inert W c → Unspoken W c → Judge W us G (typed (pis As (apps (.const c ls) as)) (.sort l)) → Types W us G (pis As (apps (.const c ls) as)) y → y.Uses (· = c)

/-- The kernel cannot find a recursive field in one place and a field without the group in the other place, when the two types are equal. -/
theorem absent_apart (pre : Present W us) (sw : Sealed W) (me : Meant W us R) {C : Int → Prop} {c : Nat} (hc : C c) (small : c < 2 ^ 64) (no : Inert W c) (un : Unspoken W c)
    {S G L D x l i As ls as} (st : Standing W us S G) (free : ∀ n, L ≤ n → S n = none) (v : Sees S 0 D x) (k : Judge W us G (typed x (.sort l))) (e : Types W us G (pis As (apps (.const c ls) as)) x)
    (kp : Judge W us G (typed (pis As (apps (.const c ls) as)) (.sort i))) (ab : Absent R C L D) : False := by
  have clean : ∀ {S : Scope} {t z}, Sees S 0 t z → ¬t.Mentions C → ¬z.Uses (· = c) := fun w q =>
    w.unused (C := C) (by rintro _ rfl; exact hc) (by rintro _ rfl; exact small) q
  cases ab with
  | plain q => exact clean v q (pre st.2.1 no un kp e)
  | @reduced m q nm =>
    obtain ⟨z, w, s⟩ := (show Equal W us _ _ by rw [← me.rel]; exact q) S G st x _ v k
    exact clean w nm (pre st.2.1 no un kp (e.step (s _ k).2))
  | @inner Is E b m p nE q nm =>
    obtain ⟨_, _, _, _, _, bd, w, ky, t⟩ := p.unfold sw me st free v k
    obtain ⟨_, _, _, _, bd', w', _, t'⟩ := bd.next sw me st free w ky t q
    refine bd'.clean (N := (· = c)) (fun {S t z} h g => clean g ?_) (clean w' nm) (pre st.2.1 no un kp (e.trans t'))
    rcases List.mem_append.1 h with h | h
    · exact p.domains _ h
    · obtain rfl := List.mem_singleton.1 h; exact nE

/-- A function applied to all opened variables has the result as its type. -/
theorem Lays.spread_typed (sw : Sealed W) {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {b y}, Judge W us G (typed b (pis As y)) →
    Judge W us G' (typed (spread b Is.length) y) := by
  induction h with
  | nil => exact id
  | @snoc Is As S' G' D A l _ _ _ _ ih =>
    intro b y k
    rw [pis_snoc] at k
    have ap := (Judge.weaken (D := [A]) sw (ih k) .zero).app (.bvar (i := 0) (A := A) (by simp))
    have eq := lift_top_var y 0
    rw [List.length_append, List.length_singleton, spread]
    simpa [Expr.lift, Form.lift, eq] using ap

theorem Lays.spread_sees {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {t b}, Sees S 0 t b → t.top ≤ L →
    Sees S' 0 (applied t (locals L Is)) (spread b Is.length) ∧ (applied t (locals L Is)).top ≤ L + Is.length := by
  induction h with
  | nil => exact fun v lo => ⟨v, lo⟩
  | @snoc Is As S' G' D A l _ lD _ _ ih =>
    intro t b v lo
    obtain ⟨w, tp⟩ := ih v lo
    rw [locals_snoc, List.length_append, List.length_singleton]
    refine ⟨.app (w.grow tp) (.free (i := 0) (by simp [Scope.push])), ?_⟩
    change (Term.app (applied t (locals L Is)) (.free (L + Is.length) D)).top ≤ _
    simp only [Term.top]
    omega

/-- A term outside the opened variables keeps its meaning. -/
theorem Lays.keeps {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') {t x} (v : Sees S 0 t x) (lo : t.top ≤ L) : Sees S' 0 t (x.lift Is.length 0) := by
  induction h with
  | nil => simpa [Expr.lift_zero] using v
  | @snoc Is As S' G' D A l _ _ _ _ ih =>
    have := ih.grow (L := L + Is.length) (D := D) (by omega)
    rw [Expr.lift_merge _ _ _ 0 0 (by omega) (by omega)] at this
    simpa using this

theorem Lays.weaken (sw : Sealed W) {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') {J} (k : Judge W us G J) : Judge W us G' (J.lift Is.length 0) := by
  have cx := h.context
  subst cx
  have := Judge.weaken (D := As.reverse) sw k .zero
  rwa [List.length_reverse, h.length] at this

/-- What the kernel finds when it opens the type `x` of a recursive field `b`. The result is the family `y` with the indices `es`. -/
theorem field_opens (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (me : Meant W us R) {C : Int → Prop}
    {S G L D Is p ws x l b h y Y} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none) (v : Sees S 0 D x) (k : Judge W us G (typed x (.sort l)))
    (kb : Judge W us G (typed b x)) (vh : Sees S 0 h y) (ky : Judge W us G (typed y Y)) (po : Positive R C L D Is (applied p ws)) (eq : p = h ∨ Alike W us p h) :
    ∃ As S' G' es i, Lays W us S G L Is As S' G' ∧ SeesAll S' ws.reverse es ∧ Judge W us G' (typed (apps (y.lift Is.length 0) es) (.sort i)) ∧
      Types W us G x (pis As (apps (y.lift Is.length 0) es)) ∧ Judge W us G' (typed (spread b Is.length) (apps (y.lift Is.length 0) es)) := by
  obtain ⟨As, S', G', z, i, bd, w, kz, t⟩ := po.unfold sw me st no v k
  have st' := bd.standing sw st
  obtain ⟨hx, es, rfl, sh, al⟩ := w.applied
  obtain ⟨B, kh⟩ := apps_head kz
  have vh' := bd.keeps vh (vh.top st.1 no)
  have ky' := bd.weaken sw ky
  have alike : Alike W us p h := eq.elim .inl id
  have s := (Alike.at sw cons alike S' G' st' _ _ _ sh vh' kh ⟨_, ky'⟩).1
  have ss := same_spine inj uniq sw lw st'.2.1 s kz
  have t' : Types W us G x (pis As (apps (y.lift Is.length 0) es)) := let ⟨_, f⟩ := bd.fold ss; t.step f
  exact ⟨As, S', G', es, i, bd, al, (ss.regular sw lw st'.2.1).2.1, t', bd.spread_typed sw (t'.typed kb)⟩
end Lanoda.Shell
