import Lanoda.Shell.Wide
import Lanoda.Regular
/-! Rules for `Alike`, the meaning of `equal`. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem ren_id (e : Expr) : e.ren id = e := by
  have := Expr.lift_ren e 0 0
  rw [Expr.lift_zero, under_zero] at this
  exact this.symm

/-- In a longer context `K`, the term `b` has a meaning and it is equal to the meaning `x` of `a`. -/
def Reaches (W : World) (us : List Nat) (P : Places) (G : List Expr) (b : Term) (x A : Expr) : Prop :=
  ∃ (R : Places) (K : List Expr) (f : Nat → Nat) (y : Expr), Grown W us R K ∧ Moves f P R ∧
    Renames f G K ∧ Views R 0 b y ∧ Judge W us K (typed y (A.ren f)) ∧
    Judge W us K (same (x.ren f) y (A.ren f))

/-- A term that is equal to a term of a grown context comes into a longer context. -/
theorem Alike.within (sw : Sealed W) (uniq : Unique W us) {P G a b x A} (h : Alike W us a b)
    (g : Grown W us P G) (v : Views P 0 a x) (t : Judge W us G (typed x A)) :
    Reaches W us P G b x A := by
  rcases h with rfl | ⟨Q, H, x', y', C, gq, va, vb, tx, ty, e⟩
  · refine ⟨P, G, id, x, g, fun q => q, fun {i B} q => ⟨B, q, by rw [ren_id]; rfl⟩, v, ?_, ?_⟩
    · rw [ren_id]; exact t
    · rw [ren_id, ren_id]; exact .refl t
  · obtain ⟨R, K, f, k, _, mf, rf, mk, rk, gr⟩ := merge sw g.fits gq
    have q := (v.move_top mf).unique (va.move_top mk)
    have t1 := t.ren sw rf
    have t2 := tx.ren sw rk
    have t3 := ty.ren sw rk
    have e2 := e.ren sw rk
    simp only [Form.ren, ← q] at t1 t2 t3 e2
    have c := uniq (gr g).sound t2 t1
    exact ⟨R, K, f, _, gr g, mf, rf, vb.move_top mk, c.typed t3, c.same e2⟩

theorem Views.of_app {P k f a e} (h : Views P k (.app f a) e) : ∃ x y, e = .app x y ∧
    Views P k f x ∧ Views P k a y := by
  cases h with | app x y => exact ⟨_, _, rfl, x, y⟩

/-- Equal functions with equal arguments give equal terms. -/
theorem Alike.app (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) {f g a b} (st : Settled W us (.app f a))
    (hf : Alike W us f g) (ha : Alike W us a b) : Alike W us (.app f a) (.app g b) := by
  obtain ⟨P, G, _, T, gp, v, t⟩ := st
  obtain ⟨x, y, rfl, vf, va⟩ := v.of_app
  obtain ⟨A, B, tf, ta, _⟩ := app_inv t
  obtain ⟨R, K, r, x', gr, m1, r1, vg, tg, e1⟩ := hf.within sw uniq gp vf tf
  have ta := ta.ren sw r1
  obtain ⟨R', K', r', y', gr', m2, r2, vb, tb, e2⟩ := ha.within sw uniq gr (va.move_top m1) ta
  have e1 := e1.ren sw r2
  have tg := tg.ren sw r2
  have tf := (tf.ren sw r1).ren sw r2
  have ta := ta.ren sw r2
  simp only [Form.ren, Expr.ren] at e1 tg tf ta e2 tb
  have e := Judge.sameApp e1 e2
  have ty := (e.regular sw lw gr'.sound).2.1
  refine .inr ⟨R', K', _, _, _, gr', ?_, .app (vg.move_top m2) vb, .app tf ta, ty, e⟩
  exact .app ((vf.move_top m1).move_top m2) ((va.move_top m1).move_top m2)

/-- Two proofs of equal propositions are equal. -/
theorem Alike.proof (sw : Sealed W) (uniq : Unique W us) {h k p q P G Q H x X y Y l}
    (gp : Grown W us P G) (vh : Views P 0 h x) (vp : Views P 0 p X) (tx : Judge W us G (typed x X))
    (tX : Judge W us G (typed X (.sort l))) (zero : l.Equiv .zero)
    (gq : Grown W us Q H) (vk : Views Q 0 k y) (vq : Views Q 0 q Y) (ty : Judge W us H (typed y Y))
    (sl : l.Scoped us) (e : Alike W us p q) : Alike W us h k := by
  obtain ⟨R, K, f, Y', gr, mf, rf, vY, tY, e1⟩ := e.within sw uniq gp vp tX
  obtain ⟨R', K', g, i, _, mg, rg, mi, ri, gg⟩ := merge sw gr.fits gq
  have sY := (vY.move_top mg).unique (vq.move_top mi)
  have e1 := e1.ren sw rg
  have tx := (tx.ren sw rf).ren sw rg
  have tX := (tX.ren sw rf).ren sw rg
  have ty := ty.ren sw ri
  simp only [Form.ren, Expr.ren, ← sY] at e1 tx tX ty
  have down : Judge W us K' (same (.sort l) (.sort .zero) (.sort (.succ l))) :=
    .sameSort sl (by trivial) zero
  have ty := Judge.conv ty (.symm e1)
  exact .inr ⟨R', K', _, _, _, gg gr, (vh.move_top mf).move_top mg, vk.move_top mi, tx, ty,
    .irrelevant (.conv tX down) tx ty⟩

/-- The context is a part of a well-formed context. -/
def Placed (W : World) (us : List Nat) (G : List Expr) : Prop :=
  ∃ P H f, Grown W us P H ∧ Renames f G H

theorem Standing.placed {S G} (h : Standing W us S G) : Placed W us G :=
  let ⟨_, _, Q, H, f, gr, _, rn⟩ := h
  ⟨Q, H, f, gr, rn⟩

/-- The kernel can replace `t` by `m` in each context that agrees with its local variables and that
gives a type to `t`. -/
def Equal (W : World) (us : List Nat) (t m : Term) : Prop := ∀ S G, Standing W us S G →
  ∀ x T, Sees S 0 t x → Judge W us G (typed x T) → ∃ y, Sees S 0 m y ∧ Steps W us G x y

theorem Equal.of {t m} (h : ∀ S G, Standing W us S G → Here W us S G t m) : Equal W us t m :=
  fun S G p x _ v _ => h S G p x v
theorem Equal.refl (t) : Equal W us t t := .of fun _ _ _ => .refl t
theorem Equal.trans {a b c} (h : Equal W us a b) (k : Equal W us b c) : Equal W us a c := fun S G p x T v t => by
  obtain ⟨y, vy, e⟩ := h S G p x T v t
  obtain ⟨z, vz, f⟩ := k S G p y T vy (e T t).1
  exact ⟨z, vz, e.trans f⟩
theorem Equal.app {f g a} (h : Equal W us f g) : Equal W us (.app f a) (.app g a) := fun S G p x T v t => by
  cases v with
  | app vf va =>
    obtain ⟨_, _, tf, _, _⟩ := app_inv t
    obtain ⟨y, vy, e⟩ := h S G p _ _ vf tf
    exact ⟨_, .app vy va, e.app⟩
theorem Equal.applied {t u} (h : Equal W us t u) : ∀ ws, Equal W us (Shell.applied t ws) (Shell.applied u ws)
  | [] => h
  | _ :: ws => (Equal.applied h ws).app
theorem Equal.zeta {D v b} : Equal W us (.letE D v b) (b.fill [v] 0) := .of fun _ _ _ => .zeta
theorem Equal.contract (sw : Sealed W) (inj : Injective W us) (ws) {b ds xs}
    (hl : ds.length = xs.length) (hc : ∀ x ∈ xs, x.bound = 0) :
    Equal W us (Shell.applied (lams ds b) (ws ++ xs)) (Shell.applied (b.fill xs 0) ws) :=
  .of fun _ _ st => .contract sw inj st.2.1 ws _ rfl hl hc

theorem Equal.has {S G t m T} (h : Equal W us t m) (ag : Standing W us S G) (k : Has W us S G t T) : Has W us S G m T := by
  obtain ⟨x, A, v, w, t⟩ := k
  obtain ⟨y, vy, e⟩ := h S G ag x A v t
  exact ⟨y, A, vy, w, (e A t).1⟩

theorem Has.convert {S G t A B l} (h : Has W us S G t A) (e : Equal W us A B) (ag : Standing W us S G)
    (k : Has W us S G A (.sort l)) : Has W us S G t B := by
  obtain ⟨x, X, v, w, t⟩ := h
  obtain ⟨X', L, w', z, u⟩ := k
  obtain rfl := w.unique w'
  cases z
  obtain ⟨Y, vy, f⟩ := e S G ag X _ w u
  exact ⟨x, Y, v, vy, .conv t (f _ u).2⟩

/-- Some context gives a type to the term. -/
def Able (W : World) (us : List Nat) (t : Term) : Prop := ∃ S G x T, Standing W us S G ∧ Sees S 0 t x ∧ Judge W us G (typed x T)

theorem Able.step {t m} (h : Able W us t) (e : Equal W us t m) : Able W us m :=
  let ⟨S, G, x, T, ag, v, k⟩ := h
  let ⟨y, w, f⟩ := e S G ag x T v k
  ⟨S, G, y, T, ag, w, (f T k).1⟩
theorem Able.app {f a} (h : Able W us (.app f a)) : Able W us f ∧ Able W us a := by
  obtain ⟨S, G, _, T, ag, v, k⟩ := h
  cases v with
  | app vf va =>
    obtain ⟨_, _, p, q, _⟩ := app_inv k
    exact ⟨⟨S, G, _, _, ag, vf, p⟩, ⟨S, G, _, _, ag, va, q⟩⟩
theorem Able.proj {c i t} (h : Able W us (.proj c i t)) : Able W us t := by
  obtain ⟨S, G, x, T, ag, v, k⟩ := h
  generalize r : Term.proj c i t = u at v
  cases v <;> cases r
  obtain ⟨_, _, _, _, _, _, _, _, _, _, p, _⟩ := proj_inv k
  exact ⟨S, G, _, _, ag, by assumption, p⟩

/-- A step below a projection is a step of the projection. The type of the projection can contain
the term, so the proof goes through the well-formed context. -/
theorem Steps.proj (sw : Sealed W) (cons : Conservative W us) {S₀ G c i a b x y} (st : Standing W us S₀ G) (sx : Sees S₀ 0 a x) (sy : Sees S₀ 0 b y)
    (h : Steps W us G x y) : Steps W us G (.proj c i x) (.proj c i y) := by
  intro T t
  have st' := st
  obtain ⟨_, _, P, H, f, gr, mv, rn⟩ := st
  obtain ⟨S, F, ls, ps, B, hs, hf, p1, p2, n, tx, p, z⟩ := proj_inv t
  obtain ⟨ty, xy⟩ := h _ tx
  obtain ⟨C, q⟩ := p.last y
  have s := Judge.sameProj hs hf p1 p2 n xy p
  have k := cons st' gr mv rn (.proj c i sx) (.proj c i sy) (.proj hs hf p1 p2 n tx p) (.proj hs hf p1 p2 n ty q) (s.ren sw rn)
  exact ⟨z.typed k.2, z.same k.1⟩

theorem Equal.proj (sw : Sealed W) (cons : Conservative W us) {t m} (h : Equal W us t m) (c i : Int) :
    Equal W us (.proj c i t) (.proj c i m) := by
  intro S G pl e T0 s t0
  generalize r : Term.proj c i t = u at s
  cases s <;> cases r
  rename_i s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tp, _⟩ := proj_inv t0
  obtain ⟨y, q, k⟩ := h S G pl _ _ s tp
  exact ⟨_, .proj _ _ q, k.proj sw cons pl s q⟩

/-- An equation at one type gives a step at each type. -/
theorem Steps.of (uniq : Unique W us) {G a b A} (sd : Sound W us G) (h : (∃ T, Judge W us G (typed a T)) →
    Judge W us G (typed a A) ∧ Judge W us G (typed b A) ∧ Judge W us G (same a b A)) : Steps W us G a b := fun T t => by
  obtain ⟨p, q, e⟩ := h ⟨T, t⟩
  exact ⟨(uniq sd p t).typed q, (uniq sd p t).same e⟩

end Lanoda.Shell
