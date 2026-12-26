import Lanoda.Shell.Universe
/-! Terms that differ only in the form of their universe levels. The kernel builds such terms when it replaces universe parameters. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat}

/-- `Like` for the terms of the theory. -/
inductive Alikened : Expr → Expr → Prop
  | bvar (i) : Alikened (.bvar i) (.bvar i)
  | sort {l m} : Tight l m → Alikened (.sort l) (.sort m)
  | const {ls ms} (c) : TightAll ls ms → Alikened (.const c ls) (.const c ms)
  | app {f g a b} : Alikened f g → Alikened a b → Alikened (.app f a) (.app g b)
  | lam {f g a b} : Alikened f g → Alikened a b → Alikened (.lam f a) (.lam g b)
  | pi {f g a b} : Alikened f g → Alikened a b → Alikened (.pi f a) (.pi g b)
  | letE {t u v w a b} : Alikened t u → Alikened a b → Alikened v w → Alikened (.letE t a v) (.letE u b w)
  | proj {a b} (c i) : Alikened a b → Alikened (.proj c i a) (.proj c i b)

theorem tight_refl : ∀ ls : List Level, TightAll ls ls
  | [] => .nil
  | l :: ls => .cons (.refl l) (tight_refl ls)

theorem Alikened.refl (e : Expr) : Alikened e e := by
  induction e with
  | bvar i => exact .bvar i
  | sort l => exact .sort (.refl l)
  | const c ls => exact .const c (tight_refl ls)
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | proj c i _ x => exact .proj c i x

theorem Alikened.lift {a b} (h : Alikened a b) (n) : ∀ k, Alikened (a.lift n k) (b.lift n k) := by
  induction h with
  | bvar i => exact fun k => .refl _
  | sort q => exact fun k => .sort q
  | const c q => exact fun k => .const c q
  | app _ _ x y => exact fun k => .app (x k) (y k)
  | lam _ _ x y => exact fun k => .lam (x k) (y _)
  | pi _ _ x y => exact fun k => .pi (x k) (y _)
  | letE _ _ _ x y z => exact fun k => .letE (x k) (y _) (z k)
  | proj c i _ x => exact fun k => .proj c i (x k)

theorem Alikened.subst {a b v w} (h : Alikened a b) (q : Alikened v w) : ∀ k, Alikened (a.subst v k) (b.subst w k) := by
  induction h with
  | bvar i =>
    intro k
    simp only [Expr.subst]
    repeat' split
    all_goals first | exact .bvar _ | exact q.lift _ _
  | sort q => exact fun k => .sort q
  | const c q => exact fun k => .const c q
  | app _ _ x y => exact fun k => .app (x k) (y k)
  | lam _ _ x y => exact fun k => .lam (x k) (y _)
  | pi _ _ x y => exact fun k => .pi (x k) (y _)
  | letE _ _ _ x y z => exact fun k => .letE (x k) (y _) (z k)
  | proj c i _ x => exact fun k => .proj c i (x k)

theorem level_equiv_symm {a b : Level} (h : a.Equiv b) : b.Equiv a := fun v => (h v).symm

theorem levels_symm {as bs} (h : LevelsEquiv as bs) : LevelsEquiv bs as := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (level_equiv_symm a) ih

/-- A term with a type is equal to each term that differs only in the form of its levels. -/
theorem Judge.alikened (sw : Sealed W) (lw : Lawful W us) {G J} (j : Judge W us G J) :
    Lanoda.Full.Sound W us G → ∀ {e A}, J = typed e A → ∀ {y}, Alikened y e → Judge W us G (same e y A) := by
  induction j with
  | bvar a => intro _ e A r y q; cases r; cases q; exact .refl (.bvar a)
  | sort a => intro _ e A r y q; cases r; cases q with | sort q => exact .sameSort a (q.2 _ a) (level_equiv_symm q.1)
  | const a len c =>
    intro _ e A r y q; cases r
    cases q with | const _ q => exact .sameConst a len c (q.scoped c) (levels_symm q.equiv)
  | app _ _ x y => intro s e A r y q; cases r; cases q with | app p q => exact .sameApp (x s rfl p) (y s rfl q)
  | lam t _ x y => intro s e A r y q; cases r; cases q with | lam p q => exact .sameLam (x s rfl p) (y (s.cons t) rfl q)
  | pi t _ x y => intro s e A r y q; cases r; cases q with | pi p q => exact .samePi (x s rfl p) (y (s.cons t) rfl q)
  | letE _ _ _ x y z =>
    intro s e A r y' q; cases r
    cases q with
    | letE p q o =>
      have x := x s rfl p
      have y := y s rfl o
      have z := z s rfl (q.subst o 0)
      obtain ⟨x1, x2, _⟩ := x.regular sw lw s
      obtain ⟨y1, y2, _⟩ := y.regular sw lw s
      obtain ⟨z1, z2, _⟩ := z.regular sw lw s
      exact .trans (.zeta x1 y1 z1) (.trans z (.symm (.zeta x2 (.conv y2 x) z2)))
  | conv _ t x _ => intro s e A r y q; cases r; exact .sameConv (x s rfl q) t
  | proj a b len c n _ p x => intro s e A r y q; cases r; cases q with | proj _ _ q => exact .sameProj a b len c n (x s rfl q) p
  | _ => intro _ e A r; cases r

theorem Like.sees {m t : Term} (l : Like m t) : ∀ {S : Scope} {k e}, Sees S k t e → ∃ y, Sees S k m y ∧ Alikened y e := by
  induction l with
  | refl a => exact fun r => ⟨_, r, .refl _⟩
  | sort q => intro S k e r; cases r; exact ⟨_, .sort _, .sort q⟩
  | const c q => intro S k e r; cases r; exact ⟨_, .const _ _, .const _ q⟩
  | app _ _ x y =>
    intro S k e r; cases r with
    | app a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .app a b, .app c d⟩
  | lam _ _ x y =>
    intro S k e r; cases r with
    | lam a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .lam a b, .lam c d⟩
  | pi _ _ x y =>
    intro S k e r; cases r with
    | pi a b => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; exact ⟨_, .pi a b, .pi c d⟩
  | letE _ _ _ x y z =>
    intro S k e r; cases r with
    | letE a b q => obtain ⟨_, a, c⟩ := x a; obtain ⟨_, b, d⟩ := y b; obtain ⟨_, q, f⟩ := z q; exact ⟨_, .letE a b q, .letE c f d⟩
  | proj _ _ _ x => intro S k e r; cases r with | proj c i a => obtain ⟨_, a, b⟩ := x a; exact ⟨_, .proj c i a, .proj c i b⟩

theorem Sees.instLevels {k t e} (g : Nat → Level) (r : Sees (fun _ => none) k t e) : Sees (fun _ => none) k (t.instLevels g) (e.inst g) := by
  induction r with
  | var l => exact .var l
  | free l => cases l
  | sort l => exact .sort _
  | const c ls => exact .const c _
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | proj c i _ x => exact .proj c i x
  | natural n l r => exact .natural n l r

/-- The kernel's form of the type of a constant is correct. -/
theorem constant_typed (sw : Sealed W) (lw : Lawful W us) {c : Nat} {q : Constant} (kn : W.constants c = some q) {t m : Term}
    (st : Sees (fun _ => none) 0 t q.type) {ls} (sc : ∀ l ∈ ls, l.Scoped us) (len : q.params.length = ls.length)
    (l : Like m (t.instLevels (assign q.params ls))) (k : Int) : TypedAt W us k (.const c ls) m := by
  intro S G ag _ _
  obtain ⟨y, sy, al⟩ := l.sees (st.instLevels (assign q.params ls)).widen
  have j := Judge.const (W := W) (us := us) (G := G) kn len.symm sc
  obtain ⟨u, tA⟩ := j.regular sw lw ag.2.1
  have e := Judge.alikened sw lw tA ag.2.1 rfl al
  obtain ⟨_, ty, _⟩ := e.regular sw lw ag.2.1
  exact ⟨⟨_, _, .const c ls, sy, .conv j e⟩, u, _, _, sy, .sort u, ty⟩

/-- The kernel's form of the value of a constant is equal to the constant. -/
theorem constant_unfolds (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) {c : Nat} {ps : List Nat} {T V : Expr} (nd : ps.Nodup)
    (kn : W.constants c = some ⟨ps, T, some V⟩) (ru : W.rules (unfolding c ps T V)) {v m : Term} (sv : Sees (fun _ => none) 0 v V) {ls}
    (l : Like m (v.instLevels (assign ps ls))) : Equal W us (.const c ls) m := by
  intro S G ag x A sx tx
  cases sx
  obtain ⟨q, kn', len, sc⟩ := const_inv tx
  cases kn.symm.trans kn'
  obtain ⟨y, sy, al⟩ := l.sees (sv.instLevels (assign ps ls)).widen
  have j := Judge.rule (us := us) (G := G) ru len sc
  have e : ps.map (Level.inst (assign ps ls) ∘ Level.param) = ls := assign_same nd len.symm
  simp only [unfolding, Expr.inst, List.map_map, e] at j
  obtain ⟨j1, j2, _⟩ := j.regular sw lw ag.2.1
  have k := Judge.alikened sw lw j2 ag.2.1 rfl al
  obtain ⟨_, ty, _⟩ := k.regular sw lw ag.2.1
  exact ⟨y, sy, .of uniq ag.2.1 fun _ => ⟨j1, ty, .trans j k⟩⟩
end Lanoda.Shell
