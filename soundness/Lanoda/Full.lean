import Lanoda.Theory
/-!
The typing theory with typed equality, eta and proof irrelevance. The rules follow
`IsDefEq` in Lean4Lean (Mario Carneiro, Apache 2.0). Two things differ. Typing and
equality are separate forms of one judgement, and `let` is a term of its own.
Recursors, quotients, projections and literals are closed equations in `rules`.
-/
namespace Lanoda.Full

/-- A closed equation with universe parameters. -/
structure Rule where
  params : List Nat
  left : Expr
  right : Expr
  type : Expr

/-- A structure: its constructor, its universe parameters, the number of its parameters, and the
number of its fields. `field i` is the closed type of the function that takes the parameters and a
term of the structure, and gives the field `i`. It is `none` when the theory does not permit that
projection. -/
structure Shape where
  maker : Nat
  levels : List Nat
  params : Nat
  size : Nat
  field : Nat → Option Expr

structure World where
  constants : Env
  rules : Rule → Prop
  shapes : Nat → Option Shape

/-- The constant that stands for the literal `n`. No name of the kernel is so large. The rules in
`rules` connect it to `Nat.zero` and `Nat.succ`. -/
def literal (n : Nat) : Nat := 2 ^ 64 + n

/-- An application to a list of arguments. The first argument comes first. -/
def apps (h : Expr) : List Expr → Expr
  | [] => h
  | a :: as => apps (.app h a) as

/-- `B` is the type of the result when a function of the type `T` gets the arguments. -/
inductive Peel : Expr → List Expr → Expr → Prop
  | nil {T} : Peel T [] T
  | cons {A B a as C} : Peel (B.subst a 0) as C → Peel (.pi A B) (a :: as) C

inductive Form where
  | typed (e A : Expr)
  | same (a b A : Expr)

open Form

inductive Judge (W : World) (us : List Nat) : List Expr → Form → Prop
  | bvar {G i A} : G[i]? = some A → Judge W us G (typed (.bvar i) (A.lift (i + 1) 0))
  | sort {G l} : l.Scoped us → Judge W us G (typed (.sort l) (.sort (.succ l)))
  | const {G c k ls} : W.constants c = some k → ls.length = k.params.length →
      (∀ l ∈ ls, l.Scoped us) → Judge W us G (typed (.const c ls) (k.type.inst (assign k.params ls)))
  | app {G f a A B} : Judge W us G (typed f (.pi A B)) → Judge W us G (typed a A) →
      Judge W us G (typed (.app f a) (B.subst a 0))
  | lam {G A b B l} : Judge W us G (typed A (.sort l)) → Judge W us (A :: G) (typed b B) →
      Judge W us G (typed (.lam A b) (.pi A B))
  | pi {G A B l m} : Judge W us G (typed A (.sort l)) → Judge W us (A :: G) (typed B (.sort m)) →
      Judge W us G (typed (.pi A B) (.sort (.imax l m)))
  | letE {G A b v B l} : Judge W us G (typed A (.sort l)) → Judge W us G (typed v A) →
      Judge W us G (typed (b.subst v 0) B) → Judge W us G (typed (.letE A b v) B)
  | conv {G e A B l} : Judge W us G (typed e A) → Judge W us G (same A B (.sort l)) →
      Judge W us G (typed e B)
  | refl {G e A} : Judge W us G (typed e A) → Judge W us G (same e e A)
  | symm {G a b A} : Judge W us G (same a b A) → Judge W us G (same b a A)
  | trans {G a b c A} : Judge W us G (same a b A) → Judge W us G (same b c A) →
      Judge W us G (same a c A)
  | sameSort {G l m} : l.Scoped us → m.Scoped us → l.Equiv m →
      Judge W us G (same (.sort l) (.sort m) (.sort (.succ l)))
  | sameConst {G c k ls ms} : W.constants c = some k → ls.length = k.params.length →
      (∀ l ∈ ls, l.Scoped us) → (∀ l ∈ ms, l.Scoped us) → LevelsEquiv ls ms →
      Judge W us G (same (.const c ls) (.const c ms) (k.type.inst (assign k.params ls)))
  | sameApp {G f g a b A B} : Judge W us G (same f g (.pi A B)) → Judge W us G (same a b A) →
      Judge W us G (same (.app f a) (.app g b) (B.subst a 0))
  | sameLam {G A A' b b' B l} : Judge W us G (same A A' (.sort l)) →
      Judge W us (A :: G) (same b b' B) → Judge W us G (same (.lam A b) (.lam A' b') (.pi A B))
  | samePi {G A A' B B' l m} : Judge W us G (same A A' (.sort l)) →
      Judge W us (A :: G) (same B B' (.sort m)) →
      Judge W us G (same (.pi A B) (.pi A' B') (.sort (.imax l m)))
  | sameConv {G a b A B l} : Judge W us G (same a b A) → Judge W us G (same A B (.sort l)) →
      Judge W us G (same a b B)
  | beta {G A b a B} : Judge W us (A :: G) (typed b B) → Judge W us G (typed a A) →
      Judge W us G (same (.app (.lam A b) a) (b.subst a 0) (B.subst a 0))
  | zeta {G A b v B l} : Judge W us G (typed A (.sort l)) → Judge W us G (typed v A) →
      Judge W us G (typed (b.subst v 0) B) → Judge W us G (same (.letE A b v) (b.subst v 0) B)
  | eta {G e A B} : Judge W us G (typed e (.pi A B)) →
      Judge W us G (same (.lam A (.app (e.lift 1 0) (.bvar 0))) e (.pi A B))
  | irrelevant {G p h k} : Judge W us G (typed p (.sort .zero)) → Judge W us G (typed h p) →
      Judge W us G (typed k p) → Judge W us G (same h k p)
  | rule {G r ls} : W.rules r → ls.length = r.params.length → (∀ l ∈ ls, l.Scoped us) →
      Judge W us G (same (r.left.inst (assign r.params ls)) (r.right.inst (assign r.params ls))
        (r.type.inst (assign r.params ls)))
  | proj {G c i S T ls ps e B} : W.shapes c = some S → S.field i = some T →
      ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
      Judge W us G (typed e (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
      Judge W us G (typed (.proj c i e) B)
  | sameProj {G c i S T ls ps e e' B} : W.shapes c = some S → S.field i = some T →
      ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
      Judge W us G (same e e' (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
      Judge W us G (same (.proj c i e) (.proj c i e') B)
  | field {G c i S T ls ps as a B} : W.shapes c = some S → S.field i = some T →
      ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
      as.length = S.size → as[i]? = some a →
      Judge W us G (typed (apps (.const S.maker ls) (ps ++ as)) (apps (.const c ls) ps)) →
      Peel (T.inst (assign S.levels ls)) (ps ++ [apps (.const S.maker ls) (ps ++ as)]) B →
      Judge W us G (same (.proj c i (apps (.const S.maker ls) (ps ++ as))) a B)
  | record {G c S ls ps e} : W.shapes c = some S → (∀ i < S.size, (S.field i).isSome) →
      ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
      Judge W us G (typed e (apps (.const c ls) ps)) →
      Judge W us G (same e (apps (.const S.maker ls) (ps ++ (List.range S.size).map (.proj c · e)))
        (apps (.const c ls) ps))

/-- Two types that are equal through a chain of typed equalities. -/
inductive Types (W : World) (us : List Nat) (G : List Expr) : Expr → Expr → Prop
  | refl (A) : Types W us G A A
  | step {A B C l} : Types W us G A B → Judge W us G (same B C (.sort l)) → Types W us G A C

variable {W : World} {us : List Nat} {G : List Expr}

theorem Types.trans {A B C} (h : Types W us G A B) (k : Types W us G B C) : Types W us G A C := by
  induction k with
  | refl => exact h
  | step _ s ih => exact .step ih s

theorem Types.symm {A B} (h : Types W us G A B) : Types W us G B A := by
  induction h with
  | refl => exact .refl _
  | step _ s ih => exact (Types.step (.refl _) (.symm s)).trans ih

theorem Types.typed {A B e} (h : Types W us G A B) (t : Judge W us G (typed e A)) :
    Judge W us G (typed e B) := by
  induction h with
  | refl => exact t
  | step _ s ih => exact .conv ih s

theorem Types.same {A B a b} (h : Types W us G A B) (t : Judge W us G (same a b A)) :
    Judge W us G (same a b B) := by
  induction h with
  | refl => exact t
  | step _ s ih => exact .sameConv ih s

theorem app_inv {f a T} (h : Judge W us G (typed (.app f a) T)) : ∃ A B,
    Judge W us G (typed f (.pi A B)) ∧ Judge W us G (typed a A) ∧
      Types W us G (B.subst a 0) T := by
  generalize e : typed (.app f a) T = J at h
  induction h generalizing T with
  | app x y => cases e; exact ⟨_, _, x, y, .refl _⟩
  | conv _ s ih _ =>
    cases e
    obtain ⟨A, B, x, y, z⟩ := ih rfl
    exact ⟨A, B, x, y, z.step s⟩
  | _ => cases e

theorem lam_inv {A b T} (h : Judge W us G (typed (.lam A b) T)) : ∃ B l,
    Judge W us G (typed A (.sort l)) ∧ Judge W us (A :: G) (typed b B) ∧
      Types W us G (.pi A B) T := by
  generalize e : typed (.lam A b) T = J at h
  induction h generalizing T with
  | lam x y => cases e; exact ⟨_, _, x, y, .refl _⟩
  | conv _ s ih _ =>
    cases e
    obtain ⟨B, l, x, y, z⟩ := ih rfl
    exact ⟨B, l, x, y, z.step s⟩
  | _ => cases e

theorem let_inv {A b v T} (h : Judge W us G (typed (.letE A b v) T)) : ∃ l,
    Judge W us G (typed A (.sort l)) ∧ Judge W us G (typed v A) ∧
      Judge W us G (typed (b.subst v 0) T) := by
  generalize e : typed (.letE A b v) T = J at h
  induction h generalizing T with
  | letE x y z => cases e; exact ⟨_, x, y, z⟩
  | conv _ s ih _ =>
    cases e
    obtain ⟨l, x, y, z⟩ := ih rfl
    exact ⟨l, x, y, .conv z s⟩
  | _ => cases e

theorem proj_inv {c i e T} (h : Judge W us G (typed (.proj c i e) T)) : ∃ S F ls ps B,
    W.shapes c = some S ∧ S.field i = some F ∧ ls.length = S.levels.length ∧ (∀ l ∈ ls, l.Scoped us) ∧
      ps.length = S.params ∧ Judge W us G (typed e (apps (.const c ls) ps)) ∧
      Peel (F.inst (assign S.levels ls)) (ps ++ [e]) B ∧ Types W us G B T := by
  generalize q : typed (.proj c i e) T = J at h
  induction h generalizing T with
  | proj h f a b n t p => cases q; exact ⟨_, _, _, _, _, h, f, a, b, n, t, p, .refl _⟩
  | conv _ s ih _ =>
    cases q
    obtain ⟨S, F, ls, ps, B, h, f, a, b, n, t, p, z⟩ := ih rfl
    exact ⟨S, F, ls, ps, B, h, f, a, b, n, t, p, z.step s⟩
  | _ => cases q

/-- Another last argument gives a type too. -/
theorem Peel.last {F x B} : ∀ {ps}, Peel F (ps ++ [x]) B → ∀ y, ∃ C, Peel F (ps ++ [y]) C
  | [], h, y => by cases h; exact ⟨_, .cons .nil⟩
  | _ :: _, h, y => by
    cases h with
    | cons h => obtain ⟨C, k⟩ := h.last y; exact ⟨C, .cons k⟩

/-- Each type in the context is a type. -/
inductive Sound (W : World) (us : List Nat) : List Expr → Prop
  | nil : Sound W us []
  | cons {G A l} : Sound W us G → Judge W us G (typed A (.sort l)) → Sound W us (A :: G)

/-- Equal function types have equal domains and equal codomains. This is a property of
the theory, and not of the kernel. No proof of it is here. -/
def Injective (W : World) (us : List Nat) : Prop := ∀ {G A B A' B'}, Sound W us G →
  Types W us G (.pi A B) (.pi A' B') → Types W us G A A' ∧ Types W us (A :: G) B B'

/-- A beta step keeps the type, and the two terms are equal. -/
theorem beta_step (inj : Injective W us) (sd : Sound W us G) {A b a T}
    (h : Judge W us G (typed (.app (.lam A b) a) T)) :
    Judge W us G (same (.app (.lam A b) a) (b.subst a 0) T) := by
  obtain ⟨A', B', x, y, z⟩ := app_inv h
  obtain ⟨B, _, _, p, q⟩ := lam_inv x
  obtain ⟨r, t⟩ := inj sd q
  exact z.same (.beta (t.typed p) (r.symm.typed y))

/-- A zeta step keeps the type, and the two terms are equal. -/
theorem zeta_step {A b v T} (h : Judge W us G (typed (.letE A b v) T)) :
    Judge W us G (same (.letE A b v) (b.subst v 0) T) := by
  obtain ⟨_, x, y, z⟩ := let_inv h
  exact .zeta x y z

/-- A step at the head of an application is a step of the application. -/
theorem head_step {f g a T}
    (step : ∀ {S}, Judge W us G (typed f S) → Judge W us G (same f g S))
    (h : Judge W us G (typed (.app f a) T)) : Judge W us G (same (.app f a) (.app g a) T) := by
  obtain ⟨_, _, x, y, z⟩ := app_inv h
  exact z.same (.sameApp (step x) (.refl y))

end Lanoda.Full
