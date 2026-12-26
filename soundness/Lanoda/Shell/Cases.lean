import Lanoda.Shell.File
import Lanoda.Shell.Bare
/-! Computation rules of recursors, as a part of the theory. `Eliminators` is the strict condition for a set of such rules. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W V : World} {us : List Nat}

/-- The expression contains a constant for which `N` holds. -/
def _root_.Lanoda.Expr.Uses (N : Nat → Prop) : Expr → Prop
  | .const c _ => N c
  | .app f a | .lam f a | .pi f a => f.Uses N ∨ a.Uses N
  | .letE t b v => t.Uses N ∨ v.Uses N ∨ b.Uses N
  | .proj c _ e => e.Uses N ∨ N c
  | _ => False

/-- The theory with one more rule. -/
def _root_.Lanoda.Full.World.compute (W : World) (r : Rule) : World := { W with rules := fun q => W.rules q ∨ q = r }

/-- The two sides of the rule are closed terms with the same type. -/
structure Evenly (W : World) (r : Rule) : Prop where
  left : Judge W r.params [] (typed r.left r.type)
  right : Judge W r.params [] (typed r.right r.type)
  sort : ∃ l, Judge W r.params [] (typed r.type (.sort l))
  seen : ∃ a b t, Sees (fun _ => none) 0 a r.left ∧ Sees (fun _ => none) 0 b r.right ∧ Sees (fun _ => none) 0 t r.type

/-- The theory with a list of rules. -/
def _root_.Lanoda.Full.World.computes (W : World) : List Rule → World
  | [] => W
  | r :: rs => Lanoda.Full.World.computes (W.compute r) rs

/-- The function `b` applied to the last `n` variables. Its place is outside these variables. -/
def spread (b : Expr) : Nat → Expr
  | 0 => b
  | n + 1 => .app ((spread b n).lift 1 0) (.bvar 0)

/-- The form of the right side that the kernel builds: a function of the `s` shared arguments and the `f` fields. Its body is a shared argument (the minor
premise) applied to the fields and to recursive calls. Each call gets the same shared arguments and a field. `arity q n` says that the recursor `q` has `n`
indices. -/
def Recurses (arity : Nat → Nat → Prop) (ls : List Level) (s f : Nat) (Ds : List Expr) (built : Expr) : Prop :=
  ∃ m calls, built = funs Ds (apps (spread (.bvar m) f) calls) ∧ ∀ e ∈ calls, ∃ (q n i : Nat) (As es : List Expr), arity q n ∧ i < f ∧ es.length = n ∧
    e = funs As (apps (((apps (.const q ls) (slots s)).lift f 0).lift As.length 0) (es ++ [spread (.bvar i) As.length]))

/-- One rule: the recursor with the constructor `maker` of the family `family`. `shared` has the types of the shared arguments, `indices` the types of the
indices, `fields` the types of the fields, and `places` the indices of the constructor. -/
structure Case where
  rule : Rule
  recursor : Nat
  maker : Nat
  family : Nat
  parameters : Nat
  levels : List Nat
  shared : List Expr
  indices : List Expr
  fields : List Expr
  places : List Expr

/-- The variables of the rule. -/
def Case.context (x : Case) : List Expr := (x.shared ++ x.fields).reverse

/-- The rule has the correct form, its two sides have the same type, and no rule computes the constructor. -/
structure Case.Good (V : World) (x : Case) : Prop where
  grounded : Grounded V x.rule.params x.recursor x.maker x.family x.parameters (x.rule.params.map .param) (x.levels.map .param) x.shared x.indices x.fields x.places
    x.rule.left
  even : Evenly V x.rule
  maker : Inert V x.maker

/-- The right side is equal to a value of the form that the kernel builds. The recursor makes calls only on the fields of the constructor. -/
def Case.Computed (V : World) (cs : List Case) (x : Case) : Prop :=
  ∃ built, Recurses (fun q n => ∀ y ∈ cs, y.recursor = q → y.indices.length = n) (x.rule.params.map .param) x.shared.length x.fields.length (x.shared ++ x.fields) built ∧
    Judge V x.rule.params [] (same built x.rule.right x.rule.type)

/-- Why the recursor can use the constructor. The result is a proof, or the family is never a proposition, or the constructor is the only one and each field
is a proof or an index. Without this condition, two constructors of a proposition make all terms of a type equal. -/
inductive Case.Permitted (V : World) (cs : List Case) (x : Case) : Prop
  | proof {B l} : l.Equiv .zero → Judge V x.rule.params [] (typed x.rule.left (pis (x.shared ++ x.fields) B)) →
      Judge V x.rule.params x.context (typed B (.sort l)) → Case.Permitted V cs x
  | relevant {l} : (∀ v, l.eval v ≠ 0) → Judge V x.rule.params x.context (typed (apps (.const x.family (x.levels.map .param))
      ((slots (x.shared.length + x.fields.length)).take x.parameters ++ x.places)) (.sort l)) → Case.Permitted V cs x
  | single : (∀ y ∈ cs, y.recursor = x.recursor → y = x) → (∀ i, i < x.fields.length →
      (∃ B l, l.Equiv .zero ∧ Judge V x.rule.params x.context (typed (.bvar i) B) ∧ Judge V x.rule.params x.context (typed B (.sort l))) ∨ .bvar i ∈ x.places) →
      Case.Permitted V cs x

/-- The family `c` with its own universe parameters and its own `p` parameters. The parameters are the first variables of the context `G`. -/
def ownHead (us : List Nat) (c p : Nat) (G : List Expr) : Expr :=
  apps (.const c (us.map .param)) ((List.range p).map fun i => .bvar (G.length - 1 - i))

/-- The type of a field is strictly positive for the families `name j` with `j < types`. Equal types can replace the type at each step. -/
inductive Strict (W : World) (us : List Nat) (name : Nat → Nat) (types p : Nat) : List Expr → Expr → Prop
  | absent {G D} : ¬D.Uses (fun c => ∃ j, j < types ∧ c = name j) → Strict W us name types p G D
  | step {G D D' A} : Judge W us G (same D D' A) → Strict W us name types p G D' → Strict W us name types p G D
  | arrow {G A B} : ¬A.Uses (fun c => ∃ j, j < types ∧ c = name j) → Strict W us name types p (A :: G) B → Strict W us name types p G (.pi A B)
  | family {G h as A k} : k < types → Judge W us G (same h (ownHead us (name k) p G) A) →
      (∀ a ∈ as, ¬a.Uses (fun c => ∃ j, j < types ∧ c = name j)) → Strict W us name types p G (apps h as)

/-- The type of a constructor of the family `name j`, after its parameters. Each field is strictly positive, and its universe is at most `l0`, or the
family is a proposition. -/
inductive Shapely (W : World) (us : List Nat) (name : Nat → Nat) (types p : Nat) (l0 : Level) (j : Nat) : List Expr → Expr → Prop
  | result {G h as A} : Judge W us G (same h (ownHead us (name j) p G) A) → (∀ a ∈ as, ¬a.Uses (fun c => ∃ j, j < types ∧ c = name j)) →
      Shapely W us name types p l0 j G (apps h as)
  | field {G D b l} : Judge W us G (typed D (.sort l)) → (l0.Equiv .zero ∨ AtMost l l0 0) → Strict W us name types p G D →
      Shapely W us name types p l0 j (D :: G) b → Shapely W us name types p l0 j G (.pi D b)

/-- `B` is the rest of the type `e` after its first binders. The context `G` has types equal to the types of these binders. -/
inductive Unwraps (W : World) (us : List Nat) (e : Expr) : List Expr → Expr → Prop
  | nil : Unwraps W us e [] e
  | snoc {G A B A' l} : Unwraps W us e G (.pi A B) → Judge W us G (same A A' (.sort l)) → Unwraps W us e (A' :: G) B

/-- A type of a family with `n` indices ends in the universe `l0`. -/
inductive Arity (W : World) (us : List Nat) (l0 : Level) : Nat → List Expr → Expr → Prop
  | sort {G l} : l0.Equiv l → Arity W us l0 0 G (.sort l)
  | step {n G A B C} : Judge W us G (same A B C) → Arity W us l0 n G B → Arity W us l0 n G A
  | pi {n G A B} : Arity W us l0 n (A :: G) B → Arity W us l0 (n + 1) G (.pi A B)

/-- What the theorem says about a group. The context `G` has the parameters. Each family ends in the universe `l0`. Each constructor has strictly
positive fields with small universes, and it makes a term of its own family. -/
def GroupStrict (V : World) (us : List Nat) (name : Nat → Nat) (type : Nat → Expr) (types pcount : Nat) (number : Nat → Nat) (form : Nat → Nat → Expr) : Prop :=
  ∃ G l0, G.length = pcount ∧ (∀ j, j < types → ∃ P n, Unwraps V us (type j) G P ∧ Arity V us l0 n G P) ∧
    ∀ j i, j < types → i < number j → ∃ P y A, Unwraps V us (form j i) G P ∧ Judge V us G (same P y A) ∧ Shapely V us name types pcount l0 j G y

/-- The cases are for constructors of one group, and the fields of the group are strictly positive. `V0` is the theory with the families only. -/
def Positively (V : World) (cs : List Case) : Prop :=
  ∃ (V0 : World) (us : List Nat) (name : Nat → Nat) (type : Nat → Expr) (types pcount : Nat) (number : Nat → Nat) (form : Nat → Nat → Expr), Smaller V0 V ∧
    GroupStrict V0 us name type types pcount number form ∧ ∀ x ∈ cs, ∃ j i, j < types ∧ i < number j ∧ x.family = name j ∧ x.levels = us ∧
      V.constants x.maker = some ⟨us, form j i, none⟩

/-- The conditions for a set of new rules. No old rule contains a recursor of the set. A recursor is not a constructor or a family. There is one rule for each
constructor of a recursor, and the major premise of a recursor has a fixed place. -/
structure Eliminators (V : World) (cs : List Case) : Prop where
  good : ∀ x ∈ cs, x.Good V
  fresh : ∀ x ∈ cs, ∀ r, V.rules r → ¬r.left.Uses (· = x.recursor)
  apart : ∀ x ∈ cs, ∀ y ∈ cs, x.recursor ≠ y.maker ∧ x.recursor ≠ y.family
  once : ∀ x ∈ cs, ∀ y ∈ cs, x.recursor = y.recursor → x.maker = y.maker → x = y
  place : ∀ x ∈ cs, ∀ y ∈ cs, x.recursor = y.recursor → x.shared.length = y.shared.length ∧ x.indices.length = y.indices.length
  computed : ∀ x ∈ cs, x.Computed V cs
  positive : Positively V cs
  permitted : ∀ x ∈ cs, x.Permitted V cs
end Lanoda.Shell
