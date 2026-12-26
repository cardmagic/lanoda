import Lanoda.Theory
namespace Lanoda

structure LevelTest where
  test : Level → Level → Bool
  sound : ∀ a b, test a b = true → a.Equiv b

def Level.scoped (us : List Nat) : Level → Bool
  | .zero => true
  | .succ a => a.scoped us
  | .max a b => a.scoped us && b.scoped us
  | .imax a b => a.scoped us && b.scoped us
  | .param n => us.contains n

def sameLevels (t : LevelTest) : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => t.test a b && sameLevels t as bs
  | _, _ => false

def whnf (E : Env) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, .letE _ b v => whnf E n (b.subst v 0)
  | n + 1, .const c ls =>
    match E c with
    | some ⟨ps, _, some v⟩ => whnf E n (v.inst (assign ps ls))
    | _ => some (.const c ls)
  | n + 1, .app f a =>
    match whnf E n f with
    | none => none
    | some (.lam _ b) => whnf E n (b.subst a 0)
    | some g => some (.app g a)
  | _ + 1, e => some e

def defeq (t : LevelTest) (E : Env) : Nat → Expr → Expr → Option Bool
  | 0, _, _ => none
  | n + 1, a, b =>
    if a = b then some true else
    match whnf E n a, whnf E n b with
    | some x, some y =>
      if x = y then some true else
      match x, y with
      | .sort l, .sort m => some (t.test l m)
      | .const c ls, .const d ms => some (c == d && sameLevels t ls ms)
      | .app f x, .app g y | .lam f x, .lam g y | .pi f x, .pi g y =>
        match defeq t E n f g with
        | some true => defeq t E n x y
        | r => r
      | _, _ => some false
    | _, _ => none

def infer (t : LevelTest) (E : Env) (us : List Nat) : Nat → List Expr → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, G, .bvar i => (G[i]?).map (·.lift (i + 1) 0)
  | _ + 1, _, .sort l => if l.scoped us then some (.sort (.succ l)) else none
  | _ + 1, _, .const c ls =>
    match E c with
    | some k =>
      if ls.length = k.params.length ∧ ls.all (·.scoped us) then
        some (k.type.inst (assign k.params ls)) else none
    | none => none
  | n + 1, G, .app f a =>
    match (infer t E us n G f).bind (whnf E n) with
    | some (.pi A B) =>
      match infer t E us n G a with
      | some A' => if defeq t E n A' A = some true then some (B.subst a 0) else none
      | none => none
    | _ => none
  | n + 1, G, .lam A b =>
    match (infer t E us n G A).bind (whnf E n) with
    | some (.sort _) => (infer t E us n (A :: G) b).map (.pi A)
    | _ => none
  | n + 1, G, .pi A B =>
    match (infer t E us n G A).bind (whnf E n) with
    | some (.sort l) =>
      match (infer t E us n (A :: G) B).bind (whnf E n) with
      | some (.sort m) => some (.sort (.imax l m))
      | _ => none
    | _ => none
  | n + 1, G, .letE A b v =>
    match (infer t E us n G A).bind (whnf E n) with
    | some (.sort _) =>
      match infer t E us n G v with
      | some A' => if defeq t E n A' A = some true then infer t E us n G (b.subst v 0) else none
      | none => none
    | _ => none
  | _ + 1, _, .proj _ _ _ => none

def inferSort (t : LevelTest) (E : Env) (us : List Nat) (n : Nat) (A : Expr) : Option Level :=
  match (infer t E us n [] A).bind (whnf E n) with
  | some (.sort l) => some l
  | _ => none

def checkValue (t : LevelTest) (E : Env) (us : List Nat) (n : Nat) (v A : Expr) : Bool :=
  match infer t E us n [] v with
  | some B => defeq t E n B A == some true
  | none => false

def checkDecl (t : LevelTest) (allowed : Nat → List Nat → Expr → Bool) (n : Nat) (E : Env) :
    Decl → Option Env
  | .ax c us A =>
    if (E c).isNone && allowed c us A && (inferSort t E us n A).isSome then
      some (E.add c ⟨us, A, none⟩) else none
  | .thm c us A v =>
    match inferSort t E us n A with
    | some l => if (E c).isNone && t.test l .zero && checkValue t E us n v A then
        some (E.add c ⟨us, A, none⟩) else none
    | none => none
  | .opaque c us A v =>
    if (E c).isNone && (inferSort t E us n A).isSome && checkValue t E us n v A then
      some (E.add c ⟨us, A, none⟩) else none
  | .defn c us A v =>
    if (E c).isNone && (inferSort t E us n A).isSome && checkValue t E us n v A then
      some (E.add c ⟨us, A, some v⟩) else none

def checkAll (t : LevelTest) (allowed : Nat → List Nat → Expr → Bool) (n : Nat) :
    Env → List Decl → Option Env
  | E, [] => some E
  | E, d :: ds => (checkDecl t allowed n E d).bind fun E' => checkAll t allowed n E' ds

end Lanoda
