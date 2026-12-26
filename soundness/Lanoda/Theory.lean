import Lanoda.Syntax
namespace Lanoda

inductive LevelsEquiv : List Level → List Level → Prop
  | nil : LevelsEquiv [] []
  | cons {a b as bs} : a.Equiv b → LevelsEquiv as bs → LevelsEquiv (a :: as) (b :: bs)

inductive Conv (E : Env) : Expr → Expr → Prop
  | refl (a) : Conv E a a
  | symm {a b} : Conv E a b → Conv E b a
  | trans {a b c} : Conv E a b → Conv E b c → Conv E a c
  | beta (d b a) : Conv E (.app (.lam d b) a) (b.subst a 0)
  | zeta (t b v) : Conv E (.letE t b v) (b.subst v 0)
  | delta {c k v} (ls) : E c = some k → k.value = some v →
      Conv E (.const c ls) (v.inst (assign k.params ls))
  | sort {l m} : l.Equiv m → Conv E (.sort l) (.sort m)
  | const {ls ms} (c) : LevelsEquiv ls ms → Conv E (.const c ls) (.const c ms)
  | app {f g a b} : Conv E f g → Conv E a b → Conv E (.app f a) (.app g b)
  | lam {d e a b} : Conv E d e → Conv E a b → Conv E (.lam d a) (.lam e b)
  | pi {d e a b} : Conv E d e → Conv E a b → Conv E (.pi d a) (.pi e b)

theorem Conv.letE {E t u a b v w} (h : Conv E t u) (k : Conv E a b) (l : Conv E v w) :
    Conv E (.letE t a v) (.letE u b w) :=
  (Conv.zeta t a v).trans <| (Conv.beta t a v).symm.trans <|
    (Conv.app (.lam h k) l).trans <| (Conv.beta u b w).trans (Conv.zeta u b w).symm

inductive HasType (E : Env) (us : List Nat) : List Expr → Expr → Expr → Prop
  | bvar {G i A} : G[i]? = some A → HasType E us G (.bvar i) (A.lift (i + 1) 0)
  | sort {G l} : l.Scoped us → HasType E us G (.sort l) (.sort (.succ l))
  | const {G c k ls} : E c = some k → ls.length = k.params.length →
      (∀ l ∈ ls, l.Scoped us) →
      HasType E us G (.const c ls) (k.type.inst (assign k.params ls))
  | app {G f a A B} : HasType E us G f (.pi A B) → HasType E us G a A →
      HasType E us G (.app f a) (B.subst a 0)
  | lam {G A b B l} : HasType E us G A (.sort l) → HasType E us (A :: G) b B →
      HasType E us G (.lam A b) (.pi A B)
  | pi {G A B l m} : HasType E us G A (.sort l) → HasType E us (A :: G) B (.sort m) →
      HasType E us G (.pi A B) (.sort (.imax l m))
  | letE {G A b v B l} : HasType E us G A (.sort l) → HasType E us G v A →
      HasType E us G (b.subst v 0) B → HasType E us G (.letE A b v) B
  | conv {G e A B} : HasType E us G e A → Conv E A B → HasType E us G e B

inductive Decl where
  | ax (c : Nat) (us : List Nat) (type : Expr)
  | thm (c : Nat) (us : List Nat) (type value : Expr)
  | opaque (c : Nat) (us : List Nat) (type value : Expr)
  | defn (c : Nat) (us : List Nat) (type value : Expr)

inductive WfEnv (Allowed : Nat → List Nat → Expr → Prop) : Env → Prop
  | empty : WfEnv Allowed .empty
  | ax {E c us A l} : WfEnv Allowed E → E c = none → Allowed c us A →
      HasType E us [] A (.sort l) → WfEnv Allowed (E.add c ⟨us, A, none⟩)
  | thm {E c us A v l} : WfEnv Allowed E → E c = none →
      HasType E us [] A (.sort l) → l.Equiv .zero → HasType E us [] v A →
      WfEnv Allowed (E.add c ⟨us, A, none⟩)
  | opaque {E c us A v l} : WfEnv Allowed E → E c = none →
      HasType E us [] A (.sort l) → HasType E us [] v A →
      WfEnv Allowed (E.add c ⟨us, A, none⟩)
  | defn {E c us A v l} : WfEnv Allowed E → E c = none →
      HasType E us [] A (.sort l) → HasType E us [] v A →
      WfEnv Allowed (E.add c ⟨us, A, some v⟩)

end Lanoda
