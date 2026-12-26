namespace Lanoda

inductive Level where
  | zero
  | succ (a : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  deriving DecidableEq, Repr

def Level.eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ a => a.eval v + 1
  | .max a b => Nat.max (a.eval v) (b.eval v)
  | .imax a b => if b.eval v = 0 then 0 else Nat.max (a.eval v) (b.eval v)
  | .param n => v n

def Level.Equiv (a b : Level) : Prop := ∀ v, a.eval v = b.eval v

def Level.inst (s : Nat → Level) : Level → Level
  | .zero => .zero
  | .succ a => .succ (a.inst s)
  | .max a b => .max (a.inst s) (b.inst s)
  | .imax a b => .imax (a.inst s) (b.inst s)
  | .param n => s n

def Level.Scoped (us : List Nat) : Level → Prop
  | .zero => True
  | .succ a => a.Scoped us
  | .max a b => a.Scoped us ∧ b.Scoped us
  | .imax a b => a.Scoped us ∧ b.Scoped us
  | .param n => n ∈ us

inductive Expr where
  | bvar (i : Nat)
  | sort (l : Level)
  | const (c : Nat) (ls : List Level)
  | app (f a : Expr)
  | lam (d b : Expr)
  | pi (d b : Expr)
  | letE (t b v : Expr)
  | proj (c i : Nat) (e : Expr)
  deriving DecidableEq, Repr

def Expr.lift (n k : Nat) : Expr → Expr
  | .bvar i => if i < k then .bvar i else .bvar (i + n)
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (f.lift n k) (a.lift n k)
  | .lam d b => .lam (d.lift n k) (b.lift n (k + 1))
  | .pi d b => .pi (d.lift n k) (b.lift n (k + 1))
  | .letE t b v => .letE (t.lift n k) (b.lift n (k + 1)) (v.lift n k)
  | .proj c i e => .proj c i (e.lift n k)

def Expr.subst : Expr → Expr → Nat → Expr
  | .bvar i, a, k => if i < k then .bvar i else if i = k then a.lift k 0 else .bvar (i - 1)
  | .sort l, _, _ => .sort l
  | .const c ls, _, _ => .const c ls
  | .app f x, a, k => .app (f.subst a k) (x.subst a k)
  | .lam d b, a, k => .lam (d.subst a k) (b.subst a (k + 1))
  | .pi d b, a, k => .pi (d.subst a k) (b.subst a (k + 1))
  | .letE t b v, a, k => .letE (t.subst a k) (b.subst a (k + 1)) (v.subst a k)
  | .proj c i e, a, k => .proj c i (e.subst a k)

def Expr.inst (s : Nat → Level) : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (l.inst s)
  | .const c ls => .const c (ls.map (Level.inst s))
  | .app f a => .app (f.inst s) (a.inst s)
  | .lam d b => .lam (d.inst s) (b.inst s)
  | .pi d b => .pi (d.inst s) (b.inst s)
  | .letE t b v => .letE (t.inst s) (b.inst s) (v.inst s)
  | .proj c i e => .proj c i (e.inst s)

def assign : List Nat → List Level → Nat → Level
  | p :: ps, l :: ls, n => if p = n then l else assign ps ls n
  | _, _, n => .param n

structure Constant where
  params : List Nat
  type : Expr
  value : Option Expr

abbrev Env := Nat → Option Constant

def Env.empty : Env := fun _ => none

def Env.add (E : Env) (c : Nat) (k : Constant) : Env :=
  fun n => if n = c then some k else E n

end Lanoda
