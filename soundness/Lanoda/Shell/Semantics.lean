namespace Lanoda.Shell

inductive Arith where
  | lit (n : Int)
  | loc (x : String)
  | glob (x : String)
  | load (a : String) (i : Arith)
  | un (op : String) (a : Arith)
  | bin (op : String) (a b : Arith)
  | cond (c a b : Arith)
  deriving Repr

mutual
inductive Test where
  | arith (a : Arith)
  | call (f : String) (args : List Arith)
  | not (t : Test)
  | and (a b : Test)
  | or (a b : Test)
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | setLoc (x : String) (e : Arith)
  | setGlob (x : String) (e : Arith)
  | store (a : String) (i e : Arith)
  | clear (a : String)
  | run (t : Test)
  | ite (t : Test) (a b : Stmt)
  | loop (t : Test) (body step : Stmt)
  | brk
  | cont
  | ret (n : Int)
  | reject
  | host (name : String)
end

structure Function where
  params : List String
  body : Stmt

structure Width where
  capacity : Int
  low : Int
  high : Int

structure Program where
  function : String → Option Function
  width : String → Width

structure State where
  scalar : String → Int
  array : String → Int → Int

abbrev Frame := String → Int

def set {α} (f : String → α) (x : String) (v : α) : String → α :=
  fun y => if y = x then v else f y

def setAt (f : Int → Int) (i v : Int) : Int → Int :=
  fun j => if j = i then v else f j

def wrap (n : Int) : Int := (BitVec.ofInt 64 n).toInt

def truth (b : Bool) : Int := if b then 1 else 0

def bits (op : BitVec 64 → BitVec 64 → BitVec 64) (a b : Int) : Int :=
  (op (.ofInt 64 a) (.ofInt 64 b)).toInt

def binary : String → Int → Int → Option Int
  | "+", a, b => some (wrap (a + b))
  | "-", a, b => some (wrap (a - b))
  | "*", a, b => some (wrap (a * b))
  | "/", a, b => if b = 0 then none else some (wrap (a.tdiv b))
  | "%", a, b => if b = 0 then none else some (wrap (a.tmod b))
  | "<<", a, b => if 0 ≤ b ∧ b ≤ 63 then some (wrap (a * 2 ^ b.toNat)) else none
  | ">>", a, b => if 0 ≤ b ∧ b ≤ 63 then some (a / 2 ^ b.toNat) else none
  | "&", a, b => some (bits (· &&& ·) a b)
  | "|", a, b => some (bits (· ||| ·) a b)
  | "^", a, b => some (bits (· ^^^ ·) a b)
  | "==", a, b => some (truth (a == b))
  | "!=", a, b => some (truth (a != b))
  | "<", a, b => some (truth (decide (a < b)))
  | "<=", a, b => some (truth (decide (a ≤ b)))
  | ">", a, b => some (truth (decide (b < a)))
  | ">=", a, b => some (truth (decide (b ≤ a)))
  | _, _, _ => none

def unary : String → Int → Option Int
  | "-", a => some (wrap (-a))
  | "~", a => some (wrap (-a - 1))
  | "!", a => some (truth (a == 0))
  | _, _ => none

def Program.loadAt (P : Program) (s : State) (a : String) (i : Int) : Option Int :=
  if 0 ≤ i ∧ i < (P.width a).capacity then some (s.array a i) else none

def Program.storeAt (P : Program) (s : State) (a : String) (i v : Int) : Option State :=
  if 0 ≤ i ∧ i < (P.width a).capacity ∧ (P.width a).low ≤ v ∧ v ≤ (P.width a).high then
    some { s with array := set s.array a (setAt (s.array a) i v) }
  else none

def eval (P : Program) (f : Frame) (s : State) : Arith → Option Int
  | .lit n => some n
  | .loc x => some (f x)
  | .glob x => some (s.scalar x)
  | .load a i => (eval P f s i).bind (P.loadAt s a)
  | .un op a => (eval P f s a).bind (unary op)
  | .bin "&&" a b => (eval P f s a).bind fun x =>
      if x = 0 then some 0 else (eval P f s b).bind fun y => some (truth (y != 0))
  | .bin "||" a b => (eval P f s a).bind fun x =>
      if x = 0 then (eval P f s b).bind fun y => some (truth (y != 0)) else some 1
  | .bin op a b => (eval P f s a).bind fun x => (eval P f s b).bind fun y => binary op x y
  | .cond c a b => (eval P f s c).bind fun x => if x = 0 then eval P f s b else eval P f s a

def evalAll (P : Program) (f : Frame) (s : State) : List Arith → Option (List Int)
  | [] => some []
  | a :: as => (eval P f s a).bind fun x => (evalAll P f s as).bind fun xs => some (x :: xs)

def enter : List String → List Int → Option Frame
  | [], [] => some fun _ => 0
  | p :: ps, v :: vs => (enter ps vs).bind fun f => some (set f p v)
  | _, _ => none

inductive Flow where
  | next
  | brk
  | cont
  | ret (n : Int)

mutual
def call (P : Program) : Nat → String → List Int → State → Option (Int × State)
  | 0, _, _, _ => none
  | n + 1, g, vs, s =>
    (P.function g).bind fun k => (enter k.params vs).bind fun f =>
      (exec P n k.body f s).bind fun
        | (.ret r, _, s') => some (r, s')
        | (.next, _, s') => some (1, s')
        | _ => none
termination_by n => (n, 0)
def test (P : Program) (n : Nat) (f : Frame) (s : State) : Test → Option (Bool × State)
  | .arith a => (eval P f s a).bind fun x => some (x != 0, s)
  | .call g as => (evalAll P f s as).bind fun vs =>
      (call P n g vs s).bind fun r => some (r.1 == 0, r.2)
  | .not t => (test P n f s t).bind fun r => some (!r.1, r.2)
  | .and a b => (test P n f s a).bind fun r => if r.1 then test P n f r.2 b else some r
  | .or a b => (test P n f s a).bind fun r => if r.1 then some r else test P n f r.2 b
termination_by t => (n, 1 + sizeOf t)
def exec (P : Program) : Nat → Stmt → Frame → State → Option (Flow × Frame × State)
  | _, .skip, f, s => some (.next, f, s)
  | n, .seq a b, f, s => (exec P n a f s).bind fun
      | (.next, f', s') => exec P n b f' s'
      | r => some r
  | _, .setLoc x e, f, s => (eval P f s e).bind fun v => some (.next, set f x v, s)
  | _, .setGlob x e, f, s => (eval P f s e).bind fun v =>
      some (.next, f, { s with scalar := set s.scalar x v })
  | _, .store a i e, f, s => (eval P f s i).bind fun j => (eval P f s e).bind fun v =>
      (P.storeAt s a j v).bind fun s' => some (.next, f, s')
  | _, .clear a, f, s => some (.next, f, { s with array := set s.array a fun _ => 0 })
  | n, .run t, f, s => (test P n f s t).bind fun r => some (.next, f, r.2)
  | n, .ite t a b, f, s => (test P n f s t).bind fun r =>
      if r.1 then exec P n a f r.2 else exec P n b f r.2
  | 0, .loop .., _, _ => none
  | n + 1, .loop t body step, f, s => (test P (n + 1) f s t).bind fun r =>
      if r.1 then (exec P (n + 1) body f r.2).bind fun
        | (.brk, f', s') => some (.next, f', s')
        | (.ret v, f', s') => some (.ret v, f', s')
        | (_, f', s') => (exec P (n + 1) step f' s').bind fun
          | (.next, f'', s'') => exec P n (.loop t body step) f'' s''
          | r => some r
      else some (.next, f, r.2)
  | _, .brk, f, s => some (.brk, f, s)
  | _, .cont, f, s => some (.cont, f, s)
  | _, .ret n, f, s => some (.ret n, f, s)
  | _, .reject, _, _ => none
  | _, .host _, _, _ => none
termination_by n t => (n, 1 + sizeOf t)
end

end Lanoda.Shell
