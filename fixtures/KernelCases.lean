universe u v

def Relation (α : Type u) : Type u := α → α → Prop

inductive Closure {α : Type u} (r : Relation α) : Relation α where
  | step (a b : α) (h : r a b) : Closure r a b
  | next (a b c : α) (h : r a b) (t : Closure r b c) : Closure r a c

theorem closureTrans {α : Type u} (r : Relation α) (a b c : α) (h : Closure r a b) : Closure r b c → Closure r a c :=
  Closure.rec (motive := fun a b _ => Closure r b c → Closure r a c)
    (fun a b h t => Closure.next a b c h t)
    (fun a b _ h _ ih t => Closure.next a b c h (ih t)) h
