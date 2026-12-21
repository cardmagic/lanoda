universe u
theorem castSelf (α : Type u) (h : α = α) (a : α) : cast h a = a := rfl

def constantTransport (n m : Nat) (h : n = m) : Nat :=
  Eq.rec (motive := fun _ _ => Nat) n h

theorem recDistinctControl (n m : Nat) (h : n = m) :
    constantTransport n m h = constantTransport n m h := rfl

theorem recSelf (n : Nat) (h : n = n) :
    constantTransport n n h = n := rfl

theorem realEqOfHEq {α : Sort u} {a b : α} (h : HEq a b) : a = b :=
  eq_of_heq h
