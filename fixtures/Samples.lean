theorem reflexive.{u} (α : Sort u) (x : α) : x = x := Eq.refl x

def keep (n : Nat) : Nat := n

theorem keepSuccessor (n : Nat) : keep (Nat.succ n) = Nat.succ n :=
  let y := (fun x : Nat => x) (Nat.succ n)
  Eq.refl y

theorem composeProof (P Q R : Prop) (f : P → Q) (g : Q → R) (x : P) : R := g (f x)
