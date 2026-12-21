theorem listRecOne :
    List.rec (motive := fun _ : List Nat => Nat) Nat.zero
      (fun _ _ ih => Nat.succ ih) [Nat.zero] = Nat.succ Nat.zero := rfl

inductive DemoTree (α : Type u) where
  | leaf : α → DemoTree α
  | branch : DemoTree α → DemoTree α → DemoTree α

theorem treeRecTwo :
    DemoTree.rec (motive := fun _ : DemoTree Nat => Nat) (fun _ => Nat.succ Nat.zero)
      (fun _ _ ih _ => Nat.succ ih)
      (DemoTree.branch (DemoTree.leaf Nat.zero) (DemoTree.leaf Nat.zero)) = Nat.succ (Nat.succ Nat.zero) := rfl

structure Buffer where
  data : List Nat

theorem bufferRec (xs : List Nat) :
    Buffer.rec (motive := fun _ => List Nat) (fun data => data) (Buffer.mk xs) = xs := rfl

inductive Uninhabited : Type

theorem emptyRec (e : Uninhabited) : False :=
  Uninhabited.rec (motive := fun _ => False) e

structure PackedValue where
  α : Type
  value : α

theorem dependentRec (α : Type) (x : α) :
    PackedValue.rec (motive := fun p => p.α) (fun _ x => x)
      (PackedValue.mk α x) = x := rfl

inductive MixedTree (α : Type u) where
  | leaf : α → MixedTree α
  | branch : MixedTree α → α → MixedTree α → MixedTree α

theorem interspersedRec :
    MixedTree.rec (motive := fun _ : MixedTree Nat => Nat)
      (fun _ => Nat.zero) (fun _ _ _ _ rightIH => Nat.succ rightIH)
      (MixedTree.branch (MixedTree.leaf Nat.zero) Nat.zero
        (MixedTree.branch (MixedTree.leaf Nat.zero) Nat.zero (MixedTree.leaf Nat.zero)))
      = Nat.succ (Nat.succ Nat.zero) := rfl

theorem listParamRec (α β : Type) :
    List.rec (motive := fun _ : List α => Nat) Nat.zero
      (fun _ _ ih => Nat.succ ih) (List.nil : List α) = Nat.zero := rfl
