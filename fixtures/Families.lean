-- Lean 4.34.0, exported by lean4export 3.1.0.
universe u

theorem listConstructor (α : Type u) (a : α) :
    List.cons a (List.nil : List α) = List.cons a List.nil := rfl

inductive AuditTree (α : Type u) where
  | leaf : α → AuditTree α
  | branch : AuditTree α → AuditTree α → AuditTree α

theorem treeConstructor (α : Type u) (a : α) :
    AuditTree.branch (AuditTree.leaf a) (AuditTree.leaf a) =
      AuditTree.branch (AuditTree.leaf a) (AuditTree.leaf a) := rfl

inductive NestedTree (α : Type u) where
  | node : List (NestedTree α) → NestedTree α

theorem nestedIdentity (α : Type u) (t : NestedTree α) : t = t := rfl

mutual
  inductive MutualA where
    | fromB : MutualB → MutualA
  inductive MutualB where
    | fromA : MutualA → MutualB
end

theorem mutualIdentity (t : MutualA) : t = t := rfl

inductive IndexedBox : Nat → Type where
  | zero : IndexedBox Nat.zero

theorem indexedIdentity (t : IndexedBox Nat.zero) : t = t := rfl

structure DependentFields where
  α : Type
  value : α

theorem dependentFieldsIdentity (t : DependentFields) : t = t := rfl

inductive EmptyType : Type
theorem emptyTypeIdentity (t : EmptyType) : t = t := rfl

theorem natLeRefl (n : Nat) : n ≤ n := Nat.le.refl

theorem natLeStep (n m : Nat) (h : n ≤ m) : n ≤ Nat.succ m :=
  Nat.le.step h

theorem finConstructor (n k : Nat) (h : k < n) :
    (Fin.mk k h : Fin n) = Fin.mk k h := rfl

inductive IndexedValue (α : Type u) : Nat → Type u where
  | make (n : Nat) (a : α) : IndexedValue α (Nat.succ n)

theorem indexedValueConstructor (α : Type u) (n : Nat) (a : α) :
    IndexedValue.make n a = IndexedValue.make n a := rfl

inductive DependentIndex : (α : Type) → α → Type 1 where
  | nat (n : Nat) : DependentIndex Nat n

theorem dependentIndexConstructor (n : Nat) :
    DependentIndex.nat n = DependentIndex.nat n := rfl

theorem natLeElimination (n m : Nat) (h : n ≤ m) : True := by
  cases h with
  | refl => exact True.intro
  | step _ => exact True.intro

theorem universeConditional (t : PUnit.{u}) : t = t := rfl

universe v

theorem pprodConstructor (α : Sort u) (β : Sort v) (a : α) (b : β) :
    PProd.mk a b = PProd.mk a b := rfl

theorem pprodProjection (α : Sort u) (β : Sort v) (a : α) (b : β) :
    (PProd.mk a b).fst = a := rfl
