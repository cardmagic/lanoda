theorem accessibilityIntro (α : Type) (r : α → α → Prop) (x : α)
    (h : ∀ y, r y x → Acc r y) : Acc r x :=
  Acc.intro x h

theorem accessibilityRec (α : Type) (r : α → α → Prop) (x : α)
    (a : Acc r x) : True :=
  Acc.rec (motive := fun _ _ => True) (fun _ _ _ => True.intro) a

inductive WTree where
  | leaf : WTree
  | branch : (Bool → WTree) → WTree

theorem higherOrderRec :
    WTree.rec (motive := fun _ => Nat) Nat.zero
      (fun _ ih => Nat.succ (ih Bool.true))
      (WTree.branch fun _ => WTree.leaf) = Nat.succ Nat.zero := rfl

set_option inductive.autoPromoteIndices false in
inductive IndexedFork : Nat → Type where
  | leaf : IndexedFork Nat.zero
  | branch (n : Nat) :
      ((b : Bool) → (k : Nat) → IndexedFork n) → IndexedFork (Nat.succ n)

theorem indexedHigherOrderRec :
    IndexedFork.rec (motive := fun _ _ => Nat) Nat.zero
      (fun _ _ ih => Nat.succ (ih Bool.true Nat.zero))
      (IndexedFork.branch Nat.zero (fun _ _ => IndexedFork.leaf)) = Nat.succ Nat.zero := rfl

set_option inductive.autoPromoteIndices false in
inductive DependentFork : Nat → Type where
  | leaf (n : Nat) : DependentFork n
  | branch (n : Nat) :
      ((k : Nat) → (h : k = k) → DependentFork k) → DependentFork n

theorem dependentHigherOrderRec :
    DependentFork.rec (motive := fun _ _ => Nat) (fun n => n)
      (fun _ _ ih => ih (Nat.succ Nat.zero) rfl)
      (DependentFork.branch Nat.zero (fun k _ => DependentFork.leaf k)) = Nat.succ Nat.zero := rfl

inductive MixedTree where
  | leaf : MixedTree
  | branch : MixedTree → (Bool → MixedTree) → MixedTree

theorem mixedHigherOrderRec :
    MixedTree.rec (motive := fun _ => Nat) Nat.zero
      (fun _ _ directIH higherIH => Nat.succ (Nat.add directIH (higherIH Bool.true)))
      (MixedTree.branch (MixedTree.branch MixedTree.leaf (fun _ => MixedTree.leaf))
        (fun _ => MixedTree.branch MixedTree.leaf (fun _ => MixedTree.leaf))) =
      Nat.succ (Nat.succ (Nat.succ Nat.zero)) := rfl

theorem accessibilityLargeRec (α : Type) (r : α → α → Prop) (x : α)
    (h : ∀ y, r y x → Acc r y) :
    Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => Nat.zero) (Acc.intro x h) = Nat.zero := rfl

-- The only relation edge is false < true. The recursive call must follow it.
def accessibilityEdge (y x : Bool) : Prop :=
  Bool.rec (motive := fun _ => Prop) False
    (Bool.rec (motive := fun _ => Prop) True False y) x

-- Transparent definitions are necessary to exercise iota reduction.
set_option linter.defProp false in
def accessibilityChild : Acc accessibilityEdge false :=
  Acc.intro false (fun _ h => False.elim h)

set_option linter.defProp false in
def accessibilityParent : Acc accessibilityEdge true :=
  Acc.intro true (Bool.rec (motive := fun y => accessibilityEdge y true → Acc accessibilityEdge y)
    (fun _ => accessibilityChild) (fun h => False.elim h))

theorem accessibilityChildRec :
    Acc.rec (motive := fun _ _ => Nat)
      (fun x _ ih => Bool.rec (motive := fun b => (∀ y, accessibilityEdge y b → Nat) → Nat)
        (fun _ => Nat.zero) (fun child => Nat.succ (child false True.intro)) x ih)
      accessibilityParent = Nat.succ Nat.zero := rfl
