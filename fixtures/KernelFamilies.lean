inductive HiddenSort : Type 1
  | mk : ((x : Nat) → (fun (_ : Type 1) => Type) HiddenSort) → HiddenSort

inductive HiddenData : Type
  | mk : ((x : Nat) → (fun (_ : Type) => Nat) HiddenData) → HiddenData

mutual
inductive EvenList (A : Type) : Type
  | zero : EvenList A
  | succ : A → OddList A → EvenList A
inductive OddList (A : Type) : Type
  | succ : A → EvenList A → OddList A
end

inductive OddTree : Type
  | leaf : OddTree
  | node : OddList OddTree → OddTree

mutual
inductive FirstBox (A : Type) : Type
  | mk : A → FirstBox A
inductive SecondBox (A : Type) : Type
  | mk : FirstBox A → SecondBox A
end

inductive BoxTree : Type
  | leaf : BoxTree
  | node : FirstBox BoxTree → BoxTree

theorem hiddenSort (value : HiddenSort) : value = value :=
  HiddenSort.rec (motive := fun value => value = value) (fun _ => rfl) value

theorem hiddenData : HiddenData.rec (motive := fun _ => Nat) (fun field => field 0) (HiddenData.mk (fun _ => 3)) = 3 := rfl

theorem oddTree (tree : OddTree) : tree = tree :=
  OddTree.rec (motive_1 := fun tree => tree = tree) (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    rfl (fun _ _ => rfl) trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) tree

theorem boxTree (tree : BoxTree) : tree = tree :=
  BoxTree.rec (motive_1 := fun tree => tree = tree) (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    rfl (fun _ _ => rfl) (fun _ _ => trivial) (fun _ _ => trivial) tree

inductive TwoProofs : Prop
  | first : TwoProofs
  | second : TwoProofs

theorem twoProofs (proof : TwoProofs) : True :=
  TwoProofs.rec (motive := fun _ => True) trivial trivial proof


inductive Producer (A : Type) : Type
  | mk : (Nat → A) → Producer A
inductive ProducerTree : Type
  | leaf : ProducerTree
  | node : Producer ProducerTree → ProducerTree
abbrev Arrow (A : Type) : Type := Nat → A
inductive HiddenArrow : Type
  | leaf : HiddenArrow
  | node : Arrow HiddenArrow → HiddenArrow
theorem producerTree (tree : ProducerTree) : tree = tree := rfl
theorem hiddenArrow (tree : HiddenArrow) : tree = tree := rfl
