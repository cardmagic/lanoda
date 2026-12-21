theorem leRecProof (n : Nat) :
    Nat.le.rec (motive := fun _ _ => True) True.intro (fun {_} _ ih => ih)
      (Nat.le.step (Nat.le.refl : n ≤ n)) = True.intro := rfl

inductive IndexedChain : Nat → Type where
  | nil : IndexedChain Nat.zero
  | cons (n : Nat) : IndexedChain n → IndexedChain (Nat.succ n)

theorem chainRec :
    IndexedChain.rec (motive := fun _ _ => Nat) Nat.zero
      (fun _ _ ih => Nat.succ ih)
      (IndexedChain.cons (Nat.succ Nat.zero) (IndexedChain.cons Nat.zero IndexedChain.nil)) =
      Nat.succ (Nat.succ Nat.zero) := rfl

set_option inductive.autoPromoteIndices false in
inductive Mark : Nat → Prop where
  | intro (n : Nat) : Mark n

theorem markLargeRec (n : Nat) :
    Mark.rec (motive := fun _ _ => Nat) (fun k => k) (Mark.intro n) = n := rfl

inductive Hidden : Nat → Prop where
  | intro (n : Nat) : Hidden (Nat.succ n)

theorem hiddenSmallRec (n : Nat) : True :=
  Hidden.rec (motive := fun _ _ => True) (fun _ => True.intro) (Hidden.intro n)

theorem heqRecRefl :
    HEq.rec (motive := fun {_} _ _ => Nat) Nat.zero (HEq.refl Nat.zero) = Nat.zero := rfl

theorem punitRec :
    PUnit.rec (motive := fun _ => Nat) Nat.zero (PUnit.unit : PUnit) = Nat.zero := rfl
