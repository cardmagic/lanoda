-- Lean 4.34.0, exported with lean4export 3.1.0.
theorem natRecZero :
    Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) Nat.zero = Nat.zero := rfl

theorem natRecSucc :
    Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) (Nat.succ (Nat.succ Nat.zero)) =
      Nat.succ (Nat.succ Nat.zero) := rfl

theorem natRecLiteral :
    Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) 3 = 3 := rfl

theorem natInduction (n : Nat) : n = n :=
  Nat.rec (motive := fun k => k = k) rfl (fun _ _ => rfl) n

theorem boolRecFalse :
    Bool.rec (motive := fun _ => Nat) Nat.zero (Nat.succ Nat.zero) Bool.false = Nat.zero := rfl

theorem boolRecTrue :
    Bool.rec (motive := fun _ => Nat) Nat.zero (Nat.succ Nat.zero) Bool.true = Nat.succ Nat.zero := rfl

theorem natRecTwenty :
    Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) 20 = 20 := rfl

theorem natRecBigPredecessor :
    Nat.rec (motive := fun _ => Nat) Nat.zero (fun n _ => n) 1000000000000000000000000 =
      999999999999999999999999 := rfl

theorem eqRecRefl :
    Eq.rec (motive := fun (_ : Nat) _ => Nat) Nat.zero (Eq.refl Nat.zero) = Nat.zero := rfl

theorem eqRecDependent (a b : Nat) (h : a = b) : b = b :=
  Eq.rec (motive := fun z _ => z = z) (Eq.refl a) h

theorem eqNdrecRefl :
    Eq.ndrec (motive := fun (_ : Nat) => Nat) Nat.zero (Eq.refl Nat.zero) = Nat.zero := rfl

theorem eqTransport (a b : Nat) (h : a = b) : b = b :=
  Eq.ndrec (motive := fun z => z = z) (Eq.refl a) h

theorem eqRecNeutral (h : Nat.zero = Nat.zero) :
    Eq.rec (motive := fun (_ : Nat) _ => Nat) Nat.zero h =
      Eq.rec (motive := fun (_ : Nat) _ => Nat) Nat.zero h := rfl
