set_option exponentiation.threshold 100000
theorem quotientLarge : Nat.div (10 ^ 60 + 7) (10 ^ 30 + 1) = 999999999999999999999999999999 := rfl
theorem remainderLarge : Nat.mod (10 ^ 60 + 7) (10 ^ 30 + 1) = 8 := rfl
theorem divisorLarge : Nat.gcd (2 ^ 100 * 3 ^ 40) (6 ^ 50) = 2 ^ 50 * 3 ^ 40 := rfl
theorem shiftLeftLarge : Nat.shiftLeft 5 200 = 5 * 2 ^ 200 := rfl
theorem shiftRightLarge : Nat.shiftRight (5 * 2 ^ 200) 199 = 10 := rfl
theorem quotientZero : Nat.div (10 ^ 40) 0 = 0 := rfl
theorem remainderZero : Nat.mod (10 ^ 40) 0 = 10 ^ 40 := rfl
theorem certificates (m k : Nat) : (m % k + k * (m / k) = m ∧ m / 0 = 0) ∧ (0 < k → m % k < k) ∧ Nat.gcd 0 k = k ∧ Nat.gcd m k = Nat.gcd (k % m) m :=
  ⟨⟨Nat.mod_add_div m k, Nat.div_zero m⟩, fun h => Nat.mod_lt m h, Nat.gcd_zero_left k, Nat.gcd_rec m k⟩
