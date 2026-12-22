-- Lean 4.35.0, lean4export NDJSON 3.1.0.
import Lean

def wrongArithmetic (_ _ : Nat) : Nat := 0

theorem largeNatAdd : Nat.add 4294967296 7 = 4294967303 := rfl
theorem largeNatMul : Nat.mul 65536 65536 = 4294967296 := rfl
theorem largeNatPow : Nat.pow 2 32 = 4294967296 := rfl
theorem natPowZero : Nat.pow 0 0 = 1 := rfl
theorem natMulZero : Nat.mul 999999999999999 0 = 0 := rfl
theorem natAddBoundary : Nat.add 999999999999998 1 = 999999999999999 := rfl
