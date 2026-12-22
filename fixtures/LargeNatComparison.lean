-- Lean 4.35.0, lean4export NDJSON 3.1.0.
import Lean

def falseComparison (_ _ : Nat) : Bool := false
def trueComparison (_ _ : Nat) : Bool := true

theorem largeNatLe : Nat.ble 57344 4294967296 = true := rfl
theorem largeNatGt : Nat.ble 4294967296 57344 = false := rfl
theorem largeNatEq : Nat.ble 4294967296 4294967296 = true := rfl
theorem largeNatBoundary : Nat.ble (Nat.succ 999999999999998) 999999999999999 = true := rfl
