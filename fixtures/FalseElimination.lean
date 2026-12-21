-- Lean 4.34.0, exported by lean4export 3.1.0.
theorem falseElimination (h : False) : True := False.elim h

def falseNat (h : False) : Nat := False.elim h

theorem falseEliminationType (h : False) : falseNat h = Nat.zero :=
  False.elim h
