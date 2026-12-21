-- Lean 4.34.0, exported by lean4export 3.1.0.
universe u v

theorem pprodSecond (α : Sort u) (β : Sort v) (a : α) (b : β) :
    (PProd.mk a b).snd = b := rfl

theorem finValue (n k : Nat) (h : k < n) :
    (Fin.mk k h : Fin n).val = k := rfl

theorem finBound (n : Nat) (f : Fin n) :
    f.isLt = f.isLt := rfl

structure AuditDependentFields where
  α : Type
  value : α

theorem dependentFieldConstructor (α : Type) (x : α) :
    (AuditDependentFields.mk α x).value = x := rfl

theorem dependentFieldNeutral (p : AuditDependentFields) :
    p.value = p.value := rfl

theorem dependentTypeProjection (α : Type) (x : α) :
    (AuditDependentFields.mk α x).α = α := rfl

theorem finBoundConstructor (n k : Nat) (h : k < n) :
    ((Fin.mk k h : Fin n).isLt) = h := rfl
