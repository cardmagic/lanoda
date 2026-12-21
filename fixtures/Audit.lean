-- Real Lean 4.34.0 inputs for the NDJSON 3.1.0 regression fixtures.
theorem unusedBinder (p q : Prop) (h : p) : q → p := fun (_ : q) => h

theorem zeroEq : 0 = Nat.zero := rfl
theorem succEq : Nat.succ 3 = 4 := rfl
theorem trueTrivial : True := trivial
theorem falseIdentity (h : False) : False := h
theorem boolRefl : Bool.true = Bool.true := rfl
theorem andIntro (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
theorem iffIntro (p q : Prop) (hpq : p → q) (hqp : q → p) : p ↔ q := ⟨hpq, hqp⟩

theorem usePropext (p q : Prop) (h : p ↔ q) : p = q := propext h
noncomputable def choiceWitness.{u} (α : Sort u) (h : Nonempty α) : α := Classical.choice h

theorem quotientSound.{u} {α : Sort u} {r : α → α → Prop} {a b : α}
    (h : r a b) : Quot.mk r a = Quot.mk r b := Quot.sound h

structure AuditStructure where
  value : Nat

theorem projectionRefl (p : AuditStructure) : p.value = p.value := rfl
theorem stringRefl : "audit" = "audit" := rfl
