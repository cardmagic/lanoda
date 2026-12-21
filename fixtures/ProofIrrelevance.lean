theorem proofIrrel (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl

theorem proofFamilyIrrel (p : Nat → Prop) (f g : ∀ n, p n) :
    (fun n => f n) = (fun n => g n) := rfl

def changeProofIndex (p : Prop) (h₁ h₂ : p) (F : p → Type) (x : F h₁) : F h₂ := x

theorem distinctProofDomainControl (p _q : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl

theorem dataIdentity (x _y : Nat) : x = x := rfl

theorem propositionIdentity (p _q : Prop) : p = p := rfl

theorem dependentDomainControl (p : Nat → Prop) (n _m : Nat)
    (h₁ h₂ : p n) : h₁ = h₂ := rfl
