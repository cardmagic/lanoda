-- Actual Lean 4.34.0 kernel quotient computation rules.
theorem quotientLiftBeta.{u,v} {α : Sort u} {r : α → α → Prop}
    {β : Sort v} (f : α → β) (h : ∀ a b : α, r a b → f a = f b) (a : α) :
    Quot.lift f h (Quot.mk r a) = f a := rfl

theorem quotientIndBeta.{u} {α : Sort u} {r : α → α → Prop}
    {β : Quot r → Prop} (h : ∀ a : α, β (Quot.mk r a)) (a : α) :
    Quot.ind h (Quot.mk r a) = h a := rfl
