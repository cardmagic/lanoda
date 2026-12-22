universe u v w

theorem etaDependent (α : Sort u) (β : α → Sort v)
    (f _g : (a : α) → β a) : (fun a => f a) = f := rfl

theorem etaReverse (α : Sort u) (β : α → Sort v)
    (f : (a : α) → β a) : f = (fun a => f a) := rfl

theorem etaNested (α : Sort u) (β : α → Sort v)
    (γ : (a : α) → β a → Sort w)
    (f : (a : α) → (b : β a) → γ a b) :
    (fun a b => f a b) = f := rfl

theorem etaDifferentDomain (f : Nat → Nat) (_g : Bool → Nat) :
    (fun x => f x) = f := rfl

theorem etaCapture (a : Nat) (f : Nat → Nat) :
    (fun x => f x) = f ∧ (fun _ : Nat => f a) = (fun _ : Nat => f a) := ⟨rfl, rfl⟩
