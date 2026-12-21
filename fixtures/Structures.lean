-- Lean 4.34.0, exported by lean4export 3.1.0.
universe u v

structure Plain where
  value : Nat

theorem plainProjection : (Plain.mk Nat.zero).value = Nat.zero := rfl

structure FunctionBox (α : Type u) (β : Type v) where
  value : α → β

theorem functionProjection (α : Type u) (β : Type v) (a : α) (b : β) :
    (@FunctionBox.mk α β (fun _ => b)).value a = b := rfl

structure DependentBox (α : Type u) (β : α → Type v) (a : α) where
  value : β a

theorem dependentProjection (α : Type u) (β : α → Type v) (a : α) (b : β a) :
    (@DependentBox.mk α β a b).value = b := rfl

structure Pair where
  x : Nat
  y : Nat

theorem multiField (p : Pair) : p.x = p.x := rfl

inductive RecursiveBox where
  | next : RecursiveBox → RecursiveBox

theorem recursiveBox (p : RecursiveBox) : p = p := rfl

structure ProofBox : Prop where
  proof : True

theorem propBox (p : ProofBox) : p = p := rfl
