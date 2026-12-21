theorem andCases (a b : Prop) (h : a ∧ b) : a :=
  And.casesOn h (fun ha _ => ha)

structure ProofRecord : Prop where
  first : True
  second : first = first

theorem proofRecordSecond (p : ProofRecord) : p.first = p.first :=
  p.second

theorem existsIdentity (p : Exists (fun (_ : Nat) => True)) : p = p := rfl

theorem andRight (a b : Prop) (h : a ∧ b) : b := h.right

theorem iffForward (a b : Prop) (h : a ↔ b) : a → b := h.mp
