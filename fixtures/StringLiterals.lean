-- Isolated prelude for exercising actual NDJSON string literals without
-- exporting thousands of unrelated standard-library records.
-- lcAny is compiler plumbing and does not appear in the export.
prelude
unsafe axiom lcAny : Type
inductive Char : Type where
  | sample : Char
inductive List (α : Type u) : Type u where
  | nil : List α
  | cons : α → List α → List α
inductive String : Type where
  | sample : String
noncomputable def String.ofList (_ : List Char) : String := String.sample
inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a
theorem emptyStringRefl : @Eq String "" "" := Eq.refl
theorem unicodeStringRefl : @Eq String "é😀\n\"\\" "é😀\n\"\\" := Eq.refl
