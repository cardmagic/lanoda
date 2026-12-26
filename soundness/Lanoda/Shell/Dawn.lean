import Lanoda.Shell.Chain
import Lanoda.Shell.Stock
/-! A whole file with one definition: the constant 5 is `Prop`. The state before the declaration has all properties that `file_sound` needs, and the real
functions `check_declaration` and `release` run on it. Thus the assumptions about the state and the loader do not contradict each other. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The state after the loader. The first declaration is ready for the check. -/
def dawn : State where
  scalar x := if x = "levelCount" ∨ x = "nodeCount" ∨ x = "temporaryBase" then 3
    else if x = "pairCount" ∨ x = "naturalCount" ∨ x = "pairBase" ∨ x = "naturalBase" ∨ x = "propositionSort" ∨ x = "currentDeclaration" then 1
    else if x = "oneLevel" then 2 else if x = "fuelLimit" then 1000 else 0
  array a i := if i = 1 then (if a = "levelTag" ∨ a = "nodeLeft" then 1 else if a = "nodeTag" ∨ a = "declarationKind" then 2 else if a = "declName" then 5 else 0)
    else if i = 2 then (if a = "levelTag" ∨ a = "nodeLeft" ∨ a = "nodeTag" then 2 else if a = "levelLeft" then 1 else 0)
    else if i = 5 then (if a = "constantKind" ∨ a = "constantType" then 2 else if a = "constantValue" ∨ a = "constantJob" ∨ a = "constantStage" then 1 else 0)
    else 0

theorem dawn_prop : Holds dawn 1 (.sort .zero) := .sort ⟨by decide, by decide⟩ (by decide +kernel) (.zero (by decide))
theorem dawn_type : Holds dawn 2 (.sort (.succ .zero)) :=
  .sort ⟨by decide, by decide⟩ (by decide +kernel) (.succ (by decide) (.zero (by decide)))

theorem dawn_core : Core dawn where
  levels := {
    count := by decide
    fresh := fun i h => by
      have h : (3 : Int) ≤ i := h
      simp [dawn, show i ≠ 1 by omega, show i ≠ 2 by omega]
    den := fun i h => by
      by_cases e : i = 1
      · subst e; exact ⟨.zero, .zero (by decide), fun _ => trivial⟩
      by_cases e' : i = 2
      · subst e'; exact ⟨.succ .zero, .succ (by decide) (.zero (by decide)), fun _ => trivial⟩
      · simp [dawn, e, e'] at h
    opened := fun i => by simp [dawn]
    zero := by decide
    null := by decide
    plain := fun i _ => by simp [dawn] }
  nodeCount := by decide
  pairCount := by decide
  facts := fun i ⟨a, b⟩ => by
    have b : i < 3 := b
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · exact ⟨_, dawn_prop, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, dawn_type, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
  clean := fun i _ => by simp [dawn]
  pairHead := fun h => .inl (by simp [dawn])
  pairNext := fun h _ => .inl (by simp [dawn])

theorem dawn_rested : Rested dawn := by
  have n1 : dawn.scalar "nodeCount" = 3 := by decide
  have n2 : dawn.scalar "pairCount" = 1 := by decide
  have n3 : dawn.scalar "naturalCount" = 1 := by decide
  have n4 : dawn.scalar "limbCount" = 0 := by decide
  have n5 : dawn.scalar "levelCount" = 3 := by decide
  have n6 : dawn.scalar "temporaryBase" = 3 := by decide
  have n7 : dawn.scalar "loading" = 0 := by decide
  have n8 : dawn.scalar "cacheCount" = 0 := by decide
  have z : ∀ a ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart", "temporaryHead", "temporaryNext", "permanentTable", "nodeFree",
      "pairHead", "pairNext"] ++ cacheNames, ∀ i, dawn.array a i = 0 := by
    intro a m i
    simp only [cacheNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dawn]
  have nm := numerals_empty (s := { dawn with array := fun _ _ => 0 }) (fun _ _ => rfl) n3 n4
  have nu : Numerals dawn := (Unmoved.of (s := { dawn with array := fun _ _ => 0 }) (t := dawn) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) rfl rfl).numerals nm
  have emp : ∀ a ∈ cacheNames, ∀ i, dawn.array a i = 0 := fun a m => z a (List.mem_append_right _ m)
  exact ⟨dawn_core,
    ⟨fun h => .inl (z _ (by decide) h), fun h => .inl (z _ (by decide) h), fun h _ _ => .inl (z _ (by decide) h), fun q => by omega, by omega⟩, nu,
    ⟨⟨fun a m i q => absurd (emp a m i) q, by omega⟩, ⟨by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun i _ => z _ (by decide) i, ⟨fun h q => absurd (z _ (by decide) h) q, fun i a b => by omega⟩, by omega, by omega, n7, rfl⟩,
      ⟨⟨fun h q => absurd (z _ (by decide) h) q, fun p q => by have := q.1; have := q.2; omega⟩, by omega, by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun j a b => by omega,
        ⟨z _ (by decide) 0, fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun i j a b c => by omega⟩, by omega, by omega, Int.le_refl _,
        fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun j a b => by rw [z _ (by decide), z _ (by decide)]; omega,
        fun j a b => by rw [z _ (by decide)]; omega, fun i j a b c => by omega, fun j a b => by omega⟩,
      ⟨by decide, by decide⟩⟩, fun h => z _ (by decide) h, emp, by decide⟩

theorem dawn_kind {c} : dawn.array "constantKind" c = 0 ∨ dawn.array "constantKind" c = 2 := by
  by_cases e : c = 5
  · subst e; exact .inr (by decide)
  · exact .inl (by simp [dawn, e])

theorem dawn_job {c} (h : dawn.array "constantJob" c ≠ 0) : c = 5 :=
  Classical.byContradiction fun n => h (by simp [dawn, n])

theorem dawn_filed : Filed bare dawn where
  rested := dawn_rested
  zeroed i := by simp [dawn]
  stamps i := by simp [dawn]
  epoch := by decide
  limit := by decide
  cost := by decide
  positive := by decide
  epochs := by decide
  unfolded i := by simp [dawn]
  idle i := by simp [dawn]
  stage c h := by obtain rfl := dawn_job h; decide
  typed c := by
    refine ⟨⟨[], ?_⟩, ?_⟩
    · have : dawn.array "constantLevels" c = 0 := by simp [dawn]
      rw [this]; exact .nil
    · by_cases e : c = 5
      · subst e; exact .inr ⟨_, dawn_type⟩
      · exact .inl (by simp [dawn, e])
  listed k := by simp [dawn]
  stated c h := by obtain rfl := dawn_job h.1; exact absurd h.2 (by decide)
  kinds h := by simp [bare] at h
  unnamed h := by simp [bare] at h
  special k _ h := by have := dawn_job h.1; simp [dawn] at this
  names k m a b h := by simp [dawn] at h; subst h; simp at m
  count c h := by have := @dawn_kind c; omega
  bounds c h := by have := @dawn_kind c; omega
  family c h := by simp [dawn] at h
  ruled c k h := by have := h.kind; have := @dawn_kind c; omega
  singled c h := by have := @dawn_kind c; omega
  cached i h := by simp [dawn] at h
  proposition := dawn_prop
  one := .succ (by decide) (.zero (by decide))

theorem dawn_pending : Pending bare dawn 5 [] 2 (.sort (.succ .zero)) (.sort .zero) (.sort (.succ .zero)) (.sort .zero) where
  name := by decide
  kind := by decide
  sort := .inl rfl
  job := by decide
  alone d h := dawn_job (by rw [h]; decide)
  tag := by decide
  unlisted j _ := by simp [dawn]
  unknown := by decide
  levels := .nil
  type := dawn_type
  value := dawn_prop
  closedType := rfl
  closedValue := rfl
  seesType := .sort _
  seesValue := .sort _
  fresh := rfl
  small := by decide

/-- The state before the next declaration. -/
def following (r : State) : State := { r with scalar := set r.scalar "currentDeclaration" (r.scalar "currentDeclaration" + 1) }

/-- The real functions accept the declaration and release its work. -/
theorem dawn_runs : ∃ a u b r, call program 40 "check_declaration" [] dawn = some (a, u) ∧ call program 40 "release" [] u = some (b, r) ∧
    r.scalar "walkEpoch" + 2 ^ 32 * r.scalar "fuelLimit" ≤ 2 ^ 61 := by
  have h : ((callBy program 300 40 "check_declaration" [] dawn).any fun p => (callBy program 300 40 "release" [] p.2).any fun q =>
      decide (q.2.scalar "walkEpoch" + 2 ^ 32 * q.2.scalar "fuelLimit" ≤ 2 ^ 61)) = true := by decide +kernel
  simp only [Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, u⟩, e, ⟨b, r⟩, e', c⟩ := h
  exact ⟨a, u, b, r, call_of e, call_of e', c⟩

/-- The file passes. -/
theorem dawn_passes : ∃ w, Passes bare dawn single w := by
  obtain ⟨a, u, b, r, e, e', c⟩ := dawn_runs
  refine ⟨following r, .turn .none dawn_pending e e' ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun x q => ?_⟩, by simp [following]⟩ ?_⟩
  · exact set_other _ (by rintro rfl; revert q; decide)
  · simpa [following] using c

/-- The theorem for a whole file applies to this file. -/
theorem dawn_sound (reg : ∀ W, Assembled W → Regularity W) : WellTyped single :=
  let ⟨_, p⟩ := dawn_passes
  whole_file_sound reg dawn_filed p
end Lanoda.Shell
