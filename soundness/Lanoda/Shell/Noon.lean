import Lanoda.Shell.Gate
import Lanoda.Shell.Types
import Lanoda.Shell.Accepted
import Lanoda.Shell.Dawn
/-! A state with one inductive family that has constructors. The constant 5 is a proposition `N`. Its constructors are the constant 6 of the type `N` and the
constant 7 of the type `N → N`. The constant 8 is the recursor, but its name is empty and its type is `Prop`. Thus the kernel does not accept the group. All
conditions of `fields_sound`, `gate_sound`, and `recursors_theory` are true for this state. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- Four terms: `Prop`, `Sort 1`, the constant 5, and the type of functions from the constant 5 to itself. -/
def noon : State where
  scalar x := if x = "levelCount" then 3 else if x = "nodeCount" ∨ x = "temporaryBase" then 5
    else if x = "pairCount" ∨ x = "naturalCount" ∨ x = "pairBase" ∨ x = "naturalBase" ∨ x = "propositionSort" ∨ x = "currentDeclaration" then 1
    else if x = "oneLevel" then 2 else if x = "fuelLimit" then 1000 else 0
  array a i := if i = 1 then (if a = "levelTag" ∨ a = "nodeLeft" ∨ a = "declarationTypes" ∨ a = "declarationRecursors" then 1 else if a = "nodeTag" then 2 else if a = "declName" then 5
      else if a = "declarationKind" then 6 else if a = "constructorList" then 8 else 0)
    else if i = 0 then (if a = "constructorList" then 5 else 0)
    else if i = 2 then (if a = "levelTag" ∨ a = "nodeLeft" ∨ a = "nodeTag" then 2 else if a = "levelLeft" then 1 else if a = "constructorList" then 6 else 0)
    else if i = 3 then (if a = "nodeTag" then 3 else if a = "constructorList" then 7 else if a = "nodeLeft" then 5 else 0)
    else if i = 4 then (if a = "nodeTag" then 6 else if a = "nodeLeft" ∨ a = "nodeRight" then 3 else 0)
    else if i = 5 then (if a = "constantKind" then 6 else if a = "constantType" ∨ a = "constantJob" ∨ a = "constantStage" then 1
      else if a = "inductiveConstructorCount" ∨ a = "inductiveConstructorStart" then 2 else 0)
    else if i = 6 then (if a = "constantKind" then 7 else if a = "constantType" then 3 else if a = "constructorInductive" then 5 else if a = "constantJob" then 1
      else if a = "constantStage" then 2 else 0)
    else if i = 7 then (if a = "constantKind" then 7 else if a = "constantType" then 4 else if a = "constructorInductive" then 5
      else if a = "constantJob" ∨ a = "constructorIndex" ∨ a = "constructorFields" then 1 else if a = "constantStage" then 2 else 0)
    else if i = 8 then (if a = "constantKind" then 8 else if a = "constantType" ∨ a = "constantJob" then 1 else if a = "constantStage" then 3 else 0)
    else 0

theorem noon_prop : Holds noon 1 (.sort .zero) := .sort ⟨by decide, by decide⟩ (by decide +kernel) (.zero (by decide))
theorem noon_type : Holds noon 2 (.sort (.succ .zero)) :=
  .sort ⟨by decide, by decide⟩ (by decide +kernel) (.succ (by decide) (.zero (by decide)))
theorem noon_name : Holds noon 3 (.const 5 []) := .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil
theorem noon_arrow : Holds noon 4 (.pi (.const 5 []) (.const 5 [])) := .pi ⟨by decide, by decide⟩ (by decide +kernel) noon_name noon_name

theorem noon_core : Core noon where
  levels := {
    count := by decide
    fresh := fun i h => by
      have h : (3 : Int) ≤ i := h
      simp [noon, show i ≠ 1 by omega, show i ≠ 2 by omega]
    den := fun i h => by
      by_cases e : i = 1
      · subst e; exact ⟨.zero, .zero (by decide), fun _ => trivial⟩
      by_cases e' : i = 2
      · subst e'; exact ⟨.succ .zero, .succ (by decide) (.zero (by decide)), fun _ => trivial⟩
      · simp [noon, e, e'] at h
    opened := fun i => by simp [noon]
    zero := by decide
    null := by decide
    plain := fun i _ => by simp [noon] }
  nodeCount := by decide
  pairCount := by decide
  facts := fun i ⟨a, b⟩ => by
    have b : i < 5 := b
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · exact ⟨_, noon_prop, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, noon_type, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, noon_name, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain], by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, noon_arrow, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain], by decide, by simp [Term.Scoped], by decide, by decide⟩
  clean := fun i _ => by simp [noon]
  pairHead := fun h => .inl (by simp [noon])
  pairNext := fun h _ => .inl (by simp [noon])

theorem noon_rested : Rested noon := by
  have n1 : noon.scalar "nodeCount" = 5 := by decide
  have n2 : noon.scalar "pairCount" = 1 := by decide
  have n3 : noon.scalar "naturalCount" = 1 := by decide
  have n4 : noon.scalar "limbCount" = 0 := by decide
  have n5 : noon.scalar "levelCount" = 3 := by decide
  have n6 : noon.scalar "temporaryBase" = 5 := by decide
  have n7 : noon.scalar "loading" = 0 := by decide
  have n8 : noon.scalar "cacheCount" = 0 := by decide
  have z : ∀ a ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart", "temporaryHead", "temporaryNext", "permanentTable", "nodeFree",
      "pairHead", "pairNext"] ++ cacheNames, ∀ i, noon.array a i = 0 := by
    intro a m i
    simp only [cacheNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [noon]
  have nm := numerals_empty (s := { noon with array := fun _ _ => 0 }) (fun _ _ => rfl) n3 n4
  have nu : Numerals noon := (Unmoved.of (s := { noon with array := fun _ _ => 0 }) (t := noon) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) rfl rfl).numerals nm
  have emp : ∀ a ∈ cacheNames, ∀ i, noon.array a i = 0 := fun a m => z a (List.mem_append_right _ m)
  exact ⟨noon_core,
    ⟨fun h => .inl (z _ (by decide) h), fun h => .inl (z _ (by decide) h), fun h _ _ => .inl (z _ (by decide) h), fun q => by omega, by omega⟩, nu,
    ⟨⟨fun a m i q => absurd (emp a m i) q, by omega⟩, ⟨by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun i _ => z _ (by decide) i, ⟨fun h q => absurd (z _ (by decide) h) q, fun i a b => by omega⟩, by omega, by omega, n7, rfl⟩,
      ⟨⟨fun h q => absurd (z _ (by decide) h) q, fun p q => by have := q.1; have := q.2; omega⟩, by omega, by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun j a b => by omega,
        ⟨z _ (by decide) 0, fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun i j a b c => by omega⟩, by omega, by omega, Int.le_refl _,
        fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun j a b => by rw [z _ (by decide), z _ (by decide)]; omega,
        fun j a b => by rw [z _ (by decide)]; omega, fun i j a b c => by omega, fun j a b => by omega⟩,
      ⟨by decide, by decide⟩⟩, fun h => z _ (by decide) h, emp, by decide⟩

theorem noon_job {c} (h : noon.array "constantJob" c ≠ 0) : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 :=
  Classical.byContradiction fun n => h (by simp only [not_or] at n; simp [noon, n])

theorem noon_known {a : String} (m : a ∈ ["constantLevels", "constantValue", "unfoldStamp", "activeLevel", "knownName", "nameKnown", "constructorParameters", "recursorFamily",
    "inductiveIndices", "inductiveParameters", "nameText", "textStart", "textLength", "walkStamp", "declarationStart"]) (i) : noon.array a i = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [noon]

theorem noon_kind {c} (h : noon.array "constantKind" c ≠ 0) : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 :=
  Classical.byContradiction fun n => h (by simp only [not_or] at n; simp [noon, n])

theorem noon_family {c} (h : noon.array "constantKind" c = 6) : c = 5 := by
  rcases noon_kind (c := c) (by omega) with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem noon_filed : Filed bare noon where
  rested := noon_rested
  zeroed i := by simp [noon]
  stamps i := by rw [noon_known (by decide)]; decide
  epoch := by decide
  limit := by decide
  cost := by decide
  positive := by decide
  epochs := by decide
  unfolded i := by rw [noon_known (by decide)]; decide
  idle i := by rw [noon_known (by decide)]; decide
  stage c h := by rcases noon_job h with rfl | rfl | rfl | rfl <;> decide
  typed c := by
    refine ⟨⟨[], by rw [noon_known (by decide)]; exact .nil⟩, ?_⟩
    by_cases e : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8
    · rcases e with rfl | rfl | rfl | rfl
      · exact .inr ⟨_, noon_prop⟩
      · exact .inr ⟨_, noon_name⟩
      · exact .inr ⟨_, noon_arrow⟩
      · exact .inr ⟨_, noon_prop⟩
    · simp only [not_or] at e
      exact .inl (by simp [noon, e])
  listed k := by rw [noon_known (by decide)]; decide
  stated c h := by rcases noon_job h.1 with rfl | rfl | rfl | rfl <;> exact absurd h.2 (by decide)
  kinds h := by simp [bare] at h
  unnamed h := by simp [bare] at h
  special k _ h := by rw [noon_known (by decide)] at h; exact absurd h.1 (by decide)
  names k m a b h := by rw [noon_known (by decide)] at h; subst h; simp at m
  count c _ := by rw [noon_known (by decide)]; decide
  bounds c h := by
    rcases noon_kind (c := c) (by omega) with rfl | rfl | rfl | rfl
    iterate 3 exact absurd h (by decide)
    exact ⟨0, 0, 0, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
  family c h := absurd (noon_known (by decide) c) h
  ruled c k h := by have := h.visible; rcases noon_job this.1 with rfl | rfl | rfl | rfl <;> exact absurd this.2 (by decide)
  singled c _ h := fun q => by rcases noon_job (by assumption) with rfl | rfl | rfl | rfl <;> exact absurd q.2 (by decide)
  cached i h := by simp [noon] at h
  proposition := noon_prop
  one := .succ (by decide) (.zero (by decide))

theorem noon_grouped : Grouped noon 5 [] 0 1 0 (fun _ => 2) (fun _ => 5) (fun _ => .sort .zero) where
  head := by decide
  kind := by decide
  first := by decide
  levels := .nil
  listed := ⟨by decide, by decide, by decide, by decide, fun j q => by
    obtain rfl : j = 0 := by omega
    decide, fun j q => by decide⟩
  parameters := by decide
  few := by decide
  families j q := by
    obtain rfl : j = 0 := by omega
    exact ⟨by decide, _, noon_prop, rfl, .sort _⟩

/-- The types of the two constructors. -/
def noonForm (i : Nat) : Expr := if i = 0 then .const 5 [] else .pi (.const 5 []) (.const 5 [])

theorem noon_loaded : GroupLoaded noon 1 (fun _ => 2) (fun _ => 5) (fun _ => 2) (fun _ i => 6 + i) (fun _ => noonForm) where
  family j q := ⟨by decide, by decide, .inl (by decide), by decide, fun k _ => by rw [noon_known (by decide)]; decide⟩
  makers j q := ⟨by decide, by decide, by decide, by decide⟩
  total := by decide
  first c h k := by
    rcases noon_job (c := c) (by rw [h]; decide) with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact absurd k (by decide)
    · exact absurd k (by decide)
    · exact absurd k (by decide)
  valueless c h := by
    by_cases z : noon.array "constantKind" c = 0
    · omega
    · rcases noon_kind z with rfl | rfl | rfl | rfl <;> decide
  types j i _ h := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨by decide, _, noon_name, rfl, .const _ _⟩
    · exact ⟨by decide, _, noon_arrow, rfl, .pi (.const _ _) (.const _ _)⟩

/-- The theorem about the constructors applies to this state. -/
theorem noon_fields (reg : ∀ V, Assembled V → Regularity V) {n} : Runs program n "check_declaration" [] noon fun _ _ =>
    GroupStrict (bare.declare 5 [] (.sort .zero)) [] (fun _ => 5) (fun _ => .sort .zero) 1 0 (fun _ => 2) (fun _ => noonForm) :=
  fields_sound (F := 100) (M := 2) .bare bare_definitional reg noon_filed noon_grouped noon_loaded (by decide) (fun i j a b => by omega) (fun j q => rfl)
    (fun c h => by obtain rfl := noon_family h; decide) (fun c h => by obtain rfl := noon_family h; decide) (fun j q => by unfold Current; decide)
    (fun c => by
      by_cases e : c = 5
      · subst e; decide
      · simp [noon, e])
    (by decide) (by decide)

/-- The two constructors have the form that the theorem gives. -/
theorem noon_strict : GroupStrict (bare.declare 5 [] (.sort .zero)) [] (fun _ => 5) (fun _ => .sort .zero) 1 0 (fun _ => 2) (fun _ => noonForm) := by
  have k : ∀ G, Judge (bare.declare 5 [] (.sort .zero)) [] G (.typed (.const 5 []) (.sort .zero)) := fun G =>
    .const (k := ⟨[], .sort .zero, none⟩) (ls := []) (by simp [World.declare, Env.add]) rfl (by simp)
  have a : Judge (bare.declare 5 [] (.sort .zero)) [] [] (.typed (.pi (.const 5 []) (.const 5 [])) (.sort (.imax .zero .zero))) := .pi (k _) (k _)
  refine ⟨[], .zero, rfl, fun j _ => ⟨_, 0, .nil, .sort fun _ => rfl⟩, fun j i _ h => ?_⟩
  have r : ∀ G, Shapely (bare.declare 5 [] (.sort .zero)) [] (fun _ => 5) 1 0 .zero j G (.const 5 []) := fun G => .result (as := []) (.refl (k G)) (by simp)
  have h : i < 2 := h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact ⟨_, _, _, .nil, .refl (k _), r _⟩
  · exact ⟨_, _, _, .nil, .refl a, .field (k _) (.inl fun _ => rfl) (.family (as := []) (k := 0) (by omega) (.refl (k _)) (by simp)) (r _)⟩
theorem noon_makers : MakersLoaded noon 1 (fun _ => 2) (fun _ => 5) (fun _ i => 6 + i) where
  kinds j i _ h := by
    have n : ∀ k ∈ [1, 2, 3, 21, 22], noon.array "knownName" k ≠ ((6 + i : Nat) : Int) := fun k _ => by rw [noon_known (by decide)]; omega
    have h : i < 2 := h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by decide, by decide, by decide, n⟩
  second c h k := by
    rcases noon_job (c := c) (by rw [h]; decide) with rfl | rfl | rfl | rfl
    · exact .inl ⟨0, by omega, rfl⟩
    · exact .inr ⟨0, 0, by omega, by decide, rfl⟩
    · exact .inr ⟨0, 1, by omega, by decide, rfl⟩
    · exact absurd k (by decide)

theorem noon_stated : RecursorsStated noon 0 1 := by
  intro i h
  obtain rfl : i = 0 := by omega
  exact ⟨by decide, [], .sort .zero, .sort .zero, ⟨.nil, .nil, noon_prop⟩, rfl, .sort .zero⟩

theorem noon_recursors : RecursorsLoaded noon 0 1 (noon.array "declarationRecursors" (noon.scalar "currentDeclaration")) := by
  intro i h
  have h : (i : Int) < 1 := h
  obtain rfl : i = 0 := by omega
  refine ⟨.sort .zero, noon_prop, fun k b u => ?_, ?_, ?_, by decide⟩
  · have : ∀ {t k b}, Under t k b → t = .sort .zero → k = 0 := by
      intro t k b u
      induction u with
      | none => intro _; rfl
      | some w _ =>
        intro e
        subst e
        have z : ∀ {t k b}, Under t k b → t = .sort .zero → b = .sort .zero := by
          intro t k b u
          induction u with
          | none => exact id
          | some _ ih => intro e; cases ih e
        cases z w rfl
    rw [this u rfl]
    decide
  · rw [noon_known (a := "textStart") (by decide)]; decide
  · rw [noon_known (a := "textLength") (by decide)]; decide

/-- The theorem about the elimination applies to this state, which has a recursor. -/
theorem noon_gate (reg : ∀ V, Assembled V → Regularity V) (vs : List Nat) {n} : Runs program n "check_declaration" [] noon fun _ _ => ∃ u, Begun [] noon u ∧
    GateKnown ((bare.declare 5 [] (.sort .zero)).declares [] [(6, .const 5 []), (7, .pi (.const 5 []) (.const 5 []))]) [] vs u 0 1 (fun _ => 2) :=
  gate_sound (F := 100) (M := 2) (vs := vs) (fun _ m => absurd m (by simp)) .bare bare_definitional reg noon_filed noon_grouped noon_loaded (by decide) (fun i j a b => by omega) (fun j q => rfl)
    (by decide) (fun j i _ h => by
      have h : i < 2 := h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by simp [World.families, World.declare, Env.add, bare], by decide⟩)
    (fun c h => by obtain rfl := noon_family h; decide) (fun c h => by obtain rfl := noon_family h; decide) (fun j q => by unfold Current; decide)
    (fun c => by
      by_cases e : c = 5
      · subst e; decide
      · simp [noon, e])
    (by decide) (by decide) noon_makers noon_recursors

theorem noon_kept : RecursorsKept noon 0 1 (fun _ => 8) (fun _ => []) (fun _ => .sort .zero) where
  listed i h := by obtain rfl : i = 0 := by omega
                   decide
  facts _ _ := by decide
  entries _ _ := ⟨.sort .zero, ⟨.nil, .nil, noon_prop⟩, rfl, .sort .zero⟩
  apart i j _ _ := by omega
  third c j a b := by
    rcases noon_job (c := c) (by rw [j]; decide) with rfl | rfl | rfl | rfl
    · exact absurd a (by decide)
    · exact absurd a (by decide)
    · exact absurd a (by decide)
    · exact ⟨0, by omega, rfl⟩

/-- All conditions of `recursors_theory` are true for the state `noon`. -/
theorem noon_recursors_theory (reg : ∀ V, Assembled V → Regularity V) {n} : Runs program n "check_declaration" [] noon fun _ _ =>
    Assembled (bare.group [] 1 (fun _ => 2) (fun _ => 5) (fun _ => .sort .zero) (fun _ i => 6 + i) (fun _ i => if i = 0 then .const 5 [] else .pi (.const 5 []) (.const 5 [])) (fun _ => 8) (fun _ => [])
      (fun _ => .sort .zero)) :=
  (recursors_theory (F := 100) (M := 2) .bare bare_definitional reg noon_filed noon_grouped noon_loaded (by decide) (fun i j a b => by omega) (fun j q => rfl)
    (by decide) (fun j i _ h => by
      have h : i < 2 := h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by simp [World.families, World.declare, Env.add, bare], by decide⟩)
    (fun c h => by obtain rfl := noon_family h; decide) (fun c h => by obtain rfl := noon_family h; decide) (fun j q => by unfold Current; decide)
    (fun c => by
      by_cases e : c = 5
      · subst e; decide
      · simp [noon, e])
    (by decide) (by decide) noon_makers noon_recursors noon_kept).mono fun _ _ h => h.1

/-- The recursor of `noon` has no rules, so the facts about the rules have no content here. -/
theorem noon_rules : RulesKept noon 1 (fun _ => 8) where
  place k h := by rcases noon_kind (c := k) (by omega) with rfl | rfl | rfl | rfl <;> decide
  low _ _ := by decide
  value i k _ h := by
    have : noon.array "recursorRuleCount" ((8 : Nat) : Int) = 0 := by decide
    omega

/-- All conditions of `group_accepted` are true for the state `noon`. -/
theorem noon_accepted (reg : ∀ V, Assembled V → Regularity V) {n} : Runs program n "check_declaration" [] noon fun _ _ => ∃ u,
    GroupAccepted (bare.group [] 1 (fun _ => 2) (fun _ => 5) (fun _ => .sort .zero) (fun _ i => 6 + i) (fun _ i => if i = 0 then .const 5 [] else .pi (.const 5 []) (.const 5 [])) (fun _ => 8) (fun _ => [])
      (fun _ => .sort .zero)) [] [] noon u 0 1 (fun _ => 2) :=
  (group_accepted (F := 100) (M := 2) .bare bare_definitional reg noon_filed noon_grouped noon_loaded (by decide) (fun i j a b => by omega) (fun j q => rfl)
    (by decide) (fun j i _ h => by
      have h : i < 2 := h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact ⟨by simp [World.families, World.declare, Env.add, bare], by decide⟩)
    (fun c h => by obtain rfl := noon_family h; decide) (fun c h => by obtain rfl := noon_family h; decide) (fun j q => by unfold Current; decide)
    (fun c => by
      by_cases e : c = 5
      · subst e; decide
      · simp [noon, e])
    (by decide) (by decide) noon_makers noon_recursors noon_kept noon_rules).mono fun _ _ h => h.2.2.imp fun _ q => q.1
end Lanoda.Shell
