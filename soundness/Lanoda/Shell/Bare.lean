import Lanoda.Shell.Compute
import Lanoda.Shell.File
/-! The start of a file: the theory without constants, and a state without constants. The conditions about the kernel state do not contradict each
other. The conditions about the theory (`Injective`, `Unique`, `Conservative`) stay open. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The theory without constants. -/
def bare : World := ⟨fun _ => none, fun _ => False, fun _ => none⟩

theorem bare_sealed : Sealed bare := ⟨fun q => by simp [bare] at q, fun q => q.elim, fun q => by simp [bare] at q⟩

theorem bare_lawful (us) : Lawful bare us := by
  constructor <;> intros <;> simp_all [bare]

/-- The empty theory is ready for the first declaration. -/
theorem bare_founded : Founded bare :=
  ⟨⟨fun h => by simp [bare] at h, fun h => by simp [bare] at h, fun h => by simp [bare] at h⟩, bare_sealed, bare_lawful⟩
theorem bare_definitional : Definitional bare := ⟨bare_founded, fun _ => rfl, fun h => by simp [bare] at h⟩

/-- A state with one term: the sort of the propositions, at the place 1. -/
def seed : State where
  scalar x := if x = "levelCount" ∨ x = "nodeCount" ∨ x = "temporaryBase" then 2
    else if x = "pairCount" ∨ x = "naturalCount" ∨ x = "propositionSort" ∨ x = "currentDeclaration" ∨ x = "failureEpoch" then 1
    else if x = "fuel" then 1000 else 0
  array a i := if i = 1 then (if a = "levelTag" ∨ a = "nodeLeft" then 1 else if a = "nodeTag" then 2 else 0) else 0

theorem seed_holds : Holds seed 1 (.sort .zero) := by
  refine .sort ⟨by decide, by decide⟩ (by decide +kernel) (.zero (by decide))

theorem seed_core : Core seed where
  levels := {
    count := by decide
    fresh := fun i h => by
      have : (2 : Int) ≤ i := h
      have : i ≠ 1 := by omega
      simp [seed, this]
    den := fun i h => by
      by_cases e : i = 1
      · subst e; exact ⟨.zero, .zero (by decide), fun _ => trivial⟩
      · simp [seed, e] at h
    opened := fun i => by simp [seed]
    zero := by decide
    null := by decide
    plain := fun i _ => by simp [seed] }
  nodeCount := by decide
  pairCount := by decide
  facts := fun i ⟨a, b⟩ => by
    have b : i < 2 := b
    obtain rfl : i = 1 := by omega
    exact ⟨_, seed_holds, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
  clean := fun i _ => by simp [seed]
  pairHead := fun h => .inl (by simp [seed])
  pairNext := fun h _ => .inl (by simp [seed])

theorem seed_plain (us) : Plain bare us seed where
  stated c v := (v.1 (by simp [seed])).elim
  kinds h := by simp [bare] at h
  unnamed h := by simp [bare] at h
  special k _ v := v.1 (by simp [seed])
  names k m a b h := by simp [seed] at h; subst h; simp at m
  count c h := by simp [seed] at h
  bounds c h := by simp [seed] at h
  ruled c k h := by have := h.kind; simp [seed] at this
  singled c h := by simp [seed] at h
  active m h := by simp [seed] at h
  checked i h := by simp [seed] at h
  plain i h := by simp [seed] at h
  parents i h := by simp [seed] at h
  family c h := by simp [seed] at h
  cached i h := by simp [seed] at h
  proposition := seed_holds

theorem seed_inv (us) : Inv (plainSetting bare us) seed := by
  refine ⟨seed_core, ?_, fun i => by simp [seed], fun c => by simp [seed], ?_, fun i h => by simp [seed] at h, fun a m i h => ?_, seed_plain us, ?_⟩
  · exact ⟨fun h => .inl (by simp [seed]), fun h => .inl (by simp [seed]), fun k _ _ => .inl (by simp [seed]), fun _ k => by simp [seed], by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · simp only [reducedNames, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp [seed] at h
  · refine ⟨by decide, by decide, fun j => ?_, fun j _ _ => ?_, fun j _ _ => ⟨?_, ?_, ?_, fun i q => ?_, fun q => ?_⟩, fun j a b => ?_, fun i j a b => ?_⟩ <;>
      simp [seed] at * <;> omega

/-- The real function `infer` accepts the term in this state. -/
theorem seed_runs : ((call Kernel.program 40 "infer" [1, 1] seed).map fun p => p.1) = some 0 := by
  have h : ((callBy Kernel.program 200 40 "infer" [1, 1] seed).map fun p => p.1) = some 0 := by decide +kernel
  simp only [Option.map_eq_some_iff] at h ⊢
  obtain ⟨p, e, q⟩ := h
  exact ⟨p, call_of e, q⟩

theorem bare_firing (us) : Firing bare us := fun _ _ _ h => h.elim

/-- One run where all conditions are true: `infer` accepts the sort of the propositions, and the type that it finds is correct. -/
theorem seed_sound {us} (inj : Injective bare us) (uniq : Unique bare us) (cons : Conservative bare us) :
    ∃ u T A, call Kernel.program 40 "infer" [1, 1] seed = some (0, u) ∧ Holds u (u.scalar "result") T ∧
      Sees (fun _ => none) 0 T A ∧ Judge bare us [] (Form.typed (.sort .zero) A) := by
  have r := seed_runs
  simp only [Option.map_eq_some_iff] at r
  obtain ⟨⟨_, u⟩, e, rfl⟩ := r
  obtain ⟨T, A, h⟩ := plain_infer bare_definitional inj uniq cons (bare_firing us) (seed_inv us) seed_holds rfl (.sort _) _ u e
  exact ⟨u, T, A, e, h⟩

end Lanoda.Shell
