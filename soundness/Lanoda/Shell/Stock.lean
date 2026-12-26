import Lanoda.Shell.Bare
/-! A state with a visible definition: the constant 5 has the type `Sort 1` and the value `Prop`. All conditions about the state are true, and the real
function `infer` accepts the term that names the constant. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The theory with one definition. -/
def single : World := bare.define 5 [] (.sort (.succ .zero)) (.sort .zero)

theorem single_accepted : Accepted bare [] 2 (.sort (.succ .zero)) (.sort .zero) :=
  ⟨.nil, ⟨_, .sort trivial, fun q => absurd q (by decide)⟩, .sort trivial⟩

theorem single_definitional : Definitional single :=
  bare_definitional.define (t := .sort (.succ .zero)) (v := .sort .zero) rfl (by decide) single_accepted (.sort _) (.sort _)

/-- The one rule of this theory is the rule of a definition. -/
theorem single_firing (us) : Firing single us := fun _ _ _ h g => by
  rcases h with h | rfl
  · exact h.elim
  · exact (g.compound _ _ rfl).elim

theorem single_constant {n q} (h : single.constants n = some q) : n = 5 ∧ q = ⟨[], .sort (.succ .zero), some (.sort .zero)⟩ := by
  simp only [single, World.define, Env.add, bare] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- Three terms: `Prop`, `Sort 1`, and the constant 5. -/
def stock : State where
  scalar x := if x = "levelCount" then 3 else if x = "nodeCount" ∨ x = "temporaryBase" then 4
    else if x = "pairCount" ∨ x = "naturalCount" ∨ x = "propositionSort" then 1
    else if x = "currentDeclaration" ∨ x = "failureEpoch" then 2
    else if x = "fuel" then 1000 else 0
  array a i := if i = 1 then (if a = "levelTag" ∨ a = "nodeLeft" then 1 else if a = "nodeTag" then 2 else 0)
    else if i = 2 then (if a = "levelTag" ∨ a = "nodeLeft" ∨ a = "nodeTag" then 2 else if a = "levelLeft" then 1 else 0)
    else if i = 3 then (if a = "nodeTag" then 3 else if a = "nodeLeft" then 5 else 0)
    else if i = 5 then (if a = "constantKind" ∨ a = "constantType" then 2 else if a = "constantValue" ∨ a = "constantJob" ∨ a = "constantStage" then 1 else 0)
    else 0

theorem stock_prop : Holds stock 1 (.sort .zero) := .sort ⟨by decide, by decide⟩ (by decide +kernel) (.zero (by decide))
theorem stock_type : Holds stock 2 (.sort (.succ .zero)) :=
  .sort ⟨by decide, by decide⟩ (by decide +kernel) (.succ (by decide) (.zero (by decide)))
theorem stock_name : Holds stock 3 (.const 5 []) := 
  .const ⟨by decide, by decide⟩ (by decide +kernel) (by decide) .nil

theorem stock_core : Core stock where
  levels := {
    count := by decide
    fresh := fun i h => by
      have h : (3 : Int) ≤ i := h
      simp [stock, show i ≠ 1 by omega, show i ≠ 2 by omega]
    den := fun i h => by
      by_cases e : i = 1
      · subst e; exact ⟨.zero, .zero (by decide), fun _ => trivial⟩
      by_cases e' : i = 2
      · subst e'; exact ⟨.succ .zero, .succ (by decide) (.zero (by decide)), fun _ => trivial⟩
      · simp [stock, e, e'] at h
    opened := fun i => by simp [stock]
    zero := by decide
    null := by decide
    plain := fun i _ => by simp [stock] }
  nodeCount := by decide
  pairCount := by decide
  facts := fun i ⟨a, b⟩ => by
    have b : i < 4 := b
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · exact ⟨_, stock_prop, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, stock_type, by decide, by decide, by decide, by decide, fun _ => trivial, by decide, by simp [Term.Scoped], by decide, by decide⟩
    · exact ⟨_, stock_name, by decide, by decide, by decide, by decide, fun _ => by simp [Term.Plain], by decide, by simp [Term.Scoped], by decide, by decide⟩
  clean := fun i _ => by simp [stock]
  pairHead := fun h => .inl (by simp [stock])
  pairNext := fun h _ => .inl (by simp [stock])

theorem stock_visible {c} (v : Visible stock c) : c = 5 := by
  refine Classical.byContradiction fun n => v.1 ?_
  simp [stock, n]

theorem stock_plain (us) : Plain single us stock where
  stated c v := by
    obtain rfl := stock_visible v
    exact ⟨⟨5, _, _, rfl, rfl, ⟨.nil, .nil, stock_type⟩, rfl, .sort _⟩, fun _ => ⟨5, _, _, _, _, rfl, rfl, .inr rfl, ⟨.nil, .nil, stock_prop⟩, rfl, .sort _⟩⟩
  kinds h := by obtain ⟨rfl, _⟩ := single_constant h; exact .inl (.inl (by decide))
  unnamed h := by obtain ⟨rfl, _⟩ := single_constant h; decide
  special k _ v := by have := stock_visible v; simp [stock] at this
  names k m a b h := by simp [stock] at h; subst h; simp at m
  count c h := by
    by_cases e : c = 5
    · subst e; exact absurd h (by decide)
    · simp [stock, e] at h
  bounds c h := by
    by_cases e : c = 5
    · subst e; exact absurd h (by decide)
    · simp [stock, e] at h
  ruled c k h := by have a := h.kind; obtain rfl := stock_visible ⟨h.visible.1, .inl h.visible.2⟩; exact absurd a (by decide)
  singled c h := by
    by_cases e : c = 5
    · subst e; exact absurd h (by decide)
    · simp [stock, e] at h
  active m h := by simp [stock] at h
  checked i h := by simp [stock] at h
  plain i h := by simp [stock] at h
  parents i h := by simp [stock] at h
  family c h := by simp [stock] at h
  cached i h := by simp [stock] at h
  proposition := stock_prop

theorem stock_inv (us) : Inv (plainSetting single us) stock := by
  refine ⟨stock_core, ?_, fun i => by simp [stock], fun c => by simp [stock], ?_, fun i h => by simp [stock] at h, fun a m i h => ?_, stock_plain us, ?_⟩
  · exact ⟨fun h => .inl (by simp [stock]), fun h => .inl (by simp [stock]), fun k _ _ => .inl (by simp [stock]), fun _ k => by simp [stock], by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · simp only [reducedNames, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp [stock] at h
  · refine ⟨by decide, by decide, fun j => ?_, fun j _ _ => ?_, fun j _ _ => ⟨?_, ?_, ?_, fun i q => ?_, fun q => ?_⟩, fun j a b => ?_, fun i j a b => ?_⟩ <;>
      simp [stock] at * <;> omega

/-- The real function `infer` accepts the term that names the constant. -/
theorem stock_runs : ((call Kernel.program 40 "infer" [3, 1] stock).map fun p => p.1) = some 0 := by
  have h : ((callBy Kernel.program 200 40 "infer" [3, 1] stock).map fun p => p.1) = some 0 := by decide +kernel
  simp only [Option.map_eq_some_iff] at h ⊢
  obtain ⟨p, e, q⟩ := h
  exact ⟨p, call_of e, q⟩

/-- One run with a visible definition where all conditions about the state are true: the type that `infer` finds for the constant is correct. -/
theorem stock_sound {us} (inj : Injective single us) (uniq : Unique single us) (cons : Conservative single us) :
    ∃ u T A, call Kernel.program 40 "infer" [3, 1] stock = some (0, u) ∧ Holds u (u.scalar "result") T ∧
      Sees (fun _ => none) 0 T A ∧ Judge single us [] (Form.typed (.const 5 []) A) := by
  have r := stock_runs
  simp only [Option.map_eq_some_iff] at r
  obtain ⟨⟨_, u⟩, e, rfl⟩ := r
  obtain ⟨T, A, h⟩ := plain_infer single_definitional inj uniq cons (single_firing us) (stock_inv us) stock_name rfl (.const 5 _) _ u e
  exact ⟨u, T, A, e, h⟩
end Lanoda.Shell
