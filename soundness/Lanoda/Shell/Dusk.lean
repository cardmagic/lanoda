import Lanoda.Shell.Headers
import Lanoda.Shell.Dawn
/-! A state with one inductive family: the constant 5 is a proposition without constructors. All conditions of `families_sound` are true for it. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The state `dawn` with a group in place of the definition. -/
def dusk : State where
  scalar := dawn.scalar
  array a i :=
    if a = "constantKind" then (if i = 5 then 6 else 0)
    else if a = "constantType" then (if i = 5 then 1 else 0)
    else if a = "declarationKind" then (if i = 1 then 6 else 0)
    else if a = "declarationTypes" then (if i = 1 then 1 else 0)
    else if a = "constructorList" then (if i = 0 then 5 else 0)
    else dawn.array a i

theorem dusk_outside : Outside aloofNames loopCounts dawn dusk where
  arrays a q := by
    simp only [aloofNames, loopNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at q
    funext i
    simp [dusk, q]
  scalars _ _ := rfl

theorem dusk_kept : Rested dusk ∧ Grow dawn dusk := dawn_rested.beside dusk_outside

theorem dusk_same {a : String} (h : a ∉ aloofNames) : dusk.array a = dawn.array a := dusk_outside.arrays a h

theorem dusk_kind {c} : dusk.array "constantKind" c = 0 ∨ dusk.array "constantKind" c = 6 := by
  by_cases e : c = 5 <;> simp [dusk, e]

theorem dusk_job {c} (h : dusk.array "constantJob" c ≠ 0) : c = 5 := dawn_job (by rwa [dusk_same (by decide)] at h)

theorem dusk_filed : Filed bare dusk where
  rested := dusk_kept.1
  zeroed i := by rw [dusk_same (by decide)]; exact dawn_filed.zeroed i
  stamps i := by rw [dusk_same (by decide)]; exact dawn_filed.stamps i
  epoch := by decide
  limit := by decide
  cost := by decide
  positive := by decide
  epochs := by decide
  unfolded i := by rw [dusk_same (by decide)]; exact dawn_filed.unfolded i
  idle i := by rw [dusk_same (by decide)]; exact dawn_filed.idle i
  stage c h := by obtain rfl := dusk_job h; decide
  typed c := by
    refine ⟨⟨[], ?_⟩, ?_⟩
    · have : dusk.array "constantLevels" c = 0 := by simp [dusk, dawn]
      rw [this]; exact .nil
    · by_cases e : c = 5
      · subst e; exact .inr ⟨_, dusk_kept.2.holds dawn_prop⟩
      · exact .inl (by simp [dusk, e])
  listed k := by rw [dusk_same (by decide)]; exact dawn_filed.listed k
  stated c h := by obtain rfl := dusk_job h.1; exact absurd h.2 (by decide)
  kinds h := by simp [bare] at h
  unnamed h := by simp [bare] at h
  special k _ h := by have := dusk_job h.1; simp [dusk, dawn] at this
  names k m a b h := by simp [dusk, dawn] at h; subst h; simp at m
  count c h := by have := @dusk_kind c; omega
  bounds c h := by have := @dusk_kind c; omega
  family c h := by simp [dusk, dawn] at h
  ruled c k h := by have := h.kind; have := @dusk_kind c; omega
  singled c h := by have := @dusk_kind c; omega
  cached i h := by simp [dusk, dawn] at h
  proposition := dusk_kept.2.holds dawn_prop
  one := dusk_kept.2.level _ _ (.succ (by decide) (.zero (by decide)))

theorem dusk_grouped : Grouped dusk 5 [] 0 1 0 (fun _ => 0) (fun _ => 5) (fun _ => .sort .zero) where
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
    exact ⟨by decide, _, dusk_kept.2.holds dawn_prop, rfl, .sort _⟩

/-- The theorem about the families applies to this state. -/
theorem dusk_families (r : Regularity bare) {n} : Runs program n "check_declaration" [] dusk fun _ _ =>
    Founded (bare.declare 5 [] (.sort .zero)) ∧ Smaller bare (bare.declare 5 [] (.sort .zero)) :=
  families_sound bare_definitional (r.injective _) (r.unique _) (r.conservative _) (r.firing _) dusk_filed dusk_grouped (by decide)
    (fun i j a b => by omega) fun j q => rfl

theorem dusk_loaded : GroupLoaded dusk 1 (fun _ => 0) (fun _ => 5) (fun _ => 0) (fun _ _ => 0) (fun _ _ => .sort .zero) where
  family j q := ⟨by decide, by decide, .inl (by decide), by decide, fun k _ => by rw [show dusk.array "knownName" k = 0 by simp [dusk, dawn]]; decide⟩
  makers j q := ⟨by decide, by decide, by decide, by decide⟩
  total := by decide
  first c h _ := ⟨0, by omega, dusk_job (by rw [h]; decide)⟩
  valueless c _ := by have := @dusk_kind c; omega
  types j i _ h := absurd h (by omega)

/-- The theorem about the constructors applies to this state. The family has no constructor. -/
theorem dusk_makers (reg : ∀ V, Assembled V → Regularity V) {n} : Runs program n "check_declaration" [] dusk fun _ _ =>
    Assembled (bare.declare 5 [] (.sort .zero)) :=
  (makers_sound .bare bare_definitional reg dusk_filed dusk_grouped dusk_loaded (by decide) (fun i j a b => by omega) (fun j q => rfl) (by decide)
    fun j i _ h => absurd h (by omega)).mono fun _ _ h => h.1
end Lanoda.Shell
