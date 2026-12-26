import Lanoda.Shell.Cases
/-! A whole file of definitions, theorems, and opaque values. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form

/-- The job loop goes from the state `s` to the state `w`, and each declaration passes. The theory gets each checked declaration. Each step has the
facts from the loader (`Pending`), two real calls, and the assignments between them (`Handover`). -/
inductive Passes : World → State → World → State → Prop
  | none {W s} : Passes W s W s
  | turn {W s W' s' w u u' r us c k t v x y n m a b} : Passes W s W' s' → Pending W' s' c us k t v x y →
      call program n "check_declaration" [] s' = some (a, u) → call program m "release" [] u' = some (b, r) → Handover u u' r w →
      w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61 → Passes W s (W'.define c us x y) w

/-- Each constant of the theory has a value of its type, and its type is a type. -/
def WellTyped (W : World) : Prop := ∀ {c q}, W.constants c = some q → ∃ v, q.value = some v ∧ Judge W q.params [] (typed v q.type) ∧
  ∃ l, Judge W q.params [] (typed q.type (.sort l))

/-- The theories that accepted declarations build: each step adds a definition with its unfolding rule, or a constant with a type and no value, or the rules of
new recursors (`Eliminators`).
Other theories can have more rules. Two rules for one constant can make two different function types equal, so `Regularity` is false for some
theories in `Definitional`. -/
inductive Assembled : World → Prop
  | bare : Assembled bare
  | define {W us c k x y t v} : Assembled W → W.constants c = none → Accepted W us k x y → Sees (fun _ => none) 0 t x → Sees (fun _ => none) 0 v y →
      Assembled (W.define c us x y)
  | declare {W us c x l t} : Assembled W → W.constants c = none → Judge W us [] (typed x (.sort l)) → Sees (fun _ => none) 0 t x →
      Assembled (W.declare c us x)
  | recur {V cs} : Assembled V → Eliminators V cs → Assembled (V.computes (cs.map Case.rule))

/-- The properties of the type theory that stay as assumptions. They are not about the kernel. -/
structure Regularity (W : World) : Prop where
  injective : ∀ us, Injective W us
  unique : ∀ us, Unique W us
  conservative : ∀ us, Conservative W us
  firing : ∀ us, Firing W us

theorem WellTyped.define {W : World} {us c k x y} (h : WellTyped W) (fresh : W.constants c = none) (a : Accepted W us k x y) : WellTyped (W.define c us x y) := by
  intro d q e
  simp only [World.define, Env.add] at e
  split at e
  · cases e
    obtain ⟨_, ⟨l, t, _⟩, v⟩ := a
    exact ⟨y, rfl, Judge.define fresh v, l, Judge.define fresh t⟩
  · obtain ⟨v, e1, e2, l, e3⟩ := h e
    exact ⟨v, e1, Judge.define fresh e2, l, Judge.define fresh e3⟩

/-- Soundness for a whole definitional file. When the kernel accepts each declaration, the theory that has all of them is correct: each value has its
type. The assumptions are the state before the first declaration, the facts from the loader, and `Regularity` for the theories in `Assembled`. -/
theorem file_sound (reg : ∀ W, Assembled W → Regularity W) {W W' s w} (p : Passes W s W' w) (as : Assembled W) (df : Definitional W) (co : WellTyped W) (f : Filed W s) :
    Assembled W' ∧ Definitional W' ∧ WellTyped W' ∧ Filed W' w := by
  induction p with
  | none => exact ⟨as, df, co, f⟩
  | turn _ pe e e' h cost ih =>
    obtain ⟨as, df, co, f⟩ := ih
    have r := reg _ as
    obtain ⟨a, d, g⟩ := definitional_turn df (r.injective _) (r.unique _) (r.conservative _) (r.firing _) f pe e e' h cost
    exact ⟨as.define pe.fresh a pe.seesType pe.seesValue, d, co.define pe.fresh a, g⟩

/-- The same result for a file from its first declaration. -/
theorem whole_file_sound (reg : ∀ W, Assembled W → Regularity W) {W s w} (f : Filed bare s) (p : Passes bare s W w) : WellTyped W :=
  (file_sound reg p .bare bare_definitional (fun h => by simp [bare] at h) f).2.2.1
end Lanoda.Shell
