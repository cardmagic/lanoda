import Lanoda.Shell.Grouping
/-! A whole file of definitions, theorems, opaque values, and groups of simple inductive types. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W U : World} {us : List Nat} {s : State}

/-- Each type of the theory is a type, and each value has its type. -/
def Typed (W : World) : Prop := ∀ {c q}, W.constants c = some q → (∃ l, Judge W q.params [] (typed q.type (.sort l))) ∧
  ∀ v, q.value = some v → Judge W q.params [] (typed v q.type)

theorem Assembled.typed (h : Assembled W) : Typed W := by
  induction h with
  | bare => intro c q e; simp [Shell.bare] at e
  | define _ fresh a _ _ ih =>
    intro d q e
    simp only [World.define, Env.add] at e
    split at e
    · cases e
      obtain ⟨_, ⟨l, t, _⟩, v⟩ := a
      exact ⟨⟨l, Judge.define fresh t⟩, fun _ q => by cases q; exact Judge.define fresh v⟩
    · obtain ⟨⟨l, t⟩, v⟩ := ih e
      exact ⟨⟨l, Judge.define fresh t⟩, fun x q => Judge.define fresh (v x q)⟩
  | declare _ fresh j _ ih =>
    intro d q e
    simp only [World.declare, Env.add] at e
    split at e
    · cases e
      exact ⟨⟨_, Judge.larger (smaller_declare fresh) j⟩, fun _ q => by cases q⟩
    · obtain ⟨⟨l, t⟩, v⟩ := ih e
      exact ⟨⟨l, Judge.larger (smaller_declare fresh) t⟩, fun x q => Judge.larger (smaller_declare fresh) (v x q)⟩
  | recur _ _ ih =>
    intro d q e
    rw [computes_constants] at e
    obtain ⟨⟨l, t⟩, v⟩ := ih e
    exact ⟨⟨l, Judge.larger smaller_computes t⟩, fun x q => Judge.larger smaller_computes (v x q)⟩

theorem families_env {name type} (h : U.constants = W.constants) : ∀ k, (U.families us name type k).constants = (W.families us name type k).constants
  | 0 => h
  | k + 1 => by simp only [World.families, World.declare, families_env h k]

theorem declares_env (h : U.constants = W.constants) : ∀ l : List (Nat × Expr), (U.declares us l).constants = (W.declares us l).constants
  | [] => h
  | a :: l => by simp only [World.declares, World.declare, declares_env h l]

theorem Pending.env {c k t v x y} (h : U.constants = W.constants) (p : Pending U s c us k t v x y) : Pending W s c us k t v x y :=
  { p with fresh := by rw [← h]; exact p.fresh }

theorem Cohort.env {c start types pcount number name type starts maker form recursor params shape F M} (h : U.constants = W.constants)
    (p : Cohort U s c us start types pcount number name type starts maker form recursor params shape F M) :
    Cohort W s c us start types pcount number name type starts maker form recursor params shape F M :=
  { p with fresh := by rw [← h]; exact p.fresh, new := by rw [← families_env h]; exact p.new }

/-- The job loop goes from the state `s` to the state `w`, and each declaration passes. `U` has the constants that the loader read. It has no rules for the
recursors, because the loader does not know the rules of the theory. Each step has the facts from the loader, two real calls, and the assignments between them. -/
inductive Proceeds : World → State → World → State → Prop
  | none {U : World} {s : State} : Proceeds U s U s
  | define {U : World} {s : State} {us : List Nat} {U' s' w u u' r c k t v x y n m a b} : Proceeds U s U' s' → Pending U' s' c us k t v x y →
      call program n "check_declaration" [] s' = some (a, u) → call program m "release" [] u' = some (b, r) → Handover u u' r w →
      w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61 → Proceeds U s (U'.define c us x y) w
  | group {U : World} {s : State} {us : List Nat} {U' s' w u u' r c start types pcount number name type starts maker form recursor params shape F M n m a b} : Proceeds U s U' s' →
      Cohort U' s' c us start types pcount number name type starts maker form recursor params shape F M →
      s'.scalar "walkEpoch" + 2 ^ 32 * s'.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61 →
      call program n "check_declaration" [] s' = some (a, u) → call program m "release" [] u' = some (b, r) → Handover u u' r w →
      w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61 → Proceeds U s (U'.group us types number name type maker form recursor params shape) w

/-- When the kernel accepts each declaration, the constants of the file are the constants of a theory of `Assembled`, and the state is ready for more. -/
theorem files_ready (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) {U U' s w} (p : Proceeds U s U' w) :
    ∀ W, W.constants = U.constants → Assembled W → Definitional W → Filed W s →
      ∃ W', W'.constants = U'.constants ∧ Assembled W' ∧ Definitional W' ∧ Smaller W W' ∧ Filed W' w := by
  have reg : ∀ V, Assembled V → Regularity V := fun V as => (theory V as).1.regularity as
  induction p with
  | none => exact fun W h as df f => ⟨W, h, as, df, .refl W, f⟩
  | define _ pe e e' h cost ih =>
    intro W hW as df f
    obtain ⟨W', eq, as, df, big, f⟩ := ih W hW as df f
    have pe := pe.env eq.symm
    have r := reg _ as
    obtain ⟨a, d, g⟩ := definitional_turn df (r.injective _) (r.unique _) (r.conservative _) (r.firing _) f pe e e' h cost
    refine ⟨_, by simp only [World.define, eq], as.define pe.fresh a pe.seesType pe.seesValue, d, big.trans ⟨fun {d q} g => ?_, .inl, id⟩, g⟩
    have ne : d ≠ _ := fun q => by rw [q, pe.fresh] at g; cases g
    simp only [World.define, Env.add]
    rw [ite_eq_right ne]
    exact g
  | group _ co room e e' h cost ih =>
    intro W hW as df f
    obtain ⟨W', eq, as, df, big, f⟩ := ih W hW as df f
    obtain ⟨cs, _, as', df', big', f'⟩ := group_turn as df reg (fun V a => ⟨(theory V a).1.separate _, (theory V a).2 _⟩) f (co.env eq.symm) room e e' h cost
    refine ⟨_, ?_, as', df', big.trans big', f'⟩
    rw [computes_constants]
    exact declares_env (declares_env (families_env eq _) _) _

/-- Soundness for a file from its first declaration. When the kernel accepts each declaration, a theory has all constants of the file. Accepted definitions,
constants with correct types, and strictly positive recursors build this theory. Each type is a type, and each value has its type. -/
theorem files_sound (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) {U s w} (f : Filed bare s) (p : Proceeds bare s U w) :
    ∃ W, W.constants = U.constants ∧ Assembled W ∧ Typed W ∧ Filed W w := by
  obtain ⟨W, a, b, _, _, d⟩ := files_ready theory p bare rfl .bare bare_definitional f
  exact ⟨W, a, b, b.typed, d⟩
end Lanoda.Shell
