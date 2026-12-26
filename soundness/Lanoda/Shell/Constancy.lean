import Lanoda.Shell.Keep
/-! What the work on a declaration does not change: the tables of constants, and the marks of later declarations. -/
namespace Lanoda.Shell
open Kernel

/-- The tables that only the loader writes. -/
def steadyNames : List String := ["constantKind", "constantJob", "nameKnown", "constantLevels", "constantType", "recursorParameters",
  "recursorMotives", "recursorMinors", "recursorIndices", "constantStage", "constructorParameters", "constantValue", "knownName", "declName",
  "declarationKind", "inductiveConstructorCount", "inductiveIndices", "constructorInductive", "inductiveRecursive",
  "constructorIndex", "recursorRuleCount", "recursorRuleStart", "ruleConstructor", "ruleFields", "ruleValue", "recursorSingleton", "constructorList",
  "inductiveParameters", "inductiveConstructorStart", "declarationStart", "declarationTypes", "declarationRecursors", "nameText", "textStart", "textLength"]
def steadyCounts : List String := ["currentDeclaration", "fuelLimit", "propositionSort", "oneLevel"]

/-- The state `s` has the constant tables of `p`. -/
structure Steady (p s : State) : Prop where
  arrays : ∀ a ∈ steadyNames, s.array a = p.array a
  scalars : ∀ x ∈ steadyCounts, s.scalar x = p.scalar x

theorem steady_keep {p} : ∀ n, Keeps program ("note_node" :: checkNames) (Steady p) n :=
  runs_keeps (as := steadyNames) (cs := steadyCounts) (sp := [])
    (fun _ _ ha hs h => ⟨fun a m => (ha a m).trans (h.arrays a m), fun x m => (hs x m).trans (h.scalars x m)⟩) (by decide +kernel)
    fun _ hg => by simp at hg

theorem wp_keeps {n c f s} {as cs gs : List String} {I : State → Prop} {t0} {P : Program} (loc : Local as cs I) (h : ∀ m ≤ n, Keeps P gs I m)
    (q : c.spares P gs t0 as cs = true) (tf : Tagged t0 f) (i : I s) : Wp P n c f s fun _ f' u => I u ∧ Tagged t0 f' :=
  fun _ _ _ e => exec_keeps loc n h c q tf i e

/-- The rest of a body keeps `I`, when the first statement keeps it. -/
theorem wp_two {n a b f s Q} {as cs gs : List String} {I : State → Prop} {t0} {P : Program} (loc : Local as cs I) (h : ∀ m ≤ n, Keeps P gs I m)
    (q : b.spares P gs t0 as cs = true) (out : ∀ r f u, I u → Q r f u) (k : Wp P n a f s fun _ f' u => I u ∧ Tagged t0 f') : Wp P n (.seq a b) f s Q := by
  rw [wp_seq]
  exact k.mono fun r f' u o => ⟨fun _ => (wp_keeps loc h q o.2 o.1).mono fun r f u p => out r f u p.1, fun _ => out _ _ _ o.1⟩

/-- No unfold cache entry has the mark of a later declaration. -/
def UnfoldMarks (s : State) : Prop := s.scalar "failureEpoch" ≤ s.scalar "currentDeclaration" ∧ ∀ i, s.array "unfoldStamp" i ≤ s.scalar "currentDeclaration"

theorem unfolds_local : Local ["unfoldStamp"] ["failureEpoch", "currentDeclaration"] UnfoldMarks := by
  intro s u ha hs h
  have e1 := hs "failureEpoch" (by decide)
  have e2 := hs "currentDeclaration" (by decide)
  exact ⟨by rw [e1, e2]; exact h.1, fun i => by rw [ha _ (by decide), e2]; exact h.2 i⟩

macro "skip_unfolds " h:ident : tactic => `(tactic|
  refine wp_first (t0 := "tag") unfolds_local $h (by decide +kernel) (by assumption) (by assumption) (fun _ _ _ _ => ?_)
    (fun r _ _ _ c => by cases r <;> first | exact c | trivial))

theorem unfolds_keep : ∀ n, Keeps program ("note_node" :: checkNames) UnfoldMarks n := by
  refine runs_keeps (sp := ["constant_value", "check_declaration"]) unfolds_local (by decide +kernel) fun g hg n ih vs s pr i => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · refine runs_enter (k := f_constant_value) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_constant_value
    iterate 4 skip_unfolds ih
    rename_i u _ c
    simp
    intros
    refine ⟨by simpa using c.1, fun j => ?_⟩
    simp only [setAt]
    have a := c.1
    have b := c.2 j
    simp [setAt]
    split <;> assumption
  · refine runs_enter (k := f_check_declaration) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_check_declaration
    iterate 2 skip_unfolds ih
    rename_i g u tg c
    refine wp_two (t0 := "tag") unfolds_local ih (by decide +kernel) (fun r _ _ c => by cases r <;> first | exact c | trivial) ?_
    simp
    exact ⟨⟨by simp, fun j => by simpa using c.2 j⟩, tg⟩

/-- No universe parameter has the mark of a later declaration. -/
def Actives (s : State) : Prop := ∀ m, s.array "activeLevel" m ≤ s.scalar "currentDeclaration"

theorem actives_local : Local ["activeLevel"] ["currentDeclaration"] Actives := by
  intro s u ha hs h i
  rw [ha _ (by decide), hs "currentDeclaration" (by decide)]; exact h i

theorem Actives.mark {s : State} (h : Actives s) (j : Int) :
    Actives { s with array := set s.array "activeLevel" (setAt (s.array "activeLevel") j (s.scalar "currentDeclaration")) } := by
  intro i
  simp [setAt]
  split
  · exact Int.le_refl _
  · exact h i

macro "skip_actives " h:ident : tactic => `(tactic|
  refine wp_first (t0 := "tag") actives_local $h (by decide +kernel) (by assumption) (by assumption) (fun _ _ _ _ => ?_)
    (fun r _ _ _ c => by cases r <;> first | exact c | trivial))

theorem actives_keep : ∀ n, Keeps program ("note_node" :: checkNames) Actives n := by
  refine runs_keeps (sp := ["activate_levels", "check_recursors"]) actives_local (by decide +kernel) fun g hg n ih vs s pr i => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · refine runs_enter (k := f_activate_levels) rfl fun f _ => ?_
    simp [f_activate_levels, binary, truth]
    refine wp_loop (fun _ u => Actives u) i ?_
    rintro m g u _ c
    simp [binary, truth]
    refine ⟨fun _ => c, fun _ => ?_⟩
    intros
    exact c.mark _
  · refine runs_enter (k := f_check_recursors) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_check_recursors
    iterate 9 skip_actives ih
    rename_i g u tg c
    refine wp_two (t0 := "tag") actives_local ih (by decide +kernel) (fun r _ _ c => by cases r <;> first | exact c | trivial) ?_
    simp only [wp_ite, tests_arith]
    intro v _
    refine ⟨fun _ => ?_, fun _ => wp_keeps actives_local ih (by decide +kernel) tg c⟩
    simp [binary, truth]
    intros
    have pm : ∀ vs, vs.head? = some 5 → Proper program "make_level" vs := by
      intro vs hv k f hk hf
      cases hk
      match vs, hv with
      | [_, x, y], hv => cases hv; simp [f_make_level, enter] at hf; subst hf; simp [Tagged, set]
      | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ => simp [f_make_level, enter] at hf
    refine Runs.mono (ih n (Nat.le_refl _) "make_level" (by decide) _ _ (pm _ rfl) (c.mark _)) fun r u o => ?_
    exact ⟨actives_local u _ (fun _ _ => rfl) (fun x m => set_other _ (by rintro rfl; revert m; decide)) o, tg⟩
end Lanoda.Shell
