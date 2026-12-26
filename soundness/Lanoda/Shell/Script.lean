import Lanoda.Shell.Files
/-! The facts from the loader for all declarations of a file, at the state before the first declaration. The kernel does not write the tables of the loader.
Thus the facts stay true for each later declaration. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {s t : State}

/-- The state `s` with the declaration `k` as the next declaration. -/
def atJob (s : State) (k : Int) : State := { s with scalar := set s.scalar "currentDeclaration" k }

theorem atJob_grow {k} (h : Grow s t) : Grow (atJob s k) t := by
  have o : Outside aloofNames loopCounts s (atJob s k) := ⟨fun _ _ => rfl, fun x q => set_other _ fun e => q (by rw [e]; decide)⟩
  have c : ∀ x, x ≠ "currentDeclaration" → (atJob s k).scalar x = s.scalar x := fun x q => set_other _ q
  have holds : ∀ {i l}, Den (atJob s k) i l → Den s i l := fun d => Den.same (s := atJob s k) (t := s) (fun _ _ => rfl) d
  have nums : Unmoved (atJob s k) s := Unmoved.of rfl rfl rfl rfl rfl (c _ (by decide)).symm (c _ (by decide)).symm
  refine ⟨fun i l d => h.level i l (holds d), by rw [c _ (by decide)]; exact h.nodes, by rw [c _ (by decide)]; exact h.pairs,
    fun a m i l => h.node a m i ⟨l.1, by have := l.2; rwa [c _ (by decide)] at this⟩, fun a m i l => h.pair a m i ⟨l.1, by have := l.2; rwa [c _ (by decide)] at this⟩,
    fun n => ?_⟩
  obtain ⟨n1, w1⟩ := nums.both n
  obtain ⟨n2, w2⟩ := h.numerals n1
  exact ⟨n2, w1.trans w2⟩

theorem Pending.moved {c k tt v x y} (gr : Grow s t) (ar : ∀ a ∈ steadyNames, t.array a = s.array a) (cd : t.scalar "currentDeclaration" = s.scalar "currentDeclaration")
    (p : Pending W s c us k tt v x y) : Pending W t c us k tt v x y := by
  have e0 := ar "declName" (by decide)
  have e1 := ar "declarationKind" (by decide)
  have e2 := ar "constructorList" (by decide)
  have e3 := ar "constantLevels" (by decide)
  have e4 := ar "declarationStart" (by decide)
  have e5 := ar "declarationTypes" (by decide)
  have e6 := ar "inductiveConstructorCount" (by decide)
  have e7 := ar "inductiveParameters" (by decide)
  have e8 := ar "constantType" (by decide)
  have e9 := ar "constantKind" (by decide)
  have e10 := ar "nameKnown" (by decide)
  have e11 := ar "inductiveIndices" (by decide)
  have e12 := ar "knownName" (by decide)
  have e13 := ar "inductiveConstructorStart" (by decide)
  have e14 := ar "constantJob" (by decide)
  have e15 := ar "constantStage" (by decide)
  have e16 := ar "constantValue" (by decide)
  have e17 := ar "declarationRecursors" (by decide)
  have e18 := ar "constructorInductive" (by decide)
  have e19 := ar "nameText" (by decide)
  have e20 := ar "textStart" (by decide)
  have e21 := ar "textLength" (by decide)
  have e22 := ar "recursorRuleStart" (by decide)
  have e23 := ar "recursorRuleCount" (by decide)
  have e24 := ar "ruleValue" (by decide)
  have e25 := ar "constructorIndex" (by decide)
  have e26 := ar "recursorSingleton" (by decide)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ := p
  refine ⟨?_, ?_, p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p12, p13, p14, p15, p16, p17⟩
  · rw [e0, cd]; exact p1
  · rw [e1, cd]; exact p2
  · rw [e14, cd]; exact p4
  · rw [e14, cd]; exact p5
  · rw [e9]; exact p6
  · rw [e12]; exact p7
  · rw [e10]; exact p8
  · rw [e3]; exact p9.grow gr
  · rw [e8]; exact gr.holds p10
  · rw [e16]; exact gr.holds p11

theorem Entry.moved {c ns tt} (gr : Grow s t) (ar : ∀ a ∈ steadyNames, t.array a = s.array a) (h : Entry s "constantType" c ns tt) : Entry t "constantType" c ns tt :=
  h.grow gr (ar _ (by decide)) (ar _ (by decide))

theorem Cohort.moved {c start types pcount number name type starts maker form recursor params shape F M} (gr : Grow s t)
    (ar : ∀ a ∈ steadyNames, t.array a = s.array a) (cd : t.scalar "currentDeclaration" = s.scalar "currentDeclaration")
    (p : Cohort W s c us start types pcount number name type starts maker form recursor params shape F M) :
    Cohort W t c us start types pcount number name type starts maker form recursor params shape F M := by
  have e0 := ar "declName" (by decide)
  have e1 := ar "declarationKind" (by decide)
  have e2 := ar "constructorList" (by decide)
  have e3 := ar "constantLevels" (by decide)
  have e4 := ar "declarationStart" (by decide)
  have e5 := ar "declarationTypes" (by decide)
  have e6 := ar "inductiveConstructorCount" (by decide)
  have e7 := ar "inductiveParameters" (by decide)
  have e8 := ar "constantType" (by decide)
  have e9 := ar "constantKind" (by decide)
  have e10 := ar "nameKnown" (by decide)
  have e11 := ar "inductiveIndices" (by decide)
  have e12 := ar "knownName" (by decide)
  have e13 := ar "inductiveConstructorStart" (by decide)
  have e14 := ar "constantJob" (by decide)
  have e15 := ar "constantStage" (by decide)
  have e16 := ar "constantValue" (by decide)
  have e17 := ar "declarationRecursors" (by decide)
  have e18 := ar "constructorInductive" (by decide)
  have e19 := ar "nameText" (by decide)
  have e20 := ar "textStart" (by decide)
  have e21 := ar "textLength" (by decide)
  have e22 := ar "recursorRuleStart" (by decide)
  have e23 := ar "recursorRuleCount" (by decide)
  have e24 := ar "ruleValue" (by decide)
  have e25 := ar "constructorIndex" (by decide)
  have e26 := ar "recursorSingleton" (by decide)
  obtain ⟨g, b, one, fresh, apart, new, lone, stocked, current, counts, size, recursors, ml, rl, rk, rv, last, flat⟩ := p
  refine ⟨?_, ?_, one, fresh, apart, new, ?_, ?_, ?_, ?_, size, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g1, g2, g3, g4, ⟨l1, l2, l3, l4, l5, l6⟩, g6, g7, g8⟩ := g
    refine ⟨by rw [e0, cd]; exact g1, by rw [e1, cd]; exact g2, by rw [e2]; exact g3, by rw [e3]; exact g4.grow gr,
      ⟨by rw [e4, cd]; exact l1, by rw [e5, cd]; exact l2, l3, l4, by rw [e2, e6]; exact l5, l6⟩, by rw [e2, e7]; exact g6, g7, fun j q => ?_⟩
    obtain ⟨a, x, h, r⟩ := g8 j q
    exact ⟨by rw [e2]; exact a, x, by rw [e8]; exact gr.holds h, r⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
    refine ⟨by rw [e9, e10, e6, e11, e12]; exact b1, fun j q => ?_, b3, by rw [e14, e15, cd]; exact b4, ?_, fun j i hj hi => ?_⟩
    · obtain ⟨m1, m2, m3, m4⟩ := b2 j q
      exact ⟨by rw [e13]; exact m1, by rw [e6]; exact m2, m3, m4⟩
    · unfold Valueless; rw [e14, e9, cd]; exact b5
    · obtain ⟨a, x, h, r⟩ := b6 j i hj hi
      exact ⟨by rw [e2]; exact a, x, by rw [e8]; exact gr.holds h, r⟩
  · unfold Lone; rw [e9, e14, e7, cd]; exact lone
  · unfold Stocked members; rw [e9, e11, e7, e14, e5, e2, e4]; exact stocked
  · unfold Current; rw [e14, cd]; exact current
  · rw [e6]; exact counts
  · rw [e17, cd]; exact recursors
  · obtain ⟨m1, m2⟩ := ml
    exact ⟨by rw [e9, e10, e18, e12]; exact m1, by rw [e14, e15, cd]; exact m2⟩
  · intro i h
    rw [e17, cd] at h
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := rl i h
    rw [e2]
    exact ⟨x, by rw [e8]; exact gr.holds h1, h2, by rw [e20, e19]; exact h3, by rw [e21, e19]; exact h4, h5⟩
  · obtain ⟨k1, k2, k3, k4, k5⟩ := rk
    refine ⟨by rw [e2]; exact k1, by rw [e9, e14, e10, e12, cd]; exact k2, fun i h => ?_, k4, by rw [e14, e15, cd]; exact k5⟩
    obtain ⟨x, h1, r⟩ := k3 i h
    exact ⟨x, h1.moved gr ar, r⟩
  · obtain ⟨r1, r2, r3⟩ := rv
    refine ⟨by rw [e22]; exact r1, fun i k hi h => ?_, by rw [e9, e25]; exact r3⟩
    rw [e23] at h
    obtain ⟨x, y, h1, r⟩ := r2 i k hi h
    exact ⟨x, y, by rw [e24, e22]; exact gr.holds h1, r⟩
  · rw [e14, e15, cd]; exact last
  · rw [e26]; exact flat

/-- The loader read the first `n` declarations after the state `s`. The facts are about the state `s` only. `U` has the constants before them, and `U'` has all constants. -/
inductive Script (s : State) (U : World) : Nat → World → Prop
  | none : Script s U 0 U
  | define {n U' c us k t v x y} : Script s U n U' → Pending U' (atJob s (s.scalar "currentDeclaration" + n)) c us k t v x y → Script s U (n + 1) (U'.define c us x y)
  | group {n U' c us start types pcount number name type starts maker form recursor params shape F M} : Script s U n U' →
      Cohort U' (atJob s (s.scalar "currentDeclaration" + n)) c us start types pcount number name type starts maker form recursor params shape F M →
      Script s U (n + 1) (U'.group us types number name type maker form recursor params shape)

/-- The job loop goes `n` times from the state `s` to the state `w`, and the kernel accepts each declaration. The counter of the walks has 64 bits, and the two
conditions on it exclude an overflow. -/
inductive Loops (s : State) : Nat → State → Prop
  | none : Loops s 0 s
  | turn {n s' w u u' r k m a b} : Loops s n s' → s'.scalar "walkEpoch" + 2 ^ 32 * s'.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61 →
      call program k "check_declaration" [] s' = some (a, u) → call program m "release" [] u' = some (b, r) → Handover u u' r w →
      w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61 → Loops s (n + 1) w

/-- What the loop keeps for each number of declarations. -/
structure Lasting (s w : State) (n : Nat) : Prop where
  grow : Grow s w
  steady : ∀ a ∈ steadyNames, w.array a = s.array a
  next : w.scalar "currentDeclaration" = s.scalar "currentDeclaration" + n

theorem Lasting.trans {u : State} {n} (h : Lasting s t n) (k : Turned t u) : Lasting s u (n + 1) :=
  ⟨h.grow.trans k.grow, fun a m => (k.steady a m).trans (h.steady a m), by rw [k.next, h.next]; push_cast; omega⟩

theorem Lasting.job {n} (h : Lasting s t n) : t.scalar "currentDeclaration" = (atJob s (s.scalar "currentDeclaration" + n)).scalar "currentDeclaration" := by
  rw [h.next]; simp [atJob]

/-- Soundness for a whole file, with the facts from the loader at the first state only. When the kernel accepts each declaration, a theory of `Assembled` has
all constants of the file. Each type is a type, and each value has its type. -/
theorem script_ready (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) (as : Assembled W) (df : Definitional W) (f : Filed W s) {n U'}
    (p : Script s W n U') : ∀ {w}, Loops s n w →
    ∃ W', W'.constants = U'.constants ∧ Assembled W' ∧ Definitional W' ∧ Filed W' w ∧ Lasting s w n := by
  have reg : ∀ V, Assembled V → Regularity V := fun V as => (theory V as).1.regularity as
  induction p with
  | none =>
    intro w l
    cases l
    exact ⟨W, rfl, as, df, f, .refl s, fun _ _ => rfl, by simp⟩
  | define _ pe ih =>
    intro w l
    cases l with
    | turn l _ e e' h cost =>
      obtain ⟨W', eq, as, df, f, la⟩ := ih l
      have pe := (pe.moved (atJob_grow la.grow) la.steady la.job).env eq.symm
      have r := reg _ as
      obtain ⟨a, d, g⟩ := definitional_turn df (r.injective _) (r.unique _) (r.conservative _) (r.firing _) f pe e e' h cost
      obtain ⟨_, fin⟩ := definitional_check df (r.injective _) (r.unique _) (r.conservative _) (r.firing _) f pe _ _ e
      exact ⟨_, by simp only [World.define, eq], as.define pe.fresh a pe.seesType pe.seesValue, d, g, la.trans (check_turn f.toDrafted e fin e' h)⟩
  | group _ co ih =>
    intro w l
    cases l with
    | turn l room e e' h cost =>
      obtain ⟨W', eq, as, df, f, la⟩ := ih l
      have co := (co.moved (atJob_grow la.grow) la.steady la.job).env eq.symm
      obtain ⟨cs, _, as', df', _, f'⟩ := group_turn as df reg (fun V a => ⟨(theory V a).1.separate _, (theory V a).2 _⟩) f co room e e' h cost
      obtain ⟨fin, _⟩ := group_makers as df reg f co room _ _ e
      refine ⟨_, ?_, as', df', f', la.trans (check_turn f.toDrafted e fin e' h)⟩
      rw [computes_constants]
      exact declares_env (declares_env (families_env eq _) _) _

/-- The same result for a file from its first declaration. -/
theorem script_sound (theory : ∀ V, Assembled V → Basis V ∧ ∀ us, Present V us) (f : Filed bare s) {n U w} (p : Script s bare n U) (l : Loops s n w) :
    ∃ W, W.constants = U.constants ∧ Assembled W ∧ Typed W ∧ Filed W w := by
  obtain ⟨W, a, b, _, c, _⟩ := script_ready theory .bare bare_definitional f p l
  exact ⟨W, a, b, b.typed, c⟩
end Lanoda.Shell
