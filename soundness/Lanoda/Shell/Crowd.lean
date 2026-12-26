import Lanoda.Shell.Keep
/-! The table of families never becomes smaller while the kernel checks a group. -/
namespace Lanoda.Shell
open Kernel

/-- The functions that `check_inductive` can call. -/
def groupNamesOf : List String := "note_node" :: checkNames.filter fun g => !["check_inductive", "check_group", "check_declaration"].contains g

/-- The table has more than `K` families. -/
def Crowded (K : Int) (s : State) : Prop := K < s.scalar "familyCount" ∧ s.scalar "familyCount" ≤ 2 ^ 40

theorem crowded_local {K} : Local [] ["familyCount"] (Crowded K) := by
  intro s u _ c h
  unfold Crowded at h ⊢
  rw [c _ (by simp)]
  exact h

theorem crowded_sparing : sparing program groupNamesOf ["register_group"] [] ["familyCount"] = true := by decide +kernel

theorem Crowded.moved {K} {s u : State} (h : Crowded K s) (e : u.scalar "familyCount" = s.scalar "familyCount") : Crowded K u := by
  unfold Crowded at h ⊢
  rw [e]
  exact h

theorem proper_none {g vs} (h : ∀ k, program.function g = some k → "tag" ∉ k.params) : Proper program g vs := fun k f e q => by
  have := enter_absent q (h k e)
  simp [Tagged, this]

theorem register_keeps {K n vs s} (ih : ∀ m ≤ n, Keeps program groupNamesOf (Crowded K) m) (h : Crowded K s) : Runs program (n + 1) "register_group" vs s fun _ u => Crowded K u := by
  refine runs_enter (k := f_register_group) rfl fun f _ => ?_
  simp [f_register_group, -wp_loop]
  intros
  refine wp_loop (fun _ x => Crowded K x) h fun m g x hm hx => ?_
  simp [-wp_loop]
  intro v _
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intro _ _ v _
    refine wp_loop (fun _ x => Crowded K x) (hx.moved (by simp)) fun m' g x hm' hx => ?_
    simp
    intros
    refine ⟨fun _ => hx.moved (by simp), fun _ => ?_⟩
    intros
    refine (ih m' (by omega) "make_node" (by decide +kernel) _ x (fun k f e q => ?_) hx).mono fun _ y hy => ?_
    · cases e
      simp [enter, f_make_node] at q
      subst q
      simp [Tagged]
    intros
    refine (ih m' (by omega) "apply_stack" (by decide +kernel) _ y (proper_none fun k e => by cases e; decide) hy).mono fun _ z hz => ?_
    have cap : (program.width "familyName").capacity ≤ 2 ^ 40 := by decide
    have last : ∀ v, z.scalar "familyCount" < (program.width "familyName").capacity → 0 ≤ z.scalar "familyCount" → binary "+" (z.scalar "familyCount") 1 = some v →
        K < v ∧ v ≤ 2 ^ 40 := by
      intro v lt nn e
      have := hz.1
      simp only [binary, Option.some.injEq] at e
      rw [wrap_small (by omega) (by omega)] at e
      omega
    intro v _
    constructor
    all_goals
      intro _ a _ _ _ _ b _ _ v e _ _
      simpa [Crowded] using last v b a e
  · intros
    exact hx.moved (by simp)

theorem crowded_keep {K} : ∀ n, Keeps program groupNamesOf (Crowded K) n :=
  runs_keeps crowded_local crowded_sparing fun g hg n ih vs s _ i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact register_keeps ih i

/-- The statement does not write the local values `ys`, and it always continues with the next statement. -/
def Stmt.quiet (ys : List String) : Stmt → Bool
  | .seq a b => a.quiet ys && b.quiet ys
  | .setLoc x _ => !ys.contains x
  | .ite _ a b => a.quiet ys && b.quiet ys
  | .loop _ a b => a.quiet ys && b.quiet ys
  | .brk | .cont | .ret _ => false
  | _ => true

theorem exec_quiet {P : Program} {ys : List String} (n : Nat) (c : Stmt) {f s r f' s'} (q : c.quiet ys = true) (e : exec P n c f s = some (r, f', s')) :
    r = .next ∧ ∀ y ∈ ys, f' y = f y := by
  match n, c with
  | 0, .loop t a b => simp [exec] at e
  | n + 1, .loop t a b =>
    simp [Stmt.quiet] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    simp only at e
    split at e
    · rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r1, f1, u1⟩, e2, e⟩ := e
      obtain ⟨rfl, o1⟩ := exec_quiet (n + 1) a q.1 e2
      simp only at e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r2, f2, u2⟩, e3, e⟩ := e
      obtain ⟨rfl, o2⟩ := exec_quiet (n + 1) b q.2 e3
      obtain ⟨o, o3⟩ := exec_quiet n (.loop t a b) (by simpa [Stmt.quiet] using q) e
      exact ⟨o, fun y m => (o3 y m).trans ((o2 y m).trans (o1 y m))⟩
    · cases e; exact ⟨rfl, fun _ _ => rfl⟩
  | n, .seq a b =>
    simp [Stmt.quiet] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r1, f1, u1⟩, e1, e⟩ := e
    obtain ⟨rfl, o1⟩ := exec_quiet n a q.1 e1
    obtain ⟨o, o2⟩ := exec_quiet n b q.2 e
    exact ⟨o, fun y m => (o2 y m).trans (o1 y m)⟩
  | n, .ite t a b =>
    simp [Stmt.quiet] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    simp only at e
    split at e
    · exact exec_quiet n a q.1 e
    · exact exec_quiet n b q.2 e
  | n, .run t =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    cases e; exact ⟨rfl, fun _ _ => rfl⟩
  | n, .setGlob x e' =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, _, e⟩ := e
    cases e; exact ⟨rfl, fun _ _ => rfl⟩
  | n, .store a j e' =>
    simp only [exec, Option.bind_eq_some_iff, Program.storeAt] at e
    obtain ⟨j, _, v, _, u, e1, e⟩ := e
    split at e1
    · cases e1; cases e; exact ⟨rfl, fun _ _ => rfl⟩
    · cases e1
  | n, .clear a => rw [exec] at e; cases e; exact ⟨rfl, fun _ _ => rfl⟩
  | n, .setLoc x e' =>
    simp [Stmt.quiet] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, ev, e⟩ := e
    cases e
    exact ⟨rfl, fun y m => set_other _ (by rintro rfl; exact q m)⟩
  | n, .skip => rw [exec] at e; cases e; exact ⟨rfl, fun _ _ => rfl⟩
  | n, .brk | n, .cont | n, .ret _ => simp [Stmt.quiet] at q
  | n, .reject | n, .host _ => rw [exec] at e; cases e
termination_by (n, sizeOf c)

/-- A statement that starts with a crowded table ends with one. -/
theorem wp_crowded {K n c f s} (ys : List String) (h : Crowded K s) (q : c.spares program groupNamesOf "" [] ["familyCount"] = true) (y : c.quiet ys = true)
    (t : f "" = 0) : Wp program n c f s fun r g x => r = .next ∧ (∀ y ∈ ys, g y = f y) ∧ Crowded K x := by
  intro r g x e
  obtain ⟨a, b⟩ := exec_quiet n c y e
  exact ⟨a, b, (exec_keeps crowded_local n (fun m _ => crowded_keep m) c q (by simp [Tagged, t]) h e).1⟩

/-- `wp_loop` with an escape: when `E` holds, another proof finishes the loop. -/
theorem wp_loop_or {P : Program} {n t body step f s Q} (I E : Frame → State → Prop) (h0 : I f s) (esc : ∀ m f s, E f s → Wp P m (.loop t body step) f s Q)
    (h : ∀ m f s, m ≤ n → I f s → E f s ∨ Tests P m t f s fun c s' =>
      (c = false → Q .next f s') ∧
      (c = true → Wp P m body f s' fun r f' s'' => match r with
        | .brk => Q .next f' s''
        | .ret v => Q (.ret v) f' s''
        | _ => Wp P m step f' s'' fun r f' s'' =>
            (r = .next → I f' s'') ∧ (r ≠ .next → Q r f' s''))) :
    Wp P n (.loop t body step) f s Q := by
  induction n generalizing f s with
  | zero => intro r f' s' e; simp [exec] at e
  | succ n ih =>
    rcases h (n + 1) f s (Nat.le_refl _) h0 with e0 | h1
    · exact esc _ f s e0
    intro r f' s' e
    rw [exec] at e
    obtain ⟨⟨c, s1⟩, hc, e⟩ := Option.bind_eq_some_iff.1 e
    have hh := h1 c s1 hc
    cases c with
    | false => simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hh.1 rfl
    | true =>
      simp only [ite_true] at e
      obtain ⟨⟨r2, f2, s2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
      have hb := hh.2 rfl _ _ _ h2
      have go : ∀ r3 f3 s3, exec P (n + 1) step f2 s2 = some (r3, f3, s3) →
          ((r3 = .next → I f3 s3) ∧ (r3 ≠ .next → Q r3 f3 s3)) →
          (match (r3, f3, s3) with
            | (.next, f'', s'') => exec P n (.loop t body step) f'' s''
            | r => some r) = some (r, f', s') → Q r f' s' := by
        intro r3 f3 s3 _ hq e
        cases r3 with
        | next => exact ih (hq.1 rfl) (fun m f s hm => h m f s (Nat.le_succ_of_le hm)) _ _ _ e
        | _ => simp only [Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hq.2 (by simp)
      cases r2 with
      | brk => simp only [Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hb
      | ret v => simp only [Option.some.injEq, Prod.mk.injEq] at e
                 obtain ⟨rfl, rfl, rfl⟩ := e; exact hb
      | next =>
        obtain ⟨⟨r3, f3, s3⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
        exact go _ _ _ h3 (hb _ _ _ h3) e
      | cont =>
        obtain ⟨⟨r3, f3, s3⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
        exact go _ _ _ h3 (hb _ _ _ h3) e
end Lanoda.Shell
