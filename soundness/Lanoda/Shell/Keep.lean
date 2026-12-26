import Lanoda.Shell.Release
/-! An invariant holds after each function that `check_declaration` can call, when it holds after the few
functions that write its arrays. -/
namespace Lanoda.Shell
open Kernel

/-- The value of the expression is a tag, from 0 to 15, when the local value `t` is a tag. -/
def Arith.small (t : String) : Arith → Bool
  | .lit n => decide (0 ≤ n ∧ n < 16)
  | .loc x => x == t
  | .bin op _ (.lit 15) => op == "&"
  | _ => false

/-- Each argument for a parameter with the name `tag` is a tag. -/
def fitting (t : String) : List String → List Arith → Bool
  | p :: ps, a :: as => (p != "tag" || a.small t) && fitting t ps as
  | _, _ => true

def Test.spares (P : Program) (gs : List String) (t0 : String) : Test → Bool
  | .arith _ => true
  | .call g as => gs.contains g && match P.function g with
    | some k => fitting t0 k.params as
    | none => true
  | .not t => t.spares P gs t0
  | .and a b => a.spares P gs t0 && b.spares P gs t0
  | .or a b => a.spares P gs t0 && b.spares P gs t0

/-- The statement calls only `gs`, and it does not write the arrays `as` and the counters `cs`. -/
def Stmt.spares (P : Program) (gs : List String) (t0 : String) (as cs : List String) : Stmt → Bool
  | .seq a b => a.spares P gs t0 as cs && b.spares P gs t0 as cs
  | .setLoc x e => x != t0 || e.small t0
  | .setGlob x _ => !cs.contains x
  | .store a _ _ => !as.contains a
  | .clear a => !as.contains a
  | .run t => t.spares P gs t0
  | .ite t a b => t.spares P gs t0 && a.spares P gs t0 as cs && b.spares P gs t0 as cs
  | .loop t a b => t.spares P gs t0 && a.spares P gs t0 as cs && b.spares P gs t0 as cs
  | _ => true

/-- The condition `I` reads only the arrays `as` and the counters `cs`. -/
def Local (as cs : List String) (I : State → Prop) : Prop :=
  ∀ s u : State, (∀ a ∈ as, u.array a = s.array a) → (∀ x ∈ cs, u.scalar x = s.scalar x) → I s → I u

def Tagged (t : String) (f : Frame) : Prop := 0 ≤ f t ∧ f t < 16

/-- The arguments of a call are correct: an argument with the name `tag` is a tag. -/
def Proper (P : Program) (g : String) (vs : List Int) : Prop :=
  ∀ k f, P.function g = some k → enter k.params vs = some f → Tagged "tag" f

def Keeps (P : Program) (gs : List String) (I : State → Prop) (n : Nat) : Prop :=
  ∀ g ∈ gs, ∀ vs s, Proper P g vs → I s → Runs P n g vs s fun _ u => I u

variable {P : Program} {t0 : String} {gs as cs : List String} {I : State → Prop}

theorem bits_mask (x : Int) : 0 ≤ bits (· &&& ·) x 15 ∧ bits (· &&& ·) x 15 < 16 := by
  have := low_part x (s := 4) (by decide)
  simp at this
  rw [this]; omega

theorem small_value {f : Frame} {s v} (t : Tagged t0 f) : ∀ {e : Arith}, e.small t0 = true → eval P f s e = some v → 0 ≤ v ∧ v < 16
  | .lit n, q, e => by simp [Arith.small] at q; simp [eval] at e; omega
  | .loc x, q, e => by simp [Arith.small] at q; subst q; simp [eval] at e; subst e; exact t
  | .bin op a (.lit 15), q, e => by
    simp [Arith.small] at q; subst q
    have : Ev P (.bin "&" a (.lit 15)) f s fun v => 0 ≤ v ∧ v < 16 := by
      rw [ev_bin (by decide) (by decide)]
      simp only [ev_lit, binary]
      exact fun x _ v h => by cases h; exact bits_mask x
    exact this v e

theorem fitting_enter {f : Frame} {s} (t : Tagged t0 f) : ∀ {ps : List String} {as : List Arith} {vs k}, fitting t0 ps as = true →
    evalAll P f s as = some vs → enter ps vs = some k → Tagged "tag" k
  | [], [], vs, k, _, e, h => by simp [evalAll] at e; subst e; simp [enter] at h; subst h; exact ⟨by decide, by decide⟩
  | [], a :: as, vs, k, _, e, h => by
    simp only [evalAll, Option.bind_eq_some_iff] at e
    obtain ⟨x, _, xs, _, e⟩ := e; cases e; simp [enter] at h
  | p :: ps, [], vs, k, _, e, h => by simp [evalAll] at e; subst e; simp [enter] at h
  | p :: ps, a :: as, vs, k, q, e, h => by
    simp only [evalAll, Option.bind_eq_some_iff] at e
    obtain ⟨x, ex, xs, exs, e⟩ := e; cases e
    simp only [enter, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h; cases h
    simp [fitting] at q
    have := fitting_enter t q.2 exs hg
    by_cases c : p = "tag"
    · subst c
      have := small_value t (by simpa using q.1) ex
      simpa [Tagged] using this
    · simpa [Tagged, set, Ne.symm c] using this

theorem test_keeps {n} (h : Keeps P gs I n) : ∀ (t : Test) {f s b s'}, t.spares P gs t0 = true → Tagged t0 f → I s →
    test P n f s t = some (b, s') → I s'
  | .arith a, f, s, b, s', _, _, i, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, e⟩ := e
    cases e; exact i
  | .call g xs, f, s, b, s', q, tf, i, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨vs, ev, e⟩ := e
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e⟩ := e
    cases e
    simp only [Test.spares, Bool.and_eq_true] at q
    refine h g (by simpa using q.1) vs s (fun k f' hk hf => ?_) i _ _ e1
    have q2 := q.2
    rw [hk] at q2
    exact fitting_enter tf q2 ev hf
  | .not t, f, s, b, s', q, tf, i, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e⟩ := e
    cases e
    exact test_keeps h t (by simpa [Test.spares] using q) tf i e1
  | .and a b, f, s, c, s', q, tf, i, e => by
    simp [Test.spares] at q
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e2⟩ := e
    have o := test_keeps h a q.1 tf i e1
    simp only at e2
    split at e2
    · exact test_keeps h b q.2 tf o e2
    · cases e2; exact o
  | .or a b, f, s, c, s', q, tf, i, e => by
    simp [Test.spares] at q
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e2⟩ := e
    have o := test_keeps h a q.1 tf i e1
    simp only at e2
    split at e2
    · cases e2; exact o
    · exact test_keeps h b q.2 tf o e2

theorem exec_keeps (loc : Local as cs I) (n : Nat) (h : ∀ m ≤ n, Keeps P gs I m) (c : Stmt) {f s r f' s'}
    (q : c.spares P gs t0 as cs = true) (tf : Tagged t0 f) (i : I s) (e : exec P n c f s = some (r, f', s')) : I s' ∧ Tagged t0 f' := by
  match n, c with
  | 0, .loop t a b => simp [exec] at e
  | n + 1, .loop t a b =>
    simp [Stmt.spares] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    have o := test_keeps (h _ (Nat.le_refl _)) t q.1.1 tf i e1
    simp only at e
    split at e
    · rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r1, f1, u1⟩, e2, e⟩ := e
      have o := exec_keeps loc (n + 1) h a q.1.2 tf o e2
      have go : ((exec P (n + 1) b f1 u1).bind fun
          | (.next, f'', s'') => exec P n (.loop t a b) f'' s''
          | r => some r) = some (r, f', s') → I s' ∧ Tagged t0 f' := by
        intro e
        rw [Option.bind_eq_some_iff] at e
        obtain ⟨⟨r2, f2, u2⟩, e3, e⟩ := e
        have o := exec_keeps loc (n + 1) h b q.2 o.2 o.1 e3
        cases r2 with
        | next => exact exec_keeps loc n (fun m hm => h m (by omega)) (.loop t a b) (by simp [Stmt.spares, q]) o.2 o.1 e
        | _ => cases e; exact o
      cases r1 with
      | brk => cases e; exact o
      | ret => cases e; exact o
      | next => exact go e
      | cont => exact go e
    · cases e; exact ⟨o, tf⟩
  | n, .seq a b =>
    simp [Stmt.spares] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r1, f1, u1⟩, e1, e⟩ := e
    have o := exec_keeps loc n h a q.1 tf i e1
    cases r1 with
    | next => exact exec_keeps loc n h b q.2 o.2 o.1 e
    | _ => cases e; exact o
  | n, .ite t a b =>
    simp [Stmt.spares] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    have o := test_keeps (h _ (Nat.le_refl _)) t q.1.1 tf i e1
    simp only at e
    split at e
    · exact exec_keeps loc n h a q.1.2 tf o e
    · exact exec_keeps loc n h b q.2 tf o e
  | n, .run t =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    cases e
    exact ⟨test_keeps (h _ (Nat.le_refl _)) t (by simpa [Stmt.spares] using q) tf i e1, tf⟩
  | n, .setGlob x e' =>
    simp [Stmt.spares] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, _, e⟩ := e
    cases e
    exact ⟨loc s _ (fun _ _ => rfl) (fun y hy => set_other _ (by rintro rfl; exact q hy)) i, tf⟩
  | n, .store a j e' =>
    simp [Stmt.spares] at q
    simp only [exec, Option.bind_eq_some_iff, Program.storeAt] at e
    obtain ⟨j, _, v, _, u, e1, e⟩ := e
    split at e1
    · cases e1; cases e
      exact ⟨loc s _ (fun y hy => set_other _ (by rintro rfl; exact q hy)) (fun _ _ => rfl) i, tf⟩
    · cases e1
  | n, .clear a =>
    simp [Stmt.spares] at q
    rw [exec] at e; cases e
    exact ⟨loc s _ (fun y hy => set_other _ (by rintro rfl; exact q hy)) (fun _ _ => rfl) i, tf⟩
  | n, .setLoc x e' =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, ev, e⟩ := e
    cases e
    refine ⟨i, ?_⟩
    by_cases c : x = t0
    · subst c
      simpa [Tagged] using small_value tf (by simpa [Stmt.spares] using q) ev
    · simpa [Tagged, set, Ne.symm c] using tf
  | n, .skip | n, .brk | n, .cont | n, .ret _ => rw [exec] at e; cases e; exact ⟨i, tf⟩
  | n, .reject | n, .host _ => rw [exec] at e; cases e
termination_by (n, sizeOf c)

/-- A local value that is not a parameter starts with 0. -/
theorem enter_absent {x} : ∀ {ps vs f}, enter ps vs = some f → x ∉ ps → f x = 0
  | [], [], f, h, _ => by simp [enter] at h; subst h; rfl
  | [], _ :: _, f, h, _ | _ :: _, [], f, h, _ => by simp [enter] at h
  | p :: ps, v :: vs, f, h, q => by
    simp only [enter, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h; cases h
    simp only [List.mem_cons, not_or] at q
    rw [set_other _ q.1]; exact enter_absent hg q.2

/-- Each function in `gs` is in `sp`, or it calls only `gs` and does not write `as` and `cs`. -/
def sparing (P : Program) (gs sp as cs : List String) : Bool :=
  gs.all fun g => sp.contains g || match P.function g with
    | some k => k.body.spares P gs "tag" as cs || (!k.params.contains "" && k.body.spares P gs "" as cs)
    | none => true

/-- When each function in `sp` keeps `I`, each function in `gs` keeps `I`. -/
theorem runs_keeps {sp : List String} (loc : Local as cs I) (c : sparing P gs sp as cs = true)
    (h : ∀ g ∈ sp, ∀ n, (∀ m ≤ n, Keeps P gs I m) → ∀ vs s, Proper P g vs → I s → Runs P (n + 1) g vs s fun _ u => I u) :
    ∀ n, Keeps P gs I n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro g hg vs s pr i r s' e
    cases n with
    | zero => simp [call] at e
    | succ n =>
      have ih : ∀ m ≤ n, Keeps P gs I m := fun m hm => ih m (by omega)
      have w := List.all_eq_true.1 c g hg
      simp only [Bool.or_eq_true] at w
      rcases w with w | w
      · exact h g (by simpa using w) n ih vs s pr i r s' e
      rw [call, Option.bind_eq_some_iff] at e
      obtain ⟨k, hk, e⟩ := e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨f, hf, e⟩ := e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r1, f1, u1⟩, e1, e⟩ := e
      rw [hk] at w
      simp only [Bool.or_eq_true, Bool.and_eq_true] at w
      have o : I u1 := w.elim (fun w => (exec_keeps loc n ih k.body w (pr k f hk hf) i e1).1) fun w =>
        (exec_keeps loc n ih k.body w.2 (by
          have := enter_absent (x := "") hf (by simpa using w.1)
          simp [Tagged, this]) i e1).1
      cases r1 <;> cases e <;> exact o

/-- `runs_succ` for each list of arguments of the correct length. -/
theorem runs_enter {n g vs s Q k} (hk : P.function g = some k)
    (h : ∀ f, enter k.params vs = some f → Wp P n k.body f s fun r _ s' => match r with
      | .ret v => Q v s'
      | .next => Q 1 s'
      | _ => True) : Runs P (n + 1) g vs s Q := by
  cases e : enter k.params vs with
  | none => intro r u c; rw [call, hk, Option.bind_some, e] at c; cases c
  | some f => exact runs_succ hk e (h f e)

/-- The first statement of a sequence keeps `I`. -/
theorem wp_first {n a b f s Q} (loc : Local as cs I) (h : ∀ m ≤ n, Keeps P gs I m) (q : a.spares P gs t0 as cs = true)
    (tf : Tagged t0 f) (i : I s) (k : ∀ f u, Tagged t0 f → I u → Wp P n b f u Q)
    (out : ∀ r f u, r ≠ .next → I u → Q r f u) : Wp P n (.seq a b) f s Q := by
  rw [wp_seq]
  intro r f' u e
  have o := exec_keeps loc n h a q tf i e
  exact ⟨fun _ => k f' u o.2 o.1, fun x => out r f' u x o.1⟩

/-- The functions that `check_declaration` can call, without `note_node`, which only `make_node` calls. -/
def checkNames : List String := [
  "abstract", "abstract_walk", "accelerated", "activate_levels", "apply_indices", "apply_stack",
  "apply_type_parameters", "apply_variable", "argument_count", "arrow", "assign_recursor", "binary_natural",
  "bind_telescope", "boolean_result", "bound_statement", "certify_comparison", "certify_operation",
  "certify_predecessor", "certify_recursion", "certify_shift", "certify_theorem", "check_axiom",
  "check_constructor_fields", "check_constructor_header", "check_declaration", "check_family_type",
  "check_group", "check_inductive", "check_quotient", "check_recursor_rules", "check_recursor_type",
  "check_recursors", "check_rule", "check_value", "choice_type", "constant_type", "constant_value",
  "constructor_at", "contract", "decide_equal", "delta_equal", "delta_step", "distribute_level",
  "divide_large", "divide_small", "divide_step", "divisor_statement", "earlier_operation",
  "eliminates_to_sorts", "equal", "equal_applications", "equal_arguments", "equal_binders",
  "equal_level_lists", "equal_levels", "equal_records", "eta_equal", "expect_equal", "expect_forall",
  "expect_index", "expect_level_count", "expect_recursor_name", "expect_type", "extensionality_type",
  "failed_before", "family_of_recursor", "family_prefix", "find_representative", "for_naturals", "hash_work",
  "head_of", "identity_statement", "induction_type", "infer", "infer_apply", "infer_forall", "infer_lambda",
  "infer_let", "infer_projection", "infer_sort", "instantiate", "instantiate_children",
  "instantiate_family_member", "instantiate_level", "instantiate_level_list", "instantiate_telescope",
  "instantiate_universes", "instantiate_walk", "intern_work", "is_constructor_application", "is_natural_zero",
  "is_proposition", "is_true", "known_constant", "known_term", "level_at_most", "level_impredicative",
  "level_maximum", "level_never_zero", "level_successor", "lift_type", "list_open", "load_work", "make_let",
  "make_level", "make_node", "make_pair", "make_projection", "match_family", "natural_add",
  "natural_common_divisor", "natural_compare", "natural_constructor", "natural_divide", "natural_equation",
  "natural_limb", "natural_multiply", "natural_power", "natural_predecessor", "natural_remainder",
  "natural_small_value", "natural_subtract", "natural_value", "occurs", "occurs_walk", "offset_equal",
  "only_parameter", "open_fields", "open_impredicative", "open_indices", "open_nested_indices",
  "open_recursive_field", "operate", "operation_term", "parameter_levels", "peel_parameters", "pin_equality",
  "pin_equivalence", "pin_inductive", "pin_nonempty", "pin_order", "pin_plain_data", "proof_equal", "proven",
  "push", "push_hypothesis", "push_local", "push_minor", "push_motive", "quick_equal", "quotient_term",
  "rebuild", "record_equal", "record_failure", "recursive_value", "reduce_core", "reduce_full",
  "reduce_natural", "reduce_projection", "reduce_quotient", "reduce_recursor", "register_group", "related",
  "relation_type", "remember", "require_pinned", "require_quotient", "result_has_index", "same_projection",
  "same_rule", "same_spine_length", "scope_level", "select_field", "single_level", "singleton_major",
  "small_natural", "sort_of", "sound_type", "spend", "split_level", "spread_level", "string_character",
  "string_constructor", "string_equal", "string_type", "string_witness", "structure_eta_equal",
  "structure_like", "structure_major", "successor_term", "trim_work", "under_relation", "unfold",
  "unfold_cheap", "unfold_projection_head", "unfoldable", "unit_equal", "universe_walk", "unwind", "variable",
  "visible", "zero_statement"
  ]

/-- The caches agree with the list `cacheTouched`. -/
def CachesListed (s : State) : Prop := Touched s ∧ 0 ≤ s.scalar "cacheCount" ∧ s.scalar "cacheCount" ≤ 536870912

def Listed (s : State) (i : Int) : Prop := ∃ k, 0 ≤ k ∧ k < s.scalar "cacheCount" ∧ s.array "cacheTouched" k = i

theorem caches_reads : Local ("cacheTouched" :: cacheNames) ["cacheCount"] CachesListed := by
  intro s u ha hs ⟨t, a, b⟩
  have c := hs "cacheCount" (by decide)
  refine ⟨fun x m i q => ?_, by omega, by omega⟩
  rw [ha x (List.mem_cons_of_mem _ m)] at q
  rw [c, ha "cacheTouched" (by decide)]
  exact t x m i q

theorem CachesListed.store {s : State} {a i v} (h : CachesListed s) (l : Listed s i) (ha : a ∈ cacheNames) :
    CachesListed { s with array := set s.array a (setAt (s.array a) i v) } := by
  have na : "cacheTouched" ≠ a := by rintro rfl; revert ha; decide
  refine ⟨fun x m j q => ?_, h.2⟩
  simp only [set_other _ na] at q ⊢
  by_cases e : j = i
  · subst e; exact l
  · refine h.1 x m j ?_
    by_cases c : x = a
    · subst c; simpa [setAt, e] using q
    · simpa [c] using q

/-- The state after `remember` adds the term `i` to the list. -/
def marked (s : State) (i : Int) : State where
  scalar := set s.scalar "cacheCount" (s.scalar "cacheCount" + 1)
  array := set s.array "cacheTouched" (setAt (s.array "cacheTouched") (s.scalar "cacheCount") i)

theorem CachesListed.note {s : State} (h : CachesListed s) (i : Int) (c : s.scalar "cacheCount" < 536870912) :
    CachesListed (marked s i) ∧ Listed (marked s i) i := by
  obtain ⟨t, a, b⟩ := h
  refine ⟨⟨fun x m j q => ?_, by simp [marked]; omega, by simp [marked]; omega⟩, s.scalar "cacheCount", a, by simp [marked]; omega, by simp [marked, setAt]⟩
  have nx : x ≠ "cacheTouched" := by rintro rfl; revert m; decide
  simp only [marked, set_other _ nx] at q
  obtain ⟨k, k0, k1, e⟩ := t x m j q
  exact ⟨k, k0, by simp [marked]; omega, by simp [marked, setAt, show k ≠ s.scalar "cacheCount" by omega, e]⟩

theorem remember_listed {n s i} (h : CachesListed s) :
    Runs program n "remember" [i] s fun _ u => CachesListed u ∧ Listed u i := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_remember) rfl rfl ?_
    have old : ∀ x ∈ cacheNames, s.array x i ≠ 0 → CachesListed s ∧ Listed s i := fun x m q => ⟨h, h.1 x m i q⟩
    have cap : (program.width "cacheTouched").capacity = 536870912 := rfl
    have hc := h.2
    simp [f_remember, binary, truth]
    rw [wrap_small (by omega) (by omega)]
    repeat' first
      | exact old "inferChecked" (by decide) (by assumption)
      | exact old "inferPlain" (by decide) (by assumption)
      | exact old "reducedCore" (by decide) (by assumption)
      | exact old "reducedCheap" (by decide) (by assumption)
      | exact old "reducedFull" (by decide) (by assumption)
      | exact old "equalParent" (by decide) (by assumption)
      | exact h.note i (by rw [← cap]; assumption)
      | refine And.intro ?_ ?_
      | intro _

theorem caches_sparing : sparing program ("note_node" :: checkNames) ["remember", "reduce_core", "reduce_full", "infer", "find_representative", "record_equal"]
    ("cacheTouched" :: cacheNames) ["cacheCount"] = true := by decide +kernel
theorem pairs_sparing : sparing program ("note_node" :: checkNames) ["make_pair"]
    ["pairFirst", "pairSecond", "pairNext", "pairHead"] ["pairCount"] = true := by decide +kernel
theorem nodes_sparing : sparing program checkNames ["make_node"]
    ["temporaryHead", "temporaryNext", "nodeLeft", "nodeRight", "nodeTag", "nodeBound", "nodeFree", "permanentTable"] ["nodeCount", "temporaryBase", "loading"] = true := by decide +kernel
theorem naturals_sparing : sparing program ("note_node" :: checkNames) ["intern_work"]
    ["naturalHead", "naturalNext", "naturalStart", "naturalSize", "limbs"] ["naturalCount", "limbCount"] = true := by decide +kernel

/-- The first statement of a body keeps the caches correct. -/
macro "skim " h:ident : tactic => `(tactic|
  refine wp_first (t0 := "tag") caches_reads $h (by decide +kernel) (by assumption) (by assumption) (fun _ _ _ _ => ?_)
    (fun r _ _ _ c => by cases r <;> first | exact c | trivial))

theorem wp_remember {n x b} {f : Frame} {s} {Q : Flow → Frame → State → Prop} (c : CachesListed s)
    (k : ∀ u, CachesListed u → Listed u (f x) → Wp program n b f u Q) :
    Wp program n (.seq (.run (.call "remember" [.loc x])) b) f s Q := by
  simp only [wp_seq, wp_run, tests_call, evs_cons, evs_nil, ev_loc]
  exact Runs.mono (remember_listed c) fun r u h => ⟨fun _ => k u h.1 h.2, fun q => absurd rfl q⟩

theorem CachesListed.scalar {s : State} (h : CachesListed s) {x v} (q : x ≠ "cacheCount") :
    CachesListed { s with scalar := set s.scalar x v } :=
  caches_reads s _ (fun _ _ => rfl) (fun y hy => set_other _ (by rintro rfl; exact q (by simpa using hy))) h

theorem representative_keeps {n f s} {Q : Flow → Frame → State → Prop} (h : CachesListed s)
    (k : ∀ f u, CachesListed u → Q (.ret 0) f u) : Wp program n f_find_representative.body f s Q := by
  simp [f_find_representative, binary, truth]
  intros
  refine wp_loop (fun g u => CachesListed u ∧ (g "next" ≠ 0 → Listed u (g "term")))
    ⟨h, fun q => h.1 "equalParent" (by decide) _ (by simpa using q)⟩ ?_
  rintro m g u _ ⟨c, l⟩
  simp [binary, truth]
  refine ⟨fun _ => k _ _ (c.scalar (by decide)), fun q => ?_⟩
  intros
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intros
    have c' := c.store (a := "equalParent") (v := u.array "equalParent" (g "next")) (l q) (by decide)
    exact ⟨c', fun z => c'.1 "equalParent" (by decide) _ (by simpa using z)⟩
  · intros
    exact ⟨c, fun z => c.1 "equalParent" (by decide) _ z⟩

theorem caches_keep : ∀ n, Keeps program ("note_node" :: checkNames) CachesListed n := by
  refine runs_keeps caches_reads caches_sparing fun g hg n ih vs s pr i => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · intro r u e
    match vs with
    | [t] => exact (remember_listed i r u e).1
    | [] | _ :: _ :: _ => rw [call, show program.function "remember" = some f_remember from rfl] at e; simp [enter, f_remember] at e
  · refine runs_enter (k := f_reduce_core) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_reduce_core
    iterate 10 skim ih
    refine wp_remember (by assumption) fun u c l => ?_
    simp [binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> (intros; exact (c.store l (by decide)).scalar (by decide))
  · refine runs_enter (k := f_reduce_full) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_reduce_full
    iterate 6 skim ih
    refine wp_remember (by assumption) fun u c l => ?_
    simp [binary, truth]
    intros; exact (c.store l (by decide)).scalar (by decide)
  · refine runs_enter (k := f_infer) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_infer
    iterate 9 skim ih
    refine wp_remember (by assumption) fun u c l => ?_
    simp [binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> (intros; exact c.store l (by decide))
  · exact runs_enter (k := f_find_representative) rfl fun f _ => representative_keeps i fun _ _ c => c
  · refine runs_enter (k := f_record_equal) rfl fun f hf => ?_
    have t : Tagged "tag" f := pr _ f rfl hf
    unfold f_record_equal
    iterate 4 skim ih
    rename_i g u _ c
    simp only [wp_seq, wp_ite, tests_arith, ev_bin (show "<" ≠ "&&" by decide) (show "<" ≠ "||" by decide), ev_loc]
    refine fun v _ => ⟨fun _ => ?_, fun _ v _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · simp only [wp_run, tests_call, evs_cons, evs_nil, ev_loc]
      refine Runs.mono (remember_listed c) fun r w h => ⟨fun _ => ?_, fun q => absurd rfl q⟩
      simp; intros; exact h.1.store h.2 (by decide)
    · simp only [wp_run, wp_seq, tests_call, evs_cons, evs_nil, ev_loc]
      refine Runs.mono (remember_listed c) fun r w h => ⟨fun _ => ?_, fun q => absurd rfl q⟩
      simp; intros; exact h.1.store h.2 (by decide)
    · simpa using c

/-- The chains of pairs are correct, and each pair of the state `p` is still there. -/
structure PairsChained (p s : State) : Prop where
  chains : PairChains s
  low : 1 ≤ s.scalar "pairCount"
  high : s.scalar "pairCount" ≤ 268435456
  more : p.scalar "pairCount" ≤ s.scalar "pairCount"
  stay : ∀ a ∈ ["pairFirst", "pairSecond", "pairNext"], ∀ i, i < p.scalar "pairCount" → s.array a i = p.array a i

theorem pairs_local {p} : Local ["pairFirst", "pairSecond", "pairNext", "pairHead"] ["pairCount"] (PairsChained p) := by
  intro s u ha hs ⟨c, a, b, m, st⟩
  have cn := hs "pairCount" (by decide)
  have sl : ∀ i, pairSlot u i = pairSlot s i := fun i => by
    simp only [pairSlot]; rw [ha _ (by decide), ha _ (by decide)]
  refine ⟨⟨?_, ?_⟩, by omega, by omega, by omega, fun a h i q => by rw [ha a (by revert a; decide)]; exact st a h i q⟩
  · simp only [sl, Paired]; rw [ha _ (by decide), cn]; exact c.head
  · simp only [sl, Paired]; rw [ha _ (by decide), cn]; exact c.next

/-- A new pair at the start of its chain keeps the chains. -/
theorem PairsChained.push {p s : State} (h : PairsChained p s) {l r : Int} (cap : s.scalar "pairCount" < 268435456) {v : State}
    (e1 : v.array "pairFirst" = setAt (s.array "pairFirst") (s.scalar "pairCount") l)
    (e2 : v.array "pairSecond" = setAt (s.array "pairSecond") (s.scalar "pairCount") r)
    (e3 : v.array "pairNext" = setAt (s.array "pairNext") (s.scalar "pairCount") (s.array "pairHead" (pairSlot v (s.scalar "pairCount"))))
    (e4 : v.array "pairHead" = setAt (s.array "pairHead") (pairSlot v (s.scalar "pairCount")) (s.scalar "pairCount"))
    (e5 : v.scalar "pairCount" = s.scalar "pairCount" + 1) : PairsChained p v := by
  obtain ⟨c, a, b, m, st⟩ := h
  have sl : ∀ i, i ≠ s.scalar "pairCount" → pairSlot v i = pairSlot s i := fun i q => by simp [pairSlot, e1, e2, setAt, q]
  refine ⟨⟨fun h q => ?_, fun p x q => ?_⟩, by omega, by omega, by omega, fun a ha i q => ?_⟩
  case refine_3 =>
    rw [← st a ha i q]
    have ne : i ≠ s.scalar "pairCount" := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [e1, e2, e3, setAt, ne]
  · by_cases e : h = pairSlot v (s.scalar "pairCount")
    · have eh : v.array "pairHead" h = s.scalar "pairCount" := by simp [e4, setAt, e]
      rw [eh]; exact ⟨⟨a, by omega⟩, e.symm⟩
    · have eh : v.array "pairHead" h = s.array "pairHead" h := by simp [e4, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨⟨x, y⟩, z⟩ := c.head h q
      exact ⟨⟨x, by omega⟩, by rw [sl _ (by omega), z]⟩
  · obtain ⟨x0, x1⟩ := x
    by_cases e : p = s.scalar "pairCount"
    · have eh : v.array "pairNext" p = s.array "pairHead" (pairSlot v (s.scalar "pairCount")) := by simp [e3, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨⟨x, y⟩, z⟩ := c.head _ q
      exact ⟨x, by omega, by rw [sl _ (by omega), z, e]⟩
    · have eh : v.array "pairNext" p = s.array "pairNext" p := by simp [e3, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨x, y, z⟩ := c.next p ⟨x0, by omega⟩ q
      exact ⟨x, y, by rw [sl _ (by omega), sl _ e, z]⟩

theorem make_pair_keeps {p n vs s} (h : PairsChained p s) : Runs program (n + 1) "make_pair" vs s fun _ u => PairsChained p u := by
  have cap : (program.width "pairFirst").capacity = 268435456 := rfl
  refine runs_enter (k := f_make_pair) rfl fun f _ => ?_
  simp [f_make_pair, binary, truth]
  intros
  refine wp_loop (fun g u => u = s ∧ g "left" = f "left" ∧ g "right" = f "right" ∧ g "hash" = bits (· &&& ·) (bits (· ^^^ ·)
    (wrap (wrap (f "left" * 6364136223846793005) + wrap (f "right" * 2862933555777941757)))
    (wrap (wrap (f "left" * 6364136223846793005) + wrap (f "right" * 2862933555777941757)) / 2147483648)) 1048575)
    ⟨rfl, by simp, by simp, by simp⟩ ?_
  rintro m g u _ ⟨rfl, x, y, z⟩
  have cn := And.intro h.low h.high
  simp [binary, truth, x, y, z]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intros
    rw [wrap_small (n := u.scalar "pairCount" + 1) (by omega) (by omega)]
    refine h.push (l := f "left") (r := f "right") (by omega) ?_ ?_ ?_ ?_ ?_ <;> simp [pairSlot, setAt]
  · repeat' first
      | exact h
      | exact pairs_local u _ (fun _ _ => rfl) (fun _ q => set_other _ (by rintro rfl; revert q; decide)) h
      | refine And.intro ?_ ?_
      | intro _

theorem pairs_keep {p} : ∀ n, Keeps program ("note_node" :: checkNames) (PairsChained p) n :=
  runs_keeps pairs_local pairs_sparing fun g hg n _ vs s _ i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact make_pair_keeps i

/-- The chains of numerals are correct, and each numeral of the state `p` is still there. The new numerals
have their limbs after the limbs of `p`. -/
structure NaturalsChained (p s : State) : Prop where
  more : p.scalar "naturalCount" ≤ s.scalar "naturalCount"
  stay : ∀ a ∈ ["naturalStart", "naturalSize", "naturalNext"], ∀ j, j < p.scalar "naturalCount" → s.array a j = p.array a j
  digits : ∀ i, i < p.scalar "limbCount" → s.array "limbs" i = p.array "limbs" i
  linked : ∀ j, 0 < j → j < s.scalar "naturalCount" → Chained (s.array "naturalNext") (s.array "naturalHead" (naturalSlot s j)) j
  chains : NaturalChains s
  count : 1 ≤ s.scalar "naturalCount" ∧ s.scalar "naturalCount" ≤ 16777216
  used : 0 ≤ s.scalar "limbCount" ∧ s.scalar "limbCount" ≤ 16777216
  low : p.scalar "limbCount" ≤ s.scalar "limbCount"
  head : ∀ h, s.array "naturalHead" h ≠ 0 → 0 < s.array "naturalHead" h ∧ s.array "naturalHead" h < s.scalar "naturalCount"
  back : ∀ j, 0 < j → j < s.scalar "naturalCount" → 0 ≤ s.array "naturalNext" j
  fits : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" →
    s.array "naturalStart" j + s.array "naturalSize" j ≤ s.scalar "limbCount"
  begin : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" → s.array "naturalStart" j ≤ s.scalar "limbCount"
  rising : ∀ i j, 0 ≤ i → i < j → j < s.scalar "naturalCount" → s.array "naturalStart" i ≤ s.array "naturalStart" j
  limbs : ∀ j, p.scalar "naturalCount" ≤ j → j < s.scalar "naturalCount" → p.scalar "limbCount" ≤ s.array "naturalStart" j

def naturalArrays : List String := ["naturalHead", "naturalNext", "naturalStart", "naturalSize", "limbs"]

theorem naturals_local {p} : Local naturalArrays ["naturalCount", "limbCount"] (NaturalsChained p) := by
  intro s u ha hs h
  have c1 := hs "naturalCount" (by decide)
  have c2 := hs "limbCount" (by decide)
  have a1 := ha "naturalHead" (by decide)
  have a2 := ha "naturalNext" (by decide)
  have a3 := ha "naturalStart" (by decide)
  have a4 := ha "naturalSize" (by decide)
  have a5 := ha "limbs" (by decide)
  have sl : ∀ i, naturalSlot u i = naturalSlot s i := fun i => by simp only [naturalSlot, a3, a4, a5]
  exact ⟨by rw [c1]; exact h.more, fun a q j l => by rw [ha a (by revert a; decide)]; exact h.stay a q j l,
    by rw [a5]; exact h.digits, by simp only [sl, a1, a2, c1]; exact h.linked,
    ⟨by rw [a2]; exact h.chains.null, by simp only [sl, a1]; exact h.chains.head,
    by simp only [sl, a2, c1]; exact h.chains.next, by simp only [a3, a4, c1]; exact h.chains.start⟩,
    by rw [c1]; exact h.count, by rw [c2]; exact h.used, by rw [c2]; exact h.low, by rw [a1, c1]; exact h.head,
    by rw [a2, c1]; exact h.back,
    by rw [a3, a4, c1, c2]; exact h.fits, by rw [a3, c1, c2]; exact h.begin, by rw [a3, c1]; exact h.rising, by rw [a3, c1]; exact h.limbs⟩

/-- The real function `hash_work`, without a condition for the size of the numeral. -/
theorem hash_work_any {n s} {Q : Int → State → Prop}
    (h : Q 0 { s with scalar := set s.scalar "result" (slotOf (s.array "work") 0 (s.scalar "workSize")) }) :
    Runs program n "hash_work" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_hash_work) rfl rfl ?_
    have cap : (program.width "work").capacity ≤ 2 ^ 40 := by decide
    simp [f_hash_work, binary]
    refine wp_loop (fun f u => u = s ∧ 0 ≤ f "index" ∧ (f "index").toNat ≤ (s.scalar "workSize").toNat ∧
      f "hash" = blend (s.array "work") 0 (s.scalar "workSize") (f "index").toNat) ⟨rfl, by simp, by simp, by simp [blend]⟩ ?_
    rintro m f u _ ⟨rfl, x, y, z⟩
    simp [binary, truth]
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have e : (f "index").toNat = (u.scalar "workSize").toNat := by omega
      rw [e] at z
      simpa [slotOf, z] using h
    · intros
      rw [wrap_small (n := f "index" + 1) (by omega) (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (f "index" + 1).toNat = (f "index").toNat + 1 by omega, blend, z,
        show (0 : Int) + ((f "index").toNat : Int) = f "index" by omega]

theorem trim_closed : closedUnder program ["trim_work"] [] ["workSize"] = true := by decide +kernel

theorem NaturalsChained.push {p s v : State} (h : NaturalsChained p s) {w : Int}
    (c1 : v.scalar "naturalCount" = s.scalar "naturalCount" + 1) (cap : s.scalar "naturalCount" < 16777216)
    (c2 : v.scalar "limbCount" = s.scalar "limbCount" + w.toNat) (c3 : v.scalar "limbCount" ≤ 16777216)
    (a1 : v.array "naturalHead" = setAt (s.array "naturalHead") (naturalSlot v (s.scalar "naturalCount")) (s.scalar "naturalCount"))
    (a2 : v.array "naturalNext" = setAt (s.array "naturalNext") (s.scalar "naturalCount")
      (s.array "naturalHead" (naturalSlot v (s.scalar "naturalCount"))))
    (a3 : v.array "naturalStart" = setAt (s.array "naturalStart") (s.scalar "naturalCount") (s.scalar "limbCount"))
    (a4 : v.array "naturalSize" = setAt (s.array "naturalSize") (s.scalar "naturalCount") w)
    (a5 : ∀ i, i < s.scalar "limbCount" → v.array "limbs" i = s.array "limbs" i) : NaturalsChained p v := by
  have hc := h.count
  have hu := h.used
  have hl := h.low
  have sl : ∀ i, 0 ≤ i → i < s.scalar "naturalCount" → naturalSlot v i = naturalSlot s i := fun i i0 i1 => by
    have f := h.fits i i0 i1
    have ne : i ≠ s.scalar "naturalCount" := by omega
    simp only [naturalSlot, a3, a4, setAt, ne, ite_false]
    exact slot_congr fun k hk => a5 _ (by omega)
  have dec : ∀ p, 0 < p → p < s.scalar "naturalCount" → v.array "naturalNext" p = s.array "naturalNext" p := fun p _ q => by
    simp [a2, setAt, show p ≠ s.scalar "naturalCount" by omega]
  have mv : ∀ {c j}, Chained (s.array "naturalNext") c j → 0 ≤ c → c < s.scalar "naturalCount" → Chained (v.array "naturalNext") c j := by
    intro c j l
    induction l with
    | here q => exact fun _ _ => .here q
    | @there c j q l ih =>
      intro c0 c1
      refine .there q ?_
      rw [dec c (by omega) c1]
      by_cases z : s.array "naturalNext" c = 0
      · rw [z] at l; exact l.zero.elim
      · exact ih (h.back c (by omega) c1) (by have := (h.chains.next c (by omega) c1 z).1; omega)
  refine ⟨by have := h.more; omega, fun a ha j q => ?_, fun i q => by rw [a5 i (by omega)]; exact h.digits i q, fun j j0 j1 => ?_,
    ⟨by simp [a2, setAt, show (0 : Int) ≠ s.scalar "naturalCount" by omega, h.chains.null], fun k q => ?_, fun j j0 j1 q => ?_,
    fun i j i0 ij j1 => ?_⟩, by omega, by omega, by omega, fun k q => ?_, fun j j0 j1 => ?_, fun j j0 j1 => ?_, fun j j0 j1 => ?_, fun i j i0 ij j1 => ?_, fun j j0 j1 => ?_⟩
  · rw [← h.stay a ha j q]
    have ne : j ≠ s.scalar "naturalCount" := by have := h.more; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [a2, a3, a4, setAt, ne]
  · by_cases e : j = s.scalar "naturalCount"
    · rw [e, a1]; simp only [setAt, ite_true]; exact .here (by omega)
    · have l := h.linked j j0 (by omega)
      have nz : s.array "naturalHead" (naturalSlot s j) ≠ 0 := fun z => by rw [z] at l; exact l.zero
      have hh := h.head _ nz
      have l' := mv l (by omega) hh.2
      rw [sl j (by omega) (by omega), a1]
      by_cases e' : naturalSlot s j = naturalSlot v (s.scalar "naturalCount")
      · simp only [setAt, e', ite_true]
        refine .there (by omega) ?_
        have hd : v.array "naturalNext" (s.scalar "naturalCount") = s.array "naturalHead" (naturalSlot s j) := by
          rw [a2, e']; simp [setAt]
        rw [hd]; exact l'
      · simp only [setAt, e', ite_false]; exact l'
  · by_cases e : k = naturalSlot v (s.scalar "naturalCount")
    · have eh : v.array "naturalHead" k = s.scalar "naturalCount" := by simp [a1, setAt, e]
      rw [eh, e]
    · have eh : v.array "naturalHead" k = s.array "naturalHead" k := by simp [a1, setAt, e]
      rw [eh] at q ⊢
      have := h.head k q
      rw [sl _ (by omega) (by omega), h.chains.head k q]
  · by_cases e : j = s.scalar "naturalCount"
    · have eh : v.array "naturalNext" j = s.array "naturalHead" (naturalSlot v (s.scalar "naturalCount")) := by simp [a2, setAt, e]
      rw [eh] at q ⊢
      have := h.head _ q
      exact ⟨by omega, by rw [sl _ (by omega) (by omega), h.chains.head _ q, e]⟩
    · have eh : v.array "naturalNext" j = s.array "naturalNext" j := by simp [a2, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨x, y⟩ := h.chains.next j j0 (by omega) q
      have := h.back j j0 (by omega)
      exact ⟨x, by rw [sl _ (by omega) (by omega), sl _ (by omega) (by omega), y]⟩
  · have ni : i ≠ s.scalar "naturalCount" := by omega
    by_cases e : j = s.scalar "naturalCount"
    · simp only [a3, a4, setAt, ni, e, ite_true, ite_false]; exact h.fits i i0 (by omega)
    · simp only [a3, a4, setAt, ni, e, ite_false]; exact h.chains.start i j i0 ij (by omega)
  · by_cases e : k = naturalSlot v (s.scalar "naturalCount")
    · have eh : v.array "naturalHead" k = s.scalar "naturalCount" := by simp [a1, setAt, e]
      omega
    · have eh : v.array "naturalHead" k = s.array "naturalHead" k := by simp [a1, setAt, e]
      rw [eh] at q ⊢
      have := h.head k q
      omega
  · by_cases e : j = s.scalar "naturalCount"
    · have eh : v.array "naturalNext" j = s.array "naturalHead" (naturalSlot v (s.scalar "naturalCount")) := by simp [a2, setAt, e]
      rw [eh]
      by_cases z : s.array "naturalHead" (naturalSlot v (s.scalar "naturalCount")) = 0
      · omega
      · have := h.head _ z; omega
    · have eh : v.array "naturalNext" j = s.array "naturalNext" j := by simp [a2, setAt, e]
      rw [eh]; exact h.back j j0 (by omega)
  · by_cases e : j = s.scalar "naturalCount"
    · simp only [a3, a4, setAt, e, ite_true]; omega
    · simp only [a3, a4, setAt, e, ite_false]; have := h.fits j j0 (by omega); omega
  · by_cases e : j = s.scalar "naturalCount"
    · simp only [a3, setAt, e, ite_true]; omega
    · simp only [a3, setAt, e, ite_false]; have := h.begin j j0 (by omega); omega
  · have ni : i ≠ s.scalar "naturalCount" := by omega
    by_cases e : j = s.scalar "naturalCount"
    · simp only [a3, setAt, ni, e, ite_true, ite_false]; exact h.begin i i0 (by omega)
    · simp only [a3, setAt, ni, e, ite_false]; exact h.rising i j i0 ij (by omega)
  · by_cases e : j = s.scalar "naturalCount"
    · simp only [a3, setAt, e, ite_true]; omega
    · simp only [a3, setAt, e, ite_false]; exact h.limbs j j0 (by omega)

theorem intern_work_keeps {p n vs s} (h : NaturalsChained p s) :
    Runs program (n + 1) "intern_work" vs s fun _ u => NaturalsChained p u := by
  refine runs_enter (k := f_intern_work) rfl fun f _ => ?_
  unfold f_intern_work
  simp only [wp_seq, wp_setLoc, wp_run, tests_call, evs_nil, ev_lit]
  refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
  intro r u e
  have o := runs_writes trim_closed n _ (by decide) _ _ _ _ e
  replace h := naturals_local (p := p) s u (fun a _ => o.arrays a (by simp))
    (fun x hx => o.scalars x (by revert x; decide)) h
  clear o e s r
  refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
  refine hash_work_any ⟨fun _ => ?_, fun q => absurd rfl q⟩
  have hc := h.count
  have hu := h.used
  simp [binary, truth]
  intros
  refine wp_loop (fun g v => v.array = u.array ∧ (∀ x, x ≠ "result" → v.scalar x = u.scalar x) ∧
      g "slot" = slotOf (u.array "work") 0 (u.scalar "workSize"))
    ⟨rfl, fun x q => set_other _ q, by simp⟩ ?_
  rintro k g v _ ⟨av, sv, gs⟩
  have hv : NaturalsChained p v := naturals_local u v (fun a _ => by rw [av])
    (fun x hx => sv x (by revert x; decide)) h
  have again : NaturalsChained p { v with scalar := set v.scalar "result" (g "candidate") } :=
    naturals_local v _ (fun _ _ => rfl) (fun x hx => set_other _ (by revert x; decide)) hv
  have e1 := sv "naturalCount" (by decide)
  have e2 := sv "limbCount" (by decide)
  have e3 := sv "workSize" (by decide)
  simp [binary, truth]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intros
    have capW : (program.width "work").capacity ≤ 2 ^ 40 := by decide
    have capL : (program.width "limbs").capacity = 16777216 := rfl
    have capN : (program.width "naturalStart").capacity = 16777216 := rfl
    refine wp_loop (fun g' x => g' "slot" = g "slot" ∧ 0 ≤ g' "index" ∧ (g' "index").toNat ≤ (u.scalar "workSize").toNat ∧
        x.scalar "naturalCount" = u.scalar "naturalCount" ∧ x.scalar "workSize" = u.scalar "workSize" ∧
        x.scalar "limbCount" = u.scalar "limbCount" + g' "index" ∧ x.scalar "limbCount" ≤ 16777216 ∧
        x.array "work" = u.array "work" ∧ x.array "naturalHead" = u.array "naturalHead" ∧
        x.array "naturalNext" = u.array "naturalNext" ∧
        x.array "naturalStart" = setAt (u.array "naturalStart") (u.scalar "naturalCount") (u.scalar "limbCount") ∧
        x.array "naturalSize" = setAt (u.array "naturalSize") (u.scalar "naturalCount") (u.scalar "workSize") ∧
        (∀ i, i < u.scalar "limbCount" → x.array "limbs" i = u.array "limbs" i) ∧
        (∀ k : Nat, k < (g' "index").toNat → x.array "limbs" (u.scalar "limbCount" + k) = u.array "work" k))
      ⟨by simp, by simp, by simp, by simp [e1], by simp [e3], by simp [e2], by simp [e2]; omega, by simp [av], by simp [av], by simp [av],
        by simp [av, e1, e2], by simp [av, e1, e3], by simp [av], by simp⟩ ?_
    rintro k' g' x _ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
    simp [binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · intros
      have i1 : (g' "index").toNat = (u.scalar "workSize").toNat := by omega
      rw [wrap_small (n := x.scalar "naturalCount" + 1) (by omega) (by omega)]
      generalize ey : State.mk _ _ = y
      have ys := congrArg State.scalar ey.symm
      have ya := congrArg State.array ey.symm
      simp only at ys ya
      have b3 : y.array "naturalStart" = x.array "naturalStart" := by simp [ya]
      have b4 : y.array "naturalSize" = x.array "naturalSize" := by simp [ya]
      have b5 : y.array "limbs" = x.array "limbs" := by simp [ya]
      have slot : naturalSlot y (u.scalar "naturalCount") = g' "slot" := by
        rw [p1, gs]
        simp only [naturalSlot, b3, b4, b5, p11, p12, setAt, ite_true]
        exact slot_congr fun k hk => by rw [p14 k (by omega)]; simp
      refine h.push (w := u.scalar "workSize") ?_ (by omega) ?_ ?_ ?_ ?_ (b3.trans p11) (b4.trans p12) fun i hi => by rw [b5]; exact p13 i hi
      · simp [ys, p4]
      · have : y.scalar "limbCount" = x.scalar "limbCount" := by simp [ys]
        omega
      · have : y.scalar "limbCount" = x.scalar "limbCount" := by simp [ys]
        omega
      · rw [slot]; simp [ya, p9, p4]
      · rw [slot]; simp [ya, p9, p10, p4]
    · intros
      rw [wrap_small (n := x.scalar "limbCount" + 1) (by omega) (by omega), wrap_small (n := g' "index" + 1) (by omega) (by omega)]
      refine ⟨p1, by omega, by omega, p4, p5, by omega, by omega, p8, p9, p10, p11, p12, fun i hi => ?_, fun k hk => ?_⟩
      · rw [setAt, if_neg (by omega)]; exact p13 i hi
      · by_cases e : (k : Int) = g' "index"
        · rw [setAt, if_pos (by omega), p8, ← e]
        · rw [setAt, if_neg (by omega)]; exact p14 k (by omega)
  · intros
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine wp_loop (fun g' x => x = v ∧ g' "slot" = g "slot" ∧ g' "candidate" = g "candidate") ⟨rfl, by simp, by simp⟩ ?_
      rintro k' g' x _ ⟨rfl, p1, p2⟩
      simp [binary, truth, p1, p2]
      repeat' first
        | exact again
        | exact ⟨av, sv, gs⟩
        | refine And.intro ?_ ?_
        | intro _
    · intros
      exact ⟨av, sv, gs⟩

theorem naturals_keep {p} : ∀ n, Keeps program ("note_node" :: checkNames) (NaturalsChained p) n :=
  runs_keeps naturals_local naturals_sparing fun g hg n _ vs s _ i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact intern_work_keeps i

theorem bits_open (x : Int) : bits (· &&& ·) x 16 % 16 = 0 := by
  have h : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 16).toNat % 16 = 0 := by
    have : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 16) &&& 15#64 = 0#64 := by
      rw [BitVec.and_assoc, show BitVec.ofInt 64 16 &&& 15#64 = 0#64 by decide, BitVec.and_zero]
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  simp only [bits, BitVec.toInt]
  split <;> omega

theorem wrap_open (x : Int) : wrap (x * 16) % 16 = 0 := by
  simp only [wrap, BitVec.toInt_ofInt, Int.bmod]
  split <;> omega

theorem list_closed : closedUnder program ["list_open"] [] [] = true := by decide +kernel

/-- `note_node` writes the four parts of the node, and the low bits of `nodeTag` are the tag. -/
theorem note_node_any {n s i j l r} {Q : Int → State → Prop} (hj : 0 ≤ j ∧ j < 16)
    (h : ∀ u, Outside ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"] [] s u → i < 536870912 →
      u.array "nodeLeft" = setAt (s.array "nodeLeft") i l → u.array "nodeRight" = setAt (s.array "nodeRight") i r →
      (∃ o, o % 16 = 0 ∧ u.array "nodeTag" = setAt (s.array "nodeTag") i (wrap (j + o))) →
      (∀ a ∈ ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"], ∀ k, k ≠ i → u.array a k = s.array a k) → Q 0 u) :
    Runs program n "note_node" [i, j, l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_note_node) rfl rfl ?_
    change Wp _ _ (.seq (.setLoc "bound" (.lit 0)) (.seq (.setLoc "free" (.lit 0))
      (.seq (.setLoc "open" (.lit 0)) (.seq (.setLoc "value" (.lit 0)) (.seq (.setLoc "body" (.lit 0))
        (.seq noteHead noteTail)))))) _ _ _
    simp only [wp_seq, wp_setLoc, ev_lit, forall_const, ne_eq, not_true_eq_false, false_implies, and_true]
    have head : ∀ g : Frame, g "open" = 0 → Wp program n noteHead g s fun r g' u => r = .next ∧ u = s ∧
        g' "node" = g "node" ∧ g' "tag" = g "tag" ∧ g' "left" = g "left" ∧ g' "right" = g "right" ∧ g' "open" % 16 = 0 := by
      intro g z
      have lo : ∀ x (Q : Int → State → Prop), (∀ r, Q r s) → Runs program n "list_open" [x] s Q := fun x Q q r u e => by
        have o := runs_writes list_closed n _ (by decide) _ _ _ _ e
        have : u = s := by
          cases u; cases s; congr
          · funext x; exact o.scalars x (by simp)
          · funext x; exact o.arrays x (by simp)
        rw [this]; exact q r
      simp [noteHead, f_note_node, binary, truth]
      repeat' first
        | rfl
        | exact bits_open _
        | exact wrap_open _
        | (rw [z]; rfl)
        | assumption
        | exact z
        | refine lo _ _ fun _ => ?_
        | refine And.intro ?_ ?_
        | intro _
    refine Wp.mono (head _ (by simp)) ?_
    rintro _ g u ⟨rfl, rfl, a, b, c, d, e⟩
    have cap : (program.width "nodeTag").capacity = 536870912 := rfl
    simp at a b c d
    simp [noteTail, f_note_node, binary, truth, a, b, c, d]
    refine fun _ c1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => ?_, fun _ => ⟨fun _ _ _ _ _ => ?_, fun _ => ?_⟩⟩ <;>
      refine h _ ⟨fun x q => ?_, fun _ _ => rfl⟩ (by omega) (by simp) (by simp) ⟨g "open", e, by simp⟩ (fun x q k hk => ?_)
    all_goals first
      | (simp at q; simp [q]; done)
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at q
         rcases q with rfl | rfl | rfl | rfl | rfl <;> simp [setAt, hk])

/-- The chains of temporary nodes are correct, the state is not in the mode that loads a file,
and each node of the state `p` is still there. -/
structure NodesChained (p s : State) : Prop where
  stay : ∀ a ∈ ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"], ∀ i, i < p.scalar "nodeCount" →
    s.array a i = p.array a i
  clean : ∀ i, s.scalar "nodeCount" ≤ i → s.array "nodeFree" i = 0
  chains : NodeChains s
  count : 1 ≤ p.scalar "nodeCount" ∧ p.scalar "nodeCount" ≤ s.scalar "nodeCount" ∧ s.scalar "nodeCount" ≤ 536870912
  base : s.scalar "temporaryBase" = p.scalar "nodeCount"
  loading : s.scalar "loading" = 0
  table : s.array "permanentTable" = p.array "permanentTable"

def nodeArrays : List String := ["temporaryHead", "temporaryNext", "nodeLeft", "nodeRight", "nodeTag", "nodeBound", "nodeFree", "permanentTable"]

theorem nodes_local {p} : Local nodeArrays ["nodeCount", "temporaryBase", "loading"] (NodesChained p) := by
  intro s u ha hs h
  have c1 := hs "nodeCount" (by decide)
  have c2 := hs "temporaryBase" (by decide)
  have sl : ∀ i, nodeSlot u i = nodeSlot s i := fun i => by
    simp only [nodeSlot]; rw [ha "nodeLeft" (by decide), ha "nodeRight" (by decide), ha "nodeTag" (by decide)]
  exact ⟨fun a q i l => by rw [ha a (by revert a; decide)]; exact h.stay a q i l, by rw [c1, ha "nodeFree" (by decide)]; exact h.clean,
    ⟨by simp only [sl]; rw [ha "temporaryHead" (by decide), c1, c2]; exact h.chains.head,
    by simp only [sl]; rw [ha "temporaryNext" (by decide), c1, c2]; exact h.chains.next⟩,
    by rw [c1]; exact h.count, c2.trans h.base, (hs "loading" (by decide)).trans h.loading,
    (ha "permanentTable" (by decide)).trans h.table⟩

/-- A new node at the start of its chain keeps the chains. -/
theorem NodesChained.push {p s v : State} (h : NodesChained p s) (cap : s.scalar "nodeCount" < 536870912)
    (c1 : v.scalar "nodeCount" = s.scalar "nodeCount" + 1) (c2 : v.scalar "temporaryBase" = s.scalar "temporaryBase")
    (c3 : v.scalar "loading" = s.scalar "loading") (a0 : v.array "permanentTable" = s.array "permanentTable")
    (five : ∀ a ∈ ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"], ∀ i, i ≠ s.scalar "nodeCount" → v.array a i = s.array a i)
    (a1 : v.array "temporaryNext" = setAt (s.array "temporaryNext") (s.scalar "nodeCount" - s.scalar "temporaryBase")
      (s.array "temporaryHead" (nodeSlot v (s.scalar "nodeCount"))))
    (a2 : v.array "temporaryHead" = setAt (s.array "temporaryHead") (nodeSlot v (s.scalar "nodeCount")) (s.scalar "nodeCount")) :
    NodesChained p v := by
  have hc := h.count
  have hb := h.base
  have sl : ∀ i, i ≠ s.scalar "nodeCount" → nodeSlot v i = nodeSlot s i := fun i q => by
    simp only [nodeSlot, five "nodeTag" (by decide) i q, five "nodeLeft" (by decide) i q, five "nodeRight" (by decide) i q]
  refine ⟨fun a ha i q => (five a ha i (by omega)).trans (h.stay a ha i q),
    fun i q => (five _ (by decide) i (by omega)).trans (h.clean i (by omega)), ⟨fun k q => ?_, fun j j0 j1 q => ?_⟩, by omega, c2.trans h.base, c3.trans h.loading, a0.trans h.table⟩
  · by_cases e : k = nodeSlot v (s.scalar "nodeCount")
    · have eh : v.array "temporaryHead" k = s.scalar "nodeCount" := by simp [a2, setAt, e]
      rw [eh]; exact ⟨by omega, by omega, e.symm⟩
    · have eh : v.array "temporaryHead" k = s.array "temporaryHead" k := by simp [a2, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨x, y, z⟩ := h.chains.head k q
      exact ⟨by omega, by omega, by rw [sl _ (by omega), z]⟩
  · by_cases e : j = s.scalar "nodeCount"
    · have eh : v.array "temporaryNext" (j - v.scalar "temporaryBase") = s.array "temporaryHead" (nodeSlot v (s.scalar "nodeCount")) := by
        simp [a1, setAt, e, c2]
      rw [eh] at q ⊢
      obtain ⟨x, y, z⟩ := h.chains.head _ q
      exact ⟨by omega, by omega, by rw [sl _ (by omega), z, e]⟩
    · have eh : v.array "temporaryNext" (j - v.scalar "temporaryBase") = s.array "temporaryNext" (j - s.scalar "temporaryBase") := by
        rw [a1, c2, setAt, if_neg (by omega)]
      rw [eh] at q ⊢
      obtain ⟨x, y, z⟩ := h.chains.next j (by omega) (by omega) q
      exact ⟨by omega, y, by rw [sl _ (by omega), sl _ e, z]⟩

theorem make_node_keeps {p n vs s} (pr : Proper program "make_node" vs) (h : NodesChained p s) :
    Runs program (n + 1) "make_node" vs s fun _ u => NodesChained p u := by
  refine runs_enter (k := f_make_node) rfl fun f hf => ?_
  have tf : Tagged "tag" f := pr _ f rfl hf
  have hl := h.loading
  have again : ∀ x, NodesChained p { s with scalar := set s.scalar "result" x } := fun x =>
    nodes_local s _ (fun _ _ => rfl) (fun y hy => set_other _ (by rintro rfl; revert hy; decide)) h
  let H0 := wrap (wrap (wrap (f "left" * 6364136223846793005) + wrap (f "right" * 2862933555777941757)) +
    wrap (f "tag" * 3202034522624059733))
  let H1 := wrap (bits (· ^^^ ·) H0 (H0 / 4294967296) * 2685821657736338717)
  let H := bits (· ^^^ ·) H1 (H1 / 536870912)
  let Same (g : Frame) : Prop := g "left" = f "left" ∧ g "right" = f "right" ∧ g "tag" = f "tag" ∧ g "hash" = H
  have start : ∀ {b : Stmt} {Q : Flow → Frame → State → Prop}, (∀ g, Same g → Wp program n b g s Q) →
      Wp program n (.seq (.setLoc "hash" (.bin "+" (.bin "+" (.bin "*" (.loc "left") (.lit 6364136223846793005))
        (.bin "*" (.loc "right") (.lit 2862933555777941757))) (.bin "*" (.loc "tag") (.lit 3202034522624059733))))
        (.seq (.setLoc "hash" (.bin "*" (.bin "^" (.loc "hash") (.bin ">>" (.loc "hash") (.lit 32))) (.lit 2685821657736338717)))
        (.seq (.setLoc "hash" (.bin "^" (.loc "hash") (.bin ">>" (.loc "hash") (.lit 29))))
        (.seq (.setLoc "slot" (.bin "&" (.loc "hash") (.lit 268435455))) (.seq (.setLoc "candidate" (.lit 0)) b))))) f s Q := by
    intro b Q k
    simp [binary]
    exact k _ (by simp [Same, H, H1, H0])
  unfold f_make_node
  refine start fun g sg => ?_
  rw [wp_seq]
  refine Wp.mono (Q := fun r g u => (r = .next ∧ u = s ∧ Same g) ∨ ((∃ v, r = .ret v) ∧ NodesChained p u)) ?_ ?_
  · rw [wp_ite]
    intro c u e
    have : u = s := by
      simp only [test, Option.bind_eq_some_iff] at e
      obtain ⟨_, _, e⟩ := e; cases e; rfl
    subst this
    refine ⟨fun _ => ?_, fun _ => by simpa using sg⟩
    simp only [wp_seq, wp_setLoc, ev_load, ev_loc, forall_const, ne_eq, not_true_eq_false, false_implies, and_true]
    intros
    refine wp_loop (fun g x => x = u ∧ Same g) ⟨rfl, by simpa [Same] using sg⟩ ?_
    rintro k g x _ ⟨rfl, sg⟩
    simp [binary, truth]
    repeat' first
      | exact .inl sg
      | exact sg
      | exact .inr (again _)
      | exact again _
      | (simpa [Same] using sg)
      | refine And.intro ?_ ?_
      | intro _
  · rintro r g u (⟨rfl, rfl, sg⟩ | ⟨⟨v, rfl⟩, k⟩)
    case inr => exact ⟨fun q => (nomatch q), fun _ => k⟩
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    have hc := h.count
    have hb := h.base
    simp [binary, truth, hl]
    intros
    refine wp_loop (fun g x => x = u ∧ Same g ∧ g "slot" = bits (· &&& ·) H 4194303)
      ⟨rfl, by simpa [Same] using sg, by simp [sg.2.2.2]⟩ ?_
    rintro k g x _ ⟨rfl, sg, es⟩
    simp [binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · intros
      obtain ⟨g1, g2, g3, g4⟩ := sg
      rw [g1, g2, g3, es]
      refine note_node_any tf fun v o cap a1 a2 a3 only => ?_
      obtain ⟨op, mo, a3⟩ := a3
      have t0 := tf.1
      have t1 := tf.2
      have low : bits (· &&& ·) (wrap (f "tag" + op)) 15 = f "tag" := by
        have := low_part (wrap (f "tag" + op)) (s := 4) (by decide)
        simp at this
        rw [this, wrap, BitVec.toInt_ofInt, Int.bmod]
        split <;> omega
      have cn : v.scalar "nodeCount" = x.scalar "nodeCount" := o.scalars _ (by simp)
      simp at a1 a2 a3
      rw [cn, wrap_small (n := x.scalar "nodeCount" + 1) (by omega) (by omega)]
      generalize ey : State.mk _ _ = y
      have ys := congrArg State.scalar ey.symm
      have ya := congrArg State.array ey.symm
      simp only at ys ya
      have cb : v.scalar "temporaryBase" = x.scalar "temporaryBase" := o.scalars _ (by simp)
      have cl : v.scalar "loading" = x.scalar "loading" := o.scalars _ (by simp)
      have n1 := o.arrays "temporaryNext" (by decide)
      have n2 := o.arrays "temporaryHead" (by decide)
      have n3 := o.arrays "permanentTable" (by decide)
      rw [wrap_small (n := x.scalar "nodeCount" - x.scalar "temporaryBase") (by omega) (by omega)] at n1
      simp at n1 n2 n3
      have new : nodeSlot y (x.scalar "nodeCount") = bits (· &&& ·) H 4194303 := by
        simp only [nodeSlot, ya, a1, a2, a3, setAt, ite_true, low]
        rfl
      refine h.push cap (by simp [ys]) (by simp [ys, cb]) (by simp [ys, cl]) (by rw [ya, n3]) (fun a ha i q => ?_) ?_ ?_
      · rw [ya, only a ha i q]
        revert a; simp
      · rw [new, ya, n1]
      · rw [new, ya, n2]
    · repeat' first
        | exact again _
        | exact ⟨rfl, sg, es⟩
        | (exact ⟨rfl, by simpa [Same] using sg, by simpa using es⟩)
        | exact ⟨by simpa [Same] using sg, by simpa using es⟩
        | refine And.intro ?_ ?_
        | intro _

theorem nodes_keep {p} : ∀ n, Keeps program checkNames (NodesChained p) n :=
  runs_keeps nodes_local nodes_sparing fun g hg n _ vs s pr i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact make_node_keeps pr i

/-- Each level of the state `p` is still there. -/
structure LevelsKept (p s : State) : Prop where
  low : 0 ≤ s.scalar "levelCount"
  more : p.scalar "levelCount" ≤ s.scalar "levelCount"
  stay : ∀ a ∈ ["levelTag", "levelLeft", "levelRight"], ∀ i, i < p.scalar "levelCount" → s.array a i = p.array a i

theorem levels_local {p} : Local ["levelTag", "levelLeft", "levelRight"] ["levelCount"] (LevelsKept p) := by
  intro s u ha hs h
  have c := hs "levelCount" (by decide)
  exact ⟨by rw [c]; exact h.low, by rw [c]; exact h.more, fun a q i l => (congrFun (ha a q) i).trans (h.stay a q i l)⟩

theorem levels_sparing : sparing program ("note_node" :: checkNames) ["make_level"]
    ["levelTag", "levelLeft", "levelRight"] ["levelCount"] = true := by decide +kernel

theorem make_level_keeps {p n vs s} (h : LevelsKept p s) :
    Runs program (n + 1) "make_level" vs s fun _ u => LevelsKept p u := by
  have cap : (program.width "levelTag").capacity ≤ 2 ^ 40 := by decide
  have hl := h.low
  have hm := h.more
  refine runs_enter (k := f_make_level) rfl fun f _ => ?_
  have same : ∀ x, LevelsKept p { s with scalar := set s.scalar "result" x } := fun x =>
    levels_local s _ (fun _ _ => rfl) (fun y hy => set_other _ (by rintro rfl; revert hy; decide)) h
  have new : ∀ (v : State) (x y z : Int), s.scalar "levelCount" < 2 ^ 40 →
      v.scalar "levelCount" = wrap (s.scalar "levelCount" + 1) →
      v.array "levelTag" = setAt (s.array "levelTag") (s.scalar "levelCount") x →
      v.array "levelLeft" = setAt (s.array "levelLeft") (s.scalar "levelCount") y →
      v.array "levelRight" = setAt (s.array "levelRight") (s.scalar "levelCount") z → LevelsKept p v := by
    intro v x y z c e a b d
    rw [wrap_small (by omega) (by omega)] at e
    refine ⟨by omega, by omega, fun q hq i l => ?_⟩
    rw [← h.stay q hq i l]
    have ne : i ≠ s.scalar "levelCount" := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [a, b, d, setAt, ne]
  simp [f_make_level, binary, truth]
  intros
  refine wp_loop (fun _ u => u = s) rfl ?_
  rintro m g u _ rfl
  simp [binary, truth]
  repeat' first
    | rfl
    | exact same _
    | exact new _ _ _ _ (by omega) (by simp) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    | refine And.intro ?_ ?_
    | intro _

theorem levels_keep {p} : ∀ n, Keeps program ("note_node" :: checkNames) (LevelsKept p) n :=
  runs_keeps levels_local levels_sparing fun g hg n _ vs s _ i => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact make_level_keeps i

theorem LevelsKept.den {p s i l} (h : LevelsKept p s) (st : Store p) (d : Den p i l) : Den s i l := by
  have eq : ∀ {i}, p.array "levelTag" i ≠ 0 → ∀ a ∈ ["levelTag", "levelLeft", "levelRight"], s.array a i = p.array a i :=
    fun {i} q a m => h.stay a m i (Classical.byContradiction fun c => q (st.fresh i (by omega)))
  induction d with
  | @zero i a =>
    have e := eq (i := i) (by omega)
    exact .zero (by rw [e _ (by decide)]; exact a)
  | @succ i _ a _ x =>
    have e := eq (i := i) (by omega)
    exact .succ (by rw [e _ (by decide)]; exact a) (by rw [e _ (by decide)]; exact x)
  | @max i _ _ a _ _ x y =>
    have e := eq (i := i) (by omega)
    exact .max (by rw [e _ (by decide)]; exact a) (by rw [e _ (by decide)]; exact x) (by rw [e _ (by decide)]; exact y)
  | @imax i _ _ a _ _ x y =>
    have e := eq (i := i) (by omega)
    exact .imax (by rw [e _ (by decide)]; exact a) (by rw [e _ (by decide)]; exact x) (by rw [e _ (by decide)]; exact y)
  | @param i _ a b =>
    have e := eq (i := i) (by omega)
    exact .param (by rw [e _ (by decide)]; exact a) (by rw [e _ (by decide)]; exact b)

/-- The counts that `seal` stored. -/
structure BasesKept (p s : State) : Prop where
  pair : s.scalar "pairBase" = p.scalar "pairCount"
  natural : s.scalar "naturalBase" = p.scalar "naturalCount"

theorem bases_keep {p} : ∀ n, Keeps program ("note_node" :: checkNames) (BasesKept p) n :=
  runs_keeps (as := []) (cs := ["pairBase", "naturalBase"]) (sp := [])
    (fun _ _ _ hs h => ⟨(hs _ (by decide)).trans h.pair, (hs _ (by decide)).trans h.natural⟩) (by decide +kernel)
    fun _ hg => by simp at hg

end Lanoda.Shell
