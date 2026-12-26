import Lanoda.Shell.Unfold
namespace Lanoda.Shell
open Kernel

theorem sort_of_spec {R n s i l} {Q : Int → State → Prop} (w : Memo R s) (d : Den s i l)
    (h : ∀ t, Memo R t → Step s t → Holds t (t.scalar "result") (.sort l) → Q 0 t) :
    Runs program n "sort_of" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_sort_of) rfl rfl ?_
    simp [f_sort_of]
    exact memo_node w (.sort d) h

theorem single_level_spec {R n s i l} {Q : Int → State → Prop} (w : Memo R s) (d : Den s i l)
    (h : ∀ t, Memo R t → Step s t → Lists t (t.scalar "result") [l] → Q 0 t) :
    Runs program n "single_level" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_single_level) rfl rfl ?_
    simp [f_single_level]
    exact memo_pair w fun t wt mt p x y => h t wt mt
      (.cons p (by rw [x]; exact mt.grow.level _ _ d) (by rw [y]; exact .nil))

theorem arrow_spec {R n s i j a b} {Q : Int → State → Prop} (w : Memo R s) (ha : Holds s i a)
    (hb : Holds s j b)
    (h : ∀ t, Memo R t → Step s t → Holds t (t.scalar "result") (.pi a b) → Q 0 t) :
    Runs program n "arrow" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_arrow) rfl rfl ?_
    simp [f_arrow]
    exact memo_node w (.pi ha hb) h

theorem variable_spec {R n s} {k : Nat} {Q : Int → State → Prop} (w : Memo R s)
    (h : ∀ t, Memo R t → Step s t → Holds t (t.scalar "result") (.var k) → Q 0 t) :
    Runs program n "variable" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_variable) rfl rfl ?_
    simp [f_variable]
    exact memo_node w .var h

theorem known_term_spec {R n s k p ls} {Q : Int → State → Prop} (w : Memo R s) (d : Lists s p ls)
    (h : ∀ t, Memo R t → Step s t → s.array "knownName" k ≠ 0 →
      Holds t (t.scalar "result") (.const (s.array "knownName" k) ls) → Q 0 t) :
    Runs program n "known_term" [k, p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_known_term) rfl rfl ?_
    simp [f_known_term, binary, truth]
    intros
    exact memo_node w (.const d) fun t a b c => h t a b (by assumption) c

theorem boolean_result_spec {R n s b} {Q : Int → State → Prop} (w : Memo R s)
    (h : ∀ t, Memo R t → Step s t → Holds t (t.scalar "result")
      (.const (s.array "knownName" (if b = 1 then 21 else 22)) []) → Q 0 t) :
    Runs program n "boolean_result" [b] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_boolean_result) rfl rfl ?_
    simp [f_boolean_result, binary, truth]
    by_cases e : b = 1
    · simp only [e, ite_true] at h ⊢
      simp
      exact known_constant_spec w fun t a b _ c => h t a b c
    · simp only [e, ite_false] at h ⊢
      simp
      exact known_constant_spec w fun t a b _ c => h t a b c

/-- Status 0 of `structure_like` means one constructor, no indices, and no recursion. -/
theorem structure_like_spec {n s c} {Q : Int → State → Prop}
    (h : ∀ r, (r = 0 → s.array "constantKind" c = 6 ∧ s.array "inductiveConstructorCount" c = 1 ∧
      s.array "inductiveIndices" c = 0 ∧ s.array "inductiveRecursive" c = 0) → Q r s) :
    Runs program n "structure_like" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_structure_like) rfl rfl ?_
    have no : Q 1 s := h 1 (by omega)
    simp [f_structure_like, binary, truth]
    repeat' first
      | exact no
      | exact h 0 fun _ => ⟨by assumption, by assumption, by assumption, by assumption⟩
      | refine And.intro ?_ ?_
      | intro _

/-- Status 0 of `is_true` means the constructor `Bool.true` with no universe levels. -/
theorem is_true_spec {n s i t} {Q : Int → State → Prop} (hd : Holds s i t)
    (h : ∀ r, (r = 0 → ∃ c, t = .const c [] ∧ s.array "nameKnown" c = 21 ∧
      s.array "constantKind" c = 7) → Q r s) :
    Runs program n "is_true" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_is_true) rfl rfl ?_
    have no : Q 1 s := h 1 (by omega)
    have yes : tagOf s i = 3 → s.array "nameKnown" (s.array "nodeLeft" i) = 21 →
        s.array "constantKind" (s.array "nodeLeft" i) = 7 → s.array "nodeRight" i = 0 → Q 0 s :=
      fun a b c d => h 0 fun _ => by
        obtain ⟨ls, e, x⟩ := hd.const_of a
        exact ⟨_, by rw [e, x.none d], b, c⟩
    simp [f_is_true, binary, truth]
    repeat' first
      | exact no
      | exact yes (by assumption) (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- Status 0 of `is_constructor_application` means a constructor at the head. -/
theorem is_constructor_application_spec {n s i t} {Q : Int → State → Prop} (hs : Core s)
    (hd : Holds s i t) (h : ∀ r j, (r = 0 → ∃ c ls vs, t = applied (.const c ls) vs ∧
      s.array "constantKind" c = 7 ∧ c = s.array "nodeLeft" j) → Q r { s with scalar := set s.scalar "result" j }) :
    Runs program n "is_constructor_application" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_is_constructor_application) rfl rfl ?_
    simp [f_is_constructor_application, binary, truth]
    refine head_of_spec hs hd fun j m vs dm na e => ?_
    have no := h 1 j (by omega)
    have yes : tagOf s j = 3 → s.array "constantKind" (s.array "nodeLeft" j) = 7 →
        Q 0 { s with scalar := set s.scalar "result" j } := fun a b => h 0 j fun _ => by
      obtain ⟨ls, x, _⟩ := dm.const_of a
      exact ⟨_, ls, vs, by rw [← e, x], b, rfl⟩
    simp
    repeat' first
      | exact no
      | exact yes (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- `same_spine_length` changes no state. Its status only selects a strategy. -/
theorem same_spine_length_spec {n s i j} {Q : Int → State → Prop} (h : ∀ r, Q r s) :
    Runs program n "same_spine_length" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_same_spine_length) rfl rfl ?_
    simp [f_same_spine_length, binary, truth]
    refine wp_loop (fun _ u => u = s) rfl ?_
    rintro k f u _ rfl
    simp [binary, truth]
    repeat' first
      | exact h _
      | rfl
      | refine And.intro ?_ ?_
      | intro _

/-- `failed_before` changes no state. A failure only makes the kernel reject more. -/
theorem failed_before_spec {n s i j} {Q : Int → State → Prop} (h : ∀ r, Q r s) :
    Runs program n "failed_before" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_failed_before) rfl rfl ?_
    simp [f_failed_before, binary, truth]
    repeat' first
      | exact h _
      | refine And.intro ?_ ?_
      | intro _

/-- The union of equal terms. `R` relates each term to its parent. -/
def Parents (R : Term → Term → Prop) (s : State) : Prop := ∀ i, s.array "equalParent" i ≠ 0 →
  ∃ a b, Holds s i a ∧ Holds s (s.array "equalParent" i) b ∧ R a b

theorem same_nodes {s t : State} (ar : ∀ a, a ≠ "equalParent" → t.array a = s.array a)
    (sc : ∀ x, x ≠ "result" → t.scalar x = s.scalar x) (hs : Store s) : Grow s t := by
  have fs := frame_store (t := t) hs (sc _ (by decide)) fun x hx =>
    ar x (by rintro rfl; exact absurd hx (by decide))
  refine ⟨fun i l => (fs.2 i l).1, by rw [sc _ (by decide)]; exact Int.le_refl _,
    by rw [sc _ (by decide)]; exact Int.le_refl _, fun a ha i _ => ?_, fun a ha i _ => ?_,
    Unmoved.both ⟨fun a m => ar a (by rintro rfl; simp at m), fun x m => sc x (by rintro rfl; simp at m)⟩⟩
  all_goals
    refine congrFun (ar a ?_) i
    rintro rfl
    exact absurd ha (by decide)

abbrev joined (s : State) (i v : Int) : State where
  scalar := s.scalar
  array := set s.array "equalParent" (setAt (s.array "equalParent") i v)

/-- The real function `find_representative` finds a term that is equal. -/
theorem find_representative_spec {R : Term → Term → Prop} (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c) {n s i t} {Q : Int → State → Prop}
    (hs : Store s) (hp : Parents R s) (hd : Holds s i t)
    (h : ∀ u m, (∀ a, a ≠ "equalParent" → u.array a = s.array a) →
      (∀ x, x ≠ "result" → u.scalar x = s.scalar x) → Parents R u →
      Holds u (u.scalar "result") m → R t m → Q 0 u) :
    Runs program n "find_representative" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_find_representative) rfl rfl ?_
    simp [f_find_representative, binary, truth]
    intros
    refine wp_loop (fun f u => (∀ a, a ≠ "equalParent" → u.array a = s.array a) ∧
      (∀ x, x ≠ "result" → u.scalar x = s.scalar x) ∧ Parents R u ∧
      f "next" = u.array "equalParent" (f "term") ∧ ∃ m, Holds u (f "term") m ∧ R t m)
      ⟨fun _ _ => rfl, fun _ _ => rfl, hp, by simp, t, by simpa using hd, refl t⟩ ?_
    rintro k f u _ ⟨ar, sc, pu, e, m, dm, rm⟩
    simp [binary, truth]
    have su : Store u := (frame_store (t := u) hs (sc _ (by decide)) fun x hx =>
      ar x (by rintro rfl; exact absurd hx (by decide))).1
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · have g : Grow u { u with scalar := set u.scalar "result" (f "term") } :=
        same_nodes (fun _ _ => rfl) (fun x hx => set_other _ hx) su
      refine h _ m ar (fun x hx => (set_other _ hx).trans (sc x hx)) (fun j hj => ?_)
        (by simpa using g.holds dm) rm
      obtain ⟨a, b, x, y, r⟩ := pu j hj
      exact ⟨a, b, g.holds x, g.holds y, r⟩
    · rw [e] at z ⊢
      obtain ⟨a, b, x, y, r⟩ := pu _ z
      obtain rfl := dm.unique x
      intros
      refine ⟨fun z2 => ?_, fun _ => ?_⟩
      · intros
        obtain ⟨b', c, x', y', r'⟩ := pu _ z2
        obtain rfl := y.unique x'
        have g : Grow u (joined u (f "term")
            (u.array "equalParent" (u.array "equalParent" (f "term")))) :=
          same_nodes (fun _ q => set_other _ q) (fun _ _ => rfl) su
        refine ⟨fun a q => (set_other _ q).trans (ar a q), sc, fun j hj => ?_, b, g.holds y,
          trans rm r⟩
        by_cases q : j = f "term"
        · subst q
          exact ⟨m, c, g.holds dm, by simpa [setAt] using g.holds y', trans r r'⟩
        · simp only [set_same, setAt, q, ite_false] at hj ⊢
          obtain ⟨a1, b1, x1, y1, r1⟩ := pu j hj
          exact ⟨a1, b1, g.holds x1, g.holds y1, r1⟩
      · intros
        exact ⟨ar, sc, pu, b, y, trans rm r⟩

/-- `remember` changes only the list of terms with a cache entry. -/
theorem remember_spec {n s i} {Q : Int → State → Prop}
    (h : ∀ t, Outside ["cacheTouched"] ["cacheCount"] s t → Q 0 t) :
    Runs program n "remember" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_remember) rfl rfl ?_
    simp [f_remember, binary, truth]
    repeat' first
      | exact h s ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | exact h _ ⟨fun _ q => set_other _ (by simpa using q), fun _ q => set_other _ (by simpa using q)⟩
      | refine And.intro ?_ ?_
      | intro _

/-- `record_failure` changes only the cache of failures. -/
theorem record_failure_spec {n s i j} {Q : Int → State → Prop}
    (h : ∀ t, Outside ["failureStamp", "failureLeft", "failureRight"] [] s t → Q 0 t) :
    Runs program n "record_failure" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_record_failure) rfl rfl ?_
    simp [f_record_failure, binary, truth]
    repeat' first
      | exact h _ ⟨fun _ q => by simp at q; simp [q], fun _ _ => rfl⟩
      | refine And.intro ?_ ?_
      | intro _

end Lanoda.Shell
