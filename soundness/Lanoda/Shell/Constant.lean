import Lanoda.Shell.Spine
namespace Lanoda.Shell
open Kernel

theorem Names.unique {s p a b} (h : Names s p a) (k : Names s p b) : a = b := by
  induction h generalizing b with
  | nil => exact (k.none rfl).symm
  | cons p d _ ih =>
    obtain ⟨n, ks, rfl, _, e, r⟩ := k.some (by have := p.1; omega)
    rw [ih r]
    congr 1
    omega

theorem inst_param : ∀ l : Level, l.inst Level.param = l := fun l => by
  induction l with
  | zero => rfl
  | succ a x => rw [Level.inst, x]
  | max a b x y => rw [Level.inst, x, y]
  | imax a b x y => rw [Level.inst, x, y]
  | param n => rfl

theorem levels_param (ls) (t : Term) : t.instLevels (assign [] ls) = t := by
  have e : assign [] ls = Level.param := by funext m; simp [assign]
  rw [e]
  induction t with
  | sort l => rw [Term.instLevels, inst_param]
  | const c ls =>
    rw [Term.instLevels]; congr 1
    exact (List.map_congr_left fun l _ => inst_param l).trans (List.map_id _)
  | _ => simp_all [Term.instLevels]

/-- The kernel lets a declaration use this constant. -/
def Visible (s : State) (c : Int) : Prop := s.array "constantJob" c ≠ 0 ∧
  (s.array "constantJob" c < s.scalar "currentDeclaration" ∨
    s.array "constantJob" c = s.scalar "currentDeclaration" ∧
    s.array "constantStage" c ≤ s.scalar "currentStage")

/-- The real function `visible`. -/
theorem visible_spec {n s c} {Q : Int → State → Prop}
    (h : ∀ r, (r = 0 → Visible s c) → Q r s) : Runs program n "visible" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_visible) rfl rfl ?_
    have no := h 1 (by omega)
    have yes : Visible s c → Q 0 s := fun v => h 0 fun _ => v
    unfold Visible at yes
    simp [f_visible, binary, truth]
    intros
    refine ⟨fun _ => no, fun z => ⟨fun l => yes ⟨z, .inl l⟩, fun _ => ⟨fun _ => no, fun e => by
      intros
      exact ⟨fun l => yes ⟨z, .inr ⟨e, l⟩⟩, fun _ => no⟩⟩⟩⟩

/-- The real function `expect_level_count`. -/
theorem expect_level_count_spec {n s p q us ls} {Q : Int → State → Prop} (hn : Names s p us)
    (hl : Lists s q ls) (h : us.length = ls.length → Q 0 s) :
    Runs program n "expect_level_count" [p, q] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_level_count) rfl rfl ?_
    simp [f_expect_level_count, binary, truth]
    refine wp_loop (fun f u => u = s ∧ ∃ xs ys, Names s (f "names") xs ∧ Lists s (f "levels") ys ∧
      (xs.length = ys.length → us.length = ls.length))
      ⟨rfl, us, ls, by simpa using hn, by simpa using hl, id⟩ ?_
    rintro k f u _ ⟨rfl, xs, ys, nx, ly, e⟩
    simp [binary, truth]
    refine ⟨fun z y => h (e ?_), fun z => ⟨fun y x => absurd (x.trans y) z, fun y => ?_⟩⟩
    · rw [nx.none z, ly.none (y.symm.trans z)]; rfl
    · obtain ⟨_, ks, rfl, _, _, nr⟩ := nx.some z
      obtain ⟨_, ms, rfl, _, _, lr⟩ := ly.some y
      intros
      exact ⟨ks, nr, ms, lr, fun q => e (by simp [q])⟩

theorem closed_scoped (us) : ∀ {l : Level}, Closed l → l.Scoped us
  | .zero, _ => trivial
  | .succ a, h => closed_scoped us (l := a) h
  | .max _ _, h => ⟨closed_scoped us h.1, closed_scoped us h.2⟩
  | .imax _ _, h => ⟨closed_scoped us h.1, closed_scoped us h.2⟩

/-- The real function `scope_level` accepts only levels with active parameters. -/
theorem scope_level_spec {us} : ∀ {n s i l} {Q : Int → State → Prop}, Store s →
    (∀ m : Nat, s.array "activeLevel" m = s.scalar "currentDeclaration" → m ∈ us) → Den s i l →
    (l.Scoped us → Q 0 s) → Runs program n "scope_level" [i] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i l Q hs act hd h
    refine runs_succ (k := f_scope_level) rfl rfl ?_
    simp [f_scope_level, binary, truth]
    intros
    refine ⟨fun z => h (closed_scoped us (closed_of_open hs hd z)), fun _ => ?_⟩
    intros
    cases hd with
    | zero t => exact absurd (hs.plain i t) (by assumption)
    | param t e =>
      refine ⟨fun _ => ?_, fun z => absurd t z⟩
      intros
      refine h (act _ ?_)
      rw [← e]; assumption
    | succ t x =>
      refine ⟨fun z => by omega, fun _ => ?_⟩
      intros
      refine ih hs act x fun a => ?_
      intros
      exact ⟨fun z => absurd t z, fun _ => h a⟩
    | max t x y =>
      refine ⟨fun z => by omega, fun _ => ?_⟩
      intros
      refine ih hs act x fun a => ?_
      intros
      refine ⟨fun _ => ?_, fun z => by omega⟩
      intros
      exact ih hs act y fun b => h ⟨a, b⟩
    | imax t x y =>
      refine ⟨fun z => by omega, fun _ => ?_⟩
      intros
      refine ih hs act x fun a => ?_
      intros
      refine ⟨fun _ => ?_, fun z => by omega⟩
      intros
      exact ih hs act y fun b => h ⟨a, b⟩

/-- The real function `known_constant`. -/
theorem known_constant_spec {R n s k} {Q : Int → State → Prop} (w : Memo R s)
    (h : ∀ t, Memo R t → Step s t → Visible s (s.array "knownName" k) →
      Holds t (t.scalar "result") (.const (s.array "knownName" k) []) → Q 0 t) :
    Runs program n "known_constant" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_known_constant) rfl rfl ?_
    simp [f_known_constant, binary, truth]
    intros
    refine visible_spec fun r v => ?_
    intros
    exact memo_node w (.const .nil) fun t wt mt ht => h t wt mt (v (by assumption)) ht

/-- The entry of a constant. `field` is `constantType` or `constantValue`. -/
structure Entry (s : State) (field : String) (c : Int) (us : List Nat) (t : Term) : Prop where
  names : Names s (s.array "constantLevels" c) us
  nodup : us.Nodup
  holds : Holds s (s.array field c) t

/-- The conditions for a universe substitution. -/
structure Calm (s : State) : Prop where
  core : Core s
  tables : Tables s
  zeroed : Zeroed s
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"
  epoch : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62

/-- The real function `constant_type` gives the type in the rule for constants. -/
theorem constant_type_spec {n s c q us ls t} {Q : Int → State → Prop} (w : Calm s)
    (e : Entry s "constantType" c us t) (hl : Lists s q ls)
    (h : ∀ u m, Kept s u → Zeroed u → Visible s c → us.length = ls.length →
      Holds u (u.scalar "result") m → Like m (t.instLevels (assign us ls)) → Q 0 u) :
    Runs program n "constant_type" [c, q] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_constant_type) rfl rfl ?_
    simp [f_constant_type, binary, truth]
    refine visible_spec fun r v => ?_
    intro z
    intros
    refine expect_level_count_spec e.names hl fun len => ?_
    intros
    refine ⟨fun z2 => ?_, fun _ => ?_⟩
    · have k := kept_result (i := s.array "constantType" c) w.core w.tables w.stamps
      intros
      refine h _ t k w.zeroed (v z) len (by simpa using k.grow.holds e.holds) ?_
      rw [e.names.none z2, levels_param]
      exact .refl _
    · intros
      exact instantiate_universes_spec w.core w.tables w.zeroed e.holds e.names hl e.nodup w.stamps
        w.epoch fun u m k zu hu l => h u m k zu (v z) len hu l

def unfoldNames : List String := ["unfoldStamp", "unfoldName", "unfoldLevels", "unfoldResult"]

/-- Each current entry of the unfold cache is correct. -/
def Unfolded (s : State) : Prop := ∀ i, s.array "unfoldStamp" i = s.scalar "failureEpoch" →
  ∃ us ls v m, Entry s "constantValue" (s.array "unfoldName" i) us v ∧
    Lists s (s.array "unfoldLevels" i) ls ∧ Holds s (s.array "unfoldResult" i) m ∧
    Like m (v.instLevels (assign us ls))

theorem Entry.grow {s t f c us m} (e : Entry s f c us m) (g : Grow s t)
    (h1 : t.array "constantLevels" = s.array "constantLevels") (h2 : t.array f = s.array f) :
    Entry t f c us m :=
  ⟨by rw [h1]; exact e.names.grow g, e.nodup, by rw [h2]; exact g.holds e.holds⟩

/-- The state after `constant_value`. -/
structure Unfolding (s t : State) (m : Term) : Prop where
  calm : Core t ∧ Tables t ∧ Zeroed t
  grow : Grow s t
  outside : Outside (unfoldNames ++ storeNames)
    (storeCounts ++ ["walkEpoch", "walkBase", "walkCount", "walkLevel"]) s t
  stamps : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + 1
  cache : Unfolded t
  holds : Holds t (t.scalar "result") m

def remembered (s : State) (i c q : Int) : State where
  scalar := s.scalar
  array := set (set (set (set s.array "unfoldStamp" (setAt (s.array "unfoldStamp") i
    (s.scalar "failureEpoch"))) "unfoldName" (setAt (s.array "unfoldName") i c)) "unfoldLevels"
    (setAt (s.array "unfoldLevels") i q)) "unfoldResult"
    (setAt (s.array "unfoldResult") i (s.scalar "result"))

theorem unfold_keep {s t u m} (h : Unfolding s t m) (g : Grow t u)
    (ar : ∀ a, a ∉ unfoldNames → u.array a = t.array a) (sc : u.scalar = t.scalar)
    (c : Unfolded u) : Unfolding s u m := by
  have fs := frame_store (t := u) h.calm.1.levels (by rw [sc]) fun x hx => ar x (by
    intro k; revert hx k; simp [levelArrays, unfoldNames]; rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)
  have hs := h.calm.1
  have ht := h.calm.2.1
  have lv : ∀ i, Live u i → Live t i := fun i x => by rwa [Live, sc] at x
  have pr : ∀ i, Paired u i → Paired t i := fun i x => by rwa [Paired, sc] at x
  refine ⟨⟨⟨fs.1, by rw [sc]; exact hs.nodeCount, by rw [sc]; exact hs.pairCount,
    fun i x => ?_, by rw [sc, ar _ (by decide)]; exact hs.clean,
    by rw [ar _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [ar _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [ar _ (by decide), sc]; exact fun k a b => g.slot (ht.next k a b),
      by rw [ar _ (by decide), sc]; exact ht.loading, by rw [sc]; exact ht.base⟩,
    fun x => by rw [ar _ (by decide)]; exact h.calm.2.2 x⟩, h.grow.trans g,
    ⟨fun a k => (ar a fun q => k (by simp [q])).trans (h.outside.arrays a k),
      fun x k => by rw [sc]; exact h.outside.scalars x k⟩,
    by rw [ar _ (by decide), sc]; exact h.stamps, by rw [sc]; exact h.epoch, c,
    by rw [sc]; exact g.holds h.holds⟩
  obtain ⟨k, d, f⟩ := hs.facts i (lv i x)
  exact ⟨k, g.holds d, g.facts (lv i x) f⟩

theorem remembered_outside (s i c q) : ∀ a, a ∉ unfoldNames →
    (remembered s i c q).array a = s.array a := fun a h => by
  simp only [unfoldNames, List.mem_cons, not_or] at h
  simp [remembered, h.1, h.2.1, h.2.2.1, h.2.2.2.1]

theorem remembered_grow {s i c q} (hs : Store s) : Grow s (remembered s i c q) := by
  have ar := remembered_outside s i c q
  have ne : ∀ x ∈ levelArrays, x ∉ unfoldNames := by decide
  have fs := frame_store (t := remembered s i c q) hs rfl fun x hx => ar x (ne x hx)
  refine ⟨fun i l => (fs.2 i l).1, Int.le_refl _, Int.le_refl _, fun a ha j _ => ?_,
    fun a ha j _ => ?_, (Unmoved.apart (cs := []) ar fun x _ => rfl).both⟩
  all_goals
    refine congrFun (ar a fun k => ?_) j
    simp only [unfoldNames, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl | rfl <;> simp at ha

/-- The real function `constant_value` gives the value in the delta rule. -/
theorem constant_value_spec {n s c q us ls t} {Q : Int → State → Prop} (w : Calm s)
    (hu : Unfolded s) (e : Entry s "constantValue" c us t) (hl : Lists s q ls)
    (h : ∀ u m, Unfolding s u m → Like m (t.instLevels (assign us ls)) → Q 0 u) :
    Runs program n "constant_value" [c, q] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_constant_value) rfl rfl ?_
    have carry : ∀ {u}, Kept s u → Unfolded u := fun {u} k i hi => by
      rw [k.outside.arrays "unfoldStamp" (by decide), k.outside.scalars "failureEpoch" (by decide)] at hi
      obtain ⟨us, ls, v, m, a, b, x, l⟩ := hu i hi
      refine ⟨us, ls, v, m, ?_, ?_, ?_, l⟩
      · rw [k.outside.arrays "unfoldName" (by decide)]
        exact a.grow k.grow (k.outside.arrays _ (by decide)) (k.outside.arrays _ (by decide))
      · rw [k.outside.arrays "unfoldLevels" (by decide)]; exact k.grow.lists b
      · rw [k.outside.arrays "unfoldResult" (by decide)]; exact k.grow.holds x
    have wide : ∀ {u m}, Kept s u → Zeroed u → Holds u (u.scalar "result") m → Unfolding s u m :=
      fun k z x => ⟨⟨k.core, k.tables, z⟩, k.grow,
        ⟨fun a m => k.outside.arrays a fun y => m (List.mem_append_right _ y), k.outside.scalars⟩,
        k.stamps, k.epoch, carry k, x⟩
    have still : ∀ {i m}, Holds s i m → Like m (t.instLevels (assign us ls)) →
        Q 0 { s with scalar := set s.scalar "result" i } := fun {i m} x l => by
      have k := kept_result (i := i) w.core w.tables w.stamps
      exact h _ m (wide k w.zeroed (by simpa using k.grow.holds x)) l
    simp [f_constant_value, binary, truth]
    intros
    refine ⟨fun z => ?_, fun _ => ?_⟩
    · intros
      refine still e.holds ?_
      rw [e.names.none z, levels_param]; exact .refl _
    · generalize bits (· &&& ·) _ 65535 = i
      have hit : s.array "unfoldStamp" i = s.scalar "failureEpoch" → s.array "unfoldName" i = c →
          s.array "unfoldLevels" i = q →
          Q 0 { s with scalar := set s.scalar "result" (s.array "unfoldResult" i) } := by
        intro a b x
        obtain ⟨us', ls', v, m, y1, y2, y3, y4⟩ := hu i a
        rw [b] at y1; rw [x] at y2
        obtain rfl := y1.names.unique e.names
        obtain rfl := y2.unique hl
        obtain rfl := y1.holds.unique e.holds
        exact still y3 y4
      have miss : Runs program n "instantiate_universes" [s.array "constantValue" c,
          s.array "constantLevels" c, q] s fun _ u => Q 0 (remembered u i c q) := by
        refine instantiate_universes_spec w.core w.tables w.zeroed e.holds e.names hl e.nodup
          w.stamps w.epoch fun u m k zu du l => ?_
        have g := remembered_grow (i := i) (c := c) (q := q) k.core.levels
        have cu := carry k
        refine h _ m (unfold_keep (wide k zu du) g (remembered_outside _ _ _ _) rfl fun j hj => ?_) l
        by_cases x : j = i
        · subst x
          refine ⟨us, ls, t, m, ?_, ?_, ?_, l⟩
          · have := e.grow (k.grow.trans g) (t := remembered u j c q)
              ((remembered_outside u j c q _ (by decide)).trans (k.outside.arrays _ (by decide)))
              ((remembered_outside u j c q _ (by decide)).trans (k.outside.arrays _ (by decide)))
            simpa [remembered, setAt] using this
          · simpa [remembered, setAt] using (k.grow.trans g).lists hl
          · simpa [remembered, setAt] using g.holds du
        · have hj' : u.array "unfoldStamp" j = u.scalar "failureEpoch" := by
            simpa [remembered, setAt, x] using hj
          obtain ⟨us', ls', v, m', y1, y2, y3, y4⟩ := cu j hj'
          refine ⟨us', ls', v, m', ?_, ?_, ?_, y4⟩
          · have := y1.grow g (remembered_outside u i c q _ (by decide))
              (remembered_outside u i c q _ (by decide))
            simpa [remembered, setAt, x] using this
          · simpa [remembered, setAt, x] using g.lists y2
          · simpa [remembered, setAt, x] using g.holds y3
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact miss.mono fun _ _ x => by intros; exact x
        | refine And.intro ?_ ?_
        | intro _

end Lanoda.Shell
