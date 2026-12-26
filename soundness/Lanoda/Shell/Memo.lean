import Lanoda.Shell.TermInst
namespace Lanoda.Shell
open Kernel

def storeNames : List String := nodeNames ++ pairNames ++ walkNames ++ levelArrays
def storeCounts : List String := ["result", "nodeCount", "pairCount", "levelCount"]

/-- A step that only adds to the stores or changes the cache. -/
structure Step (s t : State) : Prop where
  grow : Grow s t
  outside : Outside storeNames storeCounts s t

theorem Step.refl (s) : Step s s := ⟨.refl s, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Step.trans {s t u} (h : Step s t) (k : Step t u) : Step s u :=
  ⟨h.grow.trans k.grow, fun a m => (k.outside.arrays a m).trans (h.outside.arrays a m),
    fun a m => (k.outside.scalars a m).trans (h.outside.scalars a m)⟩

theorem Moved.step {s t} (h : Moved s t) : Step s t := by
  refine ⟨h.grow, fun a k => h.outside.arrays a fun x => k (List.mem_append_left _ x),
    fun a k => h.outside.scalars a fun x => k ?_⟩
  simp only [storeCounts, List.mem_cons, List.not_mem_nil, or_false] at x ⊢
  rcases x with rfl | rfl | rfl <;> simp

structure Memo (R : Term → Nat → Term → Prop) (s : State) : Prop where
  core : Core s
  tables : Tables s
  cache : ∀ c, s.array "walkStamp" c = s.scalar "walkEpoch" → ∃ (t : Term) (k : Nat) (m : Term),
    Holds s (s.array "walkKey" c) t ∧ s.array "walkOffset" c = k ∧
      Holds s (s.array "walkResult" c) m ∧ R t k m
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"

theorem Memo.keep {R s t} (w : Memo R s) (c : Core t) (b : Tables t) (m : Step s t)
    (h : ∀ a ∈ walkNames, t.array a = s.array a) : Memo R t := by
  refine ⟨c, b, fun x hx => ?_,
    by rw [h _ (by decide), m.outside.scalars _ (by decide)]; exact w.stamps⟩
  rw [h _ (by decide), m.outside.scalars _ (by decide)] at hx
  obtain ⟨r, k, q, x1, x2, x3, x4⟩ := w.cache x hx
  exact ⟨r, k, q, by rw [h _ (by decide)]; exact m.grow.holds x1,
    by rw [h _ (by decide)]; exact x2, by rw [h _ (by decide)]; exact m.grow.holds x3, x4⟩

theorem memo_node {R n s j l r m} {Q : Int → State → Prop} (w : Memo R s) (c : Cell s j l r m)
    (h : ∀ u, Memo R u → Step s u → Holds u (u.scalar "result") m → Q 0 u) :
    Runs program n "make_node" [j, l, r] s Q :=
  make_node_spec w.core w.tables c fun u k => h u (w.keep k.core k.tables k.moved.step
    fun a ha => k.outside.arrays a (by
      simp only [walkNames, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> decide)) k.moved.step k.holds

theorem memo_pair {R n s l r} {Q : Int → State → Prop} (w : Memo R s)
    (h : ∀ t, Memo R t → Step s t → Paired t (t.scalar "result") →
      t.array "pairFirst" (t.scalar "result") = l →
      t.array "pairSecond" (t.scalar "result") = r → Q 0 t) :
    Runs program n "make_pair" [l, r] s Q :=
  pair_step w.core w.tables fun t c b m k p x y => h t (w.keep c b m.step k) m.step p x y

theorem memo_let {R n s a b c t v m} {Q : Int → State → Prop} (w : Memo R s)
    (ha : Holds s a t) (hb : Holds s b v) (hc : Holds s c m)
    (h : ∀ u, Memo R u → Step s u → Holds u (u.scalar "result") (.letE t v m) → Q 0 u) :
    Runs program n "make_let" [a, b, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_let) rfl rfl ?_
    simp [f_make_let]
    refine memo_pair w fun u wu mu p x y => ?_
    refine memo_node wu (.letE (mu.grow.holds ha) p (by rw [x]; exact mu.grow.holds hb)
      (by rw [y]; exact mu.grow.holds hc)) fun z wz mz hz => ?_
    exact h z wz (mu.trans mz) hz

theorem Memo.record {R u c i t m} {k : Nat} (w : Memo R u) (hi : Holds u i t)
    (hr : Holds u (u.scalar "result") m) (r : R t k m) :
    Memo R (cached u c i k) ∧ Step u (cached u c i k) := by
  have ar : ∀ a, a ∉ walkNames → (cached u c i k).array a = u.array a := fun a ha => by
    simp only [walkNames, List.mem_cons, not_or] at ha
    simp [cached, set, ha]
  obtain ⟨x, y, mv⟩ := carry (u := cached u c i k) w.core w.tables rfl ar
  refine ⟨⟨x, y, fun q hq => ?_, fun q => ?_⟩, mv.step⟩
  rotate_left
  · have := w.stamps q
    simp only [cached, set_same, set_other, ne_eq, String.reduceEq, not_false_eq_true, setAt]
    split <;> omega
  by_cases e : q = c
  · subst e
    exact ⟨t, k, m, by simpa [cached, setAt] using mv.grow.holds hi,
      by simp [cached, setAt], by simpa [cached, setAt] using mv.grow.holds hr, r⟩
  · simp only [cached, set_same, set_other, ne_eq, String.reduceEq, not_false_eq_true,
      setAt, e, ite_false] at hq
    obtain ⟨r, l, q', a, b, d, f⟩ := w.cache q hq
    exact ⟨r, l, q', by simpa [cached, setAt, e] using mv.grow.holds a,
      by simpa [cached, setAt, e] using b,
      by simpa [cached, setAt, e] using mv.grow.holds d, f⟩

theorem Memo.result {R s i} (w : Memo R s) :
    Memo R { s with scalar := set s.scalar "result" i } ∧
      Step s { s with scalar := set s.scalar "result" i } := by
  have g : Grow s { s with scalar := set s.scalar "result" i } :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" i, s.array⟩) rfl d,
      Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  have m : Step s { s with scalar := set s.scalar "result" i } :=
    ⟨g, fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e, storeCounts])⟩
  exact ⟨w.keep (w.core.scalars (w.core.levels.scalar (by decide)) rfl rfl)
    ⟨fun h => g.slot (w.tables.permanent h), fun h => g.slot (w.tables.head h),
      fun k a b => g.slot (w.tables.next k a b), w.tables.loading, w.tables.base⟩ m
    fun _ _ => rfl, m⟩

theorem Built.outside {s t l} (b : Built s t l) : Outside storeNames storeCounts s t := by
  refine ⟨fun a m => b.ext.arrays a fun x => m (List.mem_append_right _ x), fun x m => ?_⟩
  by_cases e : x = "fuel"
  · rw [e, b.fuel]
  · refine b.ext.scalars x fun y => m ?_
    simp only [levelScalars, List.mem_cons, List.not_mem_nil, or_false] at y
    rcases y with rfl | rfl | rfl
    · decide
    · decide
    · exact absurd rfl e

/-- A new universe level keeps the terms. -/
theorem Built.kept {s t l} (b : Built s t l) (hs : Core s) (ht : Tables s) :
    Core t ∧ Tables t ∧ Step s t := by
  have sc := fun x hx => b.outside.scalars x hx
  have ar : ∀ a, a ∉ levelArrays → t.array a = s.array a := b.ext.arrays
  have n1 : t.scalar "nodeCount" = s.scalar "nodeCount" := b.ext.scalars _ (by decide)
  have n2 : t.scalar "pairCount" = s.scalar "pairCount" := b.ext.scalars _ (by decide)
  have g : Grow s t := by
    refine ⟨b.ext.keep, Int.le_of_eq n1.symm, Int.le_of_eq n2.symm, fun a ha i _ => ?_,
      fun a ha i _ => ?_, (Unmoved.apart ar b.ext.scalars).both⟩
    all_goals
      refine congrFun (ar a ?_) i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases ha with rfl | rfl | rfl <;> decide
  have lv : ∀ i, Live t i → Live s i := fun i x => by rwa [Live, n1] at x
  have pr : ∀ i, Paired t i → Paired s i := fun i x => by rwa [Paired, n2] at x
  have m : Step s t := ⟨g, b.outside⟩
  refine ⟨⟨b.store, by rw [n1]; exact hs.nodeCount, by rw [n2]; exact hs.pairCount,
    fun i x => ?_, by rw [n1, ar _ (by decide)]; exact hs.clean,
    by rw [ar _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [ar _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [ar _ (by decide), n1, sc _ (by decide)]; exact fun k a b => g.slot (ht.next k a b),
      by rw [ar _ (by decide), sc _ (by decide)]; exact ht.loading,
      by rw [n1, sc _ (by decide)]; exact ht.base⟩, m⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

/-- A new universe level keeps the terms and the cache. -/
theorem Built.memo {R s t l} (b : Built s t l) (w : Memo R s) : Memo R t ∧ Step s t := by
  obtain ⟨x, y, m⟩ := b.kept w.core w.tables
  refine ⟨w.keep x y m fun a ha => b.ext.arrays a ?_, m⟩
  · simp only [walkNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

end Lanoda.Shell
