import Lanoda.Shell.TermNote
namespace Lanoda.Shell
open Kernel

theorem note_node_spec {n s j l r m} {Q : Int → State → Prop} (hs : Core s) (c : Cell s j l r m)
    (h : ∀ o, (o = 0 ∧ m.Plain ∨ o = 16) → m.bound ≤ 65535 → m.top ≤ 65535 → m.Scoped →
      s.scalar "nodeCount" < 536870912 →
      Q 0 (written s (s.scalar "nodeCount") (j + o) l r m.bound m.top)) :
    Runs program n "note_node" [s.scalar "nodeCount", j, l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_note_node) rfl rfl ?_
    change Wp _ _ (.seq (.setLoc "bound" (.lit 0)) (.seq (.setLoc "free" (.lit 0))
      (.seq (.setLoc "open" (.lit 0)) (.seq (.setLoc "value" (.lit 0)) (.seq (.setLoc "body" (.lit 0))
        (.seq noteHead noteTail)))))) _ _ _
    have hj : 0 ≤ j ∧ j < 16 := by cases c <;> decide
    simp only [wp_seq, wp_setLoc, ev_lit, forall_const, ne_eq, not_true_eq_false, false_implies, and_true]
    refine Wp.mono (note_head hs c ?a ?b ?c ?d ?e ?f) ?g
    case g =>
      rintro r' g t ⟨rfl, rfl, k⟩
      have tail := note_tail (n := n) (Q := fun r _ s' => match r with
        | .ret v => Q v s'
        | .next => Q 1 s'
        | _ => True) hs (by simp) (by simpa using hj) k
        (fun o a b w c e => by simpa using h o a b w c e)
      simp
      exact Wp.mono tail fun r _ _ x => by cases r <;> exact x
    all_goals simp

def Slot (s : State) (v : Int) : Prop := v = 0 ∨ Live s v

structure Tables (s : State) : Prop where
  permanent : ∀ h, Slot s (s.array "permanentTable" h)
  head : ∀ h, Slot s (s.array "temporaryHead" h)
  next : ∀ k, 0 ≤ k → k < s.scalar "nodeCount" - s.scalar "temporaryBase" →
    Slot s (s.array "temporaryNext" k)
  loading : s.scalar "loading" = 1 → ∀ k, s.array "temporaryNext" k = 0
  base : 0 ≤ s.scalar "temporaryBase" ∧ s.scalar "temporaryBase" ≤ s.scalar "nodeCount" ∧
    s.scalar "nodeCount" ≤ 536870912

def tableNames : List String := ["permanentTable", "temporaryHead", "temporaryNext"]
def nodeNames : List String :=
  ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"] ++ tableNames

structure Made (s t : State) (m : Term) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  outside : Outside nodeNames ["result", "nodeCount"] s t
  holds : Holds t (t.scalar "result") m

theorem Grow.slot {s t v} (g : Grow s t) (h : Slot s v) : Slot t v := h.imp id g.live

theorem cell_hit {s j l r m c} (hs : Core s) (ht : Tables s) (cell : Cell s j l r m)
    (v : Live s c) (e : tagOf s c = j) (el : s.array "nodeLeft" c = l)
    (er : s.array "nodeRight" c = r) :
    Made s { s with scalar := set s.scalar "result" c } m := by
  have g : Grow s { s with scalar := set s.scalar "result" c } :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" c, s.array⟩) rfl d,
      Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  refine ⟨hs.scalars (hs.levels.scalar (by decide)) rfl rfl, ⟨fun h => g.slot (ht.permanent h),
    fun h => g.slot (ht.head h), fun k a b => g.slot (ht.next k a b), ht.loading, ht.base⟩, g,
    ⟨fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e])⟩, ?_⟩
  simpa using g.holds (cell.holds (.refl s) v e el er)

theorem Cell.height {s j l r m} (hs : Core s) (c : Cell s j l r m) :
    (m.height : Int) ≤ s.scalar "nodeCount" := by
  have n := hs.nodeCount
  have low : ∀ {i t}, Holds s i t → (t.height : Int) + 1 ≤ s.scalar "nodeCount" := fun d => by
    have := (hs.of d).height
    have := d.live.2
    omega
  cases c with
  | app x y | lam x y | pi x y =>
    have := low x; have := low y; simp only [Term.height]; omega
  | letE x _ y z =>
    have := low x; have := low y; have := low z; simp only [Term.height]; omega
  | proj x _ _ => have := low x; simp only [Term.height]; omega
  | free x => have := low x; simp only [Term.height]; omega
  | _ => simp only [Term.height]; omega

/-- The state after the kernel writes a new node. `u` has the new table entries. -/
theorem cell_new {s u j l r m o} (hs : Core s) (cell : Cell s j l r m)
    (us : u.scalar = s.scalar) (ua : ∀ a, a ∉ tableNames → u.array a = s.array a)
    (perm : ∀ h, Slot s (u.array "permanentTable" h) ∨
      u.array "permanentTable" h = s.scalar "nodeCount")
    (head : ∀ h, Slot s (u.array "temporaryHead" h) ∨
      u.array "temporaryHead" h = s.scalar "nodeCount")
    (next : ∀ k, 0 ≤ k → k ≤ s.scalar "nodeCount" - s.scalar "temporaryBase" →
      Slot s (u.array "temporaryNext" k) ∨ u.array "temporaryNext" k = s.scalar "nodeCount")
    (ho : o = 0 ∧ m.Plain ∨ o = 16) (small : m.bound ≤ 65535) (high : m.top ≤ 65535) (nest : m.Scoped)
    (load : s.scalar "loading" = 1 → ∀ k, u.array "temporaryNext" k = 0)
    (base : 0 ≤ s.scalar "temporaryBase" ∧ s.scalar "temporaryBase" ≤ s.scalar "nodeCount")
    (fits : s.scalar "nodeCount" < 536870912) :
    Made s { written u (s.scalar "nodeCount") (j + o) l r m.bound m.top with
      scalar := set (set s.scalar "result" (s.scalar "nodeCount")) "nodeCount"
        (wrap (s.scalar "nodeCount" + 1)) } m := by
  have n1 := hs.nodeCount
  have p1 := hs.pairCount
  have hw : wrap (s.scalar "nodeCount" + 1) = s.scalar "nodeCount" + 1 :=
    wrap_small (by omega) (by omega)
  have hj : 0 ≤ j ∧ j < 16 := by cases cell <;> decide
  rw [hw]
  generalize ht : State.mk _ _ = t
  have ts := congrArg State.scalar ht.symm
  have ta := congrArg State.array ht.symm
  simp only [written] at ts ta
  have same : ∀ a, a ∉ nodeNames → t.array a = s.array a := by
    intro a ha
    simp only [nodeNames, List.mem_append, not_or, List.mem_cons] at ha
    rw [← ua a ha.2, ta]
    simp [set, ha.1]
  have fs := frame_store (t := t) hs.levels (by simp [ts]) (by
    intro x hx
    refine same x fun k => ?_
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd k (by decide))
  have c1 : t.scalar "nodeCount" = s.scalar "nodeCount" + 1 := by simp [ts]
  have c2 : t.scalar "pairCount" = s.scalar "pairCount" := by simp [ts]
  have c3 : t.scalar "result" = s.scalar "nodeCount" := by simp [ts]
  have c4 : t.scalar "temporaryBase" = s.scalar "temporaryBase" := by simp [ts]
  have at1 : t.array "nodeTag" = setAt (s.array "nodeTag") (s.scalar "nodeCount") (j + o) := by
    simp [ta, ua "nodeTag" (by decide)]
  have at2 : t.array "nodeLeft" = setAt (s.array "nodeLeft") (s.scalar "nodeCount") l := by
    simp [ta, ua "nodeLeft" (by decide)]
  have at3 : t.array "nodeRight" = setAt (s.array "nodeRight") (s.scalar "nodeCount") r := by
    simp [ta, ua "nodeRight" (by decide)]
  have at4 : t.array "nodeBound" = setAt (s.array "nodeBound") (s.scalar "nodeCount") m.bound := by
    simp [ta, ua "nodeBound" (by decide)]
  have at5 : t.array "nodeFree" = setAt (s.array "nodeFree") (s.scalar "nodeCount") m.top := by
    simp [ta, ua "nodeFree" (by decide)]
  have g : Grow s t := by
    refine ⟨fun i l => (fs.2 i l).1, by omega, by omega, ?_, ?_, Unmoved.both (.of (by simp [ta]; exact ua _ (by decide)) (by simp [ta]; exact ua _ (by decide)) (by simp [ta]; exact ua _ (by decide)) (by simp [ta]; exact ua _ (by decide)) (by simp [ta]; exact ua _ (by decide)) (by simp [ts]) (by simp [ts]))⟩
    · intro a ha i x
      have : i ≠ s.scalar "nodeCount" := by have := x.2; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [at1, at2, at3, at4, at5, setAt, this]
    · intro a ha i x
      refine congrFun (same a fun k => ?_) i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact absurd k (by decide)
  have new : Live t (s.scalar "nodeCount") := ⟨n1, by omega⟩
  have it : Holds t (s.scalar "nodeCount") m := cell.holds g new
    (by simp only [tagOf, at1, setAt, ite_true]; exact low_bits hj (ho.imp And.left id))
    (by simp [at2, setAt]) (by simp [at3, setAt])
  have sl : ∀ {v}, Slot s v ∨ v = s.scalar "nodeCount" → Slot t v := by
    rintro v (h | rfl)
    · exact g.slot h
    · exact .inr new
  refine ⟨⟨fs.1, by omega, by omega, fun i x => ?_, fun i x => ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, by omega⟩, g,
    ⟨same, fun x hx => ?_⟩, by rw [c3]; exact it⟩
  · by_cases e : i = s.scalar "nodeCount"
    · subst e
      refine ⟨m, it, by simp [at4, setAt], by simp [at5, setAt], ?_, ?_, ?_, small, nest, cell.height hs, high⟩
      · simp only [at1, setAt, ite_true]; omega
      · simp only [at1, setAt, ite_true]
        have : j ≤ 11 := by cases cell <;> decide
        omega
      · simp only [at1, setAt, ite_true]
        intro z
        exact (ho.resolve_right (by omega)).2
    · have v : Live s i := ⟨x.1, by have := x.2; omega⟩
      obtain ⟨k, d, f⟩ := hs.facts i v
      exact ⟨k, g.holds d, g.facts v f⟩
  · have : i ≠ s.scalar "nodeCount" := by omega
    simp only [at5, setAt, this, ite_false]
    exact hs.clean i (by omega)
  · rw [same _ (by decide)]; exact fun h => (hs.pairHead h).imp id g.paired
  · rw [same _ (by decide)]
    exact fun p x => (hs.pairNext p ⟨x.1, by have := x.2; omega⟩).imp id g.paired
  · intro h; have := sl (perm h); simpa [ta] using this
  · intro h; have := sl (head h); simpa [ta] using this
  · intro k a b; have := sl (next k a (by omega)); simpa [ta] using this
  · intro z k; have := load (by simpa [ts] using z) k; simpa [ta] using this
  · simp only [List.mem_cons, not_or] at hx; simp [ts, set, hx]

def makeSearch : Stmt := match f_make_node.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq a _))))) => a
  | _ => .skip
def makeTable : Stmt := match f_make_node.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq b _)))))) => b
  | _ => .skip
def makeFinish : Stmt := match f_make_node.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ c)))))) => c
  | _ => .skip

structure Locals (f : Frame) (j l r : Int) : Prop where
  tag : f "tag" = j
  left : f "left" = l
  right : f "right" = r

structure Filled (s u : State) : Prop where
  scalar : u.scalar = s.scalar
  array : ∀ a, a ∉ tableNames → u.array a = s.array a
  permanent : ∀ h, Slot s (u.array "permanentTable" h) ∨
    u.array "permanentTable" h = s.scalar "nodeCount"
  head : ∀ h, Slot s (u.array "temporaryHead" h) ∨
    u.array "temporaryHead" h = s.scalar "nodeCount"
  next : ∀ k, 0 ≤ k → k ≤ s.scalar "nodeCount" - s.scalar "temporaryBase" →
    Slot s (u.array "temporaryNext" k) ∨ u.array "temporaryNext" k = s.scalar "nodeCount"
  loading : s.scalar "loading" = 1 → ∀ k, u.array "temporaryNext" k = 0

theorem Filled.grow {s u} (h : Filled s u) (hs : Core s) : Grow s u := by
  have fs := frame_store (t := u) hs.levels (by rw [h.scalar]) fun x hx => h.array x (by
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨fun i l => (fs.2 i l).1, by rw [h.scalar]; exact Int.le_refl _,
    by rw [h.scalar]; exact Int.le_refl _, fun a ha i _ => ?_, fun a ha i _ => ?_,
    (Unmoved.apart (cs := []) h.array fun x _ => by rw [h.scalar]).both⟩
  all_goals
    refine congrFun (h.array a ?_) i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  · rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases ha with rfl | rfl | rfl <;> decide

theorem Filled.core {s u} (h : Filled s u) (hs : Core s) : Core u := by
  have fs := frame_store (t := u) hs.levels (by rw [h.scalar]) fun x hx => h.array x (by
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have g := h.grow hs
  have lv : ∀ i, Live u i → Live s i := fun i x => by rwa [Live, h.scalar] at x
  have pr : ∀ i, Paired u i → Paired s i := fun i x => by rwa [Paired, h.scalar] at x
  refine ⟨fs.1, by rw [h.scalar]; exact hs.nodeCount, by rw [h.scalar]; exact hs.pairCount,
    fun i x => ?_, by rw [h.scalar, h.array _ (by decide)]; exact hs.clean,
    by rw [h.array _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [h.array _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

theorem Cell.grow {s t j l r m} (g : Grow s t) (c : Cell s j l r m) : Cell t j l r m := by
  cases c with
  | var => exact .var
  | sort d => exact .sort (g.level _ _ d)
  | const d => exact .const (g.lists d)
  | app x y => exact .app (g.holds x) (g.holds y)
  | lam x y => exact .lam (g.holds x) (g.holds y)
  | pi x y => exact .pi (g.holds x) (g.holds y)
  | letE x p y z =>
    exact .letE (g.holds x) (g.paired p) (by rw [g.first p]; exact g.holds y)
      (by rw [g.second p]; exact g.holds z)
  | proj x p q =>
    rw [← g.second p] at q
    rw [← g.first p, ← g.second p]
    exact .proj (g.holds x) (g.paired p) q
  | natural a b => exact .natural (g.numerals a).1 (b.swells a (g.numerals a).2)
  | text => exact .text
  | free x => exact .free (g.holds x)

theorem make_search {n s j l r m f} (hs : Core s) (ht : Tables s) (cell : Cell s j l r m)
    (k : Locals f j l r) : Wp program n makeSearch f s fun c g t =>
      (c = .next ∧ t = s ∧ Locals g j l r) ∨ (c = .ret 0 ∧ Made s t m) := by
  have loop : Wp program n (match makeSearch with | .ite _ (.seq _ a) _ => a | _ => .skip)
      (set f "candidate" (s.array "permanentTable" (f "slot"))) s fun c g t =>
      (c = .next ∧ t = s ∧ Locals g j l r) ∨ (c = .ret 0 ∧ Made s t m) := by
    refine wp_loop (fun g t => t = s ∧ Locals g j l r ∧ Slot s (g "candidate"))
      ⟨rfl, ⟨by simpa using k.tag, by simpa using k.left, by simpa using k.right⟩,
        by simpa using ht.permanent _⟩ ?_
    rintro i g t _ ⟨rfl, k, v⟩
    have hit := fun a b c => cell_hit (c := g "candidate") hs ht cell a c b
    simp [binary, truth, k.tag, k.left, k.right]
    have nk : ∀ x y, Locals (set (set g "slot" x) "candidate" y) j l r := fun x y =>
      ⟨by simpa using k.tag, by simpa using k.left, by simpa using k.right⟩
    repeat' first
      | exact k
      | exact nk _ _
      | exact ht.permanent _
      | exact hit (v.resolve_left (by assumption)) (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _
  simp [makeSearch, f_make_node, binary, truth, k.tag, k.left, k.right] at loop ⊢
  repeat' first
    | exact k
    | exact loop
    | refine And.intro ?_ ?_
    | intro _

theorem make_table {n s j l r m f} (hs : Core s) (ht : Tables s) (cell : Cell s j l r m)
    (k : Locals f j l r) : Wp program n makeTable f s fun c g t =>
      (c = .next ∧ Filled s t ∧ Locals g j l r) ∨ (c = .ret 0 ∧ Made s t m) := by
  have fullLoading : ∀ {i}, s.scalar "loading" = 1 → Filled s ⟨s.scalar, set s.array
      "permanentTable" (setAt (s.array "permanentTable") i (s.scalar "nodeCount"))⟩ := fun {i} z => by
    refine ⟨rfl, fun a ha => ?_, fun x => ?_, fun x => ?_, fun x a b => ?_, ?_⟩
    · simp only [tableNames, List.mem_cons, not_or] at ha; simp [set, ha]
    · simp only [set_same, setAt]; split
      · exact .inr rfl
      · exact .inl (ht.permanent x)
    · exact .inl (by simpa using ht.head x)
    · exact .inl (.inl (by simpa using ht.loading z x))
    · simpa using ht.loading
  have fullChain : ∀ {i}, ¬s.scalar "loading" = 1 → Filled s ⟨s.scalar, set (set s.array
      "temporaryNext" (setAt (s.array "temporaryNext")
        (s.scalar "nodeCount" - s.scalar "temporaryBase") (s.array "temporaryHead" i)))
      "temporaryHead" (setAt (s.array "temporaryHead") i (s.scalar "nodeCount"))⟩ := fun {i} z => by
    refine ⟨rfl, fun a ha => ?_, fun x => ?_, fun x => ?_, fun x a b => ?_, fun y => absurd y z⟩
    · simp only [tableNames, List.mem_cons, not_or] at ha; simp [set, ha]
    · exact .inl (by simpa using ht.permanent x)
    · simp only [set_same, setAt]; split
      · exact .inr rfl
      · exact .inl (ht.head x)
    · simp only [set_same, ne_eq, String.reduceEq, not_false_eq_true, set_other, setAt]; split
      · exact .inl (ht.head i)
      · exact .inl (ht.next x a (by omega))
  have base := ht.base
  have low : wrap (s.scalar "nodeCount" - s.scalar "temporaryBase") =
      s.scalar "nodeCount" - s.scalar "temporaryBase" := wrap_small (by omega) (by omega)
  simp [makeTable, f_make_node, binary, truth, k.tag, k.left, k.right, low]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · intros; exact ⟨fullLoading z, k⟩
  · intros
    refine wp_loop (fun g t => t = s ∧ Locals g j l r ∧ Slot s (g "candidate"))
      ⟨rfl, ⟨by simpa using k.tag, by simpa using k.left, by simpa using k.right⟩,
        by simpa using ht.head _⟩ ?_
    rintro i g t _ ⟨rfl, k, v⟩
    have hit := fun a b c => cell_hit (c := g "candidate") hs ht cell a c b
    have nk : ∀ y, Locals (set g "candidate" y) j l r := fun y =>
      ⟨by simpa using k.tag, by simpa using k.left, by simpa using k.right⟩
    have nx : ¬g "candidate" = 0 → 0 ≤ wrap (g "candidate" - t.scalar "temporaryBase") →
        Slot t (t.array "temporaryNext" (wrap (g "candidate" - t.scalar "temporaryBase"))) :=
      fun e p => by
        have q := v.resolve_left e
        have q1 := q.1
        have q2 := q.2
        have w : wrap (g "candidate" - t.scalar "temporaryBase") =
          g "candidate" - t.scalar "temporaryBase" := wrap_small (by omega) (by omega)
        rw [w] at p ⊢
        exact ht.next _ p (by omega)
    simp [binary, truth, k.tag, k.left, k.right, low]
    repeat' first
      | exact fullChain z
      | exact k
      | exact nk _
      | exact nx (by assumption) (by assumption)
      | exact hit (v.resolve_left (by assumption)) (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

theorem make_finish {n s u j l r m f} {Q : Flow → Frame → State → Prop} (hs : Core s)
    (cell : Cell s j l r m) (k : Locals f j l r) (hu : Filled s u) (ht : Tables s)
    (h : ∀ g t, Made s t m → Q (.ret 0) g t) : Wp program n makeFinish f u Q := by
  simp [makeFinish, f_make_node, k.tag, k.left, k.right, binary]
  refine note_node_spec (hu.core hs) (cell.grow (hu.grow hs)) fun o ho small high nest fits => ?_
  rw [hu.scalar] at fits
  have made := cell_new hs cell hu.scalar hu.array hu.permanent hu.head hu.next ho small high nest
    hu.loading ⟨ht.base.1, ht.base.2.1⟩ fits
  simp only [written, hu.scalar] at made ⊢
  exact h _ _ made

/-- The real function `make_node` returns a node for the requested term. -/
theorem make_node_spec {n s j l r m} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s)
    (cell : Cell s j l r m) (h : ∀ t, Made s t m → Q 0 t) :
    Runs program n "make_node" [j, l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_node) rfl rfl ?_
    have rest : ∀ f, Locals f j l r →
        Wp program n (.seq makeSearch (.seq makeTable makeFinish)) f s fun c _ t => match c with
          | .ret v => Q v t
          | .next => Q 1 t
          | _ => True := fun f k => by
      rw [wp_seq]
      refine Wp.mono (make_search hs ht cell k) ?_
      rintro c g t (⟨rfl, rfl, k⟩ | ⟨rfl, x⟩)
      · refine ⟨fun _ => ?_, fun e => absurd rfl e⟩
        rw [wp_seq]
        refine Wp.mono (make_table hs ht cell k) ?_
        rintro c g u (⟨rfl, x, k⟩ | ⟨rfl, x⟩)
        · exact ⟨fun _ => make_finish hs cell k x ht fun _ t x => h t x, fun e => absurd rfl e⟩
        · exact ⟨nofun, fun _ => h _ x⟩
      · exact ⟨nofun, fun _ => h _ x⟩
    change Wp _ _ (.seq (.setLoc "hash" _) (.seq (.setLoc "hash" _) (.seq (.setLoc "hash" _)
      (.seq (.setLoc "slot" _) (.seq (.setLoc "candidate" _)
        (.seq makeSearch (.seq makeTable makeFinish))))))) _ _ _
    generalize Stmt.seq makeSearch (.seq makeTable makeFinish) = z at rest ⊢
    simp [binary]
    exact rest _ ⟨by simp, by simp, by simp⟩

end Lanoda.Shell
