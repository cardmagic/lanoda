import Lanoda.Shell.TermMake
namespace Lanoda.Shell
open Kernel

/-- Replace the variables `k, k + 1, ...` by the closed terms `xs`. -/
def Term.fill (xs : List Term) : Term → Nat → Term
  | .var n, k => if n < k then .var n else (xs[n - k]?).getD (.var (n - xs.length))
  | .app f a, k => .app (f.fill xs k) (a.fill xs k)
  | .lam d b, k => .lam (d.fill xs k) (b.fill xs (k + 1))
  | .pi d b, k => .pi (d.fill xs k) (b.fill xs (k + 1))
  | .letE t v b, k => .letE (t.fill xs k) (v.fill xs k) (b.fill xs (k + 1))
  | .proj f i e, k => .proj f i (e.fill xs k)
  | t, _ => t

theorem fill_closed (xs) : ∀ {t : Term} {k}, t.bound ≤ k → t.fill xs k = t := by
  intro t
  induction t with
  | var n => intro k h; simp only [Term.bound] at h; simp [Term.fill, show n < k by omega]
  | app f a x y => intro k h; simp only [Term.bound] at h; rw [Term.fill, x (by omega), y (by omega)]
  | lam f a x y => intro k h; simp only [Term.bound] at h; rw [Term.fill, x (by omega), y (by omega)]
  | pi f a x y => intro k h; simp only [Term.bound] at h; rw [Term.fill, x (by omega), y (by omega)]
  | letE t v b x y z =>
    intro k h; simp only [Term.bound] at h
    rw [Term.fill, x (by omega), y (by omega), z (by omega)]
  | proj f i e x => intro k h; simp only [Term.bound] at h; rw [Term.fill, x h]
  | _ => intros; rfl

def pairNames : List String := ["pairFirst", "pairSecond", "pairNext", "pairHead"]
def walkNames : List String := ["walkStamp", "walkKey", "walkOffset", "walkResult"]

/-- Where the stack holds the value for variable `i`. -/
def place (s : State) (i : Int) : Int :=
  if s.scalar "walkReversed" = 1 then
    s.scalar "walkBase" + s.scalar "walkCount" - 1 - i
  else s.scalar "walkBase" + i

structure Walk (s : State) (xs : List Term) : Prop where
  core : Core s
  tables : Tables s
  count : s.scalar "walkCount" = xs.length
  base : 0 ≤ s.scalar "walkBase" ∧ s.scalar "walkBase" + xs.length ≤ 2 ^ 40
  value : ∀ i (h : i < xs.length), Holds s (s.array "stack" (place s i)) xs[i]
  cache : ∀ c, s.array "walkStamp" c = s.scalar "walkEpoch" → ∃ (t : Term) (k : Nat),
    Holds s (s.array "walkKey" c) t ∧ s.array "walkOffset" c = k ∧
      Holds s (s.array "walkResult" c) (t.fill xs k)
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"

structure Moved (s t : State) : Prop where
  grow : Grow s t
  outside : Outside (nodeNames ++ pairNames ++ walkNames) ["result", "nodeCount", "pairCount"] s t

theorem Moved.trans {s t u} (h : Moved s t) (k : Moved t u) : Moved s u :=
  ⟨h.grow.trans k.grow, fun a m => (k.outside.arrays a m).trans (h.outside.arrays a m),
    fun a m => (k.outside.scalars a m).trans (h.outside.scalars a m)⟩

/-- A step that does not change the cache keeps the walk. -/
theorem Walk.keep {s t xs} (w : Walk s xs) (c : Core t) (b : Tables t) (m : Moved s t)
    (h : ∀ a ∈ walkNames, t.array a = s.array a) : Walk t xs := by
  have sc := fun x hx => m.outside.scalars x hx
  have pl : ∀ i, place t i = place s i := fun i => by
    simp only [place, sc "walkReversed" (by decide), sc "walkBase" (by decide),
      sc "walkCount" (by decide)]
  refine ⟨c, b, by rw [sc _ (by decide)]; exact w.count, by rw [sc _ (by decide)]; exact w.base,
    fun i hi => ?_, fun x hx => ?_,
    by rw [h _ (by decide), sc _ (by decide)]; exact w.stamps⟩
  · rw [pl, m.outside.arrays "stack" (by decide)]; exact m.grow.holds (w.value i hi)
  · rw [h _ (by decide), sc _ (by decide)] at hx
    obtain ⟨r, k, x1, x2, x3⟩ := w.cache x hx
    exact ⟨r, k, by rw [h _ (by decide)]; exact m.grow.holds x1, by rw [h _ (by decide)]; exact x2,
      by rw [h _ (by decide)]; exact m.grow.holds x3⟩

theorem Made.moved {s t m} (h : Made s t m) : Moved s t :=
  ⟨h.grow, fun a k => h.outside.arrays a fun x => k (by simp [x]),
    fun a k => h.outside.scalars a fun x => k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at x ⊢; exact x.elim .inl (.inr ∘ .inl))⟩

theorem Made.walk {s t m xs} (h : Made s t m) (w : Walk s xs) : Walk t xs :=
  w.keep h.core h.tables h.moved fun a ha => h.outside.arrays a (by
    simp only [walkNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide)

/-- `make_pair` keeps the tables of `make_node`. -/
theorem pair_step {n s l r} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s)
    (h : ∀ t, Core t → Tables t → Moved s t → (∀ a ∈ walkNames, t.array a = s.array a) →
      Paired t (t.scalar "result") → t.array "pairFirst" (t.scalar "result") = l →
      t.array "pairSecond" (t.scalar "result") = r → Q 0 t) :
    Runs program n "make_pair" [l, r] s Q := by
  refine make_pair_spec hs fun t c g o p x y => ?_
  have sc := fun x hx => o.scalars x hx
  have ar := fun x hx => o.arrays x hx
  refine h t c ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨g, fun a m => ar a ?_, fun a m => sc a ?_⟩ ?_ p x y
  · rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v)
  · rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v)
  · rw [ar _ (by decide), sc _ (by decide), sc _ (by decide)]
    exact fun k a b => g.slot (ht.next k a b)
  · rw [ar _ (by decide), sc _ (by decide)]; exact ht.loading
  · rw [sc _ (by decide), sc _ (by decide)]; exact ht.base
  · exact fun k => m (by simp only [pairNames, List.mem_append]; exact .inl (.inr k))
  · intro k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    exact m (by rcases k with rfl | rfl <;> decide)
  · intro a ha
    refine ar a ?_
    simp only [walkNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem make_let_spec {n s a b c t v m xs} {Q : Int → State → Prop} (w : Walk s xs)
    (ha : Holds s a t) (hb : Holds s b v) (hc : Holds s c m)
    (h : ∀ u, Walk u xs → Moved s u → Holds u (u.scalar "result") (.letE t v m) → Q 0 u) :
    Runs program n "make_let" [a, b, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_let) rfl rfl ?_
    simp [f_make_let]
    refine pair_step w.core w.tables fun u cu tu mu wu p x y => ?_
    refine make_node_spec cu tu (.letE (mu.grow.holds ha) p (by rw [x]; exact mu.grow.holds hb)
      (by rw [y]; exact mu.grow.holds hc)) fun z k => ?_
    exact h z (k.walk (w.keep cu tu mu wu)) (mu.trans k.moved) k.holds

/-- A change of the cache arrays only. -/
theorem carry {s u : State} (hs : Core s) (ht : Tables s) (sc : u.scalar = s.scalar)
    (ar : ∀ a, a ∉ walkNames → u.array a = s.array a) : Core u ∧ Tables u ∧ Moved s u := by
  have fs := frame_store (t := u) hs.levels (by rw [sc]) fun x hx => ar x (by
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have g : Grow s u := by
    refine ⟨fun i l => (fs.2 i l).1, by rw [sc]; exact Int.le_refl _,
      by rw [sc]; exact Int.le_refl _, fun a ha i _ => ?_, fun a ha i _ => ?_,
      (Unmoved.apart (cs := []) ar fun x _ => by rw [sc]).both⟩
    all_goals
      refine congrFun (ar a ?_) i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases ha with rfl | rfl | rfl <;> decide
  have lv : ∀ i, Live u i → Live s i := fun i x => by rwa [Live, sc] at x
  have pr : ∀ i, Paired u i → Paired s i := fun i x => by rwa [Paired, sc] at x
  refine ⟨⟨fs.1, by rw [sc]; exact hs.nodeCount, by rw [sc]; exact hs.pairCount,
    fun i x => ?_, by rw [sc, ar _ (by decide)]; exact hs.clean,
    by rw [ar _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [ar _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [ar _ (by decide), sc]; exact fun k a b => g.slot (ht.next k a b),
      by rw [ar _ (by decide), sc]; exact ht.loading, by rw [sc]; exact ht.base⟩,
    ⟨g, fun a m => ar a fun k => m (by simp [k]), fun a _ => by rw [sc]⟩⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

def cached (u : State) (c i k : Int) : State where
  scalar := u.scalar
  array := set (set (set (set u.array "walkStamp" (setAt (u.array "walkStamp") c
    (u.scalar "walkEpoch"))) "walkKey" (setAt (u.array "walkKey") c i))
    "walkOffset" (setAt (u.array "walkOffset") c k))
    "walkResult" (setAt (u.array "walkResult") c (u.scalar "result"))

theorem Walk.cached {u xs c i t} {k : Nat} (w : Walk u xs) (hi : Holds u i t)
    (hr : Holds u (u.scalar "result") (t.fill xs k)) :
    Walk (cached u c i k) xs ∧ Moved u (Shell.cached u c i k) := by
  have ar : ∀ a, a ∉ walkNames → (Shell.cached u c i k).array a = u.array a := fun a ha => by
    simp only [walkNames, List.mem_cons, not_or] at ha
    simp [Shell.cached, set, ha]
  obtain ⟨x, y, m⟩ := carry (u := Shell.cached u c i k) w.core w.tables rfl ar
  refine ⟨⟨x, y, w.count, w.base, fun j hj => ?_, fun q hq => ?_, fun q => ?_⟩, m⟩
  · rw [ar _ (by decide)]; exact m.grow.holds (w.value j hj)
  · by_cases e : q = c
    · subst e
      exact ⟨t, k, by simpa [Shell.cached, setAt] using m.grow.holds hi,
        by simp [Shell.cached, setAt], by simpa [Shell.cached, setAt] using m.grow.holds hr⟩
    · simp only [Shell.cached, set_same, set_other, ne_eq, String.reduceEq, not_false_eq_true,
        setAt, e, ite_false] at hq
      obtain ⟨r, l, a, b, d⟩ := w.cache q hq
      exact ⟨r, l, by simpa [Shell.cached, setAt, e] using m.grow.holds a,
        by simpa [Shell.cached, setAt, e] using b,
        by simpa [Shell.cached, setAt, e] using m.grow.holds d⟩
  · have := w.stamps q
    simp only [Shell.cached, set_same, set_other, ne_eq, String.reduceEq, not_false_eq_true, setAt]
    split <;> omega

theorem Walk.result {s xs i t} (w : Walk s xs) (d : Holds s i t) :
    Walk { s with scalar := set s.scalar "result" i } xs ∧
      Moved s { s with scalar := set s.scalar "result" i } ∧
      Holds { s with scalar := set s.scalar "result" i } i t := by
  have g : Grow s { s with scalar := set s.scalar "result" i } :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" i, s.array⟩) rfl d,
      Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  have m : Moved s { s with scalar := set s.scalar "result" i } :=
    ⟨g, fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e])⟩
  exact ⟨w.keep (w.core.scalars (w.core.levels.scalar (by decide)) rfl rfl)
    ⟨fun h => g.slot (w.tables.permanent h), fun h => g.slot (w.tables.head h),
      fun k a b => g.slot (w.tables.next k a b), w.tables.loading, w.tables.base⟩ m
    fun _ _ => rfl, m, g.holds d⟩

def Filling (g : String) (xs : List Term) (P : State → Int → Nat → Prop) (n : Nat) : Prop :=
  ∀ {s i t} {k : Nat} {Q : Int → State → Prop}, Walk s xs → Holds s i t → P s i k →
    (∀ u, Walk u xs → Moved s u → Holds u (u.scalar "result") (t.fill xs k) → Q 0 u) →
    Runs program n g [i, k] s Q

theorem children_step {n xs} (ih : Filling "instantiate_walk" xs (fun _ _ _ => True) n) :
    Filling "instantiate_children" xs (fun s i k => k < 65535 ∧ tagOf s i ≠ 1) (n + 1) := by
  intro s i t k Q w hd hk h
  have next : wrap ((k : Int) + 1) = (k + 1 : Nat) := by
    rw [wrap_small (by omega) (by omega)]; rfl
  refine runs_succ (k := f_instantiate_children) rfl rfl ?_
  have done : ∀ {u j l r m}, Walk u xs → Moved s u → Cell u j l r m → m = t.fill xs k →
      Runs program n "make_node" [j, l, r] u fun _ v => Q 0 v := fun w m c e =>
    make_node_spec w.core w.tables c fun z q => h z (q.walk w) (m.trans q.moved) (e ▸ q.holds)
  cases hd with
  | app v e x y =>
    simp only [tagOf] at e
    simp [f_instantiate_children, binary, truth, e, next]
    intros
    refine ih w x trivial fun a wa ma da => ?_
    refine ih (k := k) wa (ma.grow.holds y) trivial fun b wb mb db => ?_
    exact done wb (ma.trans mb) (.app (mb.grow.holds da) db) rfl
  | lam v e x y =>
    simp only [tagOf] at e
    simp [f_instantiate_children, binary, truth, e, next]
    intros
    refine ih w x trivial fun a wa ma da => ?_
    refine ih (k := k + 1) wa (ma.grow.holds y) trivial fun b wb mb db => ?_
    exact done wb (ma.trans mb) (.lam (mb.grow.holds da) db) rfl
  | pi v e x y =>
    simp only [tagOf] at e
    simp [f_instantiate_children, binary, truth, e, next]
    intros
    refine ih w x trivial fun a wa ma da => ?_
    refine ih (k := k + 1) wa (ma.grow.holds y) trivial fun b wb mb db => ?_
    exact done wb (ma.trans mb) (.pi (mb.grow.holds da) db) rfl
  | letE v e p x y z =>
    simp only [tagOf] at e
    simp [f_instantiate_children, binary, truth, e, next]
    intros
    refine ih w x trivial fun a wa ma da => ?_
    intros
    rw [ma.grow.first p]
    refine ih wa (ma.grow.holds y) trivial fun b wb mb db => ?_
    intros
    have mm := ma.trans mb
    rw [mm.grow.second p]
    refine ih (k := k + 1) wb (mm.grow.holds z) trivial fun c wc mc dc => ?_
    exact make_let_spec wc ((mb.trans mc).grow.holds da) (mc.grow.holds db) dc
      fun u wu mu du => h u wu ((mm.trans mc).trans mu) du
  | proj v e p x y z q =>
    simp only [tagOf] at e
    simp [f_instantiate_children, binary, truth, e]
    intros
    refine ih w x trivial fun a wa ma da => ?_
    subst y z
    refine done wa ma (.proj da (ma.grow.paired p) (by rw [ma.grow.second p]; exact q)) ?_
    rw [ma.grow.first p, ma.grow.second p, Term.fill]
  | var v e => exact absurd e hk.2
  | sort v e => simp only [tagOf] at e; simp [f_instantiate_children, binary, truth, e]
  | const v e => simp only [tagOf] at e; simp [f_instantiate_children, binary, truth, e]
  | natural v e => simp only [tagOf] at e; simp [f_instantiate_children, binary, truth, e]
  | text v e => simp only [tagOf] at e; simp [f_instantiate_children, binary, truth, e]
  | free v e => simp only [tagOf] at e; simp [f_instantiate_children, binary, truth, e]

theorem walk_step {n xs}
    (ih : Filling "instantiate_children" xs (fun s i k => k < 65535 ∧ tagOf s i ≠ 1) n) :
    Filling "instantiate_walk" xs (fun _ _ _ => True) (n + 1) := by
  intro s i t k Q w hd _ h
  refine runs_succ (k := f_instantiate_walk) rfl rfl ?_
  have f := w.core.of hd
  have fb := f.bound
  have fs := f.small
  have keep : ∀ {c m}, Holds s c m → m = t.fill xs k →
      Q 0 { s with scalar := set s.scalar "result" c } := fun d e => by
    obtain ⟨a, b, c⟩ := w.result d
    exact h _ a b (by simpa using e ▸ c)
  by_cases tv : tagOf s i = 1
  · cases hd with
    | var v e x =>
      rename_i m
      simp only [tagOf] at e
      simp only [Term.bound] at fb fs keep
      have base := w.base
      have w1 : m ≥ k → wrap ((m : Int) - k) = (m - k : Nat) := fun g => by
        rw [wrap_small (by omega) (by omega)]; omega
      simp [f_instantiate_walk, binary, truth, w.count, fb, e, x, Term.bound]
      intros
      refine ⟨fun g => keep (.var v (by simpa [tagOf] using e) x)
        (by simp [Term.fill, show m < k by omega]), fun g => ?_⟩
      rw [w1 (by omega)]
      intros
      refine ⟨fun g' => ?_, fun g' => ?_⟩
      · have w2 : wrap ((m : Int) - xs.length) = (m - xs.length : Nat) := by
          rw [wrap_small (by omega) (by omega)]; omega
        rw [w2]
        intros
        refine make_node_spec (Q := fun _ u => Q 0 u) w.core w.tables .var fun z q => h z (q.walk w) q.moved ?_
        have e : Term.fill xs (.var m) k = .var (m - xs.length) := by
          simp [Term.fill, show ¬m < k by omega, List.getElem?_eq_none (show xs.length ≤ m - k by omega)]
        rw [e]; exact q.holds
      · have hv := w.value (m - k) (by omega)
        have e : xs[m - k]'(by omega) = Term.fill xs (.var m) k := by
          simp [Term.fill, show ¬m < k by omega, List.getElem?_eq_getElem (show m - k < xs.length by omega)]
        refine ⟨fun r => ?_, fun r => ?_⟩
        · have w3 : wrap (s.scalar "walkBase" + ((m - k : Nat) : Int)) =
              s.scalar "walkBase" + ((m - k : Nat) : Int) := wrap_small (by omega) (by omega)
          rw [w3]
          intros
          simp only [place, r, ite_false] at hv
          exact keep hv e
        · have w3 : wrap (wrap (wrap (s.scalar "walkBase" + xs.length) - 1) -
              ((m - k : Nat) : Int)) = s.scalar "walkBase" + xs.length - 1 - ((m - k : Nat) : Int) := by
            rw [wrap_small (n := _ + _) (by omega) (by omega), wrap_small (n := _ - 1) (by omega) (by omega),
              wrap_small (by omega) (by omega)]
          rw [w3]
          intros
          simp only [place, r, ite_true, w.count] at hv
          exact keep hv e
    | _ => simp only [tagOf] at tv; simp_all [tagOf]
  · have tv' := tv
    simp only [tagOf] at tv'
    simp [f_instantiate_walk, binary, truth, w.count, fb, tv']
    intros
    refine ⟨fun g => keep hd (fill_closed xs g).symm, fun g => ?_⟩
    generalize bits (· &&& ·) (wrap (wrap (i * 5) + wrap ((k : Int) * 40503))) 1048575 = c
    have hit : s.array "walkStamp" c = s.scalar "walkEpoch" → s.array "walkKey" c = i →
        s.array "walkOffset" c = k →
        Q 0 { s with scalar := set s.scalar "result" (s.array "walkResult" c) } := fun a b e => by
      obtain ⟨r, l, x, y, z⟩ := w.cache c a
      rw [b] at x
      have : l = k := by omega
      subst this
      exact keep z (by rw [hd.unique x])
    have miss : Runs program n "instantiate_children" [i, k] s fun _ u => Q 0 (cached u c i k) :=
      ih w hd ⟨by omega, tv⟩ fun u wu mu du => by
        obtain ⟨a, b⟩ := wu.cached (c := c) (mu.grow.holds hd) du
        exact h _ a (mu.trans b) (b.grow.holds du)
    repeat' first
      | exact hit (by assumption) (by assumption) (by assumption)
      | exact Runs.mono miss fun _ _ x => by intros; exact x
      | refine And.intro ?_ ?_
      | intro _

theorem walk_specs (xs) : ∀ n, Filling "instantiate_walk" xs (fun _ _ _ => True) n ∧
    Filling "instantiate_children" xs (fun s i k => k < 65535 ∧ tagOf s i ≠ 1) n
  | 0 => ⟨by intros _ _ _ _ _ _ _ _ _; exact runs_zero, by intros _ _ _ _ _ _ _ _ _; exact runs_zero⟩
  | n + 1 => ⟨walk_step (walk_specs xs n).2, children_step (walk_specs xs n).1⟩

/-- What the caller of `instantiate` must supply. -/
structure Ready (s : State) (base : Int) (rev : Bool) (xs : List Term) : Prop where
  core : Core s
  tables : Tables s
  range : 0 ≤ base ∧ base + xs.length ≤ 2 ^ 40
  value : ∀ i (h : i < xs.length), Holds s (s.array "stack"
    (if rev = true then base + xs.length - 1 - (i : Int) else base + (i : Int))) xs[i]
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"
  epoch : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62

def walkScalars : List String :=
  ["result", "nodeCount", "pairCount", "walkEpoch", "walkBase", "walkCount", "walkReversed"]

/-- The state after a substitution. `result` holds the term `m`. -/
structure Substituted (s t : State) (m : Term) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  outside : Outside (nodeNames ++ pairNames ++ walkNames) walkScalars s t
  holds : Holds t (t.scalar "result") m
  stamps : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + 1

def begun (s : State) (base count rev : Int) : State where
  scalar := set (set (set (set s.scalar "walkEpoch" (s.scalar "walkEpoch" + 1)) "walkBase" base)
    "walkCount" count) "walkReversed" rev
  array := s.array

theorem Ready.walk {s base rev xs} (r : Ready s base rev xs) :
    Walk (begun s base xs.length (if rev = true then 1 else 0)) xs ∧
      Grow s (begun s base xs.length (if rev = true then 1 else 0)) := by
  have l : Store (begun s base xs.length (if rev = true then 1 else 0)) :=
    (((r.core.levels.scalar (x := "walkEpoch") (by decide)).scalar (x := "walkBase")
      (by decide)).scalar (x := "walkCount") (by decide)).scalar (x := "walkReversed") (by decide)
  have g : Grow s (begun s base xs.length (if rev = true then 1 else 0)) :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := begun s base xs.length (if rev = true then 1 else 0)) rfl d,
      by simp [begun], by simp [begun],
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  refine ⟨⟨r.core.scalars l (by simp [begun]) (by simp [begun]) rfl g.numerals,
    ⟨fun h => g.slot (r.tables.permanent h), fun h => g.slot (r.tables.head h),
      fun k a b => g.slot (r.tables.next k a (by simpa [begun] using b)),
      by simpa [begun] using r.tables.loading, by simpa [begun] using r.tables.base⟩,
    by simp [begun], by simpa [begun] using r.range, fun i h => ?_, fun c h => ?_, fun c => ?_⟩, g⟩
  · have := g.holds (r.value i h)
    cases rev <;> simpa [place, begun] using this
  · have := r.stamps c
    simp [begun] at h
    omega
  · have := r.stamps c
    simp [begun]
    omega

theorem begun_spec {n s base rev xs i t} {Q : Int → State → Prop} (r : Ready s base rev xs)
    (hd : Holds s i t) (h : ∀ u, Substituted s u (t.fill xs 0) → Q 0 u) :
    Runs program n "instantiate_walk" [i, 0] (begun s base xs.length (if rev = true then 1 else 0))
      fun _ u => Q 0 u := by
  obtain ⟨w, g⟩ := r.walk
  refine (walk_specs xs n).1 (k := 0) w (g.holds hd) trivial fun u wu mu du =>
    h u ⟨wu.core, wu.tables, g.trans mu.grow, ⟨mu.outside.arrays, fun x hx => ?_⟩, du, wu.stamps,
      by rw [mu.outside.scalars _ (by decide)]; simp [begun]; omega⟩
  simp only [walkScalars, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rw [mu.outside.scalars x (by simp [hx])]
  simp [begun, set, hx]

theorem fill_nil : ∀ (t : Term) (k), t.fill [] k = t
  | .var n, k => by simp [Term.fill]
  | .app f a, k => by rw [Term.fill, fill_nil f, fill_nil a]
  | .lam f a, k => by rw [Term.fill, fill_nil f, fill_nil a]
  | .pi f a, k => by rw [Term.fill, fill_nil f, fill_nil a]
  | .letE t v b, k => by rw [Term.fill, fill_nil t, fill_nil v, fill_nil b]
  | .proj _ _ e, k => by rw [Term.fill, fill_nil e]
  | .sort _, _ | .const _ _, _ | .natural _ _ _, _ | .text _ _, _ | .free _ _, _ => rfl

theorem Ready.still {s base rev xs i t} (r : Ready s base rev xs) (hd : Holds s i t) :
    Substituted s { s with scalar := set s.scalar "result" i } t := by
  have g : Grow s { s with scalar := set s.scalar "result" i } :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" i, s.array⟩) rfl d,
      Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  refine ⟨r.core.scalars (r.core.levels.scalar (by decide)) rfl rfl,
    ⟨fun h => g.slot (r.tables.permanent h), fun h => g.slot (r.tables.head h),
      fun k a b => g.slot (r.tables.next k a b), r.tables.loading, r.tables.base⟩, g,
    ⟨fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e, walkScalars])⟩, ?_, r.stamps, by simp; omega⟩
  simpa using g.holds hd

/-- The real function `instantiate` replaces variables by the values on the stack. -/
theorem instantiate_spec {n s base xs i t} {Q : Int → State → Prop} (r : Ready s base false xs)
    (hd : Holds s i t) (h : ∀ u, Substituted s u (t.fill xs 0) → Q 0 u) :
    Runs program n "instantiate" [i, base, xs.length] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_instantiate) rfl rfl ?_
    have w : wrap (s.scalar "walkEpoch" + 1) = s.scalar "walkEpoch" + 1 := by
      have := r.epoch; exact wrap_small (by omega) (by omega)
    have go := begun_spec (n := n) (Q := Q) r hd h
    simp only [begun] at go
    simp [f_instantiate, binary, truth, w, (r.core.of hd).bound]
    intros
    refine ⟨fun z => h _ ?_, fun _ => ⟨fun z => h _ ?_, fun _ => by simpa using go⟩⟩
    · rw [fill_closed xs (Nat.le_of_eq z)]; exact r.still hd
    · rw [z, fill_nil]; exact r.still hd

/-- `instantiate_telescope` reads the values in the opposite order. -/
theorem instantiate_telescope_spec {n s base xs i t} {Q : Int → State → Prop}
    (r : Ready s base true xs) (hd : Holds s i t)
    (h : ∀ u, Substituted s u (t.fill xs 0) → Q 0 u) :
    Runs program n "instantiate_telescope" [i, base, xs.length] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_instantiate_telescope) rfl rfl ?_
    have w : wrap (s.scalar "walkEpoch" + 1) = s.scalar "walkEpoch" + 1 := by
      have := r.epoch; exact wrap_small (by omega) (by omega)
    have go := begun_spec (n := n) (Q := Q) r hd h
    simp only [begun] at go
    simp [f_instantiate_telescope, binary, truth, w, (r.core.of hd).bound]
    intros
    refine ⟨fun z => h _ ?_, fun _ => ⟨fun z => h _ ?_, fun _ => by simpa using go⟩⟩
    · rw [fill_closed xs (Nat.le_of_eq z)]; exact r.still hd
    · rw [z, fill_nil]; exact r.still hd

/-- The terms that the typing theory in `Theory.lean` covers. -/
inductive Reads : Term → Expr → Prop
  | var (n) : Reads (.var n) (.bvar n)
  | sort (l) : Reads (.sort l) (.sort l)
  | const (c : Nat) (ls) : Reads (.const c ls) (.const c ls)
  | app {f a x y} : Reads f x → Reads a y → Reads (.app f a) (.app x y)
  | lam {f a x y} : Reads f x → Reads a y → Reads (.lam f a) (.lam x y)
  | pi {f a x y} : Reads f x → Reads a y → Reads (.pi f a) (.pi x y)
  | letE {t v b x y z} : Reads t x → Reads v y → Reads b z → Reads (.letE t v b) (.letE x z y)

theorem Reads.lift {t e} (r : Reads t e) (n) : ∀ {k}, t.bound ≤ k → e.lift n k = e := by
  induction r with
  | var m => intro k h; simp only [Term.bound] at h; simp [Expr.lift, show m < k by omega]
  | sort | const => intros; rfl
  | app _ _ x y => intro k h; simp only [Term.bound] at h; rw [Expr.lift, x (by omega), y (by omega)]
  | lam _ _ x y => intro k h; simp only [Term.bound] at h; rw [Expr.lift, x (by omega), y (by omega)]
  | pi _ _ x y => intro k h; simp only [Term.bound] at h; rw [Expr.lift, x (by omega), y (by omega)]
  | letE _ _ _ x y z =>
    intro k h; simp only [Term.bound] at h; rw [Expr.lift, x (by omega), y (by omega), z (by omega)]

/-- The substitution of the kernel is the substitution of the typing theory. -/
theorem Reads.fill {t e a x} (r : Reads t e) (ra : Reads a x) (closed : a.bound = 0) :
    ∀ k, Reads (t.fill [a] k) (e.subst x k) := by
  induction r with
  | var n =>
    intro k
    simp only [Term.fill, Expr.subst]
    by_cases h : n < k
    · simp only [h, ite_true]; exact .var n
    · by_cases h' : n = k
      · subst h'; simpa [ra.lift n (Nat.le_of_eq closed)] using ra
      · have e : [a][n - k]? = none := List.getElem?_eq_none (by simp; omega)
        simp only [h, h', ite_false, e, Option.getD_none, List.length_singleton]; exact .var _
  | sort l => intro k; exact .sort l
  | const c ls => intro k; exact .const c ls
  | app _ _ x y => intro k; exact .app (x k) (y k)
  | lam _ _ x y => intro k; exact .lam (x k) (y (k + 1))
  | pi _ _ x y => intro k; exact .pi (x k) (y (k + 1))
  | letE _ _ _ x y z => intro k; exact .letE (x k) (y k) (z (k + 1))

end Lanoda.Shell
