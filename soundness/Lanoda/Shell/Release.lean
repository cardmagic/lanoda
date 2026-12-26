import Lanoda.Shell.Declaration
/-! `release`: the kernel removes the temporary terms and the caches after a declaration. -/
namespace Lanoda.Shell
open Kernel

@[simp] theorem wp_clear {P n a f s Q} : Wp P n (.clear a) f s Q ↔ Q .next f { s with array := set s.array a fun _ => 0 } := by
  simp [Wp, exec]

/-- The caches that `release_caches` clears. -/
def cacheNames : List String := ["inferChecked", "inferPlain", "reducedCore", "reducedCheap", "reducedFull", "equalParent"]

/-- Each term with an entry in a cache is in the list `cacheTouched`. -/
def Touched (s : State) : Prop := ∀ a ∈ cacheNames, ∀ i, s.array a i ≠ 0 →
  ∃ k, 0 ≤ k ∧ k < s.scalar "cacheCount" ∧ s.array "cacheTouched" k = i

/-- The real function `release_caches`: each cache is empty after it. -/
theorem release_caches_spec {n s} {Q : Int → State → Prop} (t : Touched s)
    (low : 0 ≤ s.scalar "cacheCount") (few : s.scalar "cacheCount" ≤ 2 ^ 60)
    (h : ∀ u, Outside ("cacheTouched" :: cacheNames) ["touchedTotal", "cacheCount"] s u → u.scalar "cacheCount" = 0 →
      (∀ a ∈ cacheNames, ∀ i, u.array a i = 0) → Q 0 u) :
    Runs program n "release_caches" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_release_caches) rfl rfl ?_
    simp [f_release_caches, binary, truth]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine h _ ⟨fun a q => ?_, fun x q => ?_⟩ (by simp) fun a m i => ?_
      · simp [cacheNames] at q; simp [q]
      · simp at q; simp [q]
      · simp only [cacheNames, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · refine wp_loop (fun _ u => Outside ("cacheTouched" :: cacheNames) ["touchedTotal", "cacheCount"] s u ∧ Touched u ∧
        0 ≤ u.scalar "cacheCount" ∧ u.scalar "cacheCount" ≤ 2 ^ 60)
        ⟨⟨fun _ _ => rfl, fun x q => by simp at q; simp [q]⟩, fun a m i q => by simpa using t a m i q, by simpa using low, by simpa using few⟩ ?_
      rintro k g u _ ⟨o, t, low, few⟩
      simp [binary, truth]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · refine h u o (by omega) fun a m i => ?_
        refine Classical.byContradiction fun q => ?_
        obtain ⟨k, k0, k1, _⟩ := t a m i q
        omega
      · rw [wrap_small (by omega) (by omega)]
        intros
        refine ⟨⟨fun a q => ?_, fun x q => ?_⟩, fun a m i q => ?_, by omega, by omega⟩
        · have := o.arrays a q
          simp [cacheNames] at q; simp [q, this]
        · have := o.scalars x q
          simp at q; simp [q, this]
        · have key : i ≠ u.array "cacheTouched" (u.scalar "cacheCount" - 1) ∧ u.array a i ≠ 0 := by
            simp only [cacheNames, List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [setAt] using q
          obtain ⟨k, k0, k1, e⟩ := t a m i key.2
          refine ⟨k, k0, ?_, by simpa using e⟩
          have : k ≠ u.scalar "cacheCount" - 1 := fun x => key.1 (by rw [← x, e])
          simp; omega

/-- The slot of a pair in `pairHead`. -/
def pairSlot (s : State) (p : Int) : Int :=
  let hash := wrap (wrap (s.array "pairFirst" p * 6364136223846793005) + wrap (s.array "pairSecond" p * 2862933555777941757))
  bits (· &&& ·) (bits (· ^^^ ·) hash (hash / 2147483648)) 1048575

/-- Each chain contains only pairs with its slot, and the newest pair comes first. -/
structure PairChains (s : State) : Prop where
  head : ∀ h, s.array "pairHead" h ≠ 0 → Paired s (s.array "pairHead" h) ∧ pairSlot s (s.array "pairHead" h) = h
  next : ∀ p, Paired s p → s.array "pairNext" p ≠ 0 → 1 ≤ s.array "pairNext" p ∧ s.array "pairNext" p < p ∧
    pairSlot s (s.array "pairNext" p) = pairSlot s p

/-- The state after `release_pairs` removes the newest pair. -/
def parted (u : State) : State where
  scalar := set u.scalar "pairCount" (u.scalar "pairCount" - 1)
  array := set u.array "pairHead" (setAt (u.array "pairHead") (pairSlot u (u.scalar "pairCount" - 1))
    (u.array "pairNext" (u.scalar "pairCount" - 1)))

/-- The removal of the newest pair keeps the chains. -/
theorem PairChains.pop {u : State} (c : PairChains u) (h1 : 1 < u.scalar "pairCount") :
    PairChains (parted u) := by
  generalize ev : parted u = v
  have vs := congrArg State.scalar ev.symm
  have va := congrArg State.array ev.symm
  simp only [parted] at vs va
  have cn : v.scalar "pairCount" = u.scalar "pairCount" - 1 := by simp [vs]
  have ex : v.array "pairNext" = u.array "pairNext" := by simp [va]
  have sl : ∀ q, pairSlot v q = pairSlot u q := fun q => by simp [pairSlot, va]
  refine ⟨fun h q => ?_, fun p x q => ?_⟩
  · simp only [Paired, sl, cn]
    by_cases e : h = pairSlot u (u.scalar "pairCount" - 1)
    · have eh : v.array "pairHead" h = u.array "pairNext" (u.scalar "pairCount" - 1) := by simp [va, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨a, b, f⟩ := c.next _ ⟨by omega, by omega⟩ q
      exact ⟨⟨a, b⟩, f.trans e.symm⟩
    · have eh : v.array "pairHead" h = u.array "pairHead" h := by simp [va, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨⟨a, b⟩, f⟩ := c.head h q
      refine ⟨⟨a, ?_⟩, f⟩
      have : u.array "pairHead" h ≠ u.scalar "pairCount" - 1 := fun x => e (by rw [← x, f])
      omega
  · rw [ex] at q ⊢
    rw [sl, sl]
    exact c.next p ⟨x.1, by have := x.2; omega⟩ q

/-- The slot of a node in `temporaryHead`. -/
def nodeSlot (s : State) (i : Int) : Int :=
  let hash := wrap (wrap (wrap (s.array "nodeLeft" i * 6364136223846793005) + wrap (s.array "nodeRight" i * 2862933555777941757)) +
    wrap (bits (· &&& ·) (s.array "nodeTag" i) 15 * 3202034522624059733))
  let hash := wrap (bits (· ^^^ ·) hash (hash / 4294967296) * 2685821657736338717)
  bits (· &&& ·) (bits (· ^^^ ·) hash (hash / 536870912)) 4194303

/-- Each chain contains only temporary nodes with its slot, and the newest node comes first. -/
structure NodeChains (s : State) : Prop where
  head : ∀ h, s.array "temporaryHead" h ≠ 0 → s.scalar "temporaryBase" ≤ s.array "temporaryHead" h ∧
    s.array "temporaryHead" h < s.scalar "nodeCount" ∧ nodeSlot s (s.array "temporaryHead" h) = h
  next : ∀ i, s.scalar "temporaryBase" ≤ i → i < s.scalar "nodeCount" →
    s.array "temporaryNext" (i - s.scalar "temporaryBase") ≠ 0 →
    s.scalar "temporaryBase" ≤ s.array "temporaryNext" (i - s.scalar "temporaryBase") ∧
    s.array "temporaryNext" (i - s.scalar "temporaryBase") < i ∧
    nodeSlot s (s.array "temporaryNext" (i - s.scalar "temporaryBase")) = nodeSlot s i

/-- The state after `release_nodes` removes the newest node. -/
def popped (u : State) : State where
  scalar := set u.scalar "nodeCount" (u.scalar "nodeCount" - 1)
  array := set (set u.array "temporaryHead" (setAt (u.array "temporaryHead") (nodeSlot u (u.scalar "nodeCount" - 1))
      (u.array "temporaryNext" (u.scalar "nodeCount" - 1 - u.scalar "temporaryBase"))))
    "nodeFree" (setAt (u.array "nodeFree") (u.scalar "nodeCount" - 1) 0)

theorem NodeChains.pop {u : State} (c : NodeChains u) (h1 : u.scalar "temporaryBase" < u.scalar "nodeCount") :
    NodeChains (popped u) := by
  generalize ev : popped u = v
  have vs := congrArg State.scalar ev.symm
  have va := congrArg State.array ev.symm
  simp only [popped] at vs va
  have cn : v.scalar "nodeCount" = u.scalar "nodeCount" - 1 := by simp [vs]
  have cb : v.scalar "temporaryBase" = u.scalar "temporaryBase" := by simp [vs]
  have ex : v.array "temporaryNext" = u.array "temporaryNext" := by simp [va]
  have sl : ∀ q, nodeSlot v q = nodeSlot u q := fun q => by simp [nodeSlot, va]
  refine ⟨fun h q => ?_, fun p x y q => ?_⟩
  · simp only [sl, cn, cb]
    by_cases e : h = nodeSlot u (u.scalar "nodeCount" - 1)
    · have eh : v.array "temporaryHead" h =
          u.array "temporaryNext" (u.scalar "nodeCount" - 1 - u.scalar "temporaryBase") := by simp [va, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨a, b, f⟩ := c.next _ (by omega) (by omega) q
      exact ⟨a, b, f.trans e.symm⟩
    · have eh : v.array "temporaryHead" h = u.array "temporaryHead" h := by simp [va, setAt, e]
      rw [eh] at q ⊢
      obtain ⟨a, b, f⟩ := c.head h q
      refine ⟨a, ?_, f⟩
      have : u.array "temporaryHead" h ≠ u.scalar "nodeCount" - 1 := fun x => e (by rw [← x, f])
      omega
  · rw [ex, cb] at q ⊢
    rw [sl, sl]
    rw [cb] at x
    rw [cn] at y
    exact c.next p x (by omega) q

/-- The real function `release_nodes`: only the permanent nodes stay, and no temporary chain stays. -/
theorem release_nodes_spec {n s} {Q : Int → State → Prop} (c : NodeChains s) (base : 1 ≤ s.scalar "temporaryBase")
    (le : s.scalar "temporaryBase" ≤ s.scalar "nodeCount") (few : s.scalar "nodeCount" ≤ 2 ^ 60)
    (clean : ∀ i, s.scalar "nodeCount" ≤ i → s.array "nodeFree" i = 0)
    (h : ∀ u, Outside ["temporaryHead", "nodeFree"] ["nodeCount"] s u →
      u.scalar "nodeCount" = s.scalar "temporaryBase" → (∀ h, u.array "temporaryHead" h = 0) →
      (∀ i, i < s.scalar "temporaryBase" → u.array "nodeFree" i = s.array "nodeFree" i) →
      (∀ i, s.scalar "temporaryBase" ≤ i → u.array "nodeFree" i = 0) → Q 0 u) :
    Runs program n "release_nodes" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_release_nodes) rfl rfl ?_
    simp [f_release_nodes, binary, truth]
    refine wp_loop (fun _ u => Outside ["temporaryHead", "nodeFree"] ["nodeCount"] s u ∧ NodeChains u ∧
        s.scalar "temporaryBase" ≤ u.scalar "nodeCount" ∧ u.scalar "nodeCount" ≤ 2 ^ 60 ∧
        (∀ i, i < s.scalar "temporaryBase" → u.array "nodeFree" i = s.array "nodeFree" i) ∧
        (∀ i, u.scalar "nodeCount" ≤ i → u.array "nodeFree" i = 0))
      ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, c, le, few, fun _ _ => rfl, clean⟩ ?_
    rintro k g u _ ⟨o, c, le, few, keep, clean⟩
    have eb : u.scalar "temporaryBase" = s.scalar "temporaryBase" := o.scalars _ (by decide)
    simp [binary, truth, eb]
    refine ⟨fun z => h u o (by omega) (fun i => ?_) keep fun i q => clean i (by omega), fun z => ?_⟩
    · refine Classical.byContradiction fun q => ?_
      obtain ⟨a, b, _⟩ := c.head i q
      omega
    · rw [wrap_small (n := u.scalar "nodeCount" - 1) (by omega) (by omega),
        wrap_small (n := u.scalar "nodeCount" - 1 - s.scalar "temporaryBase") (by omega) (by omega)]
      have key : Outside ["temporaryHead", "nodeFree"] ["nodeCount"] s (popped u) ∧ NodeChains (popped u) ∧
          s.scalar "temporaryBase" ≤ (popped u).scalar "nodeCount" ∧ (popped u).scalar "nodeCount" ≤ 2 ^ 60 ∧
          (∀ i, i < s.scalar "temporaryBase" → (popped u).array "nodeFree" i = s.array "nodeFree" i) ∧
          (∀ i, (popped u).scalar "nodeCount" ≤ i → (popped u).array "nodeFree" i = 0) := by
        refine ⟨⟨fun a q => ?_, fun x q => ?_⟩, c.pop (by omega), by simp [popped]; omega, by simp [popped]; omega,
          fun i q => ?_, fun i q => ?_⟩
        · have := o.arrays a q; simp at q; simp [popped, q, this]
        · have := o.scalars x q; simp at q; simp [popped, q, this]
        · simp [popped, setAt, show i ≠ u.scalar "nodeCount" - 1 by omega, keep i q]
        · simp [popped] at q
          by_cases e : i = u.scalar "nodeCount" - 1
          · simp [popped, setAt, e]
          · simp [popped, setAt, e, clean i (by omega)]
      simp only [popped, eb] at key
      intros
      exact key

/-- The real function `release_pairs`: only the permanent pairs stay. -/
theorem release_pairs_spec {n s} {Q : Int → State → Prop} (c : PairChains s) (base : 1 ≤ s.scalar "pairBase")
    (le : s.scalar "pairBase" ≤ s.scalar "pairCount") (few : s.scalar "pairCount" ≤ 2 ^ 60)
    (h : ∀ u, Outside ["pairHead"] ["pairCount"] s u → u.scalar "pairCount" = s.scalar "pairBase" → PairChains u → Q 0 u) :
    Runs program n "release_pairs" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_release_pairs) rfl rfl ?_
    simp [f_release_pairs, binary, truth]
    refine wp_loop (fun _ u => Outside ["pairHead"] ["pairCount"] s u ∧ PairChains u ∧
        s.scalar "pairBase" ≤ u.scalar "pairCount" ∧ u.scalar "pairCount" ≤ 2 ^ 60)
      ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, c, le, few⟩ ?_
    rintro k g u _ ⟨o, c, le, few⟩
    have eb : u.scalar "pairBase" = s.scalar "pairBase" := o.scalars _ (by decide)
    simp [binary, truth, eb]
    refine ⟨fun z => h u o (by omega) c, fun z => ?_⟩
    rw [wrap_small (by omega) (by omega)]
    have key := c.pop (by omega)
    have out : Outside ["pairHead"] ["pairCount"] s (parted u) := by
      refine ⟨fun a q => ?_, fun x q => ?_⟩
      · have := o.arrays a q; simp at q; simp [parted, q, this]
      · have := o.scalars x q; simp at q; simp [parted, q, this]
    simp only [parted] at key out
    intros
    exact ⟨out, key, by omega, by omega⟩

/-- The slot of a numeral in `naturalHead`. -/
def naturalSlot (s : State) (j : Int) : Int := slotOf (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j)

/-- Each chain contains only numerals with its slot, and the newest numeral comes first. A newer numeral
has its limbs after the older ones. -/
structure NaturalChains (s : State) : Prop where
  null : s.array "naturalNext" 0 = 0
  head : ∀ h, s.array "naturalHead" h ≠ 0 → naturalSlot s (s.array "naturalHead" h) = h
  next : ∀ j, 0 < j → j < s.scalar "naturalCount" → s.array "naturalNext" j ≠ 0 →
    s.array "naturalNext" j < j ∧ naturalSlot s (s.array "naturalNext" j) = naturalSlot s j
  start : ∀ i j, 0 ≤ i → i < j → j < s.scalar "naturalCount" →
    s.array "naturalStart" i + s.array "naturalSize" i ≤ s.array "naturalStart" j

theorem Chained.newest {next : Int → Int} {c j m : Int} (h : Chained next c j) (dec : ∀ p, 0 < p → p < m → next p ≠ 0 → 0 < next p ∧ next p < p)
    (c0 : 0 < c) (cm : c < m) : j ≤ c := by
  induction h with
  | here _ => exact Int.le_refl _
  | @there c j _ k ih =>
    by_cases z : next c = 0
    · rw [z] at k; exact k.zero.elim
    · obtain ⟨a, b⟩ := dec c c0 cm z
      have := ih a (by omega)
      omega

end Lanoda.Shell
