import Lanoda.Shell.LevelCompare
import Lanoda.Shell.Counts
namespace Lanoda.Shell
open Kernel

/-- The terms that the compiled kernel stores. A free variable carries its type. -/
inductive Term where
  | var (n : Nat)
  | sort (l : Level)
  | const (c : Int) (ls : List Level)
  | app (f a : Term)
  | lam (d b : Term)
  | pi (d b : Term)
  | letE (t v b : Term)
  | proj (family field : Int) (e : Term)
  | natural (n : Nat) (left right : Int)
  | text (left right : Int)
  | free (n : Nat) (type : Term)

namespace Term
/-- The least number of binders that closes the term. -/
def bound : Term → Nat
  | .var n => n + 1
  | .app f a => max f.bound a.bound
  | .lam d b | .pi d b => max d.bound (b.bound - 1)
  | .letE t v b => max v.bound (max t.bound (b.bound - 1))
  | .proj _ _ e => e.bound
  | _ => 0

/-- One more than the greatest free variable. -/
def top : Term → Nat
  | .free n _ => n + 1
  | .app f a | .lam f a | .pi f a => max f.top a.top
  | .letE t v b => max v.top (max t.top b.top)
  | .proj _ _ e => e.top
  | _ => 0

def height : Term → Nat
  | .app f a | .lam f a | .pi f a => max f.height a.height + 1
  | .letE t v b => max v.height (max t.height b.height) + 1
  | .proj _ _ e | .free _ e => e.height + 1
  | _ => 0

/-- No universe parameter occurs. -/
def Plain : Term → Prop
  | .sort l => Closed l
  | .const _ ls => ∀ l ∈ ls, Closed l
  | .app f a | .lam f a | .pi f a => f.Plain ∧ a.Plain
  | .letE t v b => t.Plain ∧ v.Plain ∧ b.Plain
  | .proj _ _ e => e.Plain
  | .free _ t => t.Plain
  | _ => True
/-- The type of each free variable is closed and uses only earlier free variables. -/
def Scoped : Term → Prop
  | .app f a | .lam f a | .pi f a => f.Scoped ∧ a.Scoped
  | .letE t v b => t.Scoped ∧ v.Scoped ∧ b.Scoped
  | .proj _ _ e => e.Scoped
  | .free n t => t.bound = 0 ∧ t.top ≤ n ∧ t.Scoped
  | _ => True
end Term

def Live (s : State) (i : Int) : Prop := 1 ≤ i ∧ i < s.scalar "nodeCount"
def Paired (s : State) (i : Int) : Prop := 1 ≤ i ∧ i < s.scalar "pairCount"
def tagOf (s : State) (i : Int) : Int := bits (· &&& ·) (s.array "nodeTag" i) 15

inductive Lists (s : State) : Int → List Level → Prop
  | nil : Lists s 0 []
  | cons {p l ls} : Paired s p → Den s (s.array "pairFirst" p) l →
      Lists s (s.array "pairSecond" p) ls → Lists s p (l :: ls)

inductive Holds (s : State) : Int → Term → Prop
  | var {i} {n : Nat} : Live s i → tagOf s i = 1 → s.array "nodeLeft" i = n → Holds s i (.var n)
  | sort {i l} : Live s i → tagOf s i = 2 → Den s (s.array "nodeLeft" i) l → Holds s i (.sort l)
  | const {i c ls} : Live s i → tagOf s i = 3 → s.array "nodeLeft" i = c →
      Lists s (s.array "nodeRight" i) ls → Holds s i (.const c ls)
  | app {i f a} : Live s i → tagOf s i = 4 → Holds s (s.array "nodeLeft" i) f →
      Holds s (s.array "nodeRight" i) a → Holds s i (.app f a)
  | lam {i f a} : Live s i → tagOf s i = 5 → Holds s (s.array "nodeLeft" i) f →
      Holds s (s.array "nodeRight" i) a → Holds s i (.lam f a)
  | pi {i f a} : Live s i → tagOf s i = 6 → Holds s (s.array "nodeLeft" i) f →
      Holds s (s.array "nodeRight" i) a → Holds s i (.pi f a)
  | letE {i t v b} : Live s i → tagOf s i = 7 → Paired s (s.array "nodeRight" i) →
      Holds s (s.array "nodeLeft" i) t →
      Holds s (s.array "pairFirst" (s.array "nodeRight" i)) v →
      Holds s (s.array "pairSecond" (s.array "nodeRight" i)) b → Holds s i (.letE t v b)
  | proj {i f k e} : Live s i → tagOf s i = 8 → Paired s (s.array "nodeRight" i) →
      Holds s (s.array "nodeLeft" i) e → s.array "pairFirst" (s.array "nodeRight" i) = f →
      s.array "pairSecond" (s.array "nodeRight" i) = k → 0 ≤ k ∧ k < 2 ^ 60 →
      Holds s i (.proj f k e)
  | natural {i l r} {n : Nat} : Live s i → tagOf s i = 9 → s.array "nodeLeft" i = l →
      s.array "nodeRight" i = r → Numerals s → Numeral s l n →
      Holds s i (.natural n l r)
  | text {i l r} : Live s i → tagOf s i = 10 → s.array "nodeLeft" i = l →
      s.array "nodeRight" i = r → Holds s i (.text l r)
  | free {i t} {n : Nat} : Live s i → tagOf s i = 11 → s.array "nodeLeft" i = n →
      Holds s (s.array "nodeRight" i) t → Holds s i (.free n t)

theorem Holds.live {s i t} (h : Holds s i t) : Live s i := by cases h <;> assumption

theorem Lists.unique {s p a b} (h : Lists s p a) (k : Lists s p b) : a = b := by
  induction h generalizing b with
  | nil => cases k with
    | nil => rfl
    | cons p => exact absurd p.1 (by decide)
  | cons p d _ ih => cases k with
    | nil => exact absurd p.1 (by decide)
    | cons _ d' r => rw [d.unique d', ih r]

theorem Lists.none {s p ls} (h : Lists s p ls) (z : p = 0) : ls = [] := by
  cases h with
  | nil => rfl
  | cons q => have := q.1; omega

theorem Lists.some {s p ls} (h : Lists s p ls) (z : p ≠ 0) : ∃ l ks, ls = l :: ks ∧ Paired s p ∧
    Den s (s.array "pairFirst" p) l ∧ Lists s (s.array "pairSecond" p) ks := by
  cases h with
  | nil => exact absurd rfl z
  | cons q d r => exact ⟨_, _, rfl, q, d, r⟩

theorem Holds.unique {s i a b} (h : Holds s i a) (k : Holds s i b) : a = b := by
  induction h generalizing b with
  | var _ e x => cases k <;> first | omega | (rename_i y; rw [x] at y; congr 1; omega)
  | sort _ e x => cases k <;> first | omega | (rename_i y; rw [x.unique y])
  | const _ e x y => cases k <;> first | omega | (rename_i x' y'; rw [← x, ← x', y.unique y'])
  | app _ e _ _ x y => cases k <;> first | omega | (rename_i x' y'; rw [x x', y y'])
  | lam _ e _ _ x y => cases k <;> first | omega | (rename_i x' y'; rw [x x', y y'])
  | pi _ e _ _ x y => cases k <;> first | omega | (rename_i x' y'; rw [x x', y y'])
  | letE _ e _ _ _ _ x y z =>
    cases k <;> first | omega | (rename_i x' y' z'; rw [x x', y y', z z'])
  | proj _ e _ _ x y q z =>
    cases k with
    | proj _ _ _ z' x' y' _ => rw [← x, ← x', ← y, ← y', z z']
    | _ => omega
  | natural _ e x y _ z =>
    cases k with
    | natural _ _ x' y' _ z' =>
      subst x; subst x'
      rw [← y, ← y', Int.ofNat.inj (z.value.symm.trans z'.value)]
    | _ => omega
  | text _ e x y => cases k <;> first | omega | (rename_i x' y'; rw [← x, ← x', ← y, ← y'])
  | free _ e x _ y =>
    cases k <;> first | omega | (rename_i x' y'; rw [y y']; rw [x] at x'; congr 1; omega)

/-- Live nodes and pairs keep their content. -/
structure Grow (s t : State) : Prop where
  level : ∀ i l, Den s i l → Den t i l
  nodes : s.scalar "nodeCount" ≤ t.scalar "nodeCount"
  pairs : s.scalar "pairCount" ≤ t.scalar "pairCount"
  node : ∀ a ∈ ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"], ∀ i, Live s i →
    t.array a i = s.array a i
  pair : ∀ a ∈ ["pairFirst", "pairSecond", "pairNext"], ∀ i, Paired s i →
    t.array a i = s.array a i
  numerals : Numerals s → Numerals t ∧ Swells s t

theorem Grow.refl (s) : Grow s s :=
  ⟨fun _ _ h => h, Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k => ⟨k, .refl s⟩⟩

theorem Grow.live {s t i} (h : Grow s t) (l : Live s i) : Live t i :=
  ⟨l.1, Int.lt_of_lt_of_le l.2 h.nodes⟩
theorem Grow.paired {s t i} (h : Grow s t) (l : Paired s i) : Paired t i :=
  ⟨l.1, Int.lt_of_lt_of_le l.2 h.pairs⟩

theorem Grow.trans {s t u} (h : Grow s t) (k : Grow t u) : Grow s u :=
  ⟨fun i l d => k.level i l (h.level i l d), Int.le_trans h.nodes k.nodes,
    Int.le_trans h.pairs k.pairs,
    fun a m i l => (k.node a m i (h.live l)).trans (h.node a m i l),
    fun a m i l => (k.pair a m i (h.paired l)).trans (h.pair a m i l),
    fun a => ⟨(k.numerals (h.numerals a).1).1, (h.numerals a).2.trans (k.numerals (h.numerals a).1).2⟩⟩

theorem Grow.lists {s t p ls} (h : Grow s t) (d : Lists s p ls) : Lists t p ls := by
  induction d with
  | nil => exact .nil
  | cons p d _ ih =>
    refine .cons (h.paired p) ?_ ?_
    · rw [h.pair _ (by simp) _ p]; exact h.level _ _ d
    · rw [h.pair _ (by simp) _ p]; exact ih

theorem Grow.tag {s t i} (h : Grow s t) (l : Live s i) : tagOf t i = tagOf s i := by
  rw [tagOf, h.node _ (by simp) _ l, tagOf]
theorem Grow.left {s t i} (h : Grow s t) (l : Live s i) :
    t.array "nodeLeft" i = s.array "nodeLeft" i := h.node _ (by simp) _ l
theorem Grow.right {s t i} (h : Grow s t) (l : Live s i) :
    t.array "nodeRight" i = s.array "nodeRight" i := h.node _ (by simp) _ l
theorem Grow.first {s t i} (h : Grow s t) (l : Paired s i) :
    t.array "pairFirst" i = s.array "pairFirst" i := h.pair _ (by simp) _ l
theorem Grow.second {s t i} (h : Grow s t) (l : Paired s i) :
    t.array "pairSecond" i = s.array "pairSecond" i := h.pair _ (by simp) _ l

theorem Grow.holds {s t i m} (h : Grow s t) (d : Holds s i m) : Holds t i m := by
  induction d with
  | var l e x =>
    exact .var (h.live l) ((h.tag l).trans e) ((h.left l).trans x)
  | sort l e x =>
    exact .sort (h.live l) ((h.tag l).trans e) (by rw [h.left l]; exact h.level _ _ x)
  | const l e x y =>
    exact .const (h.live l) ((h.tag l).trans e) ((h.left l).trans x)
      ((h.right l).symm ▸ h.lists y)
  | app l e _ _ x y =>
    exact .app (h.live l) ((h.tag l).trans e) (by rw [h.left l]; exact x)
      (by rw [h.right l]; exact y)
  | lam l e _ _ x y =>
    exact .lam (h.live l) ((h.tag l).trans e) (by rw [h.left l]; exact x)
      (by rw [h.right l]; exact y)
  | pi l e _ _ x y =>
    exact .pi (h.live l) ((h.tag l).trans e) (by rw [h.left l]; exact x)
      (by rw [h.right l]; exact y)
  | letE l e p _ _ _ x y z =>
    exact .letE (h.live l) ((h.tag l).trans e)
      (by rw [h.right l]; exact h.paired p) (by rw [h.left l]; exact x)
      (by rw [h.right l, h.first p]; exact y) (by rw [h.right l, h.second p]; exact z)
  | proj l e p _ x y q z =>
    exact .proj (h.live l) ((h.tag l).trans e)
      (by rw [h.right l]; exact h.paired p) (by rw [h.left l]; exact z)
      (by rw [h.right l, h.first p]; exact x) (by rw [h.right l, h.second p]; exact y) q
  | natural l e x y a b =>
    exact .natural (h.live l) ((h.tag l).trans e) ((h.left l).trans x)
      ((h.right l).trans y) (h.numerals a).1 (b.swells a (h.numerals a).2)
  | text l e x y =>
    exact .text (h.live l) ((h.tag l).trans e) ((h.left l).trans x)
      ((h.right l).trans y)
  | free l e x _ y =>
    exact .free (h.live l) ((h.tag l).trans e) ((h.left l).trans x)
      (by rw [h.right l]; exact y)

/-- The recorded facts of node `i` describe the term `m`. -/
structure Facts (s : State) (i : Int) (m : Term) : Prop where
  bound : s.array "nodeBound" i = m.bound
  top : s.array "nodeFree" i = m.top
  low : 0 ≤ s.array "nodeTag" i
  high : s.array "nodeTag" i < 32
  plain : s.array "nodeTag" i < 16 → m.Plain
  small : m.bound ≤ 65535
  nested : m.Scoped
  height : m.height ≤ i
  numbers : m.top ≤ 65535

structure Core (s : State) : Prop where
  levels : Store s
  nodeCount : 1 ≤ s.scalar "nodeCount"
  pairCount : 1 ≤ s.scalar "pairCount"
  facts : ∀ i, Live s i → ∃ m, Holds s i m ∧ Facts s i m
  clean : ∀ i, s.scalar "nodeCount" ≤ i → s.array "nodeFree" i = 0
  pairHead : ∀ h, s.array "pairHead" h = 0 ∨ Paired s (s.array "pairHead" h)
  pairNext : ∀ p, Paired s p → s.array "pairNext" p = 0 ∨ Paired s (s.array "pairNext" p)

theorem Core.of {s i m} (h : Core s) (d : Holds s i m) : Facts s i m := by
  obtain ⟨m', d', f⟩ := h.facts i d.live
  exact d.unique d' ▸ f

structure Outside (names : List String) (counts : List String) (s t : State) : Prop where
  arrays : ∀ a, a ∉ names → t.array a = s.array a
  scalars : ∀ x, x ∉ counts → t.scalar x = s.scalar x

theorem Grow.facts {s t i m} (h : Grow s t) (l : Live s i) (f : Facts s i m) : Facts t i m := by
  have e := h.node "nodeTag" (by simp) i l
  exact ⟨(h.node _ (by simp) _ l).trans f.bound, (h.node _ (by simp) _ l).trans f.top,
    by rw [e]; exact f.low, by rw [e]; exact f.high, by rw [e]; exact f.plain, f.small, f.nested, f.height,
    f.numbers⟩

theorem Core.scalars {s t : State} (hs : Core s) (l : Store t)
    (n : t.scalar "nodeCount" = s.scalar "nodeCount")
    (p : t.scalar "pairCount" = s.scalar "pairCount") (a : t.array = s.array := by rfl)
    (c : Numerals s → Numerals t ∧ Swells s t := by exact Unmoved.both ⟨fun _ _ => rfl, by simp⟩) : Core t := by
  have g : Grow s t := ⟨fun _ _ d => den_of_arrays a d, by omega, by omega,
    fun _ _ _ _ => by rw [a], fun _ _ _ _ => by rw [a], c⟩
  have lv : ∀ i, Live t i → Live s i := fun i x => ⟨x.1, by have := x.2; omega⟩
  have pr : ∀ i, Paired t i → Paired s i := fun i x => ⟨x.1, by have := x.2; omega⟩
  refine ⟨l, by rw [n]; exact hs.nodeCount, by rw [p]; exact hs.pairCount, fun i x => ?_,
    by rw [n, a]; exact hs.clean, fun h => ?_, fun q x => ?_⟩
  · obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
    exact ⟨m, g.holds d, g.facts (lv i x) f⟩
  · rw [a]; exact (hs.pairHead h).imp id g.paired
  · rw [a]; exact (hs.pairNext q (pr q x)).imp id g.paired

theorem grow_pair {s c l r} {Q : Int → State → Prop} (hs : Core s)
    (h : ∀ t, Core t → Grow s t →
      Outside ["pairFirst", "pairSecond", "pairNext", "pairHead"] ["result", "pairCount"] s t →
      Paired t (t.scalar "result") → t.array "pairFirst" (t.scalar "result") = l →
      t.array "pairSecond" (t.scalar "result") = r → Q 0 t)
    (small : s.scalar "pairCount" < 2 ^ 40) :
    Q 0 { scalar := set (set s.scalar "result" (s.scalar "pairCount")) "pairCount"
            (wrap (s.scalar "pairCount" + 1)),
          array := set (set (set (set s.array
            "pairFirst" (setAt (s.array "pairFirst") (s.scalar "pairCount") l))
            "pairSecond" (setAt (s.array "pairSecond") (s.scalar "pairCount") r))
            "pairNext" (setAt (s.array "pairNext") (s.scalar "pairCount") (s.array "pairHead" c)))
            "pairHead" (setAt (s.array "pairHead") c (s.scalar "pairCount")) } := by
  have p1 := hs.pairCount
  have q1 := hs.nodeCount
  have hw : wrap (s.scalar "pairCount" + 1) = s.scalar "pairCount" + 1 :=
    wrap_small (by omega) (by omega)
  rw [hw]
  generalize ht : State.mk _ _ = t
  have ts := congrArg State.scalar ht.symm
  have ta := congrArg State.array ht.symm
  simp only at ts ta
  have fs := frame_store (t := t) hs.levels (by simp [ts]) (by
    intro x hx
    rw [ta]
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have n1 : t.scalar "nodeCount" = s.scalar "nodeCount" := by simp [ts]
  have n2 : t.scalar "pairCount" = s.scalar "pairCount" + 1 := by simp [ts]
  have n3 : t.scalar "result" = s.scalar "pairCount" := by simp [ts]
  have old : ∀ i, Paired s i → i ≠ s.scalar "pairCount" := fun i x => by have := x.2; omega
  have g : Grow s t := by
    refine ⟨fun i l => (fs.2 i l).1, by omega, by omega, ?_, ?_, by kept⟩
    · intro a ha i _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [ta]
    · intro a ha i x
      have := old i x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [ta, setAt, this]
  have new : Paired t (s.scalar "pairCount") := ⟨p1, by omega⟩
  have lv : ∀ i, Live t i → Live s i := fun i x => ⟨x.1, by have := x.2; omega⟩
  refine h t ⟨fs.1, by omega, by omega, fun i x => ?_, ?_, fun x => ?_, fun q x => ?_⟩ g
    ⟨fun a ha => ?_, fun a ha => ?_⟩ (by rw [n3]; exact new) (by simp [ts, ta, setAt])
    (by simp [ts, ta, setAt])
  · obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
    exact ⟨m, g.holds d, g.facts (lv i x) f⟩
  · rw [n1]; simpa [ta] using hs.clean
  · simp only [ta, set_same, setAt]
    split
    · exact .inr new
    · exact (hs.pairHead x).imp id g.paired
  · by_cases e : q = s.scalar "pairCount"
    · subst e
      simpa [ta, setAt] using (hs.pairHead c).imp id g.paired
    · have x' : Paired s q := ⟨x.1, by have := x.2; omega⟩
      simpa [ta, setAt, e] using (hs.pairNext q x').imp id g.paired
  · simp only [List.mem_cons, not_or] at ha; simp [ta, set, ha]
  · simp only [List.mem_cons, not_or] at ha; simp [ts, set, ha]

theorem make_pair_spec {n s l r} {Q : Int → State → Prop} (hs : Core s)
    (h : ∀ t, Core t → Grow s t →
      Outside ["pairFirst", "pairSecond", "pairNext", "pairHead"] ["result", "pairCount"] s t →
      Paired t (t.scalar "result") → t.array "pairFirst" (t.scalar "result") = l →
      t.array "pairSecond" (t.scalar "result") = r → Q 0 t) :
    Runs program n "make_pair" [l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_pair) rfl rfl ?_
    simp [f_make_pair, binary]
    intro _ _
    refine wp_loop (fun f t => t = s ∧ f "left" = l ∧ f "right" = r ∧
      (f "candidate" = 0 ∨ Paired s (f "candidate"))) (by simp [hs.pairHead]) ?_
    rintro m f t _ ⟨rfl, hl, hr, hc⟩
    have good := h { t with scalar := set t.scalar "result" (f "candidate") }
      (by
        have fs := frame_store (t := { t with scalar := set t.scalar "result" (f "candidate") })
          hs.levels rfl fun _ _ => rfl
        exact hs.scalars fs.1 rfl rfl)
      (by exact ⟨fun _ _ d => den_of_arrays (s := t) (t := ⟨set t.scalar "result" (f "candidate"), t.array⟩) rfl d, Int.le_refl _, Int.le_refl _,
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩)
      ⟨fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e])⟩
    have fresh := grow_pair (c := f "hash") (l := l) (r := r) hs h
    simp [binary, hl, hr, truth]
    refine ⟨fun z => ?_, fun z _ _ => ?_⟩
    · intros
      have cap : (program.width "pairFirst").capacity = 268435456 := rfl
      exact fresh (by omega)
    · have live := hc.resolve_left z
      refine ⟨fun _ _ _ => hs.pairNext _ live, fun x _ _ =>
        ⟨fun y => good (by exact ⟨by simpa using live.1, by simpa using live.2⟩) (by simpa using x) (by simpa using y),
          fun _ _ _ => hs.pairNext _ live⟩⟩

theorem list_open_spec {n s p ls} {Q : Int → State → Prop} (hd : Lists s p ls)
    (h : ∀ r, (r = 0 ∨ ∀ l ∈ ls, ∃ i, Den s i l ∧ s.array "levelOpen" i = 0) → Q r s) :
    Runs program n "list_open" [p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_list_open) rfl rfl ?_
    simp [f_list_open]
    refine wp_loop (fun f t => t = s ∧ ∃ ks, Lists s (f "list") ks ∧
      ((∀ l ∈ ks, ∃ i, Den s i l ∧ s.array "levelOpen" i = 0) →
        ∀ l ∈ ls, ∃ i, Den s i l ∧ s.array "levelOpen" i = 0)) ⟨rfl, ls, by simpa using hd, id⟩ ?_
    rintro m f t _ ⟨rfl, ks, hk, step⟩
    simp [binary, truth]
    refine ⟨fun z => ?_, fun z _ _ _ _ => ⟨fun _ => h 0 (.inl rfl), fun o _ _ => ?_⟩⟩
    · rw [hk.none z] at step
      exact h 1 (.inr (step (by simp)))
    · obtain ⟨l, ks, rfl, _, dl, dr⟩ := hk.some z
      refine ⟨_, dr, fun a => step fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, dl, o⟩
      · exact a x hx

inductive Cell (s : State) : Int → Int → Int → Term → Prop
  | var {r} {n : Nat} : Cell s 1 n r (.var n)
  | sort {i r l} : Den s i l → Cell s 2 i r (.sort l)
  | const {c p ls} : Lists s p ls → Cell s 3 c p (.const c ls)
  | app {i j f a} : Holds s i f → Holds s j a → Cell s 4 i j (.app f a)
  | lam {i j f a} : Holds s i f → Holds s j a → Cell s 5 i j (.lam f a)
  | pi {i j f a} : Holds s i f → Holds s j a → Cell s 6 i j (.pi f a)
  | letE {i p t v b} : Holds s i t → Paired s p → Holds s (s.array "pairFirst" p) v →
      Holds s (s.array "pairSecond" p) b → Cell s 7 i p (.letE t v b)
  | proj {i p e} : Holds s i e → Paired s p →
      0 ≤ s.array "pairSecond" p ∧ s.array "pairSecond" p < 2 ^ 60 →
      Cell s 8 i p (.proj (s.array "pairFirst" p) (s.array "pairSecond" p) e)
  | natural {l r} {n : Nat} : Numerals s → Numeral s l n → Cell s 9 l r (.natural n l r)
  | text {l r} : Cell s 10 l r (.text l r)
  | free {i t} {n : Nat} : Holds s i t → Cell s 11 n i (.free n t)

theorem Cell.holds {s t i j l r m} (c : Cell s j l r m) (g : Grow s t) (v : Live t i)
    (e : tagOf t i = j) (el : t.array "nodeLeft" i = l) (er : t.array "nodeRight" i = r) :
    Holds t i m := by
  cases c with
  | var => exact .var v e el
  | sort d => exact .sort v e (el ▸ g.level _ _ d)
  | const d => exact .const v e el (er ▸ g.lists d)
  | app x y => exact .app v e (el ▸ g.holds x) (er ▸ g.holds y)
  | lam x y => exact .lam v e (el ▸ g.holds x) (er ▸ g.holds y)
  | pi x y => exact .pi v e (el ▸ g.holds x) (er ▸ g.holds y)
  | letE x p y z =>
    subst er
    exact .letE v e (g.paired p) (el ▸ g.holds x) (by rw [g.first p]; exact g.holds y)
      (by rw [g.second p]; exact g.holds z)
  | proj x p q =>
    subst er
    exact .proj v e (g.paired p) (el ▸ g.holds x) (g.first p) (g.second p) q
  | natural a b => exact .natural v e el er (g.numerals a).1 (el ▸ b.swells a (g.numerals a).2)
  | text => exact .text v e el er
  | free x => exact .free v e el (er ▸ g.holds x)

theorem or_bit {a b : Int} (ha : 0 ≤ a ∧ a < 32) (hb : 0 ≤ b ∧ b < 32) :
    (0 ≤ bits (· ||| ·) a b ∧ bits (· ||| ·) a b < 32) ∧
    (bits (· ||| ·) a b < 16 → a < 16 ∧ b < 16) := by
  have k : ∀ x y : Fin 32, (0 ≤ bits (· ||| ·) x.val y.val ∧ bits (· ||| ·) x.val y.val < 32) ∧
      (bits (· ||| ·) x.val y.val < 16 → (x.val : Int) < 16 ∧ (y.val : Int) < 16) := by decide +kernel
  have := k ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1] using this

theorem and_bit {a : Int} (ha : 0 ≤ a ∧ a < 32) :
    (bits (· &&& ·) a 16 = 0 ∧ a < 16) ∨ bits (· &&& ·) a 16 = 16 := by
  have k : ∀ x : Fin 32, (bits (· &&& ·) x.val 16 = 0 ∧ (x.val : Int) < 16) ∨
      bits (· &&& ·) x.val 16 = 16 := by decide +kernel
  have := k ⟨a.toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg ha.1] using this

theorem low_bits {j o : Int} (hj : 0 ≤ j ∧ j < 16) (ho : o = 0 ∨ o = 16) :
    bits (· &&& ·) (j + o) 15 = j := by
  have k : ∀ x : Fin 16, bits (· &&& ·) (x.val + 0) 15 = x.val ∧
      bits (· &&& ·) (x.val + 16) 15 = x.val := by decide +kernel
  have := k ⟨j.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg hj.1] at this
  rcases ho with rfl | rfl
  · exact this.1
  · exact this.2

def written (s : State) (i j l r b f : Int) : State where
  scalar := s.scalar
  array := set (set (set (set (set s.array "nodeTag" (setAt (s.array "nodeTag") i j))
    "nodeLeft" (setAt (s.array "nodeLeft") i l)) "nodeRight" (setAt (s.array "nodeRight") i r))
    "nodeBound" (setAt (s.array "nodeBound") i b)) "nodeFree" (setAt (s.array "nodeFree") i f)

end Lanoda.Shell
