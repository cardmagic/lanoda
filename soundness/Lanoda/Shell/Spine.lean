import Lanoda.Shell.Arena
namespace Lanoda.Shell
open Kernel

/-- States that differ only in the stack of arguments and in `result`. -/
structure Near (s t : State) : Prop where
  arrays : ∀ a, a ≠ "stack" → t.array a = s.array a
  scalars : ∀ x, x ≠ "stackTop" → x ≠ "result" → t.scalar x = s.scalar x

theorem Near.refl (s) : Near s s := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Near.trans {s t u} (h : Near s t) (k : Near t u) : Near s u :=
  ⟨fun a m => (k.arrays a m).trans (h.arrays a m), fun a m n => (k.scalars a m n).trans (h.scalars a m n)⟩

theorem Near.grow {s t} (h : Near s t) (hs : Store s) : Grow s t := by
  have fs := frame_store (t := t) hs (h.scalars _ (by decide) (by decide)) fun x hx =>
    h.arrays x (by rintro rfl; exact absurd hx (by decide))
  refine ⟨fun i l => (fs.2 i l).1, by rw [h.scalars _ (by decide) (by decide)]; exact Int.le_refl _,
    by rw [h.scalars _ (by decide) (by decide)]; exact Int.le_refl _,
    fun a ha i _ => ?_, fun a ha i _ => ?_,
    Unmoved.both ⟨fun a m => h.arrays a (by rintro rfl; simp at m), fun x m => h.scalars x (by rintro rfl; simp at m) (by rintro rfl; simp at m)⟩⟩
  all_goals
    refine congrFun (h.arrays a ?_) i
    rintro rfl
    exact absurd ha (by decide)

theorem Near.keep {s t} (h : Near s t) (hs : Core s) (ht : Tables s) : Core t ∧ Tables t := by
  have g := h.grow hs.levels
  have fs := frame_store (t := t) hs.levels (h.scalars _ (by decide) (by decide)) fun x hx =>
    h.arrays x (by rintro rfl; exact absurd hx (by decide))
  have nc := h.scalars "nodeCount" (by decide) (by decide)
  have pc := h.scalars "pairCount" (by decide) (by decide)
  have tb := h.scalars "temporaryBase" (by decide) (by decide)
  have lv : ∀ i, Live t i → Live s i := fun i x => by rwa [Live, nc] at x
  have pr : ∀ i, Paired t i → Paired s i := fun i x => by rwa [Paired, pc] at x
  refine ⟨⟨fs.1, by rw [nc]; exact hs.nodeCount, by rw [pc]; exact hs.pairCount,
    fun i x => ?_, by rw [nc, h.arrays _ (by decide)]; exact hs.clean,
    by rw [h.arrays _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [h.arrays _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [h.arrays _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [h.arrays _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [h.arrays _ (by decide), tb, nc]; exact fun k a b => g.slot (ht.next k a b),
      by rw [h.arrays _ (by decide), h.scalars "loading" (by decide) (by decide)]; exact ht.loading,
      by rw [tb, nc]; exact ht.base⟩⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

/-- Apply `h` to the values on the stack. The last value is the first argument. -/
def applied (h : Term) (vs : List Term) : Term := vs.foldr (fun a f => .app f a) h

/-- The stack holds the values `vs` from `base`. -/
structure Pile (s : State) (base : Int) (vs : List Term) : Prop where
  top : s.scalar "stackTop" = base + vs.length
  value : ∀ i (h : i < vs.length), Holds s (s.array "stack" (base + i)) vs[i]
  range : 0 ≤ base ∧ base + vs.length ≤ 2 ^ 40

def pushed (s : State) (v : Int) : State where
  scalar := set s.scalar "stackTop" (s.scalar "stackTop" + 1)
  array := set s.array "stack" (setAt (s.array "stack") (s.scalar "stackTop") v)

theorem near_pushed (s v) : Near s (pushed s v) :=
  ⟨fun _ h => set_other _ h, fun _ h _ => set_other _ h⟩

theorem near_result (s i) : Near s { s with scalar := set s.scalar "result" i } :=
  ⟨fun _ _ => rfl, fun _ _ h => set_other _ h⟩

theorem Pile.push {s base vs v m} (p : Pile s base vs) (hs : Store s) (hd : Holds s v m)
    (room : base + vs.length < 2 ^ 40) : Pile (pushed s v) base (vs ++ [m]) := by
  have g := (near_pushed s v).grow hs
  refine ⟨by simp [pushed, p.top]; omega, fun i h => ?_, by have := p.range; simp; omega⟩
  simp only [List.length_append, List.length_singleton] at h
  by_cases e : i = vs.length
  · subst e
    simpa [pushed, setAt, p.top] using g.holds hd
  · have lt : i < vs.length := by omega
    have ne : base + (i : Int) ≠ s.scalar "stackTop" := by rw [p.top]; omega
    rw [List.getElem_append_left lt]
    simpa [pushed, setAt, ne] using g.holds (p.value i lt)

theorem Pile.result {s base vs} (p : Pile s base vs) (hs : Store s) (i) :
    Pile { s with scalar := set s.scalar "result" i } base vs :=
  ⟨by simpa using p.top, fun j h => ((near_result s i).grow hs).holds (p.value j h), p.range⟩

def Term.isApp : Term → Bool
  | .app _ _ => true
  | _ => false

theorem Holds.app_of {s i t} (h : Holds s i t) (e : tagOf s i = 4) : ∃ f a, t = .app f a ∧
    Holds s (s.array "nodeLeft" i) f ∧ Holds s (s.array "nodeRight" i) a := by
  cases h with
  | app v e x y => exact ⟨_, _, rfl, x, y⟩
  | _ => simp_all

theorem Holds.lam_of {s i t} (h : Holds s i t) (e : tagOf s i = 5) : ∃ f a, t = .lam f a ∧
    Holds s (s.array "nodeLeft" i) f ∧ Holds s (s.array "nodeRight" i) a := by
  cases h with
  | lam v e x y => exact ⟨_, _, rfl, x, y⟩
  | _ => simp_all

theorem Holds.not_app {s i t} (h : Holds s i t) (e : tagOf s i ≠ 4) : t.isApp = false := by
  cases h with
  | app v e' x y => exact absurd e' e
  | _ => rfl

/-- The real function `unwind` moves the arguments of a term to the stack. -/
theorem unwind_spec {n s base vs i t} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s)
    (p : Pile s base vs) (hd : Holds s i t) (room : base + vs.length ≤ 2 ^ 28)
    (h : ∀ u m new, Near s u → (∀ j < base, u.array "stack" j = s.array "stack" j) →
      base + (vs ++ new).length ≤ 2 ^ 28 → Core u → Tables u → Pile u base (vs ++ new) →
      Holds u (u.scalar "result") m → m.isApp = false →
      applied m (vs ++ new) = applied t vs → Q 0 u) :
    Runs program n "unwind" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unwind) rfl rfl ?_
    simp [f_unwind, binary, truth]
    refine wp_loop (fun f u => ∃ m new, Near s u ∧ (∀ j < base, u.array "stack" j = s.array "stack" j) ∧ Core u ∧ Tables u ∧ Pile u base (vs ++ new) ∧
      Holds u (f "term") m ∧ base + (vs ++ new).length ≤ 2 ^ 28 ∧
      applied m (vs ++ new) = applied t vs)
      ⟨t, [], .refl s, fun _ _ => rfl, hs, ht, by simpa using p, by simpa using hd, by simpa using room, by simp⟩ ?_
    rintro k f u _ ⟨m, new, nr, lo, cu, tu, pu, du, ru, eu⟩
    simp [binary, truth]
    intros
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have nq := near_result u (f "term")
      obtain ⟨x, y⟩ := nq.keep cu tu
      exact h _ m new (nr.trans nq) lo ru x y (pu.result cu.levels _)
        (by simpa using (nq.grow cu.levels).holds du) (du.not_app z) eu
    · obtain ⟨g, a, rfl, dg, da⟩ := du.app_of z
      intros
      have tc : u.scalar "stackTop" < (program.width "stack").capacity := by assumption
      have cap : (program.width "stack").capacity = 268435456 := by decide
      have tp := pu.top
      rw [cap, tp] at tc
      simp only [List.length_append] at ru tc
      have np := near_pushed u (u.array "nodeRight" (f "term"))
      have w : wrap (u.scalar "stackTop" + 1) = u.scalar "stackTop" + 1 := by
        have := pu.top; have := pu.range; simp only [List.length_append] at *
        exact wrap_small (by omega) (by omega)
      rw [w]
      obtain ⟨x, y⟩ := np.keep cu tu
      refine ⟨nr.trans np, fun j hj => ?_, x, y, g, new ++ [a], ?_, (np.grow cu.levels).holds dg, ?_, ?_⟩
      · have := pu.range
        simp only [set_same, setAt, tp, List.length_append]
        rw [if_neg (by omega)]
        exact lo j hj
      · rw [← List.append_assoc]
        exact pu.push cu.levels da (by simp only [List.length_append]; omega)
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [← List.append_assoc]
        simpa [applied] using eu

/-- The real function `head_of` finds the head of a term. -/
theorem head_of_spec {n s i t} {Q : Int → State → Prop} (hs : Core s) (hd : Holds s i t)
    (h : ∀ j m vs, Holds { s with scalar := set s.scalar "result" j } j m → m.isApp = false →
      applied m vs = t → Q 0 { s with scalar := set s.scalar "result" j }) :
    Runs program n "head_of" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_head_of) rfl rfl ?_
    simp [f_head_of, binary, truth]
    refine wp_loop (fun f u => u = s ∧ ∃ m vs, Holds s (f "term") m ∧ applied m vs = t)
      ⟨rfl, t, [], by simpa using hd, rfl⟩ ?_
    rintro k f u _ ⟨rfl, m, vs, du, eu⟩
    simp [binary, truth]
    intros
    refine ⟨fun z => ?_, fun z => ?_⟩
    · exact h _ m vs (((near_result u _).grow hs.levels).holds du) (du.not_app z) eu
    · obtain ⟨g, a, rfl, dg, da⟩ := du.app_of z
      intros
      exact ⟨g, dg, vs ++ [a], by simpa [applied] using eu⟩

/-- The real function `argument_count` counts the arguments of a term. -/
theorem argument_count_spec {n s i t} {Q : Int → State → Prop} (hd : Holds s i t)
    (room : t.height ≤ 2 ^ 40)
    (h : ∀ m vs, m.isApp = false → applied m vs = t →
      Q 0 { s with scalar := set s.scalar "result" vs.length }) :
    Runs program n "argument_count" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_argument_count) rfl rfl ?_
    simp [f_argument_count, binary, truth]
    refine wp_loop (fun f u => ∃ m vs, u = { s with scalar := set s.scalar "result" vs.length } ∧
      Holds s (f "term") m ∧ applied m vs = t ∧ vs.length + m.height ≤ 2 ^ 40)
      ⟨t, [], by simp, by simpa using hd, rfl, by simpa using room⟩ ?_
    rintro k f u _ ⟨m, vs, rfl, du, eu, ru⟩
    simp [binary, truth]
    intros
    refine ⟨fun z => h m vs (du.not_app z) eu, fun z => ?_⟩
    obtain ⟨g, a, rfl, dg, da⟩ := du.app_of z
    simp only [Term.height] at ru
    have w : wrap ((vs.length : Int) + 1) = vs.length + 1 := wrap_small (by omega) (by omega)
    intros
    exact ⟨g, vs ++ [a], by simp [w, set_set], dg, by simpa [applied] using eu,
      by simp only [List.length_append, List.length_singleton]; omega⟩

def lams (ds : List Term) (b : Term) : Term := ds.foldr .lam b

/-- The state after an operation on the values of the stack. -/
structure Popped (s t : State) (base : Int) (ws : List Term) (m : Term) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  pile : Pile t base ws
  holds : Holds t (t.scalar "result") m
  outside : Outside storeNames ("stackTop" :: storeCounts ++
    ["walkEpoch", "walkBase", "walkCount", "walkLevel", "walkReversed"]) s t
  stamps : (∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch") →
    ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + 1

theorem near_top (s : State) (v : Int) :
    Near s { scalar := set s.scalar "stackTop" v, array := s.array } :=
  ⟨fun _ _ => rfl, fun _ h _ => set_other _ h⟩

abbrev dropped (s : State) (count : Nat) : State where
  scalar := set s.scalar "stackTop" (wrap (s.scalar "stackTop" - count))
  array := s.array

/-- The real function `contract` does beta reduction with the values on the stack. -/
theorem contract_spec {n s base vs i t} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s)
    (p : Pile s base vs) (hd : Holds s i t)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch")
    (ep : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62)
    (h : ∀ u ds b ws xs, t = lams ds b → vs = ws ++ xs → ds.length = xs.length →
      Popped s u base ws (b.fill xs 0) → Q 0 u) :
    Runs program n "contract" [i, base] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_contract) rfl rfl ?_
    have pr := p.range
    have pt := p.top
    simp [f_contract, binary, truth]
    refine wp_loop (fun f u => u = s ∧ f "base" = base ∧ ∃ ds b, Holds s (f "body") b ∧
      f "count" = (ds.length : Nat) ∧ ds.length ≤ vs.length ∧ t = lams ds b)
      ⟨rfl, by simp, [], t, by simpa using hd, by simp, by simp, rfl⟩ ?_
    rintro k f u _ ⟨rfl, f1, ds, b, db, f2, le, rfl⟩
    have w : wrap (u.scalar "stackTop" - ds.length) = u.scalar "stackTop" - ds.length :=
      wrap_small (by omega) (by omega)
    simp [binary, truth, f1, f2, w]
    have last : Runs program n "instantiate" [f "body", u.scalar "stackTop" - ds.length, ds.length]
        u fun _ s' => Q 0 (dropped s' ds.length) := by
      have len : (vs.drop (vs.length - ds.length)).length = ds.length := by simp; omega
      have start : u.scalar "stackTop" - ds.length = base + (vs.length - ds.length : Nat) := by
        omega
      have r : Ready u (u.scalar "stackTop" - ds.length) false (vs.drop (vs.length - ds.length)) := by
        refine ⟨hs, ht, by omega, fun j hj => ?_, stamps, ep⟩
        rw [len] at hj
        have v := p.value (vs.length - ds.length + j) (by omega)
        rw [List.getElem_drop]
        have e : base + ((vs.length - ds.length + j : Nat) : Int) =
            u.scalar "stackTop" - ds.length + j := by omega
        rw [e] at v
        simpa using v
      have go := instantiate_spec (n := n) (Q := fun _ s' => Q 0 (dropped s' ds.length)) r db fun v sv => by
        show Q 0 { scalar := set v.scalar "stackTop" (wrap (v.scalar "stackTop" - ds.length)), array := v.array }
        have top : v.scalar "stackTop" = u.scalar "stackTop" := sv.outside.scalars _ (by decide)
        rw [top, w]
        have np := near_top v (u.scalar "stackTop" - ds.length)
        have g := np.grow sv.core.levels
        obtain ⟨x, y⟩ := np.keep sv.core sv.tables
        refine h _ ds b (vs.take (vs.length - ds.length)) (vs.drop (vs.length - ds.length)) rfl
          (List.take_append_drop _ _).symm len.symm ⟨x, y, sv.grow.trans g, ⟨?_, fun j hj => ?_, ?_⟩,
            by simpa using g.holds sv.holds, ⟨fun a m => ?_, fun a m => ?_⟩, fun _ => ?_, ?_⟩
        rotate_left 3
        · refine sv.outside.arrays a fun q => m ?_
          simp only [List.mem_append, List.mem_cons, storeNames] at q ⊢
          rcases q with (q | q) | q <;> simp [q]
        · simp only [List.mem_append, List.mem_cons, not_or, storeCounts] at m
          refine (set_other _ m.1.1).trans ?_
          exact sv.outside.scalars a (by simp [walkScalars]; simp_all)
        · simpa using sv.stamps
        · simpa using sv.epoch
        · simp only [set_same, List.length_take]; omega
        · simp only [List.length_take] at hj
          rw [List.getElem_take]
          have := p.value j (by omega)
          rw [← sv.outside.arrays "stack" (by decide)] at this
          have st : v.array "stack" = u.array "stack" := sv.outside.arrays _ (by decide)
          rw [st] at this
          have q := (sv.grow.trans g).holds (p.value j (by omega))
          simpa [st] using q
        · simp only [List.length_take]; omega
      rw [len] at go
      exact go
    intros
    refine ⟨fun _ => last, fun z => ⟨fun _ => last, fun z2 => ?_⟩⟩
    obtain ⟨g, a, rfl, _, da⟩ := db.lam_of z
    intros
    have w1 : wrap ((ds.length : Int) + 1) = ds.length + 1 := wrap_small (by omega) (by omega)
    exact ⟨ds ++ [g], a, da, by simp [w1], by simp; omega, by simp [lams]⟩

/-- The real function `rebuild` applies a term to the values on the stack. -/
theorem rebuild_spec {n s base vs i t} {Q : Int → State → Prop} (hs : Core s) (ht : Tables s)
    (p : Pile s base vs) (hd : Holds s i t)
    (h : ∀ u, Popped s u base [] (applied t vs) →
      u.scalar "walkEpoch" = s.scalar "walkEpoch" → Q 0 u) :
    Runs program n "rebuild" [i, base] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_rebuild) rfl rfl ?_
    simp [f_rebuild, binary, truth]
    have nq := near_result s i
    obtain ⟨x, y⟩ := nq.keep hs ht
    refine wp_loop (fun f u => f "base" = base ∧ ∃ ws xs, vs = ws ++ xs ∧
      Popped s u base ws (applied t xs) ∧
      u.scalar "walkEpoch" = s.scalar "walkEpoch") ⟨by simp, vs, [], by simp, ⟨x, y, nq.grow hs.levels,
        p.result hs.levels _, by simpa [applied] using (nq.grow hs.levels).holds hd,
        ⟨fun _ _ => rfl, fun a m => set_other _ fun e => m (by simp [e, storeCounts])⟩,
        fun q => by simpa using q, by simp; omega⟩, by simp⟩ ?_
    rintro k f u _ ⟨f1, ws, xs, rfl, pu, ee⟩
    have pt := pu.pile.top
    simp [binary, truth, f1]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl : ws = [] := List.length_eq_zero_iff.1 (by omega)
      exact h u pu ee
    · have ne : ws ≠ [] := by rintro rfl; simp at pt; omega
      obtain ⟨us, a, rfl⟩ : ∃ us a, ws = us ++ [a] :=
        ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
      have pr := pu.pile.range
      simp only [List.length_append, List.length_singleton] at pt pr
      have w : wrap (u.scalar "stackTop" - 1) = base + us.length := by
        rw [wrap_small (by omega) (by omega)]; omega
      have va := pu.pile.value us.length (by simp)
      simp only [List.getElem_concat_length] at va
      intros
      rw [w]
      have np : Near u { scalar := set u.scalar "stackTop" (base + us.length), array := u.array } :=
        ⟨fun _ _ => rfl, fun _ h _ => set_other _ h⟩
      have g := np.grow pu.core.levels
      obtain ⟨x', y'⟩ := np.keep pu.core pu.tables
      refine make_node_spec x' y' (.app (by simpa using g.holds pu.holds) (g.holds va)) fun v mv => ?_
      refine ⟨us, a :: xs, by simp, ⟨mv.core, mv.tables, (pu.grow.trans g).trans mv.grow, ⟨?_,
        fun j hj => ?_, by omega⟩, by simpa [applied] using mv.holds,
        ⟨fun b m => ?_, fun b m => ?_⟩, fun q => ?_, ?_⟩, ?_⟩
      rotate_left 2
      · rw [mv.outside.arrays b fun q => m (by simp [storeNames, q])]
        exact pu.outside.arrays b m
      · rw [mv.outside.scalars b fun q => m (by simp at q; rcases q with q | q <;> simp [q, storeCounts])]
        rw [← pu.outside.scalars b m]
        exact set_other _ fun q => m (by simp [q])
      · rw [mv.outside.arrays _ (by decide), mv.outside.scalars _ (by decide)]
        simpa using pu.stamps q
      · rw [mv.outside.scalars _ (by decide)]
        simpa using pu.epoch
      · rw [mv.outside.scalars _ (by decide)]; simpa using ee
      · rw [mv.outside.scalars _ (by decide)]; simp
      · have q := pu.pile.value j (by simp; omega)
        rw [List.getElem_append_left hj] at q
        rw [mv.outside.arrays "stack" (by decide)]
        exact (g.trans mv.grow).holds q

/-- Values without open variables can be replaced one at a time. -/
theorem fill_concat {a : Term} (ca : a.bound = 0) (xs : List Term) : ∀ (t : Term) (k),
    t.fill (xs ++ [a]) k = (t.fill [a] (k + xs.length)).fill xs k := by
  intro t
  induction t with
  | var n =>
    intro k
    simp only [Term.fill]
    by_cases h1 : n < k
    · simp [h1, show n < k + xs.length by omega, Term.fill]
    · by_cases h2 : n < k + xs.length
      · have h3 : n - k < xs.length := by omega
        simp [h1, h2, Term.fill, List.getElem?_append_left h3, List.getElem?_eq_getElem h3]
      · by_cases h3 : n = k + xs.length
        · subst h3
          have e : k + xs.length - k = xs.length := by omega
          simp only [h1, ite_false, e, List.getElem?_concat_length, Option.getD_some,
            Nat.lt_irrefl, Nat.sub_self, List.getElem?_cons_zero]
          exact (fill_closed xs (by omega)).symm
        · have e1 : (xs ++ [a])[n - k]? = none := List.getElem?_eq_none (by simp; omega)
          have e2 : [a][n - (k + xs.length)]? = none := List.getElem?_eq_none (by simp; omega)
          have e3 : xs[n - 1 - k]? = none := List.getElem?_eq_none (by omega)
          simp only [h1, h2, ite_false, e1, e2, Option.getD_none, List.length_append,
            List.length_singleton, Term.fill, show ¬n - 1 < k by omega, e3]
          congr 1; omega
  | app f a x y => intro k; simp only [Term.fill, x, y]
  | lam f a x y => intro k; simp only [Term.fill, x, y, Nat.add_right_comm]
  | pi f a x y => intro k; simp only [Term.fill, x, y, Nat.add_right_comm]
  | letE t v b x y z => intro k; simp only [Term.fill, x, y, z, Nat.add_right_comm]
  | proj f i e x => intro k; simp only [Term.fill, x]
  | _ => intros; rfl

theorem fill_lams (ds : List Term) (b : Term) (xs k) : ∃ es, es.length = ds.length ∧
    (lams ds b).fill xs k = lams es (b.fill xs (k + ds.length)) := by
  induction ds generalizing k with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨es, l, e⟩ := ih (k + 1)
    refine ⟨d.fill xs k :: es, by simp [l], ?_⟩
    simp only [lams, List.foldr_cons, Term.fill, List.length_cons] at e ⊢
    rw [e]; simp only [Nat.add_assoc, Nat.add_comm 1]

theorem applied_conv {E} (ws : List Term) : ∀ {t u : Term} {e}, Reads (applied t ws) e →
    (∀ x, Reads t x → ∃ y, Reads u y ∧ Conv E x y) → ∃ y, Reads (applied u ws) y ∧ Conv E e y := by
  induction ws with
  | nil => intro t u e r h; exact h e r
  | cons a ws ih =>
    intro t u e r h
    simp only [applied, List.foldr_cons] at r ⊢
    cases r with
    | app rf ra =>
      obtain ⟨y, ry, cy⟩ := ih rf h
      exact ⟨_, .app ry ra, .app cy (.refl _)⟩

/-- The result of `contract` is equal to its argument in the typing theory. -/
theorem contract_conv {E} (ws : List Term) {b : Term} : ∀ (n) {ds xs : List Term} {e},
    ds.length = n → ds.length = xs.length → (∀ x ∈ xs, x.bound = 0) →
    Reads (applied (lams ds b) (ws ++ xs)) e →
    ∃ y, Reads (applied (b.fill xs 0) ws) y ∧ Conv E e y := by
  intro n ds xs e hn hl hc r
  have split : applied (lams ds b) (ws ++ xs) = applied (applied (lams ds b) xs) ws := by
    simp [applied]
  rw [split] at r
  refine applied_conv ws r ?_
  clear r split e
  induction n generalizing ds xs b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.length_eq_zero_iff.1 (hl.symm.trans hn)
    exact fun x rx => ⟨x, by simpa [applied, lams, fill_nil] using rx, .refl _⟩
  | succ n ih =>
    intro x rx
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have ne : xs ≠ [] := by rintro rfl; simp at hl
    obtain ⟨us, a, rfl⟩ : ∃ us a, xs = us ++ [a] :=
      ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    simp only [List.length_cons, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] at hn hl
    simp only [List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff] at hl
    have ca : a.bound = 0 := hc a (by simp)
    obtain ⟨es, le, ee⟩ := fill_lams ds b [a] 0
    have first : applied (lams (d :: ds) b) (us ++ [a]) =
        applied (.app (.lam d (lams ds b)) a) us := by simp [applied, lams]
    rw [first] at rx
    obtain ⟨y, ry, cy⟩ := applied_conv (E := E) us (u := (lams ds b).fill [a] 0) rx fun z rz => by
      cases rz with
      | app rf ra => cases rf with
        | lam rd rb => exact ⟨_, rb.fill ra ca 0, .beta _ _ _⟩
    rw [ee] at ry
    obtain ⟨z, rz, cz⟩ := ih (by omega) (by omega) (fun q hq => hc q (by simp [hq])) y ry
    refine ⟨z, ?_, cy.trans cz⟩
    rw [fill_concat ca us b 0, ← hl]
    exact rz

end Lanoda.Shell
