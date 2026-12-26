import Lanoda.Shell.Binder
namespace Lanoda.Shell
open Kernel

/-- Each constant that the kernel can see has an entry, and the type in the entry is its type. -/
def Declares {R : Setting} (T : Typing R) (us : List Nat) (s : State) : Prop := ∀ c, Visible s c →
  ∃ ps t, Entry s "constantType" c ps t ∧ Closes t ∧ ∀ ls m k, (∀ l ∈ ls, l.Scoped us) →
    ps.length = ls.length → Like m (t.instLevels (assign ps ls)) → T.typed k (.const c ls) m

/-- Each entry of a cache of types is correct. -/
def TypeCache {R : Setting} (T : Typing R) (name : String) (c : Int) (s : State) : Prop :=
  ∀ i, s.array name i ≠ 0 → ∃ t A, Holds s i t ∧ Holds s (s.array name i) A ∧ T.typed c t A ∧ Closes A

/-- The cache that `infer` writes. -/
def noted (s : State) (name : String) (i : Int) : State :=
  { s with array := set s.array name (setAt (s.array name) i (s.scalar "result")) }

/-- The rules for the terms without subterms, and the facts about the state that `infer` needs. -/
structure Judging {R : Setting} (T : Typing R) (us : List Nat) : Prop where
  free : ∀ {c n A}, T.typed c (.free n A) A
  sort : ∀ {c l}, l.Scoped us → T.typed c (.sort l) (.sort (.succ l))
  checked : ∀ {c t A}, T.typed 1 t A → T.typed c t A
  plain : ∀ {c t A}, c ≠ 1 → T.typed c t A → T.typed 0 t A
  declares : ∀ {s}, R.good s → Declares T us s
  active : ∀ {s}, R.good s → ∀ m : Nat, s.array "activeLevel" m = s.scalar "currentDeclaration" → m ∈ us
  cacheChecked : ∀ {s}, R.good s → TypeCache T "inferChecked" 1 s
  cachePlain : ∀ {s}, R.good s → TypeCache T "inferPlain" 0 s
  noteChecked : ∀ {s i}, R.good s → TypeCache T "inferChecked" 1 (noted s "inferChecked" i) →
    R.good (noted s "inferChecked" i)
  notePlain : ∀ {s i}, R.good s → TypeCache T "inferPlain" 0 (noted s "inferPlain" i) →
    R.good (noted s "inferPlain" i)

/-- What a function must do that gives the type of a term with the tag `tag`. -/
def CallSpec {R : Setting} (T : Typing R) (name : String) (extra : Int → List Int) (tag : Int) (n : Nat) :
    Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → tagOf s i = tag →
    Closes t → T.ready c t →
    (∀ u A, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) →
    Runs program n name (i :: extra c) s Q

/-- What `infer_projection` must do. It starts walks, and earlier fuel pays for them. `ok` selects the
terms. -/
def FieldSpec {R : Setting} (T : Typing R) (ok : Term → Prop) (n : Nat) : Prop :=
  ∀ {z s i t c} {Q : Int → State → Prop}, ok t → Went R (s.scalar "stackTop") z s →
    cost s + 2 ^ 32 ≤ cost z → cost z ≤ 2 ^ 61 → Defines R z → Holds s i t → tagOf s i = 8 →
    Closes t → T.ready c t →
    (∀ u A, Went R (s.scalar "stackTop") z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) →
    Runs program n "infer_projection" [i, c] s Q

/-- What `known_constant` must do for a numeral. The kernel then checks that `Nat` is inductive. -/
def NumeralSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : State → Prop}, Inv R s → Defines R s → Holds s i t → tagOf s i = 9 →
    T.ready c t → (∀ u A, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q u) →
    Runs program n "known_constant" [1] s fun _ u =>
      u.array "constantKind" (u.array "knownName" 1) = 6 → Q u

theorem remember_went {R : Setting} {s i n} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ y, (∀ base, Went R base s y) → y.scalar "stackTop" = s.scalar "stackTop" →
      y.scalar "result" = s.scalar "result" → Q 0 y) : Runs program n "remember" [i] s Q := by
  refine remember_spec fun y o => ?_
  have ys : ∀ z, z ≠ "cacheCount" → y.scalar z = s.scalar z := fun z hz =>
    o.scalars z (by simpa using hz)
  obtain ⟨c1, c2, c3⟩ := stores_keep (t := y) w.core w.tables
    (fun b hb => o.arrays b (by
      intro q; simp only [List.mem_singleton] at q; subst q; revert hb; decide))
    (fun z hz => ys z (by rintro rfl; revert hz; decide))
  have sy : Soft s y := by
    refine ⟨c1, c2, c3, ⟨fun b hb => o.arrays b fun q => hb ?_, fun b hb => o.scalars b fun q => hb ?_⟩,
      fun q => by rw [o.arrays _ (by decide), ys _ (by decide)]; exact q⟩
    · simp only [List.mem_singleton] at q; subst q; decide
    · simp only [List.mem_singleton] at q; subst q; decide
  have ny := w.numbers
  have ec : cost y = cost s := by simp only [cost, ys _ (show "walkEpoch" ≠ "cacheCount" by decide),
    ys _ (show "fuel" ≠ "cacheCount" by decide)]
  exact h y (fun base => sy.went w ⟨by rw [ys _ (by decide)]; exact ny.fuel,
    by rw [ys _ (by decide)]; exact ny.epoch, by rw [ec]; exact ny.cost,
    by rw [ys _ (by decide)]; exact ny.stack⟩ (fun _ _ => by rw [o.arrays _ (by decide)])
    (Int.le_of_eq ec)) (ys _ (by decide)) (ys _ (by decide))

theorem Inv.noted {R : Setting} {s a i base} (w : Inv R s) (ha : a = "inferChecked" ∨ a = "inferPlain")
    (g : R.good (noted s a i)) : Went R base s (noted s a i) := by
  have out : ∀ b, b ∉ ["inferChecked", "inferPlain"] → (Shell.noted s a i).array b = s.array b :=
    fun b hb => set_other _ (by
      rintro rfl; exact hb (by rcases ha with rfl | rfl <;> decide))
  obtain ⟨x, y, gr⟩ := stores_keep (t := Shell.noted s a i) w.core w.tables
    (fun b hb => out b (by revert b; decide)) fun x hx => rfl
  refine ⟨⟨x, y, fun x => by rw [out _ (by decide)]; exact w.zeroed x,
    by rw [out _ (by decide)]; exact w.stamps,
    ⟨w.numbers.fuel, w.numbers.epoch, w.numbers.cost, w.numbers.stack⟩, fun k hk => ?_, fun b hb k hk => ?_, g, (gr.numerals w.numerals).1⟩, gr,
    fun k _ => by rw [out _ (by decide)], fun b hb => out b (by revert b; decide),
    fun _ _ => rfl, Int.le_refl _⟩
  · rw [out _ (by decide)] at hk
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded k hk
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [out _ (by decide)]; exact y1.grow gr (out _ (by decide)) (out _ (by decide))
    · rw [out _ (by decide)]; exact gr.lists y2
    · rw [out _ (by decide)]; exact gr.holds y3
  · rw [out b (by clear hk; revert b; decide)] at hk ⊢
    obtain ⟨t, m, x1, x2, x3⟩ := w.reduced b hb k hk
    exact ⟨t, m, gr.holds x1, gr.holds x2, x3⟩

theorem TypeCache.noted {R : Setting} {T : Typing R} {s a i c t A} (h : TypeCache T a c s) (g : Grow s (noted s a i))
    (ht : Holds s i t) (hA : Holds s (s.scalar "result") A) (ty : T.typed c t A) (cl : Closes A) :
    TypeCache T a c (noted s a i) := by
  intro k hk
  simp only [Shell.noted, set_same, setAt] at hk
  have e : (Shell.noted s a i).array a k = if k = i then s.scalar "result" else s.array a k := by
    simp [Shell.noted, setAt]
  rw [e]
  split at hk
  · next q => subst q; rw [if_pos rfl]; exact ⟨t, A, g.holds ht, g.holds hA, ty, cl⟩
  · next q =>
    rw [if_neg q]
    obtain ⟨t', A', x, y, z⟩ := h k hk
    exact ⟨t', A', g.holds x, g.holds y, z⟩

/-- The last part of `infer` puts the type into a cache. -/
theorem note_type {R : Setting} {T : Typing R} {us} (J : Judging T us) {n s u i t A c}
    {Q : Int → State → Prop} (hd : Holds s i t) (w : Went R (s.scalar "stackTop") s u)
    (e : u.scalar "stackTop" = s.scalar "stackTop") (hA : Holds u (u.scalar "result") A)
    (ty : T.typed c t A) (cl : Closes A)
    (h : ∀ u A, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) :
    Runs program n "remember" [i] u fun _ y =>
      (c = 1 → Q 0 (noted y "inferChecked" i)) ∧ (c ≠ 1 → Q 0 (noted y "inferPlain" i)) := by
  refine remember_went w.inv fun y wy e1 e2 => ?_
  have wsy := w.trans (wy _) (Int.le_refl _)
  have hy : Holds y (y.scalar "result") A := by rw [e2]; exact (wy 0).grow.holds hA
  have gr : ∀ a, a = "inferChecked" ∨ a = "inferPlain" → Grow y (noted y a i) := fun a ha =>
    (stores_keep (t := noted y a i) wsy.inv.core wsy.inv.tables (fun b hb => set_other _ (by
      rintro rfl; rcases ha with rfl | rfl <;> revert hb <;> decide)) fun x hx => rfl).2.2
  have fin : ∀ a, a = "inferChecked" ∨ a = "inferPlain" → R.good (noted y a i) → Q 0 (noted y a i) :=
    fun a ha g => h _ A (wsy.trans (wsy.inv.noted ha g) (Int.le_refl _))
      (e1.trans e) ((gr a ha).holds hy) ty cl
  constructor
  · rintro rfl
    exact fin _ (.inl rfl) (J.noteChecked wsy.inv.good
      ((J.cacheChecked wsy.inv.good).noted (gr _ (.inl rfl)) (wsy.grow.holds hd) hy ty cl))
  · intro c1
    exact fin _ (.inr rfl) (J.notePlain wsy.inv.good
      ((J.cachePlain wsy.inv.good).noted (gr _ (.inr rfl)) (wsy.grow.holds hd) hy (J.plain c1 ty) cl))

/-- `infer` for a constant. -/
theorem infer_constant {R : Setting} {T : Typing R} {us} (J : Judging T us) {n z s c ls j k base}
    {Q : Int → State → Prop} (w : Went R base z s) (paid : cost s + 1 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (sc : ∀ l ∈ ls, l.Scoped us) (hl : Lists s j ls)
    (h : ∀ u A, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed k (.const c ls) A → Closes A → Q 0 u) :
    Runs program n "constant_type" [c, j] s Q := by
  have num := w.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  by_cases v : Visible s c
  · obtain ⟨ps, t, e, ct, ty⟩ := J.declares w.inv.good c v
    refine constant_type_spec ⟨w.inv.core, w.inv.tables, w.inv.zeroed, w.inv.stamps, by omega⟩ e hl
      fun u m ku _ _ len hm lk => ?_
    have q1 : Soft s u := soft_kept (e := 1) ⟨ku.core, ku.tables, ku.grow, ku.outside, ku.stamps, ku.epoch⟩
    have u1 : u.scalar "fuel" = s.scalar "fuel" := ku.outside.scalars _ (by decide)
    have u2 := ku.epoch
    have u3 : u.scalar "stackTop" = s.scalar "stackTop" := ku.outside.scalars _ (by decide)
    have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
    refine h u m (w.paid q1 ⟨by omega, by omega, by omega, by rw [u3]; exact num.stack⟩
      (fun _ _ => by rw [ku.outside.arrays _ (by decide)]) (by omega)) u3 hm (ty ls m k sc len lk) ?_
    simp only [Closes] at ct ⊢
    rw [lk.bound, instLevels_bound]; exact ct
  · cases n with
    | zero => exact runs_zero
    | succ n =>
      refine runs_succ (k := f_constant_type) rfl rfl ?_
      simp [f_constant_type, binary, truth]
      refine visible_spec fun r q => ?_
      intro z
      exact absurd (q z) v

/-- The real function `level_successor`, with the exact level that it makes. -/
theorem successor_exact {n s i l} {Q : Int → State → Prop} (hs : Store s) (hi : Den s i l)
    (h : ∀ t, Built s t (.succ l) → Den t (t.scalar "result") (.succ l) → Q 0 t) :
    Runs program n "level_successor" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_successor) rfl rfl ?_
    simp [f_level_successor]
    exact make_level_spec hs (.succ hi) fun t a b c e => h t ⟨a, b, c, e.means⟩ e

/-- `infer` for a universe. -/
theorem infer_universe {R : Setting} {T : Typing R} {us} (J : Judging T us) {n z s i l k base}
    {Q : Int → State → Prop} (w : Went R base z s) (sc : l.Scoped us) (hl : Den s i l)
    (h : ∀ u A, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed k (.sort l) A → Closes A → Q 0 u) :
    Runs program n "level_successor" [i] s fun _ y =>
      Runs program n "make_node" [2, y.scalar "result", 0] y Q := by
  refine successor_exact w.inv.core.levels hl fun y b dy => ?_
  have q1 := soft_built b w.inv.core w.inv.tables
  refine make_node_spec q1.core q1.tables (.sort dy) fun u mu => ?_
  have q2 := q1.trans (soft_made mu)
  have num := w.inv.numbers
  have sc' : ∀ x ∈ ["stackTop", "walkEpoch", "fuel"], u.scalar x = s.scalar x := fun x hx =>
    (mu.outside.scalars x (by revert hx x; decide)).trans (by
      by_cases e : x = "fuel"
      · subst e; exact b.fuel
      · exact b.outside.scalars x (by revert hx x; decide))
  have ec : cost u = cost s := by simp only [cost, sc' "walkEpoch" (by decide), sc' "fuel" (by decide)]
  exact h u _ (w.paid q2 ⟨by rw [sc' _ (by decide)]; exact num.fuel,
    by rw [sc' _ (by decide)]; exact num.epoch, by rw [ec]; exact num.cost,
    by rw [sc' _ (by decide)]; exact num.stack⟩ (fun _ _ => by
      rw [mu.outside.arrays _ (by decide), b.outside.arrays _ (by decide)])
    (by rw [ec]; exact w.cost)) (sc' _ (by decide)) mu.holds (J.sort sc) rfl

def scopeLoop : Stmt :=
  .loop (.arith (.bin "!=" (.loc "level") (.lit 0)))
    (.seq (.run (.call "scope_level" [.load "pairFirst" (.loc "level")]))
      (.setLoc "level" (.load "pairSecond" (.loc "level")))) .skip

/-- `infer` checks that each level of a constant uses only the parameters of the declaration. -/
theorem scope_loop {n s j ls us f} (hs : Store s)
    (ac : ∀ m : Nat, s.array "activeLevel" m = s.scalar "currentDeclaration" → m ∈ us)
    (hl : Lists s j ls) (hj : f "level" = j) :
    Wp program n scopeLoop f s fun r g u => r = .next ∧ u = s ∧ g "term" = f "term" ∧
      g "checked" = f "checked" ∧ ∀ l ∈ ls, l.Scoped us := by
  refine wp_loop (fun g u => u = s ∧ g "term" = f "term" ∧ g "checked" = f "checked" ∧
    ∃ xs ys, ls = xs ++ ys ∧ (∀ l ∈ xs, l.Scoped us) ∧ Lists s (g "level") ys)
    ⟨rfl, rfl, rfl, [], ls, rfl, by simp, by rw [hj]; exact hl⟩ ?_
  rintro k g u _ ⟨rfl, g1, g2, xs, ys, rfl, sx, ly⟩
  simp [binary, truth, g1, g2]
  intros
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [z] at ly
    cases ly with
    | nil => simpa using sx
    | cons p _ _ => exact absurd p.1 (by omega)
  · intros
    generalize e : g "level" = q at ly z ⊢
    cases ly with
    | nil => exact absurd rfl z
    | @cons p l ls' pp dl ll =>
      refine scope_level_spec hs ac dl fun sl => ?_
      intros
      refine ⟨rfl, xs ++ [l], ls', by simp, ?_, ll⟩
      intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | rfl
      · exact sx m h
      · exact sl

/-- The real function `infer`, when the functions that it calls are correct. -/
theorem infer_step {R : Setting} (rr : Reduces R.rel) (T : Typing R) {us} (J : Judging T us) {n}
    (hi : ∀ m < n, InferSpec T m) (hs : ∀ m < n, SortSpec T m) (he : ∀ m < n, EqualSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (hp : ∀ m < n, FieldSpec T (fun _ => True) m)
    (hw : ∀ m < n, CallSpec T "string_type" (fun _ => []) 10 m)
    (hn : ∀ m < n, NumeralSpec T m) : InferSpec T n := by
  intro s i t c Q w df hd cl rd h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer) rfl rfl ?_
    have num := w.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n3 := num.cost
    have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
    have early : ∀ j A, Holds s j A → T.typed c t A → Closes A →
        Q 0 { s with scalar := set s.scalar "result" j } := fun j A a b d =>
      h _ A (w.result j) (by simp) (by simpa using (w.result (base := 0) j).grow.holds a) b d
    have fin : ∀ (u : State) (A : Term), Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u (u.scalar "result") A → T.typed c t A →
        Closes A → Runs program n "remember" [i] u fun _ y =>
          (c = 1 → Q 0 (noted y "inferChecked" i)) ∧ (c ≠ 1 → Q 0 (noted y "inferPlain" i)) :=
      fun u A wu tu hu ru cu => note_type J hd wu tu hu ru cu h
    have paid : ∀ v fu, 1 ≤ s.scalar "fuel" → fu = s.scalar "fuel" - 1 →
        Went R (s.scalar "stackTop") s ⟨set (set s.scalar "result" v) "fuel" fu, s.array⟩ ∧
        cost ⟨set (set s.scalar "result" v) "fuel" fu, s.array⟩ + 2 ^ 32 = cost s := by
      rintro v _ fu rfl
      have ec : cost ⟨set (set s.scalar "result" v) "fuel" (s.scalar "fuel" - 1), s.array⟩ + 2 ^ 32 =
          cost s := by simp [cost]; omega
      have wr := w.result (base := s.scalar "stackTop") v
      have q := soft_spent wr.inv.core wr.inv.tables
      simp only [spent, set_other _ (show "fuel" ≠ "result" by decide)] at q
      exact ⟨wr.paid q ⟨by simp; omega, by simpa using n2, by omega, by simpa using num.stack⟩
        (fun _ _ => rfl) (by omega), ec⟩
    simp [f_infer, binary, truth]
    intros
    refine ⟨fun z => ?_, fun _ => ?_⟩
    · obtain ⟨m, A, rfl⟩ : ∃ m A, t = .free m A := by
        cases hd with
        | free => exact ⟨_, _, rfl⟩
        | _ => simp_all [tagOf]
      have ns := (w.core.of hd).nested
      intros
      exact early _ A hd.free_of.2 J.free ns.1
    intros
    refine ⟨fun z => ?_, fun _ => ?_⟩
    · obtain ⟨t', A, x, y, ty, ca⟩ := J.cacheChecked w.good i z
      intros
      exact early _ A y (hd.unique x ▸ J.checked ty) ca
    intros
    refine ⟨fun c0 => ?_, fun _ => ?_⟩
    case' refine_1 =>
      intros
      refine ⟨fun z => ?_, fun _ => ?_⟩
      · obtain ⟨t', A, x, y, ty, ca⟩ := J.cachePlain w.good i z
        intros
        simp only [set_set]
        exact early _ A y (by rw [hd.unique x, c0]; exact ty) ca
      simp only [set_set]
    all_goals
      refine spend_spec (by simpa using n1) (by simp; omega) fun fu => ?_
      simp only [set_other _ (show "fuel" ≠ "result" by decide)] at fu ⊢
      obtain ⟨wp, cp⟩ := paid _ _ fu rfl
      generalize ex : State.mk (set (set s.scalar "result" _) "fuel" _) s.array = x at wp cp ⊢
      have xa : x.array = s.array := by rw [← ex]
      have xt : x.scalar "stackTop" = s.scalar "stackTop" := by rw [← ex]; simp
      have dx : Holds x i t := wp.grow.holds hd
      have fx := df.went wp
      have wx : Went R (x.scalar "stackTop") s x := by rw [xt]; exact wp
      have tx : ∀ k, bits (· &&& ·) (s.array "nodeTag" i) 15 = k → tagOf x i = k := fun k h => by
        rw [tagOf, xa]; exact h
      have fin' : ∀ (u : State) (A : Term), Went R (x.scalar "stackTop") s u →
          u.scalar "stackTop" = x.scalar "stackTop" → Holds u (u.scalar "result") A → T.typed c t A →
          Closes A → Runs program n "remember" [i] u fun _ y =>
            (c = 1 → Q 0 (noted y "inferChecked" i)) ∧ (c ≠ 1 → Q 0 (noted y "inferPlain" i)) := by
        rw [xt]; exact fin
      clear ex
      intros
      refine ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ =>
        ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ z => ?_⟩⟩⟩⟩⟩⟩⟩⟩
      · refine infer_apply_step rr T (fun m hm => hi m (by omega)) (fun m hm => hf m (by omega))
          (fun m hm => he m (by omega)) wx (by omega) n3 df dx cl rd fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · obtain ⟨ls, rfl, dl⟩ := dx.const_of (tx _ z)
        intros
        change Wp program n scopeLoop _ x _
        refine (scope_loop wp.inv.core.levels (J.active wp.inv.good) dl (by simp [xa])).mono ?_
        rintro r f' u ⟨e, rfl, f1, f2, sl⟩
        have f1' : f' "term" = i := by rw [f1]; simp
        have f2' : f' "checked" = c := by rw [f2]; simp
        rw [f1', f2']
        refine ⟨fun _ => ?_, fun q => absurd e q⟩
        intros
        refine infer_constant (k := c) J wx (by omega) n3 sl dl fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · refine infer_lambda_step T (fun m hm => hi m (by omega)) (fun m hm => hs m (by omega))
          wx (by omega) n3 df dx cl rd fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · refine infer_forall_step T (fun m hm => hs m (by omega))
          wx (by omega) n3 df dx cl rd fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · obtain ⟨l, rfl, dl⟩ := dx.sort_of (tx _ z)
        intros
        rw [← xa]
        refine scope_level_spec wp.inv.core.levels (J.active wp.inv.good) dl fun sl => ?_
        intros
        refine (infer_universe (n := n) (k := c) (Q := fun _ u => Runs program n "remember" [i] u fun _ y =>
          (c = 1 → Q 0 (noted y "inferChecked" i)) ∧ (c ≠ 1 → Q 0 (noted y "inferPlain" i))) J wx sl dl fun u A wu tu hu ru cu =>
          (fin' u A wu tu hu ru cu)).mono fun _ y q => q.mono fun _ y q => q.mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · refine hp n (by omega) trivial wx (by omega) n3 df dx (tx _ z) cl rd fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · obtain ⟨D, v, b, rfl, _⟩ := dx.let_of (tx _ z)
        refine infer_let_step T (fun m hm => hi m (by omega)) (fun m hm => hs m (by omega))
          (fun m hm => he m (by omega)) wx (by omega) n3 (Int.le_refl _) df dx cl rd
          fun u A wu tu hu ru cu => ?_
        exact (fin' u A wu tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · refine (hn n (by omega) (c := c) wp.inv fx dx (tx _ z) rd fun u A wu tu hu ru cu =>
          fin' u A (wx.trans wu (Int.le_refl _)) tu hu ru cu).mono fun _ u q => ?_
        intros
        exact (q (by assumption)).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩
      · refine hw n (by omega) (c := c) wp.inv fx dx (tx _ z) cl rd fun u A wu tu hu ru cu => ?_
        exact (fin' u A (wx.trans wu (Int.le_refl _)) tu hu ru cu).mono fun _ y q =>
          ⟨fun a => by intros; exact q.1 a, fun a => by intros; exact q.2 a⟩

/-- What the functions for types must do with the fuel `n`. -/
structure Checks {R : Setting} (T : Typing R) (n : Nat) : Prop where
  infer : InferSpec T n
  sort : SortSpec T n
  equal : EqualSpec T n
  projection : FieldSpec T (fun _ => True) n
  text : CallSpec T "string_type" (fun _ => []) 10 n
  numeral : NumeralSpec T n

/-- The functions that have no proof yet. Each one can use the others with less fuel. -/
structure Unproven {R : Setting} (T : Typing R) : Prop where
  projects : ∀ s, R.good s → Projects R s
  text : ∀ n, TextSpec R n
  recursor : ∀ n, (∀ m < n, Correct R (Checks T) m) → RecursorSpec R n
  natural : ∀ n, (∀ m < n, Correct R (Checks T) m) → StepSpec R "reduce_natural" [] n
  equal : ∀ n, (∀ m < n, Correct R (Checks T) m) → EqualSpec T n
  projection : ∀ n, (∀ m < n, Correct R (Checks T) m) →
    FieldSpec T (fun _ => True) n
  stringType : ∀ n, (∀ m < n, Correct R (Checks T) m) → CallSpec T "string_type" (fun _ => []) 10 n
  numeral : ∀ n, (∀ m < n, Correct R (Checks T) m) → NumeralSpec T n

/-- The induction on the fuel that joins the reductions and the functions for types. -/
theorem checks {R : Setting} (rr : Reduces R.rel)
    (inside : ∀ f k {a b}, R a b → R (.proj f k a) (.proj f k b)) (T : Typing R) {us}
    (J : Judging T us) (un : Unproven T) (n) : Correct R (Checks T) n :=
  reductions rr inside ⟨un.projects, un.text, un.recursor, un.natural, fun n ih =>
    ⟨infer_step rr T J (fun m q => (ih m q).others.infer) (fun m q => (ih m q).others.sort)
      (fun m q => (ih m q).others.equal) (fun m q => (ih m q).full)
      (fun m q => (ih m q).others.projection) (fun m q => (ih m q).others.text)
      (fun m q => (ih m q).others.numeral),
      infer_sort_step T (fun m q => (ih m q).others.infer) (fun m q => (ih m q).full),
      un.equal n ih, un.projection n ih, un.stringType n ih, un.numeral n ih⟩⟩ n

end Lanoda.Shell
