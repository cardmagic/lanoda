import Lanoda.Shell.Proofs
/-! `equal_arguments` and `equal_applications`, when their calls of `equal` are correct. -/
namespace Lanoda.Shell
open Kernel

/-- `f` and `g` are what is left of `t` and `m`, after the removal of arguments in pairs. `E` relates
the two arguments of each pair. -/
inductive Spines (E : Term → Term → Prop) (t m : Term) : Term → Term → Prop
  | refl : Spines E t m t m
  | step {f g a b} : Spines E t m (.app f a) (.app g b) → E a b → Spines E t m f g

theorem Spines.mono {E F : Term → Term → Prop} {t m f g} (h : Spines E t m f g)
    (q : ∀ a b, E a b → F a b) : Spines F t m f g := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact .step ih (q _ _ e)

/-- The stack holds the pairs `ps` from `base`. -/
structure Pairs (s : State) (base : Int) (ps : List (Term × Term)) : Prop where
  top : s.scalar "stackTop" = base + 2 * ps.length
  left : ∀ k (h : k < ps.length), Holds s (s.array "stack" (base + 2 * k)) ps[k].1
  right : ∀ k (h : k < ps.length), Holds s (s.array "stack" (base + 2 * k + 1)) ps[k].2
  range : 0 ≤ base ∧ base + 2 * ps.length ≤ 2 ^ 28

/-- Two closed terms that have types in one context. -/
def Fit {R : Setting} (T : Typing R) (t m : Term) : Prop := Closes t ∧ Closes m ∧ T.both t m

/-- The rules for `equal` on applications. -/
structure Congruent {R : Setting} (T : Typing R) : Prop where
  refl : ∀ t, T.same t t
  app : ∀ {f g a b}, T.both (.app f a) (.app g b) → T.same f g → T.same a b → T.same (.app f a) (.app g b)
  function : ∀ {f g a b}, T.both (.app f a) (.app g b) → T.both f g
  argument : ∀ {f g a b}, T.both (.app f a) (.app g b) → T.both a b

theorem Fit.app {R : Setting} {T : Typing R} (C : Congruent T) {f a g b}
    (h : Fit T (.app f a) (.app g b)) : Fit T f g ∧ Fit T a b := by
  obtain ⟨c, c', r⟩ := h
  simp only [Closes, Term.bound] at c c'
  exact ⟨⟨by simp only [Closes]; omega, by simp only [Closes]; omega, C.function r⟩,
    by simp only [Closes]; omega, by simp only [Closes]; omega, C.argument r⟩

/-- Two values go onto the stack. -/
def pushed2 (s : State) (a b : Int) : State where
  scalar := set s.scalar "stackTop" (s.scalar "stackTop" + 2)
  array := set s.array "stack" (setAt (setAt (s.array "stack") (s.scalar "stackTop") a)
    (s.scalar "stackTop" + 1) b)

theorem near_pushed2 (s a b) : Near s (pushed2 s a b) :=
  ⟨fun _ h => set_other _ h, fun _ h _ => set_other _ h⟩

theorem Pairs.push {s base ps i j a b} (p : Pairs s base ps) (hs : Store s) (ha : Holds s i a)
    (hb : Holds s j b) (room : base + 2 * ps.length + 2 ≤ 2 ^ 28) :
    Pairs (pushed2 s i j) base (ps ++ [(a, b)]) := by
  have g := (near_pushed2 s i j).grow hs
  have tp := p.top
  refine ⟨by simp [pushed2, tp]; omega, fun k h => ?_, fun k h => ?_, by have := p.range; simp; omega⟩
  · simp only [List.length_append, List.length_singleton] at h
    by_cases e : k = ps.length
    · subst e
      have ne : ¬ base + 2 * (ps.length : Int) = base + 2 * ps.length + 1 := by omega
      simpa [pushed2, setAt, tp, ne] using g.holds ha
    · have lt : k < ps.length := by omega
      have := g.holds (p.left k lt)
      simp only [pushed2, set_same, setAt, tp] at this ⊢
      rw [if_neg (by omega), if_neg (by omega), List.getElem_append_left lt]
      exact this
  · simp only [List.length_append, List.length_singleton] at h
    by_cases e : k = ps.length
    · subst e
      simpa [pushed2, setAt, tp] using g.holds hb
    · have lt : k < ps.length := by omega
      have := g.holds (p.right k lt)
      simp only [pushed2, set_same, setAt, tp] at this ⊢
      rw [if_neg (by omega), if_neg (by omega), List.getElem_append_left lt]
      exact this

theorem Pairs.went {R : Setting} {s t base ps} (p : Pairs s base ps)
    (w : Went R (s.scalar "stackTop") s t) (e : t.scalar "stackTop" = s.scalar "stackTop") :
    Pairs t base ps := by
  have tp := p.top
  refine ⟨by rw [e]; exact tp, fun k h => ?_, fun k h => ?_, p.range⟩
  · rw [w.low _ (by omega)]; exact w.grow.holds (p.left k h)
  · rw [w.low _ (by omega)]; exact w.grow.holds (p.right k h)

def spineLoop : Stmt := match f_equal_arguments.body with
  | .seq _ (.seq _ (.seq _ (.seq l _))) => l
  | _ => .skip
def pairLoop : Stmt := match f_equal_arguments.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _)))))) => l
  | _ => .skip

/-- What `equal_arguments` knows after it puts pairs onto the stack. -/
structure Stacked {R : Setting} (T : Typing R) (s : State) (t m : Term) (i j : Int) (u : State)
    (ps : List (Term × Term)) (f g : Term) : Prop where
  near : Near s u
  low : ∀ k < s.scalar "stackTop", u.array "stack" k = s.array "stack" k
  pairs : Pairs u (s.scalar "stackTop") ps
  fits : ∀ p ∈ ps, Fit T p.1 p.2
  left : Holds u i f
  right : Holds u j g
  fit : Fit T f g
  spines : Spines (fun a b => a = b ∨ (a, b) ∈ ps) t m f g

/-- The first loop of `equal_arguments` puts the pairs of different arguments onto the stack. -/
theorem spine_loop {R : Setting} {T : Typing R} (C : Congruent T) {n s i j t m f} (hs : Core s) (ht : Tables s)
    (ht1 : Holds s i t) (hm : Holds s j m) (ft : Fit T t m)
    (hi : f "left" = i) (hj : f "right" = j) (hb : f "base" = s.scalar "stackTop")
    (st : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" ≤ 2 ^ 28) :
    Wp program n spineLoop f s fun r g u => r = .next ∧ g "base" = s.scalar "stackTop" ∧
      ∃ ps a b, Stacked T s t m (g "left") (g "right") u ps a b := by
  refine wp_loop (fun g u => g "base" = s.scalar "stackTop" ∧
      ∃ ps a b, Stacked T s t m (g "left") (g "right") u ps a b)
    ⟨hb, [], t, m, .refl s, fun _ _ => rfl, ⟨by simp, fun _ h => by simp at h, fun _ h => by simp at h,
      by simpa using st⟩, by simp, by rw [hi]; exact ht1, by rw [hj]; exact hm, ft, .refl⟩ ?_
  rintro k g u _ ⟨g1, ps, a, b, q⟩
  obtain ⟨cu, tu⟩ := q.near.keep hs ht
  have tp := q.pairs.top
  have rg := q.pairs.range
  have w1 : wrap (u.scalar "stackTop" + 1) = u.scalar "stackTop" + 1 := wrap_small (by omega) (by omega)
  have w2 : wrap (u.scalar "stackTop" + 2) = u.scalar "stackTop" + 2 := wrap_small (by omega) (by omega)
  have cap : (program.width "stack").capacity = 268435456 := by decide
  have skip : tagOf u (g "left") = 4 → tagOf u (g "right") = 4 →
      u.array "nodeRight" (g "left") = u.array "nodeRight" (g "right") →
      ∃ ps a b, Stacked T s t m (u.array "nodeLeft" (g "left")) (u.array "nodeLeft" (g "right")) u ps a b := by
    intro z1 z2 e
    obtain ⟨f1, a1, rfl, h1, h2⟩ := q.left.app_of z1
    obtain ⟨f2, a2, rfl, h3, h4⟩ := q.right.app_of z2
    rw [e] at h2
    exact ⟨ps, f1, f2, q.near, q.low, q.pairs, q.fits, h1, h3, (q.fit.app C).1,
      q.spines.step (.inl (h2.unique h4))⟩
  have push : tagOf u (g "left") = 4 → tagOf u (g "right") = 4 →
      u.scalar "stackTop" + 1 < 268435456 → ∃ ps a b, Stacked T s t m (u.array "nodeLeft" (g "left"))
        (u.array "nodeLeft" (g "right"))
        (pushed2 u (u.array "nodeRight" (g "left")) (u.array "nodeRight" (g "right"))) ps a b := by
    intro z1 z2 room
    obtain ⟨f1, a1, rfl, h1, h2⟩ := q.left.app_of z1
    obtain ⟨f2, a2, rfl, h3, h4⟩ := q.right.app_of z2
    have nr := near_pushed2 u (u.array "nodeRight" (g "left")) (u.array "nodeRight" (g "right"))
    have gr := nr.grow cu.levels
    refine ⟨ps ++ [(a1, a2)], f1, f2, q.near.trans nr, fun k hk => ?_, q.pairs.push cu.levels h2 h4 (by omega),
      fun p hp => ?_, gr.holds h1, gr.holds h3, (q.fit.app C).1,
      (q.spines.mono fun a b h => h.imp id fun h => by simp [h]).step (.inr (by simp))⟩
    · simp only [pushed2, set_same, setAt]
      rw [if_neg (by omega), if_neg (by omega)]; exact q.low k hk
    · simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact q.fits p hp
      · exact (q.fit.app C).2
  simp [binary, truth, g1, w1, w2, cap]
  simp only [pushed2] at push
  repeat' first
    | exact ⟨_, _, _, q⟩
    | exact skip (by assumption) (by assumption) (by assumption)
    | (rw [set_set]; exact push (by assumption) (by assumption) (by assumption))
    | refine And.intro ?_ ?_
    | intro _

/-- The second loop of `equal_arguments` compares the pairs. A loop that ends without a return found
that the terms of each pair are equal. -/
theorem pair_loop {R : Setting} {T : Typing R} {n s B ps f} (he : ∀ m ≤ n, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (p : Pairs s B ps) (fits : ∀ p ∈ ps, Fit T p.1 p.2)
    (hb : f "base" = B) (hi : f "index" = (ps.length : Int)) :
    Wp program n pairLoop f s fun r g u => g "base" = B ∧ ∃ v, Went R B s v ∧
      ((r = .ret 1 ∧ u = { v with scalar := set v.scalar "stackTop" B }) ∨
        (r = .next ∧ u = v ∧ ∀ p ∈ ps, T.same p.1 p.2)) := by
  refine wp_loop (fun g u => g "base" = B ∧ Went R B s u ∧ Pairs u B ps ∧ ∃ k : Nat, g "index" = (k : Int) ∧
    k ≤ ps.length ∧ ∀ j (h : j < ps.length), k ≤ j → T.same ps[j].1 ps[j].2)
    ⟨hb, .refl w, p, ps.length, hi, Nat.le_refl _, fun j h q => by omega⟩ ?_
  rintro m g u le ⟨g1, wu, pu, k, g2, g3, ok⟩
  have tp := pu.top
  have rg := pu.range
  simp [binary, truth, g1, g2]
  refine ⟨fun _ => ⟨u, wu, rfl, fun a b h => ?_⟩, fun kp => ?_⟩
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    have := ok j hj (by omega)
    rwa [e] at this
  · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hk : k < ps.length := by omega
    have w0 : wrap (((k + 1 : Nat) : Int) - 1) = k := by rw [wrap_small (by omega) (by omega)]; omega
    have w1 : wrap (2 * (k : Int)) = 2 * k := wrap_small (by omega) (by omega)
    have w2 : wrap (B + 2 * (k : Int)) = B + 2 * k := wrap_small (by omega) (by omega)
    have w3 : wrap (B + 2 * (k : Int) + 1) = B + 2 * k + 1 := wrap_small (by omega) (by omega)
    rw [tests_not, w0]
    simp [binary, g1, w1, w2, w3]
    intros
    obtain ⟨c1, c2, c3⟩ := fits _ (List.getElem_mem hk)
    refine he m le wu.inv (df.went wu) (pu.left k hk) (pu.right k hk) c1 c2 c3
      fun r v wv tv e => ?_
    have wsv := wu.trans wv (by omega)
    refine ⟨fun _ => ⟨v, wsv, rfl, rfl⟩, fun z => ⟨wsv, pu.went wv tv, k, rfl, by omega, fun j hj q => ?_⟩⟩
    by_cases c : j = k
    · subst c; exact e z
    · exact ok j hj (by omega)

theorem Holds.app_tag {s i t} (h : Holds s i t) (e : tagOf s i ≠ 4) : t.isApp = false := by
  cases h with
  | app => simp_all
  | _ => rfl

/-- The end of a function that takes its values off the stack. -/
theorem Went.drop {R : Setting} {B s v} (w : Went R B s v) (b0 : 0 ≤ B ∧ B ≤ 2 ^ 28) :
    Went R B s { v with scalar := set v.scalar "stackTop" B } := by
  have num := w.inv.numbers
  have c1 := num.fuel
  have c2 := num.epoch
  have c3 := num.cost
  have ec : Shell.cost { v with scalar := set v.scalar "stackTop" B } = Shell.cost v := by
    simp [Shell.cost]
  exact w.paid (soft_near w.inv.core w.inv.tables (near_top v B)) ⟨by simpa using c1, by simpa using c2,
    by omega, by simpa using b0⟩ (fun _ _ => rfl) (by rw [ec]; exact w.cost)

/-- `equal_arguments`: status 0 means that the arguments are equal in pairs. It says nothing about
two heads that differ. -/
def ArgumentsSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i j t m} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Holds s j m →
    Fit T t m →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ f g, Spines T.same t m f g ∧ (f = g ∨ f.isApp = false ∧ g.isApp = false)) → Q r u) →
    Runs program n "equal_arguments" [i, j] s Q

theorem equal_arguments_step {R : Setting} {T : Typing R} (C : Congruent T) {n}
    (he : ∀ m < n, EqualSpec T m) : ArgumentsSpec T n := by
  intro s i j t m Q w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_arguments) rfl rfl ?_
    have st := w.numbers.stack
    have loop := fun f hi hj hb => spine_loop C (n := n) (f := f) w.core w.tables ht hm ft hi hj hb st
    simp only [spineLoop, f_equal_arguments] at loop
    simp [f_equal_arguments, binary, truth]
    refine (loop _ (by simp) (by simp) (by simp)).mono fun r g u ⟨e, g1, ps, a, b, q⟩ =>
      ⟨fun _ => ?_, fun q => absurd e q⟩
    have tp := q.pairs.top
    have rg := q.pairs.range
    have num := w.numbers
    have e1 : u.scalar "walkEpoch" = s.scalar "walkEpoch" := q.near.scalars _ (by decide) (by decide)
    have e2 : u.scalar "fuel" = s.scalar "fuel" := q.near.scalars _ (by decide) (by decide)
    have ec : cost u = cost s := by simp only [cost, e1, e2]
    have wu : Went R (s.scalar "stackTop") s u := (soft_near w.core w.tables q.near).went w
      ⟨by rw [e2]; exact num.fuel, by rw [e1]; exact num.epoch, by rw [ec]; exact num.cost, by omega⟩
      q.low (Int.le_of_eq ec)
    have fail : ∀ {v}, Went R (s.scalar "stackTop") s v →
        Q 1 { v with scalar := set v.scalar "stackTop" (s.scalar "stackTop") } := fun wv =>
      h 1 _ (wv.drop st) (by simp) (by omega)
    have half : wrap ((wrap (u.scalar "stackTop" - s.scalar "stackTop")).tdiv 2) = (ps.length : Int) := by
      have e : u.scalar "stackTop" - s.scalar "stackTop" = (ps.length : Int) * 2 := by omega
      have e' : wrap ((ps.length : Int) * 2) = ps.length * 2 := wrap_small (by omega) (by omega)
      rw [e, e', Int.mul_tdiv_cancel _ (by decide : (2 : Int) ≠ 0)]
      exact wrap_small (by omega) (by omega)
    have second : (a = b ∨ a.isApp = false ∧ b.isApp = false) → ∀ g' : Frame,
        g' "base" = s.scalar "stackTop" → g' "index" = (ps.length : Int) →
        Wp program n pairLoop g' u fun r f v =>
          (r = .next ∧ Q 0 { v with scalar := set v.scalar "stackTop" (f "base") }) ∨
            (r = .ret 1 ∧ Q 1 v) := by
      intro hh g' b1 b2
      refine (pair_loop (fun k hk => he k (by omega)) wu.inv (df.went wu) q.pairs q.fits b1 b2).mono
        fun r f v ⟨b3, x, wx, k⟩ => ?_
      have wsx := wu.trans wx (Int.le_refl _)
      rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ok⟩
      · exact .inr ⟨rfl, fail wsx⟩
      · refine .inl ⟨rfl, ?_⟩
        rw [b3]
        refine h 0 _ (wsx.drop st) (by simp) fun _ => ⟨a, b, q.spines.mono ?_, hh⟩
        rintro x y (rfl | m)
        · exact C.refl _
        · exact ok _ m
    simp only [pairLoop, f_equal_arguments] at second
    simp [binary, truth, g1, half]
    have go := fun hh => (second hh (set (set g "count" ps.length) "index" ps.length) (by simp [g1])
      (by simp)).mono (R := fun r f' s' =>
        (r = Flow.next → Q 0 { scalar := set s'.scalar "stackTop" (f' "base"), array := s'.array }) ∧
          (¬r = Flow.next → match r with
            | .ret v => Q v s'
            | .next => Q 1 s'
            | _ => True)) fun r f v k => by
        rcases k with ⟨rfl, k⟩ | ⟨rfl, k⟩
        · exact ⟨fun _ => k, fun q => absurd rfl q⟩
        · exact ⟨fun q => by simp at q, fun _ => k⟩
    have go1 := fun (z : g "left" = g "right") => go (.inl ((z ▸ q.left).unique q.right))
    have go2 := fun z1 z2 => go (.inr ⟨q.left.app_tag z1, q.right.app_tag z2⟩)
    have bad := fail wu
    repeat' first
      | exact bad
      | exact go1 (by assumption)
      | exact go2 (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

theorem Spines.fit {R : Setting} {T : Typing R} {E t m f g} (C : Congruent T)
    (h : Spines E t m f g) (ft : Fit T t m) : Fit T f g := by
  induction h with
  | refl => exact ft
  | step _ _ ih => exact (ih.app C).1

/-- Equal heads and equal arguments give equal terms. -/
theorem Spines.same {R : Setting} {T : Typing R} (C : Congruent T) {t m f g}
    (h : Spines T.same t m f g) (ft : Fit T t m) : T.same f g → T.same t m := by
  induction h with
  | refl => exact id
  | step k e ih => exact fun q => ih (C.app (k.fit C ft).2.2 q e)

def Term.head : Term → Term
  | .app f _ => f.head
  | t => t

theorem head_applied (h : Term) : ∀ vs, (applied h vs).head = h.head
  | [] => rfl
  | _ :: vs => head_applied h vs

theorem Term.head_of {t : Term} (h : t.isApp = false) : t.head = t := by
  cases t <;> first | rfl | simp [Term.isApp] at h

theorem Spines.head {E t m f g} (h : Spines E t m f g) : t.head = f.head ∧ m.head = g.head := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step _ _ ih => exact ih

/-- `same_spine_length`: status 0 means that the two terms have the same number of arguments, or that
they are one term after the removal of the same number of arguments. -/
theorem spine_length_spec {n s i j t m} {Q : Int → State → Prop} (ht : Holds s i t) (hm : Holds s j m)
    (h : ∀ r, (r = 0 → ∃ f g, Spines (fun _ _ => True) t m f g ∧
      (f = g ∨ f.isApp = false ∧ g.isApp = false)) → Q r s) :
    Runs program n "same_spine_length" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_same_spine_length) rfl rfl ?_
    simp [f_same_spine_length, binary, truth]
    refine wp_loop (fun f u => u = s ∧ ∃ a b, Holds s (f "left") a ∧ Holds s (f "right") b ∧
      Spines (fun _ _ => True) t m a b) ⟨rfl, t, m, by simpa using ht, by simpa using hm, .refl⟩ ?_
    rintro k f u _ ⟨rfl, a, b, ha, hb, sp⟩
    have no := h 1 (by omega)
    have one := fun (e : f "left" = f "right") => h 0 fun _ => ⟨a, b, sp, .inl ((e ▸ ha).unique hb)⟩
    have two := fun z1 z2 => h 0 fun _ => ⟨a, b, sp, .inr ⟨ha.app_tag z1, hb.app_tag z2⟩⟩
    have next : tagOf u (f "left") = 4 → tagOf u (f "right") = 4 → ∃ a,
        Holds u (u.array "nodeLeft" (f "left")) a ∧ ∃ b, Holds u (u.array "nodeLeft" (f "right")) b ∧
        Spines (fun _ _ => True) t m a b := by
      intro z1 z2
      obtain ⟨f1, a1, rfl, h1, _⟩ := ha.app_of z1
      obtain ⟨f2, a2, rfl, h2, _⟩ := hb.app_of z2
      exact ⟨f1, h1, f2, h2, sp.step trivial⟩
    simp [binary, truth]
    repeat' first
      | exact no
      | exact one (by assumption)
      | exact two (by assumption) (by assumption)
      | exact next (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- The heads of two terms with the same number of arguments have types in one context. -/
theorem Spines.heads {R : Setting} {T : Typing R} (C : Congruent T) {E t m f g}
    (h : Spines E t m f g) (ft : Fit T t m) (e : f = g ∨ f.isApp = false ∧ g.isApp = false) :
    Fit T t.head m.head := by
  have fg := h.fit C ft
  obtain ⟨h1, h2⟩ := h.head
  rw [h1, h2]
  rcases e with rfl | ⟨a, b⟩
  · clear h h1 h2 ft
    induction f with
    | app _ _ ih _ => exact ih (fg.app C).1
    | _ => exact fg
  · rwa [Term.head_of a, Term.head_of b]

/-- `equal_applications`: status 0 means that the two applications are equal. -/
theorem equal_applications_step {R : Setting} {T : Typing R} (C : Congruent T) {n s i j t m}
    {Q : Int → State → Prop} (he : ∀ m < n, EqualSpec T m) (ha : ∀ m < n, ArgumentsSpec T m)
    (w : Inv R s) (df : Defines R s) (ht : Holds s i t) (hm : Holds s j m) (ft : Fit T t m)
    (h : ∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → T.same t m) → Q r u) :
    Runs program n "equal_applications" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_applications) rfl rfl ?_
    have no := h 1 s (.refl w) rfl (by omega)
    simp [f_equal_applications, binary, truth]
    intros
    refine ⟨fun _ => no, fun _ => ?_⟩
    intros
    refine ⟨fun _ => ?_, fun _ => no⟩
    refine spine_length_spec ht hm fun _ k => ⟨fun z => ?_, fun _ => no⟩
    obtain ⟨f0, g0, sp0, c0⟩ := k z
    have fh := sp0.heads C ft c0
    refine head_of_spec w.core ht fun p a vs da na ea => ?_
    have w1 := w.result (base := s.scalar "stackTop") p
    refine head_of_spec w1.inv.core (w1.grow.holds hm) fun q b ws db nb eb => ?_
    have w2 := w1.trans (w1.inv.result (base := s.scalar "stackTop") q) (Int.le_refl _)
    generalize ex : State.mk (set (set s.scalar "result" p) "result" q) s.array = x at *
    have tx : x.scalar "stackTop" = s.scalar "stackTop" := by rw [← ex]; simp
    have e1 : (set s.scalar "result" p) "result" = p := by simp
    have e2 : x.scalar "result" = q := by rw [← ex]; simp
    simp only [e1, e2]
    rw [← ea, ← eb, head_applied, head_applied, Term.head_of na, Term.head_of nb] at fh
    have da' : Holds x p a := (by
      have := (w1.inv.result (base := 0) q).grow.holds da
      simpa [← ex] using this)
    refine he n (by omega) w2.inv (df.went w2) da' db fh.1 fh.2.1 fh.2.2 fun r u wu tu e => ?_
    rw [tx] at wu tu
    have wsu := w2.trans wu (Int.le_refl _)
    refine ⟨fun z => ?_, fun _ => h 1 u wsu tu (by omega)⟩
    refine ha n (by omega) wsu.inv (df.went wsu) (wsu.grow.holds ht) (wsu.grow.holds hm) ft
      fun r v wv tv k => ?_
    rw [tu] at wv tv
    have wsv := wsu.trans wv (Int.le_refl _)
    refine ⟨fun z2 => h 0 v wsv tv fun _ => ?_, fun _ => h 1 v wsv tv (by omega)⟩
    obtain ⟨f, g, sp, c⟩ := k z2
    refine sp.same C ft ?_
    rcases c with rfl | ⟨nf, ng⟩
    · exact C.refl _
    · obtain ⟨h1, h2⟩ := sp.head
      rw [← ea, head_applied, Term.head_of na, Term.head_of nf] at h1
      rw [← eb, head_applied, Term.head_of nb, Term.head_of ng] at h2
      rw [← h1, ← h2]
      exact e z

open Lanoda.Full in
/-- The typed theory satisfies the rules for applications. -/
theorem typing_congruent {W : World} {us} (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    Congruent (typing sw inj uniq cons R e) where
  refl _ := .inl rfl
  app := by
    rintro f g a b ⟨S, G, ag, ⟨_, _, v, t⟩, _⟩ hf ha
    exact Alike.app sw lw uniq (ag.settled sw v t) hf ha
  function := by
    rintro f g a b ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩
    obtain ⟨_, _, rfl, p, _⟩ := v.of_app
    obtain ⟨_, _, rfl, p', _⟩ := v'.of_app
    obtain ⟨_, _, x, _⟩ := app_inv t
    obtain ⟨_, _, x', _⟩ := app_inv t'
    exact ⟨S, G, ag, ⟨_, _, p, x⟩, ⟨_, _, p', x'⟩⟩
  argument := by
    rintro f g a b ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩
    obtain ⟨_, _, rfl, _, p⟩ := v.of_app
    obtain ⟨_, _, rfl, _, p'⟩ := v'.of_app
    obtain ⟨_, _, _, x, _⟩ := app_inv t
    obtain ⟨_, _, _, x', _⟩ := app_inv t'
    exact ⟨S, G, ag, ⟨_, _, p, x⟩, ⟨_, _, p', x'⟩⟩

end Lanoda.Shell
