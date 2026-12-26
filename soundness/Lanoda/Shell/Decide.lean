import Lanoda.Shell.Eta
/-! `is_true`, `decide_equal`, and `equal`, when the functions that they call are correct. -/
namespace Lanoda.Shell
open Kernel

/-- What a function that tries one rule of `equal` must do. Status 0 means that the terms are
equal. -/
def TrySpec {R : Setting} (T : Typing R) (name : String) (n : Nat) : Prop :=
  ∀ {s i j t m} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Holds s j m →
    Fit T t m →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → T.same t m) → Q r u) →
    Runs program n name [i, j] s Q

/-- What `delta_equal` must do. When the answer is not 1 or 2, it leaves two other terms. -/
def DeltaSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i j t m} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Holds s j m →
    Fit T t m →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (u.scalar "result" = 1 → T.same t m) →
      (u.scalar "result" ≠ 1 → u.scalar "result" ≠ 2 → ∃ t' m', Holds u (u.scalar "leftTerm") t' ∧
        Holds u (u.scalar "rightTerm") m' ∧ Fit T t' m' ∧ (T.same t' m' → T.same t m)) → Q r u) →
    Runs program n "delta_equal" [i, j] s Q

/-- The rules for `equal` on symmetry, reductions, and constants. -/
structure Follows {R : Setting} (T : Typing R) : Prop where
  symm : ∀ {t m}, T.both t m → T.both m t
  both : ∀ {t t' m}, T.both t m → R t t' → T.both t' m
  same : ∀ {t t' m}, T.both t m → R t t' → T.same t t'
  constant : ∀ {c ls ms}, T.both (.const c ls) (.const c ms) → LevelsEquiv ls ms →
    T.same (.const c ls) (.const c ms)

theorem Fit.symm {R : Setting} {T : Typing R} (F : Follows T) {t m} (h : Fit T t m) : Fit T m t :=
  ⟨h.2.1, h.1, F.symm h.2.2⟩

/-- The kernel can compare two terms after a reduction of each one. -/
theorem Fit.reduce {R : Setting} {T : Typing R} (F : Follows T) (K : Classified T) {t m t' m'}
    (h : Fit T t m) (x : R t t') (y : R m m') (ct : Closes t') (cm : Closes m') :
    Fit T t' m' ∧ (T.same t' m' → T.same t m) :=
  ⟨⟨ct, cm, F.symm (F.both (F.symm (F.both h.2.2 x)) y)⟩, fun e =>
    K.trans (F.same h.2.2 x) (K.trans e (K.symm (F.same (F.symm h.2.2) y)))⟩

/-- Only one name is the name of the constructor `true`. -/
def OneTrue (s : State) : Prop := ∀ a b : Int, s.array "nameKnown" a = 21 →
  s.array "nameKnown" b = 21 → a = b

/-- The kernel compares `t` and `m` in the state `v`. -/
structure Compares {R : Setting} (T : Typing R) (base B : Int) (z : State) (i j : Int) (t m : Term)
    (v : State) : Prop where
  went : Went R base z v
  top : v.scalar "stackTop" = B
  low : base ≤ B
  left : Holds v i t
  right : Holds v j m
  fit : Fit T t m

theorem Compares.later {R : Setting} {T : Typing R} {base B z i j t m v u}
    (c : Compares T base B z i j t m v) (w : Went R (v.scalar "stackTop") v u)
    (e : u.scalar "stackTop" = v.scalar "stackTop") : Compares T base B z i j t m u :=
  ⟨c.went.trans w (by have := c.top; have := c.low; omega), e.trans c.top, c.low,
    w.grow.holds c.left, w.grow.holds c.right, c.fit⟩

/-- The body of `decide_equal` without its first `k` parts. -/
def decideRest (k : Nat) : Stmt := dropParts k f_decide_equal.body
/-- The part `k` of the body of `decide_equal`. -/
def decidePart (k : Nat) : Stmt := firstPart (decideRest k)

def Ends (Q : Int → State → Prop) : Flow → State → Prop
  | .ret v, u => Q v u
  | .next, u => Q 1 u
  | _, _ => True

@[simp] theorem ends_ret {Q v u} : Ends Q (.ret v) u = Q v u := rfl
@[simp] theorem ends_next {Q u} : Ends Q .next u = Q 1 u := rfl

/-- What the kernel does with its answer: the terms at the start are equal when the status is 0. -/
def Answers (R : Setting) (base B : Int) (z : State) (same : Prop) (Q : Int → State → Prop) : Prop :=
  ∀ r u, Went R base z u → u.scalar "stackTop" = B → (r = 0 → same) → Q r u

theorem Compares.done {R : Setting} {T : Typing R} {base B z i j t m v same} {Q : Int → State → Prop}
    (c : Compares T base B z i j t m v) (a : Answers R base B z same Q) (r : Int)
    (h : r = 0 → same) : Q r v := a r v c.went c.top h

/-- One rule in the last part of `decide_equal`. -/
theorem try_rule {R : Setting} {T : Typing R} {name n base B z i j t m v} {same : Prop}
    {Q : Int → State → Prop} {rest : State → Prop} (dz : Defines R z) (hs : TrySpec T name n)
    (c : Compares T base B z i j t m v) (a : Answers R base B z same Q) (k : T.same t m → same)
    (h : ∀ u, Compares T base B z i j t m u → rest u) :
    Runs program n name [i, j] v fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → rest u) := by
  refine hs c.went.inv (dz.went c.went) c.left c.right c.fit fun r u wu tu e => ?_
  have cu := c.later wu tu
  exact ⟨fun z => cu.done a 0 fun _ => k (e z), fun _ => h u cu⟩

theorem Compares.swap {R : Setting} {T : Typing R} (F : Follows T) {base B z i j t m v}
    (c : Compares T base B z i j t m v) : Compares T base B z j i m t v :=
  ⟨c.went, c.top, c.low, c.right, c.left, c.fit.symm F⟩

/-- The specifications of the functions that `decide_equal` calls. -/
structure Deciding {R : Setting} (T : Typing R) (n : Nat) : Prop where
  core : CoreSpec R n
  full : TotalSpec R "reduce_full" [] n
  quick : QuickSpec T n
  proof : ∀ {s i j t m} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t →
    Holds s j m → Fit T t m →
    (∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (u.scalar "result" = 1 → T.same t m) → Q 0 u) → Runs program n "proof_equal" [i, j] s Q
  delta : DeltaSpec T n
  projection : TrySpec T "same_projection" n
  equal : TrySpec T "equal" n
  applications : TrySpec T "equal_applications" n
  eta : TrySpec T "eta_equal" n
  structures : TrySpec T "structure_eta_equal" n
  strings : TrySpec T "string_equal" n
  units : TrySpec T "unit_equal" n

variable {R : Setting} {T : Typing R} {n : Nat} {base B : Int} {z : State} {same : Prop}
  {Q : Int → State → Prop}

/-- The last rules: applications, eta, structures, strings, and unit types. -/
theorem decide_rules (F : Follows T) (K : Classified T) (D : Deciding T n) (dz : Defines R z)
    (a : Answers R base B z same Q) {f v t m}
    (c : Compares T base B z (f "left") (f "right") t m v) (k : T.same t m → same) :
    Wp program n (decideRest 22) f v fun r _ u => Ends Q r u := by
  have k' : T.same m t → same := fun e => k (K.symm e)
  simp [decideRest, dropParts, f_decide_equal]
  refine try_rule dz D.applications c a k fun u c => ?_
  refine try_rule dz D.eta c a k fun u c => ?_
  refine try_rule dz D.eta (c.swap F) a k' fun u c => ?_
  refine try_rule dz D.structures (c.swap F) a k fun u c => ?_
  refine try_rule dz D.structures (c.swap F) a k' fun u c => ?_
  refine try_rule dz D.strings (c.swap F) a k fun u c => ?_
  refine try_rule dz D.strings (c.swap F) a k' fun u c => ?_
  refine try_rule dz D.units (c.swap F) a k fun u c => ?_
  exact c.done a 1 (by omega)

/-- `reduce_core` on both sides. -/
theorem reduce_both (F : Follows T) (K : Classified T) (hc : CoreSpec R n) (dz : Defines R z)
    {i j k t m v} (c : Compares T base B z i j t m v) {rest : State → State → Prop}
    (h : ∀ x u t' m', Compares T base B z i j t m u → cost u ≤ cost v →
      Compares T base B z (x.scalar "result") (u.scalar "result") t' m' u →
      (T.same t' m' → T.same t m) → rest x u) :
    Runs program n "reduce_core" [i, k] v fun _ x =>
      Runs program n "reduce_core" [j, k] x fun _ u => rest x u := by
  refine hc c.went.inv (dz.went c.went) c.left c.fit.1 (T.ableBoth c.fit.2.2).1 fun x t' wx tx hx rx cx => ?_
  have c1 := c.later wx tx
  refine hc c1.went.inv (dz.went c1.went) c1.right c1.fit.2.1 (T.ableBoth c1.fit.2.2).2 fun u m' wu tu hu ru cu => ?_
  have c2 := c1.later wu tu
  have k1 := wx.cost
  have k2 := wu.cost
  obtain ⟨f, e⟩ := c.fit.reduce F K rx ru cx cu
  exact h x u t' m' c2 (by omega) ⟨c2.went, c2.top, c2.low, wu.grow.holds hx, hu, f⟩ e

/-- The step to the last rules: the kernel reduces both terms, also under projections. -/
theorem decide_core (F : Follows T) (K : Classified T) (D : Deciding T n) (dz : Defines R z)
    (a : Answers R base B z same Q) {f v t m}
    (c : Compares T base B z (f "left") (f "right") t m v) (k : T.same t m → same) :
    Wp program n (decideRest 17) f v fun r _ u => Ends Q r u := by
  have e : decideRest 17 = .seq (.run (.call "reduce_core" [(.loc "left"), (.lit 0)]))
    (.seq (.setLoc "reducedLeft" (.glob "result")) (.seq (.run (.call "reduce_core" [(.loc "right"), (.lit 0)]))
    (.seq (.setLoc "reducedRight" (.glob "result")) (.seq (decidePart 21) (decideRest 22))))) := rfl
  rw [e]
  simp [decidePart, firstPart, dropParts, f_decide_equal, binary, truth,
    show decideRest 21 = dropParts 21 f_decide_equal.body from rfl]
  refine reduce_both F K D.core dz c fun x u t' m' c1 _ c2 e => ?_
  have eq := (try_rule (rest := Q 1) dz D.equal c2 a (fun q => k (e q)) fun u c => c.done a 1 (by omega))
  exact ⟨fun _ => eq, fun _ => ⟨fun _ => eq, fun _ => decide_rules F K D dz a (by simpa using c1) k⟩⟩

/-- The rules for two uses of one constant and for two projections. -/
theorem decide_names (P : Comparing R) (F : Follows T) (K : Classified T) (D : Deciding T n)
    (dz : Defines R z) (a : Answers R base B z same Q) {f v t m}
    (c : Compares T base B z (f "left") (f "right") t m v) (k : T.same t m → same) :
    Wp program n (decideRest 15) f v fun r _ u => Ends Q r u := by
  rw [show decideRest 15 = .seq (decidePart 15) (.seq (decidePart 16) (decideRest 17)) from rfl]
  have project : ∀ u, Compares T base B z (f "left") (f "right") t m u →
      Runs program n "same_projection" [f "left", f "right"] u fun r u => (r = 0 → Q 0 u) ∧
        (¬r = 0 → Wp program n (decideRest 17) f u fun r _ u => Ends Q r u) := fun u c =>
    try_rule dz D.projection c a k fun u c => decide_core F K D dz a c k
  have levels : tagOf v (f "left") = 3 → tagOf v (f "right") = 3 →
      v.array "nodeLeft" (f "left") = v.array "nodeLeft" (f "right") →
      Runs program n "equal_level_lists" [v.array "nodeRight" (f "left"), v.array "nodeRight" (f "right")]
        v fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → Runs program n "same_projection" [f "left", f "right"] u
          fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → Wp program n (decideRest 17) f u fun r _ u => Ends Q r u)) := by
    intro z1 z2 en
    obtain ⟨ls, rfl, l1⟩ := c.left.const_of z1
    obtain ⟨ms, rfl, l2⟩ := c.right.const_of z2
    have w := c.went.inv
    have num := w.numbers
    have n1 := num.fuel
    have n2 := num.cost
    have n3 := num.epoch
    have ck : cost v = v.scalar "walkEpoch" + 2 ^ 32 * v.scalar "fuel" := rfl
    refine equal_level_lists_spec w.core.levels w.zeroed (P.cached w.good) l1 l2 n1 (by omega)
      fun r u cu e => ?_
    have cu' := c.later (w.compared P cu) (cu.scalars _ (by decide))
    refine ⟨fun z => cu'.done a 0 fun _ => k ?_, fun _ => project u cu'⟩
    have ft := c.fit.2.2
    rw [← en] at ft ⊢
    exact F.constant ft (e z)
  simp only [tagOf] at levels
  have pv := project v c
  generalize decideRest 17 = rest at pv levels ⊢
  simp [decidePart, firstPart, dropParts, f_decide_equal, binary, truth,
    show ∀ k, decideRest k = dropParts k f_decide_equal.body from fun _ => rfl]
  repeat' first
    | exact pv
    | exact levels (by assumption) (by assumption) (by assumption)
    | refine And.intro ?_ ?_
    | intro _

/-- The rules for proofs and for constants with a value. -/
theorem decide_delta (P : Comparing R) (F : Follows T) (K : Classified T) (D : Deciding T n)
    (dz : Defines R z) (a : Answers R base B z same Q) {f v t m}
    (c : Compares T base B z (f "reducedLeft") (f "reducedRight") t m v) (k : T.same t m → same) :
    Wp program n (decideRest 8) f v fun r _ u => Ends Q r u := by
  rw [show decideRest 8 = .seq (decidePart 8) (.seq (decidePart 9) (.seq (decidePart 10)
    (.seq (decidePart 11) (.seq (decidePart 12) (.seq (decidePart 13) (.seq (decidePart 14)
      (decideRest 15))))))) from rfl]
  generalize er : decideRest 15 = rest
  simp [decidePart, firstPart, dropParts, f_decide_equal, binary, truth,
    show ∀ k, decideRest k = dropParts k f_decide_equal.body from fun _ => rfl]
  refine D.proof c.went.inv (dz.went c.went) c.left c.right c.fit fun u wu tu e => ?_
  have cu := c.later wu tu
  refine ⟨fun z => cu.done a 0 fun _ => k (e z), fun _ => ⟨fun _ => cu.done a 1 (by omega), fun _ => ?_⟩⟩
  refine D.delta cu.went.inv (dz.went cu.went) cu.left cu.right cu.fit fun r x wx tx e1 e2 => ?_
  have cx := cu.later wx tx
  refine ⟨fun z => cx.done a 0 fun _ => k (e1 z), fun n1 => ⟨fun _ => cx.done a 1 (by omega), fun n2 => ?_⟩⟩
  obtain ⟨t', m', hl, hr, ft, back⟩ := e2 n1 n2
  subst er
  exact decide_names P F K D dz a (t := t') (m := m')
    ⟨cx.went, cx.top, cx.low, by simpa using hl, by simpa using hr, ft⟩ fun q => k (back q)

/-- The kernel first reduces both terms, but not under projections. -/
theorem decide_reduce (P : Comparing R) (F : Follows T) (K : Classified T) (D : Deciding T n)
    (dz : Defines R z) (a : Answers R base B z same Q) {f v t m} (zn : cost z ≤ 2 ^ 61)
    (paid : cost v + 2 ^ 30 ≤ cost z)
    (c : Compares T base B z (f "left") (f "right") t m v) (k : T.same t m → same) :
    Wp program n (decideRest 3) f v fun r _ u => Ends Q r u := by
  rw [show decideRest 3 = .seq (decidePart 3) (.seq (decidePart 4) (.seq (decidePart 5)
    (.seq (decidePart 6) (.seq (decidePart 7) (decideRest 8))))) from rfl]
  generalize er : decideRest 8 = rest
  simp [decidePart, firstPart, dropParts, f_decide_equal, binary, truth,
    show ∀ k, decideRest k = dropParts k f_decide_equal.body from fun _ => rfl]
  refine reduce_both F K D.core dz c fun x u t' m' c1 cc c2 e => ?_
  subst er
  have next : ∀ y, Compares T base B z (x.scalar "result") (u.scalar "result") t' m' y →
      Wp program n (decideRest 8) (set (set f "reducedLeft" (x.scalar "result")) "reducedRight"
        (u.scalar "result")) y fun r _ u => Ends Q r u := fun y c =>
    decide_delta P F K D dz a (by simpa using c) fun q => k (e q)
  have quick : Runs program n "quick_equal" [x.scalar "result", u.scalar "result"] u fun _ y =>
      (y.scalar "result" = 1 → Q 0 y) ∧ (y.scalar "result" ≠ 1 →
        Q 1 y ∧ Wp program n (decideRest 8) (set (set f "reducedLeft" (x.scalar "result")) "reducedRight"
          (u.scalar "result")) y fun r _ u => Ends Q r u) := by
    have lw := c2.low
    have tp := c2.top
    refine D.quick c2.went (by omega) zn (by omega) dz c2.left c2.right c2.fit fun y wy ty g q => ?_
    have cy : Compares T base B z (x.scalar "result") (u.scalar "result") t' m' y :=
      ⟨wy, ty.trans tp, lw, g.grow.holds c2.left, g.grow.holds c2.right, c2.fit⟩
    exact ⟨fun z => cy.done a 0 fun _ => k (e (q z)), fun _ => ⟨cy.done a 1 (by omega), next y cy⟩⟩
  have quick := quick.mono (R := fun _ y => (y.scalar "result" = 1 → Q 0 y) ∧
    (¬y.scalar "result" = 1 → (y.scalar "result" = 2 → Q 1 y) ∧ (¬y.scalar "result" = 2 →
      Wp program n (decideRest 8) (set (set f "reducedLeft" (x.scalar "result")) "reducedRight"
        (u.scalar "result")) y fun r _ u => Ends Q r u))) fun _ _ h =>
    ⟨h.1, fun q => ⟨fun _ => (h.2 q).1, fun _ => (h.2 q).2⟩⟩
  exact ⟨fun _ => quick, fun _ => ⟨fun _ => quick, fun _ => next u c2⟩⟩

/-- The rule for `true`: one side is the constructor `true`, and the other side reduces to it. -/
theorem true_side (F : Follows T) (hf : TotalSpec R "reduce_full" [] n) (dz : Defines R z)
    (names : ∀ s, R.good s → OneTrue s) (a : Answers R base B z same Q) {i j t m v} {c : Int}
    (cs : Compares T base B z i j t m v) (k : T.same t m → same) (em : m = .const c [])
    (kc : v.array "nameKnown" c = 21) {rest : State → Prop}
    (h : ∀ u, Compares T base B z i j t m u → cost u ≤ cost v → rest u) :
    Runs program n "reduce_full" [i] v fun _ x => Runs program n "is_true" [x.scalar "result"] x
      fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → rest u) := by
  refine hf cs.went.inv (dz.went cs.went) cs.left cs.fit.1 (T.ableBoth cs.fit.2.2).1 fun x t' wx tx hx rx _ => ?_
  have cx := cs.later wx tx
  refine is_true_spec hx fun r e => ⟨fun z => cx.done a 0 fun _ => k ?_, fun _ => h x cx wx.cost⟩
  obtain ⟨c', rfl, k', _⟩ := e z
  rw [wx.arrays "nameKnown" (by decide)] at k'
  obtain rfl := names v cs.went.inv.good _ _ kc k'
  subst em
  exact F.same cs.fit.2.2 rx

/-- What `decide_equal` must do. Earlier fuel pays for its walks. -/
def DecideSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {z s i j t m base} {Q : Int → State → Prop}, Went R base z s → cost s + 2 ^ 30 ≤ cost z →
    cost z ≤ 2 ^ 61 → base ≤ s.scalar "stackTop" → Defines R z → Holds s i t → Holds s j m →
    Fit T t m → Answers R base (s.scalar "stackTop") z (T.same t m) Q →
    Runs program n "decide_equal" [i, j] s Q

/-- The real function `decide_equal`, when the functions that it calls are correct. -/
theorem decide_equal_step (P : Comparing R) (F : Follows T) (K : Classified T)
    (names : ∀ s, R.good s → OneTrue s) {n} (D : ∀ m < n, Deciding T m) : DecideSpec T n := by
  intro z s i j t m base Q wz paid zn bs dz ht hm ft a
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_decide_equal) rfl rfl ?_
    have D := D n (by omega)
    suffices w : Wp program n (decideRest 0) (set (set (fun _ => 0) "right" j) "left" i) s
        fun r _ u => Ends Q r u by
      refine w.mono fun r f u e => ?_
      cases r <;> exact e
    rw [show decideRest 0 = .seq (decidePart 0) (.seq (decidePart 1) (.seq (decidePart 2)
      (decideRest 3))) from rfl]
    have next : ∀ u, Compares T base (s.scalar "stackTop") z i j t m u → cost u ≤ cost s →
        Wp program n (decideRest 3) (set (set (set (set (fun _ => 0) "right" j) "left" i)
          "reducedLeft" 0) "reducedRight" 0) u fun r _ u => Ends Q r u := fun u c k =>
      decide_reduce P F K D dz a zn (by omega) (by simpa using c) id
    have start : Compares T base (s.scalar "stackTop") z i j t m s := ⟨wz, rfl, bs, ht, hm, ft⟩
    generalize decideRest 3 = rest at next ⊢
    simp [decidePart, firstPart, dropParts, f_decide_equal, binary, truth,
      show ∀ k, decideRest k = dropParts k f_decide_equal.body from fun _ => rfl]
    have go := next s start (Int.le_refl _)
    have both : Runs program n "is_true" [j] s fun r u =>
        (r = 0 → Runs program n "reduce_full" [i] u fun _ x =>
          Runs program n "is_true" [x.scalar "result"] x fun r u => (r = 0 → Q 0 u) ∧
            (¬r = 0 → Wp program n rest (set (set (set (set (fun _ => 0) "right" j) "left" i)
              "reducedLeft" 0) "reducedRight" 0) u fun r _ u => Ends Q r u)) ∧
        (¬r = 0 → Runs program n "is_true" [i] u fun r u =>
          (r = 0 → Runs program n "reduce_full" [j] u fun _ x =>
            Runs program n "is_true" [x.scalar "result"] x fun r u => (r = 0 → Q 0 u) ∧
              (¬r = 0 → Wp program n rest (set (set (set (set (fun _ => 0) "right" j) "left" i)
                "reducedLeft" 0) "reducedRight" 0) u fun r _ u => Ends Q r u)) ∧
          (¬r = 0 → Wp program n rest (set (set (set (set (fun _ => 0) "right" j) "left" i)
            "reducedLeft" 0) "reducedRight" 0) u fun r _ u => Ends Q r u)) := by
      refine is_true_spec hm fun r e => ⟨fun z => ?_, fun _ => ?_⟩
      · obtain ⟨c, em, k, _⟩ := e z
        exact true_side F D.full dz names a start id em k next
      · refine is_true_spec ht fun r e => ⟨fun z => ?_, fun _ => go⟩
        obtain ⟨c, em, k, _⟩ := e z
        exact true_side F D.full dz names a (start.swap F) K.symm em k fun u c q => next u (c.swap F) q
    repeat' first
      | exact go
      | exact both
      | refine And.intro ?_ ?_
      | intro _

/-- The cache of terms that are not equal has no effect on the invariant. -/
theorem Inv.failed {R : Setting} {s t base} (w : Inv R s) (b : Outside failureNames [] s t) :
    Went R base s t := by
  have ar : ∀ a, a ∉ failureNames → t.array a = s.array a := b.arrays
  have sc : ∀ x, t.scalar x = s.scalar x := fun x => b.scalars x (by simp)
  obtain ⟨x, y, gr⟩ := stores_keep (t := t) w.core w.tables
    (fun b' hb => ar b' (by revert b'; decide)) (fun x _ => sc x)
  have num := w.numbers
  have ct : cost t = cost s := by simp only [cost, sc]
  exact ⟨w.next gr x y (fun a ha => ar a (by revert a; decide)) (sc _)
      (fun c => by rw [ar _ (by decide), sc]; exact w.stamps c)
      ⟨by rw [sc]; exact num.fuel, by rw [sc]; exact num.epoch, by rw [ct]; exact num.cost,
        by rw [sc]; exact num.stack⟩
      ⟨fun a ha => ar a fun q => ha (by simp [workNames, q]), fun x _ => sc x⟩, gr,
    fun k _ => by rw [ar _ (by decide)], fun a ha => ar a (by revert a; decide), fun x _ => sc x,
    Int.le_of_eq ct⟩

/-- The real function `equal`, when the functions that it calls are correct. -/
theorem equal_step (P : Comparing R) (C : Congruent T) (K : Classified T) {n}
    (hq : ∀ m < n, QuickSpec T m) (hd : ∀ m < n, DecideSpec T m) : EqualSpec T n := by
  intro s i j t m Q w df ht hm ct cm bt h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal) rfl rfl ?_
    have num := w.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n3 := num.cost
    have n4 := num.stack
    have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
    have ft : Fit T t m := ⟨ct, cm, bt⟩
    have a : Answers R (s.scalar "stackTop") (s.scalar "stackTop") s (T.same t m) Q := h
    simp [f_equal, binary, truth]
    refine spend_spec n1 (by omega) fun fu => ?_
    change Runs program n "quick_equal" [i, j] (spent s) _
    have q1 := soft_spent w.core w.tables
    have cx : cost (spent s) + 2 ^ 32 = cost s := by simp [cost, spent]; omega
    have tx : (spent s).scalar "stackTop" = s.scalar "stackTop" := by simp [spent]
    have w1 : Went R (s.scalar "stackTop") s (spent s) := q1.went w
      ⟨by simp [spent]; omega, by simp [spent]; omega, by omega, by simp [spent]; omega⟩
      (fun _ _ => rfl) (by omega)
    refine hq n (by omega) w1 (by omega) n3 (by omega) df (q1.grow.holds ht) (q1.grow.holds hm) ft
      fun u wu tu g e => ?_
    have cu := g.cost
    rw [tx] at tu
    have cc : Compares T (s.scalar "stackTop") (s.scalar "stackTop") s i j t m u :=
      ⟨wu, tu, Int.le_refl _, wu.grow.holds ht, wu.grow.holds hm, ft⟩
    refine ⟨fun z => cc.done a 0 fun _ => e z, fun _ => ⟨fun _ => cc.done a 1 (by omega), fun _ => ?_⟩⟩
    have no := cc.done a 1 (by omega)
    have go := hd n (by omega) (Q := fun r u => (r = 0 → Runs program n "record_equal" [i, j] u
        fun _ => Q 0) ∧ (¬r = 0 → ∀ v, Outside failureNames [] u v → Q 1 v)) wu (by omega) n3
        (by omega) df cc.left cc.right ft fun r x wx tx' q => by
      rw [tu] at tx'
      have cx : Compares T (s.scalar "stackTop") (s.scalar "stackTop") s i j t m x :=
        ⟨wx, tx', Int.le_refl _, wx.grow.holds ht, wx.grow.holds hm, ft⟩
      refine ⟨fun z => ?_, fun _ v o => ?_⟩
      · refine record_equal_spec C.refl K.symm K.trans wx.inv.core wx.inv.tables
          (K.parents wx.inv.good) cx.left cx.right (q z) fun v jv => ?_
        exact (cx.later (wx.inv.joins K jv) (jv.scalars _ (by decide) (by decide))).done a 0 fun _ => q z
      · exact (cx.later (wx.inv.failed o) (o.scalars _ (by simp))).done a 1 (by omega)
    have go := go.mono (R := fun r x => (r = 0 → Runs program n "record_equal" [i, j] x fun _ => Q 0) ∧
        (¬r = 0 → ∀ v, Outside failureNames [] x v → Q 1 v)) fun _ _ e => e
    repeat' first
      | exact no
      | exact go.mono fun _ x e => ⟨e.1, fun z => by
          intros
          refine e.2 z _ ⟨fun b hb => ?_, fun _ _ => rfl⟩
          simp only [failureNames, List.mem_cons, not_or] at hb
          simp [hb]⟩
      | refine And.intro ?_ ?_
      | intro _

/-- The functions that `equal` calls and that have no proof yet. Each one can use the others with
less fuel. -/
structure Helpers {R : Setting} (T : Typing R) : Prop where
  delta : ∀ n, (∀ m < n, Correct R (Checks T) m) → DeltaSpec T n
  projection : ∀ n, (∀ m < n, Correct R (Checks T) m) → TrySpec T "same_projection" n
  structures : ∀ n, (∀ m < n, Correct R (Checks T) m) → TrySpec T "structure_eta_equal" n
  strings : ∀ n, (∀ m < n, Correct R (Checks T) m) → TrySpec T "string_equal" n
  units : ∀ n, (∀ m < n, Correct R (Checks T) m) → TrySpec T "unit_equal" n

/-- The rules for `equal`, and the facts about the state that its functions need. -/
structure Equality {R : Setting} (T : Typing R) : Prop where
  comparing : Comparing R
  names : ∀ s, R.good s → OneTrue s
  congruent : Congruent T
  classified : Classified T
  abstracts : Abstracts T
  proofs : ProofRule T
  expands : Expands T
  follows : Follows T

/-- `equal` is correct when the functions in `Helpers` are correct. -/
theorem equal_of {R : Setting} {T : Typing R} (E : Equality T) (H : Helpers T) (n)
    (ih : ∀ m < n, Correct R (Checks T) m) : EqualSpec T n := by
  have eq : ∀ m < n, EqualSpec T m := fun m q => (ih m q).others.equal
  have binders : ∀ k < n, BindersSpec T k := fun k hk =>
    equal_binders_step E.comparing E.congruent E.abstracts fun l hl => eq l (Nat.lt_trans hl hk)
  have quick : ∀ m ≤ n, QuickSpec T m := fun m q =>
    quick_equal_step E.comparing E.congruent E.classified fun k hk => binders k (Nat.lt_of_lt_of_le hk q)
  suffices all : ∀ k < n, Deciding T k by
    have decide : ∀ m < n, DecideSpec T m := fun m q =>
      decide_equal_step E.comparing E.follows E.classified E.names fun k hk => all k (Nat.lt_trans hk q)
    have quick' : ∀ m < n, QuickSpec T m := fun m q => quick m (Nat.le_of_lt q)
    exact @equal_step R T E.comparing E.congruent E.classified n quick' decide
  intro k kn
  have less : ∀ l < k, l < n := fun l hl => Nat.lt_trans hl kn
  have ih' : ∀ l < k, Correct R (Checks T) l := fun l hl => ih l (less l hl)
  refine ⟨(ih k (by omega)).core, (ih k (by omega)).full, quick k (Nat.le_of_lt kn), ?_, H.delta k ih',
    H.projection k ih', fun w df a b ft h => eq k (by omega) w df a b ft.1 ft.2.1 ft.2.2 h, ?_, ?_,
    H.structures k ih', H.strings k ih', H.units k ih'⟩
  · exact fun w df a b ft h => proof_equal_step E.comparing T E.proofs (fun l hl => (ih' l hl).others.infer)
      (fun l hl => (ih' l hl).full) (fun l hl => (ih' l hl).others.equal) w df a b ft.1 ft.2.1 ft.2.2 h
  · exact fun w df a b ft h => equal_applications_step E.congruent (fun l hl => eq l (less l hl))
      (fun l (hl : l < k) => equal_arguments_step E.congruent fun o (ho : o < l) => eq o (by omega)) w df a b ft h
  · exact fun w df a b ft h => eta_equal_step E.proofs E.expands (fun l hl => (ih' l hl).others.infer)
      (fun l hl => (ih' l hl).full) (fun l hl => (ih' l hl).others.equal) w df a b ft h

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem const_inv {G c ls A} (h : Judge W us G (typed (.const c ls) A)) : ∃ k,
    W.constants c = some k ∧ ls.length = k.params.length ∧ ∀ l ∈ ls, l.Scoped us := by
  generalize e : typed (.const c ls) A = J at h
  induction h generalizing A with
  | const x y z => cases e; exact ⟨_, x, y, z⟩
  | conv _ s ih _ => cases e; exact ih rfl
  | _ => cases e

/-- The typed theory satisfies the rules in `Follows`. -/
theorem typing_follows (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    Follows (typing sw inj uniq cons R e) where
  symm := fun ⟨S, G, ag, x, y⟩ => ⟨S, G, ag, y, x⟩
  both := by
    rintro t t' m ⟨S, G, ag, ⟨x, A, v, h⟩, y⟩ r
    rw [e.rel] at r
    obtain ⟨x', v', st⟩ := r S G ag x A v h
    exact ⟨S, G, ag, ⟨x', A, v', (st A h).1⟩, y⟩
  same := by
    rintro t t' m ⟨S, G, ag, ⟨x, A, v, h⟩, _⟩ r
    rw [e.rel] at r
    obtain ⟨x', v', st⟩ := r S G ag x A v h
    exact ag.alike sw lw v v' (st A h).2
  constant := by
    rintro c ls ms ⟨S, G, ag, ⟨_, _, v, h⟩, ⟨_, _, v', h'⟩⟩ q
    cases v
    cases v'
    obtain ⟨k, a, b, d⟩ := const_inv h
    obtain ⟨_, _, _, d'⟩ := const_inv h'
    exact ag.alike sw lw (.const _ ls) (.const _ ms) (.sameConst a b d d' q)

/-- The facts that a correct state of the kernel must have for `equal`. -/
structure Maintains (W : World) (us : List Nat) (R : Setting) : Prop where
  comparing : Comparing R
  names : ∀ s, R.good s → OneTrue s
  zero : ∀ {s} {a b : Int}, R.good s → s.array "nameKnown" a = 2 → s.array "nameKnown" b = 2 → a = b
  successor : ∀ {s} {a b : Int}, R.good s → s.array "nameKnown" a = 3 → s.array "nameKnown" b = 3 → a = b
  plain : ∀ {s} {a : Nat} {k}, R.good s → s.array "nameKnown" a = 2 ∨ s.array "nameKnown" a = 3 →
    W.constants a = some k → k.params = []
  parents : ∀ {s}, R.good s → Parents (Alike W us) s
  keep : ∀ {s t}, R.good s → Joins (Alike W us) s t → Grow s t → R.good t

theorem typing_equality (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (k : Maintains W us R) : Equality (typing sw inj uniq cons R e) where
  comparing := k.comparing
  names := k.names
  congruent := typing_congruent sw lw inj uniq cons R e
  classified := typing_classified sw inj uniq cons R e k.parents k.keep
  abstracts := typing_abstracts sw lw inj uniq cons R e
  proofs := typing_proof sw inj uniq cons R e
  expands := typing_expands sw lw inj uniq cons R e
  follows := typing_follows sw lw inj uniq cons R e

/-- A string has no meaning in the theory yet. -/
theorem no_text {S : Scope} {k a b e} : ¬Sees S k (.text a b) e := fun h => nomatch h

theorem Holds.text_of {s i t} (h : Holds s i t) (e : tagOf s i = 10) : ∃ a b, t = .text a b := by
  cases h with
  | text => exact ⟨_, _, rfl⟩
  | _ => simp_all

section
variable (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)
  (R : Setting) (e : Meant W us R)

/-- `string_equal` accepts only a string on the left side. It has no meaning in the theory yet. -/
theorem string_equal_step (n) : TrySpec (typing sw inj uniq cons R e) "string_equal" n := by
  intro s i j t m Q w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_string_equal) rfl rfl ?_
    have no := h 1 s (.refl w) rfl (by omega)
    have bad : tagOf s i ≠ 10 := fun z => by
      obtain ⟨_, _, rfl⟩ := ht.text_of z
      obtain ⟨_, _, _, ⟨_, _, v, _⟩, _⟩ := ft.2.2
      exact no_text v
    simp [f_string_equal, binary, truth]
    repeat' first
      | exact no
      | exact absurd (by assumption) bad
      | refine And.intro ?_ ?_
      | intro _

theorem string_type_step (n) :
    CallSpec (typing sw inj uniq cons R e) "string_type" (fun _ => []) 10 n := by
  rintro s i t c Q _ _ hd z _ ⟨_, _, _, ⟨_, v⟩, _⟩ _
  obtain ⟨_, _, rfl⟩ := hd.text_of z
  exact absurd v no_text

end

end Lanoda.Shell
