import Lanoda.Shell.Constructor
/-! `reduce_natural` and the functions that it uses. They calculate with numerals. -/
namespace Lanoda.Shell
open Kernel

theorem calm_splits {R : Setting} {s u} (w : Inv R s) (o : Splits s u) : Calmly R s u := by
  have ar := o.outside.arrays
  have sc := o.outside.scalars
  obtain ⟨cu, tu, gu⟩ := stores_grow (t := u) w.core w.tables
    (fun a q => ar a (by revert a; decide)) (fun a q => sc a (by revert a; decide)) fun _ => ⟨o.numerals, o.swells⟩
  have num := w.numbers
  have nf := num.fuel
  have c2 := sc "walkEpoch" (by decide)
  have c3 := sc "stackTop" (by decide)
  have := o.low
  have := o.high
  have c4 : cost u ≤ cost s := by simp only [cost, c2]; omega
  have so : Soft s u := ⟨cu, tu, gu, ⟨fun a q => ar a fun e => q ((by decide : ∀ x ∈ divisionNames ++ numeralNames, x ∈ quietNames) a e),
    fun a q => sc a fun e => q ((by decide : ∀ x ∈ divisionCounts ++ numeralCounts, x ∈ quietCounts) a e)⟩,
    fun q => by rw [ar _ (by decide), c2]; exact q⟩
  have nc := num.cost
  exact ⟨so.went w ⟨by omega, by rw [c2]; exact num.epoch, by omega,
    by rw [c3]; exact num.stack⟩ (fun _ _ => by rw [ar _ (by decide)]) c4, c3⟩

theorem Reckons.splits {s u} (r : Reckons s u) : Splits s u :=
  ⟨r.numerals, r.swells, ⟨fun a q => r.outside.arrays a fun e => q (List.mem_append_right _ e),
    fun a q => r.outside.scalars a fun e => q ((by decide : ∀ x ∈ "fuel" :: numeralCounts, x ∈ divisionCounts ++ numeralCounts) a e)⟩,
    r.low, r.high⟩

theorem Visible.back {R : Setting} {b s u c} (v : Visible u c) (w : Went R b s u) : Visible s c := by
  simp only [Visible] at v ⊢
  rwa [w.arrays "constantJob" (by decide), w.arrays "constantStage" (by decide),
    w.scalars _ (by decide), w.scalars _ (by decide)] at v

/-- The number that the operation `op` gives. -/
def calculate (op : Int) (x y : Nat) : Nat :=
  if op = 4 then x + y else if op = 5 then x - y else if op = 6 then x * y else if op = 7 then x / y
  else if op = 8 then x % y else if op = 9 then Nat.gcd x y else if op = 15 then x * 2 ^ y
  else if op = 16 then x / 2 ^ y else x ^ y

/-- The term that the operation `op` gives. The names 21 and 22 are `true` and `false`. -/
inductive Answer (s : State) (op : Int) (x y : Nat) : Term → Prop
  | number {l r} : op ∈ [4, 5, 6, 7, 8, 9, 15, 16, 17] → Answer s op x y (.natural (calculate op x y) l r)
  | truth {k} : (op = 10 ∧ k = if x = y then 21 else 22) ∨ (op = 11 ∧ k = if x ≤ y then 21 else 22) →
      Visible s (s.array "knownName" k) → Answer s op x y (.const (s.array "knownName" k) [])

theorem Answer.closes {s op x y z} (h : Answer s op x y z) : Closes z := by cases h <;> rfl

theorem Answer.back {R : Setting} {b s u op x y z} (h : Answer u op x y z) (w : Went R b s u) : Answer s op x y z := by
  cases h with
  | number q => exact .number q
  | truth q v =>
    rw [w.arrays "knownName" (by decide)] at v ⊢
    exact .truth q (v.back w)

variable {R : Setting}

/-- `boolean_result` gives `true` for 1 and `false` for each other number. -/
theorem truth_step {n s} {v : Int} {Q : Int → State → Prop} (w : Inv R s)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.const (s.array "knownName" (if v = 1 then 21 else 22)) []) →
      Visible s (s.array "knownName" (if v = 1 then 21 else 22)) → Q 0 u) :
    Runs program n "boolean_result" [v] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_boolean_result) rfl rfl ?_
    simp [f_boolean_result, binary, truth]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact known_step w fun u a b c => h u a (by simpa [e] using b) (by simpa [e] using c)
    · exact known_step w fun u a b c => h u a (by simpa [e] using b) (by simpa [e] using c)

/-- Status 0 of `natural_small_value` means that `result` is the value. -/
theorem natural_small_value_spec {n s j x} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x)
    (h : ∀ r v, (r = 0 → v = x) → Q r { s with scalar := set s.scalar "result" v }) (no : Q 1 s) :
    Runs program n "natural_small_value" [j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_small_value) rfl rfl ?_
    have e := (k.entry j hj.low hj.high).size
    have v := hj.value
    simp [f_natural_small_value, binary, truth]
    intro _ _
    refine ⟨fun l => ?_, fun _ => no⟩
    intros
    refine ⟨fun z => ?_, fun z => h 0 0 fun _ => (hj.zero z).symm⟩
    intros
    refine h 0 _ fun _ => ?_
    have one : s.array "naturalSize" j = 1 := by omega
    rw [one] at v
    simpa [worth] using v

/-- `binary_natural` gives the answer of the operation. -/
theorem binary_natural_spec {n s l r} {op : Int} {x y : Nat} {Q : Int → State → Prop} (w : Inv R s)
    (ha : Numeral s l x) (hb : Numeral s r y)
    (h : ∀ v u, Calmly R s u → (v = 0 → ∃ z, Answer s op x y z ∧ Holds u (u.scalar "result") z) → Q v u) :
    Runs program n "binary_natural" [op, l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_binary_natural) rfl rfl ?_
    have k := w.numerals
    have fl := w.numbers.fuel
    have fin : ∀ {u} {v : Nat}, Calmly R s u → Numeral u (u.scalar "result") v → op ∈ [4, 5, 6, 7, 8, 9, 15, 16, 17] →
        v = calculate op x y → Runs program n "make_node" [9, u.scalar "result", 0] u fun _ => Q 0 := by
      rintro u v c hv m rfl
      exact cell_step c.1.inv (.natural c.1.inv.numerals hv) fun t ct ht => h 0 t (c.trans ct) fun _ => ⟨_, .number m, ht⟩
    simp [f_binary_natural, binary, truth]
    have calm : ∀ {t u}, Calmly R s t → Splits t u → Calmly R s u := fun a b => a.trans (calm_splits a.1.inv b)
    have fuel : ∀ {u}, Calmly R s u → 0 ≤ u.scalar "fuel" ∧ u.scalar "fuel" < 2 ^ 62 := fun {u} c => by
      have a := c.1.inv.numbers.fuel
      have b := c.1.inv.numbers.cost
      have e := c.1.inv.numbers.epoch
      simp only [cost] at b
      omega
    have s0 := Calmly.refl w
    refine ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ =>
      ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ => ⟨fun e => ?_, fun _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩
    · refine truth_step w fun u c hu v => h 0 u c fun _ => ⟨_, .truth (.inl ⟨e, ?_⟩) v, hu⟩
      by_cases q : l = r
      · subst q
        have := ha.value.symm.trans hb.value
        simp [show x = y by omega]
      · have : x ≠ y := by rintro rfl; exact q (ha.unique k hb)
        simp [q, this]
    · refine natural_compare_spec k ha hb fun v hv => ?_
      have c : Calmly R s { s with scalar := set s.scalar "result" v } := ⟨w.result v, by simp⟩
      refine truth_step c.1.inv fun u cu hu vi => h 0 u (c.trans cu) fun _ => ⟨_, .back (.truth (.inr ⟨e, ?_⟩) vi) c.1, hu⟩
      by_cases q : x ≤ y
      · simp [q, show v ≤ 0 by omega]
      · simp [q, show ¬v ≤ 0 by omega]
    · refine natural_add_spec k ha hb fun u a b c o => fin (calm_of w o a b) (v := x + y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    · refine natural_subtract_spec k ha hb fun u a b c o => fin (calm_of w o a b) (v := x - y) ?_ (by simp [e]) (by simp [calculate, e])
      rwa [show max ((x : Int) - y) 0 = (x - y : Nat) by omega] at c
    · refine natural_multiply_spec k ha hb (fuel s0) fun u a b c o f1 f2 =>
        fin (calm s0 (Reckons.splits ⟨a, b, o, f1, f2⟩)) (v := x * y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    · exact natural_divide_spec k ha hb (fuel s0) fun u a c _ =>
        fin (calm s0 a) (v := x / y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    · exact natural_remainder_spec k ha hb (fuel s0) fun u a c =>
        fin (calm s0 a) (v := x % y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    · exact natural_common_divisor_spec k ha hb (fuel s0) fun u a c =>
        fin (calm s0 a) (v := Nat.gcd x y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    refine natural_small_value_spec k hb (fun v z hz => ?_) ⟨by simp, fun _ => h 1 s s0 (by omega)⟩
    have c1 : Calmly R s { s with scalar := set s.scalar "result" z } := ⟨w.result z, by simp⟩
    refine ⟨fun v0 => ⟨fun _ => ?_, fun _ => h 1 _ c1 (by omega)⟩, fun _ => h 1 _ c1 (by omega)⟩
    obtain rfl := hz v0
    have a1 := ha.swells k (c1.1.grow.numerals k).2
    simp only [set_same]
    refine ⟨fun e => ?_, fun _ => ?_⟩
    · exact natural_power_spec c1.1.inv.numerals a1 (fuel c1) fun u ru c =>
        fin (calm c1 ru.splits) (v := x ^ y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    refine small_natural_spec c1.1.inv.numerals (by decide) fun u2 a b c o => ?_
    have c2 := c1.trans (calm_of c1.1.inv o a b)
    refine natural_power_spec a c (fuel c2) fun u3 r3 p => ?_
    have c3 := calm c2 r3.splits
    have a3 := ha.swells k (c3.1.grow.numerals k).2
    have p : Numeral u3 (u3.scalar "result") ((2 ^ y : Nat) : Int) := by simpa using p
    refine ⟨fun e => ?_, fun _ e => ?_⟩
    · refine natural_multiply_spec r3.numerals a3 p (fuel c3) fun u a b c o f1 f2 =>
        fin (calm c3 (Reckons.splits ⟨a, b, o, f1, f2⟩)) (v := x * 2 ^ y) (by simpa using c) (by simp [e]) (by simp [calculate, e])
    · exact natural_divide_spec r3.numerals a3 p (fuel c3) fun u a c _ =>
        fin (calm c3 a) (v := x / 2 ^ y) (by simpa using c) (by simp [e]) (by simp [calculate, e])

/-- The name `k` is a theorem from an earlier declaration. -/
def Proven (s : State) (k : Int) : Prop := s.array "knownName" k ≠ 0 ∧
  s.array "constantKind" (s.array "knownName" k) = 3 ∧ s.array "constantJob" (s.array "knownName" k) < s.scalar "currentDeclaration"

theorem proven_spec {n s k} {Q : Int → State → Prop} (h : ∀ r, (r = 0 → Proven s k) → Q r s) :
    Runs program n "proven" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_proven) rfl rfl ?_
    have no := h 1 (by omega)
    have yes := fun a b c => h 0 fun _ => ⟨a, b, c⟩
    simp [f_proven, binary, truth]
    repeat' first
      | exact no
      | exact yes (by assumption) (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- The operation `op` has the theorems that the kernel needs before it uses the operation. -/
structure Permitted (s : State) (op : Int) : Prop where
  known : op ∈ [4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17]
  division : op ∈ [7, 8, 9, 16] → Proven s 54 ∧ Proven s 55
  byZero : op = 7 ∨ op = 16 → Proven s 56
  divisor : op = 9 → Proven s 57 ∧ Proven s 58

theorem accelerated_spec {n s op} {Q : Int → State → Prop} (h : ∀ r, (r = 0 → Permitted s op) → Q r s) :
    Runs program n "accelerated" [op] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_accelerated) rfl rfl ?_
    have no := h 1 (by omega)
    simp [f_accelerated, binary, truth]
    repeat' first
      | exact no
      | exact h 0 fun _ => by
          constructor <;> (try simp only [List.mem_cons, List.not_mem_nil, or_false]) <;> grind
      | refine proven_spec fun _ _ => ?_
      | refine And.intro ?_ ?_
      | intro _

/-- The meaning of a term is the number `x`: a numeral, or the constructor `zero`. -/
inductive Valued (s : State) : Term → Nat → Prop
  | natural {x l r} : Valued s (.natural x l r) x
  | zero {c ls} : s.array "nameKnown" c = 2 → Valued s (.const c ls) 0

/-- `natural_value` reduces the term and gives its number. -/
theorem natural_value_spec {n s i t} {Q : Int → State → Prop} (hc : ∀ k < n, TotalSpec R "reduce_full" [] k)
    (w : Inv R s) (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (ab : R.able t)
    (h : ∀ r u, Calmly R s u → (r = 0 → ∃ m x, R t m ∧ Valued s m x ∧ Numeral u (u.scalar "result") (x : Nat)) → Q r u) :
    Runs program n "natural_value" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_value) rfl rfl ?_
    simp [f_natural_value, binary, truth]
    refine hc n (by omega) w df hd cl ab fun u m wu tu hu ru _ => ?_
    have cu : Calmly R s u := ⟨wu, tu⟩
    have no := h 1 u cu (by omega)
    have yes : tagOf u (u.scalar "result") = 9 → Q 0 { u with scalar := set u.scalar "result" (u.array "nodeLeft" (u.scalar "result")) } := by
      intro z
      obtain ⟨x, a, b, rfl⟩ := hu.natural_of z
      have hk : Numeral u (u.array "nodeLeft" (u.scalar "result")) x := by cases hu with | natural _ _ x _ _ z => rw [x]; exact z
      refine h 0 _ (cu.trans ⟨wu.inv.result _, by simp⟩) fun _ => ⟨_, x, ru, .natural, ?_⟩
      simpa using hk.swells wu.inv.numerals ((wu.inv.result (base := 0) _).grow.numerals wu.inv.numerals).2
    have zero : tagOf u (u.scalar "result") = 3 → u.array "nameKnown" (u.array "nodeLeft" (u.scalar "result")) = 2 →
        Runs program n "small_natural" [0] u fun _ => Q 0 := by
      intro z k
      obtain ⟨ls, rfl, _⟩ := hu.const_of z
      refine small_step wu.inv fun v cv hv => h 0 v (cu.trans cv) fun _ => ⟨_, 0, ru, .zero ?_, by simpa using hv⟩
      rwa [wu.arrays _ (by decide)] at k
    repeat' first
      | exact no
      | exact yes (by assumption)
      | exact zero (by assumption) (by assumption)
      | refine And.intro ?_ ?_
      | intro _

/-- The operation is an earlier definition, and the kernel can use it. -/
structure Active (s : State) (c op : Int) : Prop where
  name : s.array "nameKnown" c = op
  kind : s.array "constantKind" c = 2
  job : s.array "constantJob" c ≠ 0 ∧ s.array "constantJob" c < s.scalar "currentDeclaration"
  permitted : Permitted s op

/-- The rules for the calculations. -/
structure Reckoner (R : Setting) : Prop where
  successor : ∀ {s c ls a m x l r}, R.good s → s.array "nameKnown" c = 3 → R a m → Valued s m x →
    R (.app (.const c ls) a) (.natural (x + 1) l r)
  operate : ∀ {s c ls a b m m' x y z op}, R.good s → Active s c op → R a m → Valued s m x → R b m' → Valued s m' y →
    Answer s op x y z → R (.app (.app (.const c ls) a) b) z

/-- `reduce_natural` is a correct step. -/
theorem reduce_natural_step (C : Reckoner R) {n} (hc : ∀ k < n, TotalSpec R "reduce_full" [] k) :
    StepSpec R "reduce_natural" [] n := by
  intro s i t Q w df hd cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_reduce_natural) rfl rfl ?_
    have hc' : ∀ k < n, TotalSpec R "reduce_full" [] k := fun k l => hc k (by omega)
    have no : ∀ u, Calmly R s u → Q 1 u := fun u c => h 1 u c.1 c.2 (by omega)
    have no0 := no s (.refl w)
    simp [f_reduce_natural, binary, truth]
    have right : ∀ {j f a u}, Holds s j (.app f a) → Calmly R s u → Holds u (s.array "nodeRight" j) a := by
      intro j f a u hj c
      cases hj with | app _ _ _ y => exact c.1.grow.holds y
    repeat' first
      | exact no0
      | refine visible_spec fun _ _ => ?_
      | refine accelerated_spec fun _ _ => ?_
      | refine And.intro ?_ ?_
      | with_reducible intro _
    · have z1 : tagOf s i = 4 := by assumption
      have z2 : tagOf s (s.array "nodeLeft" i) = 3 := by assumption
      have k : s.array "nameKnown" (s.array "nodeLeft" (s.array "nodeLeft" i)) = 3 := by assumption
      obtain ⟨f, a, rfl, hf, ha⟩ := hd.app_of z1
      obtain ⟨ls, rfl, _⟩ := hf.const_of z2
      refine natural_value_spec hc' w df ha (by simp only [Closes, Term.bound] at cl ⊢; omega) (R.ableApp ab).2 fun r u cu e => ⟨fun z => ?_, fun _ => no u cu⟩
      obtain ⟨m, x, rm, vx, hx⟩ := e z
      refine small_step cu.1.inv fun v cv hv => ?_
      have hx := hx.swells cu.1.inv.numerals (cv.1.grow.numerals cu.1.inv.numerals).2
      refine natural_add_spec cv.1.inv.numerals hx hv fun y a b c o => ?_
      have cy := (cu.trans cv).trans (calm_of cv.1.inv o a b)
      have c : Numeral y (y.scalar "result") ((x + 1 : Nat) : Int) := by
        rwa [show (x : Int) + max 1 0 = (x + 1 : Nat) by omega] at c
      refine cell_step cy.1.inv (.natural cy.1.inv.numerals c) fun t ct ht => ?_
      have cz := cy.trans ct
      exact h 0 t cz.1 cz.2 fun _ => ⟨_, ht, C.successor w.good k rm vx, rfl⟩
    · have z1 : tagOf s i = 4 := by assumption
      have z2 : tagOf s (s.array "nodeLeft" i) = 4 := by assumption
      have z3 : tagOf s (s.array "nodeLeft" (s.array "nodeLeft" i)) = 3 := by assumption
      obtain ⟨g, b, rfl, hg, hb⟩ := hd.app_of z1
      obtain ⟨f, a, rfl, hf, ha⟩ := hg.app_of z2
      obtain ⟨ls, rfl, _⟩ := hf.const_of z3
      have ac : Active s (s.array "nodeLeft" (s.array "nodeLeft" (s.array "nodeLeft" i)))
          (s.array "nameKnown" (s.array "nodeLeft" (s.array "nodeLeft" (s.array "nodeLeft" i)))) :=
        ⟨rfl, by assumption, ⟨by assumption, by assumption⟩, by first | assumption | exact (by assumption : _ → Permitted s _) (by assumption)⟩
      simp only [Closes, Term.bound] at cl
      refine natural_value_spec hc' w df ha (by simp only [Closes]; omega) (R.ableApp (R.ableApp ab).1).2 fun r u cu e => ⟨fun z => ?_, fun _ => no u cu⟩
      obtain ⟨m, x, rm, vx, hx⟩ := e z
      intros
      have er : u.array "nodeRight" i = s.array "nodeRight" i :=
        cu.1.grow.node "nodeRight" (by simp) i hd.live
      rw [er]
      refine natural_value_spec hc' cu.1.inv (df.went cu.1) (cu.1.grow.holds hb) (by simp only [Closes]; omega) (R.ableApp ab).2 fun r v cv e =>
        ⟨fun z => ?_, fun _ => no v (cu.trans cv)⟩
      obtain ⟨m', y, rm', vy, hy⟩ := e z
      have hx := hx.swells cu.1.inv.numerals (cv.1.grow.numerals cu.1.inv.numerals).2
      have cv' := cu.trans cv
      refine binary_natural_spec cv.1.inv hx hy fun r t ct e => ⟨fun z => ?_, fun _ => no t (cv'.trans ct)⟩
      obtain ⟨w', an, hw⟩ := e z
      have ct' := cv'.trans ct
      have vy' : Valued s m' y := by
        cases vy with
        | natural => exact .natural
        | zero k => exact .zero (by rwa [cu.1.arrays _ (by decide)] at k)
      exact h 0 t ct'.1 ct'.2 fun _ => ⟨w', hw, C.operate w.good ac rm vx rm' vy' (an.back cv'.1), an.closes⟩

end Lanoda.Shell
