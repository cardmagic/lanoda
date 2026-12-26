import Lanoda.Shell.Sound
/-! `certify_theorem`: the kernel builds the statement that a known theorem must have, and compares it. -/
namespace Lanoda.Shell
open Kernel

/-- The condition of the functions that build a statement. `N k` is the name of the known constant `k`. -/
structure Naming (R : Setting) (N : Int → Int) (s : State) : Prop where
  inv : Inv R s
  names : s.array "knownName" = N
  one : Den s (s.scalar "oneLevel") (.succ .zero)

theorem Naming.calm {R N s u} (h : Naming R N s) (w : Calmly R s u) : Naming R N u :=
  ⟨w.1.inv, (w.1.arrays _ (by decide)).trans h.names, by rw [w.1.scalars _ (by decide)]; exact w.1.grow.level _ _ h.one⟩

/-- An operation on two terms. -/
def operation (N : Int → Int) (k : Int) (a b : Term) : Term := .app (.app (.const (N k) []) a) b
/-- The type of the natural numbers. -/
def naturals (N : Int → Int) : Term := .const (N 1) []
/-- The equation `a = b` in the natural numbers. -/
def equation (N : Int → Int) (a b : Term) : Term :=
  .app (.app (.app (.const (N 34) [.succ .zero]) (naturals N)) a) b
def successor (N : Int → Int) (a : Term) : Term := .app (.const (N 3) []) a
/-- The statement `b` for each value of `k` natural numbers. -/
def quantified (N : Int → Int) : Nat → Term → Term
  | 0, b => b
  | k + 1, b => quantified N k (.pi (naturals N) b)

variable {R : Setting} {N : Int → Int} {n : Nat} {s : State} {Q : Int → State → Prop}

theorem known_term_step {k p ls} (w : Naming R N s) (d : Lists s p ls)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.const (N k) ls) → Q 0 u) :
    Runs program n "known_term" [k, p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_known_term) rfl rfl ?_
    simp [f_known_term, binary, truth]
    intros
    exact cell_step w.inv (.const d) fun u a b => h u a (by rw [← w.names]; exact b)

theorem require_step {k} (w : Naming R N s)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.const (N k) []) → Q 0 u) :
    Runs program n "require_pinned" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_require_pinned) rfl rfl ?_
    simp [f_require_pinned, binary, truth]
    refine known_step w.inv fun u a b _ => ?_
    intros
    exact h u a (by rw [← w.names]; exact b)

theorem operation_step {k i j a b} (w : Naming R N s) (ha : Holds s i a) (hb : Holds s j b)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (operation N k a b) → Q 0 u) :
    Runs program n "operation_term" [k, i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_operation_term) rfl rfl ?_
    simp [f_operation_term]
    refine known_term_step w .nil fun u wu hu => ?_
    refine cell_step wu.1.inv (.app hu (wu.1.grow.holds ha)) fun v wv hv => ?_
    refine cell_step wv.1.inv (.app hv ((wu.trans wv).1.grow.holds hb)) fun x wx hx => ?_
    exact h x ((wu.trans wv).trans wx) hx

theorem successor_step {i a} (w : Naming R N s) (ha : Holds s i a)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (successor N a) → Q 0 u) :
    Runs program n "successor_term" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_successor_term) rfl rfl ?_
    simp [f_successor_term]
    refine known_term_step w .nil fun u wu hu => ?_
    exact cell_step wu.1.inv (.app hu (wu.1.grow.holds ha)) fun v wv hv => h v (wu.trans wv) hv

theorem place_step {k : Nat} (w : Naming R N s)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.var k) → Q 0 u) :
    Runs program n "variable" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_variable) rfl rfl ?_
    simp [f_variable]
    exact cell_step w.inv .var h

theorem pi_step {i j a b} (w : Naming R N s) (ha : Holds s i a) (hb : Holds s j b)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.pi a b) → Q 0 u) :
    Runs program n "arrow" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_arrow) rfl rfl ?_
    simp [f_arrow]
    exact cell_step w.inv (.pi ha hb) h

theorem equation_step {i j a b} (w : Naming R N s) (ha : Holds s i a) (hb : Holds s j b)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (equation N a b) → Q 0 u) :
    Runs program n "natural_equation" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_equation) rfl rfl ?_
    simp [f_natural_equation]
    refine require_step w fun u1 w1 _ => ?_
    refine require_step (w.calm w1) fun u2 w2 h2 => ?_
    have w12 := w1.trans w2
    have single : ∀ {n Q}, (∀ x, Calmly R u2 x → Lists x (x.scalar "result") [.succ .zero] → Q 0 x) →
        Runs program n "single_level" [u2.scalar "oneLevel"] u2 Q := by
      intro n Q k
      cases n with
      | zero => exact runs_zero
      | succ n =>
        refine runs_succ (k := f_single_level) rfl rfl ?_
        simp [f_single_level]
        exact single_step w12.1.inv (w.calm w12).one k
    refine single fun u3 w3 l3 => ?_
    have w13 := w12.trans w3
    refine known_term_step (w.calm w13) l3 fun u4 w4 h4 => ?_
    refine cell_step w4.1.inv (.app h4 ((w3.trans w4).1.grow.holds h2)) fun u5 w5 h5 => ?_
    have w15 := (w13.trans w4).trans w5
    refine cell_step w5.1.inv (.app h5 (w15.1.grow.holds ha)) fun u6 w6 h6 => ?_
    refine cell_step w6.1.inv (.app h6 ((w15.trans w6).1.grow.holds hb)) fun u7 w7 h7 => ?_
    exact h u7 ((w15.trans w6).trans w7) h7

theorem naturals_step {i b} {k : Nat} (small : k < 2 ^ 40) (w : Naming R N s) (hb : Holds s i b)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (quantified N k b) → Q 0 u) :
    Runs program n "for_naturals" [k, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_for_naturals) rfl rfl ?_
    simp [f_for_naturals, binary, truth]
    refine require_step w fun u wu hu => ?_
    refine wp_loop (fun f v => ∃ (m : Nat) (b' : Term), f "count" = m ∧ m ≤ k ∧ f "nat" = u.scalar "result" ∧ Calmly R u v ∧
      Holds v (v.scalar "result") b' ∧ quantified N m b' = quantified N k b)
      ⟨k, b, by simp, Nat.le_refl _, by simp, wu.1.inv |> fun q => (Calmly.refl q).result i,
        by simpa using ((Calmly.refl wu.1.inv).result i).1.grow.holds (wu.1.grow.holds hb), rfl⟩ ?_
    rintro m f v _ ⟨c, b', e1, le, e2, wv, hv, eq⟩
    simp [binary, truth, e1, e2]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · subst z
      exact h v (wu.trans wv) (by rw [← eq]; exact hv)
    · obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      refine pi_step (w.calm (wu.trans wv)) (wv.1.grow.holds hu) hv fun x wx hx => ?_
      exact ⟨c, by rw [wrap_small (by omega) (by omega)]; omega, by omega, wv.trans wx, _, hx, eq⟩

/-- `n % k + k * (n / k) = n` for all `n` and `k`. -/
def identity (N : Int → Int) : Term := quantified N 2 (equation N (operation N 4 (operation N 8 (.var 1) (.var 0))
  (operation N 6 (.var 0) (operation N 7 (.var 1) (.var 0)))) (.var 1))
/-- `n % k + 1 ≤ k` for all `n` and `k` with `1 ≤ k`. -/
def remainderBound (N : Int → Int) : Term := quantified N 2 (.pi (operation N 51 (successor N (.const (N 2) [])) (.var 0))
  (operation N 51 (successor N (operation N 8 (.var 2) (.var 1))) (.var 1)))
/-- `n / 0 = 0` for each `n`. -/
def divisionByZero (N : Int → Int) : Term := quantified N 1 (equation N (operation N 7 (.var 0) (.const (N 2) [])) (.const (N 2) []))
/-- `gcd 0 n = n` for each `n`. -/
def divisorOfZero (N : Int → Int) : Term := quantified N 1 (equation N (operation N 9 (.const (N 2) []) (.var 0)) (.var 0))
/-- `gcd m n = gcd (n % m) m` for all `m` and `n`. -/
def divisorStep (N : Int → Int) : Term := quantified N 2 (equation N (operation N 9 (.var 1) (.var 0))
  (operation N 9 (operation N 8 (.var 0) (.var 1)) (.var 1)))

/-- The statement for each known theorem. -/
def statement (N : Int → Int) (known : Int) : Option Term :=
  if known = 55 then some (identity N)
  else if known = 54 then some (remainderBound N)
  else if known = 56 then some (divisionByZero N)
  else if known = 57 then some (divisorOfZero N)
  else if known = 58 then some (divisorStep N)
  else none

/-- A variable as a step, with a literal index. -/
theorem place_zero (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.var 0) → Q 0 u) :
    Runs program n "variable" [0] s Q := place_step (k := 0) w h
theorem place_one (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.var 1) → Q 0 u) :
    Runs program n "variable" [1] s Q := place_step (k := 1) w h
theorem place_two (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (.var 2) → Q 0 u) :
    Runs program n "variable" [2] s Q := place_step (k := 2) w h

theorem identity_step (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (identity N) → Q 0 u) :
    Runs program n "identity_statement" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_identity_statement) rfl rfl ?_
    simp [f_identity_statement]
    refine place_one w fun u1 w1 h1 => ?_
    refine place_zero (w.calm w1) fun u2 w2 h2 => ?_
    have h1 := w2.1.grow.holds h1
    have w2 := w1.trans w2
    refine operation_step (w.calm w2) h1 h2 fun u3 w3 h3 => ?_
    have h1 := w3.1.grow.holds h1
    have h2 := w3.1.grow.holds h2
    have w3 := w2.trans w3
    refine operation_step (w.calm w3) h1 h2 fun u4 w4 h4 => ?_
    have h1 := w4.1.grow.holds h1
    have h2 := w4.1.grow.holds h2
    have h3 := w4.1.grow.holds h3
    have w4 := w3.trans w4
    refine operation_step (w.calm w4) h2 h4 fun u5 w5 h5 => ?_
    have h1 := w5.1.grow.holds h1
    have h3 := w5.1.grow.holds h3
    have w5 := w4.trans w5
    refine operation_step (w.calm w5) h3 h5 fun u6 w6 h6 => ?_
    have h1 := w6.1.grow.holds h1
    have w6 := w5.trans w6
    refine equation_step (w.calm w6) h6 h1 fun u7 w7 h7 => ?_
    have w7 := w6.trans w7
    exact naturals_step (k := 2) (by decide) (w.calm w7) h7 fun u8 w8 h8 => h u8 (w7.trans w8) h8

theorem bound_step (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (remainderBound N) → Q 0 u) :
    Runs program n "bound_statement" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_bound_statement) rfl rfl ?_
    simp [f_bound_statement]
    refine require_step w fun u0 w0 _ => ?_
    refine place_two (w.calm w0) fun u1 w1 h1 => ?_
    have w1 := w0.trans w1
    refine place_one (w.calm w1) fun u2 w2 h2 => ?_
    have h1 := w2.1.grow.holds h1
    have w2 := w1.trans w2
    refine operation_step (w.calm w2) h1 h2 fun u3 w3 h3 => ?_
    have h2 := w3.1.grow.holds h2
    have w3 := w2.trans w3
    refine successor_step (w.calm w3) h3 fun u4 w4 h4 => ?_
    have h2 := w4.1.grow.holds h2
    have w4 := w3.trans w4
    refine operation_step (w.calm w4) h4 h2 fun u5 w5 h5 => ?_
    have w5 := w4.trans w5
    refine known_term_step (w.calm w5) .nil fun u6 w6 h6 => ?_
    have h5 := w6.1.grow.holds h5
    have w6 := w5.trans w6
    refine successor_step (w.calm w6) h6 fun u7 w7 h7 => ?_
    have h5 := w7.1.grow.holds h5
    have w7 := w6.trans w7
    refine place_zero (w.calm w7) fun u8 w8 h8 => ?_
    have h5 := w8.1.grow.holds h5
    have h7 := w8.1.grow.holds h7
    have w8 := w7.trans w8
    refine operation_step (w.calm w8) h7 h8 fun u9 w9 h9 => ?_
    have h5 := w9.1.grow.holds h5
    have w9 := w8.trans w9
    refine pi_step (w.calm w9) h9 h5 fun ua wa ha => ?_
    have wa := w9.trans wa
    exact naturals_step (k := 2) (by decide) (w.calm wa) ha fun ub wb hb => h ub (wa.trans wb) hb

theorem zero_step {k} (w : Naming R N s)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (if k = 56 then divisionByZero N else divisorOfZero N) → Q 0 u) :
    Runs program n "zero_statement" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_zero_statement) rfl rfl ?_
    simp [f_zero_statement, binary, truth]
    refine known_term_step w .nil fun u1 w1 h1 => ?_
    refine place_zero (w.calm w1) fun u2 w2 h2 => ?_
    have h1 := w2.1.grow.holds h1
    have w2 := w1.trans w2
    refine ⟨fun z => ?_, fun z => ?_⟩
    · refine operation_step (w.calm w2) h2 h1 fun u3 w3 h3 => ?_
      have h1 := w3.1.grow.holds h1
      have w3 := w2.trans w3
      refine equation_step (w.calm w3) h3 h1 fun u4 w4 h4 => ?_
      have w4 := w3.trans w4
      exact naturals_step (k := 1) (by decide) (w.calm w4) h4 fun u5 w5 h5 => h u5 (w4.trans w5) (by rw [if_pos z]; exact h5)
    · refine operation_step (w.calm w2) h1 h2 fun u3 w3 h3 => ?_
      have h2 := w3.1.grow.holds h2
      have w3 := w2.trans w3
      refine equation_step (w.calm w3) h3 h2 fun u4 w4 h4 => ?_
      have w4 := w3.trans w4
      exact naturals_step (k := 1) (by decide) (w.calm w4) h4 fun u5 w5 h5 => h u5 (w4.trans w5) (by rw [if_neg z]; exact h5)

theorem divisor_step (w : Naming R N s) (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (divisorStep N) → Q 0 u) :
    Runs program n "divisor_statement" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_divisor_statement) rfl rfl ?_
    simp [f_divisor_statement]
    refine place_one w fun u1 w1 h1 => ?_
    refine place_zero (w.calm w1) fun u2 w2 h2 => ?_
    have h1 := w2.1.grow.holds h1
    have w2 := w1.trans w2
    refine operation_step (w.calm w2) h1 h2 fun u3 w3 h3 => ?_
    have h1 := w3.1.grow.holds h1
    have h2 := w3.1.grow.holds h2
    have w3 := w2.trans w3
    refine operation_step (w.calm w3) h2 h1 fun u4 w4 h4 => ?_
    have h1 := w4.1.grow.holds h1
    have h3 := w4.1.grow.holds h3
    have w4 := w3.trans w4
    refine operation_step (w.calm w4) h4 h1 fun u5 w5 h5 => ?_
    have h3 := w5.1.grow.holds h3
    have w5 := w4.trans w5
    refine equation_step (w.calm w5) h3 h5 fun u6 w6 h6 => ?_
    have w6 := w5.trans w6
    exact naturals_step (k := 2) (by decide) (w.calm w6) h6 fun u7 w7 h7 => h u7 (w6.trans w7) h7

/-- The real function `certify_theorem`, when `infer_sort` and `equal` are correct. The state is correct after it.
When the name of the theorem is a known one, the type `t` is equal to the statement. -/
theorem certify_theorem_step {T : Typing R} (C : Correct R (Checks T) (n - 1)) {c t} (w : Naming R N s) (df : Defines R s)
    (ht : Holds s (s.array "constantType" c) t) (ct : Closes t)
    (fit : ∀ S, statement N (s.array "nameKnown" c) = some S → T.ready 1 S ∧ ∀ l, T.typed 1 S (.sort l) → T.both t S)
    (h : ∀ u, Calmly R s u → (∀ S, statement N (s.array "nameKnown" c) = some S → T.same t S ∧ ∃ l, T.typed 1 S (.sort l)) → Q 0 u) :
    Runs program n "certify_theorem" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_theorem) rfl rfl ?_
    have rest : ∀ {u S}, Calmly R s u → Holds u (u.scalar "result") S → statement N (s.array "nameKnown" c) = some S → Closes S →
        Runs program n "infer_sort" [u.scalar "result", 1] u fun _ x =>
          Runs program n "equal" [x.array "constantType" c, u.scalar "result"] x fun r z => r = 0 → Q 0 z := by
      intro u S wu hu e cS
      obtain ⟨rd, bo⟩ := fit S e
      refine C.others.sort wu.1.inv (df.went wu.1) hu cS rd fun x l wx tx _ tt => ?_
      have hS := wx.grow.holds hu
      have wx := wu.trans ⟨wx, tx⟩
      rw [wx.1.arrays _ (by decide)]
      refine C.others.equal wx.1.inv (df.went wx.1) (wx.1.grow.holds ht) hS ct cS (bo l tt) fun r z wz tz q z0 => ?_
      exact h z (wx.trans ⟨wz, tz⟩) fun S' e' => by rw [e] at e'; cases e'; exact ⟨q z0, l, tt⟩
    simp [f_certify_theorem, binary, truth]
    have go : ∀ {u S}, Calmly R s u → Holds u (u.scalar "result") S → statement N (s.array "nameKnown" c) = some S → Closes S →
        0 ≤ c → c < (program.width "constantLevels").capacity → u.array "constantLevels" c = 0 →
        Runs program n "infer_sort" [u.scalar "result", 1] u fun _ x => 0 ≤ c → c < (program.width "constantType").capacity →
          Runs program n "equal" [x.array "constantType" c, u.scalar "result"] x fun r z => r = 0 → Q 0 z :=
      fun wu hu e cS _ _ _ => (rest wu hu e cS).mono fun _ _ k _ _ => k
    intros
    refine ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b => ⟨fun d => ?_, fun d => ⟨fun e => ?_, fun e => ⟨fun f => ?_, fun f => ?_⟩⟩⟩⟩⟩
    · exact identity_step w fun u wu hu => go wu hu (by simp [statement, a]) (by simp [Closes, identity, quantified, equation, operation, naturals, Term.bound])
    · exact bound_step w fun u wu hu => go wu hu (by simp [statement, b])
        (by simp [Closes, remainderBound, quantified, successor, operation, naturals, Term.bound])
    · refine zero_step w fun u wu hu => ?_
      rw [if_pos d] at hu
      exact go wu hu (by simp [statement, d]) (by simp [Closes, divisionByZero, quantified, equation, operation, naturals, Term.bound])
    · refine zero_step w fun u wu hu => ?_
      rw [if_neg d] at hu
      exact go wu hu (by simp [statement, e]) (by simp [Closes, divisorOfZero, quantified, equation, operation, naturals, Term.bound])
    · exact divisor_step w fun u wu hu => go wu hu (by simp [statement, f])
        (by simp [Closes, divisorStep, quantified, equation, operation, naturals, Term.bound])
    · exact h s (.refl w.inv) fun S q => by simp [statement, a, b, d, e, f] at q

end Lanoda.Shell
