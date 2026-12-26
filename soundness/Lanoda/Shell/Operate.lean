import Lanoda.Shell.Certify
/-! `certify_operation`: the kernel checks that a known operation on numbers satisfies its equations. -/
namespace Lanoda.Shell
open Kernel

/-- The kernel is in the state `u` after a start in `s`, and it holds the terms in `L`. -/
structure Going (R : Setting) (N : Int → Int) (s u : State) (L : List (Int × Term)) : Prop where
  start : Naming R N s
  calm : Calmly R s u
  bag : ∀ (k : Nat) {i t}, L[k]? = some (i, t) → Holds u i t

variable {R : Setting} {N : Int → Int} {n : Nat} {s u : State} {L : List (Int × Term)} {Q : Int → State → Prop}

theorem Going.name (g : Going R N s u L) : Naming R N u := g.start.calm g.calm

theorem Going.next {v} (g : Going R N s u L) (w : Calmly R u v) : Going R N s v L :=
  ⟨g.start, g.calm.trans w, fun k _ _ e => w.1.grow.holds (g.bag k e)⟩

theorem Going.add {i t} (g : Going R N s u L) (h : Holds u i t) : Going R N s u (L ++ [(i, t)]) := by
  refine ⟨g.start, g.calm, fun k j m e => ?_⟩
  by_cases l : k < L.length
  · exact g.bag k (by rwa [List.getElem?_append_left l] at e)
  · rw [List.getElem?_append_right (by omega)] at e
    cases q : k - L.length with
    | zero => rw [q] at e; cases e; exact h
    | succ _ => rw [q] at e; cases e

/-- The same steps, without the terms. -/
theorem Going.bare (g : Going R N s u L) : Going R N s u [] := ⟨g.start, g.calm, fun _ _ _ e => by simp at e⟩

def self (c : Int) : Term := .const c []
def binary' (f a b : Term) : Term := .app (.app f a) b
def zero' (N : Int → Int) : Term := .const (N 2) []
/-- The two variables of the equations. -/
def firstVariable (N : Int → Int) : Term := .free 0 (naturals N)
def secondVariable (N : Int → Int) : Term := .free 1 (naturals N)
def boolean (N : Int → Int) (b : Bool) : Term := .const (N (if b then 21 else 22)) []

/-- The type that the kernel requires for each operation. -/
def operationType (N : Int → Int) (known : Int) : Option Term :=
  if known = 10 ∨ known = 11 then some (.pi (naturals N) (.pi (naturals N) (.const (N 20) [])))
  else if known = 4 ∨ known = 5 ∨ known = 6 ∨ known = 15 ∨ known = 16 ∨ known = 17 then
    some (.pi (naturals N) (.pi (naturals N) (naturals N)))
  else none

/-- The equations that the kernel checks for each operation `f`. -/
def equations (N : Int → Int) (f : Term) (known : Int) : List (Term × Term) :=
  let l := firstVariable N; let r := secondVariable N; let z := zero' N; let next := successor N
  if known = 4 then [(binary' f l z, l), (binary' f l (next r), next (binary' f l r))]
  else if known = 5 then [(binary' f l z, l), (.app (self (N 45)) z, z), (.app (self (N 45)) (next r), r),
    (binary' f l (next r), .app (self (N 45)) (binary' f l r))]
  else if known = 6 then [(binary' f l z, z), (binary' f l (next r), binary' (self (N 4)) (binary' f l r) l)]
  else if known = 17 then [(binary' f l z, next z), (binary' f l (next r), binary' (self (N 6)) (binary' f l r) l)]
  else if known = 10 ∨ known = 11 then [(binary' f z z, boolean N true), (binary' f z (next r), boolean N (known = 11)),
    (binary' f (next l) z, boolean N false), (binary' f (next l) (next r), binary' f l r)]
  else if known = 15 then [(binary' f l z, l), (binary' f l (next r), binary' f (binary' (self (N 6)) (next (next z)) l) r)]
  else if known = 16 then [(binary' f l z, l), (binary' f l (next r), binary' (self (N 7)) (binary' f l r) (next (next z)))]
  else []

theorem go_node {j l r m} (g : Going R N s u L) (cell : Cell u j l r m)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", m)]) → Q 0 v) : Runs program n "make_node" [j, l, r] u Q :=
  cell_step g.calm.1.inv cell fun v w hv => h v ((g.next w).add hv)

theorem go_known {k} (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", self (N k))]) → Q 0 v) : Runs program n "known_constant" [k] u Q :=
  known_step g.calm.1.inv fun v w hv _ => h v ((g.next w).add (by rw [← g.name.names]; exact hv))

theorem go_require {k} (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", self (N k))]) → Q 0 v) : Runs program n "require_pinned" [k] u Q :=
  require_step g.name fun v w hv => h v ((g.next w).add hv)

theorem go_successor {i a} (g : Going R N s u L) (ha : Holds u i a)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", successor N a)]) → Q 0 v) : Runs program n "successor_term" [i] u Q :=
  successor_step g.name ha fun v w hv => h v ((g.next w).add hv)

theorem go_arrow {i j a b} (g : Going R N s u L) (ha : Holds u i a) (hb : Holds u j b)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", .pi a b)]) → Q 0 v) : Runs program n "arrow" [i, j] u Q :=
  pi_step g.name ha hb fun v w hv => h v ((g.next w).add hv)

theorem go_operate {i j k f a b} (g : Going R N s u L) (hf : Holds u i f) (ha : Holds u j a) (hb : Holds u k b)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", binary' f a b)]) → Q 0 v) :
    Runs program n "operate" [i, j, k] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_operate) rfl rfl ?_
    simp [f_operate]
    refine cell_step g.calm.1.inv (.app hf ha) fun v w hv => ?_
    refine cell_step w.1.inv (.app hv (w.1.grow.holds hb)) fun x w' hx => ?_
    exact h x ((g.next (w.trans w')).add hx)

theorem go_earlier {k} (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", self (N k))]) → Q 0 v) : Runs program n "earlier_operation" [k] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_earlier_operation) rfl rfl ?_
    simp [f_earlier_operation, binary, truth]
    intros
    exact go_node g (.const .nil) fun v g' => h v (by rw [← congrFun g.name.names k]; exact g')

theorem go_type {c i t m} (g : Going R N s u L) (ht : Holds s (s.array "constantType" c) t) (hm : Holds u i m)
    (h : t = m → Q 0 u) : Runs program n "expect_type" [c, i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_type) rfl rfl ?_
    simp [f_expect_type, binary, truth]
    intro _ _ e
    refine h ((g.calm.1.grow.holds ht).unique ?_)
    rw [← g.calm.1.arrays _ (by decide), e]
    exact hm

theorem go_equal {T : Typing R} {i j a b} (C : ∀ n, EqualSpec T n) (df : Defines R s) (g : Going R N s u L)
    (ha : Holds u i a) (hb : Holds u j b) (ca : Closes a) (cb : Closes b) (bo : T.both a b)
    (h : ∀ v, Going R N s v L → T.same a b → Q 0 v) : Runs program n "expect_equal" [i, j] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_equal) rfl rfl ?_
    simp [f_expect_equal, truth]
    exact C n g.calm.1.inv (df.went g.calm.1) ha hb ca cb bo fun r v w tv q z => h v (g.next ⟨w, tv⟩) (q z)

/-- All equations of the operation hold. -/
def Balanced (T : Typing R) (N : Int → Int) (f : Term) (known : Int) : Prop := ∀ p ∈ equations N f known, T.same p.1 p.2
/-- The two sides of each equation have a type. -/
def Comparable (T : Typing R) (N : Int → Int) (f : Term) (known : Int) : Prop := ∀ p ∈ equations N f known, T.both p.1 p.2

macro "shut" : tactic => `(tactic| simp [Closes, Term.bound, binary', self, firstVariable, secondVariable, zero', successor, boolean, naturals])

theorem pair_of {P : Term × Term → Prop} {a b} (x : P a) (y : P b) : ∀ p ∈ [a, b], P p :=
  List.forall_mem_cons.2 ⟨x, List.forall_mem_cons.2 ⟨y, fun _ q => nomatch q⟩⟩
theorem four_of {P : Term × Term → Prop} {a b c d} (x : P a) (y : P b) (z : P c) (w : P d) : ∀ p ∈ [a, b, c, d], P p :=
  List.forall_mem_cons.2 ⟨x, List.forall_mem_cons.2 ⟨y, pair_of z w⟩⟩

theorem left_of {i c} (h : Holds u i (self c)) : u.array "nodeLeft" i = c := by cases h; assumption

set_option maxHeartbeats 4000000 in
theorem go_shift {T : Typing R} (C : ∀ n, EqualSpec T n) {c known i t} (w : Naming R N s) (df : Defines R s) (hi : Holds s i (self c))
    (kind : known = 15 ∨ known = 16) (ht : Holds s (s.array "constantType" c) t)
    (fit : operationType N known = some t → Comparable T N (self c) known)
    (h : ∀ v, Calmly R s v → operationType N known = some t → Balanced T N (self c) known → Q 0 v) :
    Runs program n "certify_shift" [known, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_shift) rfl rfl ?_
    simp [f_certify_shift, binary, truth]
    have g : Going R N s s ([] ++ [(i, self c)]) := Going.add ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩ hi
    refine go_require g fun u1 g => ?_
    refine go_known g fun u2 g => ?_
    refine go_node g (.free (n := 0) (g.bag 1 rfl)) fun u3 g => ?_
    refine go_node g (.free (n := 1) (g.bag 1 rfl)) fun u4 g => ?_
    refine go_successor g (g.bag 4 rfl) fun u5 g => ?_
    refine go_successor g (g.bag 2 rfl) fun u6 g => ?_
    refine go_successor g (g.bag 6 rfl) fun u7 g => ?_
    refine go_arrow g (g.bag 1 rfl) (g.bag 1 rfl) fun u8 g => ?_
    refine go_arrow g (g.bag 1 rfl) (g.bag 8 rfl) fun u9 g => ?_
    intros
    rw [left_of (g.bag 0 rfl)]
    refine go_type g ht (g.bag 9 rfl) fun e => ?_
    have e : operationType N known = some t := by rw [e]; rcases kind with rfl | rfl <;> rfl
    have fit := fit e
    refine go_operate g (g.bag 0 rfl) (g.bag 3 rfl) (g.bag 2 rfl) fun u10 g => ?_
    refine go_equal C df g (g.bag 10 rfl) (g.bag 3 rfl) (by shut) (by shut)
      (by rcases kind with rfl | rfl <;> exact fit _ (.head _)) fun u11 g e1 => ?_
    refine ⟨fun z => ?_, fun z => ?_⟩
    · subst z
      refine go_earlier g fun u12 g => ?_
      refine go_operate g (g.bag 11 rfl) (g.bag 7 rfl) (g.bag 3 rfl) fun u13 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 12 rfl) (g.bag 4 rfl) fun u14 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 3 rfl) (g.bag 5 rfl) fun u15 g => ?_
      exact go_equal C df g (g.bag 14 rfl) (g.bag 13 rfl) (by shut) (by shut)
        (fit _ (.tail _ (.head _))) fun u16 g e2 => h u16 g.calm e (pair_of e1 e2)
    · obtain rfl : known = 16 := by omega
      refine go_operate g (g.bag 0 rfl) (g.bag 3 rfl) (g.bag 4 rfl) fun u12 g => ?_
      refine go_earlier g fun u13 g => ?_
      refine go_operate g (g.bag 12 rfl) (g.bag 11 rfl) (g.bag 7 rfl) fun u14 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 3 rfl) (g.bag 5 rfl) fun u15 g => ?_
      exact go_equal C df g (g.bag 14 rfl) (g.bag 13 rfl) (by shut) (by shut)
        (fit _ (.tail _ (.head _))) fun u16 g e2 => h u16 g.calm e (pair_of e1 e2)

set_option maxHeartbeats 4000000 in
theorem go_predecessor {T : Typing R} (C : ∀ n, EqualSpec T n) {f z k a tp} (w : Naming R N s) (df : Defines R s)
    (hf : Holds s f (self (N 45))) (hz : Holds s z (zero' N)) (hk : Holds s k (self (N 3))) (ha : Holds s a (secondVariable N))
    (ht : Holds s (s.array "constantType" (N 45)) tp)
    (fit : tp = .pi (naturals N) (naturals N) → T.both (.app (self (N 45)) (zero' N)) (zero' N) ∧
      T.both (.app (self (N 45)) (successor N (secondVariable N))) (secondVariable N))
    (h : ∀ v, Calmly R s v → v.scalar "result" = f → tp = .pi (naturals N) (naturals N) → T.same (.app (self (N 45)) (zero' N)) (zero' N) →
      T.same (.app (self (N 45)) (successor N (secondVariable N))) (secondVariable N) → Q 0 v) :
    Runs program n "certify_predecessor" [f, z, k, a] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_predecessor) rfl rfl ?_
    simp [f_certify_predecessor, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    have g := (((g.add hf).add hz).add hk).add ha
    have g := g.add (Holds.free_of ha).2
    intros
    refine go_arrow g (g.bag 4 rfl) (g.bag 4 rfl) fun u1 g => ?_
    intros
    rw [left_of (g.bag 0 rfl)]
    refine go_type g ht (g.bag 5 rfl) fun e => ?_
    obtain ⟨b1, b2⟩ := fit e
    refine go_node g (.app (g.bag 0 rfl) (g.bag 1 rfl)) fun u2 g => ?_
    refine go_equal C df g (g.bag 6 rfl) (g.bag 1 rfl) (by shut) (by shut) b1 fun u3 g e1 => ?_
    refine go_node g (.app (g.bag 2 rfl) (g.bag 3 rfl)) fun u4 g => ?_
    refine go_node g (.app (g.bag 0 rfl) (g.bag 7 rfl)) fun u5 g => ?_
    refine go_equal C df g (g.bag 8 rfl) (g.bag 3 rfl) (by shut) (by shut) b2 fun u6 g e2 => ?_
    exact h _ (g.calm.result f) (by simp) e e1 e2

set_option maxHeartbeats 4000000 in
theorem go_comparison {T : Typing R} (C : ∀ n, EqualSpec T n) {c known i l r t} (w : Naming R N s) (df : Defines R s)
    (hi : Holds s i (self c)) (hl : Holds s l (firstVariable N)) (hr : Holds s r (secondVariable N))
    (kind : known = 10 ∨ known = 11) (ht : Holds s (s.array "constantType" c) t)
    (fit : operationType N known = some t → Comparable T N (self c) known)
    (h : ∀ v, Calmly R s v → operationType N known = some t → Balanced T N (self c) known → Q 0 v) :
    Runs program n "certify_comparison" [known, i, l, r] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_comparison) rfl rfl ?_
    simp [f_certify_comparison, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    have g := ((g.add hi).add hl).add hr
    refine go_require g fun u1 g => ?_
    intros
    have g := g.add (Holds.free_of (g.bag 1 rfl)).2
    refine go_arrow g (g.bag 4 rfl) (g.bag 3 rfl) fun u2 g => ?_
    intros
    have g := g.add (Holds.free_of (g.bag 1 rfl)).2
    refine go_arrow g (g.bag 6 rfl) (g.bag 5 rfl) fun u3 g => ?_
    intros
    rw [left_of (g.bag 0 rfl)]
    refine go_type g ht (g.bag 7 rfl) fun e => ?_
    have e : operationType N known = some t := by rw [e]; rcases kind with rfl | rfl <;> rfl
    have fit := fit e
    have fits : T.both (binary' (self c) (zero' N) (zero' N)) (boolean N true) ∧
        T.both (binary' (self c) (zero' N) (successor N (secondVariable N))) (boolean N (known = 11)) ∧
        T.both (binary' (self c) (successor N (firstVariable N)) (zero' N)) (boolean N false) ∧
        T.both (binary' (self c) (successor N (firstVariable N)) (successor N (secondVariable N))) (binary' (self c) (firstVariable N) (secondVariable N)) := by
      rcases kind with rfl | rfl <;>
        exact ⟨fit _ (.head _), fit _ (.tail _ (.head _)), fit _ (.tail _ (.tail _ (.head _))), fit _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
    clear fit
    obtain ⟨b1, b2, b3, b4⟩ := fits
    refine go_known g fun u4 g => ?_
    refine go_known g fun u5 g => ?_
    refine go_known g fun u6 g => ?_
    refine go_known g fun u7 g => ?_
    refine go_node g (.app (g.bag 11 rfl) (g.bag 1 rfl)) fun u8 g => ?_
    refine go_known g fun u9 g => ?_
    refine go_node g (.app (g.bag 13 rfl) (g.bag 2 rfl)) fun u10 g => ?_
    have g := (((((((g.bare.add (g.bag 0 rfl)).add (g.bag 1 rfl)).add (g.bag 2 rfl)).add (g.bag 8 rfl)).add (g.bag 9 rfl)).add
      (g.bag 10 rfl)).add (g.bag 12 rfl)).add (g.bag 14 rfl)
    refine go_operate g (g.bag 0 rfl) (g.bag 5 rfl) (g.bag 5 rfl) fun u11 g => ?_
    refine go_equal C df g (b := boolean N true) (g.bag 8 rfl) (g.bag 3 rfl) (by shut) (by shut)
      b1 fun u12 g e1 => ?_
    refine go_operate g (g.bag 0 rfl) (g.bag 5 rfl) (g.bag 7 rfl) fun u13 g => ?_
    have rest : ∀ {j}, Holds u13 j (boolean N (known = 11)) → Runs program n "expect_equal" [u13.scalar "result", j] u13 fun _ x =>
        Runs program n "operate" [i, u8.scalar "result", u6.scalar "result"] x fun _ x =>
          Runs program n "expect_equal" [x.scalar "result", u5.scalar "result"] x fun _ x =>
            Runs program n "operate" [i, l, r] x fun _ x =>
              Runs program n "operate" [i, u8.scalar "result", u10.scalar "result"] x fun _ y =>
                Runs program n "expect_equal" [y.scalar "result", x.scalar "result"] y fun _ x => Q 0 x := by
      intro j hj
      refine go_equal C df g (g.bag 9 rfl) hj (by shut) (by shut)
        b2 fun u14 g e2 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 6 rfl) (g.bag 5 rfl) fun u15 g => ?_
      refine go_equal C df g (b := boolean N false) (g.bag 10 rfl) (g.bag 4 rfl) (by shut) (by shut)
        b3 fun u16 g e3 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 1 rfl) (g.bag 2 rfl) fun u17 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 6 rfl) (g.bag 7 rfl) fun u18 g => ?_
      refine go_equal C df g (g.bag 12 rfl) (g.bag 11 rfl) (by shut) (by shut)
        b4 fun u19 g e4 => ?_
      exact h u19 g.calm e (by rcases kind with rfl | rfl <;> exact four_of e1 e2 e3 e4)
    refine ⟨fun z => rest ?_, fun z => rest ?_⟩
    · rw [show decide (known = 11) = false by simpa using z]; exact g.bag 4 rfl
    · rw [show decide (known = 11) = true by simpa using z]; exact g.bag 3 rfl

theorem Going.type {c t} (g : Going R N s u L) (ht : Holds s (s.array "constantType" c) t) :
    Holds u (u.array "constantType" c) t := by
  rw [g.calm.1.arrays _ (by decide)]; exact g.calm.1.grow.holds ht

set_option maxHeartbeats 8000000 in
theorem go_recursion {T : Typing R} (C : ∀ n, EqualSpec T n) {c known i t tp} (w : Naming R N s) (df : Defines R s)
    (hi : Holds s i (self c)) (kind : known = 4 ∨ known = 5 ∨ known = 6 ∨ known = 17 ∨ known = 10 ∨ known = 11)
    (ht : Holds s (s.array "constantType" c) t) (hp : known = 5 → Holds s (s.array "constantType" (N 45)) tp)
    (fit : operationType N known = some t → (known = 5 → tp = .pi (naturals N) (naturals N)) → Comparable T N (self c) known)
    (fitp : known = 5 → operationType N known = some t → T.both (binary' (self c) (firstVariable N) (zero' N)) (firstVariable N))
    (h : ∀ v, Calmly R s v → operationType N known = some t → Balanced T N (self c) known → Q 0 v) :
    Runs program n "certify_recursion" [known, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_recursion) rfl rfl ?_
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    have g := g.add hi
    rcases kind with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [f_certify_recursion, binary, truth]
    all_goals refine go_require g fun u1 g => ?_
    all_goals refine go_known g fun u2 g => ?_
    all_goals refine go_known g fun u3 g => ?_
    all_goals refine go_node g (.free (n := 0) (g.bag 1 rfl)) fun u4 g => ?_
    all_goals refine go_node g (.free (n := 1) (g.bag 1 rfl)) fun u5 g => ?_
    all_goals refine go_node g (.app (g.bag 3 rfl) (g.bag 5 rfl)) fun u6 g => ?_
    rotate_left 4
    · exact go_comparison C g.name (df.went g.calm.1) (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) (.inl rfl) (g.type ht)
        (fun e => fit e (by simp)) fun v a b c => h v (g.next a).calm b c
    · exact go_comparison C g.name (df.went g.calm.1) (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) (.inr rfl) (g.type ht)
        (fun e => fit e (by simp)) fun v a b c => h v (g.next a).calm b c
    all_goals refine go_arrow g (g.bag 1 rfl) (g.bag 1 rfl) fun u7 g => ?_
    all_goals refine go_arrow g (g.bag 1 rfl) (g.bag 7 rfl) fun u8 g => ?_
    all_goals intros
    all_goals rw [left_of (g.bag 0 rfl)]
    all_goals refine go_type g ht (g.bag 8 rfl) fun e => ?_
    all_goals refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 2 rfl) fun u9 g => ?_
    · have e : operationType N 4 = some t := by rw [e]; rfl
      have fit := fit e (by simp)
      refine go_equal C df g (g.bag 9 rfl) (g.bag 4 rfl) (by shut) (by shut) (fit _ (.head _)) fun u10 g e1 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) fun u11 g => ?_
      refine go_node g (.app (g.bag 3 rfl) (g.bag 10 rfl)) fun u12 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 6 rfl) fun u13 g => ?_
      exact go_equal C df g (g.bag 12 rfl) (g.bag 11 rfl) (by shut) (by shut) (fit _ (.tail _ (.head _)))
        fun u14 g e2 => h u14 g.calm e (pair_of e1 e2)
    · have e : operationType N 5 = some t := by rw [e]; rfl
      refine go_equal C df g (g.bag 9 rfl) (g.bag 4 rfl) (by shut) (by shut) (fitp rfl e) fun u10 g e1 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) fun u11 g => ?_
      refine go_known g fun u12 g => ?_
      refine go_predecessor C g.name (df.went g.calm.1) (g.bag 11 rfl) (g.bag 2 rfl) (g.bag 3 rfl) (g.bag 5 rfl) (g.type (hp rfl))
        (fun q => ⟨fit e (fun _ => q) _ (.tail _ (.head _)), fit e (fun _ => q) _ (.tail _ (.tail _ (.head _)))⟩) fun u13 a b e4 e2 e3 => ?_
      have pr : ∀ x ∈ equations N (self c) 5, T.both x.1 x.2 := fit e fun _ => e4
      have g := g.next a
      refine go_node g (.app (b ▸ g.bag 11 rfl) (g.bag 10 rfl)) fun u14 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 6 rfl) fun u15 g => ?_
      exact go_equal C df g (g.bag 13 rfl) (g.bag 12 rfl) (by shut) (by shut) (pr _ (.tail _ (.tail _ (.tail _ (.head _)))))
        fun u16 g e5 => h u16 g.calm e (four_of e1 e2 e3 e5)
    · have e : operationType N 6 = some t := by rw [e]; rfl
      have fit := fit e (by simp)
      refine go_equal C df g (g.bag 9 rfl) (g.bag 2 rfl) (by shut) (by shut) (fit _ (.head _)) fun u10 g e1 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) fun u11 g => ?_
      refine go_earlier g fun u12 g => ?_
      refine go_operate g (g.bag 11 rfl) (g.bag 10 rfl) (g.bag 4 rfl) fun u13 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 6 rfl) fun u14 g => ?_
      exact go_equal C df g (g.bag 13 rfl) (g.bag 12 rfl) (by shut) (by shut) (fit _ (.tail _ (.head _)))
        fun u15 g e2 => h u15 g.calm e (pair_of e1 e2)
    · have e : operationType N 17 = some t := by rw [e]; rfl
      have fit := fit e (by simp)
      refine go_node g (.app (g.bag 3 rfl) (g.bag 2 rfl)) fun ua g => ?_
      refine go_equal C df g (g.bag 9 rfl) (g.bag 10 rfl) (by shut) (by shut) (fit _ (.head _)) fun u10 g e1 => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 5 rfl) fun u11 g => ?_
      refine go_earlier g fun u12 g => ?_
      refine go_operate g (g.bag 12 rfl) (g.bag 11 rfl) (g.bag 4 rfl) fun u13 g => ?_
      refine go_operate g (g.bag 0 rfl) (g.bag 4 rfl) (g.bag 6 rfl) fun u14 g => ?_
      exact go_equal C df g (g.bag 14 rfl) (g.bag 13 rfl) (by shut) (by shut) (fit _ (.tail _ (.head _)))
        fun u15 g e2 => h u15 g.calm e (pair_of e1 e2)

set_option maxHeartbeats 4000000 in
/-- The real function `certify_operation`, when `equal` is correct. The state is correct after it. When the name is a
known operation, the constant has the required type, and it satisfies the equations of the operation. -/
theorem certify_operation_step {T : Typing R} (C : ∀ n, EqualSpec T n) {c known t tp} (w : Naming R N s) (df : Defines R s)
    (en : s.array "nameKnown" c = known) (ht : Holds s (s.array "constantType" c) t)
    (hp : known = 5 → Holds s (s.array "constantType" (N 45)) tp)
    (fit : s.array "constantLevels" c = 0 → operationType N known = some t → (known = 5 → tp = .pi (naturals N) (naturals N)) → Comparable T N (self c) known)
    (fitp : s.array "constantLevels" c = 0 → known = 5 → operationType N known = some t → T.both (binary' (self c) (firstVariable N) (zero' N)) (firstVariable N))
    (h : ∀ v, Calmly R s v → (operationType N known ≠ none → s.array "constantLevels" c = 0) → (∀ A, operationType N known = some A → A = t) → Balanced T N (self c) known → Q 0 v) :
    Runs program n "certify_operation" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_operation) rfl rfl ?_
    simp [f_certify_operation, binary, truth, en]
    have some_of : operationType N known = some t → ∀ A, operationType N known = some A → A = t := fun e A q => by
      rw [e] at q; cases q; rfl
    have other : ∀ {v}, Calmly R s v → known ∉ [4, 5, 6, 10, 11, 15, 16, 17] → Q 0 v := fun a q => by
      simp at q
      refine h _ a (fun e => absurd (by simp [operationType, q]) e) (fun A e => ?_) fun p m => ?_
      · simp [operationType, q] at e
      · simp [equations, q] at m
    intros
    refine ⟨fun z => other (.refl w.inv) (by simp; omega), fun z => ⟨fun z' => ?_, fun z' => other (.refl w.inv) (by simp; omega)⟩⟩
    intro _ _ lv
    refine cell_step w.inv (.const .nil) fun u a hu => ?_
    have g : Going R N s u [] := ⟨w, a, fun _ _ _ e => by simp at e⟩
    have recu : known = 4 ∨ known = 5 ∨ known = 6 ∨ known = 17 ∨ known = 10 ∨ known = 11 →
        Runs program n "certify_recursion" [known, u.scalar "result"] u fun _ x => Q 0 x := fun q =>
      go_recursion C (w.calm a) (df.went a.1) hu q (g.type ht) (fun e => g.type (hp e)) (fit lv) (fitp lv) fun v b e k =>
        h v (a.trans b) (fun _ => lv) (some_of e) k
    have shift : known = 15 ∨ known = 16 → Runs program n "certify_shift" [known, u.scalar "result"] u fun _ x => Q 0 x := fun q =>
      go_shift C (w.calm a) (df.went a.1) hu q (g.type ht) (fun e => fit lv e (by omega)) fun v b e k =>
        h v (a.trans b) (fun _ => lv) (some_of e) k
    repeat' first
      | exact recu (by omega)
      | exact shift (by omega)
      | exact other a (by simp; omega)
      | refine And.intro ?_ ?_
      | intro _

end Lanoda.Shell
