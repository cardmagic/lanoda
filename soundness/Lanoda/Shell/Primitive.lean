import Lanoda.Shell.Arithmetic
/-! `check_axiom` and `check_quotient`: the kernel permits only the standard axioms and the standard quotient constants. -/
namespace Lanoda.Shell
open Kernel

def proposition : Term := .sort .zero
/-- The function `f` with the variable `k`. -/
def at' (f : Term) (k : Nat) : Term := .app f (.var k)
/-- `Quot.mk` or `Quot` with the carrier and the relation, which are the variables `c + 1` and `c`. -/
def quotientTerm (N : Int → Int) (k : Int) (ls : List Level) (c : Nat) : Term := at' (at' (.const (N k) ls) (c + 1)) c
def relationType : Term := .pi (.var 0) (.pi (.var 1) proposition)
/-- `body` for each type and each relation on it. -/
def underRelation (l : Level) (body : Term) : Term := .pi (.sort l) (.pi relationType body)
def relatedTerm (r a b : Nat) : Term := at' (at' (.var r) a) b
/-- Propositional extensionality: `(a ↔ b) → a = b` for all propositions `a` and `b`. -/
def extensionality (N : Int → Int) : Term :=
  .pi proposition (.pi proposition (.pi (at' (at' (.const (N 36) []) 1) 0)
    (at' (at' (.app (.const (N 34) [.succ .zero]) proposition) 2) 1)))
def choice (N : Int → Int) (l : Level) : Term := .pi (.sort l) (.pi (at' (.const (N 38) [l]) 0) (.var 1))
def quotientSound (N : Int → Int) (l : Level) : Term := underRelation l (.pi (.var 1) (.pi (.var 2) (.pi (relatedTerm 2 1 0)
  (.app (.app (.app (.const (N 34) [l]) (quotientTerm N 30 [l] 3)) (at' (quotientTerm N 31 [l] 3) 2)) (at' (quotientTerm N 31 [l] 3) 1)))))
def quotientMake (N : Int → Int) (l : Level) : Term := underRelation l (.pi (.var 1) (quotientTerm N 30 [l] 1))
def quotientLift (N : Int → Int) (l m : Level) : Term := underRelation l (.pi (.sort m) (.pi (.pi (.var 2) (.var 1))
  (.pi (.pi (.var 3) (.pi (.var 4) (.pi (relatedTerm 4 1 0) (.app (.app (at' (.const (N 34) [m]) 4) (at' (.var 3) 2)) (at' (.var 3) 1)))))
    (.pi (quotientTerm N 30 [l] 3) (.var 3)))))
def quotientInduction (N : Int → Int) (l : Level) : Term := underRelation l (.pi (.pi (quotientTerm N 30 [l] 0) proposition)
  (.pi (.pi (.var 2) (.app (.var 1) (at' (quotientTerm N 31 [l] 2) 0))) (.pi (quotientTerm N 30 [l] 2) (at' (.var 2) 0))))

variable {R : Setting} {N : Int → Int} {n : Nat} {s u : State} {L : List (Int × Term)} {Q : Int → State → Prop}

/-- The state `u` as a new start. -/
theorem Going.again (g : Going R N s u L) : Going R N u u L := ⟨g.name, .refl g.calm.1.inv, g.bag⟩

theorem Going.den {i l} (g : Going R N s u L) (d : Den s i l) : Den u i l := g.calm.1.grow.level _ _ d
theorem Going.lists {i l} (g : Going R N s u L) (d : Lists s i l) : Lists u i l := g.calm.1.grow.lists d
theorem Going.proposition (P : Comparing R) (g : Going R N s u L) : Holds u (u.scalar "propositionSort") proposition :=
  P.proposition g.calm.1.inv.good

theorem go_single {i l} (g : Going R N s u L) (d : Den u i l)
    (h : ∀ v, Going R N s v L → Lists v (v.scalar "result") [l] → Q 0 v) : Runs program n "single_level" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_single_level) rfl rfl ?_
    simp [f_single_level]
    exact single_step g.calm.1.inv d fun v w hv => h v (g.next w) hv

theorem go_term {k p ls} (g : Going R N s u L) (d : Lists u p ls)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", .const (N k) ls)]) → Q 0 v) : Runs program n "known_term" [k, p] u Q :=
  known_term_step g.name d fun v w hv => h v ((g.next w).add hv)

theorem go_place {k : Nat} (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", .var k)]) → Q 0 v) : Runs program n "variable" [k] u Q :=
  place_step g.name fun v w hv => h v ((g.next w).add hv)

theorem go_apply {i f} {k : Nat} (g : Going R N s u L) (hf : Holds u i f)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", at' f k)]) → Q 0 v) : Runs program n "apply_variable" [i, k] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_apply_variable) rfl rfl ?_
    simp [f_apply_variable]
    refine place_step g.name fun v w hv => ?_
    exact cell_step w.1.inv (.app (w.1.grow.holds hf) hv) fun x w' hx => h x ((g.next (w.trans w')).add hx)

theorem go_sort {i l} (g : Going R N s u L) (d : Den u i l)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", .sort l)]) → Q 0 v) : Runs program n "sort_of" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_sort_of) rfl rfl ?_
    simp [f_sort_of]
    exact go_node g (.sort d) h

theorem go_ready {k} (h : Q 0 s) : Runs program n "require_quotient" [k] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_require_quotient) rfl rfl ?_
    simp [f_require_quotient, binary, truth]
    intros
    exact h

theorem go_quotient {k p ls} {c : Nat} (small : c < 2 ^ 40) (g : Going R N s u L) (d : Lists u p ls)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", quotientTerm N k ls c)]) → Q 0 v) :
    Runs program n "quotient_term" [k, p, (c + 1 : Nat)] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_quotient_term) rfl rfl ?_
    simp only [f_quotient_term]
    simp [binary]
    refine go_ready ?_
    refine go_term g.again.bare d fun v g1 => ?_
    refine go_apply (k := c + 1) g1 (g1.bag 0 rfl) fun x g1 => ?_
    rw [show wrap (c : Int) = c from wrap_small (by omega) (by omega)]
    refine go_apply (k := c) g1 (g1.bag 1 rfl) fun y g1 => ?_
    exact h y ((g.next g1.calm).add (g1.bag 2 rfl))

theorem go_relation (P : Comparing R) (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", relationType)]) → Q 0 v) : Runs program n "relation_type" [] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_relation_type) rfl rfl ?_
    simp [f_relation_type]
    have old := g
    replace g := g.again.bare
    refine go_place (k := 1) g fun v0 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.proposition P) fun v1 g => ?_
    refine go_place (k := 0) g fun v2 g => ?_
    refine go_arrow g (g.bag 2 rfl) (g.bag 1 rfl) fun v3 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 3 rfl))

theorem go_under (P : Comparing R) {i j l b} (g : Going R N s u L) (d : Den u i l) (hb : Holds u j b)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", underRelation l b)]) → Q 0 v) : Runs program n "under_relation" [i, j] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_under_relation) rfl rfl ?_
    simp [f_under_relation]
    have old := g
    replace g := g.again.bare.add hb
    refine go_relation P g fun v0 g => ?_
    refine go_arrow g (g.bag 1 rfl) (g.bag 0 rfl) fun v1 g => ?_
    refine go_sort g (g.den d) fun v2 g => ?_
    refine go_arrow g (g.bag 3 rfl) (g.bag 2 rfl) fun v3 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 4 rfl))

theorem go_related {r a b : Nat} (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", relatedTerm r a b)]) → Q 0 v) : Runs program n "related" [r, a, b] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_related) rfl rfl ?_
    simp [f_related]
    have old := g
    replace g := g.again.bare
    refine go_place (k := r) g fun v0 g => ?_
    refine go_apply (k := a) g (g.bag 0 rfl) fun v1 g => ?_
    refine go_apply (k := b) g (g.bag 1 rfl) fun v2 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 2 rfl))

set_option maxHeartbeats 4000000 in
theorem go_extensionality (P : Comparing R) (g : Going R N s u L)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", extensionality N)]) → Q 0 v) : Runs program n "extensionality_type" [] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_extensionality_type) rfl rfl ?_
    simp [f_extensionality_type]
    have old := g
    replace g := g.again.bare
    refine go_require g fun v0 g => ?_
    refine go_require g fun v1 g => ?_
    refine go_single g g.name.one fun w g l => ?_
    refine go_term g l fun v0 g => ?_
    refine go_node g (.app (g.bag 2 rfl) (g.proposition P)) fun v1 g => ?_
    refine go_apply (k := 2) g (g.bag 3 rfl) fun v2 g => ?_
    refine go_apply (k := 1) g (g.bag 4 rfl) fun v3 g => ?_
    refine go_term g .nil fun v4 g => ?_
    refine go_apply (k := 1) g (g.bag 6 rfl) fun v5 g => ?_
    refine go_apply (k := 0) g (g.bag 7 rfl) fun v6 g => ?_
    refine go_arrow g (g.bag 8 rfl) (g.bag 5 rfl) fun v7 g => ?_
    refine go_arrow g (g.proposition P) (g.bag 9 rfl) fun v8 g => ?_
    refine go_arrow g (g.proposition P) (g.bag 10 rfl) fun v9 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 11 rfl))

set_option maxHeartbeats 4000000 in
theorem go_choice {i l} (g : Going R N s u L) (d : Den u i l)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", choice N l)]) → Q 0 v) : Runs program n "choice_type" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_choice_type) rfl rfl ?_
    simp [f_choice_type]
    have old := g
    replace g := g.again.bare
    refine go_require g fun v0 g => ?_
    refine go_place (k := 1) g fun v1 g => ?_
    refine go_single g (g.den d) fun w g l => ?_
    refine go_term g l fun v0 g => ?_
    refine go_apply (k := 0) g (g.bag 2 rfl) fun v1 g => ?_
    refine go_arrow g (g.bag 3 rfl) (g.bag 1 rfl) fun v2 g => ?_
    refine go_sort g (g.den d) fun v3 g => ?_
    refine go_arrow g (g.bag 5 rfl) (g.bag 4 rfl) fun v4 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 6 rfl))

set_option maxHeartbeats 4000000 in
theorem go_sound (P : Comparing R) {i l} (g : Going R N s u L) (d : Den u i l)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", quotientSound N l)]) → Q 0 v) : Runs program n "sound_type" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_sound_type) rfl rfl ?_
    simp [f_sound_type]
    have old := g
    replace g := g.again.bare
    refine go_require g fun v0 g => ?_
    refine go_single g (g.den d) fun w g l => ?_
    have w1 := g.calm
    replace d := g.den d
    replace g := g.again.bare
    refine go_quotient (c := 3) (by decide) g (g.lists l) fun v0 g => ?_
    refine go_apply (k := 2) g (g.bag 0 rfl) fun v1 g => ?_
    refine go_quotient (c := 3) (by decide) g (g.lists l) fun v2 g => ?_
    refine go_apply (k := 1) g (g.bag 2 rfl) fun v3 g => ?_
    refine go_quotient (c := 3) (by decide) g (g.lists l) fun v4 g => ?_
    refine go_term g (g.lists l) fun v5 g => ?_
    refine go_node g (.app (g.bag 5 rfl) (g.bag 4 rfl)) fun v6 g => ?_
    refine go_node g (.app (g.bag 6 rfl) (g.bag 1 rfl)) fun v7 g => ?_
    refine go_node g (.app (g.bag 7 rfl) (g.bag 3 rfl)) fun v8 g => ?_
    replace g := g.bare.add (g.bag 8 rfl)
    refine go_related (r := 2) (a := 1) (b := 0) g fun v0 g => ?_
    refine go_arrow g (g.bag 1 rfl) (g.bag 0 rfl) fun v1 g => ?_
    refine go_place (k := 2) g fun v2 g => ?_
    refine go_arrow g (g.bag 3 rfl) (g.bag 2 rfl) fun v3 g => ?_
    refine go_place (k := 1) g fun v4 g => ?_
    refine go_arrow g (g.bag 5 rfl) (g.bag 4 rfl) fun v5 g => ?_
    refine go_under P g (g.den d) (g.bag 6 rfl) fun v6 g => ?_
    exact h _ ((old.next (w1.trans g.calm)).add (g.bag 7 rfl))

set_option maxHeartbeats 4000000 in
theorem go_lift (P : Comparing R) {i j l m} (g : Going R N s u L) (d : Den u i l) (e : Den u j m)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", quotientLift N l m)]) → Q 0 v) : Runs program n "lift_type" [i, j] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_lift_type) rfl rfl ?_
    simp [f_lift_type]
    have old := g
    replace g := g.again.bare
    refine go_require g fun v0 g => ?_
    refine go_single g (g.den d) fun w g ls => ?_
    replace g := g.bare
    refine go_quotient (c := 3) (by decide) g ls fun v0 g => ?_
    refine go_place (k := 3) g fun v1 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 1 rfl) fun v2 g => ?_
    refine go_place (k := 3) g fun v3 g => ?_
    refine go_apply (k := 2) g (g.bag 3 rfl) fun v4 g => ?_
    refine go_place (k := 3) g fun v5 g => ?_
    refine go_apply (k := 1) g (g.bag 5 rfl) fun v6 g => ?_
    refine go_single g (g.den e) fun w' g ls => ?_
    refine go_term g ls fun v0 g => ?_
    refine go_apply (k := 4) g (g.bag 7 rfl) fun v1 g => ?_
    refine go_node g (.app (g.bag 8 rfl) (g.bag 4 rfl)) fun v2 g => ?_
    refine go_node g (.app (g.bag 9 rfl) (g.bag 6 rfl)) fun v3 g => ?_
    replace g := (g.bare.add (g.bag 2 rfl)).add (g.bag 10 rfl)
    refine go_related (r := 4) (a := 1) (b := 0) g fun v0 g => ?_
    refine go_arrow g (g.bag 2 rfl) (g.bag 1 rfl) fun v1 g => ?_
    refine go_place (k := 4) g fun v2 g => ?_
    refine go_arrow g (g.bag 4 rfl) (g.bag 3 rfl) fun v3 g => ?_
    refine go_place (k := 3) g fun v4 g => ?_
    refine go_arrow g (g.bag 6 rfl) (g.bag 5 rfl) fun v5 g => ?_
    refine go_arrow g (g.bag 7 rfl) (g.bag 0 rfl) fun v6 g => ?_
    replace g := g.bare.add (g.bag 8 rfl)
    refine go_place (k := 1) g fun v0 g => ?_
    refine go_place (k := 2) g fun v1 g => ?_
    refine go_arrow g (g.bag 2 rfl) (g.bag 1 rfl) fun v2 g => ?_
    refine go_arrow g (g.bag 3 rfl) (g.bag 0 rfl) fun v3 g => ?_
    refine go_sort g (g.den e) fun v4 g => ?_
    refine go_arrow g (g.bag 5 rfl) (g.bag 4 rfl) fun v5 g => ?_
    refine go_under P g (g.den d) (g.bag 6 rfl) fun v6 g => ?_
    exact h _ ((old.next g.calm).add (g.bag 7 rfl))

set_option maxHeartbeats 4000000 in
theorem go_induction (P : Comparing R) {i l} (g : Going R N s u L) (d : Den u i l)
    (h : ∀ v, Going R N s v (L ++ [(v.scalar "result", quotientInduction N l)]) → Q 0 v) : Runs program n "induction_type" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_induction_type) rfl rfl ?_
    simp [f_induction_type]
    have old := g
    replace g := g.again.bare
    refine go_single g (g.den d) fun w g l => ?_
    have w1 := g.calm
    replace d := g.den d
    replace g := g.again.bare
    refine go_place (k := 2) g fun v0 g => ?_
    refine go_apply (k := 0) g (g.bag 0 rfl) fun v1 g => ?_
    refine go_quotient (c := 2) (by decide) g (g.lists l) fun v2 g => ?_
    refine go_arrow g (g.bag 2 rfl) (g.bag 1 rfl) fun v3 g => ?_
    refine go_quotient (c := 2) (by decide) g (g.lists l) fun v4 g => ?_
    refine go_apply (k := 0) g (g.bag 4 rfl) fun v5 g => ?_
    refine go_place (k := 1) g fun v6 g => ?_
    refine go_node g (.app (g.bag 6 rfl) (g.bag 5 rfl)) fun v7 g => ?_
    refine go_place (k := 2) g fun v8 g => ?_
    refine go_arrow g (g.bag 8 rfl) (g.bag 7 rfl) fun v9 g => ?_
    refine go_arrow g (g.bag 9 rfl) (g.bag 3 rfl) fun v10 g => ?_
    replace g := g.bare.add (g.bag 10 rfl)
    refine go_quotient (c := 0) (by decide) g (g.lists l) fun v0 g => ?_
    refine go_arrow g (g.bag 1 rfl) (g.proposition P) fun v1 g => ?_
    refine go_arrow g (g.bag 2 rfl) (g.bag 0 rfl) fun v2 g => ?_
    refine go_under P g (g.den d) (g.bag 3 rfl) fun v3 g => ?_
    exact h _ ((old.next (w1.trans g.calm)).add (g.bag 4 rfl))

theorem go_level {k : Nat} (g : Going R N s u L) (h : ∀ v, Going R N s v L → Den v (v.scalar "result") (.param k) → Q 0 v) :
    Runs program n "make_level" [5, k, 0] u Q := by
  have w := g.calm.1.inv
  refine make_level_spec w.core.levels .param fun v a b c e => ?_
  have bt : Built u v (.param k) := ⟨a, b, c, e.means⟩
  have q := soft_built bt w.core w.tables
  have num := w.numbers
  have sc : ∀ x ∈ ["stackTop", "walkEpoch"], v.scalar x = u.scalar x := fun x hx => bt.outside.scalars x (by revert hx x; decide)
  have ec : cost v = cost u := by simp only [cost, sc "walkEpoch" (by decide), c]
  exact h v (g.next ⟨(Went.refl w).paid q ⟨by rw [c]; exact num.fuel, by rw [sc _ (by decide)]; exact num.epoch, by rw [ec]; exact num.cost,
    by rw [sc _ (by decide)]; exact num.stack⟩ (fun _ _ => by rw [bt.outside.arrays _ (by decide)]) (Int.le_of_eq ec), sc _ (by decide)⟩) e

theorem go_parameter {p us} (g : Going R N s u L) (nm : Names u p us)
    (h : ∀ k v, us = [k] → Going R N s v L → Den v (v.scalar "result") (.param k) → Q 0 v) :
    Runs program n "only_parameter" [p] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_only_parameter) rfl rfl ?_
    simp [f_only_parameter, binary, truth]
    intro z _ _ q
    obtain ⟨k, ks, rfl, _, f, r⟩ := nm.some z
    obtain rfl := r.none q
    intros
    rw [f]
    exact go_level g fun v => h k v rfl

/-- The type that the kernel requires for each axiom that it permits. -/
def axiomType (N : Int → Int) (us : List Nat) (known : Int) : Option Term :=
  match us with
  | [] => if known = 40 then some (extensionality N) else none
  | [k] => if known = 42 then some (choice N (.param k)) else if known = 43 then some (quotientSound N (.param k)) else none
  | _ => none

/-- The type that the kernel requires for each constant of the quotients. -/
def quotientType (N : Int → Int) (us : List Nat) (known : Int) : Option Term :=
  match us with
  | [k] => if known = 30 then some (underRelation (.param k) (.sort (.param k)))
    else if known = 31 then some (quotientMake N (.param k))
    else if known = 33 then some (quotientInduction N (.param k)) else none
  | [k, m] => if known = 32 ∧ k ≠ m then some (quotientLift N (.param k) (.param m)) else none
  | _ => none

/-- The real function `check_axiom`. It ends only for the three standard axioms with their exact types. -/
theorem check_axiom_step (P : Comparing R) {c t us} (w : Naming R N s) (ht : Holds s (s.array "constantType" c) t)
    (nm : Names s (s.array "constantLevels" c) us)
    (h : ∀ v, Calmly R s v → axiomType N us (s.array "nameKnown" c) = some t → Q 0 v) :
    Runs program n "check_axiom" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_axiom) rfl rfl ?_
    simp [f_check_axiom, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine ⟨fun e => ?_, fun a => ⟨fun e => ?_, fun b e => ?_⟩⟩
    · intro _ _ z
      obtain rfl := nm.none z
      refine go_extensionality P g fun v g => ?_
      exact go_type g ht (g.bag 0 rfl) fun q => h v g.calm (by simp [axiomType, e, q])
    · intros
      refine go_parameter g nm fun k v q g d => ?_
      refine go_choice g d fun v g => ?_
      exact go_type g ht (g.bag 0 rfl) fun r => h v g.calm (by simp [axiomType, e, q, r])
    · intros
      refine go_parameter g nm fun k v q g d => ?_
      refine go_ready (go_ready ?_)
      intros
      rw [g.calm.1.arrays _ (by decide)]
      refine go_parameter g (nm.grow g.calm.1.grow) fun k' v q' g d => ?_
      refine go_sound P g d fun v g => ?_
      exact go_type g ht (g.bag 0 rfl) fun r => h v g.calm (by simp [axiomType, e, q', r])

/-- The real function `check_quotient`. It ends only for the four standard constants with their exact types. -/
theorem check_quotient_step (P : Comparing R) {c t us} (w : Naming R N s) (ht : Holds s (s.array "constantType" c) t)
    (nm : Names s (s.array "constantLevels" c) us)
    (h : ∀ v, Calmly R s v → quotientType N us (s.array "nameKnown" c) = some t → Q 0 v) :
    Runs program n "check_quotient" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_quotient) rfl rfl ?_
    simp [f_check_quotient, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine ⟨fun e => ?_, fun a => ?_⟩
    · intro z
      obtain ⟨k, ks, rfl, pr, f, r⟩ := nm.some z
      intros
      refine go_parameter g r fun m v q g d => ?_
      subst q
      obtain ⟨_, _, same, pr', fm, _⟩ := r.some fun q => absurd (r.none q) (by simp)
      cases same
      have gr := g.calm.1.grow
      rw [gr.second pr, gr.first pr, gr.first pr', f, fm]
      intro _ _ _ _ _ _ no
      intros
      refine go_level g.again fun v1 g1 d1 => ?_
      refine go_lift P g1.again d1 (g1.den d) fun v2 g2 => ?_
      exact go_type g2 (g1.type (g.type ht)) (g2.bag 0 rfl) fun q => h v2 ((g.calm.trans g1.calm).trans g2.calm)
        (by simp [quotientType, e, q]; omega)
    · refine go_parameter g nm fun k v q g d => ?_
      subst q
      have ht := g.type ht
      have back := g.calm
      replace g := g.again.bare
      refine ⟨fun e => ?_, fun b => ⟨fun e => ?_, fun b' e => ?_⟩⟩
      · refine go_sort g d fun v1 g => ?_
        refine go_under P g (g.den d) (g.bag 0 rfl) fun v2 g => ?_
        exact go_type g ht (g.bag 1 rfl) fun q => h v2 (back.trans g.calm) (by simp [quotientType, e, q])
      · refine go_single g d fun v1 g ls => ?_
        refine go_quotient (c := 1) (by decide) g ls fun v2 g => ?_
        refine go_place (k := 1) g fun v3 g => ?_
        refine go_arrow g (g.bag 1 rfl) (g.bag 0 rfl) fun v4 g => ?_
        refine go_under P g (g.den d) (g.bag 2 rfl) fun v5 g => ?_
        exact go_type g ht (g.bag 3 rfl) fun q => h v5 (back.trans g.calm) (by simp [quotientType, e, q, quotientMake])
      · refine go_induction P g d fun v1 g => ?_
        exact go_type g ht (g.bag 0 rfl) fun q => h v1 (back.trans g.calm) (by simp [quotientType, e, q])

/-- The types that the kernel permits for a declaration of the kind `k`: 1 is an axiom and 5 is a quotient constant. -/
def primitiveType (N : Int → Int) (us : List Nat) (k known : Int) : Option Term :=
  if k = 1 then axiomType N us known else quotientType N us known

theorem check_primitive_step (P : Comparing R) {T : Typing R} (C : ∀ n, SortSpec T n)
    {c k : Int} {t us} (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = k) (kind : k = 1 ∨ k = 5)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t)
    (ct : Closes t) (rt : T.ready 1 t) :
    Runs program n "check_declaration" [] s fun _ z => Inv R z ∧ us.Nodup ∧ (∃ l, T.typed 1 t (.sort l)) ∧
      primitiveType N us k (s.array "nameKnown" c) = some t := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_declaration) rfl rfl ?_
    simp [f_check_declaration, binary, truth, en, ek]
    intros
    refine activate_levels_spec (us := us) (nm.moved rfl rfl (by simp)) (by simpa using fresh) fun u ar sc mk nd => ?_
    obtain ⟨w, df, ht⟩ := start u ⟨ar, fun x q => by
      simp at q; rw [sc]; simp [q], by simp [sc], by simp [sc], by simp [sc], by simpa using mk, nd⟩
    have nu : Names u (u.array "constantLevels" c) us := by
      rw [ar _ (by decide)]
      exact nm.moved (ar _ (by decide)) (ar _ (by decide)) (by rw [sc]; simp)
    have go : Runs program n "infer_sort" [u.array "constantType" c, 1] u fun _ x => (Calmly R u x ∧ ∃ l, T.typed 1 t (.sort l)) :=
      C n w.inv df ht ct rt fun x l a b _ tt => ⟨⟨a, b⟩, l, tt⟩
    refine ⟨fun q => by omega, fun _ => ⟨fun q => ?_, fun q => ⟨fun q' => ?_, fun q' => by omega⟩⟩⟩
    · intros
      refine go.mono fun _ x e => ?_
      refine check_axiom_step P (w.calm e.1) (by rw [e.1.1.arrays _ (by decide)]; exact e.1.1.grow.holds ht)
        (by rw [e.1.1.arrays _ (by decide)]; exact nu.grow e.1.1.grow) fun v a b => ?_
      intros
      refine ⟨a.1.inv, nd, e.2, ?_⟩
      rw [e.1.1.arrays _ (by decide), ar _ (by decide)] at b
      simpa [primitiveType, q] using b
    · intros
      refine go.mono fun _ x e => ?_
      refine check_quotient_step P (w.calm e.1) (by rw [e.1.1.arrays _ (by decide)]; exact e.1.1.grow.holds ht)
        (by rw [e.1.1.arrays _ (by decide)]; exact nu.grow e.1.1.grow) fun v a b => ?_
      intros
      refine ⟨a.1.inv, nd, e.2, ?_⟩
      rw [e.1.1.arrays _ (by decide), ar _ (by decide)] at b
      simpa [primitiveType, q] using b

open Lanoda.Full Lanoda.Full.Form in
/-- `check_declaration` and then `release`, for an axiom or a quotient constant. The type has a universe in the
theory, it is exactly the type that `primitiveType` gives, and the state is ready for the next declaration. -/
theorem primitive_turn {W : World} {us : List Nat} {nat : Nat} (A : Trusted W us R nat) {m : Nat} {c k : Int} {t : Term} {x : Expr}
    (hr : Rested s) (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = k) (kind : k = 1 ∨ k = 5)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t)
    (ct : Closes t) (st : Sees (fun _ => none) 0 t x) :
    Runs program n "check_declaration" [] s fun _ u => us.Nodup ∧ (∃ l, Judge W us [] (typed x (.sort l))) ∧
      primitiveType N us k (s.array "nameKnown" c) = some t ∧
      Runs program m "release" [] u fun _ r => Rested r ∧ ∀ i t, Holds s i t → Holds r i t := by
  intro r u run
  obtain ⟨i, nd, ⟨l, tt⟩, e⟩ := check_primitive_step A.maintains.comparing
    (T := typing A.sealedWorld A.injective A.unique A.conservative R A.meant)
    (fun n => (checker_correct A.sealedWorld A.lawful A.injective A.unique A.conservative R A.meant A.tidy A.maintains A.units
      A.records A.hidden A.computes A.singles A.quotients A.numbering A.calculates A.opened n).others.sort)
    en ek kind nm fresh start ct ⟨_, _, empty_standing, ⟨_, st⟩, fun q => absurd rfl q⟩ r u run
  refine ⟨nd, ⟨l, ?_⟩, e, turn_sound hr r u run i.core.levels⟩
  obtain ⟨x', S, a, b, j⟩ := (tt _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
  cases b
  rwa [a.unique st] at j

end Lanoda.Shell
