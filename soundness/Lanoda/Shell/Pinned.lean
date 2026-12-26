import Lanoda.Shell.Primitive
/-! `pin_inductive`: the inductive types that the kernel knows by name have exactly their standard form. -/
namespace Lanoda.Shell
open Kernel

variable {R : Setting} {N : Int → Int} {n : Nat} {s u : State} {L : List (Int × Term)} {Q : Int → State → Prop}

/-- The constructor `i` of the family `f`. -/
def constructor (s : State) (f i : Int) : Int := s.array "constructorList" (wrap (s.array "inductiveConstructorStart" f + i))

theorem Going.arrays (g : Going R N s u L) {a} (h : a ∈ fixedNames) : u.array a = s.array a := g.calm.1.arrays a h

theorem Going.set (g : Going R N s u L) (j : Int) : Going R N s { u with scalar := set u.scalar "result" j } L :=
  g.next ((Calmly.refl g.calm.1.inv).result j)

theorem go_constructor {f i k : Int} (g : Going R N s u L)
    (h : s.array "nameKnown" (constructor s f i) = k →
      Going R N s { u with scalar := set u.scalar "result" (constructor s f i) } L →
      Q 0 { u with scalar := set u.scalar "result" (constructor s f i) }) :
    Runs program n "constructor_at" [f, i, k] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_constructor_at) rfl rfl ?_
    simp [f_constructor_at, binary, truth]
    intros
    rename_i e
    rw [g.arrays (a := "constructorList") (by decide), g.arrays (a := "inductiveConstructorStart") (by decide)] at e ⊢
    rw [g.arrays (a := "nameKnown") (by decide)] at e
    exact h e (g.set _)

/-- After `expect_type`, the type of the constant `c` is the term `m`. -/
theorem go_expect {c i m} (g : Going R N s u L) (hm : Holds u i m)
    (h : Going R N s u (L ++ [(s.array "constantType" c, m)]) → Q 0 u) : Runs program n "expect_type" [c, i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_type) rfl rfl ?_
    simp [f_expect_type, binary, truth]
    intro _ _ e
    rw [g.arrays (by decide)] at e
    exact h (g.add (by rw [e]; exact hm))

/-- The standard form of a known family `f`: its type, and the known number and the type of each constructor. -/
def standard (N : Int → Int) (f : Int) (us : List Nat) (known : Int) : Option (Term × List (Int × Term)) :=
  match us with
  | [] =>
    if known = 1 then some (.sort (.succ .zero), [(2, self f), (3, .pi (self f) (self f))])
    else if known = 20 then some (.sort (.succ .zero), [(22, self f), (21, self f)])
    else if known = 36 then some (.pi proposition (.pi proposition proposition),
      [(37, .pi proposition (.pi proposition (.pi (.pi (.var 1) (.var 1)) (.pi (.pi (.var 1) (.var 3))
        (at' (at' (.const (N 36) []) 3) 2)))))])
    else if known = 51 then some (.pi (naturals N) (.pi (naturals N) proposition),
      [(52, .pi (naturals N) (at' (at' (self f) 0) 0)),
       (53, .pi (naturals N) (.pi (naturals N) (.pi (at' (at' (self f) 1) 0) (.app (at' (self f) 2) (successor N (.var 1))))))])
    else none
  | [k] =>
    if known = 34 then some (.pi (.sort (.param k)) relationType,
      [(35, .pi (.sort (.param k)) (.pi (.var 0) (at' (at' (at' (.const (N 34) [.param k]) 1) 0) 0)))])
    else if known = 38 then some (.pi (.sort (.param k)) proposition,
      [(39, .pi (.sort (.param k)) (.pi (.var 0) (at' (.const (N 38) [.param k]) 1)))])
    else none
  | _ => none

/-- The family `f` of the state has the form `p`. -/
structure Formed (s u : State) (f : Int) (p : Term × List (Int × Term)) : Prop where
  type : Holds u (s.array "constantType" f) p.1
  count : s.array "inductiveConstructorCount" f = p.2.length
  each : ∀ (i : Nat) k m, p.2[i]? = some (k, m) → s.array "nameKnown" (constructor s f i) = k ∧
    Holds u (s.array "constantType" (constructor s f i)) m

theorem formed_one {f t k m} (a : Holds u (s.array "constantType" f) t) (b : s.array "inductiveConstructorCount" f = 1)
    (c : s.array "nameKnown" (constructor s f 0) = k) (e : Holds u (s.array "constantType" (constructor s f 0)) m) :
    Formed s u f (t, [(k, m)]) := ⟨a, b, fun i _ _ h => by
  match i, h with
  | 0, h => cases h; exact ⟨c, e⟩⟩

theorem formed_two {f t k m k' m'} (a : Holds u (s.array "constantType" f) t) (b : s.array "inductiveConstructorCount" f = 2)
    (c : s.array "nameKnown" (constructor s f 0) = k) (e : Holds u (s.array "constantType" (constructor s f 0)) m)
    (c' : s.array "nameKnown" (constructor s f 1) = k') (e' : Holds u (s.array "constantType" (constructor s f 1)) m') :
    Formed s u f (t, [(k, m), (k', m')]) := ⟨a, b, fun i _ _ h => by
  match i, h with
  | 0, h => cases h; exact ⟨c, e⟩
  | 1, h => cases h; exact ⟨c', e'⟩⟩

set_option maxHeartbeats 4000000 in
theorem go_plain (w : Naming R N s) {f a b : Int}
    (h : ∀ v, Going R N s v [] → s.array "constantLevels" f = 0 →
      Formed s v f (.sort (.succ .zero), [(a, self f), (b, if b = 3 then .pi (self f) (self f) else self f)]) → Q 0 v) :
    Runs program n "pin_plain_data" [f, a, b] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_plain_data) rfl rfl ?_
    simp [f_pin_plain_data, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine go_sort g g.name.one fun v1 g => ?_
    refine go_expect g (g.bag 0 rfl) fun g => ?_
    intros
    refine go_node g (.const .nil) fun v4 g => ?_
    refine go_constructor (k := a) (i := 0) g fun e0 g => ?_
    refine go_expect g (g.bag 2 rfl) fun g => ?_
    refine go_constructor (k := b) (i := 1) g fun e1 g => ?_
    refine ⟨fun z => ?_, fun z => ?_⟩
    · refine go_arrow g (g.bag 2 rfl) (g.bag 2 rfl) fun v g => ?_
      refine go_expect g (g.bag 4 rfl) fun g => ?_
      exact h _ g.bare (by assumption) (formed_two (g.bag 1 rfl) (by assumption) e0 (g.bag 3 rfl) e1 (by rw [if_pos z]; exact g.bag 5 rfl))
    · refine go_expect g (g.bag 2 rfl) fun g => ?_
      exact h _ g.bare (by assumption) (formed_two (g.bag 1 rfl) (by assumption) e0 (g.bag 3 rfl) e1 (by rw [if_neg z]; exact g.bag 4 rfl))

/-- Steps that keep the arrays of the declarations also keep the form. -/
theorem Formed.back {s t u f p} (w : Calmly R s t) (h : Formed t u f p) : Formed s u f p := by
  obtain ⟨a, b, c⟩ := h
  simp only [constructor, w.1.arrays "constantType" (by decide), w.1.arrays "inductiveConstructorCount" (by decide),
    w.1.arrays "constructorList" (by decide), w.1.arrays "inductiveConstructorStart" (by decide),
    w.1.arrays "nameKnown" (by decide)] at a b c
  exact ⟨a, b, c⟩

set_option maxHeartbeats 4000000 in
theorem go_equality (P : Comparing R) (w : Naming R N s) {f : Int} {us} (nm : Names s (s.array "constantLevels" f) us)
    (h : ∀ v p, Going R N s v [] → standard N f us 34 = some p → Formed s v f p → Q 0 v) :
    Runs program n "pin_equality" [f] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_equality) rfl rfl ?_
    simp [f_pin_equality, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine go_parameter g nm fun k v0 q g d => ?_
    subst q
    have back := g.calm
    replace g := g.again
    intros
    refine go_sort g d fun v8 g => ?_
    refine go_relation P g fun v9 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 1 rfl) fun v10 g => ?_
    refine go_expect g (g.bag 2 rfl) fun g => ?_
    refine go_single g (g.den d) fun x g l => ?_
    refine go_term g l fun v12 g => ?_
    refine go_apply (k := 1) g (g.bag 4 rfl) fun v13 g => ?_
    refine go_apply (k := 0) g (g.bag 5 rfl) fun v14 g => ?_
    refine go_apply (k := 0) g (g.bag 6 rfl) fun v15 g => ?_
    refine go_place (k := 0) g fun v16 g => ?_
    refine go_arrow g (g.bag 8 rfl) (g.bag 7 rfl) fun v17 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 9 rfl) fun v18 g => ?_
    refine go_constructor (k := 35) (i := 0) g fun e0 g => ?_
    refine go_expect g (g.bag 10 rfl) fun g => ?_
    exact h _ _ ⟨w, back.trans g.calm, fun _ _ _ e => by simp at e⟩ rfl (.back back (formed_one (g.bag 3 rfl) (by assumption) e0 (g.bag 11 rfl)))

set_option maxHeartbeats 4000000 in
theorem go_nonempty (P : Comparing R) (w : Naming R N s) {f : Int} {us} (nm : Names s (s.array "constantLevels" f) us)
    (h : ∀ v p, Going R N s v [] → standard N f us 38 = some p → Formed s v f p → Q 0 v) :
    Runs program n "pin_nonempty" [f] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_nonempty) rfl rfl ?_
    simp [f_pin_nonempty, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine go_parameter g nm fun k v0 q g d => ?_
    subst q
    have back := g.calm
    replace g := g.again
    intros
    refine go_sort g d fun v21 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.proposition P) fun v22 g => ?_
    refine go_expect g (g.bag 1 rfl) fun g => ?_
    refine go_single g (g.den d) fun x g l => ?_
    refine go_term g l fun v24 g => ?_
    refine go_apply (k := 1) g (g.bag 3 rfl) fun v25 g => ?_
    refine go_place (k := 0) g fun v26 g => ?_
    refine go_arrow g (g.bag 5 rfl) (g.bag 4 rfl) fun v27 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 6 rfl) fun v28 g => ?_
    refine go_constructor (k := 39) (i := 0) g fun e0 g => ?_
    refine go_expect g (g.bag 7 rfl) fun g => ?_
    exact h _ _ ⟨w, back.trans g.calm, fun _ _ _ e => by simp at e⟩ rfl (.back back (formed_one (g.bag 2 rfl) (by assumption) e0 (g.bag 8 rfl)))

set_option maxHeartbeats 4000000 in
theorem go_order (P : Comparing R) (w : Naming R N s) {f : Int} {us} (nm : Names s (s.array "constantLevels" f) us)
    (h : ∀ v p, Going R N s v [] → standard N f us 51 = some p → Formed s v f p → Q 0 v) :
    Runs program n "pin_order" [f] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_order) rfl rfl ?_
    simp [f_pin_order, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    refine go_require g fun v31 g => ?_
    intros
    have z : s.array "constantLevels" f = 0 := by rw [← g.arrays (by decide)]; assumption
    have cnt : s.array "inductiveConstructorCount" f = 2 := by rw [← g.arrays (by decide)]; assumption
    obtain rfl := nm.none z
    refine go_arrow g (g.bag 0 rfl) (g.proposition P) fun v32 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 1 rfl) fun v33 g => ?_
    refine go_expect g (g.bag 2 rfl) fun g => ?_
    refine go_node g (.const .nil) fun v35 g => ?_
    refine go_apply (k := 0) g (g.bag 4 rfl) fun v36 g => ?_
    refine go_apply (k := 0) g (g.bag 5 rfl) fun v37 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 6 rfl) fun v38 g => ?_
    refine go_constructor (k := 52) (i := 0) g fun e0 g => ?_
    refine go_expect g (g.bag 7 rfl) fun g => ?_
    replace g := (((g.bare.add (g.bag 0 rfl)).add (g.bag 3 rfl)).add (g.bag 4 rfl)).add (g.bag 8 rfl)
    refine go_apply (k := 1) g (g.bag 2 rfl) fun v42 g => ?_
    refine go_apply (k := 0) g (g.bag 4 rfl) fun v43 g => ?_
    refine go_place (k := 1) g fun v44 g => ?_
    refine go_successor g (g.bag 6 rfl) fun v45 g => ?_
    refine go_apply (k := 2) g (g.bag 2 rfl) fun v46 g => ?_
    refine go_node g (.app (g.bag 8 rfl) (g.bag 7 rfl)) fun v47 g => ?_
    refine go_arrow g (g.bag 5 rfl) (g.bag 9 rfl) fun v48 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 10 rfl) fun v49 g => ?_
    refine go_arrow g (g.bag 0 rfl) (g.bag 11 rfl) fun v50 g => ?_
    refine go_constructor (k := 53) (i := 1) g fun e1 g => ?_
    refine go_expect g (g.bag 12 rfl) fun g => ?_
    exact h _ _ g.bare rfl (formed_two (g.bag 1 rfl) cnt e0 (g.bag 3 rfl) e1 (g.bag 13 rfl))

set_option maxHeartbeats 4000000 in
theorem go_equivalence (P : Comparing R) (w : Naming R N s) {f : Int} {us} (nm : Names s (s.array "constantLevels" f) us)
    (h : ∀ v p, Going R N s v [] → standard N f us 36 = some p → Formed s v f p → Q 0 v) :
    Runs program n "pin_equivalence" [f] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_equivalence) rfl rfl ?_
    simp [f_pin_equivalence, binary, truth]
    have g : Going R N s s [] := ⟨w, .refl w.inv, fun _ _ _ e => by simp at e⟩
    intros
    have z := ‹s.array "constantLevels" f = 0›
    obtain rfl := nm.none z
    refine go_arrow g (g.proposition P) (g.proposition P) fun v53 g => ?_
    refine go_arrow g (g.proposition P) (g.bag 0 rfl) fun v54 g => ?_
    refine go_expect g (g.bag 1 rfl) fun g => ?_
    refine go_term g .nil fun v56 g => ?_
    refine go_apply (k := 3) g (g.bag 3 rfl) fun v57 g => ?_
    refine go_apply (k := 2) g (g.bag 4 rfl) fun v58 g => ?_
    refine go_place (k := 1) g fun v59 g => ?_
    refine go_arrow g (g.bag 6 rfl) (g.bag 6 rfl) fun v60 g => ?_
    refine go_place (k := 3) g fun v61 g => ?_
    refine go_arrow g (g.bag 6 rfl) (g.bag 8 rfl) fun v62 g => ?_
    refine go_arrow g (g.bag 9 rfl) (g.bag 5 rfl) fun v63 g => ?_
    refine go_arrow g (g.bag 7 rfl) (g.bag 10 rfl) fun v64 g => ?_
    refine go_arrow g (g.proposition P) (g.bag 11 rfl) fun v65 g => ?_
    refine go_arrow g (g.proposition P) (g.bag 12 rfl) fun v66 g => ?_
    refine go_constructor (k := 37) (i := 0) g fun e0 g => ?_
    refine go_expect g (g.bag 13 rfl) fun g => ?_
    exact h _ _ g.bare rfl (formed_one (g.bag 2 rfl) (by assumption) e0 (g.bag 14 rfl))

/-- The real function `pin_inductive`. A family with a known name has exactly the standard form. -/
theorem pin_inductive_step (P : Comparing R) (w : Naming R N s) {f : Int} {us} (nm : Names s (s.array "constantLevels" f) us)
    (h : ∀ v, Calmly R s v → (s.array "nameKnown" f ∈ [1, 20, 34, 36, 38, 51] →
      ∃ p, standard N f us (s.array "nameKnown" f) = some p ∧ Formed s v f p) → Q 0 v) :
    Runs program n "pin_inductive" [f] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_inductive) rfl rfl ?_
    simp [f_pin_inductive, binary, truth]
    intros
    refine ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b => ⟨fun c => ?_, fun c => ⟨fun d => ?_, fun d => ⟨fun e => ?_, fun e => ⟨fun k => ?_, fun k => ?_⟩⟩⟩⟩⟩⟩
    · refine go_plain w fun v g z m => h v g.calm fun _ => ?_
      obtain rfl := nm.none z
      exact ⟨_, by simp [standard, a]; rfl, by simpa using m⟩
    · refine go_plain w fun v g z m => h v g.calm fun _ => ?_
      obtain rfl := nm.none z
      exact ⟨_, by simp [standard, b]; rfl, by simpa using m⟩
    · exact go_equality P w nm fun v p g q m => h v g.calm fun _ => ⟨p, c ▸ q, m⟩
    · exact go_equivalence P w nm fun v p g q m => h v g.calm fun _ => ⟨p, d ▸ q, m⟩
    · exact go_nonempty P w nm fun v p g q m => h v g.calm fun _ => ⟨p, e ▸ q, m⟩
    · exact go_order P w nm fun v p g q m => h v g.calm fun _ => ⟨p, k ▸ q, m⟩
    · exact h s (.refl w.inv) fun q => by simp [a, b, c, d, e, k] at q

end Lanoda.Shell
