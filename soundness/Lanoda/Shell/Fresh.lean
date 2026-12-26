import Lanoda.Shell.Opening
/-! A reduction adds no new variables: the variables of the result are in the same scope as the variables of the term. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- A context that has only the variables below `L` gives a type to the term. -/
def Limited (W : World) (us : List Nat) (L : Nat) (t : Term) : Prop :=
  ∃ S G x T, Standing W us S G ∧ (∀ n, L ≤ n → S n = none) ∧ Sees S 0 t x ∧ Judge W us G (typed x T)

theorem Sees.top {S : Scope} {G : List Expr} {L : Nat} (ag : Agrees W us S G) (no : ∀ n, L ≤ n → S n = none) {k t e}
    (h : Sees S k t e) : t.top ≤ L := by
  induction h with
  | @free k n i t q =>
    have lt : n < L := by
      by_cases l : L ≤ n
      · rw [no n l] at q; cases q
      · omega
    have := (ag q).1
    simp only [Term.top]; omega
  | _ => simp only [Term.top] at *; omega

theorem Limited.top {L t} (h : Limited W us L t) : t.top ≤ L := by
  obtain ⟨S, G, x, T, st, no, v, _⟩ := h
  exact v.top st.1 no

/-- A reduction adds no variable. -/
theorem Limited.step {L t m} (h : Limited W us L t) (e : Equal W us t m) : Limited W us L m := by
  obtain ⟨S, G, x, T, st, no, v, k⟩ := h
  obtain ⟨y, w, f⟩ := e S G st x T v k
  exact ⟨S, G, y, T, st, no, w, (f T k).1⟩

theorem Limited.able {L t} (h : Limited W us L t) : Able W us t :=
  let ⟨S, G, x, T, st, _, v, k⟩ := h
  ⟨S, G, x, T, st, v, k⟩

/-- The variable `L` is new for the body of a function type, and the body has a type with that variable. -/
theorem Limited.open (sw : Sealed W) {L D b} (h : Limited W us L (.pi D b)) :
    Limited W us (L + 1) (b.fill [.free L D] 0) := by
  have tp := h.top
  simp only [Term.top] at tp
  obtain ⟨S, G, x, T, st, no, v, k⟩ := h
  cases v with
  | pi sD sb =>
    obtain ⟨l, m, hD, hb⟩ := pi_inv k
    exact ⟨_, _, _, _, st.push sw (by omega) sD hD, fun n q => by
      simp [Scope.push, show ¬n = L by omega, show ¬n < L by omega], sb.open (D := D) (by omega) rfl, hb⟩

theorem Limited.domain {L D b} (h : Limited W us L (.pi D b)) : Limited W us L D := by
  obtain ⟨S, G, x, T, st, no, v, k⟩ := h
  cases v with
  | pi sD sb =>
    obtain ⟨l, m, hD, _⟩ := pi_inv k
    exact ⟨S, G, _, _, st, no, sD, hD⟩

/-- The rules for the terms that have only the variables below a number. -/
structure Limits (R : Setting) (ok : Nat → Term → Prop) : Prop where
  top : ∀ {L t}, ok L t → t.top ≤ L
  step : ∀ {L t m}, ok L t → R t m → ok L m
  able : ∀ {L t}, ok L t → R.able t
  opened : ∀ {L D b}, ok L (.pi D b) → ok (L + 1) (b.fill [.free L D] 0)
  domain : ∀ {L D b}, ok L (.pi D b) → ok L D

theorem limits (sw : Sealed W) (R : Setting) (e : Meant W us R) : Limits R (Limited W us) where
  top := Limited.top
  step h r := h.step (by rw [← e.rel]; exact r)
  able h := by rw [e.able]; exact h.able
  opened := Limited.open sw
  domain := Limited.domain

/-- The kernel opens the binders `Is` of `t`. It can reduce the type before each binder. -/
inductive Unrolls (R : Setting) (L : Nat) (t : Term) : List Term → Term → Prop
  | nil : Unrolls R L t [] t
  | snoc {Is m D b} : Unrolls R L t Is m → m = .pi D b ∨ R m (.pi D b) →
      Unrolls R L t (Is ++ [D]) (b.fill [.free (L + Is.length) D] 0)

open Kernel in
/-- `expect_index` gives 0 only when the result is a function type that is equal to the term. -/
theorem expect_index_step {R : Setting} {ok} (K : Limits R ok) {n s i t L} {Q : Int → State → Prop}
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (w : Inv R s) (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (lt : ok L t)
    (no : ∀ u, Calmly R s u → Q 1 u)
    (yes : ∀ u D b, Calmly R s u → Holds u (u.scalar "result") (.pi D b) → t = .pi D b ∨ R t (.pi D b) →
      Closes (.pi D b) → ok L (.pi D b) → Q 0 u) :
    Runs program n "expect_index" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_index) rfl rfl ?_
    simp [f_expect_index, binary, truth]
    intros
    refine ⟨fun _ => ?_, fun e => ?_⟩
    · refine hf n w df hd cl (K.able lt) fun u m wu tu hm rm cm => ?_
      have cu : Calmly R s u := ⟨wu, tu⟩
      intros
      refine ⟨fun e => ?_, fun _ => no _ (cu.result _)⟩
      obtain ⟨D, b, rfl, _, _⟩ := hm.pi_parts e
      exact yes _ D b (cu.result _) (by simpa using ((Calmly.refl wu.inv).result (u.scalar "result")).1.grow.holds hm) (.inr rm) cm (K.step lt rm)
    · obtain ⟨D, b, rfl, _, _⟩ := hd.pi_parts e
      have cu := (Calmly.refl w).result i
      intros
      first
        | exact yes _ D b cu (by simpa using cu.1.grow.holds hd) (.inl rfl) cl lt
        | exact ⟨fun _ => yes _ D b cu (by simpa using cu.1.grow.holds hd) (.inl rfl) cl lt, fun q => absurd e q⟩

open Kernel in
/-- `instantiate` puts the last variable of the stack into a term. Earlier fuel pays for the walk. -/
theorem last_step {R : Setting} {n base z L Ts D u j b} {Q : Int → State → Prop}
    (o : Opened R base z L (Ts ++ [D]) u) (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hd : Holds u j b)
    (h : ∀ x, Opened R base z L (Ts ++ [D]) x → Grow u x → cost x ≤ cost u + 1 →
      Holds x (x.scalar "result") (b.fill [.free (L + Ts.length) D] 0) → Q 0 x) :
    Runs program n "instantiate" [j, u.scalar "stackTop" - 1, 1] u Q := by
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have pr := o.context.range
  have tp := o.top
  simp only [List.length_append, List.length_singleton] at pr tp
  have rd : Ready u (u.scalar "stackTop" - 1) false [.free (L + Ts.length) D] := by
    refine ⟨o.went.inv.core, o.went.inv.tables, by simp; omega, fun k hk => ?_, o.went.inv.stamps, by omega⟩
    obtain rfl : k = 0 := by simpa using hk
    have := o.context.entry Ts.length (by simp)
    simp only [List.getElem_concat_length] at this
    simp only [Bool.false_eq_true, ite_false, List.getElem_cons_zero]
    rwa [show u.scalar "stackTop" - 1 + ((0 : Nat) : Int) = base + (Ts.length : Int) by omega]
  exact instantiate_spec (n := n) (Q := Q) rd hd fun x sx => by
    have q4 := soft_substituted sx
    have x1 : x.scalar "stackTop" = u.scalar "stackTop" := sx.outside.scalars _ (by decide)
    have x2 : x.scalar "fuel" = u.scalar "fuel" := sx.outside.scalars _ (by decide)
    have x3 := sx.epoch
    have xs : x.array "stack" = u.array "stack" := sx.outside.arrays _ (by decide)
    have cx : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
    exact h x ⟨o.went.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs])
      (by omega), ⟨fun i hi => by rw [xs]; exact sx.grow.holds (o.context.entry i hi), o.context.range⟩,
      by rw [x1]; exact o.top⟩ sx.grow (by omega) sx.holds

/-- The state of the loop over the indices. `m` is the rest of the type `t`. -/
structure Indices (R : Setting) (ok : Nat → Term → Prop) (z s : State) (base : Int) (Ps : List Term) (t : Term) (f : Frame)
    (u : State) (Is : List Term) (m : Term) : Prop where
  index : f "index" = Is.length
  opened : Opened R base z 0 (Ps ++ Is) u
  paid : cost u ≤ cost s + Is.length
  few : (Ps ++ Is).length ≤ 65535
  body : Holds u (f "type") m
  closed : Closes m
  limited : ok (Ps ++ Is).length m
  unrolls : Unrolls R Ps.length t Is m

open Kernel in
def indexLoop : Stmt := match f_check_family_type.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _)))))))))) => l
  | _ => .skip

open Kernel in
/-- The loop opens the indices of the family. Each value that it adds to the stack is a new variable. -/
theorem family_index_loop {R : Setting} {ok} (K : Limits R ok) {n z s base Ps t f} (hf : ∀ m, TotalSpec R "reduce_full" [] m)
    (paid : cost s + 2 ^ 31 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (pb : z.scalar "parameterBase" = base)
    (l0 : Indices R ok z s base Ps t f s [] t) :
    Wp program n indexLoop f s fun r g u => r = .next ∧ (∀ x ∈ ["name", "base", "position"], g x = f x) ∧
      ∃ Is m, Indices R ok z s base Ps t g u Is m := by
  refine wp_loop (fun g u => (∀ x ∈ ["name", "base", "position"], g x = f x) ∧ ∃ Is m, Indices R ok z s base Ps t g u Is m)
    ⟨fun _ _ => rfl, [], t, l0⟩ ?_
  rintro k g u _ ⟨gn, Is, m, a⟩
  have few := a.few
  have pd := a.paid
  simp only [List.length_append] at few
  simp [binary, a.index]
  refine expect_index_step K hf a.opened.went.inv (dz.went a.opened.went) a.body a.closed a.limited
    (fun v cv => ⟨fun _ => ⟨by simpa using gn, Is, m, a.index, a.opened.later cv.1 (Int.le_refl _) cv.2,
      Int.le_trans cv.1.cost pd, a.few, cv.1.grow.holds a.body, a.closed, a.limited, a.unrolls⟩, fun q => absurd q (by decide)⟩)
    fun v D b cv hv e cD lD => ⟨fun q => absurd q (by decide), fun _ => ?_⟩
  have ov := a.opened.later cv.1 (Int.le_refl _) cv.2
  have vc := cv.1.cost
  have lv := hv.live
  cases hv with
  | pi _ _ dD db =>
    intros
    refine push_local_step ov (by rw [ov.went.scalars _ (by decide), pb]) dD fun y oy gy cy fy => ?_
    have yn := oy.went.inv.numbers.stack
    intros
    rw [wrap_small (by omega) (by omega)]
    refine last_step oy (by omega) zn (by rw [gy.right lv]; exact gy.holds db) fun x ox gx cx hx => ?_
    simp only [List.length_append, List.length_singleton] at fy
    have nw := K.opened lD
    refine ⟨by simpa using gn, Is ++ [D], _, by simp [wrap_small (show -(2 : Int) ^ 63 ≤ (Is.length : Int) + 1 by omega) (by omega)],
      by simpa using ox, by simp; omega, by simp; omega, by simpa using hx, ?_, by simpa [Nat.add_assoc] using nw, ?_⟩
    · have := cD
      simp only [Closes, Term.bound] at this
      exact Nat.le_zero.1 (fill_bound (by simp [Term.bound]) b 0 (by simp; omega))
    · have := a.unrolls.snoc e
      simpa using this

/-- After the loop over the parameters, the rest of the type has only the variables of the parameters. -/
theorem Limits.opens {R : Setting} {ok} (K : Limits R ok) {t Ps P} (o : Opens 0 t Ps P) (h : ok 0 t) : ok Ps.length P := by
  induction o with
  | nil => exact h
  | snoc _ _ _ ih => simpa using K.opened ih

end Lanoda.Shell
