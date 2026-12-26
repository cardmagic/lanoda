import Lanoda.Shell.Decide
/-! `unit_equal`: two terms of a structure with no fields are equal. -/
namespace Lanoda.Shell
open Kernel

/-- The family `c` has one constructor, no indices, and no recursion, and the constructor has no
fields. -/
def Alone (s : State) (c : Int) : Prop := s.array "constantKind" c = 6 ∧
  s.array "inductiveConstructorCount" c = 1 ∧ s.array "inductiveIndices" c = 0 ∧
  s.array "inductiveRecursive" c = 0 ∧
  s.array "constructorFields" (s.array "constructorList" (s.array "inductiveConstructorStart" c)) = 0

/-- Two terms are equal when their types are equal, and the type is a structure with no fields. -/
def UnitRule {R : Setting} (T : Typing R) : Prop := ∀ {s : State} {h k p q c ls vs}, R.good s →
  Alone s c → p = applied (.const c ls) vs → T.both h k → T.typed 0 h p → T.typed 0 k q →
  T.same p q → T.same h k

/-- The real function `unit_equal`, when the functions that it calls are correct. -/
theorem unit_equal_step {R : Setting} {T : Typing R} (pr : ProofRule T) (U : UnitRule T) {n}
    (hi : ∀ m < n, InferSpec T m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (he : ∀ m < n, EqualSpec T m) : TrySpec T "unit_equal" n := by
  intro s i j t m Q w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_unit_equal) rfl rfl ?_
    obtain ⟨ct, cm, bt⟩ := ft
    simp [f_unit_equal, binary, truth]
    refine hi n (by omega) w df ht ct (pr.left bt) fun u A wu tu hu ru cu => ?_
    refine hf n (by omega) wu.inv (df.went wu) hu cu (T.able (T.readyType (pr.left bt) ru)) fun x B wx tx hx rx cx => ?_
    rw [tu] at wx tx
    have wsx := wu.trans wx (Int.le_refl _)
    have tB := T.conv ru rx
    refine head_of_spec wsx.inv.core hx fun p a vs da na ea => ?_
    have wy := wsx.trans (wsx.inv.result (base := s.scalar "stackTop") p) (Int.le_refl _)
    have hy := (wsx.inv.result (base := s.scalar "stackTop") p).grow.holds hx
    have ty : ({ x with scalar := set x.scalar "result" p } : State).scalar "stackTop" =
        s.scalar "stackTop" := by simpa using tx
    have e0 : ({ x with scalar := set x.scalar "result" p } : State).scalar "result" = p := by simp
    simp only [set_same]
    have ya : ({ x with scalar := set x.scalar "result" p } : State).array = x.array := rfl
    generalize ({ x with scalar := set x.scalar "result" p } : State) = y at *
    rw [← ya]
    have no := h 1 y wy ty (by omega)
    have go : tagOf y p = 3 → Runs program n "structure_like" [y.array "nodeLeft" p] y fun r v =>
        (r = 0 → (v.array "constructorFields" (v.array "constructorList"
            (v.array "inductiveConstructorStart" (y.array "nodeLeft" p))) = 0 →
          Runs program n "infer" [j, 0] v fun _ v =>
            Runs program n "equal" [x.scalar "result", v.scalar "result"] v fun r v =>
              (r = 0 → Q 0 v) ∧ (¬r = 0 → Q 1 v)) ∧ Q 1 v) ∧ (¬r = 0 → Q 1 v) := by
      intro z3
      obtain ⟨ls, rfl, _⟩ := da.const_of z3
      refine structure_like_spec fun r k => ⟨fun z => ⟨fun z' => ?_, no⟩, fun _ => no⟩
      obtain ⟨k1, k2, k3, k4⟩ := k z
      refine hi n (by omega) wy.inv (df.went wy) (wy.grow.holds hm) cm (pr.right bt)
        fun v C wv tv hv rv cv => ?_
      rw [ty] at wv tv
      have wsv := wy.trans wv (Int.le_refl _)
      refine he n (by omega) wsv.inv (df.went wsv) (wv.grow.holds hy) hv cx cv (pr.type bt tB rv)
        fun r o wo to e => ?_
      rw [tv] at wo to
      have wso := wsv.trans wo (Int.le_refl _)
      exact ⟨fun z => h 0 o wso to fun _ => U wy.inv.good ⟨k1, k2, k3, k4, z'⟩ ea.symm bt tB rv (e z),
        fun _ => h 1 o wso to (by omega)⟩
    intros
    refine ⟨fun z => ?_, fun _ => no⟩
    intros
    refine (go z).mono fun r v e => ⟨fun z => ?_, e.2⟩
    intros
    exact ⟨(e.1 z).1, fun _ => (e.1 z).2⟩

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- The function at the start of an application. -/
def headOf : Expr → Expr
  | .app f _ => headOf f
  | e => e

theorem Sees.head_const {S : Scope} {c ls} : ∀ {vs : List Term} {X}, Sees S 0 (applied (.const c ls) vs) X →
    ∃ a : Nat, c = a ∧ headOf X = .const a ls
  | [], _, h => by cases h; exact ⟨_, rfl, rfl⟩
  | _ :: vs, _, h => by
    cases h with
    | app a _ => exact a.head_const (vs := vs)

/-- The theory has the unit rule for each structure with no fields that the state contains. A theory
can get this from one closed equation for each structure: the two functions that take the parameters
and two terms of the structure, and give back the first one or the second one, are equal. -/
def HasUnits (W : World) (us : List Nat) (R : Setting) : Prop := ∀ {s : State} {c : Nat} {G X x y ls},
  Lanoda.Full.Sound W us G → R.good s → Alone s c → headOf X = .const c ls → Judge W us G (typed x X) → Judge W us G (typed y X) →
  Judge W us G (same x y X)

/-- One closed equation gives the unit rule for a closed type `I`. -/
theorem unit_of_equation (sw : Sealed W) {I x y : Expr} {G l} (cl : Shut I)
    (tI : ∀ {G}, Judge W us G (typed I (.sort l)))
    (r : Judge W us G (same (.lam I (.lam I (.bvar 1))) (.lam I (.lam I (.bvar 0))) (.pi I (.pi I I))))
    (hx : Judge W us G (typed x I)) (hy : Judge W us G (typed y I)) : Judge W us G (same x y I) := by
  have cs : ∀ (v : Expr) (k : Nat), I.subst v k = I := cl.subst
  have v0 : ∀ {G}, Judge W us (I :: G) (typed (.bvar 0) I) := by
    intro G; have := @Judge.bvar W us (I :: G) 0 I rfl; rwa [cl] at this
  have v1 : ∀ {G}, Judge W us (I :: I :: G) (typed (.bvar 1) I) := by
    intro G; have := @Judge.bvar W us (I :: I :: G) 1 I rfl; rwa [cl] at this
  have x1 : Judge W us (I :: G) (typed (x.lift 1 0) I) := by
    have := hx.weaken sw (D := [I]) .zero
    simpa [Form.lift, cl 1 0] using this
  have a0 := Judge.sameApp r (.refl hx)
  have a1 := Judge.beta (.lam tI v1) hx
  have a2 := Judge.beta (.lam tI v0) hx
  simp [Expr.subst, cs] at a0 a1 a2
  have b0 := Judge.sameApp a0 (.refl hy)
  have b1 := Judge.sameApp a1 (.refl hy)
  have b2 := Judge.sameApp a2 (.refl hy)
  have c1 := Judge.beta x1 hy
  have c2 := Judge.beta (v0 (G := G)) hy
  simp [Expr.subst, cs] at b0 b1 b2 c1 c2
  rw [Expr.subst_cancel x y 0 0 0 (by omega) (by omega), Expr.lift_zero] at c1
  rw [Expr.lift_zero] at c2
  exact .trans (.symm (.trans b1 c1)) (.trans b0 (.trans b2 c2))

theorem typing_units (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) (u : HasUnits W us R) :
    UnitRule (typing sw inj uniq cons R e) := by
  rintro s h k p q c ls vs g al rfl ⟨S, G, ag, th, tk⟩ hp kq same
  have gp := hp S G ag (th.imp fun _ h => h.choose_spec.1) fun _ => th
  have gq := kq S G ag (tk.imp fun _ h => h.choose_spec.1) fun _ => tk
  obtain ⟨x, X, sx, sX, jx⟩ := gp.has
  obtain ⟨y, Y, sy, sY, jy⟩ := gq.has
  obtain ⟨l, X', _, a, b, r⟩ := gp.type
  obtain ⟨l', Y', _, a', b', r'⟩ := gq.type
  cases b
  obtain rfl := a.unique sX
  obtain rfl := a'.unique sY
  obtain ⟨c, rfl, hc⟩ := sX.head_const
  have xy := (Alike.at sw cons same S G ag _ _ _ sX sY r ⟨_, r'⟩).1
  exact ag.alike sw lw sx sy (u ag.2.1 g al hc jx (.conv jy (.symm xy)))

end Lanoda.Shell
