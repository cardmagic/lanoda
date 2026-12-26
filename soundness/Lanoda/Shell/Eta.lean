import Lanoda.Shell.Pairs
/-! `eta_equal`, when the functions that it calls are correct. -/
namespace Lanoda.Shell
open Kernel

/-- `make_node` as a step of the kernel. -/
theorem node_step {R : Setting} {n s j l r m} {Q : Int → State → Prop} (w : Inv R s)
    (cell : Cell s j l r m)
    (h : ∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → Q 0 u) :
    Runs program n "make_node" [j, l, r] s Q := by
  refine make_node_spec w.core w.tables cell fun y my => ?_
  have q := soft_made my
  have num := w.numbers
  have y1 : y.scalar "stackTop" = s.scalar "stackTop" := my.outside.scalars _ (by decide)
  have y2 : y.scalar "walkEpoch" = s.scalar "walkEpoch" := my.outside.scalars _ (by decide)
  have y3 : y.scalar "fuel" = s.scalar "fuel" := my.outside.scalars _ (by decide)
  have ys : y.array "stack" = s.array "stack" := my.outside.arrays _ (by decide)
  have cy : cost y = cost s := by simp only [cost, y2, y3]
  exact h y ((Went.refl w).paid q ⟨by rw [y3]; exact num.fuel, by rw [y2]; exact num.epoch,
    by rw [cy]; exact num.cost, by rw [y1]; exact num.stack⟩ (fun j _ => by rw [ys])
    (Int.le_of_eq cy)) y1 my.holds

/-- The function `m` with one more lambda around it. -/
def expanded (D m : Term) : Term := .lam D (.app m (.var 0))

/-- The rules for `equal` that `eta_equal` needs. -/
structure Expands {R : Setting} (T : Typing R) : Prop where
  both : ∀ {t m D b}, T.both t m → T.typed 0 m (.pi D b) → T.both t (expanded D m)
  same : ∀ {t m D b}, T.both t m → T.typed 0 m (.pi D b) → T.same t (expanded D m) → T.same t m

/-- The real function `eta_equal`, when the functions that it calls are correct. -/
theorem eta_equal_step {R : Setting} {T : Typing R} (pr : ProofRule T) (E : Expands T)
    {n s i j t m} {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (he : ∀ m < n, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (ht : Holds s i t) (hm : Holds s j m) (ft : Fit T t m)
    (h : ∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → T.same t m) → Q r u) :
    Runs program n "eta_equal" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_eta_equal) rfl rfl ?_
    obtain ⟨ct, cm, bt⟩ := ft
    have no := h 1 s (.refl w) rfl (by omega)
    have go : Runs program n "infer" [j, 0] s fun _ u =>
        Runs program n "reduce_full" [u.scalar "result"] u fun _ x =>
          (tagOf x (x.scalar "result") ≠ 6 → Q 1 x) ∧
          (tagOf x (x.scalar "result") = 6 →
            Runs program n "make_node" [1, 0, 0] x fun _ y =>
              Runs program n "make_node" [4, j, y.scalar "result"] y fun _ z =>
                Runs program n "make_node" [5, x.array "nodeLeft" (x.scalar "result"), z.scalar "result"] z
                  fun _ v => Runs program n "equal" [i, v.scalar "result"] v fun r u =>
                    (r = 0 → Q 0 u) ∧ (r ≠ 0 → Q 1 u)) := by
      refine hi n (by omega) w df hm cm (pr.right bt) fun u A wu tu hu ru cu => ?_
      refine hf n (by omega) wu.inv (df.went wu) hu cu (T.able (T.readyType (pr.right bt) ru)) fun x B wx tx hx rx cx => ?_
      rw [tu] at wx tx
      have wsx := wu.trans wx (Int.le_refl _)
      refine ⟨fun _ => h 1 x wsx tx (by omega), fun z6 => ?_⟩
      obtain ⟨D, b, rfl, hD, _⟩ := hx.binder_of (j := 6) (.inr rfl) z6
      have tm := T.conv ru rx
      have cD : D.bound = 0 := by
        have : (binder 6 D b).bound = 0 := cx
        rw [binder_bound] at this; omega
      have mx := wsx.grow.holds hm
      refine node_step wx.inv .var fun y wy ty hy => ?_
      rw [tx] at wy ty
      refine node_step wy.inv (.app (wy.grow.holds mx) hy) fun z wz tz hz => ?_
      rw [ty] at wz tz
      have wyz := wy.trans wz (Int.le_refl _)
      refine node_step wz.inv (.lam (wyz.grow.holds hD) hz) fun v wv tv hv => ?_
      rw [tz] at wv tv
      have wsv := (wsx.trans wyz (Int.le_refl _)).trans wv (Int.le_refl _)
      have cm' : m.bound = 0 := cm
      refine he n (by omega) wsv.inv (df.went wsv) (wsv.grow.holds ht) hv ct
        (by simp only [Closes, Term.bound]; omega) (E.both bt tm) fun r u wu tu e => ?_
      rw [tv] at wu tu
      have wsu := wsv.trans wu (Int.le_refl _)
      exact ⟨fun z => h 0 u wsu tu fun _ => E.same bt tm (e z), fun _ => h 1 u wsu tu (by omega)⟩
    simp [f_eta_equal, binary, truth]
    simp only [tagOf] at go
    have go := go.mono fun _ _ e => e.mono fun _ _ e => And.symm e
    repeat' first
      | exact no
      | exact go.mono fun _ _ e => e.mono fun _ _ e => by
          intros; exact ⟨fun z => by intros; exact e.1 z, e.2⟩
      | refine And.intro ?_ ?_
      | intro _

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem expanded_typed (sw : Sealed W) {S G m D b} (g : Has W us S G m (.pi D b))
    (k : ∃ l, Has W us S G (.pi D b) (.sort l)) : ∃ y d e, Sees S 0 m y ∧
      Sees S 0 (expanded D m) (.lam d (.app (y.lift 1 0) (.bvar 0))) ∧
      Judge W us G (typed y (.pi d e)) ∧
      Judge W us G (typed (.lam d (.app (y.lift 1 0) (.bvar 0))) (.pi d e)) := by
  obtain ⟨y, X, sy, sX, ty⟩ := g
  obtain ⟨l, X', L, sX', sL, tX⟩ := k
  obtain rfl := sX.unique sX'
  obtain ⟨d, e, rfl, sd, _⟩ := sX.of_pi
  obtain ⟨_, _, td, _⟩ := pi_inv tX
  refine ⟨y, d, e, sy, .lam sd (.app (sy.shift 1) (.var (by omega))), ty, .lam td ?_⟩
  have a := ty.weaken sw (D := [d]) .zero
  have v : Judge W us (d :: G) (typed (.bvar 0) (d.lift 1 0)) := .bvar rfl
  have := Judge.app a v
  simpa [Expr.lift, lift_top_var] using this

/-- The typed theory satisfies the rules in `Expands`. -/
theorem typing_expands (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    Expands (typing sw inj uniq cons R e) where
  both := by
    rintro t m D b ⟨S, G, ag, tt, tm⟩ h
    have g := h S G ag (tm.imp fun _ h => h.choose_spec.1) fun _ => tm
    obtain ⟨y, d, e, _, s, _, k⟩ := expanded_typed sw g.has g.type
    exact ⟨S, G, ag, tt, ⟨_, _, s, k⟩⟩
  same := by
    rintro t m D b ⟨S, G, ag, tt, tm⟩ h q
    have g := h S G ag (tm.imp fun _ h => h.choose_spec.1) fun _ => tm
    obtain ⟨y, d, e, sy, s, ty, k⟩ := expanded_typed sw g.has g.type
    have eta : Alike W us (expanded D m) m := ag.alike sw lw s sy (.eta ty)
    exact q.trans sw uniq eta

end Lanoda.Shell
