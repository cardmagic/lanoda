import Lanoda.Shell.Helpers
import Lanoda.Meta
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- A step from `e` to `y` that keeps each type of `e`. -/
def Steps (W : World) (us : List Nat) (G : List Expr) (e y : Expr) : Prop :=
  ∀ T, Judge W us G (typed e T) → Judge W us G (typed y T) ∧ Judge W us G (same e y T)

theorem Steps.refl (G e) : Steps W us G e e := fun _ h => ⟨h, .refl h⟩

theorem Steps.trans {G a b c} (h : Steps W us G a b) (k : Steps W us G b c) : Steps W us G a c :=
  fun T t => ⟨(k T (h T t).1).1, (h T t).2.trans (k T (h T t).1).2⟩

theorem Steps.app {G f g a} (h : Steps W us G f g) : Steps W us G (.app f a) (.app g a) :=
  fun T t => by
    obtain ⟨_, _, x, y, z⟩ := app_inv t
    exact ⟨z.typed (.app (h _ x).1 y), z.same (.sameApp (h _ x).2 (.refl y))⟩

theorem Steps.beta (sw : Sealed W) (inj : Injective W us) {G} (sd : Sound W us G) (A b a) :
    Steps W us G (.app (.lam A b) a) (b.subst a 0) :=
  fun _ t => ⟨beta_typed sw inj sd t, beta_step inj sd t⟩

theorem Steps.zeta (G A b v) : Steps W us G (.letE A b v) (b.subst v 0) := fun _ t => by
  obtain ⟨_, x, y, z⟩ := let_inv t
  exact ⟨z, .zeta x y z⟩

theorem applied_steps {G} (ws : List Term) : ∀ {t u : Term} {e}, Reads (applied t ws) e →
    (∀ x, Reads t x → ∃ y, Reads u y ∧ Steps W us G x y) →
    ∃ y, Reads (applied u ws) y ∧ Steps W us G e y := by
  induction ws with
  | nil => intro t u e r h; exact h e r
  | cons a ws ih =>
    intro t u e r h
    simp only [applied, List.foldr_cons] at r ⊢
    cases r with
    | app rf ra =>
      obtain ⟨y, ry, cy⟩ := ih rf h
      exact ⟨_, .app ry ra, cy.app⟩

/-- The kernel function `contract` keeps the type, and its result is equal. -/
theorem contract_steps (sw : Sealed W) (inj : Injective W us) {G} (sd : Sound W us G) (ws : List Term) {b : Term} :
    ∀ (n) {ds xs : List Term} {e}, ds.length = n → ds.length = xs.length →
    (∀ x ∈ xs, x.bound = 0) → Reads (applied (lams ds b) (ws ++ xs)) e →
    ∃ y, Reads (applied (b.fill xs 0) ws) y ∧ Steps W us G e y := by
  intro n ds xs e hn hl hc r
  have split : applied (lams ds b) (ws ++ xs) = applied (applied (lams ds b) xs) ws := by
    simp [applied]
  rw [split] at r
  refine applied_steps ws r ?_
  clear r split e
  induction n generalizing ds xs b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.length_eq_zero_iff.1 (hl.symm.trans hn)
    exact fun x rx => ⟨x, by simpa [applied, lams, fill_nil] using rx, .refl _ _⟩
  | succ n ih =>
    intro x rx
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have ne : xs ≠ [] := by rintro rfl; simp at hl
    obtain ⟨vs, a, rfl⟩ : ∃ vs a, xs = vs ++ [a] :=
      ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      Nat.add_right_cancel_iff] at hn hl
    have ca : a.bound = 0 := hc a (by simp)
    obtain ⟨es, le, ee⟩ := fill_lams ds b [a] 0
    have first : applied (lams (d :: ds) b) (vs ++ [a]) =
        applied (.app (.lam d (lams ds b)) a) vs := by simp [applied, lams]
    rw [first] at rx
    obtain ⟨y, ry, cy⟩ := applied_steps (W := W) (us := us) (G := G) vs
      (u := (lams ds b).fill [a] 0) rx fun z rz => by
        cases rz with
        | app rf ra => cases rf with
          | lam rd rb => exact ⟨_, rb.fill ra ca 0, .beta sw inj sd _ _ _⟩
    rw [ee] at ry
    obtain ⟨z, rz, cz⟩ := ih (by omega) (by omega) (fun q hq => hc q (by simp [hq])) y ry
    refine ⟨z, ?_, cy.trans cz⟩
    rw [fill_concat ca vs b 0, ← hl]
    exact rz

end Lanoda.Shell
