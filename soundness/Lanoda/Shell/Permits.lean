import Lanoda.Shell.Grounds
import Lanoda.Shell.Eliminate
/-! Why a recursor can use a constructor. The test of the kernel opens the fields one time for the test, and one time for the rule. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- A variable that is an argument of one application is an argument of each application that differs only in the form of the levels. -/
theorem alikened_args : ∀ (n : Nat) {es es' : List Expr} {h h' w : Expr} {i : Nat}, es'.length = n → es'.length ≤ es.length → Alikened (apps h es) w → Alikened (apps h' es') w →
    .bvar i ∈ es' → .bvar i ∈ es
  | 0, _, es', _, _, _, _, e, _, _, _, m => by
    obtain rfl := List.length_eq_zero_iff.1 e
    cases m
  | n + 1, es, es', h, h', w, i, e, le, a, a', m => by
    rcases List.eq_nil_or_concat es' with rfl | ⟨es', b, rfl⟩
    · cases m
    rcases List.eq_nil_or_concat es with rfl | ⟨es, c, rfl⟩
    · simp at le
    simp only [List.concat_eq_append, List.length_append, List.length_singleton] at *
    rw [apps_snoc] at a a'
    cases a with
    | app a1 a2 =>
      cases a' with
      | app b1 b2 =>
        rcases List.mem_append.1 m with m | m
        · exact List.mem_append_left _ (alikened_args n (by omega) (by omega) a1 b1 m)
        · obtain rfl := List.mem_singleton.1 m
          cases b2
          cases a2
          simp

theorem SeesAll.unique {S : Scope} {ts es} (h : SeesAll S ts es) : ∀ {es'}, SeesAll S ts es' → es = es' := by
  induction h with
  | nil => intro _ k; cases k; rfl
  | cons a _ ih => intro _ k; cases k with | cons b k => rw [a.unique b, ih k]

theorem SeesAll.mem {S : Scope} {ts es} (h : SeesAll S ts es) {t} (m : t ∈ ts) : ∃ e ∈ es, Sees S 0 t e := by
  induction h with
  | nil => cases m
  | cons a _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, by simp, a⟩
    · obtain ⟨e, q, v⟩ := ih m
      exact ⟨e, by simp [q], v⟩

/-- The number of the variable for the opened binder `j`. -/
theorem Lays.position {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ (j i : Nat) D, j < Is.length → S' (L + j) = some (i, D) → i + j + 1 = Is.length := by
  induction h with
  | nil => intro j _ _ q; simp at q
  | @snoc Is As S' G' D A l _ _ _ _ ih =>
    intro j i E q e
    simp only [List.length_append, List.length_singleton] at q ⊢
    simp only [Scope.push] at e
    by_cases eq : j = Is.length
    · subst eq
      simp at e
      omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at e
      cases o : S' (L + j) with
      | none => rw [o] at e; cases e
      | some p =>
        rw [o] at e
        have := ih j p.1 p.2 (by omega) o
        have e := congrArg Prod.fst (Option.some.inj e)
        simp only at e
        omega

/-- The test of the kernel for one constructor, in the context of the rule: each field is a proof or an index of the result. -/
theorem fields_seen {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} (lw : Lawful W us)
    {S G L L' m0 m0' x0 x0' w0 Fs Fs' p ws m'} {count : Nat} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none) (v : Sees S 0 m0 x0) (v' : Sees S 0 m0' x0')
    (low : m0'.top ≤ L') (a : Alikened x0 w0) (a' : Alikened x0' w0) (kw : ∃ B, Judge W us G (typed w0 B)) (bi : Binders L m0 Fs (applied p ws))
    (bi' : Binders L' m0' Fs' m') (len : Fs'.length = Fs.length) (few : count ≤ ws.length) (seen : ∀ i h, Seen (typing sw inj uniq cons R me) L' Fs' m' count i h) :
    ∃ As S1 G1, Lays W us S G L Fs As S1 G1 ∧ ∀ es, SeesAll S1 ws.reverse es → ∀ i, i < Fs.length →
      (∃ B l, l.Equiv .zero ∧ Judge W us G1 (typed (.bvar i) B) ∧ Judge W us G1 (typed B (.sort l))) ∨ .bvar i ∈ es := by
  have stb := st.below L'
  have nob := Scope.below_none (S := S) (L := L')
  obtain ⟨As, As', S1, S2, G1, G2, x, x', w1, bd, bd', p1, p2, z1, z2, c1, c2, k1, e1, e2, al⟩ :=
    fields_lay sw lw st stb no nob v (Sees.restrict v' low) a a' kw bi bi' len
  have t2 := bd'.standing sw stb
  refine ⟨As, S1, G1, bd, fun es ves i hi => ?_⟩
  have lt : Fs.length - 1 - i < Fs.length := by omega
  obtain ⟨i0, q1, q2⟩ := al (Fs.length - 1 - i) _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (by omega))
  have pos := bd.position _ _ _ lt q1
  obtain rfl : i0 = i := by omega
  rcases seen (Fs.length - 1 - i0) (by omega) with ⟨l, ty, z⟩ | ⟨p2', ws2, e, le, m⟩
  · obtain ⟨y, l0, vy, ky, vb, kb⟩ := t2.free q2
    obtain ⟨y1, A, v1, v2, k2⟩ := (ty S2 G2 t2 ⟨y, vy⟩ fun _ => ⟨y, _, vy, ky⟩).has
    obtain rfl := v1.unique vy
    cases v2
    exact .inl ⟨y1, l, z, Judge.swaps sw kb p2, Judge.swaps sw k2 p2⟩
  · subst e
    obtain ⟨h, es1, rfl, _, w1'⟩ := Sees.applied z1
    obtain ⟨h', es2, rfl, _, w2'⟩ := Sees.applied z2
    obtain rfl := w1'.unique ves
    obtain ⟨e, me', ve⟩ := w2'.mem (List.mem_reverse.2 m)
    have vb : Sees S2 0 (.free (L' + (Fs.length - 1 - i0)) Fs'[Fs.length - 1 - i0]) (.bvar i0) := by simpa using Sees.free (k := 0) q2
    obtain rfl := ve.unique vb
    have l1 := w1'.length
    have l2 := w2'.length
    simp only [List.length_reverse] at l1 l2
    exact .inr (alikened_args _ rfl (by omega) c1 c2 me')

/-- A type is equal to a product with `n` domains that ends in the universe `l`. -/
def Sorting (W : World) (us : List Nat) (Rs : List Term) (n : Nat) (l : Level) (m : Term) : Prop :=
  ∃ S G x As i, Laid W us Rs S G ∧ Sees S 0 m x ∧ Judge W us G (typed x (.sort i)) ∧ As.length = n ∧ Types W us G x (pis As (.sort l))

theorem pis_lift_sort (l : Level) (m : Nat) : ∀ (As : List Expr) k, ∃ Bs, Bs.length = As.length ∧ (pis As (.sort l)).lift m k = pis Bs (.sort l)
  | [], _ => ⟨[], rfl, rfl⟩
  | A :: As, k => by
    obtain ⟨Bs, e, h⟩ := pis_lift_sort l m As (k + 1)
    exact ⟨A.lift m k :: Bs, by simp [e], by simp only [pis, Expr.lift, h]⟩

theorem Sorting.wide (sw : Sealed W) {Rs n l m} (e : Sorting W us Rs n l m) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → Sorting W us (Xs ++ Rs) n l m
  | [], _ => e
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, As, i, g, v, k, len, t⟩ := Sorting.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      obtain ⟨Bs, lb, eb⟩ := pis_lift_sort l 1 As 0
      exact ⟨_, _, _, Bs, _, f'.cons lo sD hD, v.grow (v.top st f'.none), k.weaken (D := [_]) sw .zero, by omega, by rw [← eb]; exact Types.wider sw t⟩

/-- The kernel opens the type of a family until it finds a universe. -/
theorem Unrolls.sorting (sw : Sealed W) (me : Meant W us R) {S G L P Is m l x i} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none) (v : Sees S 0 P x)
    (k : Judge W us G (typed x (.sort i))) (u : Unrolls R L P Is m) (q : R m (.sort l)) : ∃ As, As.length = Is.length ∧ Types W us G x (pis As (.sort l)) := by
  have walk : ∃ As S' G' z c, Lays W us S G L Is As S' G' ∧ Sees S' 0 m z ∧ Judge W us G' (typed z (.sort c)) ∧ Types W us G x (pis As z) := by
    clear q
    induction u with
    | nil => exact ⟨[], S, G, x, i, .nil, v, k, .refl _⟩
    | @snoc Is m D b _ q ih =>
      obtain ⟨As, S', G', z, c, bd, vz, kz, t⟩ := ih
      have st' := bd.standing sw st
      obtain ⟨z', c', vz', kz', t'⟩ : ∃ z' c', Sees S' 0 (.pi D b) z' ∧ Judge W us G' (typed z' (.sort c')) ∧ Types W us G x (pis As z') := by
        rcases q with rfl | q
        · exact ⟨z, c, vz, kz, t⟩
        · obtain ⟨z', w, s⟩ := (show Equal W us _ _ by rw [← me.rel]; exact q) _ _ st' _ _ vz kz
          obtain ⟨_, f⟩ := bd.fold (s _ kz).2
          exact ⟨z', c, w, (s _ kz).1, t.step f⟩
      have tp := vz'.top (L := L + Is.length) st'.1 (bd.none no)
      simp only [Term.top] at tp
      obtain ⟨A, B, rfl, sA, sB⟩ := vz'.of_pi
      obtain ⟨_, c1, kA, kB⟩ := pi_inv kz'
      exact ⟨As ++ [A], _, _, B, c1, bd.snoc (by omega) sA kA, sB.open (L := L + Is.length) (D := D) (by omega) rfl, kB, by rw [pis_snoc]; exact t'⟩
  obtain ⟨As, S', G', z, c, bd, vz, kz, t⟩ := walk
  obtain ⟨y, w, s⟩ := (show Equal W us _ _ by rw [← me.rel]; exact q) _ _ (bd.standing sw st) _ _ vz kz
  cases w
  obtain ⟨_, f⟩ := bd.fold (s _ kz).2
  exact ⟨As, bd.length, t.step f⟩

/-- The rest of a type after its first binders is a type. -/
theorem Unwraps.sorted (sw : Sealed W) {e G P} (h : Unwraps W us e G P) : (∃ l, Judge W us [] (typed e (.sort l))) → ∃ m, Judge W us G (typed P (.sort m)) := by
  induction h with
  | nil => exact id
  | snoc _ q ih =>
    intro k
    obtain ⟨_, k⟩ := ih k
    obtain ⟨_, _, _, kB⟩ := pi_inv k
    exact ⟨_, Judge.swaps sw kB (.swap .refl q.symm)⟩

/-- A term with such a type, applied to enough arguments, is a type in the universe `l`. -/
theorem sorting_spine (inj : Injective W us) (uniq : Unique W us) {G l} (sd : Lanoda.Full.Sound W us G) : ∀ {es As : List Expr} {z C}, es.length = As.length →
    Judge W us G (typed z (pis As (.sort l))) → Judge W us G (typed (apps z es) C) → Judge W us G (typed (apps z es) (.sort l))
  | [], [], _, _, _, k, _ => k
  | [], _ :: _, _, _, e, _, _ => by simp at e
  | _ :: _, [], _, _, e, _, _ => by simp at e
  | a :: es, A :: As, z, C, e, k, t => by
    have t' : Judge W us G (typed (apps (.app z a) es) C) := t
    obtain ⟨_, h⟩ := apps_head t'
    obtain ⟨_, _, kz, ka, _⟩ := app_inv h
    have k2 := k.app ((inj sd (uniq sd kz k)).1.typed ka)
    rw [pis_subst] at k2
    exact sorting_spine inj uniq sd (es := es) (by rw [shrink_length]; simpa using e) k2 t'

/-- The body of a product type is a type. -/
theorem pis_inside : ∀ {As : List Expr} {G y l}, Judge W us G (typed (pis As y) (.sort l)) → ∃ m, Judge W us (As.reverse ++ G) (typed y (.sort m))
  | [], _, _, _, k => ⟨_, k⟩
  | A :: As, _, _, _, k => by
    obtain ⟨_, _, _, kB⟩ := pi_inv k
    obtain ⟨m, h⟩ := pis_inside (As := As) kB
    exact ⟨m, by simpa using h⟩

/-- Why the recursor can use the constructor of the rule `r`. `alone` says that the group has one family with one constructor. -/
def Passable (V : World) (r : Rule) (c np : Nat) (lk : List Level) (As Cs es : List Expr) (alone : Prop) : Prop :=
  (∃ B l, l.Equiv .zero ∧ Judge V r.params [] (typed r.left (pis (As ++ Cs) B)) ∧ Judge V r.params (As ++ Cs).reverse (typed B (.sort l))) ∨
  (∃ l, (∀ v, l.eval v ≠ 0) ∧ Judge V r.params (As ++ Cs).reverse (typed (apps (.const c lk) ((slots (As.length + Cs.length)).take np ++ es)) (.sort l))) ∨
  (alone ∧ ∀ i, i < Cs.length → (∃ B l, l.Equiv .zero ∧ Judge V r.params (As ++ Cs).reverse (typed (.bvar i) B) ∧ Judge V r.params (As ++ Cs).reverse (typed B (.sort l))) ∨
    .bvar i ∈ es)
end Lanoda.Shell
