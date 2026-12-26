import Lanoda.Shell.Motivic
/-! The type of each recursor is a type in the theory, when the context with the parameters, the motives, and the minor premises is correct. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- `T` is the type of a motive for a family `y` with the type `t`. It has the binders of `t`, then a binder for the major premise, and then the
universe `l`. -/
inductive Twin (l : Level) : Nat → Expr → Expr → Expr → Prop
  | done {y i} : Twin l 0 y (.sort i) (.pi y (.sort l))
  | more {n y A B T} : Twin l n (.app (y.lift 1 0) (.bvar 0)) B T → Twin l (n + 1) y (.pi A B) (.pi A T)

theorem Twin.lift {l n y t T} (h : Twin l n y t T) : ∀ k, Twin l n (y.lift 1 k) (t.lift 1 k) (T.lift 1 k) := by
  induction h with
  | done => exact fun _ => .done
  | @more n y A B T _ ih =>
    intro k
    refine .more ?_
    have := ih (k + 1)
    have e : (y.lift 1 0).lift 1 (k + 1) = (y.lift 1 k).lift 1 0 := Expr.lift_lift y 1 1 0 k (by omega)
    simpa [Expr.lift, e] using this

/-- `B` is the type of a motive for the family `h` with the type `m`, in the context `Rs`. -/
def Twinned (W : World) (us : List Nat) (l : Level) (Rs : List Term) (n : Nat) (m h B : Term) : Prop :=
  ∃ S G x y T t, Laid W us Rs S G ∧ Sees S 0 m x ∧ Sees S 0 h y ∧ Sees S 0 B T ∧ Types W us G x t ∧ Twin l n y t T

theorem Twinned.wide (sw : Sealed W) {l Rs n m h B} (e : Twinned W us l Rs n m h B) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) →
    Twinned W us l (Xs ++ Rs) n m h B
  | [], _ => e
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, y, T, t, g, v, vh, vB, ty, tw⟩ := Twinned.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      exact ⟨_, _, _, _, _, _, f'.cons lo sD hD, v.grow (v.top st f'.none), vh.grow (vh.top st f'.none), vB.grow (vB.top st f'.none), Types.wider sw ty, tw.lift 0⟩

/-- The product over the last variable keeps the relation. -/
theorem Twinned.close (sw : Sealed W) (me : Meant W us R) {l Rs n m h D b B} (e : Ending W us Rs (n + 1) m h) (q : m = .pi D b ∨ R m (.pi D b))
    (tw : Twinned W us l (D :: Rs) n (b.fill [.free Rs.length D] 0) (.app h (.free Rs.length D)) B) :
    Twinned W us l Rs (n + 1) m h (.pi D (B.bind Rs.length 1 0)) := by
  obtain ⟨S, G, x, y, i, f, v, k, vh, _, _⟩ := e
  have st := f.standing sw
  obtain ⟨x', v', k', ty⟩ : ∃ x', Sees S 0 (.pi D b) x' ∧ Judge W us G (typed x' (.sort i)) ∧ Types W us G x x' := by
    rcases q with rfl | q
    · exact ⟨x, v, k, .refl _⟩
    · rw [me.rel] at q
      obtain ⟨x', w, s⟩ := q S G st x _ v k
      exact ⟨x', w, (s _ k).1, .step (.refl _) (s _ k).2⟩
  have tp := v'.top st.1 f.none
  simp only [Term.top] at tp
  cases v' with
  | @pi _ _ _ A X sD sb =>
    obtain ⟨_, _, hD, hb⟩ := pi_inv k'
    obtain ⟨S', G', x2, y2, T, t, g, w, wh, wB, ty2, tw⟩ := tw
    obtain ⟨rfl, rfl⟩ := g.unique (f.cons (by omega) sD hD)
    obtain rfl := w.unique (sb.open (D := D) (by omega) rfl)
    obtain rfl := wh.unique (.app (vh.grow (vh.top st.1 f.none)) (.free (i := 0) (by simp [Scope.push])))
    refine ⟨_, _, _, _, _, .pi A t, f, v, vh, .pi sD wB.close, ty.trans ?_, .more tw⟩
    clear tw
    induction ty2 with
    | refl => exact .refl _
    | step _ s ih => exact ih.step (.samePi (.refl hD) s)

/-- The type that the kernel builds around `B`. -/
theorem Twinned.unrolls (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {l L m0 Is m Rs h} (u : Unrolls R L m0 Is m) (len : Rs.length = L) : ∀ {n B},
    Ending W us Rs (n + Is.length) m0 h → Twinned W us l (Is.reverse ++ Rs) n m (applied h (locals L Is)) B →
    Twinned W us l Rs (n + Is.length) m0 h (telescope 6 L 0 Is (B.abs L Is.length)) := by
  subst len
  induction u with
  | nil => intro n B _ t; simpa [telescope, abs_zero, applied, locals] using t
  | @snoc Is m D b u' q ih =>
    intro n B e t
    have e' : Ending W us Rs (n + 1 + Is.length) m0 h := by simpa [Nat.add_assoc, Nat.add_comm 1] using e
    have p := Ending.unrolls sw inj me u' rfl e'
    rw [locals_snoc, List.reverse_append] at t
    have c := Twinned.close (B := B) sw me p q (by simpa [applied, Nat.add_comm] using t)
    have r := ih e' c
    rw [List.length_append, List.length_reverse, Nat.add_comm Is.length, abs_pi] at r
    rw [telescope_snoc, Nat.zero_add]
    simpa [binder, Nat.add_assoc, Nat.add_comm 1] using r

/-- The type of the motive has the correct form. -/
theorem motive_twinned (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {Rs m0 head Is m l} (e : Ending W us Rs Is.length m0 head)
    (u : Unrolls R Rs.length m0 Is m) : Twinned W us l Rs Is.length m0 head (motiveType Rs.length Is head l) := by
  have e0 := Ending.unrolls sw inj me u rfl (n := 0) (by simpa using e)
  have mj := e0.done
  obtain ⟨S, G, x, y, i, f, v, _, vh, _, t, a, b⟩ := e0
  cases b
  have := Twinned.unrolls (l := l) (n := 0) (B := .pi (majorType Rs.length Is head) (.sort l)) sw inj me u rfl (by simpa using e)
    ⟨S, G, x, y, _, _, f, v, vh, .pi vh (.sort l), a, .done⟩
  have ab : (Term.pi (majorType Rs.length Is head) (.sort l)).abs Rs.length Is.length = .pi ((majorType Rs.length Is head).abs Rs.length Is.length) (.sort l) := by
    simp only [Term.abs]; split <;> rfl
  rw [ab] at this
  rw [motiveType, telescope_snoc]
  simpa [binder] using this

/-- The motive `f` has the correct type for the family `h`. -/
def Drives (W : World) (us : List Nat) (l : Level) (Rs : List Term) (n : Nat) (m h f : Term) : Prop :=
  ∃ S G x y T t z, Laid W us Rs S G ∧ Sees S 0 m x ∧ Sees S 0 h y ∧ Sees S 0 f z ∧ Judge W us G (typed z T) ∧ Types W us G x t ∧ Twin l n y t T

theorem Drives.open (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {l Rs n m h f D b} (e : Ending W us Rs (n + 1) m h) (c : Drives W us l Rs (n + 1) m h f)
    (q : m = .pi D b ∨ R m (.pi D b)) : Drives W us l (D :: Rs) n (b.fill [.free Rs.length D] 0) (.app h (.free Rs.length D)) (.app f (.free Rs.length D)) := by
  obtain ⟨S, G, x, y, T, t, z, g, v, vh, vf, kf, ty, tw⟩ := c
  obtain ⟨S', G', x1, y1, i, g', v1, k, _, _, _⟩ := e
  obtain ⟨rfl, rfl⟩ := g.unique g'
  obtain rfl := v.unique v1
  have st := g.standing sw
  obtain ⟨x', v', k', ty'⟩ : ∃ x', Sees S 0 (.pi D b) x' ∧ Judge W us G (typed x' (.sort i)) ∧ Types W us G x x' := by
    rcases q with rfl | q
    · exact ⟨x, v, k, .refl _⟩
    · rw [me.rel] at q
      obtain ⟨x', w, s⟩ := q S G st x _ v k
      exact ⟨x', w, (s _ k).1, .step (.refl _) (s _ k).2⟩
  have tp := v'.top st.1 g.none
  simp only [Term.top] at tp
  cases v' with
  | @pi _ _ _ A X sD sb =>
    obtain ⟨_, _, hD, hb⟩ := pi_inv k'
    cases tw with
    | @more _ _ A' B' T' tw =>
      obtain ⟨tA, tB⟩ := inj st.2.1 (ty'.symm.trans ty)
      have fr : Sees (S.push Rs.length D) 0 (.free Rs.length D) (.bvar 0) := .free (i := 0) (by simp [Scope.push])
      have ap := (Judge.weaken (D := [A]) sw kf .zero).app ((Types.wider sw tA).typed (.bvar (i := 0) (A := A) (by simp)))
      refine ⟨_, _, X, _, T', B', .app (z.lift 1 0) (.bvar 0), g.cons (by omega) sD hD, sb.open (D := D) (by omega) rfl, .app (vh.grow (vh.top st.1 g.none)) fr,
        .app (vf.grow (vf.top st.1 g.none)) fr, ?_, tB, tw⟩
      have eq := lift_top_var T' 0
      simpa [Expr.lift, Form.lift, eq] using ap

theorem Drives.unrolls (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {l L m0 Is m Rs h f} (u : Unrolls R L m0 Is m) (len : Rs.length = L) : ∀ {n},
    Ending W us Rs (n + Is.length) m0 h → Drives W us l Rs (n + Is.length) m0 h f →
    Drives W us l (Is.reverse ++ Rs) n m (applied h (locals L Is)) (applied f (locals L Is)) := by
  subst len
  induction u with
  | nil => intro n _ c; exact c
  | @snoc Is m D b u' q ih =>
    intro n e c
    have e' : Ending W us Rs (n + 1 + Is.length) m0 h := by simpa [Nat.add_assoc, Nat.add_comm 1] using e
    have p := Ending.unrolls sw inj me u' rfl e'
    have := (ih (n := n + 1) e' (by simpa [Nat.add_assoc, Nat.add_comm 1] using c)).open sw inj me p q
    rw [locals_snoc, List.reverse_append]
    simpa [applied, Nat.add_comm] using this

/-- The motive applied to the indices and to the major premise is a type in the universe of the motive. -/
theorem Drives.done (sw : Sealed W) {l Rs m h f} (e : TypeIn W us Rs h) (c : Drives W us l Rs 0 m h f) :
    TypeIn W us (h :: Rs) (.app f (.free Rs.length h)) := by
  obtain ⟨S, G, x, y, T, t, z, g, v, vh, vf, kf, ty, tw⟩ := c
  obtain ⟨S', G', y', i, g', vh', kh⟩ := e
  obtain ⟨rfl, rfl⟩ := g.unique g'
  obtain rfl := vh.unique vh'
  cases tw
  have st := g.standing sw
  have ap := (Judge.weaken (D := [y]) sw kf .zero).app (.bvar (i := 0) (A := y) (by simp))
  exact ⟨_, _, .app (z.lift 1 0) (.bvar 0), l, g.cons (vh.top st.1 g.none) vh kh, .app (vf.grow (vf.top st.1 g.none)) (.free (i := 0) (by simp [Scope.push])), by
    simpa [Expr.lift, Form.lift, Expr.subst] using ap⟩

theorem Drives.wide (sw : Sealed W) {l Rs n m h f} (e : Drives W us l Rs n m h f) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) →
    Drives W us l (Xs ++ Rs) n m h f
  | [], _ => e
  | D :: Xs, ⟨_, _, g⟩ => by
    cases g with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, y, T, t, z, g, v, vh, vf, kf, ty, tw⟩ := Drives.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      exact ⟨_, _, _, _, _, _, _, f'.cons lo sD hD, v.grow (v.top st f'.none), vh.grow (vh.top st f'.none), vf.grow (vf.top st f'.none),
        kf.weaken (D := [_]) sw .zero, Types.wider sw ty, tw.lift 0⟩

/-- A variable with the type of a motive is a motive. -/
theorem Twinned.drives (sw : Sealed W) {l Rs n m h M} (e : Twinned W us l Rs n m h M) (t : TypeIn W us Rs M) :
    Drives W us l (M :: Rs) n m h (.free Rs.length M) := by
  obtain ⟨S, G, x, y, T, t', g, v, vh, vM, ty, tw⟩ := e
  obtain ⟨S', G', z, i, g', vM', kM⟩ := t
  obtain ⟨rfl, rfl⟩ := g.unique g'
  obtain rfl := vM.unique vM'
  have st : Agrees W us _ _ := (g.standing sw).1
  exact ⟨_, _, _, _, T.lift 1 0, _, .bvar 0, g.cons (vM.top st g.none) vM kM, v.grow (v.top st g.none), vh.grow (vh.top st g.none),
    .free (i := 0) (by simp [Scope.push]), .bvar (i := 0) (by simp), Types.wider sw ty, tw.lift 0⟩

/-- Two types of the same family are equal, so the motive is also correct for the other type. -/
theorem Drives.change (sw : Sealed W) (uniq : Unique W us) {l Rs n n' m m' h f} (c : Drives W us l Rs n m h f) (e : Ending W us Rs n m h)
    (e' : Ending W us Rs n' m' h) : Drives W us l Rs n m' h f := by
  obtain ⟨S, G, x, y, T, t, z, g, v, vh, vf, kf, ty, tw⟩ := c
  obtain ⟨_, _, x1, y1, _, g1, v1, _, vh1, k1, _⟩ := e
  obtain ⟨_, _, x2, y2, _, g2, v2, _, vh2, k2, _⟩ := e'
  obtain ⟨rfl, rfl⟩ := g.unique g1
  obtain ⟨rfl, rfl⟩ := g.unique g2
  obtain rfl := v.unique v1
  obtain rfl := vh.unique vh1
  obtain rfl := vh.unique vh2
  exact ⟨_, _, _, _, _, _, _, g, v2, vh, vf, kf, (uniq (g.standing sw).2.1 k2 k1).trans ty, tw⟩

/-- Each variable for a motive has the correct type for its family. -/
theorem motives_drive (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (me : Meant W us R) {z Hs l Ps Ms} (sc : l.Scoped us) (f : ∃ S G, Laid W us Ps.reverse S G)
    (base : ∀ c ls vs ns t a m0, (c, applied (.const c ls) vs) ∈ Hs → Entry z "constantType" c ns t → Like a (t.instLevels (assign ns ls)) → Strip a vs.reverse m0 →
      ∀ n : Nat, z.array "inductiveIndices" c = n → Ending W us Ps.reverse n m0 (applied (.const c ls) vs))
    (h : Motives R z Hs l Ps Ms) : ∀ (j : Nat) M, Ms[j]? = some M → ∀ c ls vs ns t a m0, Hs[j]? = some (c, applied (.const c ls) vs) → Entry z "constantType" c ns t →
      Like a (t.instLevels (assign ns ls)) → Strip a vs.reverse m0 → ∀ n : Nat, z.array "inductiveIndices" c = n →
      Drives W us l (Ps ++ Ms).reverse n m0 (applied (.const c ls) vs) (.free (Ps.length + j) M) := by
  induction h with
  | nil => intro j M q; simp at q
  | @snoc Ms c ls vs ns t a m0 Is m mo q en lk sp ic u ih =>
    have prior := motives_laid sw inj me sc f base mo
    have whole := motives_laid sw inj me sc f base (.snoc mo q en lk sp ic u)
    intro j M qj c1 ls1 vs1 ns1 t1 a1 m1 q1 en1 lk1 sp1 n ic1
    by_cases lt : j < Ms.length
    · rw [List.getElem?_append_left lt] at qj
      have r := ih j M qj c1 ls1 vs1 ns1 t1 a1 m1 q1 en1 lk1 sp1 n ic1
      have := r.wide sw (Xs := [motiveType (Ps ++ Ms).length Is (applied (.const c ls) vs) l]) (by simpa using whole)
      simpa using this
    · have ej : j = Ms.length := by
        have := (List.getElem?_eq_some_iff.1 qj).1
        simp at this; omega
      subst ej
      simp only [List.getElem?_concat_length, Option.some.injEq] at qj
      subst qj
      rw [q] at q1
      obtain ⟨rfl, q2⟩ := Prod.mk.inj (Option.some.inj q1)
      obtain ⟨rfl, rfl⟩ := applied_const q2
      have wide : ∀ {n m h}, Ending W us Ps.reverse n m h → Ending W us (Ps ++ Ms).reverse n m h := fun e => by
        rw [List.reverse_append]; exact e.wide sw (by simpa using prior)
      have b := wide (base c ls vs ns t a m0 (List.mem_of_getElem? q) en lk sp _ ic)
      have b1 := wide (base c ls vs ns1 t1 a1 m1 (List.mem_of_getElem? q) en1 lk1 sp1 _ ic1)
      have en : n = Is.length := by omega
      subst en
      have u' : Unrolls R (Ps ++ Ms).reverse.length m0 Is m := by rw [List.length_reverse]; exact u
      have r := (motive_twinned (l := l) sw inj me b u').drives sw (motive_typed sw inj me b u' sc)
      have st := (motive_typed sw inj me b u' sc).push sw
      have w1 := b.wide sw (Xs := [_]) st
      have w2 := b1.wide sw (Xs := [_]) st
      have := r.change sw uniq w1 w2
      simpa [Nat.add_comm] using this

/-- The type that the kernel builds for a recursor is a type in the theory. -/
theorem recursor_typed (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {l Ts Is m0 m head p M} (e : Ending W us Ts.reverse Is.length m0 head)
    (d : Drives W us l Ts.reverse Is.length m0 head (.free p M)) (u : Unrolls R Ts.length m0 Is m) : TypeIn W us [] (recursorType Ts Is head p M) := by
  have len : Ts.reverse.length = Ts.length := by simp
  have mj := (Ending.unrolls sw inj me u len (n := 0) (by simpa using e)).done
  have dr := (Drives.unrolls sw inj me u len (n := 0) (by simpa using e) (by simpa using d)).done sw mj
  have := TypeIn.telescope (Rs := []) (Xs := majorType Ts.length Is head :: (Is.reverse ++ Ts.reverse))
    (B := .app (applied (.free p M) (locals Ts.length Is)) (.free (Ts.length + Is.length) (majorType Ts.length Is head))) (by
      simpa [majorType, Nat.add_comm] using dr)
  simp only [recursorType, locals_snoc]
  simpa [applied, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
end Lanoda.Shell
