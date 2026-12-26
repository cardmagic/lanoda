import Lanoda.Shell.Hypotheses
/-! The conditions of `calls_fill` for the families and the recursors. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem _root_.Lanoda.Expr.Uses.subst {N : Nat → Prop} : ∀ {e : Expr}, e.Uses N → ∀ a k, (e.subst a k).Uses N
  | .const _ _, h, _, _ => h
  | .app _ _, h, a, k => h.imp (fun q => Expr.Uses.subst q a k) fun q => Expr.Uses.subst q a k
  | .lam _ _, h, a, k => h.imp (fun q => Expr.Uses.subst q a k) fun q => Expr.Uses.subst q a (k + 1)
  | .pi _ _, h, a, k => h.imp (fun q => Expr.Uses.subst q a k) fun q => Expr.Uses.subst q a (k + 1)
  | .letE _ _ _, h, a, k => h.imp (fun q => Expr.Uses.subst q a k) fun q => q.imp (fun q => Expr.Uses.subst q a k) fun q => Expr.Uses.subst q a (k + 1)
  | .proj _ _ _, h, a, k => h.imp (fun q => Expr.Uses.subst q a k) id
  | .bvar _, h, _, _ => h.elim
  | .sort _, h, _, _ => h.elim

/-- A term with a type has only constants of the theory. The theory has no structures. -/
theorem Judge.known (plain : ∀ d, W.shapes d = none) {c : Nat} (fresh : W.constants c = none) {G J} (h : Judge W us G J) : ∀ {e A}, J = typed e A → ¬e.Uses (· = c) := by
  induction h with
  | const a => intro e A q; cases q; intro u; obtain rfl : _ = c := u; rw [fresh] at a; cases a
  | app _ _ x y => intro e A q; cases q; exact fun u => u.elim (x rfl) (y rfl)
  | lam _ _ x y => intro e A q; cases q; exact fun u => u.elim (x rfl) (y rfl)
  | pi _ _ x y => intro e A q; cases q; exact fun u => u.elim (x rfl) (y rfl)
  | letE _ _ _ x y z => intro e A q; cases q; exact fun u => u.elim (x rfl) fun u => u.elim (y rfl) fun u => z rfl (Expr.Uses.subst u _ _)
  | conv _ _ x _ => intro e A q; cases q; exact x rfl
  | proj a => simp [plain] at a
  | bvar _ => intro e A q; cases q; exact id
  | sort _ => intro e A q; cases q; exact id
  | _ => intro e A q; cases q

/-- Each rule starts from a constant of the theory, and its result has only constants of the theory. -/
def Rooted (W : World) : Prop := ∀ r, W.rules r → ∃ d, leftHead r.left = some d ∧ W.constants d ≠ none ∧ ∀ c, W.constants c = none → ¬r.right.Uses (· = c)

theorem Assembled.rooted (h : Assembled W) : (∀ d, W.shapes d = none) ∧ Rooted W := by
  induction h with
  | bare => exact ⟨fun _ => rfl, fun _ q => q.elim⟩
  | @define W us c k x y t v _ fresh a _ _ ih =>
    refine ⟨ih.1, ?_⟩
    have old : ∀ {d}, (W.define c us x y).constants d = none → W.constants d = none := fun {d} q => by
      simp only [World.define, Env.add] at q
      split at q
      · cases q
      · exact q
    rintro r (q | rfl)
    · obtain ⟨d, a, b, e⟩ := ih.2 r q
      exact ⟨d, a, fun h => b (old h), fun c h => e c (old h)⟩
    · exact ⟨c, rfl, by simp [World.define, Env.add], fun d h => Judge.known ih.1 (old h) a.value rfl⟩
  | @declare W us c x l t _ fresh _ _ ih =>
    refine ⟨ih.1, fun r q => ?_⟩
    have old : ∀ {d}, (W.declare c us x).constants d = none → W.constants d = none := fun {d} q => by
      simp only [World.declare, Env.add] at q
      split at q
      · cases q
      · exact q
    obtain ⟨d, a, b, e⟩ := ih.2 r q
    exact ⟨d, a, fun h => b (old h), fun c h => e c (old h)⟩
  | @recur V cs _ el ih =>
    have same : ∀ {rs : List Rule} {V : World}, (V.computes rs).constants = V.constants ∧ (V.computes rs).shapes = V.shapes := fun {rs} => by
      induction rs with
      | nil => exact ⟨rfl, rfl⟩
      | cons r rs ih => intro V; exact ih (V := V.compute r)
    refine ⟨fun d => by rw [same.2]; exact ih.1 d, fun r q => ?_⟩
    rw [same.1]
    rcases computes_only q with q | q
    · exact ih.2 r q
    · obtain ⟨x, m, rfl⟩ := List.mem_map.1 q
      have good := el.good x m
      obtain ⟨_, k⟩ := good.grounded.recursor
      obtain ⟨_, kn, _⟩ := const_inv k
      exact ⟨x.recursor, good.grounded.head, by rw [kn]; simp, fun c h => Judge.known ih.1 h good.even.right rfl⟩

/-- A name that is new in `W` has no rule in a larger theory with the same rules. -/
theorem Rooted.fresh {V : World} (h : Rooted W) (same : ∀ r, V.rules r → W.rules r) {c} (new : W.constants c = none) : Inert V c ∧ Unspoken V c := by
  refine ⟨fun r q => ?_, fun r q => ?_⟩
  · obtain ⟨d, a, b, _⟩ := h r (same r q)
    exact ⟨d, a, by rintro rfl; exact b new⟩
  · obtain ⟨_, _, _, e⟩ := h r (same r q)
    exact e c new

/-- `B` is the type of a recursor after the shared arguments, for the family `h` with the type `m` and with the motive `f`. -/
def Tracked (W : World) (us : List Nat) (Rs : List Term) (n : Nat) (m h f B : Term) : Prop :=
  ∃ S G x y z U t, Laid W us Rs S G ∧ Sees S 0 m x ∧ Sees S 0 h y ∧ Sees S 0 f z ∧ Sees S 0 B U ∧ Types W us G x t ∧ Tracks n y z t U

/-- The product over the last variable keeps the relation. -/
theorem Tracked.close (sw : Sealed W) (me : Meant W us R) {Rs n m h f D b B} (e : Ending W us Rs (n + 1) m h) (vf : SeenIn W us Rs f) (q : m = .pi D b ∨ R m (.pi D b))
    (tw : Tracked W us (D :: Rs) n (b.fill [.free Rs.length D] 0) (.app h (.free Rs.length D)) (.app f (.free Rs.length D)) B) :
    Tracked W us Rs (n + 1) m h f (.pi D (B.bind Rs.length 1 0)) := by
  obtain ⟨S, G, x, y, i, g0, v, k, vh, _, _⟩ := e
  obtain ⟨_, _, z, g1, vf⟩ := vf
  obtain ⟨rfl, rfl⟩ := g0.unique g1
  have st := g0.standing sw
  obtain ⟨x', v', k', ty⟩ : ∃ x', Sees S 0 (.pi D b) x' ∧ Judge W us G (typed x' (.sort i)) ∧ Types W us G x x' := by
    rcases q with rfl | q
    · exact ⟨x, v, k, .refl _⟩
    · rw [me.rel] at q
      obtain ⟨x', w, s⟩ := q S G st x _ v k
      exact ⟨x', w, (s _ k).1, .step (.refl _) (s _ k).2⟩
  have tp := v'.top st.1 g0.none
  simp only [Term.top] at tp
  cases v' with
  | @pi _ _ _ A X sD sb =>
    obtain ⟨_, _, hD, hb⟩ := pi_inv k'
    obtain ⟨S', G', x2, y2, z2, T, t, g, w, wh, wf, wB, ty2, tw⟩ := tw
    obtain ⟨rfl, rfl⟩ := g.unique (g0.cons (by omega) sD hD)
    obtain rfl := w.unique (sb.open (D := D) (by omega) rfl)
    obtain rfl := wh.unique (.app (vh.grow (vh.top st.1 g0.none)) (.free (i := 0) (by simp [Scope.push])))
    obtain rfl := wf.unique (.app (vf.grow (vf.top st.1 g0.none)) (.free (i := 0) (by simp [Scope.push])))
    refine ⟨_, _, _, _, _, _, .pi A t, g0, v, vh, vf, .pi sD wB.close, ty.trans ?_, .more tw⟩
    clear tw
    induction ty2 with
    | refl => exact .refl _
    | step _ s ih => exact ih.step (.samePi (.refl hD) s)

theorem SeenIn.wide (sw : Sealed W) {Rs t} (h : SeenIn W us Rs t) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → SeenIn W us (Xs ++ Rs) t
  | [], _ => h
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, g, v⟩ := SeenIn.wide sw h (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      exact ⟨_, _, _, f'.cons lo sD hD, v.grow (v.top (f'.standing sw).1 f'.none)⟩

/-- The type that the kernel builds around `B`. -/
theorem Tracked.unrolls (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {L m0 Is m Rs h f} (u : Unrolls R L m0 Is m) (len : Rs.length = L) (vf : SeenIn W us Rs f) : ∀ {n B},
    Ending W us Rs (n + Is.length) m0 h → Tracked W us (Is.reverse ++ Rs) n m (applied h (locals L Is)) (applied f (locals L Is)) B →
    Tracked W us Rs (n + Is.length) m0 h f (telescope 6 L 0 Is (B.abs L Is.length)) := by
  subst len
  induction u with
  | nil => intro n B _ t; simpa [telescope, abs_zero, applied, locals] using t
  | @snoc Is m D b u' q ih =>
    intro n B e t
    have e' : Ending W us Rs (n + 1 + Is.length) m0 h := by simpa [Nat.add_assoc, Nat.add_comm 1] using e
    have p := Ending.unrolls sw inj me u' rfl e'
    have fr : ∃ S G, Laid W us (Is.reverse ++ Rs) S G := let ⟨S, G, _, _, _, f, _⟩ := p; ⟨S, G, f⟩
    have vfs : SeenIn W us (Is.reverse ++ Rs) (applied f (locals Rs.length Is)) := by
      refine (vf.wide sw fr).applied fun w mem => ?_
      obtain ⟨i, q, rfl⟩ := locals_mem mem
      refine seen_free fr ?_
      rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem q
    rw [locals_snoc, List.reverse_append] at t
    have c := Tracked.close (B := B) sw me p vfs q (by simpa [applied, Nat.add_comm] using t)
    have r := ih e' c
    rw [List.length_append, List.length_reverse, Nat.add_comm Is.length, abs_pi] at r
    rw [telescope_snoc, Nat.zero_add]
    simpa [binder, Nat.add_assoc, Nat.add_comm 1] using r

/-- The part of the type of a recursor after the shared arguments has the correct form. -/
theorem recursor_tracked (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {Rs m0 head Is m f} (e : Ending W us Rs Is.length m0 head) (vf : SeenIn W us Rs f)
    (u : Unrolls R Rs.length m0 Is m) : Tracked W us Rs Is.length m0 head f (telescope 6 Rs.length 0 (Is ++ [majorType Rs.length Is head])
      ((applied f (locals Rs.length (Is ++ [majorType Rs.length Is head]))).abs Rs.length (Is.length + 1))) := by
  have e0 := Ending.unrolls sw inj me u rfl (n := 0) (by simpa using e)
  obtain ⟨S, G, x, y, i, g, v, _, vh, _, t, a, b⟩ := e0
  cases b
  have fr : ∃ S G, Laid W us (Is.reverse ++ Rs) S G := ⟨S, G, g⟩
  have vfs : SeenIn W us (Is.reverse ++ Rs) (applied f (locals Rs.length Is)) := by
    refine (vf.wide sw fr).applied fun w mem => ?_
    obtain ⟨i, q, rfl⟩ := locals_mem mem
    refine seen_free fr ?_
    rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem q
  obtain ⟨_, _, z, g', vz⟩ := vfs
  obtain ⟨rfl, rfl⟩ := g.unique g'
  have st : Agrees W us _ _ := (g.standing sw).1
  have ll : (Is.reverse ++ Rs).length = Rs.length + Is.length := by simp [Nat.add_comm]
  have body : Sees (S.push (Rs.length + Is.length) (majorType Rs.length Is head)) 0
      (.app (applied f (locals Rs.length Is)) (.free (Rs.length + Is.length) (majorType Rs.length Is head))) (.app (z.lift 1 0) (.bvar 0)) :=
    .app (vz.grow (by have := vz.top st g.none; omega)) (.free (i := 0) (by simp [Scope.push]))
  have := Tracked.unrolls (n := 0) (B := .pi (majorType Rs.length Is head) ((Term.app (applied f (locals Rs.length Is))
      (.free (Rs.length + Is.length) (majorType Rs.length Is head))).bind (Rs.length + Is.length) 1 0)) sw inj me u rfl vf (by simpa using e)
    ⟨S, G, x, y, z, _, _, g, v, vh, vz, .pi vh body.close, a, .done⟩
  rw [abs_pi] at this
  rw [telescope_snoc, locals_snoc]
  simpa [binder, applied] using this

/-- The kernel can build a function type in two steps: first the last variables, then the first variables. -/
theorem telescope_split (L : Nat) (Xs : List Term) : ∀ (Zs : List Term) (B : Term), telescope 6 L 0 (Xs ++ Zs.reverse) (B.abs L (Xs.length + Zs.length)) =
    telescope 6 L 0 Xs ((telescope 6 (L + Xs.length) 0 Zs.reverse (B.abs (L + Xs.length) Zs.length)).abs L Xs.length)
  | [], B => by simp [telescope, abs_zero]
  | D :: Zs, B => by
    have ih := telescope_split L Xs Zs (.pi D (B.bind (L + (Xs.length + Zs.length)) 1 0))
    have a := abs_pi L (Xs.length + Zs.length) D B
    have b := abs_pi (L + Xs.length) Zs.length D B
    rw [Nat.add_assoc] at b
    rw [a, b] at ih
    rw [List.reverse_cons, ← List.append_assoc, telescope_snoc, telescope_snoc]
    simpa [binder, Nat.add_assoc] using ih

/-- A context of the kernel is a list of variables after the empty scope. -/
theorem Laid.lays {Rs S G} (h : Laid W us Rs S G) : ∃ As, Lays W us (fun _ => Option.none) [] 0 Rs.reverse As S G := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | @cons Rs S G D A l _ lo sD kD ih =>
    obtain ⟨As, b⟩ := ih
    have := b.snoc (by simpa using lo) sD kD
    simp only [List.length_reverse, Nat.zero_add] at this
    exact ⟨_, by rw [List.reverse_cons]; exact this⟩

theorem recursorType_split (Ts Is : List Term) (head : Term) (p : Nat) (M : Term) : recursorType Ts Is head p M =
    telescope 6 0 0 Ts ((telescope 6 Ts.length 0 (Is ++ [majorType Ts.length Is head])
      ((applied (.free p M) (locals Ts.length (Is ++ [majorType Ts.length Is head]))).abs Ts.length (Is.length + 1))).abs 0 Ts.length) := by
  have := telescope_split 0 Ts (Is ++ [majorType Ts.length Is head]).reverse (applied (.free p M) (locals Ts.length (Is ++ [majorType Ts.length Is head])))
  simpa [recursorType] using this

/-- The recursor `q` with the shared arguments has the type that `calls_fill` needs. `rt` is the type of `q` in the file. -/
theorem resumes (sw : Sealed W) (inj : Injective W us) (cons : Conservative W us) (me : Meant W us R) {l Ts Is m0 m head p M rt xr i} {q : Nat} {ls : List Level}
    (e : Ending W us Ts.reverse Is.length m0 head) (d : Drives W us l Ts.reverse Is.length m0 head (.free p M)) (u : Unrolls R Ts.length m0 Is m)
    (al : Alike W us (recursorType Ts Is head p M) rt) (vr : Sees (fun _ => none) 0 rt xr) (kr : Judge W us [] (typed xr (.sort i)))
    (kq : Judge W us [] (typed (.const q ls) xr)) :
    ∃ S G y f, Laid W us Ts.reverse S G ∧ Resumes W us l S G Is.length head (.free p M) (applied (.const (q : Int) ls) (locals 0 Ts)) y f (spread (.const q ls) Ts.length) ∧
      ∃ Y U, Judge W us [] (typed (.const q ls) (pis G.reverse U)) ∧ Tracks Is.length y f Y U := by
  have len : Ts.reverse.length = Ts.length := by simp
  obtain ⟨S, G, x, y, T, t, z, g, v, vh, vf, kf, ty, tw⟩ := id d
  obtain ⟨S1, G1, x1, y1, j, g1, v1, k1, vh1, kh1, _⟩ := id e
  obtain ⟨rfl, rfl⟩ := g.unique g1
  obtain rfl := v.unique v1
  obtain rfl := vh.unique vh1
  obtain ⟨S2, G2, x2, y2, z2, U, t2, g2, w, wh, wf, wB, ty2, tr⟩ := recursor_tracked sw inj me e ⟨S, G, z, g, vf⟩ (len ▸ u)
  obtain ⟨rfl, rfl⟩ := g.unique g2
  obtain rfl := v.unique w
  obtain rfl := vh.unique wh
  obtain rfl := vf.unique wf
  obtain ⟨As, bd⟩ := g.lays
  rw [List.reverse_reverse] at bd
  rw [len] at wB
  have whole := bd.telescope wB
  rw [← recursorType_split] at whole
  obtain ⟨_, _, _, _, f0, v0, k0⟩ := recursor_typed sw inj me e d u
  cases f0
  have es : Standing W us (fun _ => none) [] := empty_standing
  obtain rfl := v0.unique whole
  have eq := (Alike.at sw cons al _ _ es _ _ _ v0 vr k0 ⟨_, kr⟩).1
  have kc := (Types.step (.refl _) eq.symm).typed kq
  have k := bd.spread_typed sw kc
  have ctx := bd.context
  simp only [List.append_nil] at ctx
  have sp := (bd.spread_sees (t := .const (q : Int) ls) (.const q ls) (by simp [Term.top])).1
  exact ⟨S, G, y, z, g, ⟨_, _, _, _, vh, ty.typed kh1, vf, kf, tw, sp, k, ty2.typed kh1, tr⟩, _, _, by rw [ctx, List.reverse_reverse]; exact kc, tr⟩
end Lanoda.Shell
