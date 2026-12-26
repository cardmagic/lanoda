import Lanoda.Shell.Rooted
/-! The fields of a constructor in a rule and in a minor premise. The kernel opens the same type two times, with different numbers for the variables. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- Two terms that differ from `w` only in the form of their levels are equal to `w`, and they have a type. -/
theorem alikened_same (sw : Sealed W) (lw : Lawful W us) {G w y B} (sd : Lanoda.Full.Sound W us G) (k : Judge W us G (typed w B)) (a : Alikened y w) :
    Judge W us G (same w y B) ∧ Judge W us G (typed y B) := by
  have s := Judge.alikened sw lw k sd rfl a
  exact ⟨s, (s.regular sw lw sd).2.1⟩

/-- The two field lists have equal types, so they make two contexts that are equal in pairs. -/
theorem fields_lay (sw : Sealed W) (lw : Lawful W us) {S S' G L L' m0 m0' y y' w} (st : Standing W us S G) (st' : Standing W us S' G)
    (no : ∀ n, L ≤ n → S n = none) (no' : ∀ n, L' ≤ n → S' n = none) (v : Sees S 0 m0 y) (v' : Sees S' 0 m0' y') (a : Alikened y w) (a' : Alikened y' w)
    (k : ∃ B, Judge W us G (typed w B)) {Fs m} (h : Binders L m0 Fs m) : ∀ {Fs' m'}, Binders L' m0' Fs' m' → Fs'.length = Fs.length →
    ∃ As As' S1 S2 G1 G2 x x' w1, Lays W us S G L Fs As S1 G1 ∧ Lays W us S' G L' Fs' As' S2 G2 ∧ Swaps W us G1 G2 ∧ Swaps W us G2 G1 ∧
      Sees S1 0 m x ∧ Sees S2 0 m' x' ∧ Alikened x w1 ∧ Alikened x' w1 ∧ (∃ B, Judge W us G1 (typed w1 B)) ∧ y = pis As x ∧ y' = pis As' x' ∧
      ∀ (j : Nat) D D', Fs[j]? = some D → Fs'[j]? = some D' → ∃ i, S1 (L + j) = some (i, D) ∧ S2 (L' + j) = some (i, D') := by
  induction h with
  | nil =>
    intro Fs' m' h' len
    cases h' with
    | nil => exact ⟨[], [], S, S', G, G, y, y', w, .nil, .nil, .refl, .refl, v, v', a, a', k, rfl, rfl, by simp⟩
    | snoc => simp at len
  | @snoc Fs D b _ ih =>
    intro Fs' m' h' len
    cases h' with
    | nil => simp at len
    | @snoc Fs' D' b' h' =>
      have ln : Fs'.length = Fs.length := by simpa using len
      obtain ⟨As, As', S1, S2, G1, G2, x, x', w1, bd, bd', p, q, z, z', c, c', ⟨B, kw⟩, e, e', al⟩ := ih h' ln
      have t1 := bd.standing sw st
      have t2 := bd'.standing sw st'
      have n1 := bd.none no
      have n2 := bd'.none no'
      have o1 := z.top t1.1 n1
      have o2 := z'.top t2.1 n2
      simp only [Term.top] at o1 o2
      cases z with
      | @pi _ _ _ A X sD sb =>
        cases z' with
        | @pi _ _ _ A' X' sD' sb' =>
          cases c with
          | @pi _ A0 _ X0 cA cX =>
            cases c' with
            | pi cA' cX' =>
              obtain ⟨i, _, kA, kX⟩ := pi_inv kw
              obtain ⟨s, kA1⟩ := alikened_same sw lw t1.2.1 kA cA
              obtain ⟨s', kA2⟩ := alikened_same sw lw t1.2.1 kA cA'
              have r := s'.symm.trans s
              refine ⟨As ++ [A], As' ++ [A'], _, _, _, _, X, X', X0, bd.snoc (by omega) sD kA1, bd'.snoc (by omega) sD' (Judge.swaps sw kA2 p),
                .swap p (Judge.swaps sw r p), .swap q r.symm, sb.open (D := D) (by omega) rfl, sb'.open (D := D') (by omega) rfl, cX, cX',
                ⟨_, Judge.swaps sw kX (.swap .refl s.symm)⟩, by rw [pis_snoc]; exact e, by rw [pis_snoc]; exact e', ?_⟩
              intro j E E' h1 h2
              by_cases lt : j < Fs.length
              · rw [List.getElem?_append_left lt] at h1
                rw [List.getElem?_append_left (by omega)] at h2
                obtain ⟨i, u1, u2⟩ := al j E E' h1 h2
                refine ⟨i + 1, ?_, ?_⟩
                · simp only [Scope.push]
                  rw [ite_eq_right (by omega), ite_eq_left (by omega), u1]; rfl
                · simp only [Scope.push]
                  rw [ite_eq_right (by omega), ite_eq_left (by omega), u2]; rfl
              · have bound := (List.getElem?_eq_some_iff.1 h1).1
                simp only [List.length_append, List.length_singleton] at bound
                obtain rfl : j = Fs.length := by omega
                rw [List.getElem?_append_right (by omega)] at h1
                rw [List.getElem?_append_right (by omega)] at h2
                simp [ln] at h1 h2
                subst h1 h2
                exact ⟨0, by simp [Scope.push], by simp [Scope.push, ln]⟩

theorem Sees.within {S S' : Scope} (sub : ∀ n q, S n = some q → S' n = some q) {k t x} (h : Sees S k t x) : Sees S' k t x := by
  induction h with
  | var q => exact .var q
  | free q => exact .free (sub _ _ q)
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app _ _ a b => exact .app a b
  | lam _ _ a b => exact .lam a b
  | pi _ _ a b => exact .pi a b
  | letE _ _ _ a b c => exact .letE a b c
  | proj c i _ a => exact .proj c i a
  | natural n l r => exact .natural n l r

theorem Scope.below_within (S : Scope) (L : Nat) : ∀ n q, S.below L n = some q → S n = some q := by
  intro n q e
  simp only [Scope.below] at e
  split at e
  · exact e
  · cases e

/-- The facts about a recursor stay true after more variables. -/
theorem Resumes.raise (sw : Sealed W) {l S G n h M q y f r L Is As S' G'} (e : Resumes W us l S G n h M q y f r) (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none)
    (bd : Lays W us S G L Is As S' G') : Resumes W us l S' G' n h M q (y.lift Is.length 0) (f.lift Is.length 0) (r.lift Is.length 0) := by
  obtain ⟨Y, T, Y', U, a, b, c, d, e, g, h, i, j⟩ := e
  exact ⟨_, _, _, _, bd.keeps a (a.top st.1 no), bd.weaken sw b, bd.keeps c (c.top st.1 no), bd.weaken sw d, e.raise _, bd.keeps g (g.top st.1 no), bd.weaken sw h,
    bd.weaken sw i, j.raise _⟩

/-- A family and its motive are also in the smaller scope of a minor premise. -/
theorem Resumes.paired {l S G n h M q y f r L} (e : Resumes W us l S G n h M q y f r) (lh : h.top ≤ L) (lM : M.top ≤ L) : Paired3 W us l (S.below L) G n h M y f :=
  let ⟨_, _, _, _, a, b, c, d, e, _⟩ := e
  ⟨_, _, Sees.restrict a lh, b, Sees.restrict c lM, d, e⟩

theorem Paired3.raise (sw : Sealed W) {l S G n h M y f L Is As S' G'} (e : Paired3 W us l S G n h M y f) (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none)
    (bd : Lays W us S G L Is As S' G') : Paired3 W us l S' G' n h M (y.lift Is.length 0) (f.lift Is.length 0) :=
  let ⟨_, _, a, b, c, d, e⟩ := e
  ⟨_, _, bd.keeps a (a.top st.1 no), bd.weaken sw b, bd.keeps c (c.top st.1 no), bd.weaken sw d, e.raise _⟩

theorem Household.raise {C : Int → Prop} {types pc : Nat} {c : Nat → Nat} {y : Nat → Expr} (h : Household W us C types pc c y) (m : Nat) :
    Household W us C types pc c fun k => (y k).lift m 0 := by
  refine ⟨fun k lt => ?_, h.apart, h.current, h.small, h.inert, h.unspoken⟩
  obtain ⟨ls, ps, e, len⟩ := h.shape k lt
  exact ⟨ls, ps.map (·.lift m 0), by rw [e, lift_apps]; rfl, by simpa using len⟩

/-- The variables of the opened binders are the first variables of the new context. -/
theorem Lays.inner {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ (j i : Nat) D, j < Is.length → S' (L + j) = some (i, D) → i < Is.length := by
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

/-- The value that the kernel builds for a rule has the type that the minor premise gives. `T0` has the variables before the minor premise, and `Ts` has all
shared variables. The type of the value is the motive applied to the indices and to the constructor with the fields. -/
theorem rule_right (sep : Separate W us) (pre : Present W us) {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R}
    (lw : Lawful W us) {z z' : State} (cz : Current z' = Current z) (iz : z'.array "inductiveIndices" = z.array "inductiveIndices") {types pc : Nat} {c : Nat → Nat} {y f r : Nat → Expr} (hh : Household W us (Current z) types pc c y)
    {Hs Ts T0 Rest Fs Fs' cs ls P P0 l' S G Hy m0 m0' x0 x0' w0 m p ws vs k ks M Mo q f0 g} (ht : Hs.length = types) (split : Ts = T0 ++ Rest)
    (st : Standing W us S G) (no : ∀ n, Ts.length ≤ n → S n = none)
    (motives : ∀ (k : Nat) h, Hs[k]? = some h → ∃ (n : Nat) (M : Term), z.array "inductiveIndices" h.1 = (n : Int) ∧ T0[P0 + k]? = some M ∧ h.2.top ≤ T0.length ∧
      Resumes W us l' S G n h.2 (.free (P0 + k) M) (applied (.const (z.array "recursorName" k) ls) (locals 0 Ts)) (y k) (f k) (r k))
    (v : Sees S 0 m0 x0) (v' : Sees S 0 m0' x0') (low : m0'.top ≤ T0.length) (a : Alikened x0 w0) (a' : Alikened x0' w0) (kw : ∃ B, Judge W us G (typed w0 B))
    (bi : Binders Ts.length m0 Fs m) (bi' : Binders T0.length m0' Fs' (applied p ws)) (len : Fs'.length = Fs.length)
    (prem : Premises (typing sw inj uniq cons R me) z' Hs P0 T0 Fs' Fs'.length Hy) (calls : Calls (typing sw inj uniq cons R me) z Hs ls Ts Fs Fs.length cs)
    (place : ∃ i, S P = some (i, M)) (shape : M = minorType T0.length Fs' Hy ws vs (.free q Mo) k ks)
    (vq : Sees S 0 (.free q Mo) f0) (lq : q < T0.length) (vg : Sees S 0 (made k ks vs vs.length) g) (lg : (made k ks vs vs.length).top ≤ T0.length) :
    ∃ As S1 G1 x es' v, Lays W us S G Ts.length Fs As S1 G1 ∧ Sees S1 0 m x ∧ x0 = pis As x ∧ es'.length = ws.length ∧ (∃ h w1, Alikened x w1 ∧ Alikened (apps h es') w1 ∧ ∃ B, Judge W us G1 (typed w1 B)) ∧
      Sees S1 0 (applied (applied (.free P M) (locals Ts.length Fs)) cs) v ∧
      Judge W us G1 (typed v (.app (apps (f0.lift Fs.length 0) es') (spread g Fs.length))) ∧
      ∃ i rs, v = apps (spread (.bvar i) Fs.length) rs ∧ ∀ e ∈ rs, Recalls (Indexed z Hs) types Fs.length (fun k => (r k).lift Fs.length 0) e := by
  have stb := st.below T0.length
  have nob := Scope.below_none (S := S) (L := T0.length)
  obtain ⟨As, As', S1, S2, G1, G2, x, x', w1, bd, bd', p1, p2, z1, z2, c1, c2, k1, e1, e2, al⟩ :=
    fields_lay sw lw st stb no nob v (Sees.restrict v' low) a a' kw bi bi' len
  have t1 := bd.standing sw st
  have t2 := bd'.standing sw stb
  have n1 := bd.none no
  have n2 := bd'.none nob
  have l0 : (T0 ++ Fs').length = T0.length + Fs'.length := List.length_append
  have l1 : (Ts ++ Fs).length = Ts.length + Fs.length := List.length_append
  have inside : ∀ {j M}, T0[j]? = some M → j < T0.length := fun q => (List.getElem?_eq_some_iff.1 q).1
  obtain ⟨Bs, S3, G3, Es, bd3, ar, ga⟩ := premises_open (y := fun k => (y k).lift Fs'.length 0) (f := fun k => (f k).lift Fs'.length 0) (l' := l') lw t2 (by rw [l0]; exact n2)
    (fun j D qj => by
      have lt := (List.getElem?_eq_some_iff.1 qj).1
      obtain ⟨i, _, b⟩ := al j _ D (List.getElem?_eq_getElem (by omega)) qj
      exact ⟨i, b⟩)
    (fun k h M qk qM => by
      obtain ⟨n, M', ic, qM', lh, rs⟩ := motives k h qk
      obtain rfl := Option.some.inj (qM.symm.trans qM')
      exact ⟨n, by rw [iz]; exact ic, (rs.paired lh (by have := inside qM; simp only [Term.top]; omega)).raise sw stb nob bd'⟩) prem
  obtain ⟨h, es', rfl, _, ves⟩ := Sees.applied z2
  have le : es'.length = ws.length := by rw [← ves.length, List.length_reverse]
  have vq2 := bd'.keeps (Sees.restrict (L := T0.length) vq (by simp only [Term.top]; omega)) (by simp only [Term.top]; omega)
  have va := ves.apply vq2
  rw [List.reverse_reverse] at va
  have body := Sees.app va (bd'.spread_sees (Sees.restrict vg lg) lg).1
  have whole := bd'.telescope (bd3.telescope (bd3.keeps body (by rw [l0]; exact body.top t2.1 n2)))
  rw [ar, l0] at whole
  have sp := telescope_split T0.length Fs' Hy.reverse (Term.app (applied (.free q Mo) ws) (applied (made k ks vs vs.length) (locals T0.length Fs')))
  rw [List.reverse_reverse, List.length_reverse] at sp
  rw [← sp, ← List.length_append, ← minorType, ← shape] at whole
  obtain ⟨i, place⟩ := place
  obtain ⟨X, _, vM, _, vb, kb⟩ := st.free place
  obtain rfl := vM.unique (Sees.within (Scope.below_within S _) whole)
  obtain ⟨rs, vr, fl, recalls⟩ := calls_fill sep pre lw (hh.raise Fs.length) (f := fun k => (f k).lift Fs.length 0) (r := fun k => (r k).lift Fs.length 0) (P := P0) (l' := l') ht t1 t2 p2 p1
    (by rw [l1]; exact n1) (L := (T0 ++ Fs').length) (by rw [l0]; exact n2) al
    (fun k h qk => by
      obtain ⟨n, M', ic, _, _, rs⟩ := motives k h qk
      exact ⟨n, M', ic, rs.raise sw st no bd⟩) bd.inner (by rw [← len, ← ht, ← cz]; exact ga) calls
  obtain ⟨u, vu, ku, eu⟩ := value_fits (sw := sw) st no bd ⟨_, _, _, len, bd'⟩ rfl p2 vb kb vr fl
  exact ⟨As, S1, G1, x, es', u, bd, z1, e1, le, ⟨h, w1, c1, c2, k1⟩, vu, by rw [← len]; exact ku, i, rs, eu, recalls⟩

/-- Two applications that differ from the same term only in the form of their levels have equal heads and equal arguments. -/
theorem alikened_spine (sw : Sealed W) (lw : Lawful W us) {G B w} (sd : Lanoda.Full.Sound W us G) (kw : Judge W us G (typed w B)) :
    ∀ {es es' : List Expr} {h h'}, es.length = es'.length → Alikened (apps h es) w → Alikened (apps h' es') w →
      (∃ k A, Judge W us G (typed k A) ∧ Alikened h k ∧ Alikened h' k) ∧ Matching W us G es es'
  | [], [], _, _, _, a, a' => ⟨⟨w, B, kw, a, a'⟩, .nil⟩
  | [], _ :: _, _, _, l, _, _ => by simp at l
  | _ :: _, [], _, _, l, _, _ => by simp at l
  | e :: es, e' :: es', h, h', l, a, a' => by
    obtain ⟨⟨k, A, kk, b, b'⟩, mt⟩ := alikened_spine sw lw sd kw (es := es) (es' := es') (h := .app h e) (h' := .app h' e') (by simpa using l) a a'
    cases b with
    | app b1 b2 =>
      cases b' with
      | app b3 b4 =>
        obtain ⟨A1, B1, kf, ka, _⟩ := app_inv kk
        exact ⟨⟨_, _, kf, b1, b3⟩, .cons ((alikened_same sw lw sd ka b2).1.symm.trans (alikened_same sw lw sd ka b4).1) mt⟩

/-- The two sides of a rule have the same type. The left side is the recursor `r fam` with the indices `es` and the constructor `g` with the fields. -/
theorem rule_even (sep : Separate W us) (pre : Present W us) {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R}
    (lw : Lawful W us) {z z' : State} (cz : Current z' = Current z) (iz : z'.array "inductiveIndices" = z.array "inductiveIndices") {types pc : Nat} {c : Nat → Nat} {y f r : Nat → Expr} (hh : Household W us (Current z) types pc c y)
    {Hs Ts T0 Rest Fs Fs' cs ls P P0 l' S G Hy m0 m0' x0 x0' w0 p ws p' ws' vs k ks M Mo fam hd g} (ht : Hs.length = types) (split : Ts = T0 ++ Rest)
    (st : Standing W us S G) (no : ∀ n, Ts.length ≤ n → S n = none)
    (motives : ∀ (k : Nat) h, Hs[k]? = some h → ∃ (n : Nat) (M : Term), z.array "inductiveIndices" h.1 = (n : Int) ∧ T0[P0 + k]? = some M ∧ h.2.top ≤ T0.length ∧
      Resumes W us l' S G n h.2 (.free (P0 + k) M) (applied (.const (z.array "recursorName" k) ls) (locals 0 Ts)) (y k) (f k) (r k))
    (v : Sees S 0 m0 x0) (v' : Sees S 0 m0' x0') (low : m0'.top ≤ T0.length) (a : Alikened x0 w0) (a' : Alikened x0' w0) (kw : ∃ B, Judge W us G (typed w0 B))
    (bi : Binders Ts.length m0 Fs (applied p ws)) (bi' : Binders T0.length m0' Fs' (applied p' ws')) (len : Fs'.length = Fs.length)
    (prem : Premises (typing sw inj uniq cons R me) z' Hs P0 T0 Fs' Fs'.length Hy) (calls : Calls (typing sw inj uniq cons R me) z Hs ls Ts Fs Fs.length cs)
    (place : ∃ i, S P = some (i, M)) (shape : M = minorType T0.length Fs' Hy ws' vs (.free (P0 + fam) Mo) k ks)
    (qh : Hs[fam]? = some hd) (qM : T0[P0 + fam]? = some Mo) (count : z.array "inductiveIndices" hd.1 = ws.length) (count' : z.array "inductiveIndices" hd.1 = ws'.length)
    (vg : Sees S 0 (made k ks vs vs.length) g) (lg : (made k ks vs vs.length).top ≤ T0.length) (kg : Judge W us G (typed g x0))
    (head : ∀ {As S1 G1 hx B}, Lays W us S G Ts.length Fs As S1 G1 → Sees S1 0 p hx → Judge W us G1 (typed hx B) →
      ∃ A, Judge W us G1 (same hx ((y fam).lift Fs.length 0) A)) :
    ∃ As S1 G1 es v, Lays W us S G Ts.length Fs As S1 G1 ∧ SeesAll S1 ws.reverse es ∧
      Sees S1 0 (applied (applied (.free P M) (locals Ts.length Fs)) cs) v ∧
      Judge W us G1 (typed (apps ((r fam).lift Fs.length 0) (es ++ [spread g Fs.length])) (apps ((f fam).lift Fs.length 0) (es ++ [spread g Fs.length]))) ∧
      Judge W us G1 (typed v (apps ((f fam).lift Fs.length 0) (es ++ [spread g Fs.length]))) ∧ (∃ x, Sees S1 0 (applied p ws) x ∧ x0 = pis As x) ∧
      Judge W us G1 (typed (apps ((f fam).lift Fs.length 0) (es ++ [spread g Fs.length])) (.sort l')) ∧
      ∃ i rs, v = apps (spread (.bvar i) Fs.length) rs ∧ ∀ e ∈ rs, Recalls (Indexed z Hs) types Fs.length (fun k => (r k).lift Fs.length 0) e := by
  obtain ⟨n, M1, ic, qM1, _, rs⟩ := motives fam hd qh
  obtain rfl := Option.some.inj (qM.symm.trans qM1)
  have lq := (List.getElem?_eq_some_iff.1 qM).1
  have vf : Sees S 0 (.free (P0 + fam) Mo) (f fam) := let ⟨_, _, _, _, _, _, v, _⟩ := rs; v
  obtain ⟨As, S1, G1, x, es', u, bd, z1, e1, le, ⟨h', w1, c1, c2, ⟨B, kw1⟩⟩, vu, ku, form⟩ :=
    rule_right sep pre lw cz iz hh ht split st no motives v v' low a a' kw bi bi' len prem calls place shape vf lq vg lg
  obtain ⟨hx, es, rfl, vh, ves⟩ := Sees.applied z1
  have l1 : es.length = ws.length := by rw [← ves.length, List.length_reverse]
  have sd := (bd.standing sw st).2.1
  obtain ⟨_, mt⟩ := alikened_spine sw lw sd kw1 (by omega) c1 c2
  obtain ⟨_, kx⟩ := alikened_same sw lw sd kw1 c1
  obtain ⟨X, khx⟩ := apps_head kx
  obtain ⟨A, sh⟩ := head bd vh khx
  have sx := same_spine inj uniq sw lw sd sh kx
  have ky := (sx.regular sw lw sd).2.1
  have kg1 := bd.spread_typed sw (e1 ▸ kg)
  obtain ⟨_, kxs⟩ := kg1.regular sw lw sd
  have kg2 := (Types.step (.refl _) ((uniq sd (sx.regular sw lw sd).1 kxs).same sx)).typed kg1
  obtain ⟨_, _, _, _, _, kY, _, kf, tw, _, kr, ky', tr⟩ := rs.raise sw st no bd
  have top := (Twin.spine inj uniq sd tw (by omega) kY kf ky).app kg2
  simp only [Expr.subst] at top
  rw [← apps_snoc] at top
  have left := Tracks.spine inj uniq sd tr (by omega) ky' kr ky kg2
  obtain ⟨_, kt⟩ := left.regular sw lw sd
  have eq := Matching.motive sw lw inj uniq (ps := []) (qs := []) sd rfl mt kt
  refine ⟨As, S1, G1, es, u, bd, ves, vu, left, ?_, ⟨_, z1, e1⟩, top, form⟩
  rw [← apps_snoc] at ku
  exact (Types.step (.refl _) eq.symm).typed ku

theorem Lays.laid {Rs S G} (f : Laid W us Rs S G) {Is As S' G'} (h : Lays W us S G Rs.length Is As S' G') : Laid W us (Is.reverse ++ Rs) S' G' := by
  induction h with
  | nil => simpa using f
  | @snoc Is As S' G' D A l _ lo sD kD ih =>
    have e : (Is.reverse ++ Rs).length = Rs.length + Is.length := by simp [Nat.add_comm]
    have := ih.cons (by rw [e]; exact lo) sD kD
    rw [e] at this
    simpa using this

/-- The left side of the rule for a constructor: the recursor `q` with the shared variables, the indices `ws`, and the constructor with the fields. -/
def ruleHead (Ts Fs ws vs : List Term) (q k : Int) (ls ks : List Level) : Term :=
  telescope 5 0 0 (Ts ++ Fs) ((Term.app (applied (applied (.const q ls) (locals 0 Ts)) ws) (applied (made k ks vs vs.length) (locals Ts.length Fs))).abs 0 (Ts ++ Fs).length)
end Lanoda.Shell
