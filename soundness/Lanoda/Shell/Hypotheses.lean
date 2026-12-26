import Lanoda.Shell.Arrows
/-! The meaning of the induction hypotheses in a minor premise. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem Twin.raise {l n y t T} (h : Twin l n y t T) : ∀ m, Twin l n (y.lift m 0) (t.lift m 0) (T.lift m 0)
  | 0 => by simpa [Expr.lift_zero] using h
  | m + 1 => by
    have := (Twin.raise h m).lift 0
    simpa [Expr.lift_merge _ m 1 0 0 (by omega) (by omega)] using this

/-- The family `h` and its motive `M` in the scope. The motive has the type that belongs to the family. -/
def Paired3 (W : World) (us : List Nat) (l : Level) (S : Scope) (G : List Expr) (n : Nat) (h M : Term) (y f : Expr) : Prop :=
  ∃ Y T, Sees S 0 h y ∧ Judge W us G (typed y Y) ∧ Sees S 0 M f ∧ Judge W us G (typed f T) ∧ Twin l n y Y T

/-- The type of the hypothesis for the field `b`. The field has the domains `As` and ends in a family with the indices `es`. -/
def hypothesis (As : List Expr) (f : Expr) (es : List Expr) (b : Expr) : Expr :=
  pis As (apps (f.lift As.length 0) (es ++ [spread b As.length]))

/-- What the kernel found for the first `j` fields. `Es` has the types of the hypotheses. -/
inductive Gathered (W : World) (us : List Nat) (R : Setting) (C : Int → Prop) (S : Scope) (G : List Expr) (L types : Nat) (y f : Nat → Expr) (B : Nat) (Fs : List Term) :
    Nat → List Expr → Prop
  | nil : Gathered W us R C S G L types y f B Fs 0 []
  | absent {j Es D N} : Gathered W us R C S G L types y f B Fs j Es → Fs[j]? = some D → L ≤ N → Absent R C N D → Gathered W us R C S G L types y f B Fs (j + 1) Es
  | recursive {j Es D x b k As es i l} : Gathered W us R C S G L types y f B Fs j Es → Fs[j]? = some D → k < types → Sees S 0 D x → Judge W us G (typed x (.sort l)) →
      Sees S 0 (.free (B + j) D) b → Judge W us G (typed b x) → Judge W us G (typed (pis As (apps ((y k).lift As.length 0) es)) (.sort i)) →
      Types W us G x (pis As (apps ((y k).lift As.length 0) es)) → Gathered W us R C S G L types y f B Fs (j + 1) (Es ++ [hypothesis As (f k) es b])

theorem arrows_snoc (e x) : ∀ es, arrows (es ++ [e]) x = arrows es (.pi e (x.lift 1 0))
  | [] => rfl
  | a :: es => by simp only [List.cons_append, arrows, arrows_snoc e x es]

/-- A variable of the scope has its type. -/
theorem Standing.free {S G n i D} (st : Standing W us S G) (q : S n = some (i, D)) : ∃ x l, Sees S 0 D x ∧ Judge W us G (typed x (.sort l)) ∧
    Sees S 0 (.free n D) (.bvar i) ∧ Judge W us G (typed (.bvar i) x) := by
  obtain ⟨_, A, l, a, b, c⟩ := st.1 q
  exact ⟨_, l, b, c, by simpa using Sees.free (k := 0) q, .bvar a⟩

/-- The hypothesis for one field, and what it means in the theory. -/
theorem hypothesis_opens (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (me : Meant W us R) {C : Int → Prop}
    {S G N D Is p ws x i l b g h y f M n l'} (st : Standing W us S G) (no : ∀ n, N ≤ n → S n = none) (v : Sees S 0 D x) (k : Judge W us G (typed x (.sort l)))
    (vb : Sees S 0 g b) (kb : Judge W us G (typed b x)) (mo : Paired3 W us l' S G n h M y f) (len : ws.length = n)
    (po : Positive R C N D Is (applied p ws)) (eq : p = h ∨ Alike W us p h) (ei : i = Is.length) :
    ∃ As es a c, As.length = i ∧ Types W us G x (pis As (apps (y.lift As.length 0) es)) ∧ Judge W us G (typed (pis As (apps (y.lift As.length 0) es)) (.sort a)) ∧
      Sees S 0 (hypothesisType N g Is ws M) (hypothesis As f es b) ∧ Judge W us G (typed (hypothesis As f es b) (.sort c)) := by
  subst ei
  obtain ⟨Y, T, vh, ky, vM, kf, tw⟩ := mo
  obtain ⟨As, S', G', es, i, bd, al, ka, t, kg⟩ := field_opens sw lw inj uniq cons me st no v k kb vh ky po eq
  have st' := bd.standing sw st
  have tM := vM.top st.1 no
  have len' : es.length = n := by rw [← al.length, List.length_reverse, len]
  have sp := Twin.spine inj uniq st'.2.1 (tw.raise Is.length) len' (bd.weaken sw ky) (bd.weaken sw kf) ka
  have ks := sp.app kg
  simp only [Expr.subst] at ks
  have vs := al.apply (bd.keeps vM tM)
  rw [List.reverse_reverse] at vs
  have vt := bd.telescope (.app vs (bd.spread_sees vb (vb.top st.1 no)).1)
  obtain ⟨c, kc⟩ := bd.product ks
  obtain ⟨a, kt⟩ := bd.product ka
  have la := bd.length
  refine ⟨As, es, a, c, la, by rw [la]; exact t, by rw [la]; exact kt, ?_, ?_⟩
  · rw [hypothesis, la, apps_snoc]; exact vt
  · rw [hypothesis, la, apps_snoc]; exact kc

/-- The hypotheses of a minor premise make a function type without dependencies. -/
theorem premises_open {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} (lw : Lawful W us) {z : State} {Hs P Ts Fs j Hy S G l'}
    {y f : Nat → Expr} (st : Standing W us S G) (no : ∀ n, (Ts ++ Fs).length ≤ n → S n = none)
    (fields : ∀ (j : Nat) D, Fs[j]? = some D → ∃ i, S (Ts.length + j) = some (i, D))
    (motives : ∀ (k : Nat) h M, Hs[k]? = some h → Ts[P + k]? = some M → ∃ n : Nat, z.array "inductiveIndices" h.1 = (n : Int) ∧ Paired3 W us l' S G n h.2 (.free (P + k) M) (y k) (f k))
    (h : Premises (typing sw inj uniq cons R me) z Hs P Ts Fs j Hy) :
    ∃ As S' G' Es, Lays W us S G (Ts ++ Fs).length Hy As S' G' ∧ (∀ X : Expr, pis As (X.lift Hy.length 0) = arrows Es X) ∧
      Gathered W us R (Current z) S G (Ts ++ Fs).length Hs.length y f Ts.length Fs j Es := by
  induction h with
  | nil => exact ⟨[], S, G, [], .nil, fun X => by simp [pis, arrows, Expr.lift_zero], .nil⟩
  | absent _ q ab ih =>
    obtain ⟨As, S', G', Es, a, b, c⟩ := ih
    exact ⟨As, S', G', Es, a, b, c.absent q (by simp) ab⟩
  | @recursive j Hy D Is m k ws M _ qD po ta qM ih =>
    obtain ⟨As, S', G', Es, bd, ar, fo⟩ := ih
    obtain ⟨p, rfl, pe⟩ := ta.whole
    have qk : Hs[k]? = some (Hs[k]'ta.place) := List.getElem?_eq_getElem ta.place
    obtain ⟨n, ic, mo⟩ := motives k _ M qk qM
    obtain ⟨i, qi⟩ := fields j D qD
    obtain ⟨x, l, vx, kx, vb, kb⟩ := st.free qi
    have no' : ∀ n, (Ts ++ Fs ++ Hy).length ≤ n → S n = none := fun n q => no n (by simp only [List.length_append] at q ⊢; omega)
    obtain ⟨Bs, es, a, c, _, t, kt, vH, kH⟩ := hypothesis_opens sw lw inj uniq cons me st no' vx kx vb kb mo (by have := ta.count; omega) po pe rfl
    have tH := vH.top st.1 no
    have ll : (Ts ++ Fs ++ Hy).length = (Ts ++ Fs).length + Hy.length := List.length_append
    refine ⟨_, _, _, Es ++ [hypothesis Bs (f k) es (.bvar i)], bd.snoc (by omega) (bd.keeps vH tH) (bd.weaken sw kH), fun X => ?_, fo.recursive qD ta.place vx kx vb kb kt t⟩
    rw [pis_snoc, arrows_snoc, ← ar, List.length_append, List.length_singleton]
    have one : (X.lift 1 0).lift Hy.length 1 = X.lift (Hy.length + 1) 0 := by
      have a := Expr.lift_lift X 1 Hy.length 0 0 (by omega)
      rw [Nat.zero_add] at a
      rw [a, Expr.lift_merge _ _ _ 0 0 (by omega) (by omega)]
    simp only [Expr.lift, Nat.zero_add, one]

theorem Tracks.lift {n y f t u} (h : Tracks n y f t u) : ∀ k, Tracks n (y.lift 1 k) (f.lift 1 k) (t.lift 1 k) (u.lift 1 k) := by
  induction h with
  | @done y f i =>
    intro k
    have e : (f.lift 1 0).lift 1 (k + 1) = (f.lift 1 k).lift 1 0 := Expr.lift_lift f 1 1 0 k (by omega)
    simpa [Expr.lift, e] using Tracks.done (y := y.lift 1 k) (f := f.lift 1 k) (i := i)
  | @more n y f A B U _ ih =>
    intro k
    refine .more ?_
    have e : ∀ x : Expr, (x.lift 1 0).lift 1 (k + 1) = (x.lift 1 k).lift 1 0 := fun x => Expr.lift_lift x 1 1 0 k (by omega)
    simpa [Expr.lift, e] using ih (k + 1)

theorem Tracks.raise {n y f t u} (h : Tracks n y f t u) : ∀ m, Tracks n (y.lift m 0) (f.lift m 0) (t.lift m 0) (u.lift m 0)
  | 0 => by simpa [Expr.lift_zero] using h
  | m + 1 => by
    have := (Tracks.raise h m).lift 0
    simpa [Expr.lift_merge _ m 1 0 0 (by omega) (by omega)] using this

/-- The families of the group in the theory. The family `k` is the constant `c k` with the parameters `ps k`, and `f k` is its motive. -/
structure Household (W : World) (us : List Nat) (C : Int → Prop) (types pc : Nat) (c : Nat → Nat) (y : Nat → Expr) : Prop where
  shape : ∀ k, k < types → ∃ ls ps, y k = apps (.const (c k) ls) ps ∧ ps.length = pc
  apart : ∀ i j, i < types → j < types → c i = c j → i = j
  current : ∀ k, k < types → C (c k)
  small : ∀ k, k < types → c k < 2 ^ 64
  inert : ∀ k, k < types → Inert W (c k)
  unspoken : ∀ k, k < types → Unspoken W (c k)

/-- What the theory knows about the recursor of a family in the context of a rule. `r` is the recursor after the shared arguments. -/
def Resumes (W : World) (us : List Nat) (l : Level) (S : Scope) (G : List Expr) (n : Nat) (h M q : Term) (y f r : Expr) : Prop :=
  ∃ Y T Y' U, Sees S 0 h y ∧ Judge W us G (typed y Y) ∧ Sees S 0 M f ∧ Judge W us G (typed f T) ∧ Twin l n y Y T ∧
    Sees S 0 q r ∧ Judge W us G (typed r U) ∧ Judge W us G (typed y Y') ∧ Tracks n y f Y' U

theorem Types.swaps (sw : Sealed W) {G H A B} (h : Types W us G A B) (s : Swaps W us G H) : Types W us H A B := by
  induction h with
  | refl => exact .refl _
  | step _ e ih => exact ih.step (Judge.swaps sw e s)

/-- A recursive call has the type of the hypothesis that the kernel built for the same field in the minor premise. -/
theorem call_opens (sep : Separate W us) (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (me : Meant W us R)
    {C : Int → Prop} {types pc : Nat} {c : Nat → Nat} {y f r : Nat → Expr} (hh : Household W us C types pc c y)
    {S G N D Is p ws x l b h M n l' Ts g} {q : Int} {ls : List Level} {j k : Nat} {Bs bs : List Expr} (lj : j < types) (lk : k < types)
    (st : Standing W us S G) (no : ∀ n, N ≤ n → S n = none) (v : Sees S 0 D x) (kx : Judge W us G (typed x (.sort l)))
    (vb : Sees S 0 g b) (kb : Judge W us G (typed b x)) (mo : Resumes W us l' S G n h M (applied (.const q ls) (locals 0 Ts)) (y j) (f j) (r j)) (len : ws.length = n)
    (po : Positive R C N D Is (applied p ws)) (eq : p = h ∨ Alike W us p h)
    (other : Types W us G x (pis Bs (apps ((y k).lift Bs.length 0) bs))) :
    j = k ∧ ∃ v, Sees S 0 (recursiveCall N g Is ws Ts q ls) v ∧ Judge W us G (typed v (hypothesis Bs (f k) bs b)) ∧
      ∃ As es, es.length = n ∧ v = funs As (apps ((r j).lift As.length 0) (es ++ [spread b As.length])) := by
  obtain ⟨Y, T, Y', U, vh, ky, vM, kf, tw, vr, kr, ky', tr⟩ := mo
  obtain ⟨As, S', G', es, i, bd, al, ka, t, kg⟩ := field_opens sw lw inj uniq cons me st no v kx kb vh ky po eq
  have st' := bd.standing sw st
  have la := bd.length
  have len' : es.length = n := by rw [← al.length, List.length_reverse, len]
  obtain ⟨li, ps, ey, lp⟩ := hh.shape j lj
  obtain ⟨li', qs, ey', lq⟩ := hh.shape k lk
  have e1 : apps ((y j).lift Is.length 0) es = apps (.const (c j) li) (ps.map (·.lift Is.length 0) ++ es) := by rw [ey, lift_apps, apps_append]; rfl
  have e2 : apps ((y k).lift Bs.length 0) bs = apps (.const (c k) li') (qs.map (·.lift Bs.length 0) ++ bs) := by rw [ey', lift_apps, apps_append]; rfl
  have both : Types W us G (pis As (apps (.const (c j) li) (ps.map (·.lift Is.length 0) ++ es))) (pis Bs (apps (.const (c k) li') (qs.map (·.lift Bs.length 0) ++ bs))) := by
    rw [← e1, ← e2]; exact t.symm.trans other
  have ka' := ka
  rw [e1] at ka'
  have cx := bd.context
  have sd' := st'.2.1
  obtain ⟨lB, cc, _⟩ := fold_agrees sep inj (hh.inert j lj) (hh.inert k lk) st.2.1 (by rw [← cx]; exact sd') ⟨i, by rw [← cx]; exact ka'⟩ both
  obtain rfl := hh.apart j k lj lk cc
  have sp := (Twin.spine inj uniq sd' (tw.raise Is.length) len' (bd.weaken sw ky) (bd.weaken sw kf) ka).app kg
  simp only [Expr.subst] at sp
  rw [← apps_snoc] at sp
  have call := Tracks.spine inj uniq sd' (tr.raise Is.length) len' (bd.weaken sw ky') (bd.weaken sw kr) ka kg
  have vs := al.apply (bd.keeps vr (vr.top st.1 no))
  rw [List.reverse_reverse] at vs
  have vt := bd.functions (.app vs (bd.spread_sees vb (vb.top st.1 no)).1)
  obtain ⟨_, fit⟩ := call_fits sep sw lw inj uniq (hh.inert j lj) (hh.inert j lj) st.2.1 sd' bd (by simp only [List.length_map]; omega) ⟨i, ka'⟩ both call sp
  rw [← apps_snoc] at vt
  refine ⟨rfl, _, vt, ?_, As, es, len', by rw [la]⟩
  rw [hypothesis, ← lB, la]
  exact fit

/-- The term `e` is a recursive call on one of the `F` fields. -/
def Recalls (N : Nat → Nat → Prop) (types F : Nat) (r : Nat → Expr) (e : Expr) : Prop :=
  ∃ (k n i : Nat) (As es : List Expr), k < types ∧ N k n ∧ i < F ∧ es.length = n ∧ e = funs As (apps ((r k).lift As.length 0) (es ++ [spread (.bvar i) As.length]))

/-- The recursor of the family `k` of the table has `n` indices. -/
def Indexed (z : State) (Hs : List (Int × Term)) (k n : Nat) : Prop := ∃ h, Hs[k]? = some h ∧ z.array "inductiveIndices" h.1 = (n : Int)

/-- The calls in a rule are arguments for the hypotheses of the minor premise. The two sides can have different numbers for the fields. -/
theorem calls_fill (sep : Separate W us) (pre : Present W us) {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R}
    (lw : Lawful W us) {z : State} {types pc : Nat} {c : Nat → Nat} {y f r : Nat → Expr} (hh : Household W us (Current z) types pc c y)
    {Hs Ts Fs Fs' cs ls P B L l' S S' G G' j Es} (ht : Hs.length = types) (st : Standing W us S G) (st' : Standing W us S' G') (go : Swaps W us G' G) (back : Swaps W us G G')
    (no : ∀ n, (Ts ++ Fs).length ≤ n → S n = none) (no' : ∀ n, L ≤ n → S' n = none)
    (fields : ∀ (j : Nat) D D', Fs[j]? = some D → Fs'[j]? = some D' → ∃ i, S (Ts.length + j) = some (i, D) ∧ S' (B + j) = some (i, D'))
    (motives : ∀ (k : Nat) h, Hs[k]? = some h → ∃ (n : Nat) (M : Term), z.array "inductiveIndices" h.1 = (n : Int) ∧
      Resumes W us l' S G n h.2 (.free (P + k) M) (applied (.const (z.array "recursorName" k) ls) (locals 0 Ts)) (y k) (f k) (r k))
    (inner : ∀ (j i : Nat) D, j < Fs.length → S (Ts.length + j) = some (i, D) → i < Fs.length)
    (known : Gathered W us R (Current z) S' G' L types y f B Fs' j Es)
    (calls : Calls (typing sw inj uniq cons R me) z Hs ls Ts Fs j cs) :
    ∃ rs, SeesAll S cs.reverse rs ∧ Fills W us G Es rs ∧ ∀ e ∈ rs, Recalls (Indexed z Hs) types Fs.length r e := by
  have snocF : ∀ {es rs e r}, Fills W us G es rs → Judge W us G (typed r e) → Fills W us G (es ++ [e]) (rs ++ [r]) := by
    intro es rs e r h k
    induction h with
    | nil => exact .cons k .nil
    | cons a _ ih => exact .cons a ih
  have link : ∀ {j D D'}, Fs[j]? = some D → Fs'[j]? = some D' → ∃ i x x' l l', Sees S 0 D x ∧ Judge W us G (typed x (.sort l)) ∧ Sees S 0 (.free (Ts.length + j) D) (.bvar i) ∧
      Judge W us G (typed (.bvar i) x) ∧ Sees S' 0 D' x' ∧ Judge W us G' (typed x' (.sort l')) ∧ Sees S' 0 (.free (B + j) D') (.bvar i) ∧ Types W us G x x' ∧ i < Fs.length := by
    intro j D D' q q'
    obtain ⟨i, a, a'⟩ := fields j D D' q q'
    obtain ⟨x, l, v, k, vb, kb⟩ := st.free a
    obtain ⟨x', l', v', k', vb', kb'⟩ := st'.free a'
    exact ⟨i, x, x', l, l', v, k, vb, kb, v', k', vb', uniq st.2.1 kb (Judge.swaps sw kb' go),
      inner j i D (List.getElem?_eq_some_iff.1 q).1 a⟩
  induction calls generalizing Es with
  | nil => cases known; exact ⟨[], .nil, .nil, by simp⟩
  | @absent j cs D _ q ab ih =>
    cases known with
    | absent known _ _ _ => exact ih known
    | @recursive _ Es D' x' b k As es i l known q' lk vx' kx' vb' kb' kt t =>
      obtain ⟨_, x, x1, l1, _, v, kx, _, _, v1, _, _, e, _⟩ := link q q'
      obtain rfl := v1.unique vx'
      obtain ⟨li, ps, ey, _⟩ := hh.shape k lk
      have same1 : apps ((y k).lift As.length 0) es = apps (.const (c k) li) (ps.map (·.lift As.length 0) ++ es) := by rw [ey, lift_apps, apps_append]; rfl
      rw [same1] at kt t
      exact (absent_apart pre sw me (hh.current k lk) (hh.small k lk) (hh.inert k lk) (hh.unspoken k lk) st no v kx ((e.trans (Types.swaps sw t go)).symm) (Judge.swaps sw kt go) ab).elim
  | @recursive j cs D Is m k ws _ q po ta ih =>
    obtain ⟨p, rfl, pe⟩ := ta.whole
    have lj : k < types := ht ▸ ta.place
    obtain ⟨n, M, ic, mo⟩ := motives k _ (List.getElem?_eq_getElem ta.place)
    have len : ws.length = n := by have := ta.count; omega
    cases known with
    | absent known q' LN ab =>
      obtain ⟨_, x, x', l, l1, v, kx, vb, kb, v', kx', _, e, _⟩ := link q q'
      obtain ⟨Y, _, _, _, vh, ky, _⟩ := mo
      obtain ⟨As, S1, G1, es, i, bd, _, ka, t, _⟩ := field_opens sw lw inj uniq cons me st no v kx kb vh ky po pe
      obtain ⟨_, kt⟩ := bd.product ka
      obtain ⟨li, ps, ey, _⟩ := hh.shape k lj
      have same1 : apps ((y k).lift Is.length 0) es = apps (.const (c k) li) (ps.map (·.lift Is.length 0) ++ es) := by rw [ey, lift_apps, apps_append]; rfl
      rw [same1] at kt t
      exact (absent_apart pre sw me (hh.current k lj) (hh.small k lj) (hh.inert k lj) (hh.unspoken k lj) st' (fun n h => no' n (Nat.le_trans LN h)) v' kx'
        (Types.swaps sw (t.symm.trans e) back) (Judge.swaps sw kt back) ab).elim
    | @recursive _ Es D' x' b k' As es i l known q' lk vx' kx' vb' kb' kt t =>
      obtain ⟨i0, x, x1, l0, _, v, kx, vb, kb, v1, _, vb1, e, inside⟩ := link q q'
      obtain rfl := v1.unique vx'
      obtain rfl := vb1.unique vb'
      obtain ⟨rs, a, fl, old⟩ := ih known
      obtain ⟨rfl, w, vw, kw, Cs, ds, ld, shape⟩ := call_opens sep sw lw inj uniq cons me hh lj lk st no v kx vb kb mo len po pe (e.trans (Types.swaps sw t go))
      refine ⟨rs ++ [w], by rw [List.reverse_cons]; exact a.append (.cons vw .nil), snocF fl kw, fun e m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact old e m
      · rw [List.mem_singleton.1 m]
        exact ⟨k, n, i0, Cs, ds, lj, ⟨_, List.getElem?_eq_getElem ta.place, ic⟩, inside, ld, shape⟩

/-- The scope without the variables from `L`. -/
def Scope.below (S : Scope) (L : Nat) : Scope := fun n => if n < L then S n else none

theorem Sees.restrict {S : Scope} {L k t x} (h : Sees S k t x) (lo : t.top ≤ L) : Sees (S.below L) k t x := by
  induction h with
  | var q => exact .var q
  | @free _ n _ _ q =>
    simp only [Term.top] at lo
    have lt : n < L := by omega
    exact .free (by simp [Scope.below, lt, q])
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app _ _ a b => simp only [Term.top] at lo; exact .app (a (by omega)) (b (by omega))
  | lam _ _ a b => simp only [Term.top] at lo; exact .lam (a (by omega)) (b (by omega))
  | pi _ _ a b => simp only [Term.top] at lo; exact .pi (a (by omega)) (b (by omega))
  | letE _ _ _ a b c => simp only [Term.top] at lo; exact .letE (a (by omega)) (b (by omega)) (c (by omega))
  | proj c i _ a => simp only [Term.top] at lo; exact .proj c i (a (by omega))
  | natural n l r => exact .natural n l r

theorem Standing.below {S G} (h : Standing W us S G) (L : Nat) : Standing W us (S.below L) G := by
  have old : ∀ {n q}, S.below L n = some q → S n = some q ∧ n < L := by
    intro n q e
    simp only [Scope.below] at e
    split at e
    · exact ⟨e, by assumption⟩
    · cases e
  refine ⟨fun {n i T} e => ?_, h.2.1, ?_⟩
  · obtain ⟨a, lt⟩ := old e
    obtain ⟨lo, A, l, b, v, k⟩ := h.1 a
    exact ⟨lo, A, l, b, Sees.restrict v (by omega), k⟩
  · obtain ⟨Q, H, f, gr, mv, rn⟩ := h.2.2
    refine ⟨Q, H, f, gr, fun {n T i} e => ?_, rn⟩
    have e := placed_inv e
    exact mv (placed_of (old e).1)

theorem Scope.below_none {S : Scope} {L : Nat} : ∀ n, L ≤ n → S.below L n = none := fun n h => by simp [Scope.below, show ¬n < L by omega]

/-- The value that the kernel builds for a rule has the type that the minor premise gives. `m` is the minor premise. -/
theorem value_fits {sw : Sealed W} {S G L Fs As S1 G1 B As' G2 m X Es cs rs P M} {N : Nat} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none)
    (bd : Lays W us S G L Fs As S1 G1) (bd' : ∃ S0 S2 Fs', Fs'.length = N ∧ Lays W us S0 G B Fs' As' S2 G2) (len : Fs.length = N) (go : Swaps W us G2 G1)
    (vm : Sees S 0 (.free P M) m) (km : Judge W us G (typed m (pis As' (arrows Es X)))) (vs : SeesAll S1 cs.reverse rs) (fl : Fills W us G1 Es rs) :
    ∃ v, Sees S1 0 (applied (applied (.free P M) (locals L Fs)) cs) v ∧ Judge W us G1 (typed v X) ∧ v = apps (spread m Fs.length) rs := by
  obtain ⟨S0, S2, Fs', e, bd'⟩ := bd'
  have k1 := Judge.swaps sw (bd'.spread_typed sw km) go
  rw [e, ← len] at k1
  have v := vs.apply (bd.spread_sees vm (vm.top st.1 no)).1
  rw [List.reverse_reverse] at v
  exact ⟨_, v, arrows_apply fl k1, rfl⟩
end Lanoda.Shell
