import Lanoda.Shell.Rectyped
/-! The types of the induction hypotheses and of the minor premises are types in the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem Twin.subst {l n y t T} (h : Twin l n y t T) (a : Expr) : ∀ k, Twin l n (y.subst a k) (t.subst a k) (T.subst a k) := by
  induction h with
  | done => exact fun _ => .done
  | @more n y A B T _ ih =>
    intro k
    refine .more ?_
    have := ih (k + 1)
    have e : (y.lift 1 0).subst a (k + 1) = (y.subst a k).lift 1 0 := Expr.subst_lift y a 1 0 k (by omega)
    simpa [Expr.subst, e] using this

/-- The motive applied to the indices is a function from the family into the universe of the motive. -/
theorem Twin.spine (inj : Injective W us) (uniq : Unique W us) {G l} (sd : Lanoda.Full.Sound W us G) : ∀ {es : List Expr} {n y t T z C}, Twin l n y t T →
    es.length = n → Judge W us G (typed y t) → Judge W us G (typed z T) → Judge W us G (typed (apps y es) C) →
    Judge W us G (typed (apps z es) (.pi (apps y es) (.sort l)))
  | [], _, _, _, _, _, _, tw, len, _, kz, _ => by
    simp only [List.length_nil] at len
    subst len
    cases tw
    exact kz
  | a :: es, _, y, _, _, z, C, tw, len, ky, kz, k => by
    simp only [List.length_cons] at len
    subst len
    cases tw with
    | @more _ _ A B T tw =>
      have k' : Judge W us G (typed (apps (.app y a) es) C) := k
      obtain ⟨A', h⟩ := apps_head k'
      obtain ⟨A1, B1, ky1, ka, _⟩ := app_inv h
      have ka' := (inj sd (uniq sd ky1 ky)).1.typed ka
      have tw' := tw.subst a 0
      have eq : (Expr.app (y.lift 1 0) (.bvar 0)).subst a 0 = .app y a := by
        have := Expr.subst_cancel y a 0 0 0 (by omega) (by omega)
        simp_all [Expr.subst, Expr.lift_zero]
      rw [eq] at tw'
      exact Twin.spine inj uniq sd (es := es) tw' rfl (ky.app ka') (kz.app ka') k'

/-- Equal heads make equal applications. -/
theorem same_spine (inj : Injective W us) (uniq : Unique W us) {G} (sw : Sealed W) (lw : Lawful W us) (sd : Lanoda.Full.Sound W us G) :
    ∀ {es : List Expr} {h h' A C}, Judge W us G (same h h' A) → Judge W us G (typed (apps h es) C) → Judge W us G (same (apps h es) (apps h' es) C)
  | [], _, _, _, _, s, k => ((uniq sd (s.regular sw lw sd).1 k)).same s
  | a :: es, h, h', _, C, s, k => by
    have k' : Judge W us G (typed (apps (.app h a) es) C) := k
    obtain ⟨A', q⟩ := apps_head k'
    obtain ⟨A1, B1, kh, ka, _⟩ := app_inv q
    exact same_spine inj uniq sw lw sd (es := es) (.sameApp ((uniq sd (s.regular sw lw sd).1 kh).same s) (.refl ka)) k'

theorem Drives.apply (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {l Rs n m0 h f p ws S G x C}
    (c : Drives W us l Rs n m0 h f) (e : Ending W us Rs n m0 h) (len : ws.length = n) (g : Laid W us Rs S G)
    (eq : ∀ hx B, Sees S 0 p hx → Judge W us G (typed hx B) → ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A))
    (v : Sees S 0 (applied p ws) x) (k : Judge W us G (typed x C)) :
    ∃ z, Sees S 0 (applied f ws) z ∧ Judge W us G (typed z (.pi x (.sort l))) := by
  obtain ⟨_, _, x0, y, T, t, z, g1, v0, vh, vf, kf, ty, tw⟩ := c
  obtain ⟨_, _, x1, y1, i, g2, v1, k1, vh1, ky, _⟩ := e
  obtain ⟨rfl, rfl⟩ := g.unique g1
  obtain ⟨rfl, rfl⟩ := g.unique g2
  obtain rfl := v0.unique v1
  obtain rfl := vh.unique vh1
  have sd := (g.standing sw).2.1
  obtain ⟨hx, es, rfl, sh, al⟩ := v.applied
  obtain ⟨B, kh⟩ := apps_head k
  obtain ⟨y', A, vh', s⟩ := eq hx B sh kh
  obtain rfl := vh.unique vh'
  have ss := same_spine inj uniq sw lw sd s k
  obtain ⟨_, ky', j, kC⟩ := ss.regular sw lw sd
  have sp := Twin.spine inj uniq sd (es := es) tw (by rw [← al.length, List.length_reverse, len]) (ty.typed ky) kf ky'
  have vz := al.apply vf
  rw [List.reverse_reverse] at vz
  obtain ⟨i, kp⟩ := sp.regular sw lw sd
  obtain ⟨_, _, kd, kb⟩ := pi_inv kp
  have ss' : Judge W us G (same (apps y es) (apps hx es) (.sort _)) := ((uniq sd ky' ky').trans (uniq sd ky' kd)).same ss.symm
  exact ⟨_, vz, sp.conv (.samePi ss' (.refl (.sort (universe_scoped kb))))⟩

/-- The term `h` has the type `m` in the context `Rs`. -/
def Bears (W : World) (us : List Nat) (Rs : List Term) (m h : Term) : Prop :=
  ∃ S G x y l, Laid W us Rs S G ∧ Sees S 0 m x ∧ Judge W us G (typed x (.sort l)) ∧ Sees S 0 h y ∧ Judge W us G (typed y x)

theorem Bears.wide (sw : Sealed W) {Rs m h} (e : Bears W us Rs m h) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → Bears W us (Xs ++ Rs) m h
  | [], _ => e
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, y, l, g, v, k, vh, kh⟩ := Bears.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      exact ⟨_, _, _, _, _, f'.cons lo sD hD, v.grow (v.top st f'.none), k.weaken (D := [_]) sw .zero, vh.grow (vh.top st f'.none),
        kh.weaken (D := [_]) sw .zero⟩

theorem Bears.step (sw : Sealed W) {Rs m m' h} (e : Bears W us Rs m h) (q : Equal W us m m') : Bears W us Rs m' h := by
  obtain ⟨S, G, x, y, l, f, v, k, vh, kh⟩ := e
  obtain ⟨x', w, s⟩ := q S G (f.standing sw) x _ v k
  exact ⟨S, G, x', y, l, f, w, (s _ k).1, vh, kh.conv (s _ k).2⟩

theorem Bears.open (sw : Sealed W) {Rs D b h} (e : Bears W us Rs (.pi D b) h) :
    Bears W us (D :: Rs) (b.fill [.free Rs.length D] 0) (.app h (.free Rs.length D)) := by
  obtain ⟨S, G, x, y, l, f, v, k, vh, kh⟩ := e
  have st := f.standing sw
  have tp := v.top st.1 f.none
  simp only [Term.top] at tp
  cases v with
  | @pi _ _ _ A B sD sb =>
    obtain ⟨i, j, hD, hb⟩ := pi_inv k
    have ap := (Judge.weaken (D := [A]) sw kh .zero).app (.bvar (i := 0) (A := A) (by simp))
    refine ⟨_, _, B, .app (y.lift 1 0) (.bvar 0), j, f.cons (by omega) sD hD, sb.open (D := D) (by omega) rfl, hb,
      .app (vh.grow (vh.top st.1 f.none)) (.free (i := 0) (by simp [Scope.push])), ?_⟩
    have eq := lift_top_var B 0
    simpa [Expr.lift, Form.lift, eq] using ap

theorem Bears.positive (sw : Sealed W) (me : Meant W us R) {C L D Is m Rs h} (p : Positive R C L D Is m) (len : Rs.length = L) (e : Bears W us Rs D h) :
    Bears W us (Is.reverse ++ Rs) m (applied h (locals L Is)) := by
  subst len
  induction p with
  | nil _ q => exact e.step sw (by rw [← me.rel]; exact q)
  | @snoc Is D b m _ _ q _ ih =>
    rw [locals_snoc, List.reverse_append]
    have := (ih.open sw).step sw (by rw [← me.rel]; simpa [Nat.add_comm] using q)
    simpa [applied, Nat.add_comm] using this

theorem Bears.binders (sw : Sealed W) {L m0 Fs m Rs h} (p : Binders L m0 Fs m) (len : Rs.length = L) (e : Bears W us Rs m0 h) :
    Bears W us (Fs.reverse ++ Rs) m (applied h (locals L Fs)) := by
  subst len
  induction p with
  | nil => exact e
  | @snoc Fs D b _ ih =>
    rw [locals_snoc, List.reverse_append]
    simpa [applied, Nat.add_comm] using ih.open sw

/-- The motive for a type, applied to the indices and to a term of this type, is a type. -/
theorem Drives.holds (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {l Rs n m0 h f p ws g}
    (c : Drives W us l Rs n m0 h f) (e : Ending W us Rs n m0 h) (len : ws.length = n)
    (eq : ∀ S G hx B, Laid W us Rs S G → Sees S 0 p hx → Judge W us G (typed hx B) → ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A))
    (b : Bears W us Rs (applied p ws) g) : TypeIn W us Rs (.app (applied f ws) g) := by
  obtain ⟨S, G, x, y, i, f1, v, k, vg, kg⟩ := b
  obtain ⟨z, vz, kz⟩ := c.apply sw lw inj uniq e len f1 (fun hx B => eq S G hx B f1) v k
  have := kz.app kg
  exact ⟨S, G, _, l, f1, .app vz vg, by simpa [Expr.subst] using this⟩

/-- The induction hypothesis for a term `g` of a strictly positive type is a type. -/
theorem hypothesis_typed (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (me : Meant W us R) {C l Rs n m0 h f p ws g D Is}
    (c : Drives W us l Rs n m0 h f) (e : Ending W us Rs n m0 h) (len : ws.length = n) (po : Positive R C Rs.length D Is (applied p ws))
    (eq : ∀ S G hx B, Laid W us (Is.reverse ++ Rs) S G → Sees S 0 p hx → Judge W us G (typed hx B) → ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A))
    (b : Bears W us Rs D g) : TypeIn W us Rs (hypothesisType Rs.length g Is ws f) := by
  have q := b.positive sw me po rfl
  have fr : ∃ S G, Laid W us (Is.reverse ++ Rs) S G := let ⟨S, G, _, _, _, f, _⟩ := q; ⟨S, G, f⟩
  have := TypeIn.telescope (Rs := Rs) (Xs := Is.reverse) (Drives.holds sw lw inj uniq (c.wide sw fr) (e.wide sw fr) len eq q)
  simpa [hypothesisType] using this

/-- A variable has its own type. -/
theorem free_bears (sw : Sealed W) {Rs S G i D} (f : Laid W us Rs S G) (q : Rs.reverse[i]? = some D) : Bears W us Rs D (.free i D) := by
  have pl := f.place q
  obtain ⟨_, A, l, a, b, c⟩ := (f.standing sw).1 pl
  exact ⟨S, G, _, _, l, f, b, c, .free pl, by simpa using Judge.bvar a⟩

/-- Each family of the table has its motive in the context `Ts`. The motive of the family `k` is the variable `P + k`. -/
def Driven (W : World) (us : List Nat) (l : Level) (z : State) (Hs : List (Int × Term)) (P : Nat) (Ts : List Term) : Prop :=
  ∀ (k : Nat) h M, Hs[k]? = some h → Ts[P + k]? = some M → ∃ (n : Nat) (m0 : Term), z.array "inductiveIndices" h.1 = n ∧
    Ending W us Ts.reverse n m0 h.2 ∧ Drives W us l Ts.reverse n m0 h.2 (.free (P + k) M)

theorem Driven.wide (sw : Sealed W) {l z Hs P Ts Ns} (d : Driven W us l z Hs P Ts) (room : P + Hs.length ≤ Ts.length) (f : ∃ S G, Laid W us (Ts ++ Ns).reverse S G) :
    Driven W us l z Hs P (Ts ++ Ns) := by
  intro k h M q1 q2
  have lt := (List.getElem?_eq_some_iff.1 q1).1
  rw [List.getElem?_append_left (by omega)] at q2
  obtain ⟨n, m0, a, b, c⟩ := d k h M q1 q2
  rw [List.reverse_append] at f ⊢
  exact ⟨n, m0, a, b.wide sw f, c.wide sw f⟩

theorem Ending.heads (sw : Sealed W) (cons : Conservative W us) {Rs n m0 h p} (e : Ending W us Rs n m0 h) (q : p = h ∨ Alike W us p h) :
    ∀ S G hx B, Laid W us Rs S G → Sees S 0 p hx → Judge W us G (typed hx B) → ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A) := by
  intro S G hx B f v k
  obtain ⟨S', G', x, y, l, f', _, _, vh, kh, _⟩ := e
  obtain ⟨rfl, rfl⟩ := f.unique f'
  have al : Alike W us p h := q.elim .inl id
  exact ⟨y, B, vh, (Alike.at sw cons al _ _ (f.standing sw) _ _ _ v vh k ⟨_, kh⟩).1⟩

section
variable {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R}

/-- The context with the fields and the induction hypotheses is correct. -/
theorem premises_laid (lw : Lawful W us) {l z Hs P Ts Fs j Hy} (d : Driven W us l z Hs P Ts) (room : P + Hs.length ≤ Ts.length)
    (f : ∃ S G, Laid W us (Ts ++ Fs).reverse S G) (h : Premises (typing sw inj uniq cons R me) z Hs P Ts Fs j Hy) :
    ∃ S G, Laid W us (Ts ++ Fs ++ Hy).reverse S G := by
  induction h with
  | nil => simpa using f
  | absent _ _ _ ih => exact ih
  | @recursive j Hy D Is m k ws M _ qD po ta qM ih =>
    obtain ⟨S, G, g⟩ := ih
    have dw : Driven W us l z Hs P (Ts ++ (Fs ++ Hy)) := d.wide sw room (by rw [← List.append_assoc]; exact ⟨S, G, g⟩)
    obtain ⟨p, rfl, pe⟩ := ta.whole
    have qk : Hs[k]? = some (Hs[k]'ta.place) := List.getElem?_eq_getElem ta.place
    obtain ⟨n, m0, ic, en, dr⟩ := dw k _ M qk (by rw [List.getElem?_append_left (by have := ta.place; omega)]; exact qM)
    have len : ws.length = n := by have := ta.count; omega
    have lf := (List.getElem?_eq_some_iff.1 qD).1
    have b := free_bears sw g (i := Ts.length + j) (D := D) (by
      rw [List.reverse_reverse, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      simpa using qD)
    rw [← List.append_assoc] at en dr
    have ll : (Ts ++ Fs ++ Hy).reverse.length = (Ts ++ Fs ++ Hy).length := List.length_reverse
    have po' : Positive R (Current z) (Ts ++ Fs ++ Hy).reverse.length D Is (applied p ws) := by rw [ll]; exact po
    have wide : ∃ S G, Laid W us (Is.reverse ++ (Ts ++ Fs ++ Hy).reverse) S G := let ⟨S, G, _, _, _, f, _⟩ := b.positive sw me po' rfl; ⟨S, G, f⟩
    have := (hypothesis_typed sw lw inj uniq me dr en len po' ((en.wide sw wide).heads sw cons pe) b).push sw
    rw [ll] at this
    simpa using this

/-- What the theory knows about the constructor `k` of the family `h`: the constructor with the parameters has the type `m0`. After the fields, the head of the
type is the family. -/
def Makes (W : World) (us : List Nat) (z : State) (Rs : List Term) (c : Int) (h m0 g : Term) : Prop :=
  Bears W us Rs m0 g ∧ ∀ Xs, (∃ S G, Laid W us (Xs ++ Rs) S G) → ∀ Fs p ws, Binders (Xs ++ Rs).length m0 Fs (applied p ws) → (∀ D b, applied p ws ≠ .pi D b) →
    z.array "inductiveIndices" c = ws.length → ∀ S G hx B, Laid W us (Fs.reverse ++ (Xs ++ Rs)) S G → Sees S 0 p hx → Judge W us G (typed hx B) →
      ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A)

/-- The context with the parameters, the motives, and the minor premises is correct. -/
theorem minors_laid (lw : Lawful W us) {l z Hs Ts fam j Ns} {Ps : List Term} (d : Driven W us l z Hs Ps.length Ts) (room : Ps.length + Hs.length ≤ Ts.length)
    (f : ∃ S G, Laid W us Ts.reverse S G)
    (maker : ∀ (fam i : Nat) c ls vs ns t a m0, Hs[fam]? = some (c, applied (.const c ls) vs) → (i : Int) < z.array "inductiveConstructorCount" c →
      Entry z "constantType" (z.array "constructorList" (z.array "inductiveConstructorStart" c + i)) ns t → Like a (t.instLevels (assign ns ls)) → Strip a vs.reverse m0 →
      Makes W us z Ts.reverse c (applied (.const c ls) vs) m0 (made (z.array "constructorList" (z.array "inductiveConstructorStart" c + i)) ls vs vs.length))
    (h : Minors (typing sw inj uniq cons R me) z Hs Ps.length Ts fam j Ns) : (∀ h, Hs[fam]? = some h → (j : Int) ≤ z.array "inductiveConstructorCount" h.1) →
    ∃ S G, Laid W us (Ts ++ Ns).reverse S G := by
  induction h with
  | nil => intro _; simpa using f
  | next _ q e ih => intro _; exact ih fun h' q' => by rw [q] at q'; obtain rfl := Option.some.inj q'; omega
  | @snoc fam j Ns c ls vs ns t a m0 Fs m Hy p ws M k _ q ek en qM lk sp bi no pr em ic ih =>
    intro bound
    have lt := bound _ q
    simp only at lt
    have prior := ih fun h' q' => by rw [q] at q'; obtain rfl := Option.some.inj q'; simp only; omega
    subst ek em
    obtain ⟨b0, he⟩ := maker fam j c ls vs ns t a m0 q (by omega) en lk sp
    have prior' : ∃ S G, Laid W us (Ns.reverse ++ Ts.reverse) S G := by simpa using prior
    have b1 := b0.wide sw prior'
    have ll : (Ns.reverse ++ Ts.reverse).length = (Ts ++ Ns).length := by simp [Nat.add_comm]
    have b2 := b1.binders sw bi ll
    have f2 : ∃ S G, Laid W us (Ts ++ Ns ++ Fs).reverse S G := by
      obtain ⟨S, G, _, _, _, f, _⟩ := b2
      exact ⟨S, G, by simpa using f⟩
    have dN : Driven W us l z Hs Ps.length (Ts ++ Ns) := d.wide sw room prior
    have room' : Ps.length + Hs.length ≤ (Ts ++ Ns).length := by simp; omega
    have f3 := premises_laid (me := me) lw dN room' f2 pr
    have lf := (List.getElem?_eq_some_iff.1 q).1
    obtain ⟨n, m1, ic', e1, d1⟩ := dN fam _ M q (by rw [List.getElem?_append_left (by omega)]; exact qM)
    have len : ws.length = n := by simp only at ic'; omega
    have w1 : ∃ S G, Laid W us (Fs.reverse ++ (Ts ++ Ns).reverse) S G := by simpa using f2
    have hold := Drives.holds sw lw inj uniq (d1.wide sw w1) (e1.wide sw w1) len (by
      have := he Ns.reverse prior' Fs p ws (by rw [ll]; exact bi) no ic
      simpa using this) (by rw [List.reverse_append]; exact b2)
    have w3 : ∃ S G, Laid W us (Hy.reverse ++ (Fs.reverse ++ (Ts ++ Ns).reverse)) S G := by simpa using f3
    obtain ⟨S, G, x, i, g, v, k⟩ := hold
    have top : TypeIn W us (Hy.reverse ++ (Fs.reverse ++ (Ts ++ Ns).reverse)) (.app (applied (.free (Ps.length + fam) M) ws)
        (applied (made (z.array "constructorList" (z.array "inductiveConstructorStart" c + j)) ls vs vs.length) (locals (Ts ++ Ns).length Fs))) := by
      clear f3
      generalize Hy.reverse = Ys at w3
      induction Ys with
      | nil => exact ⟨S, G, x, i, g, v, k⟩
      | cons D Ys ih' =>
        obtain ⟨_, _, w⟩ := w3
        cases w with
        | cons w lo sD hD =>
          obtain ⟨S1, G1, x1, i1, g1, v1, k1⟩ := ih' ⟨_, _, w⟩
          obtain ⟨rfl, rfl⟩ := w.unique g1
          have st : Agrees W us _ _ := (w.standing sw).1
          exact ⟨_, _, _, _, w.cons lo sD hD, v1.grow (v1.top st w.none), k1.weaken (D := [_]) sw .zero⟩
    have := (TypeIn.telescope (Rs := (Ts ++ Ns).reverse) (Xs := Hy.reverse ++ Fs.reverse) (by simpa using top)).push sw
    rw [List.length_reverse] at this
    simpa [minorType, Nat.add_comm, Nat.add_left_comm] using this
end
end Lanoda.Shell
