import Lanoda.Shell.Strict
/-! The checks of the fields of a constructor prove positivity in the theory. Each earlier family has no parameters, so the kernel adds no nested family. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

section
variable {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {e : Meant W us R}

/-- The kernel compared the first binders of the type `t` with the parameters `Ps`. -/
theorem matched {t Ps P x0} (h : Matches (typing sw inj uniq cons R e) t Ps P) (s0 : Sees (fun _ => none) 0 t x0) (r : Shared W us [] t) :
    (∃ S G, Laid W us Ps.reverse S G) → ∃ S G z T, Laid W us Ps.reverse S G ∧ Sees S 0 P z ∧ Judge W us G (typed z T) ∧ Unwraps W us x0 G z := by
  induction h with
  | nil =>
    intro _
    obtain ⟨S, G, x, T, f, v, k⟩ := r
    cases f
    obtain rfl := v.unique s0
    exact ⟨_, _, _, _, .nil, v, k, .nil⟩
  | @snoc Ps D b E _ q ih =>
    rintro ⟨_, _, f⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at f ⊢
    cases f with
    | cons f' lo sE hE =>
      obtain ⟨S, G, z, T, f, v, k, u⟩ := ih ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f.unique f'
      have st := f.standing sw
      have tp := v.top st.1 f.none
      simp only [Term.top, List.length_reverse] at tp
      cases v with
      | pi sD sb =>
        obtain ⟨l, m, hD, hb⟩ := pi_inv k
        have q' := (Alike.at sw cons q _ _ st _ _ _ sD sE hD ⟨_, hE⟩).1
        have o := sb.open (D := E) (L := Ps.reverse.length) (by simp; omega) rfl
        rw [List.length_reverse] at o
        exact ⟨_, _, _, _, f.cons lo sE hE, by rwa [List.length_reverse], q'.exchange sw hb, .snoc u q'⟩

/-- The kernel gives the parameters `Ps` to a constant with the type `t`. -/
theorem matched_head {t Ps P x0 h y0} (m : Matches (typing sw inj uniq cons R e) t Ps P) (s0 : Sees (fun _ => none) 0 t x0) (r : Shared W us [] t)
    (sh : Sees (fun _ => none) 0 h y0) (th : Judge W us [] (typed y0 x0)) :
    (∃ S G, Laid W us Ps.reverse S G) → ∃ S G y z, Laid W us Ps.reverse S G ∧ Sees S 0 (applied h (locals 0 Ps)) y ∧ Sees S 0 P z ∧ Judge W us G (typed y z) := by
  induction m with
  | nil => intro _; exact ⟨_, _, _, _, .nil, sh, s0, th⟩
  | @snoc Ps D b E m' q ih =>
    rintro ⟨_, _, f⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at f ⊢
    cases f with
    | @cons _ _ _ _ A' _ f' lo sE hE =>
      obtain ⟨S, G, y, z, f, vy, v, k⟩ := ih ⟨_, _, f'⟩
      obtain ⟨_, _, _, T, f2, v2, k2, _⟩ := matched m' s0 r ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f.unique f'
      obtain ⟨rfl, rfl⟩ := f.unique f2
      obtain rfl := v.unique v2
      have st := f.standing sw
      have tp := v.top st.1 f.none
      have ty := vy.top st.1 f.none
      simp only [Term.top, List.length_reverse] at tp
      cases v with
      | @pi _ _ _ X Y sD sb =>
        obtain ⟨l, m, hD, hb⟩ := pi_inv k2
        have q' := (Alike.at sw cons q _ _ st _ _ _ sD sE hD ⟨_, hE⟩).1
        have o := sb.open (D := E) (L := Ps.reverse.length) (by simp; omega) rfl
        rw [List.length_reverse] at o
        have a1 := k.weaken (D := [A']) sw .zero
        have a2 : Judge W us (A' :: G) (typed (.bvar 0) (X.lift 1 0)) := .conv (.bvar rfl) (.symm (q'.weaken (D := [A']) sw .zero))
        have a3 := Judge.app a1 a2
        simp only [List.length_singleton, lift_top_var] at a3
        refine ⟨_, _, _, _, f.cons lo sE hE, ?_, by rwa [List.length_reverse], a3⟩
        rw [locals_snoc, Nat.zero_add]
        exact .app (vy.grow ty) (by simpa using Sees.free (S := S.push Ps.reverse.length E) (k := 0) (n := Ps.reverse.length) (by simp [Scope.push]))
end

/-- Each family of an earlier declaration has no parameters. Then the group cannot be in a parameter of an earlier family, so the kernel adds no nested family. -/
def Lone (z : State) : Prop := ∀ c, z.array "constantKind" c = 6 → z.array "constantJob" c < z.scalar "currentDeclaration" → z.array "inductiveParameters" c = 0

theorem Mentions.args {C : Int → Prop} {h : Term} : ∀ {ws : List Term}, (applied h ws).Mentions C → h.Mentions C ∨ ∃ a ∈ ws, a.Mentions C
  | [], m => .inl m
  | w :: ws, m => by
    rcases m with m | m
    · rcases Mentions.args (ws := ws) m with m | ⟨a, x, y⟩
      · exact .inl m
      · exact .inr ⟨a, List.mem_cons_of_mem _ x, y⟩
    · exact .inr ⟨w, List.mem_cons_self .., m⟩

/-- A type of an earlier family does not contain the group. -/
theorem Lone.quiet {z t c ls us ws p} (l : Lone z) (i : Instance z t c ls us ws p) (early : z.array "constantJob" c < z.scalar "currentDeclaration") :
    ¬t.Mentions (Current z) := by
  intro m
  have n := i.parameters
  rw [l c i.kind early] at n
  obtain rfl : us = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [← i.whole, ← i.head] at m
  rcases Mentions.args m with m | ⟨a, x, y⟩
  · have m : z.array "constantJob" c = z.scalar "currentDeclaration" := m
    omega
  · exact i.positive a x y

theorem Widens.none {z m G} (l : Lone z) (q : m.Mentions (Current z)) (h : Widens z m G) : G = [] := by
  rcases h with h | ⟨c, ls, us, ws, p, i, n⟩
  · exact h
  · exact absurd q (l.quiet i n.earlier)

theorem Positive.mentions {C L t Is m} (h : Positive R C L t Is m) : m.Mentions C := by
  cases h with
  | nil _ _ q => exact q
  | snoc _ _ _ q => exact q

theorem Fielded.none {T : Typing R} {z L l0 t Hs Fs m Hs'} (l : Lone z) (h : Fielded T z L l0 t Hs Fs m Hs') : Hs' = Hs := by
  induction h with
  | nil => rfl
  | snoc _ _ _ a ih =>
    subst ih
    rcases a with ⟨rfl, _⟩ | ⟨_, _, _, w, q, _⟩
    · simp
    · simp [w.none l q.mentions]

theorem applied_heads {c d : Int} {ls ms : List Level} : ∀ {vs ws : List Term}, applied (.const c ls) vs = applied (.const d ms) ws → c = d
  | [], [], h => (Term.const.inj h).1
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => applied_heads (Term.app.inj h).1

/-- The result of a constructor belongs to a family of the group. Thus it does not add a family. -/
theorem Constructed.none {T : Typing R} {z L l0 k fam t Hs Fs m Hs' G} {c : Int} {ls : List Level} {vs : List Term} (l : Lone z) (cur : Current z c)
    (q : Hs[fam]? = some (c, applied (.const c ls) vs)) (h : Constructed T z L l0 k fam t Hs Fs m Hs' G) : G = [] := by
  rcases h.widens with w | ⟨c2, ls2, us2, ws2, p2, i2, n2⟩
  · exact w
  · obtain ⟨c1, ls1, us1, ws1, p1, h1, i1, e, o⟩ := h.belongs
    rw [h.fields.none l, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1, q] at e
    obtain rfl := Option.some.inj e
    have same : c2 = c1 := by
      have := i2.whole.trans i1.whole.symm
      rw [← i2.head, ← i1.head, ← applied_append, ← applied_append] at this
      exact applied_heads this
    have : c1 = c := by
      rcases o with o | ⟨o, _⟩
      · rw [← i1.head] at o; exact applied_heads o
      · exact o.symm
    have x := n2.earlier
    have cur : z.array "constantJob" c = z.scalar "currentDeclaration" := cur
    rw [same, this] at x
    omega

theorem Expanded.none {T : Typing R} {z L types l0 Hs0 Hs k i d} (l : Lone z) (own : ∀ h ∈ Hs0, Current z h.1) (h : Expanded T z L types l0 Hs0 Hs k i d) : Hs = Hs0 := by
  induction h with
  | start => rfl
  | constructor _ q _ _ _ _ c ih =>
    subst ih
    rw [c.fields.none l, c.none l (own _ (List.mem_of_getElem? q)) q, List.append_nil]
  | next _ _ _ _ ih => exact ih

/-- The table of the families when it has only the families `name j` of the group. -/
structure OwnTable (W : World) (us ps : List Nat) (z : State) (Ps : List Term) (names : Int → Int) (name : Nat → Nat) (types : Nat) : Prop where
  lone : Lone z
  names : ∀ j : Nat, j < types → names j = name j
  current : ∀ j : Nat, j < types → Current z (name j)
  small : ∀ j : Nat, j < types → name j < 2 ^ 64
  heads : ∀ j : Nat, j < types → Shared W us Ps.reverse (applied (.const (name j) (ps.map .param)) (locals 0 Ps))

theorem heads_get {names ls Ps types k h} (q : (headsOf names ls Ps types)[k]? = some h) :
    k < types ∧ h = (names k, applied (.const (names k) ls) (locals 0 Ps)) := by
  obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 q
  rw [headsOf_length] at lt
  refine ⟨lt, ?_⟩
  simpa [headsOf] using q.symm

theorem OwnTable.own {ps z Ps names name types} (o : OwnTable W us ps z Ps names name types) {ls} : ∀ h ∈ headsOf names ls Ps types, Current z h.1 := by
  intro h m
  obtain ⟨k, q⟩ := List.getElem?_of_mem m
  obtain ⟨lt, rfl⟩ := heads_get q
  simpa [o.names k lt] using o.current k lt

section
variable {z : State} {Ps : List Term} {names : Int → Int} {name : Nat → Nat} {types : Nat}

theorem OwnTable.unused {ps : List Nat} (o : OwnTable W us ps z Ps names name types) {S k t x} (h : Sees S k t x) (q : ¬t.Mentions (Current z)) :
    ¬x.Uses (fun c => ∃ j, j < types ∧ c = name j) :=
  h.unused (C := Current z) (by rintro c ⟨j, lt, rfl⟩; exact o.current j lt) (by rintro c ⟨j, lt, rfl⟩; exact o.small j lt) q

theorem Shared.fielded {T : Typing R} {l0 m0 Hs Fs m Hs'} (sw : Sealed W) (r : Shared W us Ps.reverse m0) (h : Fielded T z Ps.length l0 m0 Hs Fs m Hs') :
    Shared W us (Ps ++ Fs).reverse m := by
  induction h with
  | nil => simpa using r
  | snoc _ _ _ _ ih => simpa [Nat.add_comm] using ih.open sw

theorem Shared.positive {C D Is m Rs} (sw : Sealed W) (e : Meant W us R) (r : Shared W us Rs D) (h : Positive R C Rs.length D Is m) :
    Shared W us (Is.reverse ++ Rs) m := by
  induction h with
  | nil _ q => exact r.step sw (by rw [← e.rel]; exact q)
  | snoc _ _ q _ ih =>
    have := ih.open sw
    simp only [List.length_append, List.length_reverse, Nat.add_comm _ Rs.length] at this
    simpa using this.step sw (by rw [← e.rel]; exact q)

theorem positive_strict {name : Nat → Nat} {types p : Nat} {C D Is m Rs} (sw : Sealed W) (e : Meant W us R)
    (no : ∀ {S : Scope} {k t x}, Sees S k t x → ¬t.Mentions C → ¬x.Uses (fun c => ∃ j, j < types ∧ c = name j)) (h : Positive R C Rs.length D Is m) :
    (∀ S G y B, Laid W us (Is.reverse ++ Rs) S G → Sees S 0 m y → Judge W us G (typed y B) → Strict W us name types p G y) →
    ∀ S G x A, Laid W us Rs S G → Sees S 0 D x → Judge W us G (typed x A) → Strict W us name types p G x := by
  induction h with
  | nil _ q =>
    intro base S G x A f v k
    rw [e.rel] at q
    obtain ⟨y, w, s⟩ := q S G (f.standing sw) x A v k
    exact .step (s A k).2 (base S G y A f w (s A k).1)
  | @snoc Is D b m _ nd q _ ih =>
    intro base
    refine ih fun S G y B f v k => ?_
    have st := f.standing sw
    have tp := v.top st.1 f.none
    simp only [Term.top] at tp
    cases v with
    | pi sD sb =>
      obtain ⟨l, n, hD, hb⟩ := pi_inv k
      have g := f.cons (by omega) sD hD
      have o := sb.open (D := D) (L := (Is.reverse ++ Rs).length) (by omega) rfl
      rw [e.rel] at q
      rw [show (Is.reverse ++ Rs).length = Rs.length + Is.length by simp [Nat.add_comm]] at o g
      obtain ⟨y, w, s⟩ := q _ _ (g.standing sw) _ _ o hb
      exact .arrow (no sD nd) (.step (s _ hb).2 (base _ _ _ _ (by simpa using g) w (s _ hb).1))

theorem absent_strict {name : Nat → Nat} {types p : Nat} {C D Rs} (sw : Sealed W) (e : Meant W us R)
    (no : ∀ {S : Scope} {k t x}, Sees S k t x → ¬t.Mentions C → ¬x.Uses (fun c => ∃ j, j < types ∧ c = name j)) (h : Absent R C Rs.length D) {S G x A}
    (f : Laid W us Rs S G) (v : Sees S 0 D x) (k : Judge W us G (typed x A)) : Strict W us name types p G x := by
  cases h with
  | plain q => exact .absent (no v q)
  | reduced q n =>
    rw [e.rel] at q
    obtain ⟨y, w, s⟩ := q S G (f.standing sw) x A v k
    exact .step (s A k).2 (.absent (no w n))
  | @inner Is D b m h nd q n =>
    refine positive_strict sw e no h (fun S G y B f v k => ?_) S G x A f v k
    have st := f.standing sw
    have tp := v.top st.1 f.none
    simp only [Term.top] at tp
    cases v with
    | pi sD sb =>
      obtain ⟨l, i, hD, hb⟩ := pi_inv k
      have g := f.cons (by omega) sD hD
      have o := sb.open (D := D) (L := (Is.reverse ++ Rs).length) (by omega) rfl
      rw [e.rel] at q
      rw [show (Is.reverse ++ Rs).length = Rs.length + Is.length by simp [Nat.add_comm]] at o g
      obtain ⟨y, w, s⟩ := q _ _ (g.standing sw) _ _ o hb
      exact .arrow (no sD nd) (.step (s _ hb).2 (.absent (no w n)))

theorem unrolls_arity {L P Is m Rs l0} (sw : Sealed W) (e : Meant W us R) (h : Unrolls R L P Is m) (len : Rs.length = L) : ∀ {n},
    (∀ S G y B, Laid W us (Is.reverse ++ Rs) S G → Sees S 0 m y → Judge W us G (typed y B) → Arity W us l0 n G y) →
    ∀ S G x A, Laid W us Rs S G → Sees S 0 P x → Judge W us G (typed x A) → Arity W us l0 (n + Is.length) G x := by
  subst len
  induction h with
  | nil => intro n base; simpa using base
  | @snoc Is m D b _ q ih =>
    intro n base
    have := ih (n := n + 1) fun S G y B f v k => ?_
    · rw [show n + (Is ++ [D]).length = n + 1 + Is.length by simp; omega]; exact this
    have go : ∀ {y}, Sees S 0 (.pi D b) y → Judge W us G (typed y B) → Arity W us l0 (n + 1) G y := by
      intro y v k
      have st := f.standing sw
      have tp := v.top st.1 f.none
      simp only [Term.top] at tp
      cases v with
      | pi sD sb =>
        obtain ⟨l, i, hD, hb⟩ := pi_inv k
        have g := f.cons (by omega) sD hD
        have o := sb.open (D := D) (L := (Is.reverse ++ Rs).length) (by omega) rfl
        rw [show (Is.reverse ++ Rs).length = Rs.length + Is.length by simp [Nat.add_comm]] at o g
        exact .pi (base _ _ _ _ (by simpa using g) o hb)
    rcases q with rfl | q
    · exact go v k
    · rw [e.rel] at q
      obtain ⟨y', w, s⟩ := q S G (f.standing sw) y B v k
      exact .step (s B k).2 (go w (s B k).1)
end

section
variable {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {e : Meant W us R}
  {z : State} {Ps : List Term} {names : Int → Int} {name : Nat → Nat} {types : Nat}

/-- `match_family` found the family `k`. -/
theorem OwnTable.found (o : OwnTable W us us z Ps names name types) {m k Xs S G y B}
    (h : Belongs (typing sw inj uniq cons R e) z m (headsOf names (us.map .param) Ps types) k)
    (f : Laid W us (Ps ++ Xs).reverse S G) (v : Sees S 0 m y) (t : Judge W us G (typed y B)) :
    k < types ∧ ∃ h es A, y = apps h es ∧ Judge W us G (same h (ownHead us (name k) Ps.length G) A) ∧
      ∀ a ∈ es, ¬a.Uses (fun c => ∃ j, j < types ∧ c = name j) := by
  obtain ⟨c, ls, vs, ws, p, h, i, q, r⟩ := h
  obtain ⟨lt, rfl⟩ := heads_get q
  have w := i.whole
  subst w
  obtain ⟨hx, es, rfl, sh, al⟩ := v.applied
  obtain ⟨A, th⟩ := apps_head t
  have so := sees_own f (name k)
  have st := f.standing sw
  refine ⟨lt, hx, es, A, rfl, ?_, fun a m => ?_⟩
  · simp only [o.names k lt] at r
    rcases r with rfl | ⟨_, r⟩
    · obtain rfl := sh.unique so
      exact .refl th
    · have wd := (o.heads k lt).wide sw (Xs := Xs.reverse) ⟨S, G, by simpa using f⟩
      obtain ⟨S', G', x, X, f', v', k'⟩ := wd
      rw [← List.reverse_append] at f'
      obtain ⟨rfl, rfl⟩ := f.unique f'
      obtain rfl := v'.unique so
      exact (Alike.at sw cons r _ _ st _ _ _ sh so th ⟨_, k'⟩).1
  · obtain ⟨t, m', s⟩ := al.all a m
    exact o.unused s (i.positive t (List.mem_reverse.1 m'))

/-- The checks of the fields give the form `Shapely` of the type of the constructor. -/
theorem OwnTable.shapely (o : OwnTable W us us z Ps names name types) {l0 m0 Fs m Hs' j}
    (h : Fielded (typing sw inj uniq cons R e) z Ps.length l0 m0 (headsOf names (us.map .param) Ps types) Fs m Hs') :
    (∀ S G y B, Laid W us (Ps ++ Fs).reverse S G → Sees S 0 m y → Judge W us G (typed y B) → Shapely W us name types Ps.length l0 j G y) →
    ∀ S G x A, Laid W us Ps.reverse S G → Sees S 0 m0 x → Judge W us G (typed x A) → Shapely W us name types Ps.length l0 j G x := by
  induction h with
  | nil => intro base; simpa using base
  | @snoc Fs D b Hs' G' l h' ty le al ih =>
    intro base
    refine ih fun S G y B f v k => ?_
    have eh := h'.none o.lone
    subst eh
    have st := f.standing sw
    have tp := v.top st.1 f.none
    simp only [Term.top] at tp
    have len : (Ps ++ Fs).reverse.length = Ps.length + Fs.length := by simp [Nat.add_comm]
    cases v with
    | pi sD sb =>
      obtain ⟨l', i, hD, hb⟩ := pi_inv k
      have g := f.cons (by omega) sD hD
      have op := sb.open (D := D) (L := (Ps ++ Fs).reverse.length) (by omega) rfl
      rw [len] at op g
      obtain ⟨x', S', v1, v2, tD⟩ := (ty S G st ⟨_, sD⟩ fun q => absurd rfl q).has
      cases v2
      obtain rfl := v1.unique sD
      refine .field tD le ?_ (base _ _ _ _ (by simpa using g) op hb)
      rw [← len] at al
      rcases al with ⟨_, a⟩ | ⟨Is, n, k, w, po, be⟩
      · exact absent_strict sw e o.unused a f sD tD
      · rw [w.none o.lone po.mentions, List.append_nil] at be
        refine positive_strict sw e o.unused po (fun S G y B f v t => ?_) S G _ _ f sD tD
        obtain ⟨lt, h, es, A, rfl, q, u⟩ := o.found (Xs := Fs ++ Is) be (by simpa using f) v t
        exact .family lt q u
end
/-- When each earlier family has no parameters, `open_recursive_field` does not change the table of families. This is the condition `ReopenSpec` of
the theorems about the recursors. -/
theorem reopen_lone {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} (K : Limits R ok) {n base z Hs}
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m) (lone : Lone z)
    (dz : Defines R z) (hh : Heads z Hs) (pb : z.scalar "parameterBase" = base) (zn : cost z ≤ 2 ^ 61) : ReopenSpec T ok base z Hs n := by
  intro Ts s i t Q o paid few hd cl lt so no yes
  refine open_recursive_field_step K hf o dz pb paid zn few hd cl lt no fun k v Is m j ov gv cv fw po cm lm hm => ?_
  refine match_family_step he ov dz hh (by omega) zn hm cm (fun c ls vs a b => have q := (so Is m po).narrow c ls vs a b; ⟨q.1, q.2.1⟩)
    (so Is m po).pair (fun _ _ _ q => absurd q (by decide))
    (fun x c ls us ws p k h ox cx gx ins eh eq mt _ => ?_) fun _ _ c _ _ _ _ _ _ _ _ ins _ early _ => absurd po.mentions (lone.quiet ins early)
  have cr := (Calmly.refl (R := R) ox.went.inv).result j
  exact yes _ Is m k (ox.later cr.1 (Int.le_refl _) cr.2) ((gv.trans gx).trans cr.1.grow)
    (by rw [show cost { x with scalar := set x.scalar "result" j } = cost x by simp [cost]]; omega) fw po ⟨c, ls, us, ws, p, h, ins, eh, eq⟩
    (by simpa using mt) (by simpa using cr.1.grow.holds (gx.holds hm)) cm lm
end Lanoda.Shell
