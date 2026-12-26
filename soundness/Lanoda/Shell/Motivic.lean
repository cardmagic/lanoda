import Lanoda.Shell.Ready
/-! The types of the motives. The kernel opens the indices of each family and puts the motive on the stack. Each motive has a type in the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- The term is a type in the context `Rs`. -/
def TypeIn (W : World) (us : List Nat) (Rs : List Term) (t : Term) : Prop :=
  ∃ S G x l, Laid W us Rs S G ∧ Sees S 0 t x ∧ Judge W us G (typed x (.sort l))

theorem TypeIn.push (sw : Sealed W) {Rs D} (h : TypeIn W us Rs D) : ∃ S G, Laid W us (D :: Rs) S G :=
  let ⟨_, _, _, _, f, v, k⟩ := h
  ⟨_, _, f.cons (v.top (f.standing sw).1 f.none) v k⟩

theorem TypeIn.shared {Rs t} (h : TypeIn W us Rs t) : Shared W us Rs t :=
  let ⟨S, G, x, _, f, v, k⟩ := h
  ⟨S, G, x, _, f, v, k⟩

theorem abs_zero (t : Term) (L : Nat) : t.abs L 0 = t := by simp [Term.abs]

/-- The product over the last variable is a type in the context without that variable. -/
theorem TypeIn.close {Rs D B} (h : TypeIn W us (D :: Rs) B) : TypeIn W us Rs (.pi D (B.bind Rs.length 1 0)) := by
  obtain ⟨S, G, x, l, f, v, k⟩ := h
  cases f with
  | cons f lo sD hD => exact ⟨_, _, _, _, f, .pi sD v.close, .pi hD k⟩

/-- The product over the last variables is a type in the context without these variables. -/
theorem TypeIn.telescope {Rs : List Term} : ∀ {Xs : List Term} {B}, TypeIn W us (Xs ++ Rs) B →
    TypeIn W us Rs (Shell.telescope 6 Rs.length 0 Xs.reverse (B.abs Rs.length Xs.length))
  | [], B, h => by simpa [Shell.telescope, abs_zero] using h
  | D :: Xs, B, h => by
    have := TypeIn.telescope (Xs := Xs) (TypeIn.close h)
    rw [List.length_append, Nat.add_comm Xs.length, abs_pi] at this
    rw [List.reverse_cons, telescope_snoc, List.length_reverse, Nat.zero_add]
    simpa [binder] using this

/-- The type has `n` binders and then a universe. -/
inductive Tall : Nat → Expr → Prop
  | sort (l) : Tall 0 (.sort l)
  | pi {n A B} : Tall n B → Tall (n + 1) (.pi A B)

theorem Tall.lift {n e} (h : Tall n e) (m) : ∀ k, Tall n (e.lift m k) := by
  induction h with
  | sort l => exact fun _ => .sort l
  | pi _ ih => exact fun k => .pi (ih (k + 1))

theorem Types.wider (sw : Sealed W) {G A B D} (h : Types W us G A B) : Types W us (D :: G) (A.lift 1 0) (B.lift 1 0) := by
  induction h with
  | refl => exact .refl _
  | step _ s ih => exact ih.step (s.weaken (D := [_]) sw .zero)

/-- The type is equal to a type with `n` binders and then a universe. -/
def Climbs (W : World) (us : List Nat) (G : List Expr) (n : Nat) (x : Expr) : Prop := ∃ t, Types W us G x t ∧ Tall n t

theorem Climbs.wider (sw : Sealed W) {G n x D} (h : Climbs W us G n x) : Climbs W us (D :: G) n (x.lift 1 0) :=
  let ⟨_, a, b⟩ := h
  ⟨_, Types.wider sw a, b.lift 1 0⟩

theorem Climbs.under {G n A B l} (hA : Judge W us G (typed A (.sort l))) (h : Climbs W us (A :: G) n B) : Climbs W us G (n + 1) (.pi A B) := by
  obtain ⟨t, a, b⟩ := h
  refine ⟨.pi A t, ?_, .pi b⟩
  clear b
  induction a with
  | refl => exact .refl _
  | step _ s ih => exact ih.step (.samePi (.refl hA) s)

theorem Climbs.body (inj : Injective W us) {G n x A B} (sd : Lanoda.Full.Sound W us G) (h : Climbs W us G (n + 1) x) (e : Types W us G x (.pi A B)) :
    Climbs W us (A :: G) n B := by
  obtain ⟨t, a, b⟩ := h
  cases b with
  | pi b => exact ⟨_, (inj sd (e.symm.trans a)).2, b⟩

/-- The term `h` has the type `m` in the context `Rs`, and `m` has `n` binders and then a universe. -/
def Ending (W : World) (us : List Nat) (Rs : List Term) (n : Nat) (m h : Term) : Prop :=
  ∃ S G x y l, Laid W us Rs S G ∧ Sees S 0 m x ∧ Judge W us G (typed x (.sort l)) ∧ Sees S 0 h y ∧ Judge W us G (typed y x) ∧ Climbs W us G n x

theorem Ending.wide (sw : Sealed W) {Rs n m h} (e : Ending W us Rs n m h) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → Ending W us (Xs ++ Rs) n m h
  | [], _ => e
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, y, l, g, v, k, vh, kh, r⟩ := Ending.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      exact ⟨_, _, _, _, _, f'.cons lo sD hD, v.grow (v.top st f'.none), k.weaken (D := [_]) sw .zero, vh.grow (vh.top st f'.none),
        kh.weaken (D := [_]) sw .zero, r.wider sw⟩

/-- The kernel opens one binder of the type and applies the term to the new variable. -/
theorem Ending.open (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {Rs n m h D b} (e : Ending W us Rs (n + 1) m h) (q : m = .pi D b ∨ R m (.pi D b)) :
    Ending W us (D :: Rs) n (b.fill [.free Rs.length D] 0) (.app h (.free Rs.length D)) := by
  obtain ⟨S, G, x, y, l, f, v, k, vh, kh, r⟩ := e
  have st := f.standing sw
  obtain ⟨x', v', k', ty⟩ : ∃ x', Sees S 0 (.pi D b) x' ∧ Judge W us G (typed x' (.sort l)) ∧ Types W us G x x' := by
    rcases q with rfl | q
    · exact ⟨x, v, k, .refl _⟩
    · rw [me.rel] at q
      obtain ⟨x', w, s⟩ := q S G st x _ v k
      exact ⟨x', w, (s _ k).1, .step (.refl _) (s _ k).2⟩
  have tp := v'.top st.1 f.none
  simp only [Term.top] at tp
  cases v' with
  | @pi _ _ _ A B sD sb =>
    obtain ⟨i, j, hD, hb⟩ := pi_inv k'
    have up := vh.grow (D := D) (vh.top st.1 f.none)
    have fr : Sees (S.push Rs.length D) 0 (.free Rs.length D) (.bvar 0) := .free (i := 0) (by simp [Scope.push])
    have ap := (Judge.weaken (D := [A]) sw (ty.typed kh) .zero).app (.bvar (i := 0) (A := A) (by simp))
    refine ⟨_, _, B, .app (y.lift 1 0) (.bvar 0), j, f.cons (by omega) sD hD, sb.open (D := D) (by omega) rfl, hb, .app up fr, ?_, r.body inj st.2.1 ty⟩
    have eq := lift_top_var B 0
    simpa [Expr.lift, Form.lift, eq] using ap

theorem Ending.unrolls (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {L m0 Is m Rs h} (u : Unrolls R L m0 Is m) (len : Rs.length = L) : ∀ {n},
    Ending W us Rs (n + Is.length) m0 h → Ending W us (Is.reverse ++ Rs) n m (applied h (locals L Is)) := by
  subst len
  induction u with
  | nil => intro n e; exact e
  | @snoc Is m D b _ q ih =>
    intro n e
    have := (ih (n := n + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using e)).open sw inj me q
    rw [locals_snoc, List.reverse_append]
    simpa [applied, Nat.add_comm] using this

/-- The major premise is a type. -/
theorem Ending.done {Rs m h} (e : Ending W us Rs 0 m h) : TypeIn W us Rs h := by
  obtain ⟨S, G, x, y, l, f, v, k, vh, kh, t, a, b⟩ := e
  cases b
  exact ⟨S, G, y, _, f, vh, a.typed kh⟩

/-- The type of the motive is a type. -/
theorem motive_typed (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {Rs m0 head Is m l} (e : Ending W us Rs Is.length m0 head)
    (u : Unrolls R Rs.length m0 Is m) (sc : l.Scoped us) : TypeIn W us Rs (motiveType Rs.length Is head l) := by
  have mj := (Ending.unrolls sw inj me u rfl (n := 0) (by simpa using e)).done
  obtain ⟨S, G, f⟩ := mj.push sw
  have := TypeIn.telescope (Rs := Rs) (Xs := majorType Rs.length Is head :: Is.reverse) (B := .sort l) ⟨S, G, _, _, f, .sort l, .sort sc⟩
  have ab : (Term.sort l).abs Rs.length (Is.length + 1) = .sort l := by simp [Term.abs, Term.bind]
  simpa [motiveType, ab] using this

/-- The context with the parameters and the motives is correct. -/
theorem motives_laid (sw : Sealed W) (inj : Injective W us) (me : Meant W us R) {z Hs l Ps Ms} (sc : l.Scoped us) (f : ∃ S G, Laid W us Ps.reverse S G)
    (base : ∀ c ls vs ns t a m0, (c, applied (.const c ls) vs) ∈ Hs → Entry z "constantType" c ns t → Like a (t.instLevels (assign ns ls)) → Strip a vs.reverse m0 →
      ∀ n : Nat, z.array "inductiveIndices" c = n → Ending W us Ps.reverse n m0 (applied (.const c ls) vs))
    (h : Motives R z Hs l Ps Ms) : ∃ S G, Laid W us (Ps ++ Ms).reverse S G := by
  induction h with
  | nil => simpa using f
  | @snoc Ms c ls vs ns t a m0 Is m _ q en lk sp ic u ih =>
    have b := (base c ls vs ns t a m0 (List.mem_of_getElem? q) en lk sp _ ic).wide sw (Xs := Ms.reverse) (by simpa using ih)
    rw [← List.reverse_append] at b
    have := (motive_typed sw inj me b (by simpa [Nat.add_comm] using u) sc).push sw
    simpa [Nat.add_comm] using this

theorem Matches.unique {T : Typing R} {t Ps P} (h : Matches T t Ps P) : ∀ {P'}, Matches T t Ps P' → P = P' := by
  induction h with
  | nil =>
    intro P' k
    generalize e : ([] : List Term) = Qs at k
    cases k with
    | nil => rfl
    | snoc _ _ => simp at e
  | @snoc Ps D b E _ _ ih =>
    intro P' k
    generalize e : Ps ++ [E] = Qs at k
    cases k with
    | nil => simp at e
    | snoc k _ =>
      obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl := List.singleton_inj.1 e'
      obtain ⟨_, rfl⟩ := Term.pi.inj (ih k)
      rfl

/-- The type that the kernel opened has the counted binders and then a universe. -/
theorem unrolls_climbs {L P Is m Rs l} (sw : Sealed W) (me : Meant W us R) (h : Unrolls R L P Is m) (q : R m (.sort l)) (len : Rs.length = L) :
    ∀ S G x i, Laid W us Rs S G → Sees S 0 P x → Judge W us G (typed x (.sort i)) → Climbs W us G Is.length x := by
  subst len
  suffices go : ∀ {n}, (∀ S G y i, Laid W us (Is.reverse ++ Rs) S G → Sees S 0 m y → Judge W us G (typed y (.sort i)) → Climbs W us G n y) →
      ∀ S G x i, Laid W us Rs S G → Sees S 0 P x → Judge W us G (typed x (.sort i)) → Climbs W us G (n + Is.length) x by
    simpa using go (n := 0) fun S G y i f v k => by
      rw [me.rel] at q
      obtain ⟨y', w, s⟩ := q S G (f.standing sw) y _ v k
      cases w
      exact ⟨_, .step (.refl _) (s _ k).2, .sort _⟩
  clear q
  induction h with
  | nil => intro n base; simpa using base
  | @snoc Is m D b _ q ih =>
    intro n base
    have := ih (n := n + 1) fun S G y i f v k => ?_
    · rw [show n + (Is ++ [D]).length = n + 1 + Is.length by simp; omega]; exact this
    have go : ∀ {y}, Sees S 0 (.pi D b) y → Judge W us G (typed y (.sort i)) → Climbs W us G (n + 1) y := by
      intro y v k
      have tp := v.top (f.standing sw).1 f.none
      simp only [Term.top] at tp
      cases v with
      | pi sD sb =>
        obtain ⟨_, _, hD, hb⟩ := pi_inv k
        have g := f.cons (by omega) sD hD
        have o := sb.open (D := D) (L := (Is.reverse ++ Rs).length) (by omega) rfl
        rw [show (Is.reverse ++ Rs).length = Rs.length + Is.length by simp [Nat.add_comm]] at o g
        exact .under hD (base _ _ _ _ (by simpa using g) o hb)
    rcases q with rfl | q
    · exact go v k
    · rw [me.rel] at q
      obtain ⟨y', w, s⟩ := q S G (f.standing sw) y _ v k
      obtain ⟨t, a, b⟩ := go w (s _ k).1
      exact ⟨t, (Types.step (.refl _) (s _ k).2).trans a, b⟩

/-- The family `c` with its parameters has the type that the kernel read. -/
theorem family_ending {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {e : Meant W us R} (lw : Lawful W us)
    {p : State} {c : Nat} {ls t Ps P l0 A i a m0} {n : Nat} (fr : FamilyRead (typing sw inj uniq cons R e) p c t Ps l0) (mt : Matches (typing sw inj uniq cons R e) t Ps P)
    (st : Sees (fun _ => none) 0 t A) (hA : Judge W us [] (typed A (.sort i))) (hc : Judge W us [] (typed (.const c ls) A)) (f : ∃ S G, Laid W us Ps.reverse S G)
    (lk : Like a t) (sp : Strip a (locals 0 Ps).reverse m0) (ic : p.array "inductiveIndices" c = n) :
    Ending W us Ps.reverse n m0 (applied (.const c ls) (locals 0 Ps)) := by
  obtain ⟨S, G, y, z, g, vy, vz, k⟩ := matched_head mt st ⟨_, _, _, _, .nil, st, hA⟩ (.const _ _) hc f
  have sd := (g.standing sw).2.1
  obtain ⟨j, kz⟩ := k.regular sw lw sd
  obtain ⟨P', Is, m, l, sh, ur, rm, ix, _⟩ := fr.shape
  have mt' : Matches (typing sw inj uniq cons R e) t Ps P' := sh.elim (Opens.matches fun x => (Or.inl rfl : Alike W us x x)) id
  obtain rfl := mt.unique mt'
  have cl := unrolls_climbs sw e ur rm (by simp) S G z j g vz kz
  have : Is.length = n := by omega
  subst this
  obtain ⟨w, vw, al⟩ := (stripped mt lk sp).sees vz
  have eq := Judge.alikened sw lw kz sd rfl al
  have ty : Types W us G z w := .step (.refl _) eq
  obtain ⟨t', a', b'⟩ := cl
  exact ⟨S, G, w, y, j, g, vw, (eq.regular sw lw sd).2.1, vy, ty.typed k, t', ty.symm.trans a', b'⟩
end Lanoda.Shell
