import Lanoda.Shell.Premise
/-! The result of the type of a constructor. The kernel opens the fields of a constructor in different contexts. The head of the result is the same family in
each of them. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- The context `H` has types equal to the types of the context `G`. -/
inductive Swaps (W : World) (us : List Nat) : List Expr → List Expr → Prop
  | refl {G} : Swaps W us G G
  | keep {G H} (A) : Swaps W us G H → Swaps W us (A :: G) (A :: H)
  | swap {G H A B l} : Swaps W us G H → Judge W us H (same B A (.sort l)) → Swaps W us (A :: G) (B :: H)

theorem Swaps.look (sw : Sealed W) {G H} (s : Swaps W us G H) : ∀ {i : Nat} {A : Expr}, G[i]? = some A →
    ∃ B : Expr, H[i]? = some B ∧ (B = A ∨ ∃ l, Judge W us H (same (B.lift (i + 1) 0) (A.lift (i + 1) 0) (.sort l))) := by
  induction s with
  | refl => exact fun q => ⟨_, q, .inl rfl⟩
  | @keep G H D _ ih =>
    intro i A q
    cases i with
    | zero => exact ⟨D, rfl, .inl (by simpa using q)⟩
    | succ i =>
      obtain ⟨B, a, b⟩ := ih (i := i) (by simpa using q)
      refine ⟨B, by simpa using a, b.imp id fun ⟨l, h⟩ => ⟨l, ?_⟩⟩
      have := h.weaken (D := [D]) sw .zero
      simpa [Form.lift, Expr.lift, Expr.lift_merge _ (i + 1) 1 0 0 (by omega) (by omega)] using this
  | @swap G H D E l _ h ih =>
    intro i A q
    cases i with
    | zero =>
      obtain rfl : D = A := by simpa using q
      exact ⟨E, rfl, .inr ⟨l, by simpa [Form.lift, Expr.lift] using h.weaken (D := [E]) sw .zero⟩⟩
    | succ i =>
      obtain ⟨B, a, b⟩ := ih (i := i) (by simpa using q)
      refine ⟨B, by simpa using a, b.imp id fun ⟨l, h⟩ => ⟨l, ?_⟩⟩
      have := h.weaken (D := [E]) sw .zero
      simpa [Form.lift, Expr.lift, Expr.lift_merge _ (i + 1) 1 0 0 (by omega) (by omega)] using this

/-- A judgment stays true in a context with equal types. -/
theorem Judge.swaps (sw : Sealed W) {G J} (h : Judge W us G J) : ∀ {H}, Swaps W us G H → Judge W us H J := by
  induction h with
  | bvar a =>
    intro H s
    obtain ⟨B, b, q⟩ := s.look sw a
    rcases q with rfl | ⟨l, q⟩
    · exact .bvar b
    · exact .conv (.bvar b) q
  | sort a => exact fun _ => .sort a
  | const a q c => exact fun _ => .const a q c
  | app _ _ x y => exact fun s => .app (x s) (y s)
  | lam _ _ x y => exact fun s => .lam (x s) (y (.keep _ s))
  | pi _ _ x y => exact fun s => .pi (x s) (y (.keep _ s))
  | letE _ _ _ x y z => exact fun s => .letE (x s) (y s) (z s)
  | conv _ _ x y => exact fun s => .conv (x s) (y s)
  | refl _ x => exact fun s => .refl (x s)
  | symm _ x => exact fun s => .symm (x s)
  | trans _ _ x y => exact fun s => .trans (x s) (y s)
  | sameSort a q c => exact fun _ => .sameSort a q c
  | sameConst a q c d e => exact fun _ => .sameConst a q c d e
  | sameApp _ _ x y => exact fun s => .sameApp (x s) (y s)
  | sameLam _ _ x y => exact fun s => .sameLam (x s) (y (.keep _ s))
  | samePi _ _ x y => exact fun s => .samePi (x s) (y (.keep _ s))
  | sameConv _ _ x y => exact fun s => .sameConv (x s) (y s)
  | beta _ _ x y => exact fun s => .beta (x (.keep _ s)) (y s)
  | zeta _ _ _ x y z => exact fun s => .zeta (x s) (y s) (z s)
  | eta _ x => exact fun s => .eta (x s)
  | irrelevant _ _ _ x y z => exact fun s => .irrelevant (x s) (y s) (z s)
  | rule a q c => exact fun _ => .rule a q c
  | proj a q c d e _ g x => exact fun s => .proj a q c d e (x s) g
  | sameProj a q c d e _ g x => exact fun s => .sameProj a q c d e (x s) g
  | field a q c d e f g _ i x => exact fun s => .field a q c d e f g (x s) i
  | record a q c d e _ x => exact fun s => .record a q c d e (x s)

/-- The expression has binders, and then a head equal to `h` with `n` arguments. -/
inductive Heading (W : World) (us : List Nat) (n : Nat) : List Expr → Expr → Expr → Prop
  | result {G h k es A} : Judge W us G (same k h A) → es.length = n → (∀ A B, apps k es ≠ .pi A B) → Heading W us n G h (apps k es)
  | pi {G h A B} : Heading W us n (A :: G) (h.lift 1 0) B → Heading W us n G h (.pi A B)

theorem Heading.weaken (sw : Sealed W) {D G n h x} (c : Heading W us n G h x) : ∀ {k H}, Insert [D] k G H → Heading W us n H (h.lift 1 k) (x.lift 1 k) := by
  induction c with
  | @result G h j es A s len no =>
    intro k H i
    rw [lift_apps]
    refine .result (s.weaken sw i) (by simpa using len) fun A B q => ?_
    rw [← lift_apps] at q
    generalize apps j es = y at no q
    cases y with
    | pi A B => exact no A B rfl
    | bvar i => simp only [Expr.lift] at q; split at q <;> cases q
    | _ => cases q
  | @pi G h A B _ ih =>
    intro k H i
    have := ih (.succ (A := A) i)
    rw [show (h.lift 1 0).lift 1 (k + 1) = (h.lift 1 k).lift 1 0 from Expr.lift_lift h 1 1 0 k (by omega)] at this
    exact .pi this

/-- The two expressions differ only in the form of their levels. -/
def Nearly (x w : Expr) : Prop := Alikened x w ∨ Alikened w x

theorem Nearly.apps : ∀ {es : List Expr} {k w}, Nearly (apps k es) w → ∃ k' es', w = Lanoda.Full.apps k' es' ∧ Nearly k k' ∧ es'.length = es.length
  | [], k, w, h => ⟨w, [], rfl, h, rfl⟩
  | a :: es, k, w, h => by
    obtain ⟨k', es', rfl, q, len⟩ := Nearly.apps (es := es) (k := .app k a) h
    rcases q with q | q
    · cases q with | app p q => exact ⟨_, _ :: es', rfl, .inl p, by simp [len]⟩
    · cases q with | app p q => exact ⟨_, _ :: es', rfl, .inr p, by simp [len]⟩

theorem Nearly.same (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) {G x w A B} (h : Nearly x w) (sd : Lanoda.Full.Sound W us G)
    (kx : Judge W us G (typed x A)) (kw : Judge W us G (typed w B)) : Judge W us G (same w x A) := by
  rcases h with h | h
  · have s := Judge.alikened sw lw kw sd rfl h
    exact (uniq sd (s.regular sw lw sd).2.1 kx).same s
  · exact (Judge.alikened sw lw kx sd rfl h).symm

theorem Heading.near (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) {G n h x} (c : Heading W us n G h x) : ∀ {H w A B}, Nearly x w → Swaps W us G H →
    Lanoda.Full.Sound W us H → Judge W us G (typed x A) → Judge W us H (typed w B) → Heading W us n H h w := by
  induction c with
  | @result G h j es A s len no =>
    intro H w A B q p sd kx kw
    obtain ⟨j', es', rfl, q', len'⟩ := Nearly.apps q
    obtain ⟨X, kj'⟩ := apps_head kw
    obtain ⟨Y, kj⟩ := apps_head (Judge.swaps sw kx p)
    have s1 := Nearly.same sw lw uniq q' sd kj kj'
    have s2 := Judge.swaps sw s p
    have s3 := (uniq sd (s2.regular sw lw sd).1 kj).same s2
    refine .result (s1.trans s3) (by omega) fun A B e => ?_
    rw [e] at q
    generalize Lanoda.Full.apps j es = y at no q
    rcases q with q | q <;> cases q <;> exact no _ _ rfl
  | @pi G h A0 B0 _ ih =>
    intro H w A B q p sd kx kw
    obtain ⟨A1, B1, rfl, qA, qB⟩ : ∃ A1 B1, w = .pi A1 B1 ∧ Nearly A0 A1 ∧ Nearly B0 B1 := by
      rcases q with q | q
      · cases q with | pi a b => exact ⟨_, _, rfl, .inl a, .inl b⟩
      · cases q with | pi a b => exact ⟨_, _, rfl, .inr a, .inr b⟩
    obtain ⟨_, _, kA, kB⟩ := pi_inv kx
    obtain ⟨_, _, kA', kB'⟩ := pi_inv kw
    exact .pi (ih qB (.swap p (Nearly.same sw lw uniq qA sd (Judge.swaps sw kA p) kA')) (sd.cons kA') kB kB')

/-- After its binders, the type `m` has the head `h` with `n` arguments, in the context `Rs`. -/
def Crowned (W : World) (us : List Nat) (Rs : List Term) (n : Nat) (m h : Term) : Prop :=
  ∃ S G x y, Laid W us Rs S G ∧ Sees S 0 m x ∧ Sees S 0 h y ∧ Heading W us n G y x

theorem Crowned.wide (sw : Sealed W) {Rs n m h} (e : Crowned W us Rs n m h) : ∀ {Xs}, (∃ S G, Laid W us (Xs ++ Rs) S G) → Crowned W us (Xs ++ Rs) n m h
  | [], _ => e
  | D :: Xs, ⟨_, _, f⟩ => by
    cases f with
    | cons f' lo sD hD =>
      obtain ⟨S, G, x, y, g, v, vh, c⟩ := Crowned.wide sw e (Xs := Xs) ⟨_, _, f'⟩
      obtain ⟨rfl, rfl⟩ := f'.unique g
      have st : Agrees W us _ _ := (f'.standing sw).1
      exact ⟨_, _, _, _, f'.cons lo sD hD, v.grow (v.top st f'.none), vh.grow (vh.top st f'.none), c.weaken sw .zero⟩

theorem Crowned.near (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) {Rs n m m' h} (e : Crowned W us Rs n m h) (a : Shared W us Rs m) (b : Shared W us Rs m')
    (q : ∀ S x y, Sees S 0 m x → Sees S 0 m' y → Nearly x y) : Crowned W us Rs n m' h := by
  obtain ⟨S, G, x, y, f, v, vh, c⟩ := e
  obtain ⟨_, _, x1, _, f1, v1, k1⟩ := a
  obtain ⟨_, _, x2, _, f2, v2, k2⟩ := b
  obtain ⟨rfl, rfl⟩ := f.unique f1
  obtain ⟨rfl, rfl⟩ := f.unique f2
  obtain rfl := v.unique v1
  exact ⟨S, G, x2, y, f, v2, vh, c.near sw lw uniq (q _ _ _ v v2) .refl (f.standing sw).2.1 k1 k2⟩

theorem Crowned.open (sw : Sealed W) {Rs n D b h} (e : Crowned W us Rs n (.pi D b) h) (a : Shared W us Rs (.pi D b)) :
    Crowned W us (D :: Rs) n (b.fill [.free Rs.length D] 0) h := by
  obtain ⟨S, G, x, y, f, v, vh, c⟩ := e
  obtain ⟨_, _, x1, _, f1, v1, k1⟩ := a
  obtain ⟨rfl, rfl⟩ := f.unique f1
  obtain rfl := v.unique v1
  have st := f.standing sw
  have tp := v.top st.1 f.none
  simp only [Term.top] at tp
  cases v with
  | @pi _ _ _ A B sD sb =>
    obtain ⟨_, _, hD, _⟩ := pi_inv k1
    generalize e : Expr.pi A B = x at c
    cases c with
    | result _ _ no => exact absurd e.symm (no _ _)
    | pi c =>
      cases e
      exact ⟨_, _, _, _, f.cons (by omega) sD hD, sb.open (D := D) (by omega) rfl, vh.grow (vh.top st.1 f.none), c⟩

theorem Crowned.binders (sw : Sealed W) {L m0 Fs m Rs n h} (p : Binders L m0 Fs m) (len : Rs.length = L) (a : Shared W us Rs m0) (e : Crowned W us Rs n m0 h) :
    Shared W us (Fs.reverse ++ Rs) m ∧ Crowned W us (Fs.reverse ++ Rs) n m h := by
  subst len
  induction p with
  | nil => exact ⟨a, e⟩
  | @snoc Fs D b _ ih =>
    rw [List.reverse_append]
    exact ⟨by simpa [Nat.add_comm] using ih.1.open sw, by simpa [Nat.add_comm] using ih.2.open sw ih.1⟩

/-- The head after the binders gives the head before them. -/
theorem Crowned.back (sw : Sealed W) {L m0 Fs m Rs n h} (p : Binders L m0 Fs m) (len : Rs.length = L) (a : Shared W us Rs m0) (b : Shared W us Rs h) :
    Shared W us (Fs.reverse ++ Rs) m ∧ (Crowned W us (Fs.reverse ++ Rs) n m h → Crowned W us Rs n m0 h) := by
  subst len
  induction p with
  | nil => exact ⟨a, id⟩
  | @snoc Fs D b' _ ih =>
    obtain ⟨sh, back⟩ := ih
    have op := sh.open sw
    refine ⟨by rw [List.reverse_append]; simpa [Nat.add_comm] using op, fun e => back ?_⟩
    have hw := b.wide sw (Xs := Fs.reverse) (let ⟨S, G, _, _, f, _⟩ := sh; ⟨S, G, f⟩)
    obtain ⟨S, G, x, T, f, v, k⟩ := sh
    obtain ⟨_, _, y, _, f1, vh, _⟩ := hw
    obtain ⟨rfl, rfl⟩ := f.unique f1
    have st := f.standing sw
    have tp := v.top st.1 f.none
    simp only [Term.top] at tp
    cases v with
    | @pi _ _ _ A B sD sb =>
      obtain ⟨_, _, hD, _⟩ := pi_inv k
      have g := f.cons (by omega) sD hD
      obtain ⟨S2, G2, x2, y2, f2, v2, vh2, c⟩ := e
      rw [List.reverse_append] at f2
      obtain ⟨rfl, rfl⟩ := g.unique (by simpa using f2)
      have o := sb.open (D := D) (L := (Fs.reverse ++ Rs).length) (by omega) rfl
      rw [show (Fs.reverse ++ Rs).length = Rs.length + Fs.length by simp [Nat.add_comm]] at o
      have vh3 := vh.grow (D := D) (vh.top st.1 f.none)
      rw [show (Fs.reverse ++ Rs).length = Rs.length + Fs.length by simp [Nat.add_comm]] at vh3
      rw [show (Fs.reverse ++ Rs).length = Rs.length + Fs.length by simp [Nat.add_comm]] at v2 vh2
      obtain rfl := v2.unique o
      obtain rfl := vh2.unique vh3
      exact ⟨_, _, _, _, f, .pi sD sb, vh, .pi c⟩

theorem apps_split : ∀ {as bs : List Expr} {h k : Expr}, as.length = bs.length → apps h as = apps k bs → h = k
  | [], [], _, _, _, e => e
  | [], _ :: _, _, _, l, _ => by simp at l
  | _ :: _, [], _, _, l, _ => by simp at l
  | a :: as, b :: bs, h, k, l, e => by
    have := apps_split (as := as) (bs := bs) (h := .app h a) (k := .app k b) (by simpa using l) e
    exact (Expr.app.inj this).1

/-- The head of the result is equal to the family. -/
theorem Crowned.result {Rs n p ws h} (e : Crowned W us Rs n (applied p ws) h) (no : ∀ D b, applied p ws ≠ .pi D b) (len : ws.length = n) :
    ∀ S G hx B, Laid W us Rs S G → Sees S 0 p hx → Judge W us G (typed hx B) → ∃ y A, Sees S 0 h y ∧ Judge W us G (same hx y A) := by
  intro S G hx B f v _
  obtain ⟨S', G', x, y, f', vx, vh, c⟩ := e
  obtain ⟨rfl, rfl⟩ := f.unique f'
  obtain ⟨hx', es, rfl, sh, al⟩ := vx.applied
  obtain rfl := v.unique sh
  generalize ex : apps hx es = x at c vx
  cases c with
  | @result _ _ k es' A s l' _ =>
    have := apps_split (by rw [l', ← al.length, List.length_reverse, len]) ex
    subst this
    exact ⟨y, A, vh, s⟩
  | pi c =>
    generalize applied p ws = t at vx no
    cases vx
    exact absurd rfl (no _ _)
end Lanoda.Shell
