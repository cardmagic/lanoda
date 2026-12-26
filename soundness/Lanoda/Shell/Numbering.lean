import Lanoda.Shell.Delta
import Lanoda.Shell.Calculate
/-! The meaning of numerals in the theory. The literal `n` is a constant, and closed rules connect it
to the constructors `zero` and `successor`. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- The type of the natural numbers. -/
abbrev natType (nat : Nat) : Expr := .const nat []
abbrev lit (n : Nat) : Expr := .const (literal n) []

/-- What the theory must know about the natural numbers, in a correct state of the kernel. -/
structure Numbering (W : World) (R : Setting) (nat : Nat) : Prop where
  literal : ∀ {n k}, W.constants (literal n) = some k → k.params = [] ∧ k.type = natType nat
  known : ∀ {s k}, R.good s → k = 2 ∨ k = 3 → Visible s (s.array "knownName" k) →
    ∃ a : Nat, s.array "knownName" k = a ∧ s.array "nameKnown" a = k ∧ ∃ c, W.constants a = some c
  type : ∀ {s}, R.good s → Visible s (s.array "knownName" 1) →
    s.array "knownName" 1 = nat ∧ ∀ n, ∃ k, W.constants (Full.literal n) = some k
  zero : ∀ {s} {a : Nat} {k}, R.good s → s.array "nameKnown" a = 2 → W.constants a = some k →
    k.params = [] ∧ W.rules ⟨[], lit 0, .const a [], natType nat⟩
  successor : ∀ {s} {a : Nat} {k}, R.good s → s.array "nameKnown" a = 3 → W.constants a = some k →
    k.params = [] ∧ k.type = .pi (natType nat) (natType nat) ∧
      ∀ n, W.rules ⟨[], lit (n + 1), .app (.const a []) (lit n), natType nat⟩

/-- A closed rule without universe parameters is true in each context. -/
theorem rule_in (sw : Sealed W) (lw : Lawful W us) {a b A} (h : W.rules ⟨[], a, b, A⟩) (G : List Expr)
    (ea : (a.inst (assign [] [])).lift G.length 0 = a) (eb : (b.inst (assign [] [])).lift G.length 0 = b)
    (eA : (A.inst (assign [] [])).lift G.length 0 = A) :
    Judge W us G (typed a A) ∧ Judge W us G (typed b A) ∧ Judge W us G (same a b A) := by
  have up : ∀ {J}, Judge W us [] J → Judge W us G (J.lift G.length 0) := fun {J} h => by
    have := h.weaken (D := G) sw .zero
    rwa [List.append_nil] at this
  obtain ⟨x, y, _⟩ := lw.rule (ls := []) h rfl (by simp)
  have x := up x
  have y := up y
  have z := up (Judge.rule (us := us) (G := []) (ls := []) h rfl (by simp))
  simp only [Form.lift, ea, eb, eA] at x y z
  exact ⟨x, y, z⟩

variable {R : Setting} {nat : Nat} {G : List Expr}

theorem const_plain {c ls A k} (h : Judge W us G (typed (.const c ls) A)) (e : W.constants c = some k) (p : k.params = []) :
    ls = [] := by
  obtain ⟨_, a, b, _⟩ := const_inv h
  rw [e] at a
  cases a
  exact List.eq_nil_of_length_eq_zero (by rw [b, p]; rfl)

theorem Numbering.lit_in (N : Numbering W R nat) {n k} (h : W.constants (Full.literal n) = some k) :
    Judge W us G (typed (lit n) (natType nat)) := by
  obtain ⟨p, t⟩ := N.literal h
  have := Judge.const (us := us) (G := G) (ls := []) h (by simp [p]) (by simp)
  rwa [t] at this

theorem Numbering.lit_typed (N : Numbering W R nat) {n A} (h : Judge W us G (typed (lit n) A)) :
    Judge W us G (typed (lit n) (natType nat)) :=
  let ⟨_, a, _⟩ := const_inv h
  N.lit_in a

theorem Numbering.zero_in (N : Numbering W R nat) (sw : Sealed W) (lw : Lawful W us) {s} {a : Nat} {k} (g : R.good s)
    (e : s.array "nameKnown" a = 2) (c : W.constants a = some k) :
    Judge W us G (typed (lit 0) (natType nat)) ∧ Judge W us G (typed (.const a []) (natType nat)) ∧
      Judge W us G (same (lit 0) (.const a []) (natType nat)) :=
  rule_in sw lw (N.zero g e c).2 G rfl rfl rfl

theorem Numbering.successor_in (N : Numbering W R nat) (sw : Sealed W) (lw : Lawful W us) {s} {a : Nat} {k} (g : R.good s)
    (e : s.array "nameKnown" a = 3) (c : W.constants a = some k) (n) :
    Judge W us G (typed (lit (n + 1)) (natType nat)) ∧ Judge W us G (typed (.app (.const a []) (lit n)) (natType nat)) ∧
      Judge W us G (same (lit (n + 1)) (.app (.const a []) (lit n)) (natType nat)) :=
  rule_in sw lw ((N.successor g e c).2.2 n) G rfl rfl rfl

theorem Numbering.maker_in (N : Numbering W R nat) {s} {a : Nat} {k} (g : R.good s)
    (e : s.array "nameKnown" a = 3) (c : W.constants a = some k) :
    Judge W us G (typed (.const a []) (.pi (natType nat) (natType nat))) := by
  obtain ⟨p, t, _⟩ := N.successor g e c
  have := Judge.const (us := us) (G := G) (ls := []) c (by simp [p]) (by simp)
  rwa [t] at this

/-- The meaning of zero is equal to the constructor. -/
theorem NatZero.reads (N : Numbering W R nat) (sw : Sealed W) (lw : Lawful W us) {s t S x A} (g : R.good s) (h : NatZero s t)
    (v : Sees S 0 t x) (tx : Judge W us G (typed x A)) : x = lit 0 ∧ Judge W us G (typed (lit 0) (natType nat)) ∨
      ∃ a : Nat, s.array "nameKnown" a = 2 ∧ x = .const a [] ∧ Judge W us G (same (lit 0) x (natType nat)) := by
  cases h with
  | natural => cases v; exact .inl ⟨rfl, N.lit_typed tx⟩
  | const q =>
    cases v
    obtain ⟨k, c, _⟩ := const_inv tx
    obtain rfl := const_plain tx c (N.zero g q c).1
    exact .inr ⟨_, q, rfl, (N.zero_in sw lw g q c).2.2⟩

/-- The meaning of a successor is equal to the constructor with an argument. -/
theorem NatNext.reads (N : Numbering W R nat) (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us)
    {s t m S x A} (sd : Lanoda.Full.Sound W us G) (g : R.good s) (h : NatNext s t m) (v : Sees S 0 t x) (tx : Judge W us G (typed x A)) :
    ∃ (a : Nat) (y : Expr), s.array "nameKnown" a = 3 ∧ Sees S 0 m y ∧ Judge W us G (typed y (natType nat)) ∧
      Judge W us G (typed (.const a []) (.pi (natType nat) (natType nat))) ∧
      Judge W us G (same x (.app (.const a []) y) (natType nat)) := by
  cases h with
  | @natural n l r j k vis =>
    cases v
    obtain ⟨a, e1, e2, c, e3⟩ := N.known g (.inr rfl) vis
    obtain ⟨_, p, q⟩ := N.successor_in (us := us) (G := G) sw lw g e2 e3 n
    obtain ⟨_, _, _, z, _⟩ := app_inv p
    exact ⟨a, _, e2, .natural n j k, N.lit_typed z, N.maker_in g e2 e3, q⟩
  | app q =>
    cases v with
    | app vf va =>
      cases vf
      obtain ⟨_, _, p, z, _⟩ := app_inv tx
      obtain ⟨k, c, _⟩ := const_inv p
      obtain rfl := const_plain p c (N.successor g q c).1
      have mk := N.maker_in (us := us) (G := G) g q c
      have ty := (inj sd (uniq sd p mk)).1.typed z
      exact ⟨_, _, q, va, ty, mk, .refl (.app mk ty)⟩

/-- The typed theory satisfies the rules in `Naturals`. -/
theorem typing_naturals (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (k : Maintains W us R) (N : Numbering W R nat) : Naturals (typing sw inj uniq cons R e) where
  zero := by
    rintro s t m g zt zm ⟨S, G, ag, ⟨x, A, v, h⟩, ⟨y, B, v', h'⟩⟩
    rcases zt.reads N sw lw g v h with ⟨rfl, a⟩ | ⟨a, a1, rfl, a2⟩ <;>
      rcases zm.reads N sw lw g v' h' with ⟨rfl, b⟩ | ⟨b, b1, rfl, b2⟩
    · exact ag.alike sw lw v v' (.refl a)
    · exact ag.alike sw lw v v' b2
    · exact ag.alike sw lw v v' (.symm a2)
    · exact ag.alike sw lw v v' (.trans (.symm a2) b2)
  successor := by
    rintro s t m a b g nt nm ⟨S, G, ag, ⟨x, A, v, h⟩, ⟨y, B, v', h'⟩⟩
    obtain ⟨c, x', c1, sx, tx, mc, ex⟩ := nt.reads N sw lw inj uniq ag.2.1 g v h
    obtain ⟨d, y', d1, sy, ty, _, ey⟩ := nm.reads N sw lw inj uniq ag.2.1 g v' h'
    have cd : c = d := by have := k.successor g c1 d1; omega
    subst cd
    refine ⟨⟨S, G, ag, ⟨x', _, sx, tx⟩, ⟨y', _, sy, ty⟩⟩, fun q => ?_⟩
    have q := (Alike.at sw cons q S G ag _ _ _ sx sy tx ⟨_, ty⟩).1
    exact ag.alike sw lw v v' (.trans ex (.trans (.sameApp (.refl mc) q) (.symm ey)))

/-- The type of a numeral is the type of the natural numbers. -/
theorem numeral_step (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)
    (R : Setting) (e : Meant W us R) (N : Numbering W R nat) (n) :
    NumeralSpec (typing sw inj uniq cons R e) n := by
  rintro s i t c Q w _ hd z _ h
  obtain ⟨m, l, r, rfl⟩ := hd.natural_of z
  refine known_step w fun u wu hu vis _ => ?_
  obtain ⟨en, ex⟩ := N.type w.good vis
  rw [en] at hu
  refine h u _ wu.1 wu.2 hu (fun S G ag _ _ => ?_) rfl
  obtain ⟨k, q⟩ := ex m
  obtain ⟨p, t⟩ := N.literal q
  obtain ⟨v, tv⟩ := lw.type (ls := []) q (by simp [p]) (by simp)
  rw [t] at tv
  have tv := tv.weaken (D := G) sw .zero
  rw [List.append_nil] at tv
  exact ⟨⟨_, _, .natural m l r, .const nat [], N.lit_in q⟩, _, _, _, .const nat [], .sort v, tv⟩

/-- The constructor form of a numeral is equal to the numeral. -/
theorem typing_counting (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) (R : Setting) (e : Meant W us R)
    (N : Numbering W R nat) : Counting R where
  zero := by
    intro s l r g vis
    obtain ⟨a, e1, e2, c, e3⟩ := N.known g (.inl rfl) vis
    rw [e.rel, e1]
    refine .of fun S G ag x v => ?_
    cases v
    refine ⟨_, .const a [], fun T h => ?_⟩
    obtain ⟨p, q, z⟩ := N.zero_in (us := us) (G := G) sw lw g e2 e3
    exact ⟨(uniq ag.2.1 p h).typed q, (uniq ag.2.1 p h).same z⟩
  successor := by
    intro s n l r j k g vis
    obtain ⟨a, e1, e2, c, e3⟩ := N.known g (.inr rfl) vis
    rw [e.rel, e1]
    refine .of fun S G ag x v => ?_
    cases v
    refine ⟨_, .app (.const a []) (.natural n j k), fun T h => ?_⟩
    obtain ⟨p, q, z⟩ := N.successor_in (us := us) (G := G) sw lw g e2 e3 n
    exact ⟨(uniq ag.2.1 p h).typed q, (uniq ag.2.1 p h).same z⟩

/-- What the theory must know about the calculations: the definition of an operation, applied to
two literals, is equal to the literal of the result, or to `true` or `false`. -/
structure Calculates (W : World) (us : List Nat) (R : Setting) (nat : Nat) : Prop where
  truth : ∀ {s k}, R.good s → k = 21 ∨ k = 22 → Visible s (s.array "knownName" k) → ∃ a : Nat, s.array "knownName" k = a
  equation : ∀ {s op} {c : Nat} {k}, R.good s → Active s c op → W.constants c = some k →
    k.params = [] ∧ ∃ out : Nat, k.type = .pi (natType nat) (.pi (natType nat) (.const out [])) ∧
      ∀ {x y z} {v : Nat}, Answer s op x y z → Reads z (.const v []) ∨ (∃ n l r, z = .natural n l r ∧ v = Full.literal n) →
        Judge W us [] (same (.app (.app (.const c []) (lit x)) (lit y)) (.const v []) (.const out []))

/-- The meaning of a term with a number is equal to the literal. -/
theorem Valued.reads (N : Numbering W R nat) (sw : Sealed W) (lw : Lawful W us) {s m x S e A} (g : R.good s)
    (h : Valued s m x) (v : Sees S 0 m e) (te : Judge W us G (typed e A)) : Judge W us G (same e (lit x) (natType nat)) := by
  cases h with
  | natural => cases v; exact .refl (N.lit_typed te)
  | zero q =>
    rcases (NatZero.const q).reads N sw lw g v te with ⟨rfl, a⟩ | ⟨_, _, rfl, a⟩
    · exact .refl a
    · exact .symm a

/-- The typed theory has the rules for the calculations. -/
theorem typing_reckoner (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) (R : Setting)
    (e : Meant W us R) (N : Numbering W R nat) (K : Calculates W us R nat) : Reckoner R where
  successor := by
    intro s c ls a m x l r g kn rm vm
    rw [e.rel] at rm ⊢
    intro S G ag t T0 v h
    cases v with
    | app vf va =>
      cases vf
      obtain ⟨_, _, p, z, _⟩ := app_inv h
      obtain ⟨k, q, _⟩ := const_inv p
      obtain rfl := const_plain p q (N.successor g kn q).1
      have mk := N.maker_in (us := us) (G := G) g kn q
      have ty := (inj ag.2.1 (uniq ag.2.1 p mk)).1.typed z
      obtain ⟨y, vy, st⟩ := rm S G ag _ _ va ty
      obtain ⟨t1, s1⟩ := st _ ty
      refine ⟨_, .natural (x + 1) l r, .of uniq (sd := ag.2.1) (A := natType nat) fun _ => ?_⟩
      obtain ⟨b1, _, b3⟩ := N.successor_in (us := us) (G := G) sw lw g kn q x
      exact ⟨.app mk ty, b1, .trans (.sameApp (.refl mk) (.trans s1 (vm.reads N sw lw g vy t1))) (.symm b3)⟩
  operate := by
    intro s c ls a b m m' x y z op g ac rm vm rm' vm' an
    rw [e.rel] at rm rm' ⊢
    intro S G ag t T0 v h0
    cases v with
    | app vf vb =>
      cases vf with
      | app vf va =>
        cases vf
        rename_i c0
        obtain ⟨_, _, p0, tb0, _⟩ := app_inv h0
        obtain ⟨_, _, _, ta0, _⟩ := app_inv p0
        obtain ⟨ya, wa, sa⟩ := rm S G ag _ _ va ta0
        obtain ⟨yb, wb, sb⟩ := rm' S G ag _ _ vb tb0
        obtain ⟨v, vz, mean⟩ : ∃ v : Nat, (∀ S, Sees S 0 z (.const v [])) ∧
            (Reads z (.const v []) ∨ ∃ n l r, z = .natural n l r ∧ v = Full.literal n) := by
          cases an with
          | number => exact ⟨_, fun _ => .natural _ _ _, .inr ⟨_, _, _, rfl, rfl⟩⟩
          | truth q vis =>
            obtain ⟨v, hv⟩ := K.truth g (by grind) vis
            rw [hv]; exact ⟨v, fun _ => .const v [], .inl (.const v [])⟩
        refine ⟨_, vz S, fun T h => ?_⟩
        obtain ⟨_, _, p, tb, _⟩ := app_inv h
        obtain ⟨_, _, q, ta, _⟩ := app_inv p
        obtain ⟨k, d, _⟩ := const_inv q
        obtain ⟨pk, out, tk, eqs⟩ := K.equation g ac d
        have eq := eqs an mean
        obtain rfl := const_plain q d pk
        have mk : Judge W us G (typed (.const c0 []) (.pi (natType nat) (.pi (natType nat) (.const out [])))) := by
          have := Judge.const (us := us) (G := G) (ls := []) d (by simp [pk]) (by simp)
          rwa [tk] at this
        have ta := (inj ag.2.1 (uniq ag.2.1 q mk)).1.typed ta
        have mf := Judge.app mk ta
        have tb := (inj ag.2.1 (uniq ag.2.1 p mf)).1.typed tb
        obtain ⟨a1, a2⟩ := sa _ ta
        obtain ⟨b1, b2⟩ := sb _ tb
        have ea := a2.trans (vm.reads N sw lw g wa a1)
        have eb := b2.trans (vm'.reads N sw lw g wb b1)
        have up : ∀ {J}, Judge W us [] J → Judge W us G (J.lift G.length 0) := fun {J} h => by
          have := h.weaken (D := G) sw .zero
          rwa [List.append_nil] at this
        have tv := up (eq.regular sw lw .nil).2.1
        exact Steps.of uniq (sd := ag.2.1) (A := .const out []) (fun _ => ⟨.app mf tb, tv, .trans (.sameApp (.sameApp (.refl mk) ea) eb) (up eq)⟩) T h

end Lanoda.Shell
