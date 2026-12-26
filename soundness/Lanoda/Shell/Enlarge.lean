import Lanoda.Shell.Whole
/-! A larger theory: more constants, more rules, and more structures. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form
variable {W W' : World} {us : List Nat}

/-- The theory `W'` has all that `W` has. -/
structure Smaller (W W' : World) : Prop where
  constants : ∀ {c k}, W.constants c = some k → W'.constants c = some k
  rules : ∀ {r}, W.rules r → W'.rules r
  shapes : ∀ {c S}, W.shapes c = some S → W'.shapes c = some S

theorem Smaller.refl (W : World) : Smaller W W := ⟨id, id, id⟩
theorem Smaller.trans {A B C : World} (h : Smaller A B) (k : Smaller B C) : Smaller A C :=
  ⟨fun q => k.constants (h.constants q), fun q => k.rules (h.rules q), fun q => k.shapes (h.shapes q)⟩

/-- A larger theory keeps each judgment. -/
theorem Judge.larger (b : Smaller W W') {G J} (h : Judge W us G J) : Judge W' us G J := by
  induction h with
  | bvar a => exact .bvar a
  | sort a => exact .sort a
  | const a q c => exact .const (b.constants a) q c
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | conv _ _ x y => exact .conv x y
  | refl _ x => exact .refl x
  | symm _ x => exact .symm x
  | trans _ _ x y => exact .trans x y
  | sameSort a q c => exact .sameSort a q c
  | sameConst a q c d e => exact .sameConst (b.constants a) q c d e
  | sameApp _ _ x y => exact .sameApp x y
  | sameLam _ _ x y => exact .sameLam x y
  | samePi _ _ x y => exact .samePi x y
  | sameConv _ _ x y => exact .sameConv x y
  | beta _ _ x y => exact .beta x y
  | zeta _ _ _ x y z => exact .zeta x y z
  | eta _ x => exact .eta x
  | irrelevant _ _ _ x y z => exact .irrelevant x y z
  | rule a q c => exact .rule (b.rules a) q c
  | proj a q c d e _ g x => exact .proj (b.shapes a) q c d e x g
  | sameProj a q c d e _ g x => exact .sameProj (b.shapes a) q c d e x g
  | field a q c d e f g _ i x => exact .field (b.shapes a) q c d e f g x i
  | record a q c d e _ x => exact .record (b.shapes a) q c d e x

theorem scoped_widen {us vs : List Nat} (sub : ∀ m ∈ us, m ∈ vs) : ∀ {l : Level}, l.Scoped us → l.Scoped vs
  | .zero, _ => trivial
  | .succ a, h => scoped_widen (l := a) sub h
  | .max a b, h => ⟨scoped_widen (l := a) sub h.1, scoped_widen (l := b) sub h.2⟩
  | .imax a b, h => ⟨scoped_widen (l := a) sub h.1, scoped_widen (l := b) sub h.2⟩
  | .param _, h => sub _ h

/-- A judgment stays true when more universe parameters are permitted. -/
theorem Judge.widen {vs : List Nat} (sub : ∀ m ∈ us, m ∈ vs) {G J} (h : Judge W us G J) : Judge W vs G J := by
  induction h with
  | bvar a => exact .bvar a
  | sort a => exact .sort (scoped_widen sub a)
  | const a q c => exact .const a q fun l m => scoped_widen sub (c l m)
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | conv _ _ x y => exact .conv x y
  | refl _ x => exact .refl x
  | symm _ x => exact .symm x
  | trans _ _ x y => exact .trans x y
  | sameSort a q c => exact .sameSort (scoped_widen sub a) (scoped_widen sub q) c
  | sameConst a q c d e => exact .sameConst a q (fun l m => scoped_widen sub (c l m)) (fun l m => scoped_widen sub (d l m)) e
  | sameApp _ _ x y => exact .sameApp x y
  | sameLam _ _ x y => exact .sameLam x y
  | samePi _ _ x y => exact .samePi x y
  | sameConv _ _ x y => exact .sameConv x y
  | beta _ _ x y => exact .beta x y
  | zeta _ _ _ x y z => exact .zeta x y z
  | eta _ x => exact .eta x
  | irrelevant _ _ _ x y z => exact .irrelevant x y z
  | rule a q c => exact .rule a q (fun l m => scoped_widen sub (c l m))
  | proj a q c d e _ g x => exact .proj a q c (fun l m => scoped_widen sub (d l m)) e x g
  | sameProj a q c d e _ g x => exact .sameProj a q c (fun l m => scoped_widen sub (d l m)) e x g
  | field a q c d e f g _ i x => exact .field a q c (fun l m => scoped_widen sub (d l m)) e f g x i
  | record a q c d e _ x => exact .record a q c (fun l m => scoped_widen sub (d l m)) e x

theorem Agrees.larger (b : Smaller W W') {S G} (h : Agrees W us S G) : Agrees W' us S G := by
  intro n i T q
  obtain ⟨a, A, l, p, s, j⟩ := h q
  exact ⟨a, A, l, p, s, Judge.larger b j⟩

theorem Grown.larger (b : Smaller W W') {P G} (h : Grown W us P G) : Grown W' us P G := by
  induction h with
  | nil => exact .nil
  | push _ f v j ih => exact .push ih f v (Judge.larger b j)

theorem _root_.Lanoda.Full.Sound.larger (b : Smaller W W') {G} (h : Lanoda.Full.Sound W us G) : Lanoda.Full.Sound W' us G := by
  induction h with
  | nil => exact .nil
  | cons _ j ih => exact .cons ih (Judge.larger b j)

theorem Standing.larger (b : Smaller W W') {S G} (h : Standing W us S G) : Standing W' us S G :=
  ⟨Agrees.larger b h.1, Lanoda.Full.Sound.larger b h.2.1, let ⟨Q, H, f, g, r⟩ := h.2.2; ⟨Q, H, f, Grown.larger b g, r⟩⟩

/-- A term with a type keeps it. -/
theorem Able.larger (b : Smaller W W') {t} (h : Able W us t) : Able W' us t :=
  let ⟨S, G, x, T, st, s, j⟩ := h
  ⟨S, G, x, T, Standing.larger b st, s, Judge.larger b j⟩

theorem Has.larger (b : Smaller W W') {S G t T} (h : Has W us S G t T) : Has W' us S G t T :=
  let ⟨e, A, x, y, j⟩ := h
  ⟨e, A, x, y, Judge.larger b j⟩

/-- The theory with one more constant that has a type and no value. The families, the constructors, and the recursors are such constants. -/
def _root_.Lanoda.Full.World.declare (W : World) (c : Nat) (ps : List Nat) (T : Expr) : World where
  constants := W.constants.add c ⟨ps, T, none⟩
  rules := W.rules
  shapes := W.shapes

theorem smaller_declare {c ps T} (fresh : W.constants c = none) : Smaller W (W.declare c ps T) where
  constants := by
    intro d k h
    simp only [World.declare, Env.add]
    split
    · subst d; rw [fresh] at h; cases h
    · exact h
  rules := id
  shapes := id

theorem Sealed.declare (sw : Sealed W) {c ps T t} (h : Sees (fun _ => none) 0 t T) : Sealed (W.declare c ps T) where
  constant := by
    intro d k q
    simp only [World.declare, Env.add] at q
    split at q
    · cases q; exact fun n k => h.shut n (Nat.zero_le k)
    · exact sw.constant q
  rule := sw.rule
  shape := sw.shape

/-- The new constant has its type. -/
theorem declared {c ps T ms G ls} (len : ls.length = ps.length) (sc : ∀ l ∈ ls, l.Scoped ms) :
    Judge (W.declare c ps T) ms G (typed (.const c ls) (T.inst (assign ps ls))) :=
  .const (k := ⟨ps, T, none⟩) (by simp [World.declare, Env.add]) len sc

/-- A larger theory does not keep `Equal` for all terms: a new constant is `Equal` to each term in the smaller theory.
Thus `Carried` is only about the reductions that the state uses. -/
theorem equal_not_kept {c : Nat} {T} (fresh : W.constants c = none) :
    ¬ ∀ t m, Equal W us t m → Equal (W.declare c [] T) us t m := by
  intro h
  have e : Equal W us (.const c []) (.var 0) := by
    intro S G _ x T s j
    cases s
    obtain ⟨k, q, _⟩ := const_inv j
    rw [fresh] at q
    cases q
  obtain ⟨y, s, _⟩ := h _ _ e _ _ empty_standing _ _ (.const c []) (declared (ls := []) rfl (by simp))
  cases s with
  | var l => exact absurd l (by omega)
end Lanoda.Shell
