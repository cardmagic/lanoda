import Lanoda.Shell.Accepted
/-! Computation rules in the theory. A theory stays correct when it gets a closed rule whose two sides have the same type. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us ms : List Nat}

theorem smaller_compute (r : Rule) : Smaller W (W.compute r) := ⟨id, .inl, id⟩

theorem Evenly.larger {V : World} {r} (b : Smaller W V) (h : Evenly W r) : Evenly V r :=
  ⟨Judge.larger b h.left, Judge.larger b h.right, let ⟨l, j⟩ := h.sort; ⟨l, Judge.larger b j⟩, h.seen⟩

theorem Tame.compute (tm : Tame W) {r} (b : Evenly W r) : Tame (W.compute r) := by
  refine ⟨tm.constant, ?_, tm.shape⟩
  rintro q (e | rfl)
  · exact tm.rule e
  · obtain ⟨l, j⟩ := b.sort
    exact ⟨Judge.within b.left rfl, Judge.within b.right rfl, Judge.within j rfl⟩

theorem Sealed.compute (sw : Sealed W) {r} (b : Evenly W r) : Sealed (W.compute r) := by
  refine ⟨sw.constant, ?_, sw.shape⟩
  rintro q (e | rfl)
  · exact sw.rule e
  · obtain ⟨_, _, _, x, y, z⟩ := b.seen
    exact ⟨fun n k => x.shut n (Nat.zero_le k), fun n k => y.shut n (Nat.zero_le k), fun n k => z.shut n (Nat.zero_le k)⟩

theorem Lawful.compute (tm : Tame W) (lw : ∀ ms, Lawful W ms) {r} (b : Evenly W r) (pr : Projective (W.compute r) ms) : Lawful (W.compute r) ms := by
  have up : ∀ {G J}, Judge W ms G J → Judge (W.compute r) ms G J := fun j => Judge.larger (smaller_compute r) j
  refine ⟨?_, ?_, ?_, pr.fieldType, pr.fieldSame, pr.fieldValue, pr.record⟩
  · intro d q ls e len sc
    obtain ⟨l, j⟩ := (lw ms).type e len sc
    exact ⟨l, up j⟩
  · intro d q ls ks e len sc sk eq
    obtain ⟨l, j⟩ := (lw ms).levels e len sc sk eq
    exact ⟨l, up j⟩
  · rintro q ls (e | rfl) len sc
    · obtain ⟨x, y, l, z⟩ := (lw ms).rule e len sc
      exact ⟨up x, up y, l, up z⟩
    · obtain ⟨l, j⟩ := b.sort
      have k := fun p m => assign_scoped (ms := ms) len sc (p := p) m
      exact ⟨up (Judge.inst tm k b.left), up (Judge.inst tm k b.right), _, up (Judge.inst tm k j)⟩

theorem Definitional.compute (df : Definitional W) {r} (b : Evenly W r) : Definitional (W.compute r) where
  founded := ⟨df.founded.tame.compute b, Sealed.compute df.founded.tight b, fun _ => Lawful.compute df.founded.tame df.founded.lawful b (projective_none df.shapes)⟩
  shapes := df.shapes
  small := df.small

theorem smaller_computes : ∀ {rs : List Rule} {W : World}, Smaller W (W.computes rs)
  | [], W => .refl W
  | r :: rs, _ => (smaller_compute r).trans (smaller_computes (rs := rs))

/-- Correct rules keep the theory correct. Each rule is correct in the theory without the new rules, so the sequence of the rules is not important. -/
theorem Definitional.computes : ∀ {rs : List Rule} {W : World}, Definitional W → (∀ r ∈ rs, Evenly W r) → Definitional (W.computes rs)
  | [], _, df, _ => df
  | r :: rs, W, df, b => Definitional.computes (rs := rs) (W := W.compute r) (Definitional.compute df (b r (List.mem_cons_self ..)))
      fun q m => (b q (List.mem_cons_of_mem _ m)).larger (smaller_compute r)

theorem computes_rule : ∀ {rs : List Rule} {W : World} {r}, r ∈ rs → (W.computes rs).rules r
  | q :: rs, W, r, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact (smaller_computes (rs := rs) (W := W.compute r)).rules (.inr rfl)
    · exact computes_rule (rs := rs) (W := W.compute q) m

/-- A rule makes the two sides equal after they get arguments. -/
theorem rule_spine (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {G r ls es C} (sd : Lanoda.Full.Sound W us G) (q : W.rules r)
    (len : ls.length = r.params.length) (sc : ∀ l ∈ ls, l.Scoped us) (k : Judge W us G (typed (apps (r.left.inst (assign r.params ls)) es) C)) :
    Judge W us G (same (apps (r.left.inst (assign r.params ls)) es) (apps (r.right.inst (assign r.params ls)) es) C) :=
  same_spine inj uniq sw lw sd (.rule q len sc) k

/-- The function over the last variable has the product type in the context without that variable. -/
theorem Bears.close {Rs D m h} (e : Bears W us (D :: Rs) m h) : Bears W us Rs (.pi D (m.bind Rs.length 1 0)) (.lam D (h.bind Rs.length 1 0)) := by
  obtain ⟨S, G, x, y, l, f, v, k, vh, kh⟩ := e
  cases f with
  | cons f lo sD hD => exact ⟨_, _, _, _, _, f, .pi sD v.close, .pi hD k, .lam sD vh.close, .lam hD kh⟩

/-- The function over the last variables has the product type in the context without these variables. -/
theorem Bears.telescope {Rs : List Term} : ∀ {Xs : List Term} {m h}, Bears W us (Xs ++ Rs) m h →
    Bears W us Rs (Shell.telescope 6 Rs.length 0 Xs.reverse (m.abs Rs.length Xs.length)) (Shell.telescope 5 Rs.length 0 Xs.reverse (h.abs Rs.length Xs.length))
  | [], m, h, e => by simpa [Shell.telescope, abs_zero] using e
  | D :: Xs, m, h, e => by
    have := Bears.telescope (Xs := Xs) (Bears.close e)
    rw [List.length_append, Nat.add_comm Xs.length, abs_pi, abs_lam] at this
    simp only [List.reverse_cons, telescope_snoc, List.length_reverse, Nat.zero_add]
    simpa [binder] using this

/-- Two terms with the same type in the context `Ts` make a correct rule. -/
theorem evenly_of {Ts : List Term} {m a b} (h : Bears W us Ts.reverse m a) (k : Bears W us Ts.reverse m b) : ∃ x y t,
    Sees (fun _ => none) 0 (Shell.telescope 5 0 0 Ts (a.abs 0 Ts.length)) x ∧ Sees (fun _ => none) 0 (Shell.telescope 5 0 0 Ts (b.abs 0 Ts.length)) y ∧
      Sees (fun _ => none) 0 (Shell.telescope 6 0 0 Ts (m.abs 0 Ts.length)) t ∧ Evenly W ⟨us, x, y, t⟩ := by
  have h1 := Bears.telescope (Rs := []) (Xs := Ts.reverse) (by simpa using h)
  have k1 := Bears.telescope (Rs := []) (Xs := Ts.reverse) (by simpa using k)
  simp only [List.reverse_reverse, List.length_reverse, List.length_nil] at h1 k1
  obtain ⟨_, _, t, x, l, f1, v, j, w, i⟩ := h1
  obtain ⟨_, _, t', y, _, f2, v', _, w', i'⟩ := k1
  cases f1
  cases f2
  obtain rfl := v.unique v'
  exact ⟨x, y, t, w, w', v, i, i', ⟨l, j⟩, _, _, _, w, w', v⟩

/-- The terms of the two lists are equal in pairs. -/
inductive Matching (W : World) (us : List Nat) (G : List Expr) : List Expr → List Expr → Prop
  | nil : Matching W us G [] []
  | cons {a b A as bs} : Judge W us G (same a b A) → Matching W us G as bs → Matching W us G (a :: as) (b :: bs)

/-- Types with inert constants at the head are equal only when they have the same constant, equal levels, and equal arguments. Such a type is not a function type.
These are properties of the theory, and not of the kernel. `Injective` says this only for function types. No proof of them is here. -/
structure Separate (W : World) (us : List Nat) : Prop where
  family : ∀ {G : List Expr} {c d : Nat} {ls ks : List Level} {as bs : List Expr} {l : Level}, Lanoda.Full.Sound W us G → Inert W c → Inert W d →
    Judge W us G (typed (apps (.const c ls) as) (.sort l)) → Types W us G (apps (.const c ls) as) (apps (.const d ks) bs) → c = d ∧ LevelsEquiv ls ks ∧ Matching W us G as bs
  product : ∀ {G : List Expr} {c : Nat} {ls : List Level} {as : List Expr} {A B : Expr}, Lanoda.Full.Sound W us G → Inert W c →
    ¬Types W us G (.pi A B) (apps (.const c ls) as)

/-- No rule of the theory has the constant `c` in its result. This is true for a family before the theory gets a later definition or a rule of a recursor. -/
def Unspoken (W : World) (c : Nat) : Prop := ∀ r, W.rules r → ¬r.right.Uses (· = c)

theorem Matching.length {G as bs} (h : Matching W us G as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Arguments that are equal in pairs make equal applications of a term that has a type. -/
theorem Matching.spine (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {G as bs} (sd : Lanoda.Full.Sound W us G) (h : Matching W us G as bs) :
    ∀ {f g A C}, Judge W us G (same f g A) → Judge W us G (typed (apps f as) C) → Judge W us G (same (apps f as) (apps g bs) C) := by
  induction h with
  | nil => exact fun s k => ((uniq sd (s.regular sw lw sd).1 k)).same s
  | @cons a b A as bs e _ ih =>
    intro f g T C s k
    have k' : Judge W us G (typed (apps (.app f a) as) C) := k
    obtain ⟨_, q⟩ := apps_head k'
    obtain ⟨A1, B1, kf, ka, _⟩ := app_inv q
    exact ih (.sameApp ((uniq sd (s.regular sw lw sd).1 kf).same s) ((uniq sd (e.regular sw lw sd).1 ka).same e)) k'

/-- When the arguments of two families are equal, the motive gives equal types for the indices. `ps` and `qs` are the parameters. -/
theorem Matching.motive (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {G ps qs as bs f x C}
    (sd : Lanoda.Full.Sound W us G) (len : ps.length = qs.length) (e : Matching W us G (ps ++ as) (qs ++ bs)) (k : Judge W us G (typed (apps f (as ++ [x])) C)) :
    Judge W us G (same (apps f (as ++ [x])) (apps f (bs ++ [x])) C) := by
  have cut : ∀ {ps qs : List Expr}, ps.length = qs.length → Matching W us G (ps ++ as) (qs ++ bs) → Matching W us G as bs := by
    intro ps
    induction ps with
    | nil => intro qs q h; cases qs with
      | nil => exact h
      | cons => simp at q
    | cons p ps ih => intro qs q h; cases qs with
      | nil => simp at q
      | cons r qs => cases h with | cons _ h => exact ih (by simpa using q) h
  have m := cut len e
  obtain ⟨_, kf⟩ := apps_head k
  have kx : ∃ X, Judge W us G (typed x X) := by
    rw [apps_snoc] at k
    obtain ⟨_, _, _, kx, _⟩ := app_inv k
    exact ⟨_, kx⟩
  obtain ⟨X, kx⟩ := kx
  have snoc : ∀ {as bs}, Matching W us G as bs → Matching W us G (as ++ [x]) (bs ++ [x]) := by
    intro as bs h
    induction h with
    | nil => exact .cons (.refl kx) .nil
    | cons a _ ih => exact .cons a ih
  exact (snoc m).spine sw lw inj uniq sd (.refl kf) k
end Lanoda.Shell
