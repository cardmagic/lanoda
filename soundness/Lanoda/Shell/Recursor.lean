import Lanoda.Shell.Fields
/-! `reduce_recursor`: the arguments on the stack after a rule of a recursor. -/
namespace Lanoda.Shell
open Kernel

/-- The terms of the list are in the array, from the place `p`. The state `u` gives their meaning. -/
def Slots (u : State) (a : Int → Int) (p : Int) (l : List Term) : Prop :=
  ∀ i (h : i < l.length), Holds u (a (p + i)) l[i]

theorem Slots.left {u a p l m} (h : Slots u a p (l ++ m)) : Slots u a p l := fun i q => by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left q] at this

theorem Slots.right {u a p l m} (h : Slots u a p (l ++ m)) : Slots u a (p + l.length) m := fun i q => by
  have := h (l.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Int.add_assoc] using this

theorem Slots.append {u a p l m} (h : Slots u a p l) (k : Slots u a (p + l.length) m) :
    Slots u a p (l ++ m) := fun i q => by
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    have := k (i - l.length) (by simp at q; omega)
    rwa [show p + (l.length : Int) + ((i - l.length : Nat) : Int) = p + i by omega] at this

theorem Slots.head {u a p x l} (h : Slots u a p (x :: l)) : Holds u (a p) x := by
  have := h 0 (by simp)
  simpa using this

theorem Slots.one {u a p x} (h : Holds u (a p) x) : Slots u a p [x] := fun i q => by
  obtain rfl : i = 0 := by simpa using q
  simpa using h

theorem Slots.same {u a b p l} (h : Slots u a p l) (e : ∀ j, p ≤ j → j < p + l.length → b j = a j) :
    Slots u b p l := fun i q => by rw [e _ (by omega) (by omega)]; exact h i q

/-- One more value at the end. -/
theorem Slots.store {u a p l x v} (h : Slots u a p l) (hx : Holds u v x) :
    Slots u (setAt a (p + l.length) v) p (l ++ [x]) :=
  (h.same fun j _ q => by simp only [setAt]; rw [ite_eq_right (by omega)]).append (.one (by simpa [setAt] using hx))

def recursorRest (k : Nat) : Stmt := dropParts k f_reduce_recursor.body

/-- The three loops at the end of `reduce_recursor`. The arguments after the major premise stay at the
bottom. The fields `fs` of the constructor and then the arguments `ks` for the rule go above them. -/
theorem move_arguments {n base m x} {u : State} {f : Frame} {zs is ks fs ps : List Term} {Q : Int → State → Prop}
    (hs : Core u) (pu : Pile u base (zs ++ x :: (is ++ ks))) (top : u.scalar "stackTop" ≤ 2 ^ 28)
    (fk : f "keep" = ks.length) (ff : f "fields" = fs.length) (few : fs.length ≤ 2 ^ 40)
    (fb : f "bottom" = base + zs.length) (fc : f "scratch" = u.scalar "stackTop" + fs.length)
    (hm : Holds u (f "major") (applied m (fs ++ ps)))
    (h : ∀ v, Near u v → (∀ j < base, v.array "stack" j = u.array "stack" j) →
      v.scalar "result" = f "value" → Pile v base (zs ++ (fs ++ ks)) →
      base + (zs ++ (fs ++ ks)).length ≤ 2 ^ 28 → Q 0 v) :
    Wp program n (recursorRest 27) f u fun r _ v => Ends Q r v := by
  have pt := pu.top
  have pr := pu.range
  simp at pt pr
  have hk : Slots u (u.array "stack") (u.scalar "stackTop" - ks.length) ks := by
    have : Slots u (u.array "stack") base ((zs ++ x :: is) ++ ks) := by
      intro i h
      have := pu.value i (by simpa using h)
      simpa using this
    have := this.right
    rwa [show base + ((zs ++ x :: is).length : Int) = u.scalar "stackTop" - ks.length by
      simp; omega] at this
  have hz : Slots u (u.array "stack") base zs := Slots.left fun i h => pu.value i h
  simp [recursorRest, dropParts, f_reduce_recursor, binary, truth]
  have cap : (program.width "stack").capacity = 268435456 := by decide
  refine wp_loop (fun g v => (∀ y, y ≠ "index" → g y = f y) ∧ v.scalar = u.scalar ∧
    (∀ a, a ≠ "stack" → v.array a = u.array a) ∧
    (∀ j < u.scalar "stackTop", v.array "stack" j = u.array "stack" j) ∧ ∃ xs ys, ks = xs ++ ys ∧
      g "index" = (xs.length : Int) ∧ Slots u (v.array "stack") (f "scratch") xs)
    ⟨fun y q => by simp [q], rfl, fun _ _ => rfl, fun _ _ => rfl, [], ks, rfl, by simp,
      fun i q => by simp at q⟩ ?_
  rintro k g v _ ⟨sg, sv, av, lv, xs, ys, ek, gi, hx⟩
  have ln : (ks.length : Int) = xs.length + ys.length := by rw [ek]; simp
  simp [binary, truth, gi, sg, fk, sv]
  refine ⟨fun z => ?_, fun z => ?_⟩
  rotate_left
  · intros
    rcases ys with _ | ⟨y, ys⟩
    · simp at ln; omega
    have e1 : wrap (f "scratch" + (xs.length : Int)) = f "scratch" + xs.length := wrap_small (by omega) (by omega)
    have e2 : wrap (wrap (u.scalar "stackTop" - (ks.length : Int)) + xs.length) =
        u.scalar "stackTop" - ks.length + xs.length := by
      have e : wrap (u.scalar "stackTop" - (ks.length : Int)) = u.scalar "stackTop" - ks.length :=
        wrap_small (by omega) (by omega)
      rw [e, wrap_small (by omega) (by omega)]
    simp only [List.length_cons] at ln
    refine ⟨fun y q => by simp [q, sg], fun a q => by simp [q, av], fun j q => ?_, xs ++ [y], ⟨ys, by simp [ek]⟩,
      by rw [wrap_small (by omega) (by omega)]; simp, ?_⟩
    · rw [e1]; simp only [setAt]; rw [ite_eq_right (by omega)]; exact lv j q
    · rw [e1, e2]
      refine hx.store ?_
      rw [lv _ (by omega)]
      exact (Slots.right (l := xs) (by rw [← ek]; exact hk)).head
  obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain rfl : ks = xs := by simpa using ek
  refine wp_loop (fun g' w => (∀ y, y ≠ "index" → y ≠ "major" → g' y = f y) ∧ w.scalar = u.scalar ∧
    (∀ a, a ≠ "stack" → w.array a = u.array a) ∧
    (∀ j < f "bottom", w.array "stack" j = u.array "stack" j) ∧
    Slots u (w.array "stack") (f "scratch") ks ∧ ∃ xs ys, fs = xs ++ ys ∧ f "bottom" + xs.length ≤ 2 ^ 28 ∧
      g' "index" = (xs.length : Int) ∧ Holds u (g' "major") (applied m (ys ++ ps)) ∧
      Slots u (w.array "stack") (f "bottom") xs)
    ⟨fun y q _ => by simp [q, sg], sv, av, fun j q => lv j (by omega), hx, [], fs, rfl, by simp; omega, by simp,
      by simpa [sg] using hm, fun i q => by simp at q⟩ ?_
  rintro k g' w _ ⟨sg', sw, aw, lw, hc, xs, ys, ef, room, gi', hm', hx'⟩
  have lf : (fs.length : Int) = xs.length + ys.length := by rw [ef]; simp
  simp [binary, truth, gi', sg', ff, sw]
  refine ⟨fun z => ?_, fun z => ?_⟩
  rotate_left
  · intros
    rcases ys with _ | ⟨y, ys⟩
    · simp at lf; omega
    simp only [List.length_cons] at lf
    have e1 : wrap (f "bottom" + (xs.length : Int)) = f "bottom" + xs.length := wrap_small (by omega) (by omega)
    obtain ⟨ha, hy⟩ : Holds u (u.array "nodeLeft" (g' "major")) (applied m (ys ++ ps)) ∧
        Holds u (u.array "nodeRight" (g' "major")) y := by cases hm'; exact ⟨by assumption, by assumption⟩
    rw [e1, aw "nodeLeft" (by decide), aw "nodeRight" (by decide)]
    refine ⟨fun y q p => by simp [q, p, sg'], fun a q => by simp [q, aw], fun j q => ?_,
      hc.same fun j q _ => ?_, xs ++ [y], ys, by simp [ef], by simp; omega,
      by rw [wrap_small (by omega) (by omega)]; simp, ha, hx'.store hy⟩
    · simp only [setAt]; rw [ite_eq_right (by omega)]; exact lw j q
    · simp only [setAt]; rw [ite_eq_right (by omega)]
  obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain rfl : fs = xs := by simpa using ef
  refine wp_loop (fun g'' o => (∀ y, y ≠ "index" → y ≠ "major" → g'' y = f y) ∧ o.scalar = u.scalar ∧
    (∀ a, a ≠ "stack" → o.array a = u.array a) ∧
    (∀ j < f "bottom", o.array "stack" j = u.array "stack" j) ∧
    Slots u (o.array "stack") (f "scratch") ks ∧ Slots u (o.array "stack") (f "bottom") fs ∧
    ∃ xs ys, ks = xs ++ ys ∧ f "bottom" + fs.length + xs.length ≤ 2 ^ 28 ∧
      g'' "index" = (xs.length : Int) ∧ Slots u (o.array "stack") (f "bottom" + fs.length) xs)
    ⟨fun y q p => by simp [q, p, sg'], sw, aw, lw, hc, hx', [], ks, rfl, by simp; omega, by simp,
      fun i q => by simp at q⟩ ?_
  rintro k g'' o _ ⟨sg'', so, ao, lo, hc', hf, xs, ys, ek', room', gi'', hx''⟩
  have ln' : (ks.length : Int) = xs.length + ys.length := by rw [ek']; simp
  simp [binary, truth, gi'', sg'', ff, fk, so]
  have e0 : wrap (f "bottom" + (fs.length : Int)) = f "bottom" + fs.length := wrap_small (by omega) (by omega)
  refine ⟨fun z => ?_, fun z => ?_⟩
  rotate_left
  · intros
    rcases ys with _ | ⟨y, ys⟩
    · simp at ln'; omega
    simp only [List.length_cons] at ln'
    have e1 : wrap (f "bottom" + (fs.length : Int) + xs.length) = f "bottom" + fs.length + xs.length :=
      wrap_small (by omega) (by omega)
    have e2 : wrap (f "scratch" + (xs.length : Int)) = f "scratch" + xs.length := wrap_small (by omega) (by omega)
    rw [e0] at *
    rw [e1] at *
    rw [e2]
    refine ⟨fun y q p => by simp [q, p, sg''], fun a q => by simp [q, ao], fun j q => ?_,
      hc'.same fun j q _ => ?_, hf.same fun j q _ => ?_, xs ++ [y], ⟨ys, by simp [ek']⟩, by simp; omega,
      by rw [wrap_small (by omega) (by omega)]; simp,
      hx''.store (Slots.right (l := xs) (by rw [← ek']; exact hc')).head⟩
    · simp only [setAt]; rw [ite_eq_right (by omega)]; exact lo j q
    · simp only [setAt]; rw [ite_eq_right (by omega)]
    · simp only [setAt]; rw [ite_eq_right (by omega)]
  obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
  obtain rfl : ks = xs := by simpa using ek'
  rw [e0, wrap_small (by omega) (by omega)]
  have near : Near u ⟨set (set u.scalar "stackTop" (f "bottom" + fs.length + ks.length)) "result" (f "value"),
      o.array⟩ := ⟨ao, fun x h1 h2 => by simp [h1, h2]⟩
  refine h _ near (fun j q => lo j (by omega)) (by simp) ⟨by simp; omega, fun i q => ?_, by omega, by simp; omega⟩
    (by simp; omega)
  refine (near.grow hs.levels).holds ?_
  have low : Slots u (o.array "stack") base zs := hz.same fun j _ q => lo j (by omega)
  exact low.append (by rw [← fb]; exact hf.append hx'') i q

/-- `head_of` changes only the result, for each number that it gets. -/
theorem head_of_any {n s i} {Q : Int → State → Prop}
    (h : ∀ j, Q 0 { s with scalar := set s.scalar "result" j }) : Runs program n "head_of" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_head_of) rfl rfl ?_
    simp [f_head_of, binary, truth]
    refine wp_loop (fun _ u => u = s) rfl ?_
    rintro k f u _ rfl
    simp [binary, truth]
    intros
    exact h _

/-- A change of the family cache, the result, and the stack. -/
structure Found (s t : State) : Prop where
  arrays : ∀ a, a ≠ "recursorFamily" → t.array a = s.array a
  scalars : ∀ x, x ≠ "result" → t.scalar x = s.scalar x

/-- `m` is the term `t` without its first `k` binders. -/
inductive Below : Nat → Term → Term → Prop
  | zero {t} : Below 0 t t
  | succ {k D b m} : Below k b m → Below (k + 1) (.pi D b) m

theorem Below.next {k t D b} (h : Below k t (.pi D b)) : Below (k + 1) t b := by
  generalize e : Term.pi D b = m at h
  induction h with
  | zero => subst e; exact .succ .zero
  | succ _ ih => exact .succ (ih e)

/-- `F` is the family of the recursor `c`: the head of the type of the major premise. -/
def FamilyOf (s : State) (c F : Int) : Prop := ∃ us t k D b ls vs, Entry s "constantType" c us t ∧
  Below k t (.pi D b) ∧ D = applied (.const F ls) vs ∧ (k : Int) = s.array "recursorParameters" c +
    s.array "recursorMotives" c + s.array "recursorMinors" c + s.array "recursorIndices" c

theorem FamilyOf.went {R : Setting} {base s t c F} (h : FamilyOf s c F) (w : Went R base s t) : FamilyOf t c F := by
  obtain ⟨us, x, k, D, b, ls, vs, e, r⟩ := h
  refine ⟨us, x, k, D, b, ls, vs, e.grow w.grow (w.arrays _ (by decide)) (w.arrays _ (by decide)), ?_⟩
  rw [w.arrays _ (by decide), w.arrays _ (by decide), w.arrays _ (by decide), w.arrays _ (by decide)]
  exact r

theorem Below.unique {k t m} (h : Below k t m) : ∀ {m'}, Below k t m' → m = m' := by
  induction h with
  | _ => first
    | (intro m' q; cases q; rfl)
    | (rename_i ih; intro m' q; cases q with | _ => rename_i q; exact ih q)

theorem FamilyOf.unique {s c F F'} (h : FamilyOf s c F) (k : FamilyOf s c F') : F = F' := by
  obtain ⟨_, x, k1, D, b, ls, vs, e, bl, r⟩ := h
  obtain ⟨_, x', k2, D', b', ls', vs', e', bl', r'⟩ := k
  obtain rfl := e.holds.unique e'.holds
  obtain rfl : k1 = k2 := by omega
  have q := bl.unique bl'
  injection q with q _
  rw [r.1, r'.1] at q
  obtain ⟨q, _⟩ := applied_inj (k := .const F' ls') (h := .const F ls) rfl rfl q
  injection q

theorem FamilyOf.back {R : Setting} {base s t c F us x} (h : FamilyOf t c F) (w : Went R base s t)
    (e : Entry s "constantType" c us x) : FamilyOf s c F := by
  obtain ⟨_, x', k, D, b, ls, vs, e', bl, r⟩ := h
  have := e'.holds
  rw [w.arrays _ (by decide)] at this
  obtain rfl := this.unique (w.grow.holds e.holds)
  rw [w.arrays _ (by decide), w.arrays _ (by decide), w.arrays _ (by decide), w.arrays _ (by decide)] at r
  exact ⟨us, x', k, D, b, ls, vs, e, bl, r⟩

/-- The state after `family_of_recursor` stores the family `F` of `c`. -/
def familied (s : State) (c F : Int) : State :=
  ⟨set s.scalar "result" F, set s.array "recursorFamily" (setAt (s.array "recursorFamily") c F)⟩

/-- The cache of families holds only correct families. -/
structure Families (R : Setting) : Prop where
  bounds : ∀ {s c}, R.good s → s.array "constantKind" c = 8 → ∃ a b d e : Nat,
    s.array "recursorParameters" c = a ∧ s.array "recursorMotives" c = b ∧
    s.array "recursorMinors" c = d ∧ s.array "recursorIndices" c = e ∧ a + b + d ≤ 2 ^ 28 ∧ e ≤ 2 ^ 28
  type : ∀ {s c}, R.good s → Visible s c → ∃ us t, Entry s "constantType" c us t
  cached : ∀ {s c}, R.good s → s.array "recursorFamily" c ≠ 0 → FamilyOf s c (s.array "recursorFamily" c)
  store : ∀ {s c F}, R.good s → FamilyOf s c F → R.good (familied s c F)

/-- A change of the family cache keeps the state correct. -/
theorem Inv.found {R : Setting} {s u base} (w : Inv R s) (o : Found s u) (g : R.good u) : Went R base s u := by
  obtain ⟨x, y, gr⟩ := stores_keep (t := u) w.core w.tables
    (fun a q => o.arrays a (by rintro rfl; exact absurd q (by decide)))
    fun a q => o.scalars a (by rintro rfl; exact absurd q (by decide))
  have num := w.numbers
  have e1 := o.scalars "fuel" (by decide)
  have e2 := o.scalars "walkEpoch" (by decide)
  have ec : cost u = cost s := by simp only [cost, e1, e2]
  refine ⟨⟨x, y, fun x => by rw [o.arrays _ (by decide)]; exact w.zeroed x,
    by rw [o.arrays _ (by decide), e2]; exact w.stamps,
    ⟨by rw [e1]; exact num.fuel, by rw [e2]; exact num.epoch, by rw [ec]; exact num.cost,
      by rw [o.scalars _ (by decide)]; exact num.stack⟩, fun k hk => ?_, fun b hb k hk => ?_, g, (gr.numerals w.numerals).1⟩, gr,
    fun k _ => by rw [o.arrays _ (by decide)], fun b hb => o.arrays b (by rintro rfl; revert hb; decide),
    fun x hx => o.scalars x (by rintro rfl; revert hx; decide), Int.le_of_eq ec⟩
  · rw [o.arrays _ (by decide), o.scalars _ (by decide)] at hk
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded k hk
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [o.arrays _ (by decide)]; exact y1.grow gr (o.arrays _ (by decide)) (o.arrays _ (by decide))
    · rw [o.arrays _ (by decide)]; exact gr.lists y2
    · rw [o.arrays _ (by decide)]; exact gr.holds y3
  · rw [o.arrays b (by rintro rfl; revert hb; decide)] at hk ⊢
    obtain ⟨t, m, x1, x2, x3⟩ := w.reduced b hb k hk
    exact ⟨t, m, gr.holds x1, gr.holds x2, x3⟩

/-- `family_of_recursor` gives the family, and changes only its cache and the result. -/
theorem family_of_recursor_entry {R : Setting} (E : Families R) {n s c us t} {Q : Int → State → Prop} (w : Inv R s)
    (en : Entry s "constantType" c us t) (k8 : s.array "constantKind" c = 8)
    (h : ∀ u, Found s u → (∀ base, Went R base s u) → FamilyOf s c (u.scalar "result") → Q 0 u) :
    Runs program n "family_of_recursor" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_family_of_recursor) rfl rfl ?_
    simp [f_family_of_recursor, binary, truth]
    intros
    refine ⟨fun q => h _ ⟨fun _ _ => rfl, fun x q => by simp [q]⟩ (fun _ => w.result _) (by simpa using E.cached w.good q), fun _ => ?_⟩
    intros
    obtain ⟨a, b, d, e, ha, hb, hd, he, l1, l2⟩ := E.bounds w.good k8
    have e1 : wrap (wrap (wrap ((a : Int) + b) + d) + e) = ((a + b + d + e : Nat) : Int) := by
      rw [show wrap ((a : Int) + b) = a + b from wrap_small (by omega) (by omega),
        show wrap ((a : Int) + b + d) = a + b + d from wrap_small (by omega) (by omega),
        wrap_small (by omega) (by omega)]
      omega
    refine wp_loop (fun f u => f "name" = c ∧ (∃ j, u = { s with scalar := set s.scalar "result" j }) ∧ ∃ i j m, i + j = a + b + d + e ∧ f "skip" = (j : Int) ∧
      Holds s (f "term") m ∧ Below i t m)
      ⟨by simp, ⟨_, rfl⟩, 0, a + b + d + e, t, by omega, by simp [ha, hb, hd, he, e1], by simpa using en.holds, .zero⟩ ?_
    rintro k f u _ ⟨fc, ⟨r, rfl⟩, i, j, m, ij, fj, hm, bm⟩
    simp [binary, truth, fj, fc]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl : j = 0 := by omega
      intro _ _ q
      obtain ⟨D, b', rfl, hD, _⟩ := hm.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      have hs := (w.result (base := 0) r)
      intros
      refine head_of_spec hs.inv.core (hs.grow.holds hD) fun p x vs hx _ ex => ?_
      simp only [set_set] at hx ⊢
      intro _ _ q3
      intros
      have hx := hx
      obtain ⟨ls, rfl, _⟩ := hx.const_of (by simpa [tagOf] using q3)
      have fo : FamilyOf s c (s.array "nodeLeft" p) := ⟨us, t, i, D, b', ls, vs, en, bm, ex.symm, by omega⟩
      have g := E.store w.good fo
      have fd : Found s (familied s c (s.array "nodeLeft" p)) :=
        ⟨fun a q => by simp [familied, q], fun x q => by simp [familied, q]⟩
      have := h _ fd (fun _ => w.found fd g) (by simpa [familied] using fo)
      simpa [familied] using this
    · intro _ _ q
      obtain ⟨D, b', rfl, _, hb'⟩ := hm.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      intros
      exact ⟨⟨_, rfl⟩, i + 1, j, by omega, by rw [wrap_small (by omega) (by omega)]; omega, _, hb', bm.next⟩

theorem family_of_recursor_spec {R : Setting} (E : Families R) {n s c} {Q : Int → State → Prop} (w : Inv R s)
    (vi : Visible s c) (k8 : s.array "constantKind" c = 8)
    (h : ∀ u, Found s u → (∀ base, Went R base s u) → FamilyOf s c (u.scalar "result") → Q 0 u) :
    Runs program n "family_of_recursor" [c] s Q := by
  obtain ⟨us, t, en⟩ := E.type w.good vi
  exact family_of_recursor_entry E w en k8 h

/-- The place of the rule for the constructor `k` in the table of rules. -/
abbrev rulePlace (s : State) (c k : Int) : Int :=
  wrap (s.array "recursorRuleStart" c + s.array "constructorIndex" k)

/-- `c` is a visible recursor, and `k` is a constructor with a rule in its table. -/
structure Ruled (s : State) (c k : Int) : Prop where
  kind : s.array "constantKind" c = 8
  visible : s.array "constantJob" c ≠ 0 ∧ s.array "constantJob" c < s.scalar "currentDeclaration"
  maker : s.array "constantKind" k = 7
  index : s.array "constructorIndex" k < s.array "recursorRuleCount" c
  rule : s.array "ruleConstructor" (rulePlace s c k) = k

/-- The value `v` of the rule for `k`, with the universe names `us` and `count` fields. -/
structure RuleEntry (s : State) (c k : Int) (count : Nat) (us : List Nat) (v : Term) : Prop where
  width : s.array "ruleFields" (rulePlace s c k) = count
  small : count ≤ 2 ^ 28
  names : Names s (s.array "constantLevels" c) us
  nodup : us.Nodup
  value : Holds s (s.array "ruleValue" (rulePlace s c k)) v
  closes : Closes v

/-- The tables of recursors are correct: the relation has the rule for each constructor in them. In
`rule`, the arguments `ks` are the parameters, the motives, and the minor premises. `is` are the indices,
and `fs` are the fields of the constructor. -/
structure Computes (R : Setting) : Prop extends Families R where
  rule : ∀ {s c k}, R.good s → Ruled s c k → ∃ count us v, RuleEntry s c k count us v ∧
    ∀ ls ms (is ks fs ps : List Term) m,
      s.array "recursorParameters" c + s.array "recursorMotives" c + s.array "recursorMinors" c = ks.length →
      s.array "recursorIndices" c = is.length → fs.length = count → Like m (v.instLevels (assign us ls)) →
      R (applied (.const c ls) (applied (.const k ms) (fs ++ ps) :: (is ++ ks))) (applied m (fs ++ ks))

/-- The rules for a recursor that gets an application of a constructor. In `rule`, `zs`
are the arguments after the major premise. -/
structure RecursorRule (R : Setting) : Prop extends Families R where
  argument : ∀ {h x y} (zs ys : List Term), R x y → R (applied h (zs ++ x :: ys)) (applied h (zs ++ y :: ys))
  rule : ∀ {s c k}, R.good s → Ruled s c k → ∃ count us v, RuleEntry s c k count us v ∧
    ∀ ls ms (zs is ks fs ps : List Term) m,
      s.array "recursorParameters" c + s.array "recursorMotives" c + s.array "recursorMinors" c = ks.length →
      s.array "recursorIndices" c = is.length → fs.length = count → Like m (v.instLevels (assign us ls)) →
      R (applied (.const c ls) (zs ++ applied (.const k ms) (fs ++ ps) :: (is ++ ks)))
        (applied m (zs ++ (fs ++ ks)))

/-- `reduce_recursor` after it has the reduced major premise `M`. -/
theorem apply_rule {R : Setting} (rr : Reduces R.rel) (E : RecursorRule R) {n z base c x M ls} {s : State}
    {f : Frame} {zs is ks : List Term} {Q : Int → State → Prop} (wz : Went R base z s)
    (paid : cost s + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hd : Holds s (f "head") (.const c ls))
    (fn : f "name" = c) (fk : f "keep" = ks.length) (fp : f "position" = is.length + ks.length)
    (kc : s.array "constantKind" c = 8)
    (vis : s.array "constantJob" c ≠ 0 ∧ s.array "constantJob" c < s.scalar "currentDeclaration")
    (ek : s.array "recursorParameters" c + s.array "recursorMotives" c + s.array "recursorMinors" c = ks.length)
    (ei : s.array "recursorIndices" c = is.length)
    (pu : Pile s base (zs ++ x :: (is ++ ks))) (hM : Holds s (f "major") M) (rM : R x M) (cM : Closes M)
    (cl : Closes (applied (.const c ls) (zs ++ x :: (is ++ ks))))
    (h : ∀ r u ws, Went R base z u → Grow s u → Pile u base ws → base + ws.length ≤ 2 ^ 28 →
      (r ≠ 0 → ws = zs ++ x :: (is ++ ks)) → (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧
        R (applied (.const c ls) (zs ++ x :: (is ++ ks))) (applied m ws) ∧ Closes (applied m ws)) → Q r u) :
    Wp program n (recursorRest 12) f s fun r _ u => Ends Q r u := by
  have num := wz.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have pt := pu.top
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  have stop : ∀ u, Found s u → (∀ b, Went R b s u) → ∀ r, r ≠ 0 → Q r u := fun u fu wu r q =>
    h r u _ (wz.trans (wu base) (Int.le_refl _)) (wu 0).grow ⟨by rw [fu.scalars _ (by decide)]; exact pt, fun i q => by
      rw [fu.arrays _ (by decide)]; exact (wu 0).grow.holds (pu.value i q), pu.range⟩ (by omega) (fun _ => rfl)
      fun e => absurd e q
  obtain ⟨hl⟩ : Nonempty (Lists s (s.array "nodeRight" (f "head")) ls) := by
    cases hd; exact ⟨by assumption⟩
  rw [show recursorRest 12 = .seq (firstPart (recursorRest 12)) (.seq (firstPart (recursorRest 13))
    (.seq (firstPart (recursorRest 14)) (.seq (firstPart (recursorRest 15)) (.seq (firstPart (recursorRest 16))
    (.seq (firstPart (recursorRest 17)) (.seq (firstPart (recursorRest 18)) (.seq (firstPart (recursorRest 19))
    (.seq (firstPart (recursorRest 20)) (.seq (firstPart (recursorRest 21)) (.seq (firstPart (recursorRest 22))
    (.seq (firstPart (recursorRest 23)) (.seq (firstPart (recursorRest 24)) (.seq (firstPart (recursorRest 25))
    (.seq (firstPart (recursorRest 26)) (recursorRest 27))))))))))))))) from rfl]
  have tail := @move_arguments n base
  generalize recursorRest 27 = rest at tail ⊢
  simp [recursorRest, firstPart, dropParts, f_reduce_recursor, binary, truth, fn, fk, fp]
  refine head_of_spec wz.inv.core hM fun j m vs hm nm em => ?_
  have f1 : Found s { s with scalar := set s.scalar "result" j } := ⟨fun _ _ => rfl, fun x q => by simp [q]⟩
  have g1 : ∀ b, Went R b s { s with scalar := set s.scalar "result" j } := fun _ => wz.inv.result j
  simp
  intros
  refine ⟨fun _ => stop _ f1 g1 _ (by decide), fun q3 => ?_⟩
  obtain ⟨ms, rfl, _⟩ := hm.const_of (by simpa [tagOf] using q3)
  simp only at em ⊢
  generalize s.array "nodeLeft" j = k at em ⊢
  intros
  refine ⟨fun km => ?_, fun _ => stop _ f1 g1 _ (by decide)⟩
  intros
  refine family_of_recursor_spec E.toFamilies (g1 0).inv ⟨vis.1, .inl vis.2⟩ kc fun u fu gu _ => ?_
  have g2 : ∀ b, Went R b s u := fun b => (g1 b).trans (gu b) (Int.le_refl _)
  have f2 : Found s u := ⟨fun a q => by simp [fu.arrays a q], fun x q => by simp [fu.scalars x q, q]⟩
  have so := g2 0
  intros
  refine ⟨fun _ => ?_, fun _ => stop _ f2 g2 _ (by decide)⟩
  rw [f2.arrays "recursorRuleStart" (by decide), f2.arrays "constructorIndex" (by decide),
    f2.arrays "recursorRuleCount" (by decide), f2.arrays "ruleConstructor" (by decide),
    f2.arrays "ruleFields" (by decide)]
  intro _ _ _ _ _ _ _ _ qi _ _ qr _ _
  obtain ⟨count, us, v, en, rule⟩ := E.rule wz.inv.good ⟨kc, vis, km, qi, qr⟩
  have ec := en.width
  have small := en.small
  change s.array "ruleFields" (wrap _) = _ at ec
  rw [ec]
  refine argument_count_spec (so.grow.holds hM) (hM.height wz.inv.core wz.inv.tables) fun m' vs' nm' em' => ?_
  obtain ⟨rfl, rfl⟩ := applied_inj nm' rfl (em'.trans em.symm)
  subst em'
  have f3 : Found s { u with scalar := set u.scalar "result" vs'.length } :=
    ⟨f2.arrays, fun x q => by simp [q, f2.scalars x q]⟩
  have g3 : ∀ b, Went R b s { u with scalar := set u.scalar "result" vs'.length } := fun b =>
    (g2 b).trans ((g2 b).inv.result _) (Int.le_refl _)
  have so3 := g3 0
  refine ⟨fun le => ?_, fun _ => stop _ f3 g3 _ (by decide)⟩
  simp at le
  obtain ⟨fs, ps, rfl, lf⟩ : ∃ fs ps, vs' = fs ++ ps ∧ fs.length = count :=
    ⟨vs'.take count, vs'.drop count, (List.take_append_drop _ _).symm, by simp; omega⟩
  intros
  have a3 := f3.arrays
  simp only at a3
  have e3 : ({ u with scalar := set u.scalar "result" (fs ++ ps).length } : State).scalar "walkEpoch" =
    s.scalar "walkEpoch" := f3.scalars _ (by decide)
  rw [a3 "ruleValue" (by decide), a3 "constantLevels" (by decide), a3 "nodeRight" (by decide)]
  refine instantiate_universes_spec so3.inv.core so3.inv.tables (fun x => ?_) (so3.grow.holds en.value)
    (en.names.grow so3.grow) (so3.grow.lists hl) en.nodup so3.inv.stamps (by rw [e3]; omega)
    fun o m ko _ ho lk => ?_
  · have := wz.inv.zeroed x
    rwa [← a3 _ (by decide)] at this
  intros
  have q4 := soft_kept (e := 1) ⟨ko.core, ko.tables, ko.grow, ko.outside, ko.stamps, ko.epoch⟩
  have so4 := so3.grow.trans q4.grow
  have o1 : o.scalar "stackTop" = s.scalar "stackTop" :=
    (ko.outside.scalars _ (by decide)).trans (f3.scalars _ (by decide))
  have o2 : o.array "stack" = s.array "stack" := (ko.outside.arrays _ (by decide)).trans (a3 _ (by decide))
  have o3 : o.scalar "fuel" = s.scalar "fuel" :=
    (ko.outside.scalars _ (by decide)).trans (f3.scalars _ (by decide))
  have o4 := ko.epoch
  rw [e3] at o4
  have co : cost o = o.scalar "walkEpoch" + 2 ^ 32 * o.scalar "fuel" := rfl
  have wo : Went R base z o := (wz.trans (g3 base) (Int.le_refl _)).paid q4 ⟨by omega, by omega, by omega, by rw [o1]; exact n4⟩
    (fun _ _ => by rw [ko.outside.arrays _ (by decide)]) (by omega)
  have po : Pile o base (zs ++ x :: (is ++ ks)) := ⟨by rw [o1]; exact pt, fun i q => by
    rw [o2]; exact so4.holds (pu.value i q), pu.range⟩
  have lz : s.scalar "stackTop" = base + (zs.length + (is.length + ks.length + 1)) := by simpa using pt
  have b0 := pu.range.1
  obtain ⟨cc, cv⟩ := closes_applied.1 cl
  obtain ⟨_, cf⟩ := closes_applied.1 cM
  refine tail (m := .const k ms) (fs := fs) (ps := ps) wo.inv.core po (by omega) (by simpa using fk)
    (by simp [lf]) (by omega) ?_ ?_ (by simpa using so4.holds hM) fun v nv lv rv pv bv => ?_
  · simp only [o1]
    simp
    rw [show wrap (s.scalar "stackTop" - 1) = s.scalar "stackTop" - 1 from wrap_small (by omega) (by omega),
      wrap_small (by omega) (by omega)]; omega
  · simp only [o1]
    simp [lf]
    exact wrap_small (by omega) (by omega)
  have nu := wo.inv.numbers
  have v1 : cost v = cost o := by
    simp only [cost]; rw [nv.scalars _ (by decide) (by decide), nv.scalars _ (by decide) (by decide)]
  have wv : Went R base z v := wo.paid (soft_near wo.inv.core wo.inv.tables nv)
    ⟨by rw [nv.scalars _ (by decide) (by decide)]; exact nu.fuel,
      by rw [nv.scalars _ (by decide) (by decide)]; exact nu.epoch, by rw [v1]; exact nu.cost,
      by rw [pv.top]; omega⟩ lv (by rw [v1]; exact wo.cost)
  have gv := nv.grow wo.inv.core.levels
  refine h 0 v _ wv (so4.trans gv) pv bv (fun q => absurd rfl q) fun _ => ⟨m, ?_, ?_, ?_⟩
  · rw [rv]; simpa using gv.holds ho
  · exact rr.trans (E.argument zs (is ++ ks) rM) (rule ls ms zs is ks fs ps m ek ei lf lk)
  · refine closes_applied.2 ⟨?_, fun y hy => ?_⟩
    · simp only [Closes]; rw [lk.bound, instLevels_bound]; exact en.closes
    · simp only [List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact cv y (by simp [hy])
      · exact cf y (by simp [hy])
      · exact cv y (by simp [hy])

/-- What a function that replaces the major premise `t` of the visible recursor `c` must do. `ok` selects
the recursors. -/
def MajorSpec (R : Setting) (name : String) (ok : State → Int → Prop) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, ok s c → Inv R s → Defines R s → Holds s i t → Closes t → R.able t →
    s.array "constantKind" c = 8 → Visible s c →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧ R t m ∧ Closes m) → Q r u) →
    Runs program n name [c, i] s Q

/-- The recursors that `singleton_major` gets. They are from an earlier declaration. -/
def Singular (s : State) (c : Int) : Prop := s.array "recursorSingleton" c = 1 ∧ s.array "constantJob" c < s.scalar "currentDeclaration"

/-- What `natural_constructor` must do. -/
def LiteralSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {s i t} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → tagOf s i = 9 → R.able t →
    (∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) →
    Runs program n "natural_constructor" [i] s Q

/-- What `reduce_quotient` must do. -/
def QuotientSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {s c ls base vs} {Q : Int → State → Prop}, Inv R s → Defines R s → s.array "constantKind" c = 5 →
    Pile s base vs → Closes (applied (.const c ls) vs) → R.able (applied (.const c ls) vs) →
    (∀ r u ws, Went R base s u → Pile u base ws → base + ws.length ≤ 2 ^ 28 →
      (r ≠ 0 → ws = vs) → (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧
        R (applied (.const c ls) vs) (applied m ws) ∧ Closes (applied m ws)) → Q r u) →
    Runs program n "reduce_quotient" [c, base] s Q

/-- The real function `reduce_recursor`, when the functions that it calls are correct. -/
theorem reduce_recursor_step {R : Setting} (rr : Reduces R.rel) (E : RecursorRule R) {n}
    (hq : ∀ m < n, QuotientSpec R m) (hs : ∀ m < n, MajorSpec R "singleton_major" Singular m)
    (ht : ∀ m < n, MajorSpec R "structure_major" (fun _ _ => True) m) (hl : ∀ m < n, LiteralSpec R m)
    (hx : ∀ m < n, TextSpec R m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) : RecursorSpec R n := by
  intro z s i t base vs Q wz paid zn dz hd tag pu cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_reduce_recursor) rfl rfl ?_
    obtain ⟨ls, rfl, hls⟩ := hd.const_of tag
    have num := wz.inv.numbers
    have pt := pu.top
    have ds := dz.went wz
    have finish := @apply_rule R rr E n z base
    generalize ec : s.array "nodeLeft" i = c at *
    suffices w : Wp program n (recursorRest 0) (set (set (fun _ => 0) "base" base) "head" i) s
        fun r _ u => Ends Q r u by
      refine w.mono fun r f u e => ?_
      cases r <;> exact e
    rw [show recursorRest 0 = .seq (firstPart (recursorRest 0)) (.seq (firstPart (recursorRest 1))
      (.seq (firstPart (recursorRest 2)) (.seq (firstPart (recursorRest 3)) (.seq (firstPart (recursorRest 4))
      (.seq (firstPart (recursorRest 5)) (.seq (firstPart (recursorRest 6)) (.seq (firstPart (recursorRest 7))
      (.seq (firstPart (recursorRest 8)) (.seq (firstPart (recursorRest 9)) (.seq (firstPart (recursorRest 10))
      (.seq (firstPart (recursorRest 11)) (recursorRest 12)))))))))))) from rfl]
    generalize recursorRest 12 = rest at finish ⊢
    simp [recursorRest, firstPart, dropParts, f_reduce_recursor, binary, truth, ec]
    have stop : ∀ {u}, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
        ∀ r, r ≠ 0 → Q r u := fun {u} wu tu r q =>
      h r u vs (wz.trans wu (by omega)) wu.grow (pu.went (by rw [← pt]; exact wu) tu)
        (by have := num.stack; omega) (fun _ => rfl) fun e => absurd e q
    have self := Went.refl (base := s.scalar "stackTop") wz.inv
    intros
    refine ⟨fun k5 => hq n (by omega) wz.inv ds k5 pu cl ab fun r u ws wu pw bw e1 e2 => ⟨fun q => ?_, fun q => ?_⟩, fun _ => ?_⟩
    · exact h 0 u ws (wz.trans wu (Int.le_refl _)) wu.grow pw bw (fun e => absurd rfl e) fun _ => e2 q
    · exact h 1 u ws (wz.trans wu (Int.le_refl _)) wu.grow pw bw (fun _ => e1 q) fun e => absurd e (by decide)
    refine ⟨fun _ => stop self rfl _ (by decide), fun k8 => ?_⟩
    obtain ⟨a, b, d, e, ha, hb, hc, he, l1, l2⟩ := E.bounds wz.inv.good k8
    intros
    refine ⟨fun _ => stop self rfl _ (by decide), fun j0 => ?_⟩
    intros
    refine ⟨fun j1 => ?_, fun _ => stop self rfl _ (by decide)⟩
    intros
    refine ⟨fun room => ?_, fun _ => stop self rfl _ (by decide)⟩
    have b0 := pu.range.1
    have n4 := num.stack
    have e1 : wrap (wrap ((a : Int) + b) + d) = a + b + d := by
      rw [show wrap ((a : Int) + b) = a + b from wrap_small (by omega) (by omega)]
      exact wrap_small (by omega) (by omega)
    have e2 : wrap ((a : Int) + b + d + e) = a + b + d + e := wrap_small (by omega) (by omega)
    have e3 : wrap (s.scalar "stackTop" - base) = vs.length := by
      rw [wrap_small (by omega) (by omega)]; omega
    have e4 : wrap (s.scalar "stackTop" - 1) = s.scalar "stackTop" - 1 := wrap_small (by omega) (by omega)
    rw [ha, hb, hc, he, e1, e2, e3] at room
    have e5 : wrap (s.scalar "stackTop" - 1 - ((a : Int) + b + d + e)) = s.scalar "stackTop" - 1 - (a + b + d + e) :=
      wrap_small (by omega) (by omega)
    simp only [ha, hb, hc, he, e1, e2, e4, e5]
    obtain ⟨zs, x, is, ks, rfl, li, lk⟩ : ∃ zs x is ks, vs = zs ++ x :: (is ++ ks) ∧ is.length = e ∧
        ks.length = a + b + d := by
      refine ⟨vs.take (vs.length - 1 - (a + b + d + e)), vs[vs.length - 1 - (a + b + d + e)],
        (vs.drop (vs.length - (a + b + d + e))).take e, (vs.drop (vs.length - (a + b + d + e))).drop e, ?_, ?_, ?_⟩
      · rw [List.take_append_drop]
        conv => lhs; rw [← List.take_append_drop (vs.length - 1 - (a + b + d + e)) vs]
        rw [List.drop_eq_getElem_cons (by omega),
          show vs.length - 1 - (a + b + d + e) + 1 = vs.length - (a + b + d + e) by omega]
      · simp; omega
      · simp; omega
    have lz : s.scalar "stackTop" = base + (zs.length + (is.length + ks.length + 1)) := by simpa using pt
    have hx0 : Holds s (s.array "stack" (s.scalar "stackTop" - 1 - (a + b + d + e))) x := by
      have := pu.value zs.length (by simp)
      rw [show s.scalar "stackTop" - 1 - ((a : Int) + b + d + e) = base + zs.length by omega]
      simpa using this
    obtain ⟨cc, cv⟩ := closes_applied.1 cl
    have cx : Closes x := cv x (by simp)
    have ax : R.able x := (R.ableApplied ab).2 x (by simp)
    generalize s.array "stack" (s.scalar "stackTop" - 1 - (a + b + d + e)) = p at hx0 ⊢
    have last : ∀ {v : State} {g : Frame} {M}, Went R (s.scalar "stackTop") s v →
        v.scalar "stackTop" = s.scalar "stackTop" → Holds v (g "major") M → R x M → Closes M →
        g "head" = i → g "name" = c → g "keep" = a + b + d → g "position" = a + b + d + e →
        Wp program n rest g v fun r _ u => Ends Q r u := by
      intro v g M wv tv hM rM cM g1 g2 g3 g4
      have cc := wv.cost
      refine finish (c := c) (ls := ls) (x := x) (M := M) (zs := zs) (is := is) (ks := ks)
        (wz.trans wv (by omega)) (by omega) zn (by rw [g1]; exact wv.grow.holds hd) g2 (by rw [g3]; omega)
        (by rw [g4]; omega) (by rw [wv.arrays _ (by decide)]; exact k8)
        (by rw [wv.arrays _ (by decide), wv.scalars _ (by decide)]; exact ⟨j0, j1⟩)
        (by rw [wv.arrays _ (by decide), wv.arrays _ (by decide), wv.arrays _ (by decide), ha, hb, hc]; omega)
        (by rw [wv.arrays _ (by decide), he, li]) (pu.went (by rw [← pt]; exact wv) tv) hM rM cM cl
        fun r u ws w1 g1 => h r u ws w1 (wv.grow.trans g1)
    intros
    refine ⟨fun one => hs n (by omega) ⟨one, j1⟩ wz.inv ds hx0 cx ax k8 ⟨j0, .inl j1⟩ fun r v wv tv y => ⟨fun q => ?_, fun _ => ?_⟩, fun _ => ?_⟩
    obtain ⟨y, hy, ry, cy⟩ := y q
    rotate_left
    obtain ⟨y, hy, ry, cy⟩ : ∃ y, Holds v p y ∧ R x y ∧ Closes y := ⟨x, wv.grow.holds hx0, rr.refl x, cx⟩
    rotate_left
    have wv := self
    have tv : s.scalar "stackTop" = s.scalar "stackTop" := rfl
    obtain ⟨y, hy, ry, cy⟩ : ∃ y, Holds s p y ∧ R x y ∧ Closes y := ⟨x, hx0, rr.refl x, cx⟩
    all_goals
      refine hf n (by omega) wv.inv (ds.went wv) hy cy (R.ableStep ax ry) fun v2 M w2 t2 hM rM cM => ?_
      rw [tv] at w2 t2
      have wx := wv.trans w2 (Int.le_refl _)
      have dx := ds.went wx
      have rx := rr.trans ry rM
      have kx : v2.array "constantKind" c = 8 := by rw [wx.arrays _ (by decide)]; exact k8
      intros
      refine ⟨fun l9 => ?_, fun _ => ?_⟩
      · refine hl n (by omega) w2.inv dx hM (by simpa [tagOf] using l9) (R.ableStep ax rx) fun v3 N w3 t3 hN rN cN => ?_
        rw [t2] at w3 t3
        exact last (wx.trans w3 (Int.le_refl _)) t3 (by simpa using hN) (rr.trans rx rN) cN (by simp) (by simp)
          (by simp) (by simp)
      intros
      refine ⟨fun l10 => ?_, fun _ => ?_⟩
      · refine hx n (by omega) w2.inv dx hM (by simpa [tagOf] using l10) (R.ableStep ax rx) fun v3 N w3 t3 hN rN cN => ?_
        rw [t2] at w3 t3
        refine hf n (by omega) w3.inv (dx.went w3) hN cN (R.ableStep (R.ableStep ax rx) rN) fun v4 K w4 t4 hK rK cK => ?_
        rw [t3] at w4 t4
        exact last ((wx.trans w3 (Int.le_refl _)).trans w4 (Int.le_refl _)) t4 (by simpa using hK)
          (rr.trans (rr.trans rx rN) rK) cK (by simp) (by simp) (by simp) (by simp)
      · refine ht n (by omega) trivial w2.inv dx hM cM (R.ableStep ax rx) kx (by
          simp only [Visible]
          rw [wx.arrays _ (by decide), wx.scalars _ (by decide)]; exact ⟨j0, .inl j1⟩) fun r v3 w3 t3 y3 => ?_
        rw [t2] at w3 t3
        refine ⟨fun q3 => ?_, fun _ => ?_⟩
        · obtain ⟨N, hN, rN, cN⟩ := y3 q3
          exact last (wx.trans w3 (Int.le_refl _)) t3 (by simpa using hN) (rr.trans rx rN) cN (by simp) (by simp)
            (by simp) (by simp)
        · exact last (wx.trans w3 (Int.le_refl _)) t3 (by simpa using w3.grow.holds hM) rx cM (by simp) (by simp)
            (by simp) (by simp)

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- A step in an argument of an application is a step of the application. -/
theorem Steps.argument (sw : Sealed W) (cons : Conservative W us) {S G t a b f x y} (st : Standing W us S G) (sf : Sees S 0 t f) (sx : Sees S 0 a x) (sy : Sees S 0 b y)
    (h : Steps W us G x y) : Steps W us G (.app f x) (.app f y) := by
  intro T t
  have st' := st
  obtain ⟨_, _, P, H, g, gr, mv, rn⟩ := st
  obtain ⟨A, B, tf, tx, z⟩ := app_inv t
  obtain ⟨ty, xy⟩ := h _ tx
  have s := Judge.sameApp (.refl tf) xy
  have k := cons st' gr mv rn (.app sf sx) (.app sf sy) (.app tf tx) (.app tf ty) (s.ren sw rn)
  exact ⟨z.typed k.2, z.same k.1⟩

theorem applied_append {h : Term} (vs ws : List Term) : applied h (vs ++ ws) = applied (applied h ws) vs := by
  simp [applied, List.foldr_append]

theorem Equal.argument (sw : Sealed W) (cons : Conservative W us) {h x y : Term} (zs ys : List Term)
    (e : Equal W us x y) : Equal W us (Shell.applied h (zs ++ x :: ys)) (Shell.applied h (zs ++ y :: ys)) := by
  rw [applied_append, applied_append]
  refine Equal.applied ?_ zs
  intro S G pl g T s tg
  obtain ⟨f, a, rfl, sf, sx⟩ := Sees.of_app (f := Shell.applied h ys) (a := x) s
  obtain ⟨_, _, _, ta, _⟩ := app_inv tg
  obtain ⟨b, q, k⟩ := e S G pl _ _ sx ta
  exact ⟨_, Sees.app (f := Shell.applied h ys) sf q, k.argument sw cons pl sf sx q⟩

/-- The typed theory satisfies `RecursorRule` when the tables are correct. -/
theorem typing_recursors (sw : Sealed W) (inj : Injective W us) (cons : Conservative W us) (R : Setting)
    (e : Meant W us R) (H : Computes R) : RecursorRule R where
  argument zs ys h := by rw [e.rel] at h ⊢; exact Equal.argument sw cons zs ys h
  toFamilies := H.toFamilies
  rule g r := by
    obtain ⟨count, vs, v, en, k⟩ := H.rule g r
    refine ⟨count, vs, v, en, fun ls ms zs is ks fs ps m a b c l => ?_⟩
    rw [applied_append zs, applied_append zs]
    have rr : Reduces R.rel := e.rel ▸ reduces_equal sw inj
    exact rr.applied zs (k ls ms is ks fs ps m a b c l)

end Lanoda.Shell
