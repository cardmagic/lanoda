import Lanoda.Shell.Structures
import Lanoda.Shell.Records
/-! `infer_projection`: the type of a projection. -/
namespace Lanoda.Shell
open Kernel

/-- `C` is what is left of the function type `t` when it gets the arguments `as`. The first argument
comes first. -/
inductive Strip : Term → List Term → Term → Prop
  | nil {t} : Strip t [] t
  | cons {D b a as C} : Strip (b.fill [a] 0) as C → Strip (.pi D b) (a :: as) C

theorem Strip.snoc {t as D b a} (h : Strip t as (.pi D b)) : Strip t (as ++ [a]) (b.fill [a] 0) := by
  generalize e : Term.pi D b = C at h
  induction h with
  | nil => subst e; exact .cons .nil
  | cons _ ih => exact .cons (ih e)

/-- One more binder, when the arguments are substituted at the end. -/
theorem Strip.next {t xs D b a} (cx : ∀ x ∈ xs, Term.bound x = 0) (h : Strip t as ((Term.pi D b).fill xs 0)) :
    Strip t (as ++ [a]) (b.fill (a :: xs) 0) := by
  rw [fill_cons xs cx]
  exact Strip.snoc h

/-- The first `n` projections of `r`. The last one comes first. -/
def fields (c : Int) (r : Term) : Nat → List Term
  | 0 => []
  | n + 1 => .proj c n r :: fields c r n

theorem fields_length (c r) : ∀ n, (fields c r n).length = n
  | 0 => rfl
  | n + 1 => by simp [fields, fields_length c r n]

theorem fields_bound {c r} (cl : Term.bound r = 0) : ∀ {n}, ∀ x ∈ fields c r n, Term.bound x = 0
  | n + 1, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact cl
    · exact fields_bound cl x h

def typeRest (k : Nat) : Stmt := dropParts k f_infer_projection.body
def typePart (k : Nat) : Stmt := firstPart (typeRest k)

/-- The first loop removes the binders of the parameters from the type of the constructor. -/
theorem parameter_loop {n u f K} {vs : List Term} (cv : ∀ v ∈ vs, Term.bound v = 0) (cK : Closes K)
    (hK : Holds u (f "type") K) (fi : f "index" = 0)
    (np : u.array "inductiveParameters" (f "family") = vs.length) (few : vs.length ≤ 2 ^ 28) :
    Wp program n (typePart 22) f u fun r g v => r = .next ∧ v = u ∧
      (∀ x, x ≠ "type" → x ≠ "index" → g x = f x) ∧ ∃ M, Holds u (g "type") M ∧ M.bound ≤ vs.length ∧
        Strip K vs.reverse (M.fill vs 0) := by
  simp [typePart, typeRest, firstPart, dropParts, f_infer_projection]
  refine wp_loop (fun g v => v = u ∧ (∀ x, x ≠ "type" → x ≠ "index" → g x = f x) ∧ ∃ ys xs M, vs = ys ++ xs ∧
    g "index" = (xs.length : Int) ∧ Holds u (g "type") M ∧ M.bound ≤ xs.length ∧
      Strip K xs.reverse (M.fill xs 0)) ⟨rfl, fun _ _ _ => rfl, vs, [], K, by simp, by simpa using fi, hK,
        Nat.le_of_eq cK, by rw [fill_nil]; exact .nil⟩ ?_
  rintro k g v _ ⟨rfl, same, ys, xs, M, rfl, gi, hM, bM, st⟩
  simp [binary, truth, gi, same, np]
  intros
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain rfl : ys = [] := by
      rcases ys with _ | ⟨y, ys⟩
      · rfl
      · simp at z; try omega
    exact ⟨same, M, hM, by simpa using bM, by simpa using st⟩
  · intro _ _ q _ _
    obtain ⟨D, b, rfl, _, hb⟩ := hM.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
    obtain ⟨zs, a, rfl⟩ : ∃ zs a, ys = zs ++ [a] := by
      rcases List.eq_nil_or_concat ys with rfl | ⟨zs, a, e⟩
      · simp at z
      · exact ⟨zs, a, by simpa using e⟩
    have cx : ∀ x ∈ xs, Term.bound x = 0 := fun x hx => cv x (by simp [hx])
    simp at few
    refine ⟨fun x h1 h2 => by simp [h1, h2, same], zs, a :: xs, by simp,
      by rw [wrap_small (by omega) (by omega)]; simp, b, by simpa using hb, ?_, by simpa using st.next cx⟩
    have : (binder 6 D b).bound ≤ xs.length := bM
    rw [binder_bound] at this
    simp; omega

/-- One term goes onto the stack, into a body, and off the stack. -/
theorem fill_top_one {R : Setting} {n z s p a b base} {q : State → Int} {Q : Int → State → Prop}
    (w : Went R base z s) (bs : base ≤ s.scalar "stackTop") (paid : cost s + 1 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (da : Holds s p a) (keep : ∀ y, Grow s y → Holds y (q y) b)
    (h : ∀ x, Went R base z x → Grow s x → cost x ≤ cost s + 1 → x.scalar "stackTop" = s.scalar "stackTop" + 1 →
      Holds x (x.scalar "result") (b.fill [a] 0) → Q 0 x) :
    Runs program n "push" [p] s fun _ y =>
      Runs program n "instantiate" [q y, wrap (y.scalar "stackTop" - 1), 1] y Q := by
  have st := w.inv.numbers.stack
  refine push_term (B := s.scalar "stackTop") (xs := []) ⟨w, by simp, by simp, bs, st.1⟩ da fun y o gy cy _ => ?_
  have ty := o.top
  simp at ty
  have pl : Pile y (s.scalar "stackTop") [a] := ⟨by simpa using ty, fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    simpa using o.entry 0 (by simp), by simp; omega⟩
  have go := fill_many (n := n) (p := 0) (q := 1) (Q := Q) o.went (by omega) zn pl (by simp) (keep y gy)
    fun x wx gx tx cx _ hx => h x wx (gy.trans gx) (by omega) (by omega) (by simpa using hx)
  rw [ty, wrap_small (by omega) (by omega)]
  simpa using go

/-- The type of `t` is the universe of propositions. -/
def Proposed {R : Setting} (T : Typing R) (t : Term) : Prop := ∃ l : Level, T.typed 0 t (.sort l) ∧ l.Equiv .zero

/-- Each field before `i` is a proof, or the types of the later fields do not contain it. -/
def Passed {R : Setting} (T : Typing R) (K : Term) (as : List Term) (a : Int) (r : Term) (i : Nat) : Prop :=
  ∀ i' < i, ∃ D b, Strip K (as ++ (fields a r i').reverse) (.pi D b) ∧ (b.bound = 0 ∨ Proposed T D)

theorem Holds.bound_of {s i m} (h : Holds s i m) (w : Core s) : s.array "nodeBound" i = m.bound := by
  obtain ⟨m', d, f⟩ := w.facts i h.live
  rw [f.bound, d.unique h]

/-- The rest of `infer_projection`: it moves from field to field in the type of the constructor. -/
theorem field_tail {R : Setting} {T : Typing R} (P : Comparing R) {n z B u f K M a r c} {vs : List Term} {j : Nat}
    {Q : Int → State → Prop} (hi : ∀ m ≤ n, InferSpec T m) (hf : ∀ m ≤ n, TotalSpec R "reduce_full" [] m)
    (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (w : Went R B z u) (tp : u.scalar "stackTop" = B)
    (paid : cost u + 2 ^ 30 ≤ cost z) (few : j ≤ 2 ^ 28)
    (hM : Holds u (f "type") M) (cM : Closes M) (st : Strip K vs.reverse M)
    (hr : Holds u (f "record") r) (cr : Closes r)
    (fb : f "base" = B) (ff : f "family" = a) (fj : f "field" = (j : Int))
    (plain : f "proposition" = 0 → ∀ D b, Strip K (vs.reverse ++ (fields a r j).reverse) (.pi D b) →
      T.typed c (.proj a j r) D)
    (ask : ∀ (i : Nat) D b, i ≤ j → Passed T K vs.reverse a r i →
      Strip K (vs.reverse ++ (fields a r i).reverse) (.pi D b) →
      T.ready 0 D ∧ (Proposed T D → T.typed c (.proj a i r) D))
    (h : ∀ u A, Went R B z u → u.scalar "stackTop" = B → Holds u (u.scalar "result") A →
      T.typed c (.proj a j r) A → Closes A → Q 0 u) :
    Wp program n (typeRest 25) f u fun r _ u => Ends Q r u := by
  have st4 := w.inv.numbers.stack
  simp [typeRest, dropParts, f_infer_projection, binary, truth]
  refine ⟨fun p0 => ?_, fun _ => ?_⟩
  · refine wp_loop (fun g x => ∃ (i : Nat) (N : Term), i ≤ j ∧ g "index" = (i : Int) ∧ g "record" = f "record" ∧
      g "base" = B ∧ g "family" = a ∧ g "field" = (j : Int) ∧ Stacks R B B z (fields a r i) x ∧ cost x ≤ cost u ∧
      Grow u x ∧ Holds x (g "type") N ∧ N.bound ≤ i ∧
      Strip K (vs.reverse ++ (fields a r i).reverse) (N.fill (fields a r i) 0))
      ⟨0, M, by omega, by simp, by simp, by simpa using fb, by simpa using ff, by simpa using fj,
        ⟨w, by simp [fields], by simp [fields, tp], Int.le_refl _, by omega⟩, Int.le_refl _, .refl u, by simpa using hM,
        Nat.le_of_eq cM, by simpa [fields, fill_nil] using st⟩ ?_
    rintro k g x kn ⟨i, N, ij, gi, gr, gb, gf, gj, o, cx, gx, hN, bN, sN⟩
    have fl := fields_length a r i
    simp [binary, truth, gi, gj, gf, gr, gb]
    intros
    refine ⟨fun z1 => ?_, fun z1 => ?_⟩
    · obtain rfl : i = j := by omega
      intro _ _ q
      obtain ⟨D, b, rfl, hD, _⟩ := hN.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      intros
      refine fill_term o (by omega) zn hD (by rw [fl]) fun y oy gy cy hy => ?_
      have t1 := plain p0 _ _ sN
      have cD : Closes (D.fill (fields a r i) 0) := by
        have : (binder 6 D b).bound ≤ i := bN
        rw [binder_bound] at this
        exact Nat.le_zero.1 (fill_bound (fields_bound cr) D 0 (by rw [fl]; omega))
      have q5 := soft_near oy.went.inv.core oy.went.inv.tables (near_top y B)
      have nw := oy.went.inv.numbers
      have c5 : cost { y with scalar := set y.scalar "stackTop" B } = cost y := by simp [cost]
      exact h _ _ (oy.went.paid q5 ⟨by simpa using nw.fuel, by simpa using nw.epoch, by rw [c5]; exact nw.cost,
        by simpa using ⟨by omega, by omega⟩⟩ (fun _ _ => rfl) (by have := oy.went.cost; omega)) (by simp)
        (by simpa using q5.grow.holds hy) t1 cD
    · intro _ _ q
      obtain ⟨D, b, rfl, _, hb⟩ := hN.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      have lx := hN.live
      refine projection_node o.went.inv (gx.holds hr) (by omega) fun y wy ty hy => ?_
      have oy := o.later wy ty
      refine push_term oy hy fun v ov gv cv _ => ?_
      have wc := wy.cost
      intros
      refine ⟨i + 1, by omega, ?_, ov, by omega, gx.trans (wy.grow.trans gv), b, ?_, ?_, ?_⟩
      · rw [wrap_small (by omega) (by omega)]; simp
      · rw [(wy.grow.trans gv).right lx]; exact (wy.grow.trans gv).holds hb
      · have : (binder 6 D b).bound ≤ i := bN
        rw [binder_bound] at this; omega
      · have := sN.next (a := .proj a i r) (fields_bound cr)
        simpa [fields] using this
  · have prop : ∀ {o x i D} {Q' : Int → State → Prop}, o ≤ n → Went R B z x → x.scalar "stackTop" = B → Holds x i D →
        Closes D → T.ready 0 D → (∀ q v, Went R B z v → v.scalar "stackTop" = B → Grow x v → cost v ≤ cost x →
          (q = 0 → Proposed T D) → Q' q v) →
        Runs program o "is_proposition" [i] x Q' := fun {o x i D Q'} on wx tx hD cD rD h' => by
      refine is_proposition_step P T (n := o) (fun m hm => hi m (by omega)) (fun m hm => hf m (by omega)) wx.inv
        (dz.went wx) hD cD rD fun q v wv tv pr => ?_
      rw [tx] at wv tv
      exact h' q v (wx.trans wv (Int.le_refl _)) tv wv.grow wv.cost pr
    refine wp_loop (fun g x => ∃ (i : Nat) (N : Term), i ≤ j ∧ g "index" = (i : Int) ∧ g "record" = f "record" ∧
      g "family" = a ∧ g "field" = (j : Int) ∧ Went R B z x ∧ x.scalar "stackTop" = B ∧
      cost x ≤ cost u + i ∧ Grow u x ∧ Holds x (g "type") N ∧ Closes N ∧
      Strip K (vs.reverse ++ (fields a r i).reverse) N ∧ Passed T K vs.reverse a r i)
      ⟨0, M, by omega, by simp, by simp, by simpa using ff, by simpa using fj, w, tp, by omega, .refl u,
        by simpa using hM, cM, by simpa [fields] using st, fun _ q => absurd q (by omega)⟩ ?_
    rintro k g x kn ⟨i, N, ij, gi, gr, gf, gj, wx, tx, cx, gx, hN, cN, sN, pN⟩
    have st5 := wx.inv.numbers.stack
    simp [binary, truth, gi, gj, gf, gr]
    refine ⟨fun z1 => ?_, fun z1 => ?_⟩
    · obtain rfl : i = j := by omega
      intro _ _ q
      obtain ⟨D, b, rfl, hD, _⟩ := hN.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      obtain ⟨rD, t1⟩ := ask i _ _ (Nat.le_refl _) pN sN
      have cD : Closes D := by
        have : (binder 6 D b).bound = 0 := cN
        rw [binder_bound] at this; simp only [Closes]; omega
      intros
      refine prop (Nat.le_refl _) wx tx hD cD rD fun p v wv tv gv _ pr => ?_
      intro z0
      intros
      have wr := wv.inv.result (base := B) (v.array "nodeLeft" (g "type"))
      refine h _ D (wv.trans wr (Int.le_refl _)) (by simpa using tv) ?_ (t1 (pr z0)) cD
      have := (gv.trans wr.grow).holds hD
      simpa [gv.left hN.live] using this
    · intro _ _ q
      obtain ⟨D, b, rfl, hD, hb⟩ := hN.binder_of (j := 6) (.inr rfl) (by simpa [tagOf] using q)
      obtain ⟨rD, _⟩ := ask i _ _ ij pN sN
      have bb : D.bound = 0 ∧ b.bound ≤ 1 := by
        have : (binder 6 D b).bound = 0 := cN
        rw [binder_bound] at this; omega
      have lx := hN.live
      have go : ∀ v, Went R B z v → v.scalar "stackTop" = B → Grow x v → cost v ≤ cost x →
          (b.bound = 0 ∨ Proposed T D) → Runs program k "make_projection" [a, i, f "record"] v fun _ y =>
            Runs program k "push" [y.scalar "result"] y fun _ y =>
              Runs program k "instantiate" [y.array "nodeRight" (g "type"), wrap (y.scalar "stackTop" - 1), 1] y
                fun _ y => ∃ (i' : Nat), i' ≤ j ∧ wrap ((i : Int) + 1) = i' ∧
                  Went R B z { y with scalar := set y.scalar "stackTop" (wrap (y.scalar "stackTop" - 1)) } ∧
                  wrap (y.scalar "stackTop" - 1) = B ∧
                  cost { y with scalar := set y.scalar "stackTop" (wrap (y.scalar "stackTop" - 1)) } ≤ cost u + i' ∧
                  Grow u { y with scalar := set y.scalar "stackTop" (wrap (y.scalar "stackTop" - 1)) } ∧
                  ∃ N, Holds { y with scalar := set y.scalar "stackTop" (wrap (y.scalar "stackTop" - 1)) }
                    (y.scalar "result") N ∧ Closes N ∧
                  Strip K (vs.reverse ++ (fields a r i').reverse) N ∧ Passed T K vs.reverse a r i' := by
        intro v wv tv gv cv pb
        refine projection_node wv.inv ((gx.trans gv).holds hr) (by omega) fun y wy ty hy => ?_
        have cy := wy.cost
        rw [tv] at wy ty
        have wzy := wv.trans wy (Int.le_refl _)
        refine fill_top_one (q := fun y => y.array "nodeRight" (g "type")) (b := b) wzy (by omega) (by omega) zn hy
          (fun o go => by
            have g3 := (gv.trans wy.grow).trans go
            rw [g3.right lx]; exact g3.holds hb) fun o wo go co to ho => ?_
        have e1 : wrap (o.scalar "stackTop" - 1) = B := by rw [wrap_small (by omega) (by omega)]; omega
        rw [e1]
        have q5 := soft_near wo.inv.core wo.inv.tables (near_top o B)
        have nw := wo.inv.numbers
        have c5 : cost { o with scalar := set o.scalar "stackTop" B } = cost o := by simp [cost]
        refine ⟨i + 1, by omega, by rw [wrap_small (by omega) (by omega)]; simp,
          wo.paid q5 ⟨by simpa using nw.fuel, by simpa using nw.epoch, by rw [c5]; exact nw.cost,
            by simpa using ⟨by omega, by omega⟩⟩ (fun _ _ => rfl) (by have := wo.cost; omega), rfl, by rw [c5]; omega,
          (((gx.trans gv).trans wy.grow).trans go).trans q5.grow, _, q5.grow.holds ho,
          Nat.le_zero.1 (fill_bound (fun x hx => by
            obtain rfl : x = _ := by simpa using hx
            exact cr) b 0 (by simpa using bb.2)), ?_, fun i' q => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 q with q | rfl
              · exact pN i' q
              · exact ⟨D, b, sN, pb⟩⟩
        have := sN.snoc (a := .proj a i r)
        simpa [fields] using this
      intros
      refine ⟨fun _ => ?_, fun nb => ?_⟩
      · intros
        refine prop kn wx tx hD bb.1 rD fun p v wv tv gv cv pr => ?_
        intro z0
        exact (go v wv tv gv cv (.inr (pr z0))).mono fun _ _ e => e.mono fun _ _ e => by intros; exact e
      · exact (go x wx tx (.refl x) (Int.le_refl _) (.inl (by
          have := hb.bound_of wx.inv.core
          omega))).mono fun _ _ e => e.mono fun _ _ e => by
          intros; exact e

/-- `K` is the declared type of the constant `k`, with the levels `ls`. -/
def Told (s : State) (k : Int) (ls : List Level) (K : Term) : Prop := ∃ us t, Entry s "constantType" k us t ∧
  us.length = ls.length ∧ Like K (t.instLevels (assign us ls))

/-- `constant_type` keeps the stack and starts at most one walk. -/
theorem constant_step {R : Setting} {T : Typing R} {us} (J : Judging T us) {n z s c ls j k base}
    {Q : Int → State → Prop} (w : Went R base z s) (paid : cost s + 1 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (sc : ∀ l ∈ ls, l.Scoped us) (hl : Lists s j ls)
    (h : ∀ u A, Went R base z u → Grow s u → u.array "stack" = s.array "stack" → cost u ≤ cost s + 1 →
      u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed k (.const c ls) A → Closes A → Told s c ls A → Q 0 u) :
    Runs program n "constant_type" [c, j] s Q := by
  have num := w.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  by_cases v : Visible s c
  · obtain ⟨ps, t, e, ct, ty⟩ := J.declares w.inv.good c v
    refine constant_type_spec ⟨w.inv.core, w.inv.tables, w.inv.zeroed, w.inv.stamps, by omega⟩ e hl
      fun u m ku _ _ len hm lk => ?_
    have q1 : Soft s u := soft_kept (e := 1) ⟨ku.core, ku.tables, ku.grow, ku.outside, ku.stamps, ku.epoch⟩
    have u1 : u.scalar "fuel" = s.scalar "fuel" := ku.outside.scalars _ (by decide)
    have u2 := ku.epoch
    have u3 : u.scalar "stackTop" = s.scalar "stackTop" := ku.outside.scalars _ (by decide)
    have u4 : u.array "stack" = s.array "stack" := ku.outside.arrays _ (by decide)
    have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
    refine h u m (w.paid q1 ⟨by omega, by omega, by omega, by rw [u3]; exact num.stack⟩
      (fun _ _ => by rw [u4]) (by omega)) ku.grow u4 (by omega) u3 hm (ty ls m k sc len lk) ?_ ⟨ps, t, e, len, lk⟩
    simp only [Closes] at ct ⊢
    rw [lk.bound, instLevels_bound]; exact ct
  · cases n with
    | zero => exact runs_zero
    | succ n =>
      refine runs_succ (k := f_constant_type) rfl rfl ?_
      simp [f_constant_type, binary, truth]
      refine visible_spec fun r q => ?_
      intro z
      exact absurd (q z) v

/-- The rules for the type of a projection from the family `a`. `field` is for the families `whole`. `hidden`
is for a proposition with a field that has no projection. -/
structure FieldRule {R : Setting} (T : Typing R) (whole : Int → Prop) (us : List Nat) : Prop where
  record : ∀ {c a i r}, T.ready c (.proj a i r) → T.ready c r
  levels : ∀ {c a i r ls vs}, T.ready c (.proj a i r) → T.typed c r (applied (.const a ls) vs) →
    ∀ l ∈ ls, l.Scoped us
  bounds : ∀ {s c a k r ls} {j : Nat} {vs : List Term}, R.good s → Single s a k → T.ready c (.proj a j r) →
    T.typed c r (applied (.const a ls) vs) → s.array "constructorFields" k ≤ 2 ^ 28
  field : ∀ {s c a k r ls K D b} {i j : Nat} {vs : List Term}, R.good s → whole a → Single s a k →
    T.ready c (.proj a j r) → T.typed c r (applied (.const a ls) vs) → T.typed 1 (.const k ls) K →
    (vs.length : Int) = s.array "inductiveParameters" a → (i : Int) < s.array "constructorFields" k →
    Strip K (vs.reverse ++ (fields a r i).reverse) (.pi D b) →
    T.typed c (.proj a i r) D ∧ T.ready 0 D
  hidden : ∀ {s c a k r ls K D b} {i j : Nat} {vs : List Term}, R.good s → ¬whole a → Single s a k →
    Told s k ls K →
    T.ready c (.proj a j r) → T.typed c r (applied (.const a ls) vs) → T.typed 1 (.const k ls) K →
    (vs.length : Int) = s.array "inductiveParameters" a → (i : Int) < s.array "constructorFields" k →
    Passed T K vs.reverse a r i → Strip K (vs.reverse ++ (fields a r i).reverse) (.pi D b) →
    T.ready 0 D ∧ (Proposed T D → T.typed c (.proj a i r) D)

/-- `infer` and `reduce_full` find `Prop` as the type of a type from a family with one constructor, when the
family is not `whole`. -/
def PromptSpec {R : Setting} (T : Typing R) (whole : Int → Prop) (n : Nat) : Prop :=
  ∀ {s i t c a k ls vs} {Q : Int → State → Prop}, Inv R s → Defines R s → Single s a k → ¬whole a →
    T.ready c t → T.typed c t (applied (.const a ls) vs) → Holds s i (applied (.const a ls) vs) →
    Closes (applied (.const a ls) vs) →
    (∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (tagOf u (u.scalar "result") = 2 → u.scalar "result" = u.scalar "propositionSort") →
      (∀ {Q' : Int → State → Prop}, (∀ x, Went R (u.scalar "stackTop") u x →
          x.scalar "stackTop" = u.scalar "stackTop" → x.scalar "result" = x.scalar "propositionSort" → Q' 0 x) →
        Runs program n "reduce_full" [u.scalar "result"] u Q') → Q 0 u) →
    Runs program n "infer" [i, 0] s Q

/-- `is_proposition` says yes for a type from such a family. -/
theorem is_proposition_prompt {R : Setting} {T : Typing R} {whole : Int → Prop} {n s i t c a k ls vs}
    {Q : Int → State → Prop} (hp : ∀ m < n, PromptSpec T whole m) (w : Inv R s) (df : Defines R s)
    (one : Single s a k) (nw : ¬whole a) (rd : T.ready c t) (ht : T.typed c t (applied (.const a ls) vs))
    (hd : Holds s i (applied (.const a ls) vs)) (cl : Closes (applied (.const a ls) vs))
    (h : ∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" → Q 0 u) :
    Runs program n "is_proposition" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_is_proposition) rfl rfl ?_
    simp [f_is_proposition, binary, truth]
    refine hp n (by omega) w df one nw rd ht hd cl fun u wu tu srt red => ?_
    intros
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · refine red fun x wx tx e => ?_
      rw [tu] at wx tx
      have := h x (wu.trans wx (Int.le_refl _)) tx
      intros
      exact ⟨fun _ => this, fun q => absurd e q⟩
    · have := h u wu tu
      have e := srt (by simpa [tagOf] using z)
      intros
      exact ⟨fun _ => this, fun q => absurd e q⟩

/-- The real function `infer_projection`, when the functions that it calls are correct. -/
theorem infer_projection_step {R : Setting} {T : Typing R} {us} (P : Comparing R) (J : Judging T us)
    {whole : Int → Prop} (E : FieldRule T whole us) {n} (hi : ∀ m < n, InferSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (hp : ∀ m < n, PromptSpec T whole m) :
    FieldSpec T (fun _ => True) n := by
  rintro z s i t c Q _ wz paid zn dz hd tag cl rd h
  obtain ⟨a, _, r, rfl⟩ : ∃ a j r, t = .proj a j r := by
    obtain ⟨_, r, e, _⟩ := hd.proj_of tag
    exact ⟨_, _, r, e⟩
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_projection) rfl rfl ?_
    obtain ⟨j', r', e, ej, pp, j0, j1, hr⟩ := hd.proj_of tag
    obtain ⟨rfl, rfl, rfl⟩ : a = _ ∧ _ = j' ∧ r = r' := by injection e with e1 e2 e3; exact ⟨e1, e2, e3⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    have cr : Closes r := cl
    have st := wz.inv.numbers.stack
    generalize ea : s.array "pairFirst" (s.array "nodeRight" i) = a at *
    suffices w : Wp program n (typeRest 0) (set (set (fun _ => 0) "checked" c) "term" i) s
        fun r _ u => Ends Q r u by
      refine w.mono fun r f u e => ?_
      cases r <;> exact e
    rw [show typeRest 0 = .seq (typePart 0) (.seq (typePart 1) (.seq (typePart 2) (.seq (typePart 3)
      (.seq (typePart 4) (.seq (typePart 5) (.seq (typePart 6) (.seq (typePart 7) (.seq (typePart 8)
      (.seq (typePart 9) (.seq (typePart 10) (.seq (typePart 11) (.seq (typePart 12) (.seq (typePart 13)
      (.seq (typePart 14) (.seq (typePart 15) (.seq (typePart 16) (.seq (typePart 17) (.seq (typePart 18)
      (.seq (typePart 19) (.seq (typePart 20) (.seq (typePart 21) (.seq (typePart 22) (.seq (typePart 23)
      (.seq (typePart 24) (typeRest 25))))))))))))))))))))))))) from rfl]
    have tail := @field_tail R T P n z (s.scalar "stackTop")
    have loop := @parameter_loop n
    generalize typeRest 25 = rest at tail ⊢
    generalize typePart 22 = first at loop ⊢
    simp [typePart, firstPart, dropParts, f_infer_projection, binary, truth,
      show ∀ k, typeRest k = dropParts k f_infer_projection.body from fun _ => rfl]
    intros
    refine hi n (by omega) wz.inv (dz.went wz) hr cr (E.record rd) fun u A wu tu hu ru cu => ?_
    refine hf n (by omega) wu.inv ((dz.went wz).went wu) hu cu (T.able (T.readyType (E.record rd) ru)) fun v A' wv tv hv rv cv => ?_
    rw [tu] at wv tv
    have w1 := wu.trans wv (Int.le_refl _)
    have tA := T.conv ru rv
    refine unwind_spec (vs := []) (base := s.scalar "stackTop") w1.inv.core w1.inv.tables
      ⟨by simpa using tv, fun _ h => by simp at h, by simp; omega⟩ hv (by simpa using st.2)
      fun x m vs nx lo top cx tx px hm nm em => ?_
    simp only [List.nil_append] at px top em
    rw [ea, ej]
    refine visible_spec fun _ _ => ?_
    intro _ _ _ q3 _ _ qa _ _ q6 _ _ q1 _ _ q0 _ _ qp _ _ _ _ _ _ jF
    have pt := px.top
    have q2 := w1.inv.numbers
    have wzv := wz.trans w1 (Int.le_refl _)
    have x1 : x.scalar "walkEpoch" = v.scalar "walkEpoch" := nx.scalars _ (by decide) (by decide)
    have x2 : x.scalar "fuel" = v.scalar "fuel" := nx.scalars _ (by decide) (by decide)
    have ecx : cost x = cost v := by simp only [cost, x1, x2]
    have wx : Went R (s.scalar "stackTop") z x := wzv.paid (soft_near w1.inv.core w1.inv.tables nx)
      ⟨by rw [x2]; exact q2.fuel, by rw [x1]; exact q2.epoch, by rw [ecx]; exact q2.cost, by omega⟩ lo
      (by rw [ecx]; exact wzv.cost)
    have cxs : cost x ≤ cost s := by rw [ecx]; exact w1.cost
    have gsx : Grow s x := w1.grow.trans (nx.grow w1.inv.core.levels)
    obtain ⟨ls, rfl, hls⟩ := hm.const_of q3
    rw [qa] at em
    have em : A' = applied (.const a ls) vs := by simpa [applied] using em.symm
    subst em
    have cvs : ∀ v ∈ vs, Term.bound v = 0 := (closes_applied.1 cv).2
    rw [wrap_small (by omega) (by omega)] at qp
    have len : (vs.length : Int) = x.array "inductiveParameters" a := by omega
    have one : Single x a (x.array "constructorList" (x.array "inductiveConstructorStart" a)) := ⟨q6, q1, q0, rfl⟩
    have few := E.bounds wx.inv.good one rd tA
    generalize x.array "constructorList" (x.array "inductiveConstructorStart" a) = k at one few jF ⊢
    have claim : ∀ (y : State) (G : Frame), Went R (x.scalar "stackTop") x y →
        y.scalar "stackTop" = x.scalar "stackTop" → G "record" = s.array "nodeLeft" i → G "family" = a →
        G "field" = j → G "base" = s.scalar "stackTop" → (G "proposition" = 0 → whole a) →
        Runs program n "constant_type" [k, y.array "nodeRight" (x.scalar "result")] y fun _ o =>
          Wp program n first (set (set G "type" (o.scalar "result")) "index" 0) o fun r f' s' =>
            (r = Flow.next → Runs program n "instantiate" [f' "type", f' "base", s'.array "inductiveParameters" (f' "family")]
              s' fun _ s' => Wp program n rest (set f' "type" (s'.scalar "result"))
                { scalar := set s'.scalar "stackTop" (f' "base"), array := s'.array } fun r _ u => Ends Q r u) ∧
            (¬r = Flow.next → Ends Q r s') := by
      intro y G wy ty g1 g2 g3 g4 g5
      have wzy := wx.trans wy (by omega)
      have py := px.went (by rw [← pt]; exact wy) ty
      have cy := wy.cost
      have ly : Lists y (y.array "nodeRight" (x.scalar "result")) ls := by
        rw [wy.grow.right hm.live]; exact wy.grow.lists hls
      refine constant_step (k := 1) J wzy (by omega) zn (E.levels rd tA) ly fun o K wo go so co to hK tK cK told => ?_
      have po : Pile o (s.scalar "stackTop") vs := ⟨by rw [to]; exact py.top,
        fun i h => by rw [so]; exact go.holds (py.value i h), py.range⟩
      have np : o.array "inductiveParameters" a = vs.length := by
        rw [wo.arrays _ (by decide), ← wx.arrays _ (by decide), len]
      refine (loop (vs := vs) (K := K) cvs cK (by simpa using hK) (by simp) (by simpa [g2] using np)
        (by omega)).mono ?_
      rintro _ g _ ⟨rfl, rfl, same, M, hM, bM, sM⟩
      refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
      have e1 : g "family" = a := by rw [same _ (by decide) (by decide)]; simpa using g2
      have e2 : g "base" = s.scalar "stackTop" := by rw [same _ (by decide) (by decide)]; simpa using g4
      have e3 : g "field" = j := by rw [same _ (by decide) (by decide)]; simpa using g3
      have e4 : g "record" = s.array "nodeLeft" i := by rw [same _ (by decide) (by decide)]; simpa using g1
      have e5 : g "proposition" = 0 → whole a := by rw [same _ (by decide) (by decide)]; simpa using g5
      rw [e1, e2, np]
      have fill := fill_many (n := n) (p := 0) (q := vs.length) (Q := fun _ s' => Wp program n rest
          (set g "type" (s'.scalar "result")) { scalar := set s'.scalar "stackTop" (s.scalar "stackTop"), array := s'.array }
          fun r _ u => Ends Q r u) wo (by omega) zn po (by omega) hM fun x' wx' gx' tx' cx' _ hx' => by
        have q5 := soft_near wx'.inv.core wx'.inv.tables (near_top x' (s.scalar "stackTop"))
        have nw := wx'.inv.numbers
        have c5 : cost { x' with scalar := set x'.scalar "stackTop" (s.scalar "stackTop") } = cost x' := by simp [cost]
        have wl := wx'.paid q5 ⟨by simpa using nw.fuel, by simpa using nw.epoch, by rw [c5]; exact nw.cost,
          by simpa using st⟩ (fun _ _ => rfl) (by rw [c5]; exact wx'.cost)
        refine tail (M := M.fill vs 0) (K := K) (vs := vs) (a := a) (r := r) (c := c) (j := j)
          (fun m hm => hi m (by omega)) (fun m hm => hf m (by omega)) zn dz wl
          (by simp) (by rw [c5]; omega) (by omega) (by simpa using q5.grow.holds hx')
          (Nat.le_zero.1 (fill_bound cvs M 0 (by simpa using bM))) sM ?_ cr (by simpa using e2) (by simpa using e1)
          (by simpa using e3)
          (fun q D b sD => (E.field wx.inv.good (e5 (by simpa using q)) one rd tA tK len (by omega) sD).1)
          (fun i D b ij pD sD => by
            by_cases wh : whole a
            · obtain ⟨p, q⟩ := E.field wx.inv.good wh one rd tA tK len (by omega) sD
              exact ⟨q, fun _ => p⟩
            · refine E.hidden (s := y) wy.inv.good wh ?_ told rd tA tK ?_ ?_ pD sD
              · simp only [Single] at one ⊢
                rw [wy.arrays _ (by decide), wy.arrays _ (by decide), wy.arrays _ (by decide),
                  wy.arrays _ (by decide), wy.arrays _ (by decide)]; exact one
              · rw [wy.arrays _ (by decide)]; exact len
              · rw [wy.arrays _ (by decide)]; omega) h
        rw [set_other _ (by decide), e4]
        exact ((((gsx.trans wy.grow).trans go).trans gx').trans q5.grow).holds hr
      simpa using fill
    have hx := (nx.grow w1.inv.core.levels).holds hv
    by_cases wh : whole a
    · refine is_proposition_step P T (n := n) (fun m hm => hi m (by omega)) (fun m hm => hf m (by omega)) wx.inv
        (dz.went wx) hx cv (T.readyType (E.record rd) tA) fun p y wy ty _ => ?_
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      all_goals
        intros
        refine (claim y _ wy ty ?_ ?_ ?_ ?_ (fun _ => wh)).mono fun _ o e => e.mono fun r g u e => ⟨fun q => ?_, e.2⟩
        rotate_left 4
        · intros; exact e.1 q
        all_goals simp
    · refine is_proposition_prompt (fun m hm => hp m (by omega)) wx.inv (dz.went wx) one wh (E.record rd) tA hx cv
        fun y wy ty => ?_
      refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
      intros
      refine (claim y _ wy ty ?_ ?_ ?_ ?_ ?_).mono fun _ o e => e.mono fun r g u e => ⟨fun q => ?_, e.2⟩
      rotate_left 5
      · intros; exact e.1 q
      all_goals simp

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- Each expression in the second list is the meaning of the term at the same place. -/
inductive SeesAll (S : Scope) : List Term → List Expr → Prop
  | nil : SeesAll S [] []
  | cons {t e ts es} : Sees S 0 t e → SeesAll S ts es → SeesAll S (t :: ts) (e :: es)

theorem SeesAll.append {S ts es ts' es'} (h : SeesAll S ts es) (k : SeesAll S ts' es') :
    SeesAll S (ts ++ ts') (es ++ es') := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

theorem SeesAll.length {S ts es} (h : SeesAll S ts es) : ts.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Sees.spine {S : Scope} {c ls} : ∀ {vs : List Term} {e}, Sees S 0 (applied (.const c ls) vs) e →
    ∃ (a : Nat) (es : List Expr), c = a ∧ e = apps (.const a ls) es ∧ SeesAll S vs.reverse es
  | [], _, h => by cases h; exact ⟨_, [], rfl, rfl, .nil⟩
  | v :: vs, _, h => by
    obtain ⟨f, x, rfl, sf, sx⟩ := h.of_app
    obtain ⟨a, es, rfl, rfl, k⟩ := Sees.spine (vs := vs) sf
    exact ⟨a, es ++ [x], rfl, apps_snoc.symm, by simpa using k.append (.cons sx .nil)⟩

theorem Strip.sees {S : Scope} {t as C} (h : Strip t as C) : ∀ {T es}, Sees S 0 t T → SeesAll S as es →
    ∃ B, Peel T es B ∧ Sees S 0 C B := by
  induction h with
  | nil => intro T es st sa; cases sa; exact ⟨T, .nil, st⟩
  | cons _ ih =>
    intro T es st sa
    cases sa with
    | cons sx sa =>
      obtain ⟨_, _, rfl, _, sb⟩ := st.of_pi
      obtain ⟨B, p, q⟩ := ih (sx.fill sb rfl) sa
      exact ⟨B, .cons p, q⟩

theorem sees_fields {S : Scope} {a : Nat} {r x} (h : Sees S 0 r x) : ∀ n, SeesAll S (fields a r n).reverse
    ((List.range n).map (.proj a · x))
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    simpa [fields] using (sees_fields h n).append (.cons (.proj a n h) .nil)

/-- A term without loose variables sees no new binder. -/
theorem Sees.lower {S : Scope} {k t e} (h : Sees S k t e) : ∀ {j}, k = j + 1 → t.bound ≤ j →
    ∃ e0, e = e0.lift 1 j ∧ Sees S j t e0 := by
  induction h with
  | @var k n l =>
    intro j _ b
    simp only [Term.bound] at b
    exact ⟨.bvar n, by simp [Expr.lift, show n < j by omega], .var (by omega)⟩
  | @free k n i t l =>
    rintro j rfl _
    exact ⟨.bvar (j + i), by simp [Expr.lift, show ¬j + i < j by omega]; omega, .free l⟩
  | sort l => intro j _ _; exact ⟨_, rfl, .sort l⟩
  | const c ls => intro j _ _; exact ⟨.const c ls, rfl, .const c ls⟩
  | natural n l r => intro j _ _; exact ⟨.const (literal n) [], rfl, .natural n l r⟩
  | app _ _ x y =>
    intro j e b
    simp only [Term.bound] at b
    obtain ⟨_, rfl, p⟩ := x e (by omega)
    obtain ⟨_, rfl, q⟩ := y e (by omega)
    exact ⟨_, rfl, .app p q⟩
  | lam _ _ x y =>
    intro j e b
    simp only [Term.bound] at b
    obtain ⟨_, rfl, p⟩ := x e (by omega)
    obtain ⟨_, rfl, q⟩ := y (j := j + 1) (by omega) (by omega)
    exact ⟨_, rfl, .lam p q⟩
  | pi _ _ x y =>
    intro j e b
    simp only [Term.bound] at b
    obtain ⟨_, rfl, p⟩ := x e (by omega)
    obtain ⟨_, rfl, q⟩ := y (j := j + 1) (by omega) (by omega)
    exact ⟨_, rfl, .pi p q⟩
  | letE _ _ _ x y z =>
    intro j e b
    simp only [Term.bound] at b
    obtain ⟨_, rfl, p⟩ := x e (by omega)
    obtain ⟨_, rfl, q⟩ := y e (by omega)
    obtain ⟨_, rfl, o⟩ := z (j := j + 1) (by omega) (by omega)
    exact ⟨_, rfl, .letE p q o⟩
  | proj c i _ x =>
    intro j e b
    simp only [Term.bound] at b
    obtain ⟨_, rfl, p⟩ := x e b
    exact ⟨_, rfl, .proj c i p⟩

/-- What the theory must know about the structures with a field that has no projection. `shape` says that each
family with one constructor and no indices has a shape, when it is in the theory. A family that the kernel has not checked yet needs no shape. `allowed` is about the declared type of the
constructor: when each earlier field is a proof or does not occur in the later types, the type of the next field
is a type. When that type is a proposition, the field has a projection. -/
structure HasHidden (W : World) (us : List Nat) (R : Setting) : Prop where
  shape : ∀ {s k} {a : Nat} {q}, R.good s → W.constants a = some q → Single s a k → ∃ S : Full.Shape, W.shapes a = some S
  allowed : ∀ {s k} {a : Nat} {S S' G ls K X ps x D E i}, Lanoda.Full.Sound W us G → R.good s → Single s a k → W.shapes a = some S →
    (∃ j < S.size, S.field j = none) → Told s k ls K → Sees S' 0 K X →
    Judge W us G (typed (.const S.maker ls) X) → ps.length = S.params →
    Judge W us G (typed x (apps (.const a ls) ps)) → i < S.size →
    (∀ i' < i, ∃ D' E', Peel X (ps ++ (List.range i').map (.proj a · x)) (.pi D' E') ∧
      ((∃ E0 : Expr, E' = E0.lift 1 0) ∨ ∃ l : Level, l.Equiv .zero ∧ Judge W us G (typed D' (.sort l)))) →
    Peel X (ps ++ (List.range i).map (.proj a · x)) (.pi D E) →
    (∃ l, Judge W us G (typed D (.sort l))) ∧
      ∀ l : Level, l.Equiv .zero → Judge W us G (typed D (.sort l)) → Judge W us G (typed (.proj a i x) D)

/-- The typed theory satisfies `FieldRule`. -/
theorem typing_fields (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) (H : HasRecords W us R)
    (O : HasHidden W us R) :
    FieldRule (typing sw inj uniq cons R e) (AllFields W) us := by
  have record : ∀ {S G c a i r}, (∃ x, Sees S 0 (.proj a i r) x) → (c ≠ (1 : Int) → Typable W us S G (.proj a i r)) →
      (∃ x, Sees S 0 r x) ∧ (c ≠ 1 → Typable W us S G r) := by
    rintro S G c a i r ⟨_, st⟩ ht
    obtain ⟨_, _, x, _, _, _, sx⟩ := st.of_proj
    refine ⟨⟨x, sx⟩, fun q => ?_⟩
    obtain ⟨_, _, v, h⟩ := ht q
    obtain ⟨_, _, y, _, _, rfl, sy⟩ := v.of_proj
    obtain ⟨_, _, _, _, _, _, _, _, _, _, tx, _, _⟩ := proj_inv h
    exact ⟨y, _, sy, tx⟩
  have family : ∀ {S G c a r ls vs}, Standing W us S G → (∃ x, Sees S 0 r x) → (c ≠ (1 : Int) → Typable W us S G r) →
      TypedAt W us c r (applied (.const a ls) vs) → ∃ (a' : Nat) (ps : List Expr) (x : Expr), a = a' ∧ Sees S 0 r x ∧
        SeesAll S vs.reverse ps ∧ Judge W us G (typed x (apps (.const a' ls) ps)) ∧ (∀ l ∈ ls, l.Scoped us) ∧ ∃ q, W.constants a' = some q := by
    intro S G c a r ls vs ag st ht hr
    have g := hr S G ag st ht
    obtain ⟨x, X, sx, sX, tx⟩ := g.has
    obtain ⟨l, X', _, i1, i2, tX⟩ := g.type
    obtain rfl := i1.unique sX
    obtain ⟨a', ps, rfl, rfl, sp⟩ := sX.spine
    obtain ⟨_, h⟩ := apps_head tX
    obtain ⟨q, kn, _, sc⟩ := const_inv h
    exact ⟨a', ps, x, rfl, sx, sp, tx, sc, q, kn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro c a i r ⟨S, G, ag, st, ht⟩
    obtain ⟨x, y⟩ := record st ht
    exact ⟨S, G, ag, x, y⟩
  · rintro c a i r ls vs ⟨S, G, ag, st, ht⟩ hr
    obtain ⟨x, y⟩ := record st ht
    exact (family ag x y hr).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  · rintro s c a k r ls j vs g one ⟨S, G, ag, st, ht⟩ hr
    obtain ⟨x, y⟩ := record st ht
    obtain ⟨a', _, _, rfl, _, _, _, _, q, kn⟩ := family ag x y hr
    obtain ⟨S, sh⟩ := O.shape g kn one
    obtain ⟨_, _, h1, h2⟩ := H.single g one sh
    omega
  · rintro s c a k r ls K D b i j vs g ⟨a', S', rfl, sh, wh⟩ one ⟨S, G, ag, st, ht⟩ hr hK len lt sD
    obtain ⟨rfl, h1, h2, _⟩ := H.single g one sh
    have main : ∀ {S G}, Standing W us S G → (∃ x, Sees S 0 r x) → (c ≠ 1 → Typable W us S G r) →
        Good W us S G (.proj a' i r) D := by
      intro S G ag st ht
      obtain ⟨a2, ps, x, ea, sx, sp, tx, _⟩ := family ag st ht hr
      obtain rfl := Int.ofNat.inj ea
      obtain ⟨k', K', sk, sK, tK⟩ := (hK S G ag ⟨_, .const _ ls⟩ fun q => absurd rfl q).has
      cases sk
      obtain ⟨B, pB, sB⟩ := sD.sees sK (sp.append (sees_fields sx i))
      obtain ⟨D', E', rfl, sD', _⟩ := sB.of_pi
      have lp := sp.length
      simp at lp
      obtain ⟨t1, l, t2⟩ := H.field ag.2.1 sh (by omega) (wh i (by omega)) tK (by omega) tx pB
      exact ⟨⟨_, _, .proj a' i sx, sD', t1⟩, l, _, _, sD', .sort l, t2⟩
    obtain ⟨st1, ht1⟩ := record st ht
    refine ⟨fun S G ag st ht => ?_, ?_⟩
    · obtain ⟨x, y⟩ := record st ht
      exact main ag x y
    · obtain ⟨l, x, B, p, _, q⟩ := (main ag st1 ht1).type
      exact ⟨S, G, ag, ⟨x, p⟩, fun _ => ⟨x, B, p, q⟩⟩
  · rintro s c a k r ls K D b i j vs g nw one told ⟨S, G, ag, st, ht⟩ hr hK len lt pD sD
    obtain ⟨a', _, _, rfl, _, _, _, _, q, kn⟩ := family ag (record st ht).1 (record st ht).2 hr
    obtain ⟨S', sh⟩ := O.shape g kn one
    obtain ⟨rfl, h1, h2, _⟩ := H.single g one sh
    have gap : ∃ j < S'.size, S'.field j = none := by
      refine Classical.byContradiction fun no => nw ⟨a', S', rfl, sh, fun i hi => ?_⟩
      cases q : S'.field i with
      | none => exact absurd ⟨i, hi, q⟩ no
      | some _ => rfl
    have main : ∀ {S G}, Standing W us S G → (∃ x, Sees S 0 r x) → (c ≠ 1 → Typable W us S G r) →
        ∃ x, Sees S 0 r x ∧ ∀ (i : Nat) {D b}, i < S'.size → Passed (typing sw inj uniq cons R e) K vs.reverse a' r i →
          Strip K (vs.reverse ++ (fields a' r i).reverse) (.pi D b) → ∃ D0, Sees S 0 D D0 ∧
            (∃ l, Judge W us G (typed D0 (.sort l))) ∧
            ∀ l : Level, l.Equiv .zero → Judge W us G (typed D0 (.sort l)) → Judge W us G (typed (.proj a' i x) D0) := by
      intro S G ag st ht
      obtain ⟨a2, ps, x, ea, sx, sp, tx, _⟩ := family ag st ht hr
      obtain rfl := Int.ofNat.inj ea
      obtain ⟨k', K', sk, sK, tK⟩ := (hK S G ag ⟨_, .const _ ls⟩ fun q => absurd rfl q).has
      cases sk
      have lp := sp.length
      simp at lp
      refine ⟨x, sx, fun i => ?_⟩
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro D b hi pD sD
        obtain ⟨B, pB, sB⟩ := sD.sees sK (sp.append (sees_fields sx i))
        obtain ⟨D', E', rfl, sD', _⟩ := sB.of_pi
        refine ⟨D', sD', O.allowed ag.2.1 g one sh gap told sK tK (by omega) tx hi (fun i' q => ?_) pB⟩
        obtain ⟨D1, b1, s1, f1⟩ := pD i' q
        obtain ⟨B1, p1, sB1⟩ := s1.sees sK (sp.append (sees_fields sx i'))
        obtain ⟨D2, E2, rfl, sD2, sE2⟩ := sB1.of_pi
        refine ⟨D2, E2, p1, ?_⟩
        rcases f1 with f1 | ⟨l, tl, lz⟩
        · obtain ⟨E0, q, _⟩ := sE2.lower rfl (Nat.le_of_eq f1)
          exact .inl ⟨E0, q⟩
        · obtain ⟨D3, sD3, ⟨m, tm⟩, _⟩ := ih i' q (by omega) (fun i'' q' => pD i'' (by omega)) s1
          obtain rfl := sD3.unique sD2
          obtain ⟨y, Y, sy, sY, ty⟩ := (tl S G ag ⟨_, sD3⟩ fun _ => ⟨_, _, sD3, tm⟩).has
          cases sY
          obtain rfl := sy.unique sD3
          exact .inr ⟨l, lz, ty⟩
    obtain ⟨st1, ht1⟩ := record st ht
    obtain ⟨x, sx, f⟩ := main ag st1 ht1
    obtain ⟨D0, sD0, ⟨l, tl⟩, _⟩ := f i (by omega) pD sD
    refine ⟨⟨S, G, ag, ⟨_, sD0⟩, fun _ => ⟨_, _, sD0, tl⟩⟩, fun ⟨m, tm, mz⟩ S G ag st ht => ?_⟩
    obtain ⟨st1, ht1⟩ := record st ht
    obtain ⟨x, sx, f⟩ := main ag st1 ht1
    obtain ⟨D0, sD0, ⟨l, tl⟩, ok⟩ := f i (by omega) pD sD
    obtain ⟨y, Y, sy, sY, ty⟩ := (tm S G ag ⟨_, sD0⟩ fun _ => ⟨_, _, sD0, tl⟩).has
    cases sY
    obtain rfl := sy.unique sD0
    exact ⟨⟨_, _, .proj a' i sx, sD0, ok m mz ty⟩, l, _, _, sD0, .sort l, tl⟩

end Lanoda.Shell
