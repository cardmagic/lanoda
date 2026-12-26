import Lanoda.Shell.Quotient
/-! `singleton_major` and `structure_major`: a constructor in place of the major premise of a recursor. -/
namespace Lanoda.Shell
open Kernel

/-- The constructor `k` with the first `p` arguments. The last argument comes first in `vs`. -/
abbrev made (k : Int) (ls : List Level) (vs : List Term) (p : Nat) : Term :=
  applied (.const k ls) (vs.drop (vs.length - p))

/-- `apply_type_parameters` applies the constructor `k` to the parameters in the type. -/
theorem apply_type_parameters_spec {R : Setting} {n s i a k ls} {vs : List Term} {p : Nat} {Q : Int → State → Prop}
    (w : Inv R s) (hd : Holds s i (applied (.const a ls) vs)) (small : p < 2 ^ 60)
    (h : ∀ u, Calmly R s u → p ≤ vs.length → Holds u (u.scalar "result") (made k ls vs p) → Q 0 u) :
    Runs program n "apply_type_parameters" [k, i, p] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_apply_type_parameters) rfl rfl ?_
    have num := w.numbers
    have n4 := num.stack
    simp [f_apply_type_parameters, binary, truth]
    refine unwind_spec (vs := []) (base := s.scalar "stackTop") w.core w.tables
      ⟨by simp, fun _ q => by simp at q, by simp; omega⟩ hd (by simpa using n4.2)
      fun x m new nx lo top cx tx px hm nm em => ?_
    simp only [List.nil_append] at px top em
    obtain ⟨rfl, rfl⟩ := applied_inj (k := .const a ls) nm rfl em
    have pt := px.top
    have x1 : x.scalar "walkEpoch" = s.scalar "walkEpoch" := nx.scalars _ (by decide) (by decide)
    have x2 : x.scalar "fuel" = s.scalar "fuel" := nx.scalars _ (by decide) (by decide)
    have ecx : cost x = cost s := by simp only [cost, x1, x2]
    have wx : Went R (s.scalar "stackTop") s x := (Went.refl w).paid (soft_near w.core w.tables nx)
      ⟨by rw [x2]; exact num.fuel, by rw [x1]; exact num.epoch, by rw [ecx]; exact num.cost, by omega⟩ lo
      (Int.le_of_eq ecx)
    have hl : Lists x (x.array "nodeRight" (x.scalar "result")) ls := by cases hm; assumption
    intros
    refine node_step wx.inv (.const hl) fun y wy ty hy => ?_
    have wy := wx.trans wy (by omega)
    have py := px.went (by rw [← pt]; exact (Went.trans (.refl wx.inv) ‹Went R (x.scalar "stackTop") x y› (Int.le_refl _))) ty
    refine wp_loop (fun g v => ∃ i : Nat, i ≤ p ∧ i ≤ new.length ∧ g "count" = (p : Int) - i ∧
      g "position" = s.scalar "stackTop" + new.length - i ∧ g "base" = s.scalar "stackTop" ∧
      Went R (s.scalar "stackTop") s v ∧ v.scalar "stackTop" = x.scalar "stackTop" ∧ Pile v (s.scalar "stackTop") new ∧
      Holds v (g "term") (applied (.const k ls) (new.drop (new.length - i))))
      ⟨0, by omega, by omega, by simp, by simp; omega, by simp, wy, ty, py, by simpa [applied] using hy⟩ ?_
    rintro j g v _ ⟨i, ip, il, gc, gp, gb, wv, tv, pv, hv⟩
    simp [binary, truth, gc, gp, gb]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl : i = p := by omega
      have nv := wv.inv.numbers
      have q5 := soft_near wv.inv.core wv.inv.tables (t := { v with scalar := set (set v.scalar "stackTop" (s.scalar "stackTop")) "result" (g "term") })
        ⟨fun _ _ => rfl, fun x a b => by simp [a, b]⟩
      refine h _ ⟨wv.paid q5 ⟨by simpa using nv.fuel, by simpa using nv.epoch, by simpa [cost] using nv.cost,
        by simpa using n4⟩ (fun _ _ => rfl) (by simpa [cost] using wv.cost), by simp⟩ il ?_
      simpa using q5.grow.holds hv
    · intro q
      have lt : i < new.length := by omega
      rw [wrap_small (by omega) (by omega), wrap_small (by omega) (by omega)]
      intros
      obtain ⟨a, ha⟩ : ∃ a, new[new.length - (i + 1)]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hs : Holds v (v.array "stack" (s.scalar "stackTop" + new.length - i - 1)) a := by
        have := pv.value (new.length - (i + 1)) (by omega)
        rw [show s.scalar "stackTop" + ((new.length - (i + 1) : Nat) : Int) = s.scalar "stackTop" + new.length - i - 1 by omega] at this
        rw [List.getElem?_eq_getElem (by omega)] at ha
        cases ha
        exact this
      refine node_step wv.inv (.app hv hs) fun o wo to ho => ?_
      have po := pv.went (by rw [← pv.top]; exact wo) to
      refine ⟨i + 1, by omega, by omega, by omega, by omega, wv.trans wo (by rw [pv.top]; omega), to.trans tv, po, ?_⟩
      rw [applied_get ha, show new.length - (i + 1) + 1 = new.length - i by omega]
      simpa using ho

/-- The rule for `singleton_major`: a proof of a proposition with one constructor and no fields is equal to
the constructor. -/
structure SingleRule {R : Setting} (T : Typing R) : Prop where
  use : ∀ {s c F}, R.good s → s.array "constantKind" c = 8 → Visible s c → Singular s c → FamilyOf s c F →
    ∃ p : Nat, s.array "inductiveParameters" F = p ∧ p < 2 ^ 60 ∧ ∀ {ls vs t}, p ≤ vs.length → T.ready 0 t →
      T.typed 0 t (applied (.const F ls) vs) →
      T.ready 0 (made (s.array "constructorList" (s.array "inductiveConstructorStart" F)) ls vs p) ∧
      ∀ {q}, T.typed 0 (made (s.array "constructorList" (s.array "inductiveConstructorStart" F)) ls vs p) q →
        T.both (applied (.const F ls) vs) q ∧
        (T.same (applied (.const F ls) vs) q →
          R t (made (s.array "constructorList" (s.array "inductiveConstructorStart" F)) ls vs p))

theorem made_closes {k ls vs p a ms} (h : Closes (applied (.const a ms) vs)) : Closes (made k ls vs p) :=
  closes_applied.2 ⟨rfl, fun v m => (closes_applied.1 h).2 v (List.mem_of_mem_drop m)⟩

/-- The state after a step, with another result. -/
theorem Calmly.result {R : Setting} {s u} (h : Calmly R s u) (j : Int) :
    Calmly R s { u with scalar := set u.scalar "result" j } := h.trans ⟨h.1.inv.result j, by simp⟩

theorem Calmly.visible {R : Setting} {s u c} (h : Calmly R s u) (v : Visible s c) : Visible u c := by
  simp only [Visible] at v ⊢
  rwa [h.1.arrays _ (by decide), h.1.arrays _ (by decide), h.1.scalars _ (by decide), h.1.scalars _ (by decide)]

/-- The real function `singleton_major`, when the functions that it calls are correct. -/
theorem singleton_major_step {R : Setting} {T : Typing R} (E : Families R) (S : SingleRule T) {n}
    (hi : ∀ m < n, InferSpec T m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (he : ∀ m < n, EqualSpec T m) :
    MajorSpec R "singleton_major" Singular n := by
  intro s i t c Q one w df hd cl ab k8 vi h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_singleton_major) rfl rfl ?_
    simp [f_singleton_major, binary, truth]
    refine family_of_recursor_spec E w vi k8 fun u fu wu fam => ?_
    generalize u.scalar "result" = F at fam ⊢
    have cu : Calmly R s u := ⟨wu _, fu.scalars _ (by decide)⟩
    have rt := T.ableReady ab
    refine hi n (by omega) cu.1.inv (df.went cu.1) (cu.1.grow.holds hd) cl rt fun v A wv tv hv ta ca => ?_
    have cv := cu.trans ⟨wv, tv⟩
    refine hf n (by omega) cv.1.inv (df.went cv.1) hv ca (T.able (T.readyType rt ta)) fun x B wx tx hx rx cb => ?_
    have cx := cv.trans ⟨wx, tx⟩
    have tb := T.conv ta rx
    refine head_of_spec cx.1.inv.core hx fun p m vs hm _ em => ?_
    have cy := cx.result p
    have hy : Holds { x with scalar := set x.scalar "result" p } (x.scalar "result") B := (cx.1.inv.result (base := 0) p).grow.holds hx
    have ey : ({ x with scalar := set x.scalar "result" p } : State).scalar "result" = p := by simp
    simp only [set_same]
    have ya : ({ x with scalar := set x.scalar "result" p } : State).array = x.array := rfl
    generalize ({ x with scalar := set x.scalar "result" p } : State) = y at *
    intros
    refine ⟨fun _ => h 1 y cy.1 cy.2 (by omega), fun z => ?_⟩
    rw [← ya]
    intros
    refine ⟨fun q => ?_, fun _ => h 1 y cy.1 cy.2 (by omega)⟩
    obtain ⟨ls, rfl, _⟩ := hm.const_of (by simpa [tagOf, ya] using z)
    subst em
    rw [q] at hy tb cb
    obtain ⟨p', ep, sp, use⟩ := S.use cy.1.inv.good (by rw [cy.1.arrays _ (by decide)]; exact k8) (cy.visible vi)
      (by rw [Singular, cy.1.arrays _ (by decide), cy.1.arrays _ (by decide), cy.1.scalars _ (by decide)]; exact one) (fam.went cy.1)
    generalize y.array "constructorList" (y.array "inductiveConstructorStart" F) = k at use ⊢
    rw [ep]
    intros
    refine apply_type_parameters_spec cy.1.inv hy sp fun o co le ho => ?_
    obtain ⟨rm, use⟩ := use le rt tb
    have coo := cy.trans co
    have cm : Closes (made k ls vs p') := made_closes cb
    refine hi n (by omega) coo.1.inv (df.went coo.1) ho cm rm fun a C wa ta' ha tc cc => ?_
    have ca := coo.trans ⟨wa, ta'⟩
    obtain ⟨bo, use⟩ := use tc
    refine he n (by omega) ca.1.inv (df.went ca.1) ((co.trans ⟨wa, ta'⟩).1.grow.holds hy) ha cb cc bo fun r b wb tb' e => ?_
    have cb' := ca.trans ⟨wb, tb'⟩
    refine ⟨fun z => ?_, fun _ => h 1 b cb'.1 cb'.2 (by omega)⟩
    have cr := cb'.result (o.scalar "result")
    refine h 0 _ cr.1 cr.2 fun _ => ⟨_, ?_, use (e z), cm⟩
    simpa using ((wa.trans wb (by rw [ta']; exact Int.le_refl _)).grow.trans (cb'.1.inv.result (base := 0) _).grow).holds ho

/-- `c` is a family with one constructor, no indices, and no recursion. -/
def Structured (s : State) (c : Int) : Prop := s.array "constantKind" c = 6 ∧ s.array "inductiveConstructorCount" c = 1 ∧
  s.array "inductiveIndices" c = 0 ∧ s.array "inductiveRecursive" c = 0

/-- The rule for `structure_major`: a structure `whole F` is equal to its constructor with the projections. -/
structure StructureRule {R : Setting} (T : Typing R) (whole : Int → Prop) : Prop where
  use : ∀ {s F}, R.good s → whole F → Structured s F → ∃ p size : Nat, s.array "inductiveParameters" F = p ∧
    s.array "constructorFields" (s.array "constructorList" (s.array "inductiveConstructorStart" F)) = size ∧
    p < 2 ^ 60 ∧ size < 2 ^ 60 ∧ ∀ {ls vs t}, T.ready 0 t → T.typed 0 t (applied (.const F ls) vs) →
      R t (applied (made (s.array "constructorList" (s.array "inductiveConstructorStart" F)) ls vs p) (fields F t size))

/-- The recursors of the structures `whole`. -/
def Wholly (whole : Int → Prop) (s : State) (c : Int) : Prop := ∀ F, FamilyOf s c F → whole F
/-- The recursors of a family with a field that has no projection, such as `Exists`. -/
def Partly (whole : Int → Prop) (s : State) (c : Int) : Prop := ∃ F, FamilyOf s c F ∧ ¬whole F

theorem Structured.like {R : Setting} {n s c} {Q : Int → State → Prop} (yes : Structured s c → Q 0 s) (no : Q 1 s) :
    Runs program n "structure_like" [c] s fun r u => (r = 0 → Q 0 u) ∧ (¬r = 0 → Q 1 u) :=
  structure_like_spec fun _ k => ⟨fun z => yes (k z), fun _ => no⟩

/-- The real function `structure_major`, when the functions that it calls are correct. -/
theorem structure_major_step {R : Setting} {T : Typing R} {whole : Int → Prop} (E : Families R) (S : StructureRule T whole) {n}
    (hi : ∀ m < n, InferSpec T m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) :
    MajorSpec R "structure_major" (Wholly whole) n := by
  intro s i t c Q wh w df hd cl ab k8 vi h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_structure_major) rfl rfl ?_
    have rt := T.ableReady ab
    simp [f_structure_major, binary, truth]
    refine is_constructor_application_spec w.core hd fun r0 p0 _ => ?_
    have c0 := (Calmly.refl w).result p0
    generalize ({ s with scalar := set s.scalar "result" p0 } : State) = s0 at *
    refine ⟨fun _ => h 1 s0 c0.1 c0.2 (by omega), fun _ => ?_⟩
    refine family_of_recursor_spec E c0.1.inv (c0.visible vi) (by rw [c0.1.arrays _ (by decide)]; exact k8) fun u fu wu fam => ?_
    have cu := c0.trans ⟨wu _, fu.scalars _ (by decide)⟩
    generalize u.scalar "result" = F at fam ⊢
    have wF : whole F := wh F (fam.back c0.1 (E.type w.good vi).choose_spec.choose_spec)
    refine structure_like_spec fun r sl => ⟨fun z => ?_, fun _ => h 1 u cu.1 cu.2 (by omega)⟩
    obtain ⟨p', size, ep, es, sp, ss, use⟩ := S.use cu.1.inv.good wF (sl z)
    refine hi n (by omega) cu.1.inv (df.went cu.1) (cu.1.grow.holds hd) cl rt fun v A wv tv hv ta ca => ?_
    have cv := cu.trans ⟨wv, tv⟩
    refine hf n (by omega) cv.1.inv (df.went cv.1) hv ca (T.able (T.readyType rt ta)) fun x B wx tx hx rx cb => ?_
    have cx := cv.trans ⟨wx, tx⟩
    have tb := T.conv ta rx
    refine head_of_spec cx.1.inv.core hx fun p m vs hm _ em => ?_
    have cy := cx.result p
    have cxy := (Calmly.refl cx.1.inv).result p
    have hy : Holds { x with scalar := set x.scalar "result" p } (x.scalar "result") B := (cx.1.inv.result (base := 0) p).grow.holds hx
    have ey : ({ x with scalar := set x.scalar "result" p } : State).scalar "result" = p := by simp
    simp only [set_same]
    have ya : ({ x with scalar := set x.scalar "result" p } : State).array = x.array := rfl
    generalize ({ x with scalar := set x.scalar "result" p } : State) = y at *
    intros
    refine ⟨fun _ => h 1 y cy.1 cy.2 (by omega), fun z => ?_⟩
    rw [← ya]
    intros
    refine ⟨fun q => ?_, fun _ => h 1 y cy.1 cy.2 (by omega)⟩
    obtain ⟨ls, rfl, _⟩ := hm.const_of (by simpa [tagOf, ya] using z)
    subst em
    rw [q] at hy tb cb
    have rb := T.readyType rt tb
    refine hi n (by omega) cy.1.inv (df.went cy.1) hy cb rb fun a C wa ta' ha tc cc => ?_
    have c1 := cy.trans ⟨wa, ta'⟩
    refine hf n (by omega) c1.1.inv (df.went c1.1) ha cc (T.able (T.readyType rb tc)) fun b C' wb tb' _ _ _ => ?_
    have c2 := c1.trans ⟨wb, tb'⟩
    refine ⟨fun _ => ?_, fun _ => h 1 b c2.1 c2.2 (by omega)⟩
    have cub : Went R (u.scalar "stackTop") u b := by
      have e1 : u.scalar "stackTop" = x.scalar "stackTop" := (tx.trans tv).symm
      have e2 : u.scalar "stackTop" = y.scalar "stackTop" := cu.2.trans cy.2.symm
      exact (((wv.trans wx (by omega)).trans cxy.1 (by omega)).trans wa (by omega)).trans wb (by omega)
    rw [cub.arrays "inductiveConstructorStart" (by decide), cub.arrays "constructorList" (by decide),
      cub.arrays "inductiveParameters" (by decide), ep]
    generalize u.array "constructorList" (u.array "inductiveConstructorStart" F) = k at use es ⊢
    intros
    refine apply_type_parameters_spec c2.1.inv ((wa.trans wb (by omega)).grow.holds hy) sp fun o co le ho => ?_
    have use := use rt tb
    have c4 := c2.trans co
    have cm : Closes (made k ls vs p') := made_closes cb
    have sz : o.array "constructorFields" k = size := by
      rw [(cub.trans co.1 (by have := cu.2; have := c2.2; omega)).arrays "constructorFields" (by decide)]; exact es
    refine (wp_loop (fun g x => ∃ j : Nat, j ≤ size ∧ g "index" = (j : Int) ∧ g "constructor" = k ∧ g "family" = F ∧
      g "major" = i ∧ Calmly R s x ∧ x.array "constructorFields" k = size ∧
      Holds x (g "term") (applied (made k ls vs p') (fields F t j)))
      (Q := fun r g x => r = .next ∧ Calmly R s x ∧ Holds x (g "term") (applied (made k ls vs p') (fields F t size)))
      ⟨0, by omega, by simp, by simp, by simp, by simp, c4, sz, by simpa [fields, applied] using ho⟩ ?_).mono ?_
    · rintro l g x _ ⟨j, js, gi, gk, gf, gm, cx, xs, hx⟩
      simp [binary, truth, gi, gk, gf, gm, xs]
      intros
      refine ⟨fun z => ?_, fun z => ?_⟩
      · obtain rfl : j = size := by omega
        exact ⟨cx, hx⟩
      · refine projection_node (b := j) cx.1.inv (cx.1.grow.holds hd) (by omega) fun y wy ty hy => ?_
        refine node_step wy.inv (.app (wy.grow.holds hx) hy) fun o wo to ho => ?_
        have co := (cx.trans ⟨wy, ty⟩).trans ⟨wo, to⟩
        refine ⟨j + 1, by omega, by rw [wrap_small (by omega) (by omega)]; simp, co, ?_, ho⟩
        rw [wo.arrays _ (by decide), wy.arrays _ (by decide)]; exact xs
    · rintro r g x ⟨rfl, cx, hx⟩
      have cr := cx.result (g "term")
      refine ⟨fun _ => h 0 _ cr.1 cr.2 fun _ => ⟨_, ?_, use, ?_⟩, fun q => absurd rfl q⟩
      · simpa using (cx.1.inv.result (base := 0) _).grow.holds hx
      · exact closes_applied.2 ⟨cm, fields_bound cl⟩

/-- `structure_major` stops for a structure that is not `whole`, because the type of the major premise is a
proposition. -/
theorem structure_major_stop {R : Setting} {T : Typing R} {whole : Int → Prop} (E : Families R) {n}
    (hi : ∀ m < n, InferSpec T m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) (hp : ∀ m < n, PromptSpec T whole m) :
    MajorSpec R "structure_major" (Partly whole) n := by
  intro s i t c Q ⟨F0, fam0, nw⟩ w df hd cl ab k8 vi h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_structure_major) rfl rfl ?_
    have rt := T.ableReady ab
    simp [f_structure_major, binary, truth]
    refine is_constructor_application_spec w.core hd fun r0 p0 _ => ?_
    have c0 := (Calmly.refl w).result p0
    generalize ({ s with scalar := set s.scalar "result" p0 } : State) = s0 at *
    refine ⟨fun _ => h 1 s0 c0.1 c0.2 (by omega), fun _ => ?_⟩
    refine family_of_recursor_spec E c0.1.inv (c0.visible vi) (by rw [c0.1.arrays _ (by decide)]; exact k8) fun u fu wu fam => ?_
    have cu := c0.trans ⟨wu _, fu.scalars _ (by decide)⟩
    generalize u.scalar "result" = F at fam ⊢
    obtain rfl : F = F0 := (fam.back c0.1 (E.type w.good vi).choose_spec.choose_spec).unique fam0
    refine structure_like_spec fun r sl => ⟨fun z => ?_, fun _ => h 1 u cu.1 cu.2 (by omega)⟩
    have sl := sl z
    refine hi n (by omega) cu.1.inv (df.went cu.1) (cu.1.grow.holds hd) cl rt fun v A wv tv hv ta ca => ?_
    have cv := cu.trans ⟨wv, tv⟩
    refine hf n (by omega) cv.1.inv (df.went cv.1) hv ca (T.able (T.readyType rt ta)) fun x B wx tx hx rx cb => ?_
    have cx := cv.trans ⟨wx, tx⟩
    have tb := T.conv ta rx
    refine head_of_spec cx.1.inv.core hx fun p m vs hm _ em => ?_
    have cy := cx.result p
    have cxy := (Calmly.refl cx.1.inv).result p
    have hy : Holds { x with scalar := set x.scalar "result" p } (x.scalar "result") B := (cx.1.inv.result (base := 0) p).grow.holds hx
    have ey : ({ x with scalar := set x.scalar "result" p } : State).scalar "result" = p := by simp
    simp only [set_same]
    have ya : ({ x with scalar := set x.scalar "result" p } : State).array = x.array := rfl
    generalize ({ x with scalar := set x.scalar "result" p } : State) = y at *
    intros
    refine ⟨fun _ => h 1 y cy.1 cy.2 (by omega), fun z => ?_⟩
    rw [← ya]
    intros
    refine ⟨fun q => ?_, fun _ => h 1 y cy.1 cy.2 (by omega)⟩
    obtain ⟨ls, rfl, _⟩ := hm.const_of (by simpa [tagOf, ya] using z)
    subst em
    rw [q] at hy tb cb
    have cuy : Went R (u.scalar "stackTop") u y := (wv.trans wx (by omega)).trans cxy.1 (by omega)
    have one : Single y F (y.array "constructorList" (y.array "inductiveConstructorStart" F)) :=
      ⟨by rw [cuy.arrays _ (by decide)]; exact sl.1, by rw [cuy.arrays _ (by decide)]; exact sl.2.1,
        by rw [cuy.arrays _ (by decide)]; exact sl.2.2.1, rfl⟩
    refine hp n (by omega) cy.1.inv (df.went cy.1) one nw rt tb hy cb fun a wa ta' _ red => ?_
    have c1 := cy.trans ⟨wa, ta'⟩
    refine red fun b wb tb' e => ?_
    have c2 := c1.trans ⟨wb, tb'⟩
    exact ⟨fun q => absurd e q, fun _ => h 1 b c2.1 c2.2 (by omega)⟩

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem SeesAll.take {S : Scope} {ts es} (h : SeesAll S ts es) : ∀ p, SeesAll S (ts.take p) (es.take p) := by
  induction h with
  | nil => intro p; cases p <;> exact .nil
  | cons a _ ih => intro p; cases p with
    | zero => exact .nil
    | succ p => exact .cons a (ih p)

/-- The meaning of an application from the meaning of its arguments. -/
theorem SeesAll.apply {S : Scope} : ∀ {es : List Expr} {ts h k}, SeesAll S ts es → Sees S 0 h k →
    Sees S 0 (applied h ts.reverse) (apps k es)
  | [], _, _, _, .nil, s => s
  | _ :: _, _, _, _, .cons (ts := ts) a r, s => by
    have := r.apply (.app s a)
    simpa [applied, apps] using this

theorem SeesAll.made {S : Scope} {vs : List Term} {es ls} {k p : Nat} (h : SeesAll S vs.reverse es) :
    Sees S 0 (Shell.made k ls vs p) (apps (.const k ls) (es.take p)) := by
  have := (h.take p).apply (.const (S := S) (k := 0) k ls)
  rwa [List.take_reverse, List.reverse_reverse] at this

/-- What the theory must know about the recursors of a proposition with one constructor and no fields:
a type of the family is a proposition, and the constructor accepts the parameters of the type. -/
structure HasSingles (W : World) (us : List Nat) (R : Setting) : Prop where
  single : ∀ {s c F}, R.good s → s.array "constantKind" c = 8 → Visible s c → Singular s c → FamilyOf s c F →
    ∃ a k p : Nat, F = a ∧ s.array "constructorList" (s.array "inductiveConstructorStart" F) = k ∧
      s.array "inductiveParameters" F = p ∧ p < 2 ^ 60 ∧ ∀ {G ls es l}, Lanoda.Full.Sound W us G →
        Judge W us G (typed (apps (.const a ls) es) (.sort l)) →
        p ≤ es.length → Judge W us G (typed (apps (.const a ls) es) (.sort .zero)) ∧
          ∃ X, Judge W us G (typed (apps (.const k ls) (es.take p)) X)

/-- The meaning of the type of a term, when the type is an application of a constant. -/
theorem Good.spine {S : Scope} {G t F ls} {vs : List Term} (g : Good W us S G t (applied (.const F ls) vs)) :
    ∃ (a : Nat) (es : List Expr) (x : Expr) (l : Level), F = a ∧ SeesAll S vs.reverse es ∧ Sees S 0 t x ∧
      Sees S 0 (applied (.const F ls) vs) (apps (.const a ls) es) ∧
      Judge W us G (typed x (apps (.const a ls) es)) ∧ Judge W us G (typed (apps (.const a ls) es) (.sort l)) := by
  obtain ⟨x, X, sx, sX, tx⟩ := g.has
  obtain ⟨l, X', _, i1, i2, tX⟩ := g.type
  cases i2
  obtain rfl := i1.unique sX
  obtain ⟨a, es, rfl, rfl, sp⟩ := sX.spine
  exact ⟨a, es, x, l, rfl, sp, sx, sX, tx, tX⟩

/-- The typed theory satisfies `SingleRule`, because it has proof irrelevance. -/
theorem typing_single (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)
    (R : Setting) (e : Meant W us R) (H : HasSingles W us R) : SingleRule (typing sw inj uniq cons R e) where
  use := by
    intro s c F g k8 vi one fam
    obtain ⟨a, k, p, rfl, ek, ep, sp, h⟩ := H.single g k8 vi one fam
    refine ⟨p, ep, sp, fun {ls vs t} le rt ht => ?_⟩
    rw [ek]
    have at' : ∀ {S G}, Standing W us S G → Typable W us S G t → ∃ es x X,
        Sees S 0 t x ∧ Sees S 0 (applied (.const a ls) vs) (apps (.const a ls) es) ∧
        Judge W us G (typed x (apps (.const a ls) es)) ∧ Judge W us G (typed (apps (.const a ls) es) (.sort .zero)) ∧
        Sees S 0 (made k ls vs p) (apps (.const k ls) (es.take p)) ∧
        Judge W us G (typed (apps (.const k ls) (es.take p)) X) := by
      intro S G ag th
      obtain ⟨a', es, x, l, ea, sp, sx, sX, tx, tX⟩ := (ht S G ag (th.imp fun _ h => h.choose_spec.1) fun _ => th).spine
      obtain rfl := Int.ofNat.inj ea
      have len := sp.length
      simp at len
      obtain ⟨t0, X, tk⟩ := h ag.2.1 tX (by omega)
      exact ⟨es, x, X, sx, sX, tx, t0, sp.made, tk⟩
    obtain ⟨S, G, ag, _, th⟩ := rt
    have th := th (by decide)
    obtain ⟨es, x, X, sx, sX, tx, t0, sm, tm⟩ := at' ag th
    refine ⟨⟨S, G, ag, ⟨_, sm⟩, fun _ => ⟨_, _, sm, tm⟩⟩, fun {q} hq => ⟨?_, fun same => ?_⟩⟩
    · obtain ⟨l, _, _, i, _, r⟩ := (hq S G ag ⟨_, sm⟩ fun _ => ⟨_, _, sm, tm⟩).type
      exact ⟨S, G, ag, ⟨_, _, sX, t0⟩, ⟨_, _, i, r⟩⟩
    · rw [e.rel]
      intro S G ag x T0 v tv
      obtain ⟨es, x', X, sx, sX, tx, t0, sm, tm⟩ := at' ag ⟨x, T0, v, tv⟩
      obtain rfl := sx.unique v
      have gq := hq S G ag ⟨_, sm⟩ fun _ => ⟨_, _, sm, tm⟩
      obtain ⟨y, Y, sy, sY, ty⟩ := gq.has
      obtain ⟨l, Y', _, i1, i2, tY⟩ := gq.type
      cases i2
      obtain rfl := i1.unique sY
      obtain rfl := sy.unique sm
      have eq := (Alike.at sw cons same S G ag _ _ _ sX sY t0 ⟨_, tY⟩).1
      have ty := Judge.conv ty (.symm eq)
      exact ⟨_, sm, .of uniq ag.2.1 fun _ => ⟨tx, ty, .irrelevant t0 tx ty⟩⟩

/-- The typed theory satisfies `StructureRule`, because it has eta for structures. -/
theorem typing_structure (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)
    (R : Setting) (e : Meant W us R) (H : HasRecords W us R) :
    StructureRule (typing sw inj uniq cons R e) (AllFields W) where
  use := by
    rintro s F g ⟨a, S, rfl, sh, wh⟩ ⟨k6, one, ix, _⟩
    obtain ⟨ek, ep, es, small⟩ := H.single g ⟨k6, one, ix, rfl⟩ sh
    refine ⟨S.params, S.size, ep, es, H.few sh, by omega, fun {ls vs t} rt ht => ?_⟩
    rw [ek, e.rel]
    intro S' G ag x T0 v tv
    obtain ⟨a', es, x', l, ea, sp, sx, sX, tx, tX⟩ := (ht S' G ag ⟨x, v⟩ fun _ => ⟨x, T0, v, tv⟩).spine
    obtain rfl := Int.ofNat.inj ea
    obtain rfl := sx.unique v
    obtain ⟨m1, lp⟩ := H.family ag.2.1 sh tX
    obtain ⟨_, th⟩ := apps_head tX
    obtain ⟨_, _, _, m2⟩ := const_inv th
    have sm : Sees S' 0 (made S.maker ls vs S.params) (apps (.const S.maker ls) es) := by
      have := sp.made (k := S.maker) (ls := ls) (p := S.params)
      rwa [List.take_of_length_le (by omega)] at this
    have sf := (sees_fields (a := a) sx S.size).apply sm
    rw [List.reverse_reverse, ← apps_append] at sf
    exact ⟨_, sf, .of uniq ag.2.1 fun _ => ⟨tx, H.whole ag.2.1 sh wh tx, .record sh wh m1 m2 lp tx⟩⟩

end Lanoda.Shell
