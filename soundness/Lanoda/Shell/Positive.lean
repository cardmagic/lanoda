import Lanoda.Shell.Header
/-! `open_recursive_field`: the positivity check for a field of a constructor. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {ok : Nat → Term → Prop}

/-- `occurs` as a step. Earlier fuel pays for its walk. -/
theorem occurs_keeps {n base z Ts u i t} {Q : Int → State → Prop} (o : Opened R base z 0 Ts u)
    (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hd : Holds u i t)
    (h : ∀ r v, Opened R base z 0 Ts v → Grow u v → cost v ≤ cost u + 1 → v.scalar "stackTop" = u.scalar "stackTop" →
      v.scalar "result" = u.scalar "result" → (r = 0 ↔ t.Mentions (Current z)) → Q r v) :
    Runs program n "occurs" [i] u Q := by
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  refine (occurs_spec hd o.went.inv.core o.went.inv.tables o.went.inv.numerals o.went.inv.stamps (by omega)).mono fun r v ⟨a, e, st, q⟩ => ?_
  obtain ⟨c1, c2, c3⟩ := stores_walk (t := v) o.went.inv.core o.went.inv.tables (fun x m => a.arrays x (by revert x; decide))
    (fun x m => a.scalars x (by revert x; decide)) fun k => Unmoved.both (.apart (as := scanNames) (cs := ["walkEpoch"]) a.arrays a.scalars) k
  have so : Soft u v := ⟨c1, c2, c3, ⟨fun x m => a.arrays x fun e => m ((by decide : ∀ x ∈ scanNames, x ∈ quietNames) x e),
    fun x m => a.scalars x fun e => m ((by decide : ∀ x ∈ ["walkEpoch"], x ∈ quietCounts) x e)⟩, fun _ => st⟩
  have v1 : v.scalar "stackTop" = u.scalar "stackTop" := a.scalars _ (by decide)
  have v2 : v.scalar "fuel" = u.scalar "fuel" := a.scalars _ (by decide)
  have vs : v.array "stack" = u.array "stack" := a.arrays _ (by decide)
  have cv : cost v = v.scalar "walkEpoch" + 2 ^ 32 * v.scalar "fuel" := rfl
  have same : Current u = Current z := by
    funext x; simp only [Current, o.went.arrays "constantJob" (by decide), o.went.scalars "currentDeclaration" (by decide)]
  exact h r v ⟨o.went.paid so ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [vs]) (by omega),
    ⟨fun i hi => by rw [vs]; exact c3.holds (o.context.entry i hi), o.context.range⟩, by rw [v1]; exact o.top⟩ c3 (by omega) v1 (a.scalars _ (by decide)) (same ▸ q)

theorem occurs_step {n base z Ts u i t} {Q : Int → State → Prop} (o : Opened R base z 0 Ts u)
    (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hd : Holds u i t)
    (h : ∀ r v, Opened R base z 0 Ts v → Grow u v → cost v ≤ cost u + 1 → v.scalar "stackTop" = u.scalar "stackTop" →
      (r = 0 ↔ t.Mentions (Current z)) → Q r v) :
    Runs program n "occurs" [i] u Q :=
  occurs_keeps o paid zn hd fun r v a b c d _ m => h r v a b c d m

/-- The kernel drops the last variables from the stack. -/
theorem Opened.restore {base z Ts Is u} {b : Int} (o : Opened R base z 0 (Ts ++ Is) u) (e : b = base + Ts.length) :
    Opened R base z 0 Ts { u with scalar := set u.scalar "stackTop" b } := by
  have ny := o.went.inv.numbers
  have tp := o.top
  have rg := o.context.range
  simp only [List.length_append] at tp rg
  have q2 := soft_near o.went.inv.core o.went.inv.tables (near_top u b)
  have ec : cost { u with scalar := set u.scalar "stackTop" b } = cost u := by simp [cost]
  have ns := ny.stack
  refine ⟨o.went.paid q2 ⟨by simpa using ny.fuel, by simpa using ny.epoch, by rw [ec]; exact ny.cost,
    by simp; omega⟩ (fun _ _ => rfl) (by rw [ec]; exact o.went.cost), ⟨fun j hj => ?_, by omega⟩, by simpa using e⟩
  have := q2.grow.holds (o.context.entry j (by simp; omega))
  rwa [List.getElem_append_left hj] at this

/-- The type `t` of a field is a function type that ends in a term that mentions the group. No domain mentions the group. The kernel
reduces the type before each binder. -/
inductive Positive (R : Setting) (C : Int → Prop) (L : Nat) (t : Term) : List Term → Term → Prop
  | nil {m} : t.Mentions C → R t m → m.Mentions C → Positive R C L t [] m
  | snoc {Is D b m} : Positive R C L t Is (.pi D b) → ¬D.Mentions C → R (b.fill [.free (L + Is.length) D] 0) m → m.Mentions C →
      Positive R C L t (Is ++ [D]) m

/-- The kernel can write the type `t` of a field without the group. -/
inductive Absent (R : Setting) (C : Int → Prop) (L : Nat) (t : Term) : Prop
  | plain : ¬t.Mentions C → Absent R C L t
  | reduced {m} : R t m → ¬m.Mentions C → Absent R C L t
  | inner {Is D b m} : Positive R C L t Is (.pi D b) → ¬D.Mentions C → R (b.fill [.free (L + Is.length) D] 0) m → ¬m.Mentions C → Absent R C L t

/-- The state of the loop. `m` is the rest of the type `t` of the field. -/
structure Fielding (R : Setting) (ok : Nat → Term → Prop) (z s : State) (top : Int) (Ts : List Term) (t : Term) (f : Frame) (u : State)
    (Is : List Term) (m : Term) : Prop where
  base : f "base" = s.scalar "stackTop"
  opened : Opened R top z 0 (Ts ++ Is) u
  paid : cost u ≤ cost s + 2 + 3 * Is.length
  few : (Ts ++ Is).length ≤ 65535
  body : Holds u (f "type") m
  closed : Closes m
  limited : ok (Ts ++ Is).length m
  positive : Positive R (Current z) Ts.length t Is m
  grown : Grow s u

/-- The real function `open_recursive_field`. With the result 1, the stack is the same as before. With the result 0, the type has the form
`Positive`, and `match_family` accepts its last term. A domain that mentions the group stops the kernel. -/
theorem open_recursive_field_step (K : Limits R ok) {n base z Ts s i t} {Q : Int → State → Prop} (hf : ∀ m, TotalSpec R "reduce_full" [] m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 31 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hd : Holds s i t) (cl : Closes t) (lt : ok Ts.length t)
    (no : ∀ v, Absent R (Current z) Ts.length t → Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 18 → Q 1 v)
    (yes : ∀ k v Is m j, Opened R base z 0 (Ts ++ Is) v → Grow s v → cost v ≤ cost s + 2 ^ 18 → (Ts ++ Is).length ≤ 65535 →
      Positive R (Current z) Ts.length t Is m → Closes m → ok (Ts ++ Is).length m → Holds v j m →
      Runs program k "match_family" [j] v fun r x => r = 0 → Q 0 { x with scalar := set x.scalar "result" j }) :
    Runs program n "open_recursive_field" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_open_recursive_field) rfl rfl ?_
    simp [f_open_recursive_field]
    refine occurs_step o (by omega) zn hd fun r u ou gu cu tu mu => ⟨fun r0 => ?_, fun r1 => no u (.plain fun q => r1 (mu.2 q)) ou gu (by omega)⟩
    refine hf n ou.went.inv (dz.went ou.went) (gu.holds hd) cl (K.able lt) fun v m wv tv hm rm cm => ?_
    have ov := ou.later wv (Int.le_refl _) tv
    have cv := wv.cost
    refine occurs_step ov (by omega) zn hm fun r1 w ow gw cw tw mw => ⟨fun r2 => ?_, fun r2 => no w (.reduced rm fun q => r2 (mw.2 q)) ow ((gu.trans wv.grow).trans gw) (by omega)⟩
    refine wp_loop (fun g x => ∃ Is m, Fielding R ok z s base Ts t g x Is m)
      ⟨[], m, by simp, by simpa using ow, by simp; omega, by simpa using few, by simpa using gw.holds hm, cm, by simpa using K.step lt rm,
        .nil (mu.1 r0) rm (mw.1 r2), (gu.trans wv.grow).trans gw⟩ ?_
    rintro k g x _ ⟨Is, m, a⟩
    have fw := a.few
    have pd := a.paid
    simp only [List.length_append] at fw
    simp [binary, truth]
    intros
    refine ⟨fun _ => ?_, fun tag => ?_⟩
    · exact yes _ x Is m _ a.opened a.grown (by omega) a.few a.positive a.closed a.limited a.body
    obtain ⟨D, b, rfl, dD, db⟩ := a.body.pi_parts tag
    have live := a.body.live
    intros
    refine occurs_step a.opened (by omega) zn dD fun r y oy gy cy ty my r3 => ?_
    rw [gy.node "nodeLeft" (by simp) _ live]
    intros
    refine push_local_step oy (by rw [oy.went.scalars _ (by decide), pb]) (gy.holds dD) fun q oq gq cq fq => ?_
    have qn := oq.went.inv.numbers.stack
    have liveq := (gy.trans gq).right live
    intros
    rw [wrap_small (by omega) (by omega)]
    refine last_step oq (by omega) zn (by rw [liveq]; exact (gy.trans gq).holds db) fun p op gp cp hp => ?_
    simp only [List.length_append, List.length_singleton] at fq
    have cD : Closes (b.fill [.free (0 + (Ts ++ Is).length) D] 0) := by
      have := a.closed
      simp only [Closes, Term.bound] at this
      exact Nat.le_zero.1 (fill_bound (by simp [Term.bound]) b 0 (by simp; omega))
    have lb : ok ((Ts ++ Is).length + 1) (b.fill [.free (0 + (Ts ++ Is).length) D] 0) := by
      have := K.opened a.limited
      rwa [Nat.zero_add]
    refine hf _ op.went.inv (dz.went op.went) hp cD (K.able lb) fun e m' we te he re ce => ?_
    have oe := op.later we (Int.le_refl _) te
    have ec := we.cost
    rw [tests_not]
    simp
    refine occurs_step oe (by omega) zn he fun r4 c oc gc cc tc mc => ?_
    have g5 : Grow s c := ((((a.grown.trans gy).trans gq).trans gp).trans we.grow).trans gc
    refine ⟨fun r5 => ?_, fun r5 => ⟨Is ++ [D], m', by simp [a.base], by simpa using oc, by simp; omega, by simp; omega, by simpa using gc.holds he, ce,
      by simpa [Nat.add_assoc] using K.step lb re, a.positive.snoc (fun q => r3 (my.2 q)) (by simpa using re) (mc.1 r5), g5⟩⟩
    have := (show Opened R base z 0 (Ts ++ (Is ++ [D])) c by simpa using oc).restore (b := g "base") (by rw [a.base]; exact o.top)
    exact no _ (.inner a.positive (fun q => r3 (my.2 q)) (by simpa using re) fun q => absurd (mc.2 q) (by simpa using r5)) this
      (g5.trans (soft_near oc.went.inv.core oc.went.inv.tables (near_top c _)).grow) (by simp [cost] at *; omega)
end Lanoda.Shell
