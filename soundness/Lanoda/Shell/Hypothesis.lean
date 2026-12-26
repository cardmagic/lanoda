import Lanoda.Shell.Rectype
/-! The induction hypotheses, and the recursive calls in the rules of a recursor. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- What `open_recursive_field` must do while the kernel builds the recursors. The table of families `Hs` does not change. The kernel has
no check that stops a change of the table at this stage, so this is a condition of the theorems below, and not a theorem. -/
def ReopenSpec (T : Typing R) (ok : Nat → Term → Prop) (base : Int) (z : State) (Hs : List (Int × Term)) (n : Nat) : Prop :=
  ∀ {Ts : List Term} {s i t} {Q : Int → State → Prop}, Opened R base z 0 Ts s → cost s + 2 ^ 31 ≤ cost z → Ts.length ≤ 65535 → Holds s i t →
    Closes t → ok Ts.length t → (∀ Is m, Positive R (Current z) Ts.length t Is m → Sound T z m Hs) →
    (∀ v, Absent R (Current z) Ts.length t → Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 18 → Q 1 v) →
    (∀ x Is m (k : Nat), Opened R base z 0 (Ts ++ Is) x → Grow s x → cost x ≤ cost s + 2 ^ 19 → (Ts ++ Is).length ≤ 65535 →
      Positive R (Current z) Ts.length t Is m → Belongs T z m Hs k → x.scalar "matchedFamily" = k → Holds x (x.scalar "result") m →
      Closes m → ok (Ts ++ Is).length m → Q 0 x) →
    Runs program n "open_recursive_field" [i] s Q

/-- Each entry of the table is a family with levels and parameters. -/
def Shaped (Hs : List (Int × Term)) : Prop := ∀ h ∈ Hs, ∃ ls us, h.2 = applied (.const h.1 ls) us

/-- The type `m` is the family `k` of the table, applied to the indices `ws`. -/
structure Target (T : Typing R) (z : State) (m : Term) (Hs : List (Int × Term)) (k : Nat) (ws : List Term) : Prop where
  belongs : Belongs T z m Hs k
  place : k < Hs.length
  whole : ∃ p, applied p ws = m ∧ (p = (Hs[k]'place).2 ∨ T.same p (Hs[k]'place).2)
  count : z.array "inductiveIndices" (Hs[k]'place).1 = ws.length
  few : ws.length ≤ 65535

theorem Belongs.target {z m Hs k} (b : Belongs T z m Hs k) (sh : Shaped Hs) (so : Sound T z m Hs) : ∃ ws, Target T z m Hs k ws := by
  obtain ⟨c, ls, us, ws, p, h, ins, hk, eq⟩ := id b
  obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
  have hc : h.1 = c := by
    rcases eq with e | ⟨e, _⟩
    · obtain ⟨ls', us', e'⟩ := sh h (ek ▸ List.getElem_mem lk)
      have := (applied_inj (h := .const c ls) (k := .const h.1 ls') rfl rfl (ins.head.trans (e.trans e'))).1
      cases this; rfl
    · exact e
  have nr := so.narrow c ls (ws ++ us) (by rw [applied_append, ins.head]; exact ins.whole) ins.kind
  have ix := ins.indices
  refine ⟨ws, b, lk, ⟨p, ins.whole, ?_⟩, by rw [ek, hc]; exact ix.symm, by omega⟩
  rw [ek]
  exact eq.imp id And.right

/-- The induction hypothesis for the field `f`: the motive of the family applied to the indices and to the field. -/
def hypothesisType (L : Nat) (f : Term) (Is ws : List Term) (motive : Term) : Term :=
  telescope 6 L 0 Is ((Term.app (applied motive ws) (applied f (locals L Is))).abs L Is.length)

/-- The real function `push_hypothesis`. The motives are the variables of the context from `P`. -/
theorem push_hypothesis_step {n base z s Ts Hs i q D} {P : Nat} {Q : Int → State → Prop} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "motiveBase" = base + P) (room : P + Hs.length ≤ Ts.length)
    (hd : Holds s i (.free q D)) (cl : Closes D) (lt : ok Ts.length D)
    (so : ∀ Is m, Positive R (Current z) Ts.length D Is m → Sound T z m Hs)
    (no : ∀ v, Absent R (Current z) Ts.length D → Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 18 → Q 1 v)
    (yes : ∀ v Is m k ws M, Positive R (Current z) Ts.length D Is m → Target T z m Hs k ws → Ts[P + k]? = some M →
      Opened R base z 0 (Ts ++ [hypothesisType Ts.length (.free q D) Is ws (.free (P + k) M)]) v → Grow s v →
      cost v ≤ cost s + 2 ^ 20 → (Ts ++ [hypothesisType Ts.length (.free q D) Is ws (.free (P + k) M)]).length ≤ 65535 → Q 0 v) :
    Runs program n "push_hypothesis" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push_hypothesis) rfl rfl ?_
    have ot := o.top
    have rg := o.context.range
    simp [f_push_hypothesis, binary]
    intros
    refine F n o (by omega) few hd.free_of.2 cl lt so (fun v ab ov gv cv => ⟨fun e => absurd e (by decide), fun _ => no v ab ov gv cv⟩)
      fun x Is m k ox gx cx fx po be mt hm cm lm => ⟨fun _ => ?_, fun e => absurd rfl e⟩
    obtain ⟨ws, tg⟩ := be.target sh (so Is m po)
    obtain ⟨p, wh, _⟩ := tg.whole
    have xt := ox.top
    have pl := tg.place
    simp only [List.length_append] at xt fx
    have lp : P + k < Ts.length := by omega
    rw [wrap_small (by omega) (by omega), show x.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine apply_locals ox (gx.holds hd) ot fun v ov cv hv => ?_
    have hM : Holds v (v.array "stack" (base + (P + k : Nat))) (.free (P + k) Ts[P + k]) := by
      have := ov.context.entry (P + k) (by simp; omega)
      rwa [List.getElem_append_left lp, Nat.zero_add] at this
    have nm : v.array "familyName" k = Hs[k].1 := by rw [ov.went.arrays _ (by decide)]; exact hh.name k pl
    rw [mt, ov.went.scalars "motiveBase" (by decide), mb, wrap_small (n := base + P + k) (by omega) (by omega), nm,
      ov.went.arrays "inductiveIndices" (by decide), tg.count, show base + (P : Int) + k = base + (P + k : Nat) by omega]
    intros
    refine apply_indices_step ov.went.inv hM (m := p) (us := ws) (by rw [wh]; exact cv.1.grow.holds hm) tg.few fun u cu hu => ?_
    have ou := ov.later cu.1 (Int.le_refl _) cu.2
    refine cell_step ou.went.inv (.app hu (cu.1.grow.holds hv)) fun y cy hy => ?_
    have oy := ou.later cy.1 (Int.le_refl _) cy.2
    have yt := oy.top
    have a1 := cv.1.cost
    have a2 := cu.1.cost
    have a3 := cy.1.cost
    simp only [List.length_append] at yt
    rw [wrap_small (by omega) (by omega), show y.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine close_step oy (.inr rfl) hy ot (by omega) zn fun w ow gw cw hw => ?_
    have back := ow.restore ot
    have wr := (soft_near ow.went.inv.core ow.went.inv.tables (near_top w (s.scalar "stackTop"))).grow
    have cr : cost { w with scalar := set w.scalar "stackTop" (s.scalar "stackTop") } = cost w := by simp [cost]
    refine push_local_step back (by rw [back.went.scalars _ (by decide), pb]) (wr.holds hw) fun l ol gl cl' fl => ?_
    exact yes l Is m k ws _ po tg (List.getElem?_eq_getElem lp) ol
      (((((gx.trans cv.1.grow).trans cu.1.grow).trans cy.1.grow).trans gw).trans (wr.trans gl)) (by rw [cl', cr]; omega) fl

/-- The recursive call for the field `f`: the recursor of the family applied to the shared arguments, the indices, and the field. -/
def recursiveCall (L : Nat) (f : Term) (Is ws shared : List Term) (c : Int) (ls : List Level) : Term :=
  telescope 5 L 0 Is ((Term.app (applied (applied (.const c ls) (locals 0 shared)) ws) (applied f (locals L Is))).abs L Is.length)

/-- The real function `recursive_value`. The first `count` variables of the context are the shared arguments. -/
theorem recursive_value_step {n base z s Ts Hs i q D lv ls} {count : Nat} {Q : Int → State → Prop} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (room : count ≤ Ts.length) (hl : Lists s lv ls)
    (hd : Holds s i (.free q D)) (cl : Closes D) (lt : ok Ts.length D)
    (so : ∀ Is m, Positive R (Current z) Ts.length D Is m → Sound T z m Hs)
    (no : ∀ v, Absent R (Current z) Ts.length D → Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 18 → Q 1 v)
    (yes : ∀ v Is m k ws, Positive R (Current z) Ts.length D Is m → Target T z m Hs k ws →
      Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 20 →
      Holds v (v.scalar "result") (recursiveCall Ts.length (.free q D) Is ws (Ts.take count) (z.array "recursorName" k) ls) → Q 0 v) :
    Runs program n "recursive_value" [i, lv, count] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_recursive_value) rfl rfl ?_
    have ot := o.top
    have rg := o.context.range
    simp [f_recursive_value, binary]
    intros
    refine F n o (by omega) few hd.free_of.2 cl lt so (fun v ab ov gv cv => ⟨fun e => absurd e (by decide), fun _ => no v ab ov gv cv⟩)
      fun x Is m k ox gx cx fx po be mt hm cm lm => ⟨fun _ => ?_, fun e => absurd rfl e⟩
    obtain ⟨ws, tg⟩ := be.target sh (so Is m po)
    obtain ⟨p, wh, _⟩ := tg.whole
    have xt := ox.top
    have pl := tg.place
    simp only [List.length_append] at xt fx
    rw [wrap_small (by omega) (by omega), show x.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine apply_locals ox (gx.holds hd) ot fun v ov cv hv => ?_
    have g1 := gx.trans cv.1.grow
    rw [mt, ov.went.arrays "recursorName" (by decide)]
    intros
    refine cell_step ov.went.inv (.const (g1.lists hl)) fun e ce he' => ?_
    have oe := ov.later ce.1 (Int.le_refl _) ce.2
    have et := oe.top
    simp only [List.length_append] at et
    rw [oe.went.scalars "parameterBase" (by decide), pb,
      show (count : Int) = (((Ts.take count).mapIdx fun k t => Term.free (0 + k) t).length : Nat) by simp; omega]
    refine apply_stack_step oe.went.inv he' (fun j lj => by
        simp only [List.length_mapIdx, List.length_take] at lj
        have := oe.context.entry j (by simp; omega)
        rw [List.getElem_append_left (by omega)] at this
        simpa using this) (by omega) (by simp; omega) fun a ca ha => ?_
    have oa := oe.later ca.1 (Int.le_refl _) ca.2
    have nm : a.array "familyName" k = Hs[k].1 := by rw [oa.went.arrays _ (by decide)]; exact hh.name k pl
    rw [nm, oa.went.arrays "inductiveIndices" (by decide), tg.count]
    intros
    refine apply_indices_step oa.went.inv ha (m := p) (us := ws) (by rw [wh]; exact ca.1.grow.holds (ce.1.grow.holds (cv.1.grow.holds hm))) tg.few fun u cu hu => ?_
    have ou := oa.later cu.1 (Int.le_refl _) cu.2
    refine cell_step ou.went.inv (.app hu (cu.1.grow.holds (ca.1.grow.holds (ce.1.grow.holds hv)))) fun y cy hy => ?_
    have oy := ou.later cy.1 (Int.le_refl _) cy.2
    have yt := oy.top
    have a1 := cv.1.cost
    have a2 := cu.1.cost
    have a3 := cy.1.cost
    have a4 := ce.1.cost
    have a5 := ca.1.cost
    simp only [List.length_append] at yt
    rw [wrap_small (by omega) (by omega), show y.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine close_step oy (.inl rfl) hy ot (by omega) zn fun w ow gw cw hw => ?_
    have back := ow.restore ot
    have wr := (soft_near ow.went.inv.core ow.went.inv.tables (near_top w (s.scalar "stackTop"))).grow
    have cr : cost { w with scalar := set w.scalar "stackTop" (s.scalar "stackTop") } = cost w := by simp [cost]
    exact yes _ Is m k ws po tg back (((((g1.trans ce.1.grow).trans ca.1.grow).trans cu.1.grow).trans cy.1.grow).trans gw |>.trans wr)
      (by rw [cr]; omega) (wr.holds hw)
end Lanoda.Shell
