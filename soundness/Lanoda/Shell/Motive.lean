import Lanoda.Shell.Eliminate
/-! The motives of the recursors, and the functions that open the indices of a family. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- A write to the top of the stack that also moves the top. -/
theorem Went.restack {base z s} (w : Went R base z s) {b : Int} (st : Int → Int) (lo : 0 ≤ b ∧ b ≤ 2 ^ 28)
    (low : ∀ j < base, st j = s.array "stack" j) :
    Went R base z { scalar := set s.scalar "stackTop" b, array := set s.array "stack" st } := by
  have ny := w.inv.numbers
  have ne : Near s { scalar := set s.scalar "stackTop" b, array := set s.array "stack" st } :=
    ⟨fun _ m => set_other _ m, fun _ m _ => set_other _ m⟩
  have ec : Shell.cost { scalar := set s.scalar "stackTop" b, array := set s.array "stack" st } = Shell.cost s := by simp [Shell.cost]
  exact w.paid (soft_near w.inv.core w.inv.tables ne) ⟨by simpa using ny.fuel, by simpa using ny.epoch, by rw [ec]; exact ny.cost, by simpa using lo⟩
    (fun j h => by simp [low j h]) (by rw [ec]; exact w.cost)

/-- The real function `apply_indices`. It applies a term to the last arguments of an application. -/
theorem apply_indices_step {n s i j t m} {us : List Term} {Q : Int → State → Prop} (w : Inv R s) (ht : Holds s i t)
    (hd : Holds s j (applied m us)) (few : us.length ≤ 65535)
    (h : ∀ u, Calmly R s u → Holds u (u.scalar "result") (applied t us) → Q 0 u) :
    Runs program n "apply_indices" [i, j, us.length] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have n4 := w.numbers.stack
    refine runs_succ (k := f_apply_indices) rfl rfl ?_
    simp [f_apply_indices]
    have c0 := (Calmly.refl w).result i
    refine Wp.mono (wp_loop (fun f v => f "base" = s.scalar "stackTop" ∧ ∃ k : Nat, k ≤ us.length ∧ f "count" = (us.length - k : Nat) ∧
        Went R (s.scalar "stackTop") s v ∧ v.scalar "stackTop" = s.scalar "stackTop" + k ∧ Holds v (v.scalar "result") t ∧
        Holds v (f "application") (applied m (us.drop k)) ∧
        ∀ q (h : q < k) (l : q < us.length), Holds v (v.array "stack" (s.scalar "stackTop" + q)) us[q])
      (Q := fun r f v => r = .next ∧ f "base" = s.scalar "stackTop" ∧ Went R (s.scalar "stackTop") s v ∧
        v.scalar "stackTop" = s.scalar "stackTop" + us.length ∧ Holds v (v.scalar "result") t ∧
        ∀ q (l : q < us.length), Holds v (v.array "stack" (s.scalar "stackTop" + q)) us[q])
      ⟨by simp, 0, by omega, by simp, c0.1, by simp, by simpa using c0.1.grow.holds ht, by simpa using c0.1.grow.holds hd,
        fun q h => absurd h (by omega)⟩ ?_) ?_
    · rintro p f v _ ⟨fb, k, le, fc, wv, tv, hv, ha, val⟩
      simp [binary, truth, fc]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · obtain rfl : k = us.length := by omega
        exact ⟨fb, wv, tv, hv, fun q l => val q l l⟩
      · have lk : k < us.length := by omega
        rw [List.drop_eq_getElem_cons lk] at ha
        obtain ⟨hl, hr⟩ : Holds v (v.array "nodeLeft" (f "application")) (applied m (us.drop (k + 1))) ∧
            Holds v (v.array "nodeRight" (f "application")) us[k] := by
          cases ha with
          | app _ _ q1 q2 => exact ⟨q1, q2⟩
        intros
        have nv := wv.inv.numbers.stack
        refine push_room nv fun room => ?_
        have wp := (Went.refl (base := s.scalar "stackTop") wv.inv).restack (b := v.scalar "stackTop" + 1)
          (setAt (v.array "stack") (v.scalar "stackTop") (v.array "nodeRight" (f "application"))) (by omega)
          (fun j h => by simp only [setAt]; rw [ite_eq_right (by omega)])
        change Went R _ v (pushed v (v.array "nodeRight" (f "application"))) at wp
        have pt : (pushed v (v.array "nodeRight" (f "application"))).scalar "stackTop" = v.scalar "stackTop" + 1 := by simp [pushed]
        have pr : (pushed v (v.array "nodeRight" (f "application"))).scalar "result" = v.scalar "result" := by simp [pushed]
        have ps : (pushed v (v.array "nodeRight" (f "application"))).array "stack" = setAt (v.array "stack") (v.scalar "stackTop") (v.array "nodeRight" (f "application")) := by simp [pushed]
        intros
        refine ⟨fb, k + 1, by omega, by rw [wrap_small (by omega) (by omega)]; omega, wv.trans wp (Int.le_refl _), by rw [pt]; omega,
          by rw [pr]; exact wp.grow.holds hv, wp.grow.holds hl, fun q lt l => ?_⟩
        rw [ps]
        simp only [setAt]
        by_cases e : q = k
        · subst e; rw [ite_eq_left (by omega)]; exact wp.grow.holds hr
        · rw [ite_eq_right (by omega)]; exact wp.grow.holds (val q (by omega) l)
    · rintro r f v ⟨er, fb, wv, tv, hv, val⟩
      refine ⟨fun _ => ?_, fun q => absurd er q⟩
      refine wp_loop (fun f x => f "base" = s.scalar "stackTop" ∧ ∃ k : Nat, k ≤ us.length ∧ Went R (s.scalar "stackTop") s x ∧
          x.scalar "stackTop" = s.scalar "stackTop" + k ∧ Holds x (x.scalar "result") (applied t (us.drop k)) ∧
          ∀ q (h : q < k) (l : q < us.length), Holds x (x.array "stack" (s.scalar "stackTop" + q)) us[q])
        ⟨fb, us.length, by omega, wv, tv, by simpa [applied] using hv, fun q _ l => val q l⟩ ?_
      rintro p f x _ ⟨fb, k, le, wx, tx, hx, val⟩
      simp [binary, truth, fb, tx]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · obtain rfl : k = 0 := by omega
        exact h x ⟨wx, by simpa using tx⟩ (by simpa using hx)
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [wrap_small (by omega) (by omega), show s.scalar "stackTop" + ((k + 1 : Nat) : Int) - 1 = s.scalar "stackTop" + k by omega]
        have wy := (Went.refl (base := s.scalar "stackTop") wx.inv).restack (b := s.scalar "stackTop" + k) (x.array "stack")
          (by have := wx.inv.numbers.stack; omega) (fun _ _ => rfl)
        have same : set x.array "stack" (x.array "stack") = x.array := by
          funext a; by_cases e : a = "stack"
          · subst e; simp
          · exact set_other _ e
        rw [same] at wy
        intros
        refine cell_step wy.inv (.app (by simpa using wy.grow.holds hx) (wy.grow.holds (val k (by omega) (by omega)))) fun u cu hu => ?_
        have tu := cu.2
        simp at tu
        refine ⟨k, by omega, (wx.trans wy (Int.le_refl _)).trans cu.1 (by simp only [set_same]; omega), tu, ?_, fun q lt l => ?_⟩
        · rw [List.drop_eq_getElem_cons (by omega)]; exact hu
        · rw [cu.1.low _ (by simp; omega)]; exact cu.1.grow.holds (wy.grow.holds (val q (by omega) l))

/-- The loop of `open_indices`. -/
def indicesLoop : Stmt := match dropParts 4 f_open_indices.body with
  | .seq l _ => l
  | _ => .skip

theorem open_indices_loop {n base z s Ts t} {c : Nat} {f : Frame} (K : Limits R ok) (hf : ∀ m, TotalSpec R "reduce_full" [] m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 17 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (small : c ≤ 65535) (fc : f "count" = c) (hd : Holds s (f "type") t) (cl : Closes t) (lt : ok Ts.length t) :
    Wp program n indicesLoop f s fun r g x => r = .next ∧ ∃ Is m, Is.length = c ∧ Opened R base z 0 (Ts ++ Is) x ∧ Grow s x ∧
      cost x ≤ cost s + Is.length ∧ (Ts ++ Is).length ≤ 65535 ∧ Holds x (g "type") m ∧ Closes m ∧ ok (Ts ++ Is).length m ∧
      Unrolls R Ts.length t Is m := by
  simp only [indicesLoop, dropParts, f_open_indices]
  refine wp_loop (fun g x => ∃ Is, Is.length ≤ c ∧ g "count" = (c - Is.length : Nat) ∧ Opened R base z 0 (Ts ++ Is) x ∧ Grow s x ∧
      cost x ≤ cost s + Is.length ∧ (Ts ++ Is).length ≤ 65535 ∧ ∃ m, Holds x (g "type") m ∧ Closes m ∧ ok (Ts ++ Is).length m ∧
      Unrolls R Ts.length t Is m)
    ⟨[], by simp, by simpa using fc, by simpa using o, .refl s, by simp, by simpa using few, t, hd, cl, by simpa using lt, .nil⟩ ?_
  rintro k g x _ ⟨Is, le, gc, ox, gx, cx, fw, m, hx, cm, lm, un⟩
  have ln : (Ts ++ Is).length = Ts.length + Is.length := by simp
  simp only [ln] at fw
  simp [binary, truth, gc]
  refine ⟨fun e => ⟨Is, by omega, ox, gx, cx, by simpa using fw, m, hx, cm, by simpa using lm, un⟩, fun e => ?_⟩
  refine expect_index_step K hf ox.went.inv (dz.went ox.went) hx cm lm (fun v _ => by simp) fun v D b cv hv eq cD lD => fun _ => ?_
  have ov := ox.later cv.1 (Int.le_refl _) cv.2
  have vc := cv.1.cost
  have lv := hv.live
  cases hv with
  | pi _ _ dD db =>
    intros
    refine push_local_step ov (by rw [ov.went.scalars _ (by decide), pb]) dD fun y oy gy cy fy => ?_
    have yn := oy.went.inv.numbers.stack
    simp only [List.length_append, List.length_singleton] at fy
    have yt := oy.top
    simp only [List.length_append, List.length_singleton] at yt
    have rg := oy.context.range
    intros
    rw [wrap_small (by omega) (by omega)]
    refine last_step oy (by omega) zn (by rw [gy.right lv]; exact gy.holds db) fun p op gp cp hp => ?_
    rw [Nat.zero_add] at hp
    refine ⟨Is ++ [D], by simp; omega, by rw [wrap_small (by omega) (by omega)]; simp; omega, by simpa using op,
      ((gx.trans cv.1.grow).trans gy).trans gp, by simp; omega, by simp; omega, b.fill [.free (Ts ++ Is).length D] 0, by simpa using hp, ?_, ?_, ?_⟩
    · simp only [Closes, Term.bound] at cD
      exact Nat.le_zero.1 (fill_bound (by simp [Term.bound]) b 0 (by simp; omega))
    · simpa [Nat.add_assoc] using K.opened lD
    · rw [ln]; exact un.snoc eq

/-- The real function `open_indices`. The stack gets one variable for each index of a family of the table. -/
theorem open_indices_step {n base z s Ts Hs c ls us ns t} {fam count : Nat} {Q : Int → State → Prop} (K : Limits R ok)
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base)
    (paid : cost s + 2 ^ 18 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads s Hs)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535) (en : Entry s "constantType" c ns t)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok Ts.length m0)
    (h : ∀ v a m0 Is m, Is.length = count → Opened R base z 0 (Ts ++ Is) v → Grow s v → cost v ≤ cost s + 2 + Is.length →
      (Ts ++ Is).length ≤ 65535 → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
      Holds v (v.scalar "result") m → Closes m → ok (Ts ++ Is).length m → Q 0 v) :
    Runs program n "open_indices" [fam] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_open_indices) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have e1 := hh.name fam lk
    rw [ek] at e1
    simp only at e1
    simp [f_open_indices, e1]
    intros
    refine family_member_step (fam := fam) o (by omega) zn hh hk pc fu en fun x a m0 ox gx cx lk st hx => ?_
    obtain ⟨cm, lm⟩ := ready a m0 lk st
    have loop := fun (f : Frame) fc hd => open_indices_loop (f := f) (n := n) (c := count) K hf ox dz pb (by omega) zn few small fc hd cm lm
    simp only [indicesLoop, dropParts, f_open_indices] at loop
    refine (loop _ (by simpa using ic) (by simpa using hx)).mono fun r g y ⟨er, Is, m, li, oy, gy, cy, fw, hy, cl, lo, un⟩ =>
      ⟨fun _ => ?_, fun q => absurd er q⟩
    have wr := oy.went.inv.result (base := y.scalar "stackTop") (g "type")
    have cr : cost { y with scalar := set y.scalar "result" (g "type") } = cost y := by simp [cost]
    exact h _ a m0 Is m li (oy.later wr (Int.le_refl _) (by simp)) ((gx.trans gy).trans wr.grow) (by rw [cr]; omega) fw lk st un
      (by simpa using wr.grow.holds hy) cl lo

/-- `bind_telescope` binds the last variables of the stack around a term. Earlier fuel pays for the walks. -/
theorem close_step {n base z s Ps Is i t j} {b : Int} {Q : Int → State → Prop} (o : Opened R base z 0 (Ps ++ Is) s) (hj : j = 5 ∨ j = 6)
    (hd : Holds s i t) (eb : b = base + Ps.length) (paid : cost s + Is.length + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (h : ∀ v, Opened R base z 0 (Ps ++ Is) v → Grow s v → cost v ≤ cost s + Is.length + 1 →
      Holds v (v.scalar "result") (telescope j Ps.length 0 Is (t.abs Ps.length Is.length)) → Q 0 v) :
    Runs program n "bind_telescope" [j, i, b, Is.length] s Q := by
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have rg := o.context.range
  have tp := o.top
  simp only [List.length_append] at rg tp
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  refine bind_telescope_spec (L := Ps.length) o.went.inv.core o.went.inv.tables hj hd ⟨fun q lq => ?_, by omega⟩ o.went.inv.stamps (by omega)
    fun u ku hu => ?_
  · have := o.context.entry (Ps.length + q) (by simp; omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at this
    rwa [show base + ((Ps.length + q : Nat) : Int) = b + q by omega] at this
  · have u1 : u.scalar "stackTop" = s.scalar "stackTop" := ku.outside.scalars _ (by decide)
    have u2 : u.scalar "fuel" = s.scalar "fuel" := ku.outside.scalars _ (by decide)
    have u3 := ku.epoch
    have us : u.array "stack" = s.array "stack" := ku.outside.arrays _ (by decide)
    have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
    exact h u ⟨o.went.paid (soft_kept ku) ⟨by omega, by omega, by omega, by omega⟩ (fun _ _ => by rw [us]) (by omega), o.context.kept ku,
      by rw [u1]; exact o.top⟩ ku.grow (by omega) hu

/-- The type of the major premise: the family applied to its indices. -/
def majorType (L : Nat) (Is : List Term) (head : Term) : Term := applied head (locals L Is)

/-- The type of the motive of a family: a function of the indices and the major premise into a universe. -/
def motiveType (L : Nat) (Is : List Term) (head : Term) (l : Level) : Term :=
  telescope 6 L 0 (Is ++ [majorType L Is head]) (.sort l)

/-- `apply_stack` applies a term to the last variables of the stack. -/
theorem apply_locals {n base z s Ps Is i t} {b : Int} {Q : Int → State → Prop} (o : Opened R base z 0 (Ps ++ Is) s) (hd : Holds s i t)
    (eb : b = base + Ps.length)
    (h : ∀ v, Opened R base z 0 (Ps ++ Is) v → Calmly R s v → Holds v (v.scalar "result") (applied t (locals Ps.length Is)) → Q 0 v) :
    Runs program n "apply_stack" [i, b, Is.length] s Q := by
  have rg := o.context.range
  have tp := o.top
  simp only [List.length_append] at rg tp
  have go := apply_stack_step (n := n) (b := b) (vs := Is.mapIdx fun k t => .free (Ps.length + k) t) (Q := Q) o.went.inv hd (fun q lq => by
      simp only [List.length_mapIdx] at lq
      have := o.context.entry (Ps.length + q) (by simp; omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at this
      rw [show base + ((Ps.length + q : Nat) : Int) = b + q by omega] at this
      simpa using this) (by omega) (by simp; omega) fun u cu hu =>
    h u (o.later cu.1 (Int.le_refl _) cu.2) cu hu
  simpa using go

/-- The real function `push_motive`. -/
theorem push_motive_step {n base z s Ts Hs c ls us ns t l} {fam count : Nat} {Q : Int → State → Prop} (K : Limits R ok)
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base)
    (paid : cost s + 2 ^ 19 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads s Hs)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535) (en : Entry s "constantType" c ns t) (dl : Den s (s.scalar "eliminationLevel") l)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok Ts.length m0)
    (h : ∀ v a m0 Is m, Is.length = count → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
      Opened R base z 0 (Ts ++ [motiveType Ts.length Is (applied (.const c ls) us) l]) v → Grow s v → cost v ≤ cost s + 2 * Is.length + 4 →
      (Ts ++ [motiveType Ts.length Is (applied (.const c ls) us) l]).length ≤ 65535 → Q 0 v) :
    Runs program n "push_motive" [fam] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push_motive) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have ot := o.top
    have rg := o.context.range
    simp [f_push_motive, binary]
    refine open_indices_step (fam := fam) (count := count) K hf o dz pb (by omega) zn few hh hk pc fu ic small en ready
      fun u a m0 Is m li ou gu cu fw lk' st un _ _ _ => ?_
    have ut := ou.top
    simp only [List.length_append] at ut fw
    have hd : Holds u (u.array "familyHead" fam) (applied (.const c ls) us) := by
      rw [ou.went.arrays _ (by decide), ← o.went.arrays "familyHead" (by decide)]
      have := gu.holds (hh.head fam lk)
      rwa [ek] at this
    intros
    rw [wrap_small (by omega) (by omega), show u.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine apply_locals ou hd ot fun v ov cv hv => ?_
    refine push_local_step ov (by rw [ov.went.scalars _ (by decide), pb]) hv fun x ox gx cx fx => ?_
    have xl : Den x (x.scalar "eliminationLevel") l := by
      rw [ox.went.scalars _ (by decide), ← o.went.scalars "eliminationLevel" (by decide)]
      exact ((gu.trans cv.1.grow).trans gx).level _ _ dl
    refine cell_step ox.went.inv (.sort xl) fun y cy hy => ?_
    have oy := ox.later cy.1 (Int.le_refl _) cy.2
    have yt := oy.top
    have vc := cv.1.cost
    have yc := cy.1.cost
    simp only [List.length_append, List.length_singleton] at yt fx
    rw [wrap_small (by omega) (by omega), show y.scalar "stackTop" - s.scalar "stackTop" = (Is ++ [applied (applied (.const c ls) us) (locals Ts.length Is)]).length by simp; omega]
    rw [List.append_assoc] at oy
    refine close_step oy (.inr rfl) hy ot (by simp; omega) zn fun p op gp cp hp => ?_
    have oq := op.restore ot
    simp only [List.length_append, List.length_singleton] at cp
    refine push_local_step oq (by rw [oq.went.scalars _ (by decide), pb]) (D := motiveType Ts.length Is (applied (.const c ls) us) l) ?_
      fun w ow gw cw fw' => h w a m0 Is m li lk' st un ow ?_ ?_ fw'
    · have wr := (soft_near op.went.inv.core op.went.inv.tables (near_top p (s.scalar "stackTop"))).grow
      have := wr.holds hp
      simpa [motiveType, majorType, Term.abs, Term.bind] using this
    · have wr := (soft_near op.went.inv.core op.went.inv.tables (near_top p (s.scalar "stackTop"))).grow
      exact ((((gu.trans cv.1.grow).trans gx).trans cy.1.grow).trans gp).trans (wr.trans gw)
    · have cr : cost { p with scalar := set p.scalar "stackTop" (s.scalar "stackTop") } = cost p := by simp [cost]
      rw [cw, cr]; omega

/-- The real function `open_nested_indices`. The indices and the universe of a nested family do not mention the group. -/
theorem open_nested_indices_step {n base z s Ts Hs c ls us ns t} {fam count : Nat} {Q : Int → State → Prop} (K : Limits R ok)
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base)
    (paid : cost s + 2 ^ 19 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads s Hs)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535) (en : Entry s "constantType" c ns t)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok Ts.length m0)
    (h : ∀ v a m0 Is m, Is.length = count → Opened R base z 0 (Ts ++ Is) v → Grow s v → cost v ≤ cost s + 3 + 2 * Is.length →
      (Ts ++ Is).length ≤ 65535 → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
      Holds v (v.scalar "result") m → Closes m → ok (Ts ++ Is).length m → ¬m.Mentions (Current z) →
      (∀ D ∈ Is, ¬D.Mentions (Current z)) → Q 0 v) :
    Runs program n "open_nested_indices" [fam] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_open_nested_indices) rfl rfl ?_
    have ot := o.top
    simp [f_open_nested_indices, binary, truth]
    refine open_indices_step (fam := fam) (count := count) K hf o dz pb (by omega) zn few hh hk pc fu ic small en ready
      fun u a m0 Is m li ou gu cu fw lk st un hm cm lm => ?_
    refine occurs_keeps ou (by omega) zn hm fun r v ov gv cv tv rv mv => fun r1 => ?_
    refine wp_loop (fun f x => f "type" = v.scalar "result" ∧ Opened R base z 0 (Ts ++ Is) x ∧ Grow v x ∧ ∃ k : Nat, k ≤ Is.length ∧
        f "index" = s.scalar "stackTop" + k ∧ cost x ≤ cost v + k ∧ ∀ q (l : q < Is.length), q < k → ¬Is[q].Mentions (Current z))
      ⟨by simp, ov, .refl v, 0, by omega, by simp, by simp, fun q _ l => absurd l (by omega)⟩ ?_
    rintro p f x _ ⟨ft, ox, gx, k, le, fi, cx, no⟩
    have tx := ox.top
    have rg := ox.context.range
    simp only [List.length_append] at tx rg
    simp [binary, truth, fi, ft]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain rfl : k = Is.length := by omega
      have wr := ox.went.inv.result (base := x.scalar "stackTop") (v.scalar "result")
      have cr : cost { x with scalar := set x.scalar "result" (v.scalar "result") } = cost x := by simp [cost]
      refine h _ a m0 Is m li (ox.later wr (Int.le_refl _) (by simp)) (((gu.trans gv).trans gx).trans wr.grow) (by rw [cr]; omega) fw lk st un
        ?_ cm lm (fun q => r1 (mv.2 q)) fun D mD => ?_
      · have := (gx.trans wr.grow).holds (gv.holds hm)
        rw [← rv] at this
        simpa using this
      · obtain ⟨q, l, rfl⟩ := List.getElem_of_mem mD
        exact no q l l
    · have lk' : k < Is.length := by omega
      have hx := ox.context.entry (Ts.length + k) (by simp; omega)
      rw [show base + ((Ts.length + k : Nat) : Int) = s.scalar "stackTop" + k by omega] at hx
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at hx
      intros
      refine occurs_step ox (by omega) zn hx.free_of.2 fun r2 y oy gy cy ty my => fun r3 => ?_
      refine ⟨oy, gx.trans gy, k + 1, by omega, by rw [wrap_small (by omega) (by omega)]; omega, by omega, fun q l lt => ?_⟩
      by_cases eq : q = k
      · subst eq; exact fun w => r3 (my.2 w)
      · exact no q l (by omega)
end Lanoda.Shell
