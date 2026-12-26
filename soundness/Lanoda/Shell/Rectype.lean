import Lanoda.Shell.Recname
/-! `check_recursor_type`: the type of a recursor is the type that the kernel builds. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The type of a recursor. The context `Ts` has the parameters, the motives, and the minor premises. The motive is the variable `p` with
the type `M`. The indices and the major premise come after the context, and the result is the motive applied to them. -/
def recursorType (Ts Is : List Term) (head : Term) (p : Nat) (M : Term) : Term :=
  let all := Ts ++ (Is ++ [majorType Ts.length Is head])
  telescope 6 0 0 all ((applied (.free p M) (locals Ts.length (Is ++ [majorType Ts.length Is head]))).abs 0 all.length)

/-- The numbers in the declaration of the recursor `r` of the family `c`. -/
structure Counts (s : State) (r c minors : Int) : Prop where
  parameters : s.array "recursorParameters" r = s.scalar "parameterCount"
  indices : s.array "recursorIndices" r = s.array "inductiveIndices" c
  motives : s.array "recursorMotives" r = s.scalar "familyCount"
  minors : s.array "recursorMinors" r = minors
  rules : s.array "recursorRuleCount" r = s.array "inductiveConstructorCount" c

/-- The real function `check_recursor_type`. -/
theorem check_recursor_type_step {n base z s Ts Hs c ls us ns t rn rt M} {fam count p : Nat} {minors : Int} {Q : Int → State → Prop}
    (K : Limits R ok) (E : Families R) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base)
    (paid : cost s + 2 ^ 20 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads s Hs)
    (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535) (en : Entry s "constantType" c ns t)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok Ts.length m0)
    (mb : s.scalar "motiveBase" + fam = base + p) (hm : Ts[p]? = some M)
    (er : Entry s "constantType" (s.array "recursorName" fam) rn rt) (k8 : s.array "constantKind" (s.array "recursorName" fam) = 8)
    (rc : Closes rt) (rr : T.ready 1 rt)
    (pair : ∀ a m0 Is m l, Is.length = count → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
      T.typed 1 rt (.sort l) → Closes (recursorType Ts Is (applied (.const c ls) us) p M) ∧
        T.both (recursorType Ts Is (applied (.const c ls) us) p M) rt)
    (h : ∀ v a m0 Is m l, Is.length = count → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
      Opened R base z 0 Ts v → Grow s v → cost v ≤ cost s + 2 ^ 18 → Counts s (s.array "recursorName" fam) c minors → T.typed 1 rt (.sort l) →
      recursorType Ts Is (applied (.const c ls) us) p M = rt ∨ T.same (recursorType Ts Is (applied (.const c ls) us) p M) rt →
      FamilyOf v (s.array "recursorName" fam) c → Q 0 v) :
    Runs program n "check_recursor_type" [fam, minors] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_recursor_type) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    obtain ⟨lp, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    have e1 := hh.name fam lk
    rw [ek] at e1
    simp only at e1
    have ot := o.top
    have rg := o.context.range
    have mb' : z.scalar "motiveBase" + fam = base + p := by rw [← o.went.scalars _ (by decide)]; exact mb
    simp [f_check_recursor_type, binary, truth, e1]
    intros
    rename_i c1 _ _ _ _ c2 _ _ c3 _ _ c4 _ _ c5
    have cs : Counts s (s.array "recursorName" fam) c minors := ⟨c1, c2, c3, c4, c5⟩
    refine open_indices_step (fam := fam) (count := count) K hf o dz pb (by omega) zn few hh hk pc fu ic small en ready
      fun u a m0 Is m li ou gu cu fw lk' st un _ _ _ => ?_
    have ut := ou.top
    simp only [List.length_append] at ut fw
    have hd : Holds u (u.array "familyHead" fam) (applied (.const c ls) us) := by
      rw [ou.went.arrays _ (by decide), ← o.went.arrays "familyHead" (by decide)]
      have := gu.holds (hh.head fam lk)
      rwa [ek] at this
    intros
    rw [wrap_small (n := u.scalar "stackTop" - s.scalar "stackTop") (by omega) (by omega), show u.scalar "stackTop" - s.scalar "stackTop" = Is.length by omega]
    refine apply_locals ou hd ot fun v ov cv hv => ?_
    refine push_local_step ov (by rw [ov.went.scalars _ (by decide), pb]) hv fun x ox gx cx fx => ?_
    rw [List.append_assoc] at ox
    have xt := ox.top
    simp only [List.length_append, List.length_singleton] at xt fx
    have hM : Holds x (x.array "stack" (base + p)) (.free p Ts[p]) := by
      have := ox.context.entry p (by simp; omega)
      rwa [List.getElem_append_left lp, Nat.zero_add] at this
    rw [ox.went.scalars "motiveBase" (by decide), wrap_small (n := z.scalar "motiveBase" + fam) (by omega) (by omega), mb']
    intros
    rw [wrap_small (n := x.scalar "stackTop" - s.scalar "stackTop") (by omega) (by omega),
      show x.scalar "stackTop" - s.scalar "stackTop" = (Is ++ [applied (applied (.const c ls) us) (locals Ts.length Is)]).length by simp; omega]
    refine apply_locals ox hM ot fun y oy cy hy => ?_
    have yt := oy.top
    simp only [List.length_append, List.length_singleton] at yt
    have vc := cv.1.cost
    have yc := cy.1.cost
    rw [oy.went.scalars "parameterBase" (by decide), pb, wrap_small (n := y.scalar "stackTop" - base) (by omega) (by omega),
      show y.scalar "stackTop" - base = (Ts ++ (Is ++ [applied (applied (.const c ls) us) (locals Ts.length Is)])).length by simp; omega]
    refine close_step (Ps := []) (by simpa using oy) (.inr rfl) hy (by simp) (by simp; omega) zn fun q oq gq cq hq => ?_
    have oq' : Opened R base z 0 (Ts ++ (Is ++ [applied (applied (.const c ls) us) (locals Ts.length Is)])) q := by simpa using oq
    have hq' : Holds q (q.scalar "result") (recursorType Ts Is (applied (.const c ls) us) p Ts[p]) := hq
    have back := oq'.restore ot
    have wr := (soft_near oq'.went.inv.core oq'.went.inv.tables (near_top q (s.scalar "stackTop"))).grow
    have g1 : Grow s { q with scalar := set q.scalar "stackTop" (s.scalar "stackTop") } :=
      (((((gu.trans cv.1.grow).trans gx).trans cy.1.grow).trans gq)).trans wr
    have same : ∀ {w}, Opened R base z 0 Ts w → ∀ a ∈ fixedNames, w.array a = s.array a := fun ow a m =>
      (ow.went.arrays a m).trans (o.went.arrays a m).symm
    have e2 : q.array "constantType" = s.array "constantType" := same back "constantType" (by decide)
    intros
    rw [e2]
    refine hs n back.went.inv (dz.went back.went) (g1.holds er.holds) rc rr fun w l ww tw _ ty => ?_
    have ow := back.later ww (Int.le_refl _) tw
    have g2 := g1.trans ww.grow
    obtain ⟨cb, bo⟩ := pair a m0 Is m l li lk' st un ty
    rw [show w.array "constantType" = s.array "constantType" from same ow _ (by decide)]
    have ec : cost { q with scalar := set q.scalar "stackTop" (s.scalar "stackTop") } = cost q := by simp [cost]
    simp only [List.length_append, List.length_singleton] at cq
    have c1 := ww.cost
    rw [ec] at c1
    have last : ∀ {x}, Opened R base z 0 Ts x → Grow s x → cost x ≤ cost w →
        recursorType Ts Is (applied (.const c ls) us) p Ts[p] = rt ∨ T.same (recursorType Ts Is (applied (.const c ls) us) p Ts[p]) rt →
        Runs program n "family_of_recursor" [s.array "recursorName" fam] x fun _ s' => s'.scalar "result" = c → Q 0 s' := fun {x} ox gx cx' eq => by
      refine family_of_recursor_entry E ox.went.inv (er.grow gx (same ox _ (by decide)) (same ox _ (by decide)))
        (by rw [same ox "constantKind" (by decide)]; exact k8) fun j fo wj fam' ej => ?_
      have oj := ox.later (wj (x.scalar "stackTop")) (Int.le_refl _) (fo.scalars _ (by decide))
      rw [ej] at fam'
      exact h j a m0 Is m l li lk' st un oj (gx.trans (wj 0).grow) (by have := (wj 0).cost; omega) cs ty eq (fam'.went (wj 0))
    intros
    refine ⟨fun _ => ?_, fun e => ?_⟩
    · intros
      refine he n ow.went.inv (dz.went ow.went) (ww.grow.holds (wr.holds hq')) (g2.holds er.holds) cb rc bo fun r0 j wj tj eq q0 => ?_
      exact last (ow.later wj (Int.le_refl _) tj) (g2.trans wj.grow) wj.cost (.inr (eq q0))
    · refine last ow g2 (Int.le_refl _) (.inl ?_)
      have a1 := ww.grow.holds (wr.holds hq')
      rw [e] at a1
      exact a1.unique (g2.holds er.holds)
end Lanoda.Shell
