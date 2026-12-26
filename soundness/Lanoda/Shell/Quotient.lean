import Lanoda.Shell.Recursor
/-! `reduce_quotient`: `Quot.lift` and `Quot.ind` that get an application of `Quot.mk`. -/
namespace Lanoda.Shell
open Kernel

/-- `c` is `Quot.lift` or `Quot.ind`, and `count` arguments come before the major premise. -/
def Eliminates (s : State) (c : Int) (count : Nat) : Prop := s.array "constantKind" c = 5 ∧
  (s.array "nameKnown" c = 32 ∧ count = 5 ∨ s.array "nameKnown" c = 33 ∧ count = 4)

/-- The relation has the rules for quotients. The argument `g` is the fourth one, and `a` is the
argument of `Quot.mk` that is not a parameter. -/
def Quotients (R : Setting) : Prop := ∀ {s c k count}, R.good s → Eliminates s c count →
  s.array "knownName" 31 = k → s.array "constantKind" k = 5 →
  ∀ ls ms (ks : List Term) a r t g, ks.length = count → ks[count - 4]? = some g →
    R (applied (.const c ls) (applied (.const k ms) [a, r, t] :: ks)) (applied g [a])

/-- The real function `reduce_quotient`, when `reduce_full` is correct. -/
theorem reduce_quotient_step {R : Setting} (rr : Reduces R.rel)
    (arg : ∀ {h x y} (zs ys : List Term), R x y → R (applied h (zs ++ x :: ys)) (applied h (zs ++ y :: ys)))
    (E : Quotients R) {n} (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) : QuotientSpec R n := by
  intro s c ls base vs Q w df k5 pu cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_reduce_quotient) rfl rfl ?_
    have num := w.numbers
    have n4 := num.stack
    have pt := pu.top
    have b0 := pu.range.1
    have self := Went.refl (base := s.scalar "stackTop") w
    have stop : ∀ {u}, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
        ∀ r, r ≠ 0 → Q r u := fun {u} wu tu r q =>
      h r u vs (⟨wu.inv, wu.grow, fun j hj => wu.low j (by omega), wu.arrays, wu.scalars, wu.cost⟩)
        (pu.went (by rw [← pt]; exact wu) tu) (by omega) (fun _ => rfl) fun e => absurd e q
    have near : ∀ {u} (j : Int), Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
        Went R (s.scalar "stackTop") s { u with scalar := set u.scalar "result" j } := fun {u} j wu tu => by
      have nu := wu.inv.numbers
      exact wu.paid (soft_near wu.inv.core wu.inv.tables (near_result u j))
        ⟨by simpa using nu.fuel, by simpa using nu.epoch, by simpa [cost] using nu.cost, by simpa using nu.stack⟩
        (fun _ _ => rfl) (by simpa [cost] using wu.cost)
    have main : ∀ (count : Nat) (f : Frame), Eliminates s c count → f "base" = base → f "position" = count →
        Wp program n (dropParts 4 f_reduce_quotient.body) f s fun r _ u => Ends Q r u := by
      intro count f el fb fp
      have cb : count = 5 ∨ count = 4 := el.2.elim (fun h => .inl h.2) fun h => .inr h.2
      simp [f_reduce_quotient, dropParts, binary, truth, fb, fp]
      refine ⟨fun lt => ?_, fun _ => stop self rfl _ (by decide)⟩
      rw [wrap_small (by omega) (by omega)] at lt
      have e1 : wrap (wrap (s.scalar "stackTop" - 1) - (count : Int)) = s.scalar "stackTop" - 1 - count := by
        rw [show wrap (s.scalar "stackTop" - 1) = s.scalar "stackTop" - 1 from wrap_small (by omega) (by omega)]
        exact wrap_small (by omega) (by omega)
      rw [e1]
      obtain ⟨zs, x, ks, rfl, lk⟩ : ∃ zs x ks, vs = zs ++ x :: ks ∧ ks.length = count := by
        refine ⟨vs.take (vs.length - 1 - count), vs[vs.length - 1 - count]'(by omega), vs.drop (vs.length - count), ?_, ?_⟩
        · conv => lhs; rw [← List.take_append_drop (vs.length - 1 - count) vs]
          rw [List.drop_eq_getElem_cons (by omega), show vs.length - 1 - count + 1 = vs.length - count by omega]
        · simp; omega
      have lz : s.scalar "stackTop" = base + (zs.length + (ks.length + 1)) := by simpa using pt
      obtain ⟨cc, cv⟩ := closes_applied.1 cl
      have hx0 : Holds s (s.array "stack" (s.scalar "stackTop" - 1 - count)) x := by
        have := pu.value zs.length (by simp)
        rw [show s.scalar "stackTop" - 1 - (count : Int) = base + zs.length by omega]
        simpa using this
      intros
      refine hf n (by omega) w df hx0 (cv x (by simp)) ((R.ableApplied ab).2 x (by simp)) fun u M wu tu hM rM cM => ?_
      refine argument_count_spec hM (hM.height wu.inv.core wu.inv.tables) fun m' as nm em => ?_
      have w1 := near as.length wu tu
      refine ⟨fun l3 => ?_, fun _ => stop w1 (by simpa using tu) _ (by decide)⟩
      have hM1 := w1.grow
      have g1 : Grow u { u with scalar := set u.scalar "result" as.length } :=
        (near_result u _).grow wu.inv.core.levels
      refine head_of_spec w1.inv.core (g1.holds hM) fun j m bs hj nj ej => ?_
      simp only [set_set] at hj ⊢
      have w2 := near j wu tu
      have t2 : (set u.scalar "result" j) "stackTop" = s.scalar "stackTop" := by simpa using tu
      have g2 : Grow u { u with scalar := set u.scalar "result" j } := (near_result u _).grow wu.inv.core.levels
      intros
      refine ⟨fun _ => stop w2 t2 _ (by decide), fun q3 => ?_⟩
      obtain ⟨ms, rfl, _⟩ := hj.const_of (by simpa [tagOf] using q3)
      obtain ⟨rfl, rfl⟩ := applied_inj nm rfl (em.trans ej.symm)
      subst em
      intros
      refine ⟨fun _ => stop w2 t2 _ (by decide), fun qk => ?_⟩
      intros
      refine ⟨fun k7 => ?_, fun _ => stop w2 t2 _ (by decide)⟩
      rw [t2]
      have e4 : wrap (s.scalar "stackTop" - 4) = s.scalar "stackTop" - 4 := wrap_small (by omega) (by omega)
      have e5 : wrap (s.scalar "stackTop" - wrap ((count : Int) + 1)) = base + zs.length := by
        rw [show wrap ((count : Int) + 1) = count + 1 from wrap_small (by omega) (by omega),
          wrap_small (by omega) (by omega)]
        omega
      rw [e4, e5, show wrap (base + (zs.length : Int) + 1) = base + zs.length + 1 from
        wrap_small (by omega) (by omega)]
      intros
      have l3 : as.length = 3 := by simp at l3; omega
      obtain ⟨a, r, t, rfl⟩ : ∃ a r t, as = [a, r, t] := by
        match as, l3 with
        | [a, r, t], _ => exact ⟨a, r, t, rfl⟩
      have ha : Holds u (u.array "nodeRight" (u.scalar "result")) a := by cases hM; assumption
      have pv := pu.went (by rw [← pt]; exact wu) tu
      have lg : count - 4 < ks.length := by omega
      have hg : Holds u (u.array "stack" (s.scalar "stackTop" - 4)) ks[count - 4] := by
        have := pv.value (zs.length + 1 + (count - 4)) (by simp; omega)
        rw [show base + ((zs.length + 1 + (count - 4) : Nat) : Int) = s.scalar "stackTop" - 4 by omega] at this
        simpa [List.getElem_append_right, Nat.add_assoc, Nat.add_comm 1] using this
      have cg : Closes ks[count - 4] := cv _ (by simp)
      have ca : Closes a := (closes_applied.1 cM).2 a (by simp)
      have rel := rr.trans (arg (h := .const c ls) zs ks rM) (by
        rw [applied_append]
        exact rr.applied zs (E wu.inv.good (k := u.array "nodeLeft" j) (c := c) (count := count)
          (by
            refine ⟨by rw [wu.arrays _ (by decide)]; exact el.1, ?_⟩
            rw [wu.arrays _ (by decide)]; exact el.2)
          (by simpa using qk.symm) (by simpa using k7) ls ms ks a r t _ lk
          (List.getElem?_eq_getElem lg)))
      have slots : Slots u (setAt (u.array "stack") (base + zs.length) (u.array "nodeRight" (u.scalar "result")))
          base (zs ++ [a]) := Slots.store (Slots.left fun i q => pv.value i q) ha
      have nv : Near u ⟨set (set u.scalar "result" (u.array "stack" (s.scalar "stackTop" - 4))) "stackTop"
          (base + zs.length + 1), set u.array "stack" (setAt (u.array "stack") (base + zs.length)
          (u.array "nodeRight" (u.scalar "result")))⟩ := ⟨fun x q => by simp [q], fun x p q => by simp [p, q]⟩
      have gv := nv.grow wu.inv.core.levels
      have nu := wu.inv.numbers
      have wb : Went R base s u := ⟨wu.inv, wu.grow, fun j hj => wu.low j (by omega), wu.arrays, wu.scalars, wu.cost⟩
      refine h 0 _ (zs ++ [a]) (wb.paid (soft_near wu.inv.core wu.inv.tables nv)
        ⟨by simpa using nu.fuel, by simpa using nu.epoch, by simpa [cost] using nu.cost, by simp; omega⟩
        (fun j hj => by simp only [set_same, setAt]; rw [ite_eq_right (by omega)]) (by simpa [cost] using wu.cost))
        ⟨by simp; omega, fun i q => gv.holds (by simpa using slots i q), by omega, by simp; omega⟩
        (by simp; omega) (fun q => absurd rfl q) fun _ => ⟨ks[count - 4], gv.holds (by simpa using hg), ?_, ?_⟩
      · rw [applied_append zs [a]]; exact rel
      · refine closes_applied.2 ⟨cg, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact cv y (by simp [hy])
        · obtain rfl : y = a := by simpa using hy
          exact ca
    suffices w : Wp program n (dropParts 0 f_reduce_quotient.body) (set (set (fun _ => 0) "base" base) "name" c) s
        fun r _ u => Ends Q r u by
      refine w.mono fun r f u e => ?_
      cases r <;> exact e
    rw [show dropParts 0 f_reduce_quotient.body = .seq (firstPart (dropParts 0 f_reduce_quotient.body))
      (.seq (firstPart (dropParts 1 f_reduce_quotient.body)) (.seq (firstPart (dropParts 2 f_reduce_quotient.body))
      (.seq (firstPart (dropParts 3 f_reduce_quotient.body)) (dropParts 4 f_reduce_quotient.body)))) from rfl]
    generalize dropParts 4 f_reduce_quotient.body = rest at main ⊢
    simp [f_reduce_quotient, firstPart, dropParts, binary, truth]
    intros
    refine ⟨fun k => main 5 _ ⟨k5, .inl ⟨k, rfl⟩⟩ (by simp) (by simp), fun _ =>
      ⟨fun k => main 4 _ ⟨k5, .inr ⟨k, rfl⟩⟩ (by simp) (by simp), fun _ => stop self rfl _ (by decide)⟩⟩

end Lanoda.Shell
