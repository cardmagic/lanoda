import Lanoda.Shell.Feeding
/-! The facts about a rule hold in the empty context, for the declared universe parameters. They carry over to all contexts and all levels. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {g : Nat → Level}

theorem slots_inst (g) : ∀ n, (slots n).map (Expr.inst g) = slots n
  | 0 => rfl
  | n + 1 => by simp only [slots, List.map_cons, Expr.inst, slots_inst g n]

theorem pis_inst (g) : ∀ (As : List Expr) (T), (pis As T).inst g = pis (As.map (Expr.inst g)) (T.inst g)
  | [], _ => rfl
  | _ :: As, T => by simp only [pis, List.map_cons, Expr.inst, pis_inst g As]

theorem funs_inst (g) : ∀ (As : List Expr) (T), (funs As T).inst g = funs (As.map (Expr.inst g)) (T.inst g)
  | [], _ => rfl
  | _ :: As, T => by simp only [funs, List.map_cons, Expr.inst, funs_inst g As]

/-- Each open variable of the term is less than `k`. -/
def Low : Nat → Expr → Prop
  | k, .bvar i => i < k
  | _, .sort _ => True
  | _, .const _ _ => True
  | k, .app f a => Low k f ∧ Low k a
  | k, .lam d b => Low k d ∧ Low (k + 1) b
  | k, .pi d b => Low k d ∧ Low (k + 1) b
  | k, .letE t b v => Low k t ∧ Low (k + 1) b ∧ Low k v
  | k, .proj _ _ e => Low k e

theorem Low.lift : ∀ {e : Expr} {k j n}, Low k e → k ≤ j → e.lift n j = e
  | .bvar i, k, j, n, h, q => by simp only [Low] at h; simp only [Expr.lift]; rw [ite_eq_left (by omega)]
  | .sort _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, _, _, _, h, q => by simp only [Expr.lift, h.1.lift q, h.2.lift q]
  | .lam f a, _, _, _, h, q => by simp only [Expr.lift, h.1.lift q, h.2.lift (Nat.succ_le_succ q)]
  | .pi f a, _, _, _, h, q => by simp only [Expr.lift, h.1.lift q, h.2.lift (Nat.succ_le_succ q)]
  | .letE t b v, _, _, _, h, q => by simp only [Expr.lift, h.1.lift q, h.2.1.lift (Nat.succ_le_succ q), h.2.2.lift q]
  | .proj _ _ e, _, _, _, h, q => by
    have : Low _ e := h
    simp only [Expr.lift, this.lift q]

theorem Low.of_subst {a : Expr} : ∀ {e : Expr} {k j}, j ≤ k → Low k (e.subst a j) → Low (k + 1) e
  | .bvar i, k, j, q, h => by
    simp only [Expr.subst] at h
    simp only [Low]
    split at h
    · simp only [Low] at h; omega
    · split at h
      · omega
      · simp only [Low] at h; omega
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .app _ _, _, _, q, h => ⟨Low.of_subst q h.1, Low.of_subst q h.2⟩
  | .lam _ _, _, _, q, h => ⟨Low.of_subst q h.1, Low.of_subst (Nat.succ_le_succ q) h.2⟩
  | .pi _ _, _, _, q, h => ⟨Low.of_subst q h.1, Low.of_subst (Nat.succ_le_succ q) h.2⟩
  | .letE _ _ _, _, _, q, h => ⟨Low.of_subst q h.1, Low.of_subst (Nat.succ_le_succ q) h.2.1, Low.of_subst q h.2.2⟩
  | .proj _ _ e, _, _, q, h => Low.of_subst (e := e) q h

theorem Judge.low {G J} (j : Judge W us G J) : ∀ {e A}, J = typed e A → Low G.length e := by
  induction j with
  | conv _ _ x _ => intro e A q; cases q; exact x rfl
  | bvar a => intro e A q; cases q; exact (List.getElem?_eq_some_iff.1 a).1
  | sort a => intro e A q; cases q; trivial
  | const _ _ c => intro e A q; cases q; trivial
  | app _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | lam _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | pi _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | letE _ _ _ x y z => intro e A q; cases q; exact ⟨x rfl, Low.of_subst (Nat.zero_le _) (z rfl), y rfl⟩
  | proj _ _ _ _ _ _ _ x => intro e A q; cases q; have r := x rfl; exact r
  | _ => intro e A q; cases q

theorem closed_shut {e A} (h : Judge W us [] (typed e A)) : Shut e := fun _ _ => (Judge.low h rfl).lift (Nat.zero_le _)

theorem closed_type (sw : Sealed W) (lw : Lawful W us) (sd : Lanoda.Full.Sound W us []) {e A} (h : Judge W us [] (typed e A)) : Shut A :=
  let ⟨_, k⟩ := h.regular sw lw sd
  closed_shut k

/-- Terms without open variables keep their judgment in each context. -/
theorem typed_wide (sw : Sealed W) (tm : Tame W) (k : ∀ p ∈ us, (g p).Scoped vs) (G) {e A} (ce : Shut e) (cA : Shut A)
    (h : Judge W us [] (typed e A)) : Judge W vs G (typed (e.inst g) (A.inst g)) := by
  have a := (Judge.inst tm k h).weaken (D := G) sw .zero
  simp only [Form.inst, Form.lift, ce.inst g _ _, cA.inst g _ _, List.map_nil, List.append_nil] at a
  exact a

theorem same_wide (sw : Sealed W) (tm : Tame W) (k : ∀ p ∈ us, (g p).Scoped vs) (G) {e f A} (ce : Shut e) (cf : Shut f) (cA : Shut A)
    (h : Judge W us [] (same e f A)) : Judge W vs G (same (e.inst g) (f.inst g) (A.inst g)) := by
  have a := (Judge.inst tm k h).weaken (D := G) sw .zero
  simp only [Form.inst, Form.lift, ce.inst g _ _, cf.inst g _ _, cA.inst g _ _, List.map_nil, List.append_nil] at a
  exact a

theorem slots_take (g n m) : ((slots n).take m).map (Expr.inst g) = (slots n).take m := by rw [List.map_take, slots_inst]
theorem slots_drop (g n m) : ((slots n).drop m).map (Expr.inst g) = (slots n).drop m := by rw [List.map_drop, slots_inst]

/-- The closed facts give the facts for each context, for the levels of the recursor in `g`, and for other levels of the constructor in `h`. -/
theorem Grounded.reducible (sw : Sealed W) (tm : Tame W) (lw : Lawful W us) (sd : Lanoda.Full.Sound W us []) {h : Nat → Level}
    (a : ∀ p ∈ us, (g p).Scoped vs) (b : ∀ p ∈ us, (h p).Scoped vs) (G) {q k c np lq lk As Is Cs ws left}
    (f : Grounded W us q k c np lq lk As Is Cs ws left) :
    Reducible W vs G q k c np (lq.map (Level.inst g)) (lk.map (Level.inst g)) (lk.map (Level.inst h)) (As.map (Expr.inst g)) (Is.map (Expr.inst g))
      (Cs.map (Expr.inst g)) (ws.map (Expr.inst g)) (left.inst g) where
  few := by rw [List.length_map]; exact f.few
  inert := f.inert
  recursor := by
    obtain ⟨E, r⟩ := f.recursor
    have := typed_wide sw tm a G (closed_shut r) (closed_type sw lw sd r) r
    refine ⟨E.inst g, ?_⟩
    simpa only [pis_inst, List.map_append, List.map_cons, List.map_nil, inst_apps, Expr.inst, slots_take, slots_drop, List.length_map] using this
  maker := by
    obtain ⟨E, r⟩ := f.maker
    have := typed_wide sw tm a G (closed_shut r) (closed_type sw lw sd r) r
    refine ⟨E.inst g, ?_⟩
    simpa only [pis_inst, funs_inst, List.map_append, inst_apps, Expr.inst, slots_take, slots_drop, List.length_map] using this
  major := by
    have r := f.major
    have := typed_wide sw tm a G (closed_shut r) (closed_type sw lw sd r) r
    simpa only [pis_inst, funs_inst, List.map_append, inst_apps, Expr.inst, slots_take, slots_drop, List.length_map] using this
  general := by
    obtain ⟨Ps, Cs', ws', e1, e2, r⟩ := f.general
    have := typed_wide sw tm b G (closed_shut r) (closed_type sw lw sd r) r
    refine ⟨Ps.map (Expr.inst h), Cs'.map (Expr.inst h), ws'.map (Expr.inst h), by simp [e1], by simp [e2], ?_⟩
    simpa only [pis_inst, List.map_append, inst_apps, Expr.inst, slots_take, slots_drop, List.length_map] using this
  indices := by simp [f.indices]
  shape := by
    rw [f.shape]
    simp only [funs_inst, List.map_append, List.map_cons, List.map_nil, inst_apps, Expr.inst, slots_take, slots_drop, List.length_map]

/-- A recursor with a constructor is equal to its reduct, in each context and for all levels. -/
theorem Grounded.reduce (sep : Separate W vs) (sw : Sealed W) (tm : Tame W) (lu : Lawful W us) (sd0 : Lanoda.Full.Sound W us []) (lw : Lawful W vs)
    (inj : Injective W vs) (uniq : Unique W vs) {h : Nat → Level} (a : ∀ p ∈ us, (g p).Scoped vs) (b : ∀ p ∈ us, (h p).Scoped vs)
    {G q k c np lq lk As Is Cs ws left right} (f : Grounded W us q k c np lq lk As Is Cs ws left)
    (rule : ∃ T, Judge W us [] (same left right T)) (sd : Lanoda.Full.Sound W vs G)
    {ks is ps fs : List Expr} {C} (l1 : ks.length = As.length) (l2 : is.length = Is.length) (l4 : fs.length = Cs.length)
    (t : Judge W vs G (typed (apps (.const q (lq.map (Level.inst g))) (ks ++ is ++ [apps (.const k (lk.map (Level.inst h))) (ps ++ fs)])) C)) :
    Judge W vs G (same (apps (.const q (lq.map (Level.inst g))) (ks ++ is ++ [apps (.const k (lk.map (Level.inst h))) (ps ++ fs)]))
      (apps (right.inst g) (ks ++ fs)) C) :=
  (f.reducible sw tm lu sd0 a b G).reduce sep sw lw inj uniq (by
    obtain ⟨T, r⟩ := rule
    have x := r.regular sw lu sd0
    exact ⟨T.inst g, same_wide sw tm a G (closed_shut x.1) (closed_shut x.2.1) (closed_type sw lu sd0 x.1) r⟩) sd (by simpa using l1) (by simpa using l2) (by simpa using l4) t
end Lanoda.Shell
