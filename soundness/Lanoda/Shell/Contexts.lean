import Lanoda.Shell.Reducing
/-! A judgment in a context of the kernel gives a judgment about closed functions and closed product types. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem slots_drop_front : ∀ m n, (slots (m + n)).drop m = slots n
  | 0, n => by simp
  | m + 1, n => by rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [slots, List.drop_succ_cons, slots_drop_front m n]

theorem slots_lift (n) : ∀ m, (slots m).map (·.lift n 0) = (slots (m + n)).take m
  | 0 => by simp [slots]
  | m + 1 => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [slots, List.map_cons, List.take_succ_cons, slots_lift n m]
    simp [Expr.lift]

theorem slots_snoc : ∀ n, (slots n).map (·.lift 1 0) ++ [Expr.bvar 0] = slots (n + 1)
  | 0 => rfl
  | n + 1 => by
    have := slots_snoc n
    simp only [slots, List.map_cons, List.cons_append] at this ⊢
    rw [this]
    simp [Expr.lift]

theorem slots_take_lift (n : Nat) {np N : Nat} (h : np ≤ N) : ((slots N).take np).map (·.lift n 0) = (slots (N + n)).take np := by
  rw [List.map_take, slots_lift, List.take_take, Nat.min_eq_left h]

theorem spread_slots (b : Expr) : ∀ n, spread b n = apps (b.lift n 0) (slots n)
  | 0 => by simp [spread, slots, apps, Expr.lift_zero]
  | n + 1 => by
    rw [spread, spread_slots b n, lift_apps, ← apps_snoc, slots_snoc, Expr.lift_merge b n 1 0 0 (by omega) (by omega)]

/-- The type of a recursor after the shared arguments is a chain of products. The last domain is the family with its indices. -/
theorem Tracks.chain {n y f t u} (h : Tracks n y f t u) : ∃ Is E, Is.length = n ∧ u = pis (Is ++ [spread y n]) E := by
  induction h with
  | @done y f i => exact ⟨[], _, rfl, by simp [pis, spread]; rfl⟩
  | @more n y f A B U _ ih =>
    obtain ⟨Is, E, l, rfl⟩ := ih
    refine ⟨A :: Is, E, by simp [l], ?_⟩
    have : spread (.app (y.lift 1 0) (.bvar 0)) n = spread y (n + 1) := by
      rw [spread_slots, spread_slots]
      simp only [Expr.lift, slots, apps, Expr.lift_merge y 1 n 0 0 (by omega) (by omega)]
      simp [Nat.add_comm]
    rw [this]; rfl

theorem Laid.functions {Rs S G} (h : Laid W us Rs S G) : ∀ {e T}, Judge W us G (typed e T) → Judge W us [] (typed (funs G.reverse e) (pis G.reverse T)) := by
  induction h with
  | nil => exact id
  | cons _ _ _ hA ih =>
    intro e T k
    rw [List.reverse_cons, funs_snoc, pis_snoc]
    exact ih (.lam hA k)

theorem Laid.products {Rs S G} (h : Laid W us Rs S G) : ∀ {x l}, Judge W us G (typed x (.sort l)) → ∃ m, Judge W us [] (typed (pis G.reverse x) (.sort m)) := by
  induction h with
  | nil => exact fun k => ⟨_, k⟩
  | cons _ _ _ hA ih =>
    intro x l k
    rw [List.reverse_cons, pis_snoc]
    exact ih (.pi hA k)

theorem Laid.equal {Rs S G} (h : Laid W us Rs S G) : ∀ {x y l}, Judge W us G (same x y (.sort l)) → ∃ m, Judge W us [] (same (pis G.reverse x) (pis G.reverse y) (.sort m)) := by
  induction h with
  | nil => exact fun k => ⟨_, k⟩
  | cons _ _ _ hA ih =>
    intro x y l k
    rw [List.reverse_cons, pis_snoc, pis_snoc]
    exact ih (.samePi (.refl hA) k)

/-- A term of an outer context keeps its meaning in the inner context. -/
theorem Laid.outer (sw : Sealed W) {Rs} : ∀ {Xs S G}, Laid W us (Xs ++ Rs) S G → ∃ S0 G0, Laid W us Rs S0 G0 ∧ ∀ {t e}, Sees S0 0 t e → Sees S 0 t (e.lift Xs.length 0)
  | [], S, G, h => ⟨S, G, h, fun v => by simpa [Expr.lift_zero] using v⟩
  | D :: Xs, _, _, h => by
    cases h with
    | cons h lo sD hD =>
      obtain ⟨S0, G0, h0, k⟩ := Laid.outer sw h
      refine ⟨S0, G0, h0, fun v => ?_⟩
      have v1 := k v
      have := v1.grow (D := D) (v1.top (h.standing sw).1 h.none)
      rwa [Expr.lift_merge _ _ 1 0 0 (by omega) (by omega)] at this

/-- A constant with the first variables of the context. -/
theorem Laid.first (sw : Sealed W) {Ps Xs S G} (h : Laid W us (Xs ++ Ps.reverse) S G) (c : Nat) (ls) :
    Sees S 0 (applied (.const (c : Int) ls) (locals 0 Ps)) (apps (.const c ls) ((slots G.length).take Ps.length)) := by
  obtain ⟨S0, G0, h0, k⟩ := h.outer sw
  obtain ⟨As, bd⟩ := h0.lays
  rw [List.reverse_reverse] at bd
  have := k (bd.spread_sees (t := .const (c : Int) ls) (.const c ls) (by simp [Term.top])).1
  rw [spread_slots, lift_apps, slots_lift] at this
  rw [h.length, List.length_append, List.length_reverse, Nat.add_comm Xs.length]
  exact this

/-- The result of the type of a constructor is the family `h` with `n` arguments. -/
theorem Heading.result_form (sw : Sealed W) {n G h x} (c : Heading W us n G h x) : ∃ Cs k es A, x = pis Cs (apps k es) ∧ es.length = n ∧ (∀ A B, apps k es ≠ .pi A B) ∧
    Judge W us (Cs.reverse ++ G) (same k (h.lift Cs.length 0) A) := by
  induction c with
  | @result G h k es A s len no => exact ⟨[], k, es, A, rfl, len, no, by simpa [Expr.lift_zero] using s⟩
  | @pi G h A B _ ih =>
    obtain ⟨Cs, k, es, T, rfl, len, no, s⟩ := ih
    refine ⟨A :: Cs, k, es, T, rfl, len, no, ?_⟩
    rw [Expr.lift_merge h 1 Cs.length 0 0 (by omega) (by omega), Nat.add_comm] at s
    simpa using s

/-- The number of domains is fixed when the results are not product types. -/
theorem pis_count {n : Nat} : ∀ {As Bs : List Expr} {x y : Expr} {k}, (∀ A B, x ≠ .pi A B) → (∀ A B, y ≠ .pi A B) → (pis As x).lift n k = pis Bs y → As.length = Bs.length
  | [], [], _, _, _, _, _, _ => rfl
  | [], B :: Bs, x, y, k, nx, _, e => by
    cases x <;> simp only [pis, Expr.lift] at e <;> first | exact absurd rfl (nx _ _) | (split at e <;> cases e) | cases e
  | A :: As, [], x, y, k, _, ny, e => absurd e.symm (ny _ _)
  | A :: As, B :: Bs, x, y, k, nx, ny, e => by
    simp only [pis, Expr.lift] at e
    simp [pis_count nx ny (Expr.pi.inj e).2]

/-- Equal heads give equal chains of products. -/
theorem products_head (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) : ∀ {Cs G k k' : _} {es : List Expr} {l A}, Lanoda.Full.Sound W us G →
    Judge W us G (typed (pis Cs (apps k es)) (.sort l)) → Judge W us (Cs.reverse ++ G) (same k k' A) →
    ∃ i, Judge W us G (same (pis Cs (apps k es)) (pis Cs (apps k' es)) (.sort i))
  | [], _, _, _, _, _, _, sd, t, s => ⟨_, same_spine inj uniq sw lw sd (by simpa using s) t⟩
  | C :: Cs, G, _, _, _, _, _, sd, t, s => by
    obtain ⟨_, _, hC, hx⟩ := pi_inv t
    obtain ⟨i, r⟩ := products_head sw lw inj uniq (Cs := Cs) (G := C :: G) (.cons sd hC) hx (by simpa using s)
    exact ⟨_, .samePi (.refl hC) r⟩

/-- The kernel facts about a recursor and a constructor, in the context `G` of the shared arguments and the context with the fields, give the closed facts. -/
theorem grounded_of (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {Rs Rs1 S S1 G Cs} (l0 : Laid W us Rs S G) (l1 : Laid W us Rs1 S1 (Cs.reverse ++ G))
    {q k c np : Nat} {lq lk : List Level} {Is es : List Expr} {E x B left} (few : np ≤ G.length) (inert : Inert W c)
    (kq : Judge W us [] (typed (.const q lq) (pis G.reverse (pis (Is ++ [spread (apps (.const c lk) ((slots G.length).take np)) Is.length]) E))))
    (kg : Judge W us G (typed (apps (.const k lk) ((slots G.length).take np)) (pis Cs x)))
    (body : Judge W us (Cs.reverse ++ G) (typed (apps ((apps (.const q lq) (slots G.length)).lift Cs.length 0) (es ++ [spread (apps (.const k lk) ((slots G.length).take np)) Cs.length])) B))
    (len : es.length = Is.length)
    (general : ∃ (Ps Cs' ws' : List Expr), Ps.length = np ∧ Cs'.length = Cs.length ∧
      Judge W us [] (typed (.const k lk) (pis (Ps ++ Cs') (apps (.const c lk) ((slots (np + Cs.length)).take np ++ ws')))))
    (shape : left = funs (G.reverse ++ Cs) (apps ((apps (.const q lq) (slots G.length)).lift Cs.length 0) (es ++ [spread (apps (.const k lk) ((slots G.length).take np)) Cs.length]))) :
    Grounded W us q k c np lq lk G.reverse Is Cs es left := by
  have sd := (l1.standing sw).2.1
  have wide : ∀ (d : Nat) (ls : List Level) (n : Nat), spread (apps (.const d ls) ((slots G.length).take np)) n =
      apps (.const d ls) ((slots (G.length + n)).take np ++ (slots (G.length + n)).drop G.length) := fun d ls n => by
    rw [spread_slots, lift_apps, slots_take_lift n few, slots_drop_front, apps_append]; rfl
  have all : (apps (.const q lq) (slots G.length)).lift Cs.length 0 = apps (.const q lq) ((slots (G.length + Cs.length)).take G.length) := by
    rw [lift_apps, slots_lift]; rfl
  rw [wide, ← pis_append] at kq
  rw [all, wide, ← apps_append] at body shape
  have rl : G.reverse.length = G.length := List.length_reverse
  have kqw : Judge W us (Cs.reverse ++ G) (typed (.const q lq) (pis (G.reverse ++ (Is ++ [apps (.const c lk) ((slots (G.length + Is.length)).take np ++ (slots (G.length + Is.length)).drop G.length)])) E)) := by
    have a := kq.weaken (D := Cs.reverse ++ G) sw .zero
    have b := closed_type sw lw (Lanoda.Shell.empty_standing (W := W) (us := us)).2.1 kq
    simp only [Form.lift, List.append_nil, b _ _] at a
    exact a
  have tl : ((slots (G.length + Cs.length)).take G.length ++ es).length = (G.reverse ++ Is).length := by
    simp [slots_length, len]
  have kqa := kqw
  rw [← List.append_assoc, pis_append] at kqa
  have tk := takes_of inj uniq sd kqa (by rw [List.append_assoc]; exact body) tl
  have kf := tk.apply kqa
  have sl : (slots (G.length + Cs.length)).length = G.length + Cs.length := slots_length _
  have fs := fed_slots ((slots (G.length + Cs.length)).take G.length ++ es)
  rw [tl, List.length_append, rl] at fs
  have dom : fed ((slots (G.length + Cs.length)).take G.length ++ es) (apps (.const c lk) ((slots (G.length + Is.length)).take np ++ (slots (G.length + Is.length)).drop G.length)) =
      apps (.const c lk) ((slots (G.length + Cs.length)).take np ++ es) := by
    rw [fed_apps, fed_const, List.map_append, List.map_take, List.map_drop, fs, List.take_append_of_le_length (by rw [List.length_take]; omega),
      List.take_take, Nat.min_eq_left few, List.drop_left' (by rw [List.length_take]; omega)]
  obtain ⟨Y, eY⟩ := fed_pis ((slots (G.length + Cs.length)).take G.length ++ es)
    [apps (.const c lk) ((slots (G.length + Is.length)).take np ++ (slots (G.length + Is.length)).drop G.length)] E
  rw [eY, feds_one, dom] at kf
  have b' := body
  rw [← List.append_assoc, apps_snoc] at b'
  obtain ⟨A1, B1, kf', kM, _⟩ := app_inv b'
  have kM1 := (inj sd (uniq sd kf' kf)).1.typed kM
  have rc : (Cs.reverse ++ G).reverse = G.reverse ++ Cs := by simp
  have cl : (G.reverse).length + Cs.length = G.length + Cs.length := by rw [rl]
  refine ⟨by rw [rl]; exact few, inert, ⟨E, ?_⟩, ⟨x, ?_⟩, ?_, general, len, ?_⟩
  · rw [rl, List.append_assoc]; exact kq
  · rw [rl]; exact l0.functions kg
  · have := l1.functions kM1
    rw [rc] at this
    rw [rl]; exact this
  · rw [rl, shape, List.append_assoc]

/-- The type `t` in the file starts with the parameters. It is equal to the closed chain of the parameters that the kernel uses. -/
theorem matched_closed {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} (lw : Lawful W us) {t Ps P A i}
    (m : Matches (typing sw inj uniq cons R me) t Ps P) (st : Sees (fun _ => none) 0 t A) (hA : Judge W us [] (typed A (.sort i))) :
    ∀ {S G}, Laid W us Ps.reverse S G → ∃ z l, Sees S 0 P z ∧ Judge W us G (typed z (.sort l)) ∧ Types W us [] A (pis G.reverse z) := by
  induction m with
  | nil => intro S G f; cases f; exact ⟨A, _, st, hA, .refl _⟩
  | @snoc Ps D b E m' q ih =>
    intro S G f
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at f
    cases f with
    | @cons _ _ _ _ E1 _ f lo sE hE =>
      obtain ⟨z, T, v, k, ty⟩ := ih f
      have sd := f.standing sw
      have tp := v.top sd.1 f.none
      simp only [Term.top, List.length_reverse] at tp
      cases v with
      | @pi _ _ _ X Y sD sb =>
        obtain ⟨l, m, hD, hb⟩ := pi_inv k
        have q' := (Alike.at sw cons q _ _ sd _ _ _ sD sE hD ⟨_, hE⟩).1
        have o := sb.open (D := E) (L := Ps.reverse.length) (by simp; omega) rfl
        rw [List.length_reverse] at o
        obtain ⟨_, eq⟩ := f.equal (.samePi q' (.refl hb))
        refine ⟨Y, _, by rwa [List.length_reverse], q'.exchange sw hb, ?_⟩
        rw [List.reverse_cons, pis_snoc]
        exact ty.step eq

theorem lift_not_pi {x : Expr} {n k} (h : ∀ A B, x ≠ .pi A B) : ∀ A B, x.lift n k ≠ .pi A B := by
  intro A B e
  cases x <;> simp only [Expr.lift] at e <;> first | exact absurd rfl (h _ _) | (split at e <;> cases e) | cases e

/-- The type of a constructor, as a closed chain: the parameters, the fields, and then the family with the same parameters. -/
theorem maker_general {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} (lw : Lawful W us) {t Ps P A i n m0}
    {k c : Nat} {ls lc : List Level} (m : Matches (typing sw inj uniq cons R me) t Ps P) (st : Sees (fun _ => none) 0 t A) (hA : Judge W us [] (typed A (.sort i)))
    (hc : Judge W us [] (typed (.const k ls) A)) (near : Like m0 P) (crown : Crowned W us Ps.reverse n m0 (applied (.const (c : Int) lc) (locals 0 Ps)))
    {Xs S G Cs x} (laid : Laid W us (Xs ++ Ps.reverse) S G) (v : Sees S 0 m0 (pis Cs x)) (no : ∀ A B, x ≠ .pi A B) :
    ∃ (Ps' Cs' ws' : List Expr), Ps'.length = Ps.length ∧ Cs'.length = Cs.length ∧
      Judge W us [] (typed (.const k ls) (pis (Ps' ++ Cs') (apps (.const c lc) ((slots (Ps.length + Cs.length)).take Ps.length ++ ws')))) := by
  obtain ⟨S0, G0, y, h, f, vy, vh, hd⟩ := crown
  obtain ⟨z, T, vz, kz, ty⟩ := matched_closed lw m st hA f
  have sd := (f.standing sw).2.1
  have lG : G0.length = Ps.length := by rw [f.length, List.length_reverse]
  have first := f.first sw (Xs := []) (Ps := Ps) c lc
  rw [lG, List.take_of_length_le (by rw [slots_length]; exact Nat.le_refl _)] at first
  obtain rfl := vh.unique first
  obtain ⟨Cs', k', es, B, rfl, _, no', eq⟩ := hd.result_form sw
  obtain ⟨y', vy', al⟩ := near.sees vz
  obtain rfl := vy.unique vy'
  have s1 := Judge.alikened sw lw kz sd rfl al
  have kA := (ty.typed hc)
  obtain ⟨_, eq1⟩ := f.equal s1
  obtain ⟨_, eq2⟩ := products_head sw lw inj uniq sd (s1.regular sw lw sd).2.1 eq
  obtain ⟨_, eq3⟩ := f.equal eq2
  have k1 := (kA.conv eq1).conv eq3
  refine ⟨G0.reverse, Cs', es, by rw [List.length_reverse, lG], ?_, ?_⟩
  · obtain ⟨S1, G1, f1, up⟩ := laid.outer sw
    obtain ⟨rfl, rfl⟩ := f.unique f1
    exact pis_count no' no ((up vy).unique v)
  · have e : Cs'.length = Cs.length := by
      obtain ⟨S1, G1, f1, up⟩ := laid.outer sw
      obtain ⟨rfl, rfl⟩ := f.unique f1
      exact pis_count no' no ((up vy).unique v)
    rw [lift_apps, slots_lift, e, ← apps_append, ← pis_append] at k1
    exact k1
end Lanoda.Shell
