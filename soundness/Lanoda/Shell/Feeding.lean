import Lanoda.Shell.Twofold
/-! Functions of many arguments. `fed` puts the arguments in the place of the last variables of the context. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat}

/-- The expression with the terms in the place of the last variables. -/
def fed : List Expr → Expr → Expr
  | [], e => e
  | t :: ts, e => fed ts (e.subst t ts.length)

/-- The term `t` in the place of a variable, in a list of domains. -/
def shrink (t : Expr) : Nat → List Expr → List Expr
  | _, [] => []
  | k, B :: Bs => B.subst t k :: shrink t (k + 1) Bs

def feds : List Expr → List Expr → List Expr
  | [], Cs => Cs
  | t :: ts, Cs => feds ts (shrink t ts.length Cs)

theorem slots_length : ∀ n, (slots n).length = n
  | 0 => rfl
  | n + 1 => by simp [slots, slots_length n]

theorem slots_small : ∀ {n e}, e ∈ slots n → ∃ i, i < n ∧ e = .bvar i
  | n + 1, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨n, by omega, rfl⟩
    · obtain ⟨i, a, b⟩ := slots_small h
      exact ⟨i, by omega, b⟩

theorem fed_apps : ∀ (ts : List Expr) (h es), fed ts (apps h es) = apps (fed ts h) (es.map (fed ts))
  | [], h, es => by simp [fed]
  | t :: ts, h, es => by
    simp only [fed, subst_apps, fed_apps ts, List.map_map]
    rfl

theorem fed_const (c ls) : ∀ ts : List Expr, fed ts (.const c ls) = .const c ls
  | [] => rfl
  | _ :: ts => fed_const c ls ts

theorem fed_lift : ∀ (ts : List Expr) (e : Expr), fed ts (e.lift ts.length 0) = e
  | [], e => Expr.lift_zero e 0
  | t :: ts, e => by
    simp only [fed, List.length_cons]
    rw [Expr.subst_cancel e t ts.length 0 ts.length (by omega) (by omega)]
    exact fed_lift ts e

theorem fed_slots : ∀ ts : List Expr, (slots ts.length).map (fed ts) = ts
  | [] => rfl
  | t :: ts => by
    simp only [List.length_cons, slots, List.map_cons]
    have a : fed (t :: ts) (.bvar ts.length) = t := by
      simp only [fed, Expr.subst]
      simpa using fed_lift ts t
    have b : (slots ts.length).map (fed (t :: ts)) = (slots ts.length).map (fed ts) := by
      refine List.map_congr_left fun e m => ?_
      obtain ⟨i, lt, rfl⟩ := slots_small m
      simp only [fed, Expr.subst]
      rw [ite_eq_left lt]
    rw [a, b, fed_slots ts]

theorem shrink_length (t) : ∀ (Bs : List Expr) k, (shrink t k Bs).length = Bs.length
  | [], _ => rfl
  | _ :: Bs, k => by simp [shrink, shrink_length t Bs]

theorem shrink_append (t) : ∀ (Bs Cs : List Expr) k, shrink t k (Bs ++ Cs) = shrink t k Bs ++ shrink t (k + Bs.length) Cs
  | [], _, _ => rfl
  | _ :: Bs, Cs, k => by
    simp only [List.cons_append, shrink, shrink_append t Bs Cs, List.length_cons]
    rw [show k + 1 + Bs.length = k + (Bs.length + 1) by omega]

theorem feds_length : ∀ (ts Cs : List Expr), (feds ts Cs).length = Cs.length
  | [], _ => rfl
  | t :: ts, Cs => by rw [feds, feds_length ts, shrink_length]

theorem pis_subst (t) : ∀ (Bs : List Expr) (T k), (pis Bs T).subst t k = pis (shrink t k Bs) (T.subst t (k + Bs.length))
  | [], _, _ => rfl
  | _ :: Bs, T, k => by
    simp only [pis, shrink, Expr.subst, pis_subst t Bs, List.length_cons]
    rw [show k + 1 + Bs.length = k + (Bs.length + 1) by omega]

theorem funs_subst (t) : ∀ (Bs : List Expr) (T k), (funs Bs T).subst t k = funs (shrink t k Bs) (T.subst t (k + Bs.length))
  | [], _, _ => rfl
  | _ :: Bs, T, k => by
    simp only [funs, shrink, Expr.subst, funs_subst t Bs, List.length_cons]
    rw [show k + 1 + Bs.length = k + (Bs.length + 1) by omega]

theorem pis_append : ∀ (As Bs : List Expr) (T), pis (As ++ Bs) T = pis As (pis Bs T)
  | [], _, _ => rfl
  | A :: As, Bs, T => congrArg (Expr.pi A) (pis_append As Bs T)

theorem fed_pis : ∀ (ts Cs : List Expr) (X), ∃ Y, fed ts (pis Cs X) = pis (feds ts Cs) Y
  | [], _, X => ⟨X, rfl⟩
  | t :: ts, Cs, X => by
    simp only [fed, feds, pis_subst]
    exact fed_pis ts _ _

/-- The terms are arguments for the domains. -/
inductive Takes (W : World) (us : List Nat) (G : List Expr) : List Expr → List Expr → Prop
  | nil : Takes W us G [] []
  | cons {B t Bs ts} : Judge W us G (typed t B) → Takes W us G (shrink t 0 Bs) ts → Takes W us G (B :: Bs) (t :: ts)

theorem Takes.length {G Bs ts} (h : Takes W us G Bs ts) : ts.length = Bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih, shrink_length]

theorem Takes.append {G Bs ts} (h : Takes W us G Bs ts) : ∀ {Cs vs}, Takes W us G (feds ts Cs) vs → Takes W us G (Bs ++ Cs) (ts ++ vs) := by
  induction h with
  | nil => exact id
  | @cons B t Bs ts k h ih =>
    intro Cs vs q
    refine .cons k ?_
    change Takes W us G (shrink t 0 (Bs ++ Cs)) (ts ++ vs)
    rw [shrink_append]
    have l := h.length
    rw [shrink_length] at l
    exact ih (by rw [Nat.zero_add, ← l]; exact q)

/-- The arguments of a typed application are arguments for the domains of the function. -/
theorem takes_of (inj : Injective W us) (uniq : Unique W us) {G} (sd : Lanoda.Full.Sound W us G) : ∀ {ts vs Bs : List Expr} {f T C}, Judge W us G (typed f (pis Bs T)) →
    Judge W us G (typed (apps f (ts ++ vs)) C) → ts.length = Bs.length → Takes W us G Bs ts
  | [], _, [], _, _, _, _, _, _ => .nil
  | [], _, _ :: _, _, _, _, _, _, l => by simp at l
  | _ :: _, _, [], _, _, _, _, _, l => by simp at l
  | t :: ts, vs, B :: Bs, f, T, C, k, q, l => by
    obtain ⟨_, q'⟩ := apps_head (as := ts ++ vs) (h := .app f t) q
    obtain ⟨A1, B1, kf, kt, _⟩ := app_inv q'
    obtain ⟨e, _⟩ := inj sd (uniq sd kf k)
    have kt := e.typed kt
    have k' := Judge.app k kt
    rw [pis_subst] at k'
    exact .cons kt (takes_of inj uniq sd k' q (by rw [shrink_length]; simpa using l))

theorem Takes.apply {G Bs ts} (h : Takes W us G Bs ts) : ∀ {f T}, Judge W us G (typed f (pis Bs T)) → Judge W us G (typed (apps f ts) (fed ts T)) := by
  induction h with
  | nil => exact id
  | @cons B t Bs ts k h ih =>
    intro f T q
    have q' := Judge.app q k
    rw [pis_subst, Nat.zero_add] at q'
    have l := h.length
    rw [shrink_length] at l
    have := ih q'
    rw [← l] at this
    exact this

/-- A function of many arguments with its arguments is equal to its body. -/
theorem Takes.beta (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {G Bs ts} (sd : Lanoda.Full.Sound W us G) (h : Takes W us G Bs ts) :
    ∀ {e Z}, Judge W us G (typed (funs Bs e) Z) → ∃ T, Judge W us G (same (apps (funs Bs e) ts) (fed ts e) T) := by
  induction h with
  | nil => exact fun k => ⟨_, .refl k⟩
  | @cons B t Bs ts k h ih =>
    intro e Z q
    obtain ⟨B1, l, _, kb, _⟩ := lam_inv q
    have s := Judge.beta kb k
    have kb' := (s.regular sw lw sd).2.1
    rw [funs_subst, Nat.zero_add] at s kb'
    have l := h.length
    rw [shrink_length] at l
    obtain ⟨T, r⟩ := ih kb'
    have kr := (r.regular sw lw sd).1
    have back := same_spine inj uniq sw lw sd s.symm kr
    refine ⟨T, ?_⟩
    rw [← l] at back r
    exact back.symm.trans r

theorem Matching.append {G as bs cs ds} (h : Matching W us G as bs) (k : Matching W us G cs ds) : Matching W us G (as ++ cs) (bs ++ ds) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

/-- Lists of equal length can be split at the same place. -/
theorem Matching.split {G} : ∀ {as bs cs ds : List Expr}, as.length = bs.length → Matching W us G (as ++ cs) (bs ++ ds) → Matching W us G as bs ∧ Matching W us G cs ds
  | [], [], _, _, _, h => ⟨.nil, h⟩
  | [], _ :: _, _, _, l, _ => by simp at l
  | _ :: _, [], _, _, l, _ => by simp at l
  | _ :: as, _ :: bs, _, _, l, h => by
    cases h with
    | cons a h =>
      obtain ⟨x, y⟩ := Matching.split (as := as) (bs := bs) (by simpa using l) h
      exact ⟨.cons a x, y⟩

theorem Matching.symm {G as bs} (h : Matching W us G as bs) : Matching W us G bs as := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.symm ih

theorem Matching.refl {G} : ∀ {as : List Expr}, (∀ a ∈ as, ∃ A, Judge W us G (typed a A)) → Matching W us G as as
  | [], _ => .nil
  | a :: as, h => let ⟨_, k⟩ := h a (List.mem_cons_self ..); .cons (.refl k) (Matching.refl fun b m => h b (List.mem_cons_of_mem _ m))

theorem feds_one (D : Expr) : ∀ ts : List Expr, feds ts [D] = [fed ts D]
  | [] => rfl
  | t :: ts => by simp only [feds, shrink, fed]; exact feds_one _ ts

/-- A constant with a chain of products as its type has a family type only when it has all its arguments. -/
theorem full_spine (sep : Separate W us) (inj : Injective W us) (uniq : Unique W us) {G} (sd : Lanoda.Full.Sound W us G) {c d : Nat} (nc : Inert W c) (nd : Inert W d) {lc ld : List Level} :
    ∀ {as Bs : List Expr} {f : Expr} {xs ys : List Expr}, Judge W us G (typed f (pis Bs (apps (.const c lc) xs))) →
      Judge W us G (typed (apps f as) (apps (.const d ld) ys)) → as.length = Bs.length
  | [], [], _, _, _, _, _ => rfl
  | [], B :: Bs, _, _, _, k, q => (sep.product sd nd (uniq sd k q)).elim
  | a :: as, [], _, _, _, k, q => by
    obtain ⟨_, q'⟩ := apps_head (as := as) q
    obtain ⟨A1, B1, kf, _, _⟩ := app_inv q'
    exact (sep.product sd nc (uniq sd kf k)).elim
  | a :: as, B :: Bs, f, xs, ys, k, q => by
    obtain ⟨_, q'⟩ := apps_head (as := as) q
    obtain ⟨A1, B1, kf, ka, _⟩ := app_inv q'
    have k' := Judge.app k ((inj sd (uniq sd kf k)).1.typed ka)
    rw [pis_subst, subst_apps] at k'
    have := full_spine sep inj uniq sd nc nd (as := as) k' q
    rw [shrink_length] at this
    simp [this]

/-- What the theory knows about a recursor `q` and a constructor `k` of the family `c`. The rule has the domains `As` for the shared arguments and `Cs` for the
fields. The first `np` shared arguments are the parameters. `lq`, `lk`, and `ms` are the levels of the recursor, of the constructor in the rule, and of the
constructor in the term. -/
structure Reducible (W : World) (us : List Nat) (G : List Expr) (q k c np : Nat) (lq lk ms : List Level) (As Is Cs : List Expr) (ws : List Expr) (left : Expr) : Prop where
  few : np ≤ As.length
  inert : Inert W c
  recursor : ∃ E, Judge W us G (typed (.const q lq) (pis (As ++ Is ++ [apps (.const c lk) ((slots (As.length + Is.length)).take np ++ (slots (As.length + Is.length)).drop As.length)]) E))
  maker : ∃ X, Judge W us G (typed (funs As (apps (.const k lk) ((slots As.length).take np))) (pis As (pis Cs X)))
  major : Judge W us G (typed (funs (As ++ Cs) (apps (.const k lk) ((slots (As.length + Cs.length)).take np ++ (slots (As.length + Cs.length)).drop As.length)))
    (pis (As ++ Cs) (apps (.const c lk) ((slots (As.length + Cs.length)).take np ++ ws))))
  general : ∃ (Ps Cs' ws' : List Expr), Ps.length = np ∧ Cs'.length = Cs.length ∧
    Judge W us G (typed (.const k ms) (pis (Ps ++ Cs') (apps (.const c ms) ((slots (np + Cs.length)).take np ++ ws'))))
  indices : ws.length = Is.length
  shape : left = funs (As ++ Cs) (apps (.const q lq) ((slots (As.length + Cs.length)).take As.length ++ ws ++
    [apps (.const k lk) ((slots (As.length + Cs.length)).take np ++ (slots (As.length + Cs.length)).drop As.length)]))

/-- The reduction of a recursor with a constructor. The reduct is equal in the theory. The rule ignores the parameters and the levels of the constructor. -/
theorem Reducible.reduce (sep : Separate W us) (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {G q k c np lq lk ms As Is Cs ws left right}
    (h : Reducible W us G q k c np lq lk ms As Is Cs ws left) (rule : ∃ T, Judge W us G (same left right T)) (sd : Lanoda.Full.Sound W us G) {ks is ps fs : List Expr} {C}
    (l1 : ks.length = As.length) (l2 : is.length = Is.length) (l4 : fs.length = Cs.length)
    (t : Judge W us G (typed (apps (.const q lq) (ks ++ is ++ [apps (.const k ms) (ps ++ fs)])) C)) :
    Judge W us G (same (apps (.const q lq) (ks ++ is ++ [apps (.const k ms) (ps ++ fs)])) (apps right (ks ++ fs)) C) := by
  have few := h.few
  have cut : ∀ {as bs : List Expr} {n m}, as.length = n → bs.length = m → np ≤ n → 
      ((slots (n + m)).take np).map (fed (as ++ bs)) = as.take np ∧ ((slots (n + m)).drop n).map (fed (as ++ bs)) = bs ∧ ((slots (n + m)).take n).map (fed (as ++ bs)) = as := by
    intro as bs n m e1 e2 le
    have s := fed_slots (as ++ bs)
    rw [List.length_append, e1, e2] at s
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_take, s, List.take_append_of_le_length (by omega)]
    · rw [List.map_drop, s, ← e1, List.drop_left]
    · rw [List.map_take, s, ← e1, List.take_left]
  obtain ⟨E, kq⟩ := h.recursor
  have tk := takes_of (ts := ks ++ is) (vs := [apps (.const k ms) (ps ++ fs)]) (Bs := As ++ Is) inj uniq sd (by rw [← pis_append]; exact kq) t (by simp [l1, l2])
  have kf := tk.apply (f := .const q lq) (by rw [← pis_append]; exact kq)
  obtain ⟨a1, a2, _⟩ := cut l1 l2 few
  have dom : fed (ks ++ is) (apps (.const c lk) ((slots (As.length + Is.length)).take np ++ (slots (As.length + Is.length)).drop As.length)) =
      apps (.const c lk) (ks.take np ++ is) := by rw [fed_apps, fed_const, List.map_append, a1, a2]
  obtain ⟨Y, eY⟩ := fed_pis (ks ++ is) [apps (.const c lk) ((slots (As.length + Is.length)).take np ++ (slots (As.length + Is.length)).drop As.length)] E
  rw [eY, feds_one, dom] at kf
  have t' := t
  rw [apps_snoc] at t'
  obtain ⟨A1, B1, kf', kM, _⟩ := app_inv t'
  have kM1 := (inj sd (uniq sd kf' kf)).1.typed kM
  obtain ⟨Ps, Cs', ws', e1, e2, kk⟩ := h.general
  have l3 : ps.length = np := by
    have := full_spine sep inj uniq sd h.inert h.inert kk kM1
    simp only [List.length_append] at this
    omega
  have tm := takes_of (ts := ps ++ fs) (vs := []) (Bs := Ps ++ Cs') inj uniq sd kk (by rw [List.append_nil]; exact kM1) (by simp [l3, l4, e1, e2])
  have kM2 := tm.apply kk
  obtain ⟨b1, _, _⟩ := cut l3 l4 (Nat.le_refl np)
  rw [fed_apps, fed_const, List.map_append, b1, ← l3, List.take_length] at kM2
  obtain ⟨_, sM2⟩ := kM2.regular sw lw sd
  obtain ⟨_, lv, mt⟩ := sep.family sd h.inert h.inert sM2 (uniq sd kM2 kM1)
  have lt : (ks.take np).length = np := by rw [List.length_take]; omega
  obtain ⟨mp, _⟩ := Matching.split (by rw [lt, l3]) mt
  have tA := takes_of (ts := ks) (vs := is) (Bs := As) inj uniq sd (by rw [← pis_append, ← pis_append]; exact kq) kf l1
  obtain ⟨X, kg⟩ := h.maker
  obtain ⟨T1, s1⟩ := tA.beta sw lw inj uniq sd kg
  have g1 : fed ks (apps (.const k lk) ((slots As.length).take np)) = apps (.const k lk) (ks.take np) := by
    rw [fed_apps, fed_const, List.map_take, ← l1, fed_slots]
  rw [g1] at s1
  obtain ⟨Z, eZ⟩ := fed_pis ks Cs X
  have km := tA.apply kg
  rw [eZ] at km
  have kP := (((uniq sd (s1.regular sw lw sd).1 km).same s1).regular sw lw sd).2.1
  obtain ⟨_, kc⟩ := apps_head kP
  obtain ⟨q1, n1, ln1, sc1⟩ := const_inv kk
  obtain ⟨q2, n2, ln2, sc2⟩ := const_inv kc
  have sc := Judge.sameConst (G := G) n1 ln1 sc1 sc2 lv
  have rf : Matching W us G fs fs := Matching.refl fun a m => apps_argument kM1 a (List.mem_append_right _ m)
  have sM := Matching.spine sw lw inj uniq sd (mp.append rf) sc kM1
  have kM' := (sM.regular sw lw sd).2.1
  have tF := takes_of (ts := fs) (vs := []) (Bs := feds ks Cs) inj uniq sd kP (by rw [List.append_nil, ← apps_append]; exact kM') (by rw [feds_length, l4])
  have tAC := tA.append tF
  obtain ⟨c1, c2, c3⟩ := cut l1 l4 few
  obtain ⟨T3, s3⟩ := tAC.beta sw lw inj uniq sd h.major
  have k3 := tAC.apply h.major
  rw [fed_apps, fed_const, List.map_append, c1, c2] at s3
  rw [fed_apps, fed_const, List.map_append, c1] at k3
  have k4 := (((uniq sd (s3.regular sw lw sd).1 k3).same s3).regular sw lw sd).2.1
  obtain ⟨_, sM4⟩ := k4.regular sw lw sd
  obtain ⟨_, _, mw⟩ := sep.family sd h.inert h.inert sM4 (uniq sd k4 kM')
  obtain ⟨_, mi⟩ := Matching.split rfl mw
  obtain ⟨T, r⟩ := rule
  have r' := r
  rw [h.shape] at r'
  obtain ⟨T4, s4⟩ := tAC.beta sw lw inj uniq sd (r'.regular sw lw sd).1
  rw [← h.shape, fed_apps, fed_const, List.map_append, List.map_append, List.map_cons, List.map_nil, fed_apps, fed_const, List.map_append, c1, c2, c3] at s4
  have rk : Matching W us G ks ks := Matching.refl fun a m => apps_argument t a (List.mem_append_left _ (List.mem_append_left _ m))
  have sK := Matching.spine sw lw inj uniq sd ((rk.append mi.symm).append (.cons sM .nil)) (.refl kq) t
  have s5 := same_spine inj uniq sw lw sd r (s4.regular sw lw sd).1
  exact sK.trans ((uniq sd (s4.regular sw lw sd).2.1 (sK.regular sw lw sd).2.1).same (s4.symm.trans s5))
end Lanoda.Shell
