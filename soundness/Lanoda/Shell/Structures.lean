import Lanoda.Shell.Units
/-! `structure_eta_equal`: a term is equal to the constructor that is applied to its projections. -/
namespace Lanoda.Shell
open Kernel

/-- `make_projection` as a step of the kernel. -/
theorem projection_node {R : Setting} {n s i e a b} {Q : Int → State → Prop} (w : Inv R s)
    (hd : Holds s i e) (hb : 0 ≤ b ∧ b < 2 ^ 60)
    (h : ∀ u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") (.proj a b e) → Q 0 u) :
    Runs program n "make_projection" [a, b, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_projection) rfl rfl ?_
    simp [f_make_projection]
    refine pair_step w.core w.tables fun u cu tu mu ku p x y => ?_
    have st := mu.step
    have num := w.numbers
    have y1 : u.scalar "stackTop" = s.scalar "stackTop" := st.outside.scalars _ (by decide)
    have y2 : u.scalar "walkEpoch" = s.scalar "walkEpoch" := st.outside.scalars _ (by decide)
    have y3 : u.scalar "fuel" = s.scalar "fuel" := st.outside.scalars _ (by decide)
    have ys : u.array "stack" = s.array "stack" := st.outside.arrays _ (by decide)
    have cy : cost u = cost s := by simp only [cost, y2, y3]
    have so : Soft s u := ⟨cu, tu, st.grow, ⟨fun a m => st.outside.arrays a fun e => m (by simp [quietNames, e]),
      fun a m => st.outside.scalars a fun e => m (by clear m; revert a; decide)⟩,
      fun q => by rw [ku _ (by decide), y2]; exact q⟩
    have wu : Went R (s.scalar "stackTop") s u := (Went.refl w).paid so
      ⟨by rw [y3]; exact num.fuel, by rw [y2]; exact num.epoch, by rw [cy]; exact num.cost,
        by rw [y1]; exact num.stack⟩ (fun j _ => by rw [ys]) (Int.le_of_eq cy)
    refine node_step wu.inv (.proj (wu.grow.holds hd) p (by rw [y]; exact hb)) fun v wv tv hv => ?_
    rw [x, y] at hv
    rw [y1] at wv tv
    exact h v (wu.trans wv (Int.le_refl _)) tv hv

/-- `k` is the constructor of a structure: its family has one constructor, no indices, and no
recursion. -/
def Recorded (s : State) (k : Int) : Prop := s.array "constantKind" k = 7 ∧
  s.array "constantKind" (s.array "constructorInductive" k) = 6 ∧
  s.array "inductiveConstructorCount" (s.array "constructorInductive" k) = 1 ∧
  s.array "inductiveIndices" (s.array "constructorInductive" k) = 0 ∧
  s.array "inductiveRecursive" (s.array "constructorInductive" k) = 0

/-- Eta for a structure `whole c`: each field of the family `c` has a projection. -/
structure EtaRule {R : Setting} (T : Typing R) (whole : Int → Prop) : Prop where
  bounds : ∀ {s k}, R.good s → Recorded s k → whole (s.array "constructorInductive" k) →
    (0 ≤ s.array "constructorParameters" k ∧ s.array "constructorParameters" k < 2 ^ 60) ∧
      0 ≤ s.array "constructorFields" k ∧ s.array "constructorFields" k < 2 ^ 60
  use : ∀ {s k ls vs t p q}, R.good s → Recorded s k → whole (s.array "constructorInductive" k) →
    (vs.length : Int) = s.array "constructorParameters" k + s.array "constructorFields" k →
    T.both t (applied (.const k ls) vs) → T.typed 0 t p → T.typed 0 (applied (.const k ls) vs) q → T.same p q →
    (∀ (j : Nat) v, vs[j]? = some v → (j : Int) < s.array "constructorFields" k →
      T.both (.proj (s.array "constructorInductive" k) (s.array "constructorFields" k - 1 - j) t) v) ∧
    ((∀ (j : Nat) v, vs[j]? = some v → (j : Int) < s.array "constructorFields" k →
      T.same (.proj (s.array "constructorInductive" k) (s.array "constructorFields" k - 1 - j) t) v) →
      T.same t (applied (.const k ls) vs))

/-- A constructor of a structure with a field that has no projection, such as `Exists.intro`. -/
def Hidden (whole : Int → Prop) (s : State) (m : Term) : Prop := ∃ k ls vs,
  m = applied (.const k ls) vs ∧ Recorded s k ∧ ¬whole (s.array "constructorInductive" k)

/-- What `structure_eta_equal` must do for the constructors in `Hidden`. -/
def HiddenSpec {R : Setting} (T : Typing R) (whole : Int → Prop) (n : Nat) : Prop :=
  ∀ {s i j t m} {Q : Int → State → Prop}, Hidden whole s m → Inv R s → Defines R s → Holds s i t →
    Holds s j m → Fit T t m →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → T.same t m) → Q r u) →
    Runs program n "structure_eta_equal" [i, j] s Q

/-- The loop of `structure_eta_equal`: it compares each field, from the last one to the first one. -/
def etaRest : Stmt := dropParts 14 f_structure_eta_equal.body

theorem eta_loop {R : Setting} {T : Typing R} {n s u i t m ls} {k c F : Int} {vs : List Term}
    {f : Frame} {Q : Int → State → Prop} (he : ∀ m ≤ n, EqualSpec T m) (df : Defines R s)
    (ht : Holds s i t) (ct : Closes t) (cv : ∀ v ∈ vs, Closes v)
    (F0 : 0 ≤ F ∧ F < 2 ^ 60) (long : F ≤ vs.length)
    (both : ∀ (j : Nat) v, vs[j]? = some v → (j : Int) < F → T.both (.proj c (F - 1 - j) t) v)
    (em : m = applied (.const k ls) vs)
    (w : Went R (s.scalar "stackTop") s u) (tp : u.scalar "stackTop" = s.scalar "stackTop")
    (hm : Holds u (f "right") m) (fl : f "left" = i) (ff : f "family" = c) (fi : f "index" = F)
    (h : ∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∀ (j : Nat) v, vs[j]? = some v → (j : Int) < F → T.same (.proj c (F - 1 - j) t) v) → Q r u) :
    Wp program n etaRest f u fun r _ x => match r with
      | .ret v => Q v x
      | .next => Q 1 x
      | _ => True := by
  simp [etaRest, dropParts, f_structure_eta_equal]
  refine wp_loop (fun g x => ∃ d : Nat, (d : Int) ≤ F ∧ g "index" = F - d ∧ g "left" = i ∧ g "family" = c ∧
    Went R (s.scalar "stackTop") s x ∧ x.scalar "stackTop" = s.scalar "stackTop" ∧
    Holds x (g "right") (applied (.const k ls) (vs.drop d)) ∧
    ∀ (j : Nat) v, vs[j]? = some v → j < d → T.same (.proj c (F - 1 - j) t) v)
    ⟨0, F0.1, by simpa using fi, fl, ff, w, tp, by simpa [← em] using hm, by simp⟩ ?_
  rintro l g x ln ⟨d, dF, gi, gl, gf, wx, tx, hx, done⟩
  simp [binary, truth, gi]
  refine ⟨fun z => ?_, fun z => ?_⟩
  · exact h 0 x wx tx fun _ j v hv lt => done j v hv (by omega)
  rw [wrap_small (by omega) (by omega)]
  obtain ⟨v, hv⟩ : ∃ v, vs[d]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have lx := hx.live
  rw [applied_get hv] at hx
  cases hx with
  | app _ _ hl hr =>
  rw [gl, gf]
  refine projection_node (b := F - d - 1) wx.inv (wx.grow.holds ht) (by omega) fun y wy ty hy => ?_
  rw [tx] at wy ty
  have wsy := wx.trans wy (Int.le_refl _)
  intros
  have r1 : y.array "nodeRight" (g "right") = x.array "nodeRight" (g "right") := wy.grow.right lx
  have r2 : ∀ {o}, Grow y o → o.array "nodeLeft" (g "right") = x.array "nodeLeft" (g "right") :=
    fun {o} q => (wy.grow.trans q).left lx
  rw [r1]
  rw [show F - d - 1 = F - 1 - d by omega] at hy
  refine he l ln wsy.inv (df.went wsy) hy (wy.grow.holds hr) ct (cv v (List.mem_of_getElem? hv))
    (both d v hv (by omega)) fun r o wo to e => ?_
  rw [ty] at wo to
  have wso := wsy.trans wo (Int.le_refl _)
  refine ⟨fun r0 => ?_, fun _ => h 1 o wso to (by omega)⟩
  intros
  refine ⟨d + 1, by omega, by omega, rfl, rfl, wso, to, ?_, fun a b hb lt => ?_⟩
  · rw [r2 wo.grow]
    exact (wy.grow.trans wo.grow).holds hl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (lt : a < d + 1) with lt | rfl
    · exact done a b hb lt
    · obtain rfl := Option.some.inj (hv.symm.trans hb)
      exact e r0

/-- The real function `structure_eta_equal`, when the functions that it calls are correct. -/
theorem structure_eta_step {R : Setting} {T : Typing R} {whole : Int → Prop} (pr : ProofRule T)
    (E : EtaRule T whole) {n} (hh : HiddenSpec T whole n) (hi : ∀ m < n, InferSpec T m)
    (he : ∀ m < n, EqualSpec T m) : TrySpec T "structure_eta_equal" n := by
  intro s i j t m Q w df ht hm ft h
  by_cases hid : Hidden whole s m
  · exact hh hid w df ht hm ft h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_structure_eta_equal) rfl rfl ?_
    obtain ⟨ct, cm, bt⟩ := ft
    simp [f_structure_eta_equal, binary, truth]
    refine is_constructor_application_spec w.core hm fun r p k0 => ?_
    have w1 := w.result (base := s.scalar "stackTop") p
    have h1 := w1.grow.holds hm
    have t1 := w1.grow.holds ht
    have e1 : ({ s with scalar := set s.scalar "result" p } : State).scalar "result" = p := by simp
    have tp : ({ s with scalar := set s.scalar "result" p } : State).scalar "stackTop" = s.scalar "stackTop" := by simp
    have ar : ({ s with scalar := set s.scalar "result" p } : State).array = s.array := rfl
    generalize ({ s with scalar := set s.scalar "result" p } : State) = u at *
    rw [e1, ar]
    have no : ∀ v, Went R (s.scalar "stackTop") s v → v.scalar "stackTop" = s.scalar "stackTop" → Q 1 v :=
      fun v a b => h 1 v a b (by omega)
    refine ⟨fun z => ?_, fun _ => no u w1 tp⟩
    intros
    obtain ⟨k, ls, vs, rfl, k7, ek⟩ := k0 z
    rw [← ek]
    refine structure_like_spec fun r q => ⟨fun z => ?_, fun _ => no u w1 tp⟩
    obtain ⟨q1, q2, q3, q4⟩ := q z
    rw [ar] at q1 q2 q3 q4
    have rk : Recorded s k := ⟨k7, q1, q2, q3, q4⟩
    have wh : whole (s.array "constructorInductive" k) := Classical.byContradiction fun q => hid ⟨k, ls, vs, rfl, rk, q⟩
    obtain ⟨b1, b2⟩ := E.bounds w.good rk wh
    refine argument_count_spec h1 (h1.height w1.inv.core w1.inv.tables) fun m' vs' nm e' => ?_
    obtain ⟨rfl, rfl⟩ := applied_inj nm rfl e'
    intros
    have w2 := w1.trans (w1.inv.result (base := s.scalar "stackTop") vs'.length) (Int.le_refl _)
    have h2 := w2.grow.holds hm
    have t2 := w2.grow.holds ht
    have e2 : ({ u with scalar := set u.scalar "result" vs'.length } : State).scalar "result" = vs'.length := by simp
    have tp2 : ({ u with scalar := set u.scalar "result" vs'.length } : State).scalar "stackTop" = s.scalar "stackTop" := by
      simpa using tp
    have ar2 : ({ u with scalar := set u.scalar "result" vs'.length } : State).array = s.array := ar
    generalize ({ u with scalar := set u.scalar "result" vs'.length } : State) = x at *
    rw [e2, ar2, wrap_small (by omega) (by omega)]
    refine ⟨fun len => ?_, fun _ => no x w2 tp2⟩
    refine hi n (by omega) w2.inv (df.went w2) t2 ct (pr.left bt) fun y A wy ty hy ry cy => ?_
    rw [tp2] at wy ty
    have w3 := w2.trans wy (Int.le_refl _)
    refine hi n (by omega) w3.inv (df.went w3) (w3.grow.holds hm) cm (pr.right bt) fun z' B wz tz hz rz cz => ?_
    rw [ty] at wz tz
    have w4 := w3.trans wz (Int.le_refl _)
    refine he n (by omega) w4.inv (df.went w4) (wz.grow.holds hy) hz cy cz (pr.type bt ry rz) fun r o wo to e => ?_
    rw [tz] at wo to
    have w5 := w4.trans wo (Int.le_refl _)
    refine ⟨fun z => ?_, fun _ => no o w5 to⟩
    intros
    obtain ⟨u1, u2⟩ := E.use w.good rk wh len bt ry rz (e z)
    have go := eta_loop (n := n) (i := i) (c := s.array "constructorInductive" k)
      (F := s.array "constructorFields" k) (f := set (set (set (set (set (set (set (set (set (fun _ => 0) "right" j) "left" i)
        "constructor" k) "family" (s.array "constructorInductive" k)) "index" 0) "type" 0) "verdict" 0)
        "type" (y.scalar "result")) "index" (o.array "constructorFields" k)) (Q := Q)
      (fun m hm => he m (by omega)) df ht ct (closes_applied.1 cm).2 b2 (by omega) u1 rfl w5 to
      (by simpa using w5.grow.holds hm) (by simp) (by simp)
      (by simp [w5.arrays "constructorFields" (by decide)])
      fun r v wv tv e => h r v wv tv fun z => u2 (e z)
    simp [etaRest, dropParts, f_structure_eta_equal] at go
    refine go.mono fun r _ u e => ⟨fun q => by subst q; simpa using e, fun q => ?_⟩
    cases r <;> first | exact absurd rfl q | simpa using e

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem apps_append {h : Expr} : ∀ {as bs : List Expr}, apps h (as ++ bs) = apps (apps h as) bs
  | [], _ => rfl
  | a :: as, _ => apps_append (h := .app h a) (as := as)

theorem apps_snoc {h a : Expr} : ∀ {as : List Expr}, apps h (as ++ [a]) = .app (apps h as) a
  | [] => rfl
  | b :: as => apps_snoc (h := .app h b) (as := as)

/-- The function of a typed application has a type. -/
theorem apps_head {G A} : ∀ {as : List Expr} {h}, Judge W us G (typed (apps h as) A) → ∃ T, Judge W us G (typed h T)
  | [], _, t => ⟨_, t⟩
  | _ :: as, _, t => by
    obtain ⟨_, t⟩ := apps_head (as := as) t
    obtain ⟨_, _, x, _⟩ := app_inv t
    exact ⟨_, x⟩

/-- Each argument of a typed application has a type. -/
theorem apps_argument {G A} : ∀ {as : List Expr} {h}, Judge W us G (typed (apps h as) A) →
    ∀ a ∈ as, ∃ T, Judge W us G (typed a T)
  | b :: as, h, t, a, m => by
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨_, t⟩ := apps_head (as := as) t
      obtain ⟨_, _, _, x, _⟩ := app_inv t
      exact ⟨_, x⟩
    · exact apps_argument (as := as) t a m

/-- Two applications are equal when the functions and the arguments are equal. -/
theorem apps_same (uniq : Unique W us) {G A} (sd : Lanoda.Full.Sound W us G) : ∀ {as bs : List Expr} {h h' T}, as.length = bs.length →
    Judge W us G (typed (apps h as) A) → Judge W us G (typed h T) → Judge W us G (same h h' T) →
    (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → ∃ C, Judge W us G (typed a C) ∧ Judge W us G (same a b C)) →
    Judge W us G (same (apps h as) (apps h' bs) A)
  | [], [], _, _, _, _, t, th, e, _ => (uniq sd th t).same e
  | a :: as, b :: bs, h, h', T, len, t, th, e, k => by
    obtain ⟨_, t'⟩ := apps_head (as := as) t
    obtain ⟨D, B, x, y, _⟩ := app_inv t'
    obtain ⟨C, tc, ec⟩ := k 0 a b rfl rfl
    exact apps_same uniq sd (as := as) (bs := bs) (by simpa using len) t (.app x y)
      (.sameApp ((uniq sd th x).same e) ((uniq sd tc y).same ec)) fun i a b p q => k (i + 1) a b p q

/-- The meaning of an application to a list of arguments. The kernel has the last argument first. -/
theorem Sees.of_applied {S : Scope} {c ls} : ∀ {vs : List Term} {e}, Sees S 0 (applied (.const c ls) vs) e →
    ∃ (a : Nat) (es : List Expr), c = a ∧ e = apps (.const a ls) es ∧ es.length = vs.length ∧
      ∀ (j : Nat) v, vs[j]? = some v → ∃ x, es[es.length - 1 - j]? = some x ∧ Sees S 0 v x
  | [], _, h => by cases h; exact ⟨_, [], rfl, rfl, rfl, by simp⟩
  | v :: vs, _, h => by
    obtain ⟨f, x, rfl, sf, sx⟩ := h.of_app
    obtain ⟨a, es, rfl, rfl, len, k⟩ := Sees.of_applied (vs := vs) sf
    refine ⟨a, es ++ [x], rfl, apps_snoc.symm, by simp [len], fun j w hw => ?_⟩
    cases j with
    | zero => obtain rfl := Option.some.inj hw; exact ⟨x, by simp, sx⟩
    | succ j =>
      have hw : vs[j]? = some w := hw
      obtain ⟨y, hy, sy⟩ := k j w hw
      have : j < vs.length := (List.getElem?_eq_some_iff.1 hw).1
      refine ⟨y, ?_, sy⟩
      rw [show (es ++ [x]).length - 1 - (j + 1) = es.length - 1 - j by simp; omega,
        List.getElem?_append_left (by omega)]
      exact hy

/-- `a` is a family with one constructor `k` and no indices. -/
def Single (s : State) (a k : Int) : Prop := s.array "constantKind" a = 6 ∧
  s.array "inductiveConstructorCount" a = 1 ∧ s.array "inductiveIndices" a = 0 ∧
  s.array "constructorList" (s.array "inductiveConstructorStart" a) = k

/-- Each field of the family `c` has a projection in the theory. -/
def AllFields (W : World) (c : Int) : Prop := ∃ (a : Nat) (S : Full.Shape), c = a ∧ W.shapes a = some S ∧
  ∀ i < S.size, (S.field i).isSome

/-- The facts about structures that eta and projections need. `tables` and `single` are about the state of
the kernel. The others are about the theory: `field` says that the type of a projection comes from the type
of the constructor, `maker` gives the type of a full application of the constructor, and `peel` says that
the type of a field takes the parameters and the structure. `family` says that a type of the family has all
parameters, and `whole` gives the type of the constructor with the projections of a structure. -/
structure HasRecords (W : World) (us : List Nat) (R : Setting) : Prop where
  tables : ∀ {s k} {a : Nat} {S}, R.good s → Recorded s k → s.array "constructorInductive" k = a →
    W.shapes a = some S → k = S.maker ∧ s.array "constructorParameters" k = S.params ∧
      s.array "constructorFields" k = S.size ∧ S.params < 2 ^ 60 ∧ S.size < 2 ^ 60
  single : ∀ {s k} {a : Nat} {S}, R.good s → Single s a k → W.shapes a = some S →
    k = S.maker ∧ s.array "inductiveParameters" a = S.params ∧ s.array "constructorFields" k = S.size ∧
      S.size ≤ 2 ^ 28
  field : ∀ {G a S i ls ps x K D E}, Lanoda.Full.Sound W us G → W.shapes a = some S → i < S.size → (S.field i).isSome →
    Judge W us G (typed (.const S.maker ls) K) → ps.length = S.params →
    Judge W us G (typed x (apps (.const a ls) ps)) →
    Peel K (ps ++ (List.range i).map (.proj a · x)) (.pi D E) →
    Judge W us G (typed (.proj a i x) D) ∧ ∃ l, Judge W us G (typed D (.sort l))
  maker : ∀ {G a S ls ps as Y}, Lanoda.Full.Sound W us G → W.shapes a = some S → ps.length = S.params → as.length = S.size →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ as)) Y) →
    ls.length = S.levels.length ∧ (∀ l ∈ ls, l.Scoped us) ∧ Types W us G Y (apps (.const a ls) ps)
  peel : ∀ {G a S i F ls ps e}, Lanoda.Full.Sound W us G → W.shapes a = some S → S.field i = some F → ls.length = S.levels.length →
    ps.length = S.params → Judge W us G (typed e (apps (.const a ls) ps)) →
    ∃ B, Peel (F.inst (assign S.levels ls)) (ps ++ [e]) B
  few : ∀ {a S}, W.shapes a = some S → S.params < 2 ^ 60
  family : ∀ {G a S ls es l}, Lanoda.Full.Sound W us G → W.shapes a = some S → Judge W us G (typed (apps (.const a ls) es) (.sort l)) →
    ls.length = S.levels.length ∧ es.length = S.params
  whole : ∀ {G a S ls ps e}, Lanoda.Full.Sound W us G → W.shapes a = some S → (∀ i < S.size, (S.field i).isSome) →
    Judge W us G (typed e (apps (.const a ls) ps)) →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ (List.range S.size).map (.proj a · e))) (apps (.const a ls) ps))

/-- The typed theory satisfies `EtaRule`. -/
theorem typing_eta (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting) (e : Meant W us R) (H : HasRecords W us R) :
    EtaRule (typing sw inj uniq cons R e) (AllFields W) where
  bounds := by
    rintro s k g rk ⟨a, S, ea, sh, _⟩
    obtain ⟨_, h1, h2, h3, h4⟩ := H.tables g rk ea sh
    omega
  use := by
    rintro s k ls vs t p q g rk ⟨a, S, ea, sh, wh⟩ len ⟨S', G, ag, th, tk⟩ hp kq same
    obtain ⟨rfl, h1, h2, h3, h4⟩ := H.tables g rk ea sh
    rw [ea, h2]
    rw [h1, h2] at len
    have gp := hp S' G ag (th.imp fun _ h => h.choose_spec.1) fun _ => th
    have gq := kq S' G ag (tk.imp fun _ h => h.choose_spec.1) fun _ => tk
    obtain ⟨x, X, sx, sX, jx⟩ := gp.has
    obtain ⟨y, Y, sy, sY, jy⟩ := gq.has
    obtain ⟨l, X', _, i1, i2, r⟩ := gp.type
    obtain ⟨l', Y', _, i1', i2', r'⟩ := gq.type
    cases i2
    obtain rfl := i1.unique sX
    obtain rfl := i1'.unique sY
    have xy := (Alike.at sw cons same S' G ag _ _ _ sX sY r ⟨_, r'⟩).1
    obtain ⟨b, es, eb, rfl, el, ev⟩ := sy.of_applied
    obtain rfl := Int.ofNat.inj eb
    obtain ⟨ps, as, rfl, lp, la⟩ : ∃ ps as, es = ps ++ as ∧ ps.length = S.params ∧ as.length = S.size :=
      ⟨es.take S.params, es.drop S.params, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
    obtain ⟨m1, m2, m3⟩ := H.maker ag.2.1 sh lp la jy
    have tx : Judge W us G (typed x (apps (.const a ls) ps)) := m3.typed (.conv jx xy)
    have proj : ∀ i < S.size, ∃ B, Judge W us G (typed (.proj a i x) B) := fun i hi => by
      obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 (wh i hi)
      obtain ⟨B, hB⟩ := H.peel ag.2.1 sh hF m1 lp tx
      exact ⟨B, .proj sh hF m1 m2 lp tx hB⟩
    have place : ∀ (j : Nat) v, vs[j]? = some v → (j : Int) < S.size → ∃ z, as[S.size - 1 - j]? = some z ∧
        Sees S' 0 v z ∧ (∃ C, Judge W us G (typed z C)) ∧
        Sees S' 0 (.proj a ((S.size : Int) - 1 - j) t) (.proj a (S.size - 1 - j) x) := fun j v hv lt => by
      obtain ⟨z, hz, sz⟩ := ev j v hv
      rw [List.getElem?_append_right (by simp; omega),
        show (ps ++ as).length - 1 - j - ps.length = S.size - 1 - j by simp; omega] at hz
      refine ⟨z, hz, sz, apps_argument jy z (List.mem_append_right _ (List.mem_of_getElem? hz)), ?_⟩
      rw [show (S.size : Int) - 1 - j = ((S.size - 1 - j : Nat) : Int) by omega]
      exact .proj _ _ sx
    refine ⟨fun j v hv lt => ?_, fun all => ?_⟩
    · obtain ⟨z, _, sz, ⟨C, tz⟩, sp⟩ := place j v hv lt
      obtain ⟨B, tp⟩ := proj (S.size - 1 - j) (by omega)
      exact ⟨S', G, ag, ⟨_, _, sp, tp⟩, ⟨_, _, sz, tz⟩⟩
    · have rc := Judge.record sh wh m1 m2 lp tx
      have cg := apps_same (h := .const S.maker ls) (h' := .const S.maker ls) uniq ag.2.1
        (as := ps ++ as) (bs := ps ++ (List.range S.size).map (.proj a · x)) (by simp [la]) jy
        (apps_head jy).choose_spec (.refl (apps_head jy).choose_spec) fun i u v hu hv => by
          rcases Nat.lt_or_ge i ps.length with lt | ge
          · rw [List.getElem?_append_left lt] at hu hv
            obtain rfl := Option.some.inj (hu.symm.trans hv)
            obtain ⟨C, tc⟩ := apps_argument jy u (List.mem_append_left _ (List.mem_of_getElem? hu))
            exact ⟨C, tc, .refl tc⟩
          · rw [List.getElem?_append_right ge] at hu hv
            generalize i - ps.length = o at hu hv
            have lo : o < S.size := la ▸ (List.getElem?_eq_some_iff.1 hu).1
            simp [lo] at hv
            subst hv
            obtain ⟨w, hw⟩ : ∃ w, vs[S.size - 1 - o]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨z, hz, sz, ⟨C, tz⟩, sp⟩ := place _ w hw (by omega)
            obtain ⟨B, tp⟩ := proj o lo
            have oo : S.size - 1 - (S.size - 1 - o) = o := by omega
            rw [oo] at hz sp
            obtain rfl := Option.some.inj (hu.symm.trans hz)
            have eq := (Alike.at sw cons (all _ w hw (by omega)) S' G ag _ _ _ sp sz tp ⟨_, tz⟩)
            exact ⟨B, eq.2, .symm eq.1⟩
      exact ag.alike sw lw sx sy (.trans rc (.symm ((m3.same cg))))

end Lanoda.Shell
