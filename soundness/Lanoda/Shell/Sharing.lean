import Lanoda.Shell.Family
/-! The families of a group share their parameters. The kernel compares the parameters of each later family with the
variables of the first family. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

section
variable {W : World} {us : List Nat}

/-- The scope and the context of the parameters. The last parameter is the first one in the list. -/
inductive Laid (W : World) (us : List Nat) : List Term → Scope → List Expr → Prop
  | nil : Laid W us [] (fun _ => none) []
  | cons {Rs S G D A l} : Laid W us Rs S G → D.top ≤ Rs.length → Sees S 0 D A → Judge W us G (typed A (.sort l)) →
      Laid W us (D :: Rs) (S.push Rs.length D) (A :: G)

theorem Laid.standing (sw : Sealed W) {Rs S G} (h : Laid W us Rs S G) : Standing W us S G := by
  induction h with
  | nil => exact empty_standing
  | cons _ lo sD hA ih => exact ih.push sw lo sD hA

theorem Laid.unique {Rs S G} (h : Laid W us Rs S G) : ∀ {S' G'}, Laid W us Rs S' G' → S = S' ∧ G = G' := by
  induction h with
  | nil => intro _ _ k; cases k; exact ⟨rfl, rfl⟩
  | cons _ _ sD _ ih =>
    intro _ _ k
    cases k with
    | cons f _ sD' _ =>
      obtain ⟨rfl, rfl⟩ := ih f
      obtain rfl := sD.unique sD'
      exact ⟨rfl, rfl⟩

theorem Laid.none {Rs S G} (h : Laid W us Rs S G) : ∀ n, Rs.length ≤ n → S n = none := by
  induction h with
  | nil => intros; rfl
  | cons _ _ _ _ _ =>
    intro n q
    simp only [List.length_cons] at q
    simp [Scope.push, show ¬n = _ from Nat.ne_of_gt q, show ¬n < _ from Nat.not_lt.2 (Nat.le_of_succ_le q)]

/-- The context of the parameters gives a type to the term. -/
def Shared (W : World) (us : List Nat) (Rs : List Term) (t : Term) : Prop :=
  ∃ S G x T, Laid W us Rs S G ∧ Sees S 0 t x ∧ Judge W us G (typed x T)

theorem Shared.limited (sw : Sealed W) {Rs t} (h : Shared W us Rs t) : Limited W us Rs.length t :=
  let ⟨S, G, x, T, f, v, k⟩ := h
  ⟨S, G, x, T, f.standing sw, f.none, v, k⟩

theorem Shared.open (sw : Sealed W) {Rs D b} (h : Shared W us Rs (.pi D b)) :
    Shared W us (D :: Rs) (b.fill [.free Rs.length D] 0) := by
  have tp := (h.limited sw).top
  simp only [Term.top] at tp
  obtain ⟨S, G, x, T, f, v, k⟩ := h
  cases v with
  | pi sD sb =>
    obtain ⟨l, m, hD, hb⟩ := pi_inv k
    exact ⟨_, _, _, _, f.cons (by omega) sD hD, sb.open (D := D) (by omega) rfl, hb⟩

/-- The variable can get the type `E` when `D` and `E` are equal. -/
theorem Shared.swap (sw : Sealed W) (cons : Conservative W us) {Rs D b E} (h : Shared W us Rs (.pi D b))
    (g : ∃ S G, Laid W us (E :: Rs) S G) (e : Alike W us D E) : Shared W us (E :: Rs) (b.fill [.free Rs.length E] 0) := by
  have tp := (h.limited sw).top
  simp only [Term.top] at tp
  obtain ⟨S, G, x, T, f, v, k⟩ := h
  obtain ⟨_, _, g⟩ := g
  cases g with
  | cons f' lo sE hE =>
    obtain ⟨rfl, rfl⟩ := f.unique f'
    cases v with
    | pi sD sb =>
      obtain ⟨l, m, hD, hb⟩ := pi_inv k
      have q := (e.at sw cons _ _ (f.standing sw) _ _ _ sD sE hD ⟨_, hE⟩).1
      exact ⟨_, _, _, _, f.cons lo sE hE, sb.open (D := E) (by omega) rfl, q.exchange sw hb⟩
end

/-- The rules for the shared parameters of a group. -/
structure Sharing {R : Setting} (T : Typing R) (ok : Nat → Term → Prop) (framed : List Term → Prop)
    (shared : List Term → Term → Prop) : Prop where
  prior : ∀ {E Rs}, framed (E :: Rs) → framed Rs
  frame : ∀ {Rs t}, shared Rs t → framed Rs
  limited : ∀ {Rs t}, shared Rs t → ok Rs.length t
  opened : ∀ {Rs D b}, shared Rs (.pi D b) → shared (D :: Rs) (b.fill [.free Rs.length D] 0)
  both : ∀ {Rs D b E}, shared Rs (.pi D b) → framed (E :: Rs) → T.both D E
  swap : ∀ {Rs D b E}, shared Rs (.pi D b) → framed (E :: Rs) → T.same D E → shared (E :: Rs) (b.fill [.free Rs.length E] 0)

theorem sharing {W : World} {us : List Nat} (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)
    (R : Setting) (e : Meant W us R) : Sharing (typing sw inj uniq cons R e) (Limited W us) (fun Rs => ∃ S G, Laid W us Rs S G)
      (Shared W us) where
  prior := by rintro E Rs ⟨_, _, h⟩; cases h with | cons f _ _ _ => exact ⟨_, _, f⟩
  frame := fun ⟨S, G, _, _, f, _, _⟩ => ⟨S, G, f⟩
  limited := Shared.limited sw
  opened := Shared.open sw
  both := by
    rintro Rs D b E ⟨S, G, x, T, f, v, k⟩ ⟨_, _, g⟩
    cases g with
    | cons f' lo sE hE =>
      obtain ⟨rfl, rfl⟩ := f.unique f'
      cases v with
      | pi sD sb =>
        obtain ⟨l, m, hD, _⟩ := pi_inv k
        exact ⟨S, G, f.standing sw, ⟨_, _, sD, hD⟩, ⟨_, _, sE, hE⟩⟩
  swap h g e := h.swap sw cons g e

section
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} {framed : List Term → Prop} {shared : List Term → Term → Prop}

theorem Sharing.drop (H : Sharing T ok framed shared) : ∀ (n : Nat) {Rs}, framed Rs → framed (Rs.drop n)
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, _ :: _, h => Sharing.drop H n (H.prior h)

theorem Sharing.take (H : Sharing T ok framed shared) {Ps : List Term} (h : framed Ps.reverse) (k : Nat) : framed (Ps.take k).reverse := by
  have := H.drop (Ps.length - k) h
  rwa [List.drop_reverse, show Ps.length - (Ps.length - k) = min k Ps.length by omega, ← List.take_eq_take_min] at this

theorem Sharing.opens (H : Sharing T ok framed shared) {t Ps P} (o : Opens 0 t Ps P) (h : shared [] t) : shared Ps.reverse P := by
  induction o with
  | nil => exact h
  | snoc _ _ _ ih => simpa using H.opened ih

/-- `t` starts with binders that have types equal to `Ps`. `P` is the rest of `t`, with the variables of `Ps`. -/
inductive Matches (T : Typing R) (t : Term) : List Term → Term → Prop
  | nil : Matches T t [] t
  | snoc {Ps D b E} : Matches T t Ps (.pi D b) → T.same D E → Matches T t (Ps ++ [E]) (b.fill [.free Ps.length E] 0)

/-- `instantiate_telescope` with the first variables of the stack. -/
theorem open_prefix {n base low z L Ts u j b} {Q : Int → State → Prop} (w : Went R low z u) (cx : Context u base L Ts)
    (range : base + Ts.length ≤ 2 ^ 40) (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hd : Holds u j b)
    (h : ∀ x, Went R low z x → Grow u x → cost x ≤ cost u + 1 → x.scalar "stackTop" = u.scalar "stackTop" →
      x.array "stack" = u.array "stack" → Holds x (x.scalar "result") (b.fill (locals L Ts) 0) → Q 0 x) :
    Runs program n "instantiate_telescope" [j, base, Ts.length] u Q := by
  have num := w.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have pr := cx.range
  have rd : Ready u base true (locals L Ts) := by
    refine ⟨w.inv.core, w.inv.tables, by rw [locals_length]; omega, fun k hk => ?_, w.inv.stamps, by omega⟩
    rw [locals_length] at hk
    have := cx.entry (Ts.length - 1 - k) (by omega)
    simp only [locals, List.getElem_reverse, List.getElem_mapIdx, List.length_mapIdx, ite_true, List.length_reverse]
    rwa [show base + ((Ts.length - 1 - k : Nat) : Int) = base + Ts.length - 1 - k by omega] at this
  have go := instantiate_telescope_spec (n := n) (Q := Q) rd hd fun x sx => by
    have q4 := soft_substituted sx
    have x1 : x.scalar "stackTop" = u.scalar "stackTop" := sx.outside.scalars _ (by decide)
    have x2 : x.scalar "fuel" = u.scalar "fuel" := sx.outside.scalars _ (by decide)
    have x3 := sx.epoch
    have xs : x.array "stack" = u.array "stack" := sx.outside.arrays _ (by decide)
    have cx' : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
    exact h x (w.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs]) (by omega)) sx.grow (by omega) x1 xs sx.holds
  rwa [locals_length] at go

/-- The state of the loop for a later family. -/
structure Contrasted (T : Typing R) (shared : List Term → Term → Prop) (z s : State) (base : Int) (Ps : List Term) (t : Term)
    (f : Frame) (u : State) (k : Nat) (b : Term) : Prop where
  index : f "index" = k
  opened : Opened R base z 0 Ps u
  paid : cost u ≤ cost s + k
  body : Holds u (f "type") b
  low : b.top ≤ 0
  bound : b.bound ≤ k
  shares : shared (Ps.take k).reverse (b.fill (locals 0 (Ps.take k)) 0)
  same : Matches T t (Ps.take k) (b.fill (locals 0 (Ps.take k)) 0)

/-- For a later family, the loop ends only when each parameter has the type of the parameter of the first family. -/
theorem compare_parameter_loop (H : Sharing T ok framed shared) (he : ∀ m, EqualSpec T m) {n z s base t f Ps}
    (paid : cost s + 2 ^ 31 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (few : Ps.length ≤ 65535)
    (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse)
    (pc : z.scalar "parameterCount" = Ps.length) (pb : z.scalar "parameterBase" = base) (fp : f "position" ≠ 0)
    (l0 : Contrasted T shared z s base Ps t f s 0 t) :
    Wp program n familyLoop f s fun r g u => r = .next ∧ (∀ x ∈ ["name", "position"], g x = f x) ∧
      ∃ b, Contrasted T shared z s base Ps t g u Ps.length b := by
  refine wp_loop (fun g u => (∀ x ∈ ["name", "position"], g x = f x) ∧ ∃ k b, k ≤ Ps.length ∧ Contrasted T shared z s base Ps t g u k b)
    ⟨fun _ _ => rfl, 0, t, by omega, l0⟩ ?_
  rintro j g u _ ⟨gn, k, b, le, a⟩
  have pd := a.paid
  have uc : u.scalar "parameterCount" = Ps.length := by rw [a.opened.went.scalars _ (by decide), pc]
  have ub : u.scalar "parameterBase" = base := by rw [a.opened.went.scalars _ (by decide), pb]
  have gp : g "position" ≠ 0 := by rw [gn _ (by simp)]; exact fp
  simp [binary, truth, a.index, uc, ub, gp]
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = Ps.length := by omega
    exact ⟨by simpa using gn, b, a⟩
  intros
  rename_i tag _ _
  obtain ⟨D, b', rfl, dD, db⟩ := a.body.pi_parts tag
  have bd := a.bound
  have lw := a.low
  simp only [Term.bound, Term.top] at bd lw
  have gl := a.body.live
  have pr := a.opened.context.range
  have len : (Ps.take k).length = k := by simp; omega
  have cx : Context u base 0 (Ps.take k) := by
    refine ⟨fun i hi => ?_, by rw [len]; omega⟩
    have := a.opened.context.entry i (by omega)
    simpa using this
  have go := open_prefix (n := j) a.opened.went cx (by rw [len]; have := a.opened.top; have := a.opened.went.inv.numbers.stack; omega) (by omega) zn dD (Q := fun _ x => 0 ≤ wrap (x.scalar "parameterBase" + (k : Int)) →
      wrap (x.scalar "parameterBase" + (k : Int)) < (program.width "stack").capacity →
      0 ≤ x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))) →
      x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))) < (program.width "nodeRight").capacity →
      Runs program j "equal" [x.scalar "result", x.array "nodeRight" (x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))))] x
        fun r y => r = 0 → 0 ≤ g "type" → g "type" < (program.width "nodeRight").capacity →
        (g "name" = f "name" ∧ g "position" = f "position") ∧ ∃ k', k' ≤ Ps.length ∧ ∃ b,
          Contrasted T shared z s base Ps t (set (set g "type" (y.array "nodeRight" (g "type"))) "index" (wrap ((k : Int) + 1))) y k' b)
    fun x wx gx cx' tx sx hx => ?_
  · rw [len] at go
    exact go.mono fun _ _ e => e
  · rw [show x.scalar "parameterBase" = base by rw [wx.scalars _ (by decide), pb], show wrap (base + (k : Int)) = base + k from wrap_small (by omega) (by omega)]
    intros
    have ox : Opened R base z 0 Ps x := ⟨wx, ⟨fun i hi => by rw [sx]; exact gx.holds (a.opened.context.entry i hi), pr⟩, by rw [tx]; exact a.opened.top⟩
    have hE := (ox.context.entry k q).free_of.2
    have rv : (Ps.take (k + 1)).reverse = Ps[k] :: (Ps.take k).reverse := by rw [List.take_succ_eq_append_getElem q]; simp
    have fk : framed (Ps[k] :: (Ps.take k).reverse) := rv ▸ H.take fr (k + 1)
    have lr : (Ps.take k).reverse.length = k := by simp; omega
    have sh := a.shares
    have mt := a.same
    simp only [Term.fill] at sh mt
    have cD : Closes (D.fill (locals 0 (Ps.take k)) 0) := Nat.le_zero.1 (fill_bound locals_bound D 0 (by rw [locals_length, len]; omega))
    refine he j wx.inv (dz.went wx) hx hE cD (closed _ (List.getElem_mem q)) (H.both sh fk) fun r y wy ty eq => ?_
    intro r0 _ _
    have := wy.cost
    refine ⟨by simpa using gn, k + 1, by omega, b', by rw [wrap_small (by omega) (by omega)]; simp, ox.later wy (Int.le_refl _) ty, by omega, ?_,
      by omega, by omega, ?_, ?_⟩
    · have := (gx.trans wy.grow).holds db
      simpa [(gx.trans wy.grow).right gl] using this
    · have := H.swap sh fk (eq r0)
      rw [rv, List.take_succ_eq_append_getElem q, locals_snoc, fill_cons _ locals_bound]
      simpa [lr, len] using this
    · have := mt.snoc (eq r0)
      rw [List.take_succ_eq_append_getElem q, locals_snoc, fill_cons _ locals_bound]
      simpa [len] using this

/-- What the kernel knows after `check_family_type` for a later family. `l0` is the universe of the first family. -/
structure Related (T : Typing R) (z : State) (base : Int) (c : Int) (t : Term) (v : State) (Ps : List Term) (l0 : Level) :
    Prop where
  universes : z.array "constantLevels" c = z.scalar "familyUniverses"
  parameters : z.array "inductiveParameters" c = Ps.length
  opened : Opened R base z 0 Ps v
  paid : cost v + 2 ^ 31 ≤ cost z
  typed : ∃ l, T.typed 1 t (.sort l)
  shape : ∃ P Is m l, Matches T t Ps P ∧ Unrolls R Ps.length P Is m ∧ R m (.sort l) ∧ z.array "inductiveIndices" c = Is.length ∧
    l0.Equiv l

/-- The real function `check_family_type` for a later family of the group. The stack holds the parameters `Ps` of the first one. -/
theorem check_family_later (K : Limits R ok) (H : Sharing T ok framed shared) (P : Comparing R) {n s c t base Ps l0} {j : Int}
    {Q : Int → State → Prop}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m) (o : Opened R base s 0 Ps s) (df : Defines R s)
    (gn : s.array "groupNames" j = c) (j0 : j ≠ 0) (hd : Holds s (s.array "constantType" c) t) (cl : Closes t) (rd : T.ready 1 t)
    (sh : ∀ l, T.typed 1 t (.sort l) → shared [] t) (few : Ps.length ≤ 65535) (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse)
    (pc : s.scalar "parameterCount" = Ps.length) (pb : s.scalar "parameterBase" = base) (fl : Den s (s.scalar "familyLevel") l0)
    (room : cost s + 2 ^ 32 ≤ 2 ^ 61) (h : ∀ v, Related T (rich s) base c t v Ps l0 → Q 0 v) :
    Runs program n "check_family_type" [j] s Q := by
  have w := o.went.inv
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_family_type) rfl rfl ?_
    have n4 := w.numbers.stack
    have rc := rich_cost s
    have pr := o.context.range
    have ot := o.top
    simp [f_check_family_type, binary, truth, gn]
    intros
    rename_i e1 e2
    refine hs n w df hd cl rd fun u l wu tu dl ty => ?_
    have wz : Went R base (rich s) u := (rich_went (base := base) w).trans wu (by omega)
    have dz : Defines R (rich s) := df.rich
    have uc := wu.cost
    have ht := wu.grow.holds hd
    have lt := H.limited (sh l ty)
    have b0 : t.bound = 0 := cl
    have t0 : t.top ≤ 0 := by simpa using K.top lt
    have z0 : t.fill (locals 0 (Ps.take 0)) 0 = t := fill_closed _ (by omega)
    have ou : Opened R base (rich s) 0 Ps u := ⟨wz, ⟨fun i hi => by
      rw [wu.low _ (by omega)]; exact wu.grow.holds (o.context.entry i hi), pr⟩, by rw [tu]; exact ot⟩
    have loop := compare_parameter_loop H he (n := n) (z := rich s) (s := u) (base := base) (t := t) (Ps := Ps)
      (f := set (set (set (set (set (set (fun x => 0) "position" j) "name" c) "type" (s.array "constantType" c)) "base"
          (s.scalar "stackTop")) "index" 0) "index" 0) (by omega) (by omega) dz few closed fr (by simpa [rich] using pc)
      (by simpa [rich] using pb) (by simpa using j0)
      ⟨by simp, ou, by simp, by simpa using ht, t0, by omega, by rw [z0]; simpa using sh l ty, by rw [z0]; simpa using .nil⟩
    simp only [familyLoop, f_check_family_type] at loop
    refine loop.mono fun r g v ⟨e, gk, b, a⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    have gn1 : g "name" = c := by rw [gk _ (by simp)]; simp
    have gp1 : g "position" = j := by rw [gk _ (by simp)]; simp
    have pd := a.paid
    have ash := a.shares
    have ams := a.same
    rw [List.take_length] at ash ams
    have vb : v.scalar "parameterBase" = base := by rw [a.opened.went.scalars _ (by decide)]; simpa [rich] using pb
    have vc : v.scalar "parameterCount" = Ps.length := by rw [a.opened.went.scalars _ (by decide)]; simpa [rich] using pc
    rw [vb, vc]
    refine open_term a.opened (by omega) (by omega) a.body fun x ox gx cx hx => ?_
    have cb : Closes (b.fill (locals 0 Ps) 0) := Nat.le_zero.1
      (fill_bound locals_bound b 0 (by rw [locals_length]; have := a.bound; omega))
    have loop2 := family_index_loop K (n := n) (z := rich s) (s := x) (base := base) (Ps := Ps)
      (t := b.fill (locals 0 Ps) 0) (f := set (set (set g "type" (x.scalar "result")) "base" (x.scalar "stackTop")) "index" 0)
      hf (by omega) (by omega) dz (by simpa [rich] using pb)
      ⟨by simp, by simpa using ox, by simp, by simpa using few, by simpa using hx, cb, by simpa using H.limited ash, .nil⟩
    simp only [indexLoop, f_check_family_type] at loop2
    refine loop2.mono fun r g' y ⟨e, keep, Is, m, i⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    have k1 : g' "name" = c := by rw [keep _ (by simp)]; simp [gn1]
    have k2 : g' "base" = x.scalar "stackTop" := by rw [keep _ (by simp)]; simp
    have k3 : g' "position" = j := by rw [keep _ (by simp)]; simp [gp1]
    rw [k1, k2, k3, i.index]
    intro _ _ ei
    have few2 := i.few
    have pd2 := i.paid
    simp only [List.length_append] at few2
    have ny := i.opened.went.inv.numbers
    have q2 := soft_near i.opened.went.inv.core i.opened.went.inv.tables (near_top y (x.scalar "stackTop"))
    have ec : cost { y with scalar := set y.scalar "stackTop" (x.scalar "stackTop") } = cost y := by simp [cost]
    have xt := ox.top
    have oy : Opened R base (rich s) 0 Ps { y with scalar := set y.scalar "stackTop" (x.scalar "stackTop") } := by
      refine ⟨i.opened.went.paid q2 ⟨by simpa using ny.fuel, by simpa using ny.epoch, by rw [ec]; exact ny.cost,
        by simpa using ox.went.inv.numbers.stack⟩ (fun _ _ => rfl) (by rw [ec]; exact i.opened.went.cost),
        ⟨fun j hj => ?_, ox.context.range⟩, by simpa using xt⟩
      have := q2.grow.holds (i.opened.context.entry j (by simp; omega))
      rwa [List.getElem_append_left hj] at this
    refine hf n oy.went.inv (dz.went oy.went) (q2.grow.holds i.body) i.closed (K.able i.limited) fun o r wo to ho ro co => ?_
    intro _ _ tag
    obtain ⟨l', rfl, dl'⟩ := ho.sort_of tag
    have oc := wo.cost
    refine ⟨fun q => absurd q j0, fun _ => ?_⟩
    intros
    have oo := oy.later wo (Int.le_refl _) to
    have num := oo.went.inv.numbers
    have c1 := num.cost
    have c2 := num.epoch
    have cu : cost o = o.scalar "walkEpoch" + 2 ^ 32 * o.scalar "fuel" := rfl
    have dl0 : Den o (o.scalar "familyLevel") l0 := by
      rw [oo.went.scalars _ (by decide)]
      exact oo.went.grow.level _ _ ((grow_rich s).level _ _ (by simpa [rich] using fl))
    refine equal_levels_spec oo.went.inv.core.levels oo.went.inv.zeroed (P.cached oo.went.inv.good) dl0 dl' num.fuel (by omega)
      fun r x cx' eq => ?_
    intro r0
    have wx := oo.went.inv.compared (base := o.scalar "stackTop") P cx'
    have xc := wx.cost
    refine h x ⟨by simpa [rich] using ‹s.array "constantLevels" c = _›, by simpa [rich, pc] using e2,
      oo.later wx (Int.le_refl _) (cx'.scalars _ (by decide)), by omega, ⟨l, ty⟩, _, Is, m, l', ams, i.unrolls, ro, ?_, eq r0⟩
    rw [ei, i.opened.went.arrays _ (by decide)]
end

end Lanoda.Shell
