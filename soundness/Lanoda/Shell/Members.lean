import Lanoda.Shell.Member
import Lanoda.Shell.Crowd
/-! `check_constructor_fields`: each field of a constructor has a small universe and is positive, and the result is the family itself. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- `z'` has the same declarations as `z`. The table of families can be larger. -/
structure Same (z z' : State) : Prop where
  arrays : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → z'.array a = z.array a
  scalars : ∀ x ∈ fixedCounts, x ≠ "familyCount" → z'.scalar x = z.scalar x

theorem Reached.same {base z Ts x} (o : Reached R base z Ts x) : Same z (rich x) :=
  ⟨o.arrays, fun a m p => by
    have : a ≠ "fuel" := by rintro rfl; revert m; decide
    rw [← o.scalars a m p]; simp [rich, this]⟩

theorem Same.current {z z'} (h : Same z z') : Current z' = Current z := by
  funext c; simp only [Current, h.arrays "constantJob" (by decide) (by decide) (by decide), h.scalars "currentDeclaration" (by decide) (by decide)]

theorem Same.members {z z'} (h : Same z z') (i) : members z' i = members z i := by
  simp only [Shell.members, h.arrays "declarationTypes" (by decide) (by decide) (by decide),
    h.arrays "declarationStart" (by decide) (by decide) (by decide), h.arrays "constructorList" (by decide) (by decide) (by decide)]

theorem Same.instance {z z' t c ls us ws p} (h : Same z z') : Instance z' t c ls us ws p ↔ Instance z t c ls us ws p := by
  have e1 := h.arrays "constantKind" (by decide) (by decide) (by decide)
  have e2 := h.arrays "inductiveParameters" (by decide) (by decide) (by decide)
  have e3 := h.arrays "inductiveIndices" (by decide) (by decide) (by decide)
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, e1 ▸ c, e2 ▸ d, e3 ▸ e, h.current ▸ f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, e1.symm ▸ c, e2.symm ▸ d, e3.symm ▸ e, h.current.symm ▸ f⟩⟩

theorem Same.belongs {z z' m Hs k} (h : Same z z') (b : Belongs T z' m Hs k) : Belongs T z m Hs k := by
  obtain ⟨c, ls, us, ws, p, q, i, e⟩ := b
  exact ⟨c, ls, us, ws, p, q, h.instance.1 i, e⟩

theorem Same.widens {z z' m G} (h : Same z z') (b : Widens z' m G) : Widens z m G := by
  rcases b with rfl | ⟨c, ls, us, ws, p, ins, a, l, e⟩
  · exact .inl rfl
  · refine .inr ⟨c, ls, us, ws, p, h.instance.1 ins, ?_, ?_, ?_⟩
    · rwa [h.arrays "constantJob" (by decide) (by decide) (by decide), h.scalars "currentDeclaration" (by decide) (by decide)] at a
    · rwa [h.scalars "parameterCount" (by decide) (by decide)] at l
    · rwa [h.members, h.arrays "constantJob" (by decide) (by decide) (by decide)] at e

theorem Same.sound {z z' m Hs} (h : Same z z') (b : Sound T z m Hs) : Sound T z' m Hs := by
  refine ⟨fun c ls vs a k => ?_, fun c ls us ws p i => b.pair c ls us ws p (h.instance.1 i)⟩
  rw [h.arrays "constantKind" (by decide) (by decide) (by decide)] at k
  rw [h.members, h.arrays "constantJob" (by decide) (by decide) (by decide), h.arrays "inductiveParameters" (by decide) (by decide) (by decide),
    h.arrays "inductiveIndices" (by decide) (by decide) (by decide)]
  exact b.narrow c ls vs a k

theorem Reached.defines {base z Ts x} (o : Reached R base z Ts x) (d : Defines R z) : Defines R (rich x) := by
  intro c v k
  have h := o.same
  simp only [Visible] at v
  rw [h.arrays "constantJob" (by decide) (by decide) (by decide), h.arrays "constantStage" (by decide) (by decide) (by decide),
    h.scalars "currentDeclaration" (by decide) (by decide), h.scalars "currentStage" (by decide) (by decide)] at v
  rw [h.arrays "constantKind" (by decide) (by decide) (by decide)] at k
  obtain ⟨us, y, e, r⟩ := d c v k
  exact ⟨us, y, e.grow (o.grow.trans (grow_rich x)) (h.arrays _ (by decide) (by decide) (by decide)) (h.arrays _ (by decide) (by decide) (by decide)), r⟩

theorem Reached.chain {base z Ts Ts' x y} (o : Reached R base z Ts x) (o' : Reached R base (rich x) Ts' y) (c : Shell.cost y ≤ Shell.cost z) :
    Reached R base z Ts' y :=
  ⟨o'.inv, (o.grow.trans (grow_rich x)).trans o'.grow, fun j q => (o'.low j q).trans (o.low j q),
    fun a m p q => (o'.arrays a m p q).trans (o.same.arrays a m p q), fun a m p => (o'.scalars a m p).trans (o.same.scalars a m p),
    c, o'.context, o'.top⟩

theorem Reached.restore {base z Ts Is x} {b : Int} (o : Reached R base z (Ts ++ Is) x) (e : b = base + Ts.length) :
    Reached R base z Ts { x with scalar := set x.scalar "stackTop" b } :=
  o.chain (o.again.restore e).reached (by
    have : Shell.cost { x with scalar := set x.scalar "stackTop" b } = Shell.cost x := by simp [Shell.cost]
    rw [this]; exact o.cost)

theorem Heads.rich {x Hs} (h : Heads x Hs) : Heads (rich x) Hs :=
  ⟨by simpa [Shell.rich] using h.count, h.few, h.name, fun k q => (grow_rich x).holds (h.head k q), h.closed⟩

/-- One field of the type `D`. `L` variables come before it. `G` has the families that it adds to the table. -/
def Allowed (T : Typing R) (z : State) (L : Nat) (D : Term) (Hs G : List (Int × Term)) : Prop :=
  (G = [] ∧ Absent R (Current z) L D) ∨
    (∃ Is m k, Widens z m G ∧ Positive R (Current z) L D Is m ∧ Belongs T z m (Hs ++ G) k)

/-- The kernel opens the fields `Fs` of the type `t` of a constructor. `Hs'` is the table after them. -/
inductive Fielded (T : Typing R) (z : State) (L : Nat) (l0 : Level) (t : Term) (Hs : List (Int × Term)) :
    List Term → Term → List (Int × Term) → Prop
  | nil : Fielded T z L l0 t Hs [] t Hs
  | snoc {Fs D b Hs' G l} : Fielded T z L l0 t Hs Fs (.pi D b) Hs' → T.typed 1 D (.sort l) → (l0.Equiv .zero ∨ AtMost l l0 0) →
      Allowed T z (L + Fs.length) D Hs' G → Fielded T z L l0 t Hs (Fs ++ [D]) (b.fill [.free (L + Fs.length) D] 0) (Hs' ++ G)

/-- The state of the loop over the fields. -/
structure Checking (T : Typing R) (ok : Nat → Term → Prop) (z s : State) (base : Int) (Ps : List Term) (l0 : Level) (t : Term)
    (Hs : List (Int × Term)) (f : Frame) (x : State) (Fs : List Term) (m : Term) (Hs' : List (Int × Term)) : Prop where
  count : f "count" = Fs.length
  reached : Reached R base z (Ps ++ Fs) x
  paid : cost x ≤ cost s + 2 ^ 20 * Fs.length
  few : (Ps ++ Fs).length ≤ 65535
  body : Holds x (f "type") m
  closed : Closes m
  limited : ok (Ps ++ Fs).length m
  ready : T.ready 1 m
  heads : Heads x Hs'
  fields : Fielded T z Ps.length l0 t Hs Fs m Hs'

/-- The loop of `check_constructor_fields`. -/
def fieldsLoop : Stmt := match dropParts 8 f_check_constructor_fields.body with
  | .seq l _ => l
  | _ => .skip

theorem fields_loop (K : Limits R ok) (P : Comparing R) {n base z s Ps l0 t Hs} {F : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    (dz : Defines R z) (pb : z.scalar "parameterBase" = base) (dl : Den z (z.scalar "familyLevel") l0)
    (paid : cost s + 2 ^ 38 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (prop : f "proposition" ≠ 0 → l0.Equiv .zero)
    (f0 : f "" = 0)
    (so : ∀ Fs D b Hs' Is m, Fielded T z Ps.length l0 t Hs Fs (.pi D b) Hs' → Hs'.length ≤ F → Positive R (Current z) (Ps.length + Fs.length) D Is m → Sound T z m Hs')
    (start : Checking T ok z s base Ps l0 t Hs f s [] t Hs) :
    Wp program n fieldsLoop f s fun r g x => r = .next ∧ (∀ y ∈ ["name", "family", "base"], g y = f y) ∧ ((tagOf x (g "type") ≠ 6 ∧
      ∃ Fs m Hs', Checking T ok z s base Ps l0 t Hs g x Fs m Hs' ∧ Hs'.length ≤ F) ∨ Crowded F x) := by
  simp only [fieldsLoop, dropParts, f_check_constructor_fields]
  refine wp_loop_or (fun g x => (∀ y ∈ ["name", "family", "base", "proposition", ""], g y = f y) ∧
    ∃ Fs m Hs', Checking T ok z s base Ps l0 t Hs g x Fs m Hs')
    (fun g x => (∀ y ∈ ["name", "family", "base", "proposition", ""], g y = f y) ∧ Crowded F x) ⟨fun _ _ => rfl, [], t, Hs, start⟩ ?_ ?_
  · rintro m g x ⟨keep, cr⟩ r g' u e
    exact ⟨(exec_quiet (ys := []) m _ (by decide) e).1, fun y q => ((exec_quiet (ys := ["name", "family", "base"]) m _ (by decide) e).2 y q).trans (keep y (by revert y; decide)),
      .inr (wp_crowded [] cr (by decide +kernel) (by decide) (by rw [keep _ (by simp)]; exact f0) _ _ _ e).2.2⟩
  rintro k g x _ ⟨keep, Fs, m, Hs', a⟩
  have hc := a.heads.count
  have hw := a.heads.few
  by_cases big : F < Hs'.length
  · exact .inl ⟨keep, by rw [hc]; omega, by rw [hc]; omega⟩
  refine .inr ?_
  have fw := a.few
  have pd := a.paid
  have gp : g "proposition" = f "proposition" := keep _ (by simp)
  simp only [List.length_append] at fw
  have ln : (Ps ++ Fs).length = Ps.length + Fs.length := by simp
  have rc := rich_cost x
  have o0 := a.reached.again
  have dx := a.reached.defines dz
  have sm := a.reached.same
  simp [binary, truth]
  intros
  refine ⟨fun tag => ⟨⟨keep _ (by simp), keep _ (by simp), keep _ (by simp)⟩, .inl ⟨tag, Fs, m, Hs', a, by omega⟩⟩, fun tag => ?_⟩
  obtain ⟨D, b, rfl, dD, db⟩ := a.body.pi_parts tag
  have cDb := a.closed
  simp only [Closes, Term.bound] at cDb
  have cD : Closes D := by simp only [Closes]; omega
  have tp := K.top a.limited
  simp only [Term.top] at tp
  intros
  refine hs k a.reached.inv (dx.went o0.went) dD cD (T.readyPi a.ready) fun u l wu tu dlu ty => ?_
  have ou := o0.later wu (Int.le_refl _) tu
  have cu := wu.cost
  have live := a.body.live
  have final : ∀ (c : Int) y G, Reached R base z (Ps ++ Fs) y → cost y ≤ cost x + 2 ^ 19 + 1 → Grow x y → Heads y (Hs' ++ G) →
      (l0.Equiv .zero ∨ AtMost l l0 0) → Allowed T z (Ps.length + Fs.length) D Hs' G →
      Runs program k "push_local" [y.array "nodeLeft" (g "type")] y fun _ p => 0 ≤ g "type" → g "type" < (program.width "nodeRight").capacity →
        Runs program k "instantiate" [p.array "nodeRight" (g "type"), wrap (p.scalar "stackTop" - 1), 1] p fun _ q =>
          (g "name" = f "name" ∧ g "family" = f "family" ∧ g "base" = f "base" ∧ g "proposition" = f "proposition" ∧ g "" = f "") ∧
            ∃ Fs m Hs', Checking T ok z s base Ps l0 t Hs
              (set (set (set g "inner" c) "type" (q.scalar "result")) "count" (wrap (g "count" + 1))) q Fs m Hs' := by
    intro c y G oy cy gy hy lv al
    have oa := oy.again
    have rcy := rich_cost y
    rw [gy.node "nodeLeft" (by simp) _ live]
    refine push_local_step oa (by rw [oy.scalars _ (by decide) (by decide), pb]) (gy.holds dD) fun q oq gq cq fq => ?_
    have qn := oq.went.inv.numbers.stack
    have liveq := (gy.trans gq).right live
    intro _ _
    simp only [List.length_append, List.length_singleton] at fq
    have qt := oq.top
    have qr := oq.context.range
    simp only [List.length_append, List.length_singleton] at qt
    rw [wrap_small (by omega) (by omega)]
    refine last_step oq (by omega) (by omega) (by rw [liveq]; exact (gy.trans gq).holds db) fun p op gp1 cp hp => ?_
    have hy' : Heads p (Hs' ++ G) := hy.rich.went op.went
    have rp : Reached R base z ((Ps ++ Fs) ++ [D]) p := oy.chain op.reached (by omega)
    rw [Nat.zero_add] at hp
    refine ⟨⟨keep _ (by simp), keep _ (by simp), keep _ (by simp), gp, keep _ (by simp)⟩, Fs ++ [D], b.fill [.free (Ps ++ Fs).length D] 0, Hs' ++ G, ?_⟩
    refine ⟨?_, by simpa using rp, by simp; omega, by simp; omega, by simpa using hp, ?_, ?_, ?_, hy', ?_⟩
    · simp only [set_same, a.count, List.length_append, List.length_singleton]
      rw [wrap_small (by omega) (by omega)]; rfl
    · exact Nat.le_zero.1 (fill_bound (by simp [Term.bound]) b 0 (by simp; omega))
    · have := K.opened a.limited
      simpa [Nat.add_assoc] using this
    · exact T.readyPiBody (by omega) (by omega) (fun _ => ⟨l, ty⟩) a.ready
    · rw [ln]; exact a.fields.snoc ty lv al
  have rest : ∀ v, Opened R base (rich x) 0 (Ps ++ Fs) v → cost v ≤ cost x + 1 → ∀ c, c = v.scalar "stackTop" →
      (l0.Equiv .zero ∨ AtMost l l0 0) →
      Runs program k "open_recursive_field" [v.array "nodeLeft" (g "type")] v fun r w =>
        (r = 0 → 0 ≤ g "type" → g "type" < (program.width "nodeLeft").capacity →
          Runs program k "push_local" [w.array "nodeLeft" (g "type")] { w with scalar := set w.scalar "stackTop" c }
            fun _ p => 0 ≤ g "type" → g "type" < (program.width "nodeRight").capacity →
              Runs program k "instantiate" [p.array "nodeRight" (g "type"), wrap (p.scalar "stackTop" - 1), 1] p fun _ q =>
                (g "name" = f "name" ∧ g "family" = f "family" ∧ g "base" = f "base" ∧ g "proposition" = f "proposition" ∧ g "" = f "") ∧
                  ∃ Fs m Hs', Checking T ok z s base Ps l0 t Hs
                    (set (set (set g "inner" c) "type" (q.scalar "result")) "count" (wrap (g "count" + 1))) q Fs m Hs') ∧
        (¬r = 0 → 0 ≤ g "type" → g "type" < (program.width "nodeLeft").capacity →
          Runs program k "push_local" [w.array "nodeLeft" (g "type")] w
            fun _ p => 0 ≤ g "type" → g "type" < (program.width "nodeRight").capacity →
              Runs program k "instantiate" [p.array "nodeRight" (g "type"), wrap (p.scalar "stackTop" - 1), 1] p fun _ q =>
                (g "name" = f "name" ∧ g "family" = f "family" ∧ g "base" = f "base" ∧ g "proposition" = f "proposition" ∧ g "" = f "") ∧
                  ∃ Fs m Hs', Checking T ok z s base Ps l0 t Hs
                    (set (set (set g "inner" c) "type" (q.scalar "result")) "count" (wrap (g "count" + 1))) q Fs m Hs') := by
    intro v ov cv c ec lv
    have gv := (grow_rich x).trans ov.went.grow
    rw [gv.node "nodeLeft" (by simp) _ live]
    refine open_recursive_field_full K hf he ov dx a.heads.rich (by rw [sm.scalars _ (by decide) (by decide), pb]) (by omega) (by omega) a.few
      (gv.holds dD) cD ?_ (fun Is m po => sm.sound (so Fs D b Hs' Is m a.fields (by omega) (by rwa [sm.current, ln] at po)))
      (fun w ab ow cw => ⟨fun q => absurd q (by decide), fun _ _ _ => ?_⟩)
      fun w Is m G i rw' cw _ hw wi po be _ _ _ _ => ⟨fun _ _ _ => ?_, fun q => absurd rfl q⟩
    · exact K.domain a.limited
    · exact final c w [] (a.reached.chain ow.reached (by omega)) (by omega) ((grow_rich x).trans ow.went.grow)
        (by simpa using a.heads.rich.went ow.went) lv (.inl ⟨rfl, by rwa [sm.current, ln] at ab⟩)
    · have back := rw'.restore (b := c) (by rw [ec]; exact ov.top)
      have cb : cost { w with scalar := set w.scalar "stackTop" c } = cost w := by simp [cost]
      exact final c { w with scalar := set w.scalar "stackTop" c } G (a.reached.chain back (by rw [cb]; omega)) (by rw [cb]; omega)
        ((grow_rich x).trans back.grow) (hw.went (rw'.inv.lifted (c := 0) (by simpa using back.inv.numbers.stack))) lv
        (.inr ⟨Is, m, i, sm.widens wi, by rwa [sm.current, ln] at po, sm.belongs be⟩)
  have num := ou.went.inv.numbers
  have cuu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have n1 := num.fuel
  have n2 := num.epoch
  refine ⟨fun p0 => ?_, fun p1 => ?_⟩
  · have dfl : Den u (u.scalar "familyLevel") l0 := by
      rw [ou.went.scalars _ (by decide), sm.scalars _ (by decide) (by decide)]
      exact ou.went.grow.level _ _ ((grow_rich x).level _ _ (a.reached.grow.level _ _ dl))
    refine (level_specs k).1 ou.went.inv.core.levels ou.went.inv.zeroed dlu dfl (by unfold Room; omega) fun r v av le => ?_
    intro r0 _ _
    have wv := ou.went.inv.compared (base := u.scalar "stackTop") P (compared_of_after (P.cached ou.went.inv.good) av)
    have ov := ou.later wv (Int.le_refl _) (av.ext.scalars _ (by decide))
    have cv := wv.cost
    have lv := le r0
    have gv := (grow_rich x).trans ov.went.grow
    rw [gv.node "nodeLeft" (by simp) _ live]
    refine occurs_step ov (by omega) (by omega) (gv.holds dD) fun r w ow gw cw tw mw => ?_
    refine ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩, fun _ _ _ => ?_⟩
    · exact rest _ ((ow.flagged (x := "recursiveSeen") (by simp) 1).flagged (x := "reflexiveSeen") (by simp) 1) (by simp [cost] at *; omega) _
        (by simp [tw]) (.inr lv)
    · exact rest _ (ow.flagged (x := "recursiveSeen") (by simp) 1) (by simp [cost] at *; omega) _ (by simp [tw]) (.inr lv)
    · exact rest _ ow (by omega) _ tw.symm (.inr lv)
  · intro _ _
    have gv := (grow_rich x).trans ou.went.grow
    have lv := prop (by rwa [gp] at p1)
    rw [gv.node "nodeLeft" (by simp) _ live]
    refine occurs_step ou (by omega) (by omega) (gv.holds dD) fun r w ow gw cw tw mw => ?_
    refine ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩, fun _ _ _ => ?_⟩
    · exact rest _ ((ow.flagged (x := "recursiveSeen") (by simp) 1).flagged (x := "reflexiveSeen") (by simp) 1) (by simp [cost] at *; omega) _
        (by simp [tw]) (.inl lv)
    · exact rest _ (ow.flagged (x := "recursiveSeen") (by simp) 1) (by simp [cost] at *; omega) _ (by simp [tw]) (.inl lv)
    · exact rest _ ow (by omega) _ tw.symm (.inl lv)
/-- A state with 65 more units of fuel. They pay for the walks of all fields. -/
def wealthy (s : State) : State := { s with scalar := set s.scalar "fuel" (s.scalar "fuel" + 65) }

theorem wealthy_cost (s : State) : cost (wealthy s) = cost s + 2 ^ 38 + 2 ^ 32 := by
  simp only [cost, wealthy, set_same, set_other _ (show "walkEpoch" ≠ "fuel" by decide)]; omega

theorem wealthy_went {s base} (w : Inv R s) : Went R base (wealthy s) s := by
  refine ⟨w, ⟨fun _ _ d => den_of_arrays (s := wealthy s) (t := s) rfl d, by simp [wealthy], by simp [wealthy], fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun x h => ?_, by rw [wealthy_cost]; omega⟩
  · exact Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [wealthy, m]) ‹_›
  · have : x ≠ "fuel" := by rintro rfl; revert h; decide
    simp [wealthy, this]

/-- What the kernel knows about the constructor `k` of the family `fam` after `check_constructor_fields`. -/
structure Constructed (T : Typing R) (z : State) (L : Nat) (l0 : Level) (k : Int) (fam : Nat) (t : Term) (Hs : List (Int × Term))
    (Fs : List Term) (m : Term) (Hs' G : List (Int × Term)) : Prop where
  fields : Fielded T z L l0 t Hs Fs m Hs'
  count : z.array "constructorFields" k = Fs.length
  result : ∀ D b, m ≠ .pi D b
  widens : Widens z m G
  belongs : Belongs T z m (Hs' ++ G) fam

/-- The real function `check_constructor_fields`. -/
theorem check_fields (K : Limits R ok) (P : Comparing R) {n base s Ps Hs c ls us ns t k l0} {fam F : Nat} {Q : Int → State → Prop}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    (o : Opened R base s 0 Ps s) (df : Defines R s) (hh : Heads s Hs) (hk : Hs[fam]? = some (c, applied (.const c ls) us))
    (pc : s.array "inductiveParameters" c = us.length) (few : us.length ≤ 65535) (fewer : Ps.length ≤ 65535)
    (en : Entry s "constantType" k ns t) (pb : s.scalar "parameterBase" = base) (dl : Den s (s.scalar "familyLevel") l0)
    (room : cost s + 2 ^ 39 ≤ 2 ^ 61)
    (ready : ∀ a m, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m → T.ready 1 m ∧ ok Ps.length m ∧ Closes m)
    (field : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → ∀ Fs D b Hs' Is m,
      Fielded T (wealthy s) Ps.length l0 m0 Hs Fs (.pi D b) Hs' → Hs'.length ≤ F → Positive R (Current (wealthy s)) (Ps.length + Fs.length) D Is m →
      Sound T (wealthy s) m Hs')
    (result : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → ∀ Fs m Hs',
      Fielded T (wealthy s) Ps.length l0 m0 Hs Fs m Hs' → Hs'.length ≤ F → Sound T (wealthy s) m Hs')
    (crowd : ∀ r v, Crowded F v → Q r v)
    (h : ∀ v a m0 Fs m Hs' G, Reached R base (wealthy s) Ps v → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 →
      Constructed T (wealthy s) Ps.length l0 k fam m0 Hs Fs m Hs' G → Heads v (Hs' ++ G) → Q 0 v) :
    Runs program n "check_constructor_fields" [k, fam] s Q := by
  have w := o.went.inv
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_constructor_fields) rfl rfl ?_
    have num := w.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n4 := num.stack
    have ot := o.top
    have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
    have cz := wealthy_cost s
    have wz : Went R base (wealthy s) s := wealthy_went w
    have eq1 : ∀ x, x ≠ "fuel" → (wealthy s).scalar x = s.scalar x := fun x m => set_other _ m
    have dfz : Defines R (wealthy s) := by
      intro c v q
      obtain ⟨us, y, e, r⟩ := df c (by simpa [Visible, wealthy] using v) q
      exact ⟨us, y, e.grow ⟨fun _ _ d => den_of_arrays (s := s) (t := wealthy s) rfl d, by simp [wealthy], by simp [wealthy], fun _ _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun k => Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
          simp only [List.mem_singleton] at m; simp [wealthy, m]) k⟩ rfl rfl, r⟩
    have gw : Grow s (wealthy s) := ⟨fun _ _ d => den_of_arrays (s := s) (t := wealthy s) rfl d, by simp [wealthy], by simp [wealthy], fun _ _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun k => Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
          simp only [List.mem_singleton] at m; simp [wealthy, m]) k⟩
    have hz : Heads (wealthy s) Hs := ⟨by rw [eq1 _ (by decide)]; exact hh.count, hh.few, hh.name, fun k q => gw.holds (hh.head k q), hh.closed⟩
    have dlz : Den (wealthy s) ((wealthy s).scalar "familyLevel") l0 := by
      rw [eq1 _ (by decide)]; exact den_of_arrays (s := s) (t := wealthy s) rfl dl
    simp [f_check_constructor_fields, binary, truth]
    refine equal_levels_spec w.core.levels w.zeroed (P.cached w.good) dl (den_zero w.core.levels) n1 (by omega) fun r u cu eq => ?_
    have wu := w.compared (base := s.scalar "stackTop") P cu
    have tu : u.scalar "stackTop" = s.scalar "stackTop" := cu.scalars _ (by decide)
    have ou : Opened R base (wealthy s) 0 Ps u := (show Opened R base (wealthy s) 0 Ps s from ⟨wz, o.context, o.top⟩).later wu (Int.le_refl _) tu
    have uc := wu.cost
    have hu := hh.went wu
    refine ⟨fun r0 => ?_, fun _ => ?_⟩
    all_goals
      refine family_member_step ou (by omega) (by omega) hu hk (by rw [wu.arrays _ (by decide)]; exact pc) few
        (en.grow wu.grow (wu.arrays _ (by decide)) (wu.arrays _ (by decide))) fun x a m0 ox gx cx lk st hx => ?_
      obtain ⟨rd, lm, cm⟩ := ready a m0 lk st
      have loop := fun (f : Frame) pr f0 start => fields_loop (F := F) (f := f) K P (n := n) (base := base) (s := x) (t := m0) hs hf he dfz
        (by rw [eq1 _ (by decide)]; exact pb) dlz (by omega) (by omega) pr f0 (field a m0 lk st) start
      simp only [fieldsLoop, dropParts, f_check_constructor_fields] at loop
      refine (loop _ (by first | exact fun _ => eq r0 | (intro q; simp at q)) (by simp)
        ⟨by simp, by simpa using ox.reached, by simp, by simpa using fewer, by simpa using hx, cm, by simpa using lm, rd, hz.went ox.went, .nil⟩).mono
          fun r g y ⟨er, keep, alt⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
      have kn : g "name" = k := by rw [keep _ (by simp)]; simp
      have kf : g "family" = fam := by rw [keep _ (by simp)]; simp
      have kb : g "base" = s.scalar "stackTop" := by rw [keep _ (by simp)]; simp
      rw [kn, kf, kb]
      intro _ _ cn
      rcases alt with ⟨tag, Fs, m, Hs', b, lf⟩ | cr
      rotate_left
      · exact (crowded_keep n "match_family" (by decide) _ _ (proper_none fun k q => by cases q; decide) cr).mono fun _ v hv _ _ => crowd _ _ (hv.moved (by simp))
      rw [b.reached.arrays "constructorFields" (by decide) (by decide) (by decide), b.count] at cn
      have fw := b.few
      simp only [List.length_append] at fw
      have cb := b.paid
      have rc := rich_cost y
      refine match_family_full he b.reached.again (b.reached.defines dfz) b.heads.rich (by omega) (by omega) b.body b.closed
        (b.reached.same.sound (result a m0 lk st Fs m Hs' b.fields lf)) (fun _ q => absurd q (by decide)) fun v G i rv cv gv hv wd be mt _ mf => ?_
      obtain rfl : i = fam := by omega
      have back := rv.restore (b := s.scalar "stackTop") ot
      have cb' : cost { v with scalar := set v.scalar "stackTop" (s.scalar "stackTop") } = cost v := by simp [cost]
      exact h _ a m0 Fs m Hs' G (b.reached.chain back (by rw [cb']; omega)) lk st
        ⟨b.fields, cn.symm, fun D e q => tag (by have := b.body; rw [q] at this; cases this with | pi _ t _ _ => exact t),
          b.reached.same.widens wd, b.reached.same.belongs be⟩ (hv.went (rv.inv.lifted (c := 0) n4))
end Lanoda.Shell
