import Lanoda.Shell.Group
import Lanoda.Shell.Crowd
/-! The loop of `check_inductive` for the fields of the constructors. It can add families to the table while it runs. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

theorem Same.fielded {z z' L l0 t Hs Fs m Hs'} (h : Same z z') (a : Fielded T z' L l0 t Hs Fs m Hs') : Fielded T z L l0 t Hs Fs m Hs' := by
  induction a with
  | nil => exact .nil
  | snoc _ ty le al ih =>
    refine .snoc ih ty le ?_
    rcases al with ⟨e, q⟩ | ⟨Is, m, k, w, po, b⟩
    · exact .inl ⟨e, h.current ▸ q⟩
    · exact .inr ⟨Is, m, k, h.widens w, h.current ▸ po, h.belongs b⟩

theorem Same.constructed {z z' L l0 k fam t Hs Fs m Hs' G} (h : Same z z') (a : Constructed T z' L l0 k fam t Hs Fs m Hs' G) :
    Constructed T z L l0 k fam t Hs Fs m Hs' G :=
  ⟨h.fielded a.fields, by rw [← h.arrays "constructorFields" (by decide) (by decide) (by decide)]; exact a.count, a.result, h.widens a.widens, h.belongs a.belongs⟩

theorem Beyond.same {s x} (b : Beyond ["familyHead", "familyName"] ["familyCount"] s x) : Same s (wealthy x) :=
  ⟨fun a m p q => b.arrays a m (by simp [p, q]), fun a m p => by
    have : a ≠ "fuel" := by rintro rfl; revert m; decide
    rw [← b.scalars a m (by simpa using p)]; simp [wealthy, this]⟩

theorem wealthy_up (x : State) : Grow x (wealthy x) :=
  ⟨fun _ _ d => den_of_arrays (s := x) (t := wealthy x) rfl d, by simp [wealthy], by simp [wealthy], fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ => Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [wealthy, m]) ‹_›⟩

theorem Defines.wealthy {x} (d : Defines R x) : Defines R (wealthy x) := by
  intro c v q
  obtain ⟨us, y, e, r⟩ := d c (by simpa [Visible, Shell.wealthy] using v) q
  exact ⟨us, y, e.grow (wealthy_up x) rfl rfl, r⟩

theorem Reached.beyond {base x Ts v} (o : Reached R base (Shell.wealthy x) Ts v) : Beyond ["familyHead", "familyName"] ["familyCount"] x v :=
  ⟨(wealthy_up x).trans o.grow, fun a m q => by simp at q; exact o.arrays a m q.1 q.2, fun a m q => by
    have : a ≠ "fuel" := by rintro rfl; revert m; decide
    rw [o.scalars a m (by simpa using q)]; simp [Shell.wealthy, this]⟩

theorem Fielded.extends {z L l0 t Hs Fs m Hs'} (a : Fielded T z L l0 t Hs Fs m Hs') : ∃ G, Hs' = Hs ++ G := by
  induction a with
  | nil => exact ⟨[], by simp⟩
  | snoc _ _ _ _ ih => obtain ⟨G, rfl⟩ := ih; exact ⟨_, List.append_assoc _ _ _⟩

/-- What the kernel knows about a family `c` that a nested type adds. Its universe is equal to the universe `l0` of the group. -/
structure NestedRead (T : Typing R) (s : State) (L : Nat) (l0 : Level) (c : Int) (ls : List Level) (us : List Term) : Prop where
  shape : ∃ ns t a m0 Is m l, Entry s "constantType" c ns t ∧ Like a (t.instLevels (assign ns ls)) ∧ Strip a us.reverse m0 ∧
    s.array "inductiveIndices" c = Is.length ∧ Unrolls R L m0 Is m ∧ R m (.sort l) ∧ l.Equiv l0 ∧ ¬m.Mentions (Current s) ∧ ∀ D ∈ Is, ¬D.Mentions (Current s)
  typed : ∃ A, T.typed 1 (applied (.const c ls) us) A

def fieldsGroupLoop : Stmt := firstPart (dropParts 19 f_check_inductive.body)
/-- The check of a family that a nested type adds. -/
def nestedPart : Stmt := match fieldsGroupLoop with
  | .loop _ (.seq _ (.seq a _)) _ => a
  | _ => .skip

theorem nested_part (K : Limits R ok) (P : Comparing R) {n base s x Ps Hs c ls us ns t l0} {k types count : Nat} {f : Frame}
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (hi : ∀ m, InferSpec T m) (o : Opened R base x 0 Ps x) (dx : Defines R x)
    (pb : x.scalar "parameterBase" = base) (pn : x.scalar "parameterCount" = Ps.length) (few : Ps.length ≤ 65535) (room : cost x + 2 ^ 39 ≤ 2 ^ 61)
    (hh : Heads x Hs) (hk : Hs[k]? = some (c, applied (.const c ls) us)) (pc : x.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535)
    (ic : x.array "inductiveIndices" c = count) (small : count ≤ 65535) (bx : Beyond ["familyHead", "familyName"] ["familyCount"] s x)
    (en : Entry s "constantType" c ns t) (dl : Den x (x.scalar "familyLevel") l0)
    (ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok Ps.length m0) (rd : T.ready 1 (applied (.const c ls) us))
    (f1 : f "family" = k) (f2 : f "types" = types) :
    Wp program n nestedPart f x fun r g y => r = .next ∧ g = f ∧ Opened R base (wealthy x) 0 Ps y ∧ (types ≤ k → NestedRead T s Ps.length l0 c ls us) := by
  have ow : Opened R base (wealthy x) 0 Ps x := ⟨wealthy_went o.went.inv, o.context, o.top⟩
  have cw := wealthy_cost x
  have ot := o.top
  have eq1 : ∀ y, y ≠ "fuel" → (wealthy x).scalar y = x.scalar y := fun y m => set_other _ m
  have dz : Defines R (wealthy x) := dx.wealthy
  have cur : Current (wealthy x) = Current s := bx.same.current
  have ex : Entry x "constantType" c ns t := en.grow bx.grow (bx.arrays _ (by decide) (by decide)) (bx.arrays _ (by decide) (by decide))
  simp [nestedPart, fieldsGroupLoop, firstPart, dropParts, f_check_inductive, binary, truth, f1, f2]
  refine ⟨fun ge => ?_, fun lt => ⟨ow, fun q => absurd q (by omega)⟩⟩
  refine open_nested_indices_step K hf ow dz (by rw [eq1 _ (by decide)]; exact pb) (by omega) (by omega) few hh hk pc fu ic small ex ready
    fun v a m0 Is m li ov gv cv fv lk st un hm cm lm nm nd => ?_
  refine hf n ov.went.inv (dz.went ov.went) hm cm (K.able lm) fun u m' wu tu hu ru cu => ?_
  have ou := ov.later wu (Int.le_refl _) tu
  intro _ _ tag
  obtain ⟨l, rfl, dl'⟩ := hu.sort_of tag
  have num := ou.went.inv.numbers
  have c1 := num.cost
  have c2 := num.epoch
  have gu : Grow x u := gv.trans wu.grow
  have cc : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have fl : u.scalar "familyLevel" = x.scalar "familyLevel" := by rw [ou.went.scalars _ (by decide), eq1 _ (by decide)]
  intros
  refine equal_levels_spec ou.went.inv.core.levels ou.went.inv.zeroed (P.cached ou.went.inv.good) dl' (by rw [fl]; exact gu.level _ _ dl) num.fuel (by omega)
    fun r y cy eq => ?_
  intro r0
  have wy := ou.went.inv.compared (base := u.scalar "stackTop") P cy
  have oy := ou.later wy (Int.le_refl _) (cy.scalars _ (by decide))
  have pb' : y.scalar "parameterBase" = base := by rw [oy.went.scalars _ (by decide), eq1 _ (by decide)]; exact pb
  have pn' : y.scalar "parameterCount" = Ps.length := by rw [oy.went.scalars _ (by decide), eq1 _ (by decide)]; exact pn
  have rg := oy.context.range
  rw [pb', pn', wrap_small (by omega) (by omega)]
  have ob := oy.restore (b := base + Ps.length) rfl
  have wr := (soft_near oy.went.inv.core oy.went.inv.tables (near_top y (base + Ps.length))).grow
  intros
  obtain ⟨lh, eh⟩ := List.getElem?_eq_some_iff.1 hk
  have hd := gu.holds (hh.head k lh)
  rw [eh] at hd
  have ah : y.array "familyHead" k = x.array "familyHead" k := by rw [oy.went.arrays _ (by decide)]; rfl
  rw [ah]
  have wc := wy.cost
  have cl : Closes (applied (.const c ls) us) := by have := hh.closed _ (List.getElem_mem lh); rwa [eh] at this
  refine hi n ob.went.inv (dz.went ob.went) (wr.holds (wy.grow.holds hd)) cl rd fun e A we te _ ty _ => ?_
  exact ⟨ob.later we (Int.le_refl _) te, fun _ => ⟨⟨ns, t, a, m0, Is, m, l, en, lk, st, by rw [← bx.arrays _ (by decide) (by decide), ic, li], un, ru, eq r0, cur ▸ nm, fun D q => cur ▸ nd D q⟩, A, ty⟩⟩

/-- The history of the loop. The table is `Hs`, and the kernel accepted the families before `k` and the first `i` constructors of the family `k`.
The number `d` counts the steps. -/
inductive Expanded (T : Typing R) (s : State) (L types : Nat) (l0 : Level) (Hs0 : List (Int × Term)) : List (Int × Term) → Nat → Nat → Nat → Prop
  | start : Expanded T s L types l0 Hs0 Hs0 0 0 0
  | constructor {Hs k i d c ls us ns t a m0 Fs m Hs' G} : Expanded T s L types l0 Hs0 Hs k i d → Hs[k]? = some (c, applied (.const c ls) us) →
      (i : Int) < s.array "inductiveConstructorCount" c →
      Entry s "constantType" (s.array "constructorList" (s.array "inductiveConstructorStart" c + i)) ns t → Like a (t.instLevels (assign ns ls)) →
      Strip a us.reverse m0 → Constructed T s L l0 (s.array "constructorList" (s.array "inductiveConstructorStart" c + i)) k m0 Hs Fs m Hs' G →
      Expanded T s L types l0 Hs0 (Hs' ++ G) k (i + 1) (d + 1)
  | next {Hs k i d c ls us} : Expanded T s L types l0 Hs0 Hs k i d → Hs[k]? = some (c, applied (.const c ls) us) → s.array "inductiveConstructorCount" c = i →
      (types ≤ k → NestedRead T s L l0 c ls us) → Expanded T s L types l0 Hs0 Hs (k + 1) 0 (d + 1)

/-- The conditions for the family `h` of the table. -/
structure RowSite (T : Typing R) (ok : Nat → Term → Prop) (s : State) (L : Nat) (h : Int × Term) (ls : List Level) (us : List Term) (ks : Int)
    (number count : Nat) (ns : List Nat) (t : Term) : Prop where
  head : h.2 = applied (.const h.1 ls) us
  parameters : s.array "inductiveParameters" h.1 = us.length
  few : us.length ≤ 65535
  indices : s.array "inductiveIndices" h.1 = count
  small : count ≤ 65535
  makers : Makers s h.1 ks number
  entry : Entry s "constantType" h.1 ns t
  ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ok L m0
  typed : T.ready 1 h.2

/-- The conditions for the type `t` of a constructor of a family with the levels `ls` and the parameters `us`. The table is `Hs`. -/
structure CellSite (T : Typing R) (ok : Nat → Term → Prop) (s : State) (L : Nat) (l0 : Level) (F : Nat) (Hs : List (Int × Term)) (k : Int) (ls : List Level)
    (us : List Term) (ns : List Nat) (t : Term) : Prop where
  entry : Entry s "constantType" k ns t
  ready : ∀ a m, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m → T.ready 1 m ∧ ok L m ∧ Closes m
  field : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → ∀ Fs D b Hs' Is m,
    Fielded T s L l0 m0 Hs Fs (.pi D b) Hs' → Hs'.length ≤ F → Positive R (Current s) (L + Fs.length) D Is m → Sound T s m Hs'
  result : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → ∀ Fs m Hs', Fielded T s L l0 m0 Hs Fs m Hs' → Hs'.length ≤ F → Sound T s m Hs'

/-- The state of the loop. -/
structure FieldsState (T : Typing R) (s : State) (base : Int) (Ps : List Term) (types : Nat) (l0 : Level) (Hs0 : List (Int × Term)) (k i : Nat)
    (Hs : List (Int × Term)) (d : Nat) (extra : Int) (x : State) : Prop where
  opened : ∃ z, Opened R base z 0 Ps x
  defines : Defines R x
  beyond : Beyond ["familyHead", "familyName"] ["familyCount"] s x
  paid : cost x ≤ cost s + 2 ^ 40 * d + extra
  heads : Heads x Hs
  history : Expanded T s Ps.length types l0 Hs0 Hs k i d

/-- The loop over the constructors of one family. -/
def ownFieldsLoop : Stmt := match fieldsGroupLoop with
  | .loop _ (.seq _ (.seq _ (.seq _ l))) _ => l
  | _ => .skip

/-- The number of steps in a history, when each family has at most `M` constructors. -/
theorem Expanded.steps {s L types l0 Hs0 Hs k i d} {M : Nat} (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int))
    (h : Expanded T s L types l0 Hs0 Hs k i d) : d ≤ k * (M + 1) + i ∧ i ≤ M := by
  induction h with
  | start => simp
  | constructor _ _ lt _ _ _ _ ih => exact ⟨by omega, by have := Int.lt_of_lt_of_le lt (counts _); omega⟩
  | next _ _ _ _ ih =>
    refine ⟨?_, by omega⟩
    have e : ∀ a b : Nat, (a + 1) * b = a * b + b := fun a b => Nat.succ_mul a b
    rw [e]
    omega
theorem own_fields_loop (K : Limits R ok) (P : Comparing R) {n s base Ps l0 Hs0 x0 Hs1 c ls us ks} {types k number d1 F M : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    (st : FieldsState T s base Ps types l0 Hs0 k 0 Hs1 d1 (2 ^ 39) x0) (pb : s.scalar "parameterBase" = base) (few : Ps.length ≤ 65535)
    (dl : Den s (s.scalar "familyLevel") l0) (room : cost s + 2 ^ 56 ≤ 2 ^ 61) (hk : Hs1[k]? = some (c, applied (.const c ls) us))
    (pc : s.array "inductiveParameters" c = us.length) (fu : us.length ≤ 65535) (mk : Makers s c ks number)
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535) (kf : k ≤ F)
    (site : ∀ Hs (i : Nat) d, Expanded T s Ps.length types l0 Hs0 Hs k i d → i < number → Hs.length ≤ F → ∃ ns t,
      CellSite T ok s Ps.length l0 F Hs (s.array "constructorList" (ks + i)) ls us ns t)
    (f1 : f "owner" = c) (f2 : f "family" = k) (f3 : f "index" = 0) (f0 : f "" = 0) :
    Wp program n ownFieldsLoop f x0 fun r g x => r = .next ∧ (∀ y, y ≠ "index" → g y = f y) ∧ ((∃ Hs d, FieldsState T s base Ps types l0 Hs0 k number Hs d (2 ^ 39) x ∧
      Hs[k]? = some (c, applied (.const c ls) us)) ∨ Crowded F x) := by
  simp only [ownFieldsLoop, fieldsGroupLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop_or (fun g x => (∀ y, y ≠ "index" → g y = f y) ∧ ((∃ i : Nat, g "index" = i ∧ i ≤ number ∧ ∃ Hs d, FieldsState T s base Ps types l0 Hs0 k i Hs d (2 ^ 39) x ∧
      Hs[k]? = some (c, applied (.const c ls) us)) ∨ Crowded F x))
    (fun g x => (∀ y, y ≠ "index" → g y = f y) ∧ Crowded F x) ⟨fun _ _ => rfl, .inl ⟨0, by simpa using f3, by omega, Hs1, d1, st, hk⟩⟩ ?_ ?_
  · rintro m g x ⟨keep, cr⟩ r g' u e
    refine ⟨(exec_quiet (ys := []) m _ (by decide) e).1, fun y q => ?_, .inr (wp_crowded [] cr (by decide +kernel) (by decide) (by rw [keep _ (by decide)]; exact f0) _ _ _ e).2.2⟩
    rw [(exec_quiet (ys := [y]) m _ (by simp [Stmt.quiet, Ne.symm q]) e).2 y (by simp)]
    exact keep y q
  rintro m g x _ ⟨keep, ⟨i, gi, le, Hs, d, st, hk⟩ | cr⟩
  rotate_left
  · exact .inl ⟨keep, cr⟩
  have hc := st.heads.count
  have hw := st.heads.few
  by_cases big : F < Hs.length
  · exact .inl ⟨keep, by rw [hc]; omega, by rw [hc]; omega⟩
  refine .inr ?_
  have g1 : g "owner" = c := by rw [keep _ (by decide)]; exact f1
  have g2 : g "family" = k := by rw [keep _ (by decide)]; exact f2
  have bx := st.beyond
  have old : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → x.array a = s.array a := fun a q p1 p2 => bx.arrays a q (by simp [p1, p2])
  have l1 := mk.low
  have l2 := mk.small
  simp [binary, truth, gi, g1, g2, old "inductiveConstructorCount" (by decide) (by decide) (by decide), old "inductiveConstructorStart" (by decide) (by decide) (by decide),
    old "constructorList" (by decide) (by decide) (by decide), mk.start, mk.total]
  intros
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : i = number := by omega
    exact ⟨by simpa using keep, .inl ⟨Hs, ⟨d, st⟩, hk⟩⟩
  rw [wrap_small (n := ks + i) (by omega) (by omega), wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
  intros
  obtain ⟨ns, t, si⟩ := site Hs i d st.history lt (by omega)
  have dn : d ≤ 65535 := by
    have a := st.history.steps counts
    have b := Nat.mul_le_mul_right (M + 1) kf
    omega
  obtain ⟨z, ox⟩ := st.opened
  have cx := st.paid
  have sm := bx.same
  have wc := wealthy_cost x
  refine check_fields (T := T) (F := F) K P hs hf he ⟨.refl ox.went.inv, ox.context, ox.top⟩ st.defines st.heads hk (by rw [old _ (by decide) (by decide) (by decide)]; exact pc) fu few
    (si.entry.grow bx.grow (bx.arrays _ (by decide) (by decide)) (bx.arrays _ (by decide) (by decide))) (by rw [bx.scalars _ (by decide) (by decide)]; exact pb)
    (by rw [bx.scalars _ (by decide) (by decide)]; exact bx.grow.level _ _ dl) (by omega) si.ready
    (fun a m0 q1 q2 Fs D b Hs' Is m a1 a3 a2 => sm.sound (si.field a m0 q1 q2 Fs D b Hs' Is m (sm.fielded a1) a3 (sm.current ▸ a2)))
    (fun a m0 q1 q2 Fs m Hs' a1 a3 => sm.sound (si.result a m0 q1 q2 Fs m Hs' (sm.fielded a1) a3))
    (fun _ v cr => ⟨fun y q => by rw [set_other _ q]; exact keep y q, .inr cr⟩) fun v a m0 Fs m Hs' G re lk sp cn hv => ?_
  have vc := re.cost
  obtain ⟨E, rfl⟩ := cn.fields.extends
  refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, .inl ⟨i + 1, by omega, by omega, Hs ++ E ++ G, ⟨d + 1, ⟨_, re.again⟩,
    (re.defines st.defines.wealthy).went (rich_went (base := base) re.inv), bx.trans re.beyond, by omega, hv, ?_⟩, ?_⟩⟩
  · have := st.history.constructor hk (by rw [mk.total]; omega) (by rw [mk.start]; exact si.entry) lk sp (by rw [mk.start]; exact sm.constructed cn)
    exact this
  · obtain ⟨lh, eh⟩ := List.getElem?_eq_some_iff.1 hk
    rw [List.append_assoc, List.getElem?_append_left lh]; exact hk

theorem wp_then {n a b f s} {Q : Flow → Frame → State → Prop} (h : Wp program n a f s fun r g x => r = .next ∧ Wp program n b g x Q) :
    Wp program n (.seq a b) f s Q := by
  rw [wp_seq]
  exact h.mono fun r g x ⟨e, w⟩ => ⟨fun _ => w, fun q => absurd e q⟩

theorem fields_group_loop (K : Limits R ok) (P : Comparing R) {n s base z Ps l0 Hs0} {types F M : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m) (hi : ∀ m, InferSpec T m)
    (o : Opened R base z 0 Ps s) (df : Defines R s) (hh : Heads s Hs0) (pb : s.scalar "parameterBase" = base) (pn : s.scalar "parameterCount" = Ps.length)
    (few : Ps.length ≤ 65535) (dl : Den s (s.scalar "familyLevel") l0) (room : cost s + 2 ^ 56 ≤ 2 ^ 61)
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (rows : ∀ Hs k d, Expanded T s Ps.length types l0 Hs0 Hs k 0 d → Hs.length ≤ F → ∀ h, Hs[k]? = some h → ∃ ls us ks number count ns t,
      RowSite T ok s Ps.length h ls us ks number count ns t ∧ ∀ Hs (i : Nat) d, Expanded T s Ps.length types l0 Hs0 Hs k i d → i < number → Hs.length ≤ F → ∃ ns t,
        CellSite T ok s Ps.length l0 F Hs (s.array "constructorList" (ks + i)) ls us ns t)
    (f1 : f "types" = types) (f2 : f "family" = 0) (f3 : f "" = 0) :
    Wp program n fieldsGroupLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → g y = f y) ∧
      ((∃ Hs d, FieldsState T s base Ps types l0 Hs0 Hs.length 0 Hs d 0 x ∧ Hs.length ≤ F ∧ d ≤ 65535) ∨ Crowded F x) := by
  simp only [fieldsGroupLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop_or (fun g x => (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → g y = f y) ∧ ((∃ k : Nat, g "family" = k ∧ ∃ Hs d, k ≤ Hs.length ∧
      FieldsState T s base Ps types l0 Hs0 k 0 Hs d 0 x) ∨ Crowded F x))
    (fun g x => (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → g y = f y) ∧ Crowded F x)
    ⟨fun _ _ _ _ => rfl, .inl ⟨0, by simpa using f2, Hs0, 0, by omega, ⟨z, o⟩, df, .refl s, by simp, hh, .start⟩⟩ ?_ ?_
  · rintro m g x ⟨keep, cr⟩ r g' u e
    refine ⟨(exec_quiet (ys := []) m _ (by decide) e).1, fun y q1 q2 q3 => ?_, .inr (wp_crowded [] cr (by decide +kernel) (by decide) (by rw [keep _ (by decide) (by decide) (by decide)]; exact f3) _ _ _ e).2.2⟩
    rw [(exec_quiet (ys := [y]) m _ (by simp [Stmt.quiet, Ne.symm q1, Ne.symm q2, Ne.symm q3]) e).2 y (by simp)]
    exact keep y q1 q2 q3
  rintro m g x _ ⟨keep, ⟨k, gi, Hs, d, le, st⟩ | cr⟩
  rotate_left
  · exact .inl ⟨keep, cr⟩
  have g1 : g "types" = types := by rw [keep _ (by decide) (by decide) (by decide)]; exact f1
  have bx := st.beyond
  have hc := st.heads.count
  have hw := st.heads.few
  by_cases big : F < Hs.length
  · exact .inl ⟨keep, by rw [hc]; omega, by rw [hc]; omega⟩
  refine .inr ?_
  have dn : d ≤ 65535 := by
    have a := st.history.steps counts
    have b := Nat.mul_le_mul_right (M + 1) (show k ≤ F by omega)
    omega
  simp [binary, truth, gi, hc, -wp_seq]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = Hs.length := by omega
    exact ⟨by simpa using keep, .inl ⟨Hs, d, st, by omega, dn⟩⟩
  have lt : k < Hs.length := by omega
  obtain ⟨ls, us, ks, number, count, ns, t, row, cells⟩ := rows Hs k d st.history (by omega) Hs[k] (List.getElem?_eq_getElem lt)
  have hk : Hs[k]? = some (Hs[k].1, applied (.const Hs[k].1 ls) us) := by rw [List.getElem?_eq_getElem lt, ← row.head]
  have rt := row.typed
  rw [row.head] at rt
  obtain ⟨zx, ox⟩ := st.opened
  have cx := st.paid
  have old : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → x.array a = s.array a := fun a q p1 p2 => bx.arrays a q (by simp [p1, p2])
  have pick : ∀ a ∈ fixedCounts, a ≠ "familyCount" → x.scalar a = s.scalar a := fun a q p => bx.scalars a q (by simpa using p)
  refine wp_then ?_
  simp [gi, st.heads.name k lt, -wp_seq]
  intros
  refine wp_then ((nested_part (T := T) (types := types) K P hf hi ⟨.refl ox.went.inv, ox.context, ox.top⟩ st.defines (by rw [pick _ (by decide) (by decide)]; exact pb)
    (by rw [pick _ (by decide) (by decide)]; exact pn) few (by omega) st.heads hk (by rw [old _ (by decide) (by decide) (by decide)]; exact row.parameters) row.few
    (by rw [old _ (by decide) (by decide) (by decide)]; exact row.indices) row.small
    bx row.entry
    (by rw [pick _ (by decide) (by decide)]; exact bx.grow.level _ _ dl) row.ready rt (by simpa using gi) (by simpa using g1)).mono ?_)
  rintro _ _ y ⟨rfl, rfl, oy, ne⟩
  refine ⟨rfl, wp_then ?_⟩
  simp [-wp_loop]
  have wc := wealthy_cost x
  have yc := oy.went.cost
  have st' : FieldsState T s base Ps types l0 Hs0 k 0 Hs d (2 ^ 39) y := ⟨⟨_, oy⟩, st.defines.wealthy.went oy.went, bx.trans oy.reached.beyond, by omega,
    ⟨by rw [oy.went.scalars _ (by decide)]; simpa [wealthy] using hc, hw,
      fun i q => by rw [oy.went.arrays _ (by decide)]; exact st.heads.name i q, fun i q => by
        rw [oy.went.arrays _ (by decide)]; exact ((wealthy_up x).trans oy.went.grow).holds (st.heads.head i q), st.heads.closed⟩, st.history⟩
  have loop := fun (f : Frame) f1 f2 f3 f0 => own_fields_loop (n := m) (f := f) (T := T) K P hs hf he st' pb few dl room hk row.parameters row.few row.makers counts size (show k ≤ F by omega) cells f1 f2 f3 f0
  simp only [ownFieldsLoop, fieldsGroupLoop, firstPart, dropParts, f_check_inductive] at loop
  refine (loop _ (by simp) (by simpa using gi) (by simp) (by simp [keep _ (show "" ≠ "index" by decide) (by decide) (by decide), f3])).mono fun r g' v ⟨er, keep', alt⟩ => ?_
  subst er
  have g3 : g' "family" = k := by rw [keep' _ (by decide)]; simpa using gi
  simp only [g3]
  rw [wrap_small (by omega) (by omega)]
  have kept : ∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → set g' "family" ((k : Int) + 1) y = f y := fun y q1 q2 q3 => by
    rw [set_other _ q3, keep' _ q1]
    simp [q1, q2]
    exact keep y q1 q2 q3
  rcases alt with ⟨Hs', d', sv, hk'⟩ | cr
  rotate_left
  · exact ⟨kept, .inr cr⟩
  have pv := sv.paid
  exact ⟨kept, .inl ⟨k + 1, by omega, Hs', (List.getElem?_eq_some_iff.1 hk').1, d' + 1, sv.opened, sv.defines, sv.beyond, by omega, sv.heads,
    sv.history.next hk' row.makers.total ne⟩⟩
end Lanoda.Shell
