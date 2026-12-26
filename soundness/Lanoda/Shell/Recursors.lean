import Lanoda.Shell.Rules
/-! The loops of `check_recursors`. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The conditions for the type `t` of the family `c` in each context that has the parameters. -/
structure FamilySite (ok : Nat → Term → Prop) (z : State) (L : Nat) (c : Int) (ls : List Level) (us : List Term) (ns : List Nat) (t : Term)
    (count : Nat) : Prop where
  parameters : z.array "inductiveParameters" c = us.length
  few : us.length ≤ 65535
  indices : z.array "inductiveIndices" c = count
  small : count ≤ 65535
  entry : Entry z "constantType" c ns t
  ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧ ∀ N, L ≤ N → ok N m0

/-- The motives `Ms` for the first families of the table. They come after the context `Ts`. -/
inductive Motives (R : Setting) (z : State) (Hs : List (Int × Term)) (l : Level) (Ts : List Term) : List Term → Prop
  | nil : Motives R z Hs l Ts []
  | snoc {Ms c ls us ns t a m0 Is m} : Motives R z Hs l Ts Ms → Hs[Ms.length]? = some (c, applied (.const c ls) us) →
      Entry z "constantType" c ns t → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → z.array "inductiveIndices" c = Is.length →
      Unrolls R (Ts ++ Ms).length m0 Is m → Motives R z Hs l Ts (Ms ++ [motiveType (Ts ++ Ms).length Is (applied (.const c ls) us) l])

/-- The loop of `check_recursors` for the motives. -/
def motivesLoop : Stmt := match dropParts 13 f_check_recursors.body with
  | .seq l _ => l
  | _ => .skip

theorem motives_loop {n base z s Ts Hs l} {f : Frame} (K : Limits R ok) (hf : ∀ m, TotalSpec R "reduce_full" [] m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 36 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads z Hs) (dl : Den z (z.scalar "eliminationLevel") l) (ff : f "family" = 0)
    (site : ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite ok z Ts.length h.1 ls us ns t count) :
    Wp program n motivesLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "family" → g y = f y) ∧ ∃ Ms, Ms.length = Hs.length ∧
      Opened R base z 0 (Ts ++ Ms) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 18 * Hs.length ∧ (Ts ++ Ms).length ≤ 65535 ∧ Motives R z Hs l Ts Ms := by
  simp only [motivesLoop, dropParts, f_check_recursors]
  refine wp_loop (fun g x => (∀ y, y ≠ "family" → g y = f y) ∧ ∃ Ms : List Term, g "family" = Ms.length ∧ Ms.length ≤ Hs.length ∧
      Opened R base z 0 (Ts ++ Ms) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 18 * Ms.length ∧ (Ts ++ Ms).length ≤ 65535 ∧ Motives R z Hs l Ts Ms)
    ⟨fun _ _ => rfl, [], by simpa using ff, by simp, by simpa using o, .refl s, by simp, by simpa using few, .nil⟩ ?_
  rintro p g x _ ⟨keep, Ms, gi, le, ox, gx, cx, fx, mo⟩
  have fx' := fx
  simp only [List.length_append] at fx'
  have fc : x.scalar "familyCount" = Hs.length := by rw [ox.went.scalars _ (by decide)]; exact hh.count
  simp [binary, truth, gi, fc]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · have e : Ms.length = Hs.length := by omega
    exact ⟨by simpa using keep, Ms, e, ox, gx, by rw [← e]; simpa using cx, fx', mo⟩
  obtain ⟨ls, us, ns, t, count, sh, st⟩ := site Hs[Ms.length] (List.getElem_mem lt)
  have hk : Hs[Ms.length]? = some (Hs[Ms.length].1, applied (.const Hs[Ms.length].1 ls) us) := by
    rw [List.getElem?_eq_getElem lt, ← sh]
  refine push_motive_step (count := count) (l := l) K hf ox dz pb (by omega) zn fx (hh.went ox.went) hk (by rw [ox.went.arrays _ (by decide)]; exact st.parameters) st.few
    (by rw [ox.went.arrays _ (by decide)]; exact st.indices) st.small (st.entry.grow ox.went.grow (ox.went.arrays _ (by decide)) (ox.went.arrays _ (by decide)))
    (by rw [ox.went.scalars _ (by decide)]; exact ox.went.grow.level _ _ dl) (fun a m0 lk sp => ⟨(st.ready a m0 lk sp).1, (st.ready a m0 lk sp).2 _ (by simp)⟩)
    fun v a m0 Is m li lk sp un ov gv cv fv => ?_
  have sm := st.small
  rw [wrap_small (by omega) (by omega)]
  simp only [List.length_append, List.length_singleton] at fv
  exact ⟨fun y q => by rw [set_other _ q]; exact keep y q, Ms ++ [_], by simp, by simp; omega, by simpa using ov, gx.trans gv, by simp; omega, by simp; omega,
    mo.snoc hk st.entry lk sp (by rw [st.indices, li]) un⟩

/-- The constructors of the family `c` in the list of constructors. -/
structure Makers (z : State) (c : Int) (ks : Int) (count : Nat) : Prop where
  start : z.array "inductiveConstructorStart" c = ks
  total : z.array "inductiveConstructorCount" c = count
  low : 0 ≤ ks ∧ ks ≤ 2 ^ 40
  small : count ≤ 65535

/-- The conditions for the type `t` of the constructor `k` in each context that has the parameters and the motives. -/
structure MakerSite (T : Typing R) (ok : Nat → Term → Prop) (z : State) (Hs : List (Int × Term)) (L : Nat) (k : Int) (ls : List Level) (us : List Term)
    (ns : List Nat) (t : Term) : Prop where
  entry : Entry z "constantType" k ns t
  ready : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
    ∀ N, L ≤ N → ∀ Fs m, Binders N m0 Fs m → ∀ D ∈ Fs, Fitting T ok z Hs (N + Fs.length) D

/-- The minor premises `Ns` for the constructors of the first `fam` families, and for the first `j` constructors of the next family. They come
after the context `Ts`, and the motives are the variables of `Ts` from `P`. -/
inductive Minors (T : Typing R) (z : State) (Hs : List (Int × Term)) (P : Nat) (Ts : List Term) : Nat → Nat → List Term → Prop
  | nil : Minors T z Hs P Ts 0 0 []
  | next {fam j Ns h} : Minors T z Hs P Ts fam j Ns → Hs[fam]? = some h → z.array "inductiveConstructorCount" h.1 = j → Minors T z Hs P Ts (fam + 1) 0 Ns
  | snoc {fam j Ns c ls us ns t a m0 Fs m Hy p ws M k} : Minors T z Hs P Ts fam j Ns → Hs[fam]? = some (c, applied (.const c ls) us) →
      z.array "constructorList" (z.array "inductiveConstructorStart" c + j) = k → Entry z "constantType" k ns t → Ts[P + fam]? = some M →
      Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders (Ts ++ Ns).length m0 Fs m → (∀ D b, m ≠ .pi D b) →
      Premises T z Hs P (Ts ++ Ns) Fs Fs.length Hy → applied p ws = m → z.array "inductiveIndices" c = ws.length →
      Minors T z Hs P Ts fam (j + 1) (Ns ++ [minorType (Ts ++ Ns).length Fs Hy ws us (.free (P + fam) M) k ls])

/-- The outer loop of `check_recursors` for the minor premises. -/
def minorsLoop : Stmt := match dropParts 16 f_check_recursors.body with
  | .seq l _ => l
  | _ => .skip

/-- The inner loop: the constructors of one family. -/
def familyMinorsLoop : Stmt := match minorsLoop with
  | .loop _ (.seq _ (.seq _ l)) _ => l
  | _ => .skip

theorem family_minors_loop {n base z s Ts Hs Ns c ls us ks} {fam count number P : Nat} {f : Frame} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 (Ts ++ Ns) s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 37 * (65535 - Ns.length) + 2 ^ 39 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : (Ts ++ Ns).length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "motiveBase" = base + P)
    (room : P + Hs.length ≤ Ts.length) (hk : Hs[fam]? = some (c, applied (.const c ls) us)) (pc : z.array "inductiveParameters" c = us.length)
    (fu : us.length ≤ 65535) (ic : z.array "inductiveIndices" c = count) (small : count ≤ 65535) (mk : Makers z c ks number)
    (site : ∀ i : Nat, i < number → ∃ ns t, MakerSite T ok z Hs Ts.length (z.array "constructorList" (ks + i)) ls us ns t)
    (mi : Minors T z Hs P Ts fam 0 Ns) (ff : f "family" = fam) (fo : f "owner" = c) (fi : f "index" = 0) :
    Wp program n familyMinorsLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → g y = f y) ∧ ∃ Ns', Opened R base z 0 (Ts ++ Ns') x ∧ Grow s x ∧
      Ns.length ≤ Ns'.length ∧ cost x ≤ cost s + 2 ^ 37 * (Ns'.length - Ns.length) ∧ (Ts ++ Ns').length ≤ 65535 ∧ Minors T z Hs P Ts fam number Ns' := by
  simp only [familyMinorsLoop, minorsLoop, dropParts, f_check_recursors]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → g y = f y) ∧ ∃ (j : Nat) (Ns' : List Term), g "index" = j ∧ j ≤ number ∧ Opened R base z 0 (Ts ++ Ns') x ∧
      Grow s x ∧ Ns.length ≤ Ns'.length ∧ cost x ≤ cost s + 2 ^ 37 * (Ns'.length - Ns.length) ∧ (Ts ++ Ns').length ≤ 65535 ∧ Minors T z Hs P Ts fam j Ns')
    ⟨fun _ _ => rfl, 0, Ns, by simpa using fi, by omega, o, .refl s, by omega, by omega, few, mi⟩ ?_
  rintro p g x _ ⟨keep, j, Ns', gi, le, ox, gx, ln, cx, fx, mo⟩
  have g1 : g "family" = fam := by rw [keep _ (by decide)]; exact ff
  have g2 : g "owner" = c := by rw [keep _ (by decide)]; exact fo
  have fx' := fx
  have few' := few
  simp only [List.length_append] at fx' few'
  have l1 := mk.low
  have l2 := mk.small
  have old : ∀ a ∈ fixedNames, x.array a = z.array a := fun a q => ox.went.arrays a q
  simp [binary, truth, gi, g1, g2, old "inductiveConstructorCount" (by decide), old "inductiveConstructorStart" (by decide),
    old "constructorList" (by decide), mk.start, mk.total]
  intros
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : j = number := by omega
    exact ⟨by simpa using keep, Ns', ox, gx, ln, by simpa using cx, fx', mo⟩
  obtain ⟨ns, t, st⟩ := site j lt
  obtain ⟨lf, _⟩ := List.getElem?_eq_some_iff.1 hk
  have hM : Ts[P + fam]? = some Ts[P + fam] := List.getElem?_eq_getElem (by omega)
  rw [wrap_small (n := ks + j) (by omega) (by omega), wrap_small (n := (j : Int) + 1) (by omega) (by omega)]
  intros
  refine push_minor_step (P := P) (count := count) (M := Ts[P + fam]) F ox pb (by omega) zn fx hh sh mb (by simp; omega) hk
    (by rw [List.getElem?_append_left (by omega)]; exact hM) (by rw [old _ (by decide)]; exact pc) fu (by rw [old _ (by decide)]; exact ic) small
    (st.entry.grow ox.went.grow (old _ (by decide)) (old _ (by decide)))
    (fun a m0 lk sp => ⟨(st.ready a m0 lk sp).1, fun Fs m bi D mD => by
      have := (st.ready a m0 lk sp).2 (Ts ++ Ns').length (by simp) Fs m bi D mD
      simpa [Nat.add_assoc] using this⟩)
    fun v a m0 Fs m Hy q ws lk sp bi np pr wh lw ov gv cv fv => ?_
  simp only [List.length_append, List.length_singleton] at fv
  exact ⟨fun y q => by rw [set_other _ q]; exact keep y q, j + 1, by omega, by omega, Ns' ++ [_], by simpa using ov, gx.trans gv, by simp; omega,
    by simp; omega, by simp; omega, mo.snoc hk (by rw [mk.start]) st.entry hM lk sp bi np pr wh (by rw [ic, lw])⟩

/-- The conditions for the constructors of the family `h`. -/
structure GroupSite (T : Typing R) (ok : Nat → Term → Prop) (z : State) (Hs : List (Int × Term)) (L : Nat) (h : Int × Term) (ls : List Level)
    (us : List Term) (ks : Int) (number count : Nat) : Prop where
  head : h.2 = applied (.const h.1 ls) us
  parameters : z.array "inductiveParameters" h.1 = us.length
  few : us.length ≤ 65535
  indices : z.array "inductiveIndices" h.1 = count
  small : count ≤ 65535
  makers : Makers z h.1 ks number
  site : ∀ i : Nat, i < number → ∃ ns t, MakerSite T ok z Hs L (z.array "constructorList" (ks + i)) ls us ns t

theorem minors_loop {n base z s Ts Hs} {P : Nat} {f : Frame} (F : ∀ m, ReopenSpec T ok base z Hs m)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 37 * 65535 + 2 ^ 39 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "motiveBase" = base + P)
    (room : P + Hs.length ≤ Ts.length) (site : ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T ok z Hs Ts.length h ls us ks number count)
    (ff : f "family" = 0) :
    Wp program n minorsLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → g y = f y) ∧ ∃ Ns,
      Opened R base z 0 (Ts ++ Ns) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 37 * Ns.length ∧ (Ts ++ Ns).length ≤ 65535 ∧
      Minors T z Hs P Ts Hs.length 0 Ns := by
  simp only [minorsLoop, dropParts, f_check_recursors]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "family" → g y = f y) ∧ ∃ (j : Nat) (Ns : List Term), g "family" = j ∧ j ≤ Hs.length ∧
      Opened R base z 0 (Ts ++ Ns) x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 37 * Ns.length ∧ (Ts ++ Ns).length ≤ 65535 ∧ Minors T z Hs P Ts j 0 Ns)
    ⟨fun _ _ _ _ => rfl, 0, [], by simpa using ff, by omega, by simpa using o, .refl s, by simp, by simpa using few, .nil⟩ ?_
  rintro p g x _ ⟨keep, j, Ns, gi, le, ox, gx, cx, fx, mo⟩
  have fx' := fx
  simp only [List.length_append] at fx'
  have fc : x.scalar "familyCount" = Hs.length := by rw [ox.went.scalars _ (by decide)]; exact hh.count
  simp [binary, truth, gi, fc]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : j = Hs.length := by omega
    exact ⟨by simpa using keep, Ns, ox, gx, by simpa using cx, fx', mo⟩
  have lt : j < Hs.length := by omega
  obtain ⟨ls, us, ks, number, count, st⟩ := site Hs[j] (List.getElem_mem lt)
  have hk : Hs[j]? = some (Hs[j].1, applied (.const Hs[j].1 ls) us) := by rw [List.getElem?_eq_getElem lt, ← st.head]
  have nm : x.array "familyName" j = Hs[j].1 := by rw [ox.went.arrays _ (by decide)]; exact hh.name j lt
  rw [nm]
  intros
  have loop := fun (f : Frame) ff fo fi => family_minors_loop (n := p) (f := f) F ox pb (by omega) zn fx hh sh mb room hk st.parameters st.few st.indices
    st.small st.makers st.site mo ff fo fi
  simp only [familyMinorsLoop, minorsLoop, dropParts, f_check_recursors] at loop
  refine (loop _ (by simpa using gi) (by simp) (by simp)).mono fun r g' x' ⟨er, keep', Ns', ox', gx', ln, cx', fx', mo'⟩ => ?_
  subst er
  have g1 : g' "family" = j := by rw [keep' _ (by decide)]; simpa using gi
  simp only [g1]
  rw [wrap_small (by omega) (by omega)]
  refine ⟨fun y q1 q2 q3 => ?_, j + 1, by omega, by omega, Ns', ox', gx.trans gx', by omega, by simpa using fx',
    mo'.next (List.getElem?_eq_getElem lt) st.makers.total⟩
  rw [set_other _ q3, keep' _ q1]
  simp [q1, q2]
  exact keep y q1 q2 q3

/-- The conditions for the recursor `r` of the family `h`. Its motive is the variable `p` of the context `Ts`, with the type `M`. -/
structure RecursorSite (T : Typing R) (ok : Nat → Term → Prop) (z : State) (Ts : List Term) (h : Int × Term) (r : Int) (ls : List Level)
    (us : List Term) (ns : List Nat) (t : Term) (count p : Nat) (M : Term) (rn : List Nat) (rt : Term) : Prop where
  head : h.2 = applied (.const h.1 ls) us
  family : FamilySite ok z Ts.length h.1 ls us ns t count
  motive : Ts[p]? = some M
  entry : Entry z "constantType" r rn rt
  kind : z.array "constantKind" r = 8
  closed : Closes rt
  ready : T.ready 1 rt
  pair : ∀ a m0 Is m l, Is.length = count → Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Unrolls R Ts.length m0 Is m →
    T.typed 1 rt (.sort l) → Closes (recursorType Ts Is (applied (.const h.1 ls) us) p M) ∧
      T.both (recursorType Ts Is (applied (.const h.1 ls) us) p M) rt

/-- The type `rt` of the recursor `r` agrees with the type that the kernel builds for the family `c`. -/
structure RecursorGood (T : Typing R) (z : State) (Ts : List Term) (c r : Int) (ls : List Level) (us : List Term) (ns : List Nat) (t : Term)
    (p : Nat) (M : Term) (rn : List Nat) (rt a m0 : Term) (Is : List Term) (m : Term) (l : Level) (names singleton minors : Int) : Prop where
  names : z.array "constantLevels" r = names
  singleton : z.array "recursorSingleton" r = singleton
  counts : Counts z r c minors
  family : FamilyOf z r c
  source : Entry z "constantType" c ns t
  motive : Ts[p]? = some M
  entry : Entry z "constantType" r rn rt
  like : Like a (t.instLevels (assign ns ls))
  strip : Strip a us.reverse m0
  indices : z.array "inductiveIndices" c = Is.length
  binders : Unrolls R Ts.length m0 Is m
  sort : T.typed 1 rt (.sort l)
  agrees : recursorType Ts Is (applied (.const c ls) us) p M = rt ∨ T.same (recursorType Ts Is (applied (.const c ls) us) p M) rt

/-- The types of the recursors of the first `k` families agree with the types that the kernel builds. -/
def TypesDone (T : Typing R) (z : State) (Ts : List Term) (Hs : List (Int × Term)) (P : Nat) (names singleton minors : Int) (k : Nat) : Prop :=
  ∀ (j : Nat) h, j < k → Hs[j]? = some h → ∃ ls us ns t M rn rt a m0 Is m l, h.2 = applied (.const h.1 ls) us ∧
    RecursorGood T z Ts h.1 (z.array "recursorName" j) ls us ns t (P + j) M rn rt a m0 Is m l names singleton minors

/-- The loop of `check_recursors` for the types of the recursors. -/
def typesLoop : Stmt := match dropParts 20 f_check_recursors.body with
  | .seq l _ => l
  | _ => .skip

theorem types_loop {n base z s Ts Hs} {P : Nat} {names singleton minors : Int} {f : Frame} (K : Limits R ok) (E : Families R)
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 36 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hh : Heads z Hs) (mb : z.scalar "motiveBase" = base + P)
    (room : P + Hs.length ≤ Ts.length)
    (site : ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
      RecursorSite T ok z Ts h (z.array "recursorName" j) ls us ns t count (P + j) M rn rt)
    (ff : f "family" = 0) (fn : f "names" = names) (fs : f "singleton" = singleton) (fm : f "minors" = minors) :
    Wp program n typesLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "first" → y ≠ "family" → g y = f y) ∧
      Opened R base z 0 Ts x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 18 * Hs.length ∧
      TypesDone T z Ts Hs P names singleton minors Hs.length := by
  simp only [typesLoop, dropParts, f_check_recursors]
  refine wp_loop (fun g x => (∀ y, y ≠ "first" → y ≠ "family" → g y = f y) ∧ ∃ j : Nat, g "family" = j ∧ j ≤ Hs.length ∧
      Opened R base z 0 Ts x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 18 * j ∧
      TypesDone T z Ts Hs P names singleton minors j)
    ⟨fun _ _ _ => rfl, 0, by simpa using ff, by omega, o, .refl s, by simp, fun i _ q => absurd q (by omega)⟩ ?_
  rintro p g x _ ⟨keep, j, gi, le, ox, gx, cx, all⟩
  have g1 : g "names" = names := by rw [keep _ (by decide) (by decide)]; exact fn
  have g2 : g "singleton" = singleton := by rw [keep _ (by decide) (by decide)]; exact fs
  have g3 : g "minors" = minors := by rw [keep _ (by decide) (by decide)]; exact fm
  have old : ∀ a ∈ fixedNames, x.array a = z.array a := fun a q => ox.went.arrays a q
  have fc : x.scalar "familyCount" = Hs.length := by rw [ox.went.scalars _ (by decide)]; exact hh.count
  simp [binary, truth, gi, fc, g1, g2, g3, old "recursorName" (by decide), old "constantLevels" (by decide), old "recursorSingleton" (by decide)]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : j = Hs.length := by omega
    exact ⟨by simpa using keep, ox, gx, by simpa using cx, all⟩
  have lt : j < Hs.length := by omega
  intros
  have en : z.array "constantLevels" (z.array "recursorName" j) = names := by assumption
  have es : z.array "recursorSingleton" (z.array "recursorName" j) = singleton := by assumption
  obtain ⟨ls, us, ns, t, count, M, rn, rt, st⟩ := site j Hs[j] (List.getElem?_eq_getElem lt)
  have hk : Hs[j]? = some (Hs[j].1, applied (.const Hs[j].1 ls) us) := by rw [List.getElem?_eq_getElem lt, ← st.head]
  have fa := st.family
  refine check_recursor_type_step (T := T) (count := count) (p := P + j) K E hf hs he ox dz pb (by omega) zn few (hh.went ox.went) hk
    (by rw [old _ (by decide)]; exact fa.parameters) fa.few (by rw [old _ (by decide)]; exact fa.indices) fa.small
    (fa.entry.grow ox.went.grow (old _ (by decide)) (old _ (by decide)))
    (fun a m0 lk sp => ⟨(fa.ready a m0 lk sp).1, (fa.ready a m0 lk sp).2 _ (Nat.le_refl _)⟩)
    (by rw [ox.went.scalars _ (by decide), mb]; omega) st.motive
    (by rw [old "recursorName" (by decide)]; exact st.entry.grow ox.went.grow (old _ (by decide)) (old _ (by decide)))
    (by rw [old "recursorName" (by decide), old "constantKind" (by decide)]; exact st.kind) st.closed st.ready st.pair
    fun v a m0 Is m l li lk sp un ov gv cv ct ty eq fam' => ?_
  rw [wrap_small (by omega) (by omega)]
  rw [old "recursorName" (by decide)] at ct fam'
  refine ⟨fun y q1 q2 => by rw [set_other _ q2, set_other _ q1]; exact keep y q1 q2, j + 1, by omega, by omega, ov, gx.trans gv, by omega,
    fun i h li' hi => ?_⟩
  by_cases q : i = j
  · subst q
    rw [List.getElem?_eq_getElem lt] at hi
    injection hi with hi
    subst hi
    refine ⟨ls, us, ns, t, M, rn, rt, a, m0, Is, m, l, st.head, en, es, ⟨?_, ?_, ?_, ?_, ?_⟩, fam'.back ov.went st.entry, fa.entry, st.motive, st.entry, lk, sp,
      by rw [fa.indices, li], un, ty, eq⟩
    · have := ct.parameters; rwa [old _ (by decide), ox.went.scalars _ (by decide)] at this
    · have := ct.indices; rwa [old _ (by decide), old _ (by decide)] at this
    · have := ct.motives; rwa [old _ (by decide), ox.went.scalars _ (by decide)] at this
    · have := ct.minors; rwa [old _ (by decide)] at this
    · have := ct.rules; rwa [old _ (by decide), old _ (by decide)] at this
  · exact all i h (by omega) hi

/-- The number of constructors before the family `j`. -/
def before (number : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => before number j + number j

theorem before_le {number : Nat → Nat} {i j} (h : i ≤ j) : before number i ≤ before number j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The conditions for the rules of the recursor `r` of the family `h`. The minor premises start at the variable `P`. -/
structure RulesSite (T : Typing R) (ok : Nat → Term → Prop) (A : Nat → Term → Term → Prop) (z : State) (Ts : List Term) (Hs : List (Int × Term))
    (h : Int × Term) (r : Int) (ls rls : List Level) (us : List Term) (rs ks : Int) (count P : Nat) : Prop where
  head : h.2 = applied (.const h.1 ls) us
  parameters : z.array "inductiveParameters" h.1 = us.length
  few : us.length ≤ 65535
  makers : Makers z h.1 ks count
  start : z.array "recursorRuleStart" r = rs
  low : 0 ≤ rs ∧ rs ≤ 2 ^ 40
  site : ∀ i : Nat, i < count → ∃ ns t rv M, RuleSite T ok A z Ts Hs ls rls us (rs + i) (z.array "constructorList" (ks + i)) (P + i) ns t rv M

/-- The rules of the recursors of the first `k` families agree with the rules that the kernel builds. -/
def RulesDone (T : Typing R) (z : State) (Ts : List Term) (Hs : List (Int × Term)) (P : Nat) (number : Nat → Nat) (rls : List Level) (k : Nat) : Prop :=
  ∀ (j : Nat) h, j < k → Hs[j]? = some h → ∃ ls us rs ks, h.2 = applied (.const h.1 ls) us ∧
    z.array "recursorRuleStart" (z.array "recursorName" j) = rs ∧ Makers z h.1 ks (number j) ∧ ∀ i : Nat, i < number j → ∃ ns t rv M a m0 Fs m cs,
      RuleGood T z Ts Hs ls rls us (rs + i) (z.array "constructorList" (ks + i)) (P + before number j + i) ns t rv M a m0 Fs m cs

/-- The loop of `check_recursors` for the rules. -/
def rulesLoop : Stmt := match dropParts 23 f_check_recursors.body with
  | .seq l _ => l
  | _ => .skip

theorem rules_loop {A : Nat → Term → Term → Prop} {n base z s Ts Hs lv rls} {P : Nat} {number : Nat → Nat} {f : Frame}
    (F : ∀ m, ReopenSpec T ok base z Hs m) (C : RulePairs T A) (he : ∀ m, EqualSpec T m) (hi : ∀ m, InferSpec T m) (dz : Defines R z)
    (o : Opened R base z 0 Ts s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 54 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (few : Ts.length ≤ 65535) (hh : Heads z Hs) (sh : Shaped Hs) (mb : z.scalar "minorBase" = base + P) (hl : Lists s lv rls)
    (room : before number Hs.length ≤ 65535) (short : Hs.length ≤ 65535)
    (site : ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us rs ks,
      RulesSite T ok A z Ts Hs h (z.array "recursorName" j) ls rls us rs ks (number j) (P + before number j))
    (ff : f "family" = 0) (fi : f "index" = 0) (fl : f "levels" = lv) :
    Wp program n rulesLoop f s fun r _ x => r = .next ∧ Opened R base z 0 Ts x ∧ Grow s x ∧
      RulesDone T z Ts Hs P number rls Hs.length := by
  simp only [rulesLoop, dropParts, f_check_recursors]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → y ≠ "family" → g y = f y) ∧ ∃ j : Nat, g "family" = j ∧ g "index" = before number j ∧ j ≤ Hs.length ∧
      Opened R base z 0 Ts x ∧ Grow s x ∧ cost x ≤ cost s + 2 ^ 37 * before number j ∧
      RulesDone T z Ts Hs P number rls j)
    ⟨fun _ _ _ => rfl, 0, by simpa using ff, by simpa [before] using fi, by omega, o, .refl s, by simp [before], fun i _ q => absurd q (by omega)⟩ ?_
  rintro p g x _ ⟨keep, j, gf, gi, le, ox, gx, cx, all⟩
  have g1 : g "levels" = lv := by rw [keep _ (by decide) (by decide)]; exact fl
  have old : ∀ a ∈ fixedNames, x.array a = z.array a := fun a q => ox.went.arrays a q
  have fc : x.scalar "familyCount" = Hs.length := by rw [ox.went.scalars _ (by decide)]; exact hh.count
  simp [binary, truth, gf, gi, fc, g1]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : j = Hs.length := by omega
    exact ⟨ox, gx, all⟩
  have lt : j < Hs.length := by omega
  obtain ⟨ls, us, rs, ks, st⟩ := site j Hs[j] (List.getElem?_eq_getElem lt)
  have hk : Hs[j]? = some (Hs[j].1, applied (.const Hs[j].1 ls) us) := by rw [List.getElem?_eq_getElem lt, ← st.head]
  have b1 : before number (j + 1) ≤ before number Hs.length := before_le lt
  simp only [before] at b1
  have mk := st.makers
  refine check_recursor_rules_step (P := P + before number j) (count := number j) F C he hi dz ox pb (by omega) zn few hh sh hk (by omega) st.parameters st.few
    (gx.lists hl) rfl mk.total mk.small st.start mk.start st.low mk.low (by omega) st.site fun v ov gv cv al => ?_
  have nm : v.array "familyName" j = Hs[j].1 := by rw [ov.went.arrays _ (by decide)]; exact hh.name j lt
  rw [nm, ov.went.arrays "inductiveConstructorCount" (by decide), mk.total, wrap_small (n := (before number j : Int) + number j) (by omega) (by omega),
    wrap_small (by omega) (by omega)]
  intros
  refine ⟨fun y q1 q2 => by rw [set_other _ q2, set_other _ q1]; exact keep y q1 q2, j + 1, by omega, by simp [before], by omega, ov, gx.trans gv,
    by simp only [before]; omega, fun i h li' hi' => ?_⟩
  by_cases q : i = j
  · subst q
    rw [List.getElem?_eq_getElem lt] at hi'
    injection hi' with hi'
    subst hi'
    exact ⟨ls, us, rs, ks, st.head, st.start, mk, al⟩
  · exact all i h (by omega) hi'
end Lanoda.Shell
