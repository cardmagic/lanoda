import Lanoda.Shell.Stage
/-! `check_inductive`: a complete group of inductive types. This file joins the loops. -/
namespace Lanoda.Shell
open Kernel
variable {R0 R1 : Setting} {T0 : Typing R0} {T1 : Typing R1} {ok0 ok1 : Nat → Term → Prop} {framed0 framed1 : List Term → Prop}
  {shared0 shared1 : List Term → Term → Prop}

/-- The state `p` after the first assignments of `check_inductive`. -/
structure Prepared (s : State) (start : Int) (types : Nat) (p : State) : Prop where
  arrays : ∀ a, a ≠ "groupNames" → p.array a = s.array a
  scalars : ∀ x, x ∉ groupCounts → p.scalar x = s.scalar x
  names : ∀ j : Nat, j < types → p.array "groupNames" j = s.array "constructorList" (start + j)
  base : p.scalar "parameterBase" = s.scalar "stackTop"
  families : p.scalar "familyCount" = 0
  original : p.scalar "originalCount" = types
  recursive : p.scalar "recursiveSeen" = 0
  reflexive : p.scalar "reflexiveSeen" = 0
  universes : p.scalar "familyUniverses" = s.array "constantLevels" (s.array "constructorList" start)
  count : p.scalar "parameterCount" = s.array "inductiveParameters" (s.array "constructorList" start)

theorem Heads.beyond {As Xs s t Hs} (h : Heads s Hs) (b : Beyond As Xs s t) (a1 : "familyHead" ∉ As) (a2 : "familyName" ∉ As) (a3 : "familyCount" ∉ Xs) : Heads t Hs :=
  ⟨by rw [b.scalars _ (by decide) a3]; exact h.count, h.few, fun k q => by rw [b.arrays _ (by decide) a2]; exact h.name k q,
    fun k q => by rw [b.arrays _ (by decide) a1]; exact b.grow.holds (h.head k q), h.closed⟩

theorem Valueless.prepared {s start types p} (h : Valueless s) (pr : Prepared s start types p) : Valueless p := by
  intro c q
  rw [pr.arrays _ (by decide), pr.scalars _ (by decide)] at q
  rw [pr.arrays _ (by decide)]
  exact h c q

/-- What the kernel knows after the headers of the constructors. The state `y` is the state before the loop for the headers. -/
structure GroupRead (T0 : Typing R0) (T1 : Typing R1) (framed1 : List Term → Prop) (shared1 : List Term → Term → Prop) (p y x : State) (base : Int) (Ps : List Term) (l0 : Level)
    (ns : List Nat) (types : Nat) (number : Nat → Nat) : Prop where
  opened : ∃ z, Opened R1 base z 0 Ps x
  defines : Defines R1 x
  before : Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y
  beyond : Beyond [] [] y x
  stage : x.scalar "currentStage" = 1
  level : Den x (x.scalar "familyLevel") l0
  universes : Names p (p.scalar "familyUniverses") ns
  count : p.scalar "parameterCount" = Ps.length
  few : Ps.length ≤ 65535
  closed : ∀ D ∈ Ps, Term.bound D = 0
  framed : framed1 Ps.reverse
  heads : Heads x (headsOf (p.array "groupNames") (ns.map .param) Ps types)
  families : ∀ j : Nat, j < types → ∃ t, FamilyRead T0 p (p.array "groupNames" j) t Ps l0
  headers : ∀ j : Nat, j < types → HeadersRead T1 shared1 y (y.array "groupNames" j) Ps (number j)

theorem check_group_start (K0 : Limits R0 ok0) (H0 : Sharing T0 ok0 framed0 shared0) (P0 : Comparing R0) (K1 : Limits R1 ok1) (H1 : Sharing T1 ok1 framed1 shared1)
    {n s ns} {start recursors : Int} {types pcount : Nat} {number : Nat → Nat} {starts : Nat → Int} {Q : Flow → Frame → State → Prop}
    (hs0 : ∀ m, SortSpec T0 m) (hf0 : ∀ m, TotalSpec R0 "reduce_full" [] m) (he0 : ∀ m, EqualSpec T0 m) (hs1 : ∀ m, SortSpec T1 m) (he1 : ∀ m, EqualSpec T1 m)
    (w : Inv R0 s) (df : Defines R0 s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 51 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (nm : Names s (s.array "constantLevels" (s.array "constructorList" start)) ns)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T0 ok0 shared0 p (p.array "groupNames" j) t)
    (carry : ∀ Ps, framed0 Ps → framed1 Ps)
    (plain : Valueless s)
    (enter : ∀ p x y Ps l0, Prepared s start types p → TypesRead T0 framed0 p (s.scalar "stackTop") pcount types x Ps l0 → Calmly R0 x y → R1.good (staged y 1) ∧ Carried R0 R1 y)
    (total : before number types ≤ 65535)
    (makers : ∀ p y, Prepared s start types p → Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y →
      y.scalar "currentStage" = 1 → ∀ j : Nat, j < types → Makers y (y.array "groupNames" j) (starts j) (number j) ∧
        ∀ i : Nat, i < number j → ∃ t, TypeSite T1 ok1 shared1 y (y.array "constructorList" (starts j + i)) t)
    (h : ∀ p y x Ps l0 (g : Frame), Prepared s start types p → 0 < types → GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      Ps.length = pcount → cost x ≤ cost s + 2 ^ 50 → g "start" = start → g "types" = types → g "recursors" = recursors → g "large" = 0 → g "" = 0 →
      Wp program n (dropParts 18 f_check_inductive.body) g x Q) {f : Frame} (f1 : f "start" = start) (f2 : f "types" = types) (f3 : f "recursors" = recursors) (f4 : f "" = 0) :
    Wp program n (dropParts 0 f_check_inductive.body) f s Q := by
  iterate 5 (refine wp_group rfl ?_; simp)
  refine wp_group (k := 5) rfl ?_
  simp [binary, truth, f2]
  intro pos
  refine wp_group (k := 6) rfl ?_
  simp
  refine wp_group (k := 7) (a := namesLoop) rfl ((names_loop (start := start) (types := types) l1 l2 (by simp [f1]) (by simp [f2]) (by simp)).mono ?_)
  rintro _ g a ⟨rfl, keep, sc, ar, gn⟩
  refine ⟨rfl, wp_group (k := 8) rfl ?_⟩
  have g0 : a.array "groupNames" 0 = s.array "constructorList" start := by simpa using gn 0 pos
  have g1 : g "types" = types := by rw [keep _ (by decide)]; simp [f2]
  have g2 : g "start" = start := by rw [keep _ (by decide)]; simp [f1]
  have g3 : g "recursors" = recursors := by rw [keep _ (by decide)]; simp [f3]
  simp [g0, g1, ar "constantLevels" (by decide), ar "inductiveParameters" (by decide), sc]
  intros
  generalize ep : ({ scalar := _, array := a.array } : State) = p
  have pr : Prepared s start types p := by
    subst ep
    exact ⟨ar, fun x m => by
      simp only [groupCounts, List.mem_cons, not_or] at m
      simp [m], gn, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  clear ep
  obtain ⟨wp, gp, cp⟩ := w.group (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars
  have dp := df.group gp (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars
  have top : p.scalar "stackTop" = s.scalar "stackTop" := pr.scalars _ (by decide)
  refine wp_group (k := 9) rfl ?_
  simp
  refine wp_group (k := 10) (a := familiesLoop) rfl ((families_loop (T := T0) (types := types) (p := pcount) K0 H0 P0 hs0 hf0 he0 wp dp top pr.base (by rw [pr.count, pc]) fp l2 pos
    (by omega) (by simp [g1]) (by simp) (sites p pr)).mono ?_)
  rintro _ g' x ⟨rfl, keep1, Ps, l0, tr⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨zx, ox⟩ := tr.opened
  have few : Ps.length ≤ 65535 := by rw [tr.count]; exact fp
  have np : Names p (p.scalar "familyUniverses") ns := by rw [pr.universes]; exact nm.grow gp
  refine wp_group (k := 11) rfl ?_
  simp
  refine parameter_levels_step ox.went.inv (ns := ns) (by rw [tr.beyond.scalars _ (by decide) (by decide)]; exact np.grow tr.beyond.grow) fun y cy hy => ?_
  have py : Valueless y := ((plain.prepared pr).beyond tr.beyond (by decide) (by decide) (by decide)).beyond cy.1.beyond (As := []) (Xs := []) (by simp) (by simp) (by simp)
  obtain ⟨gd1, more1⟩ := enter p x y Ps l0 pr tr cy
  have w1 : Inv R1 { y with scalar := set y.scalar "currentStage" 1 } := cy.1.inv.stage more1 1 gd1
  have d1 : Defines R1 { y with scalar := set y.scalar "currentStage" 1 } := Defines.stage cy.1.inv (tr.defines.went cy.1) py more1 1
  have gy := stage_grow cy.1.inv 1
  have oy := (ox.later cy.1 (Int.le_refl _) cy.2).restart w1 gy rfl (by simp)
  have b1 : Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p { y with scalar := set y.scalar "currentStage" 1 } :=
    ((tr.beyond.mono (by simp) (by simp)).trans cy.1.beyond).trans (.scalar gy (by simp))
  have cy1 := cy.1.cost
  have ec : cost { y with scalar := set y.scalar "currentStage" 1 } = cost y := by simp [cost]
  have px := tr.paid
  refine wp_group (k := 12) rfl ?_
  simp
  refine wp_group (k := 13) rfl ?_
  simp
  have k1 : g' "types" = types := by rw [keep1 _ (by decide)]; simp [g1]
  refine wp_group (k := 14) (a := headsLoop) rfl ((heads_loop (types := types) (lv := y.scalar "result") (ls := ns.map .param) oy d1
    (by rw [b1.scalars _ (by decide) (by decide), pr.base]) (by rw [b1.scalars _ (by decide) (by decide), pr.count, pc, tr.count]) ?_ l2 few tr.closed
    (gy.lists hy) (by simp) (by simp [k1]) (by simp)).mono ?_)
  · show set y.scalar "currentStage" 1 "familyCount" = 0
    rw [set_other _ (by decide), cy.1.scalars _ (by decide), tr.beyond.scalars _ (by decide) (by decide), pr.families]
  rintro _ g2' v ⟨rfl, keep2, ⟨zv, ov⟩, dv, bv, cv, hv⟩
  refine ⟨rfl, ?_⟩
  have b2 := b1.trans (bv.mono (fun _ m => m) (by simp))
  have sv : v.scalar "currentStage" = 1 := by rw [bv.scalars _ (by decide) (by decide)]; simp
  have mk := makers p v pr b2 sv
  refine wp_group (k := 15) rfl ?_
  simp
  refine wp_group (k := 16) rfl ?_
  simp
  refine wp_group (k := 17) (a := headersLoop) rfl ((headers_loop (T := T1) (types := types) (number := number) (starts := starts) K1 H1 hs1 he1 ov dv few tr.closed
    (carry _ tr.framed) (by rw [b2.scalars _ (by decide) (by decide), pr.count, pc, tr.count]) (by rw [b2.scalars _ (by decide) (by decide), pr.base])
    (by omega) total l2 (fun j hj => (mk j hj).1) (fun j hj => (mk j hj).2) ?_ (by simp)).mono ?_)
  · simp [keep2 "types" (by decide), k1]
  rintro _ g3' u ⟨rfl, keep3, su, hu⟩
  refine ⟨rfl, h p v u Ps l0 g3' pr pos ⟨su.opened, su.defines, b2, su.beyond, ?_, ?_, np, by rw [pr.count, pc, tr.count], few, tr.closed, carry _ tr.framed, ?_, tr.all, hu⟩ tr.count ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [su.beyond.scalars _ (by decide) (by simp)]; exact sv
  · have e : u.scalar "familyLevel" = x.scalar "familyLevel" := by
      rw [su.beyond.scalars _ (by decide) (by simp), bv.scalars _ (by decide) (by decide)]
      show set y.scalar "currentStage" 1 "familyLevel" = _
      rw [set_other _ (by decide), cy.1.scalars _ (by decide)]
    rw [e]
    exact (((cy.1.grow.trans gy).trans bv.grow).trans su.beyond.grow).level _ _ tr.level
  · have e : ({ y with scalar := set y.scalar "currentStage" 1 } : State).array "groupNames" = p.array "groupNames" := b1.arrays _ (by decide) (by decide)
    rw [e] at hv
    exact hv.beyond su.beyond (by simp) (by simp) (by simp)
  · have := su.paid
    omega
  · rw [keep3 _ (by decide) (by decide) (by decide)]; simp [keep2 "start" (by decide), keep1, g2]
  · rw [keep3 _ (by decide) (by decide) (by decide)]; simp [keep2 "types" (by decide), keep1, g1]
  · rw [keep3 _ (by decide) (by decide) (by decide)]; simp [keep2 "recursors" (by decide), keep1, g3]
  · rw [keep3 _ (by decide) (by decide) (by decide)]; simp
  · rw [keep3 _ (by decide) (by decide) (by decide)]; simp [keep2 "" (by decide), keep1, keep, f4]

variable {R2 : Setting} {T2 : Typing R2}

/-- What the kernel knows when it starts with `check_recursors`. The state `x` is the state after the headers, and `q` has the names of the recursors. -/
structure GroupChecked (T1 : Typing R1) (x v q : State) (base : Int) (Ps : List Term) (l0 : Level) (Hs0 Hs : List (Int × Term)) (d : Nat) (start : Int)
    (types : Nat) : Prop where
  fields : FieldsState T1 x base Ps types l0 Hs0 Hs.length 0 Hs d 0 v
  flags : ∀ j : Nat, j < types → v.array "inductiveRecursive" (v.array "groupNames" j) = v.scalar "recursiveSeen" ∧
    v.array "inductiveReflexive" (v.array "groupNames" j) = v.scalar "reflexiveSeen" ∧
    v.array "inductiveNested" (v.array "groupNames" j) = v.scalar "familyCount" - types
  beyond : Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x q
  stage : q.scalar "currentStage" = 2
  paid : cost q ≤ cost v
  steps : d ≤ 65535
  heads : Heads q Hs
  names : ∀ j : Nat, j < Hs.length → ∃ i : Nat, i < Hs.length ∧ q.array "recursorName" j = x.array "constructorList" (start + types + i) ∧
    Named q Ps.length Hs.length (x.array "constructorList" (start + types + i)) j

/-- The conditions of `eliminates_step` for the first family of the group. -/
def GateSite (T2 : Typing R2) (q : State) (Ps : List Term) (Hs : List (Int × Term)) : Prop :=
  ∃ c ls us, ∃ count : Nat, Hs[0]? = some (c, applied (.const c ls) us) ∧ q.array "inductiveParameters" c = us.length ∧ us.length ≤ 65535 ∧
    Den q (q.scalar "oneLevel") (.succ .zero) ∧ 0 ≤ q.array "inductiveConstructorCount" c ∧ q.array "inductiveIndices" c = count ∧ count ≤ 65535 ∧
    (q.array "inductiveConstructorCount" c = 1 → ∃ ns t,
      Entry q "constantType" (q.array "constructorList" (q.array "inductiveConstructorStart" c)) ns t ∧
      ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
        (∀ Fs m, Binders Ps.length m0 Fs m → (∀ D ∈ Fs, Closes D ∧ T2.ready 0 D) ∧
          ((∀ D b, m ≠ .pi D b) → ∃ p ws, applied p ws = m ∧ ws.length = count)))

theorem check_group_rest (K1 : Limits R1 ok1) (P1 : Comparing R1) (P2 : Comparing R2) {n x z base Ps l0 Hs0} {start recursors : Int} {types F M : Nat} {Q : Int → State → Prop}
    (hs1 : ∀ m, SortSpec T1 m) (hf1 : ∀ m, TotalSpec R1 "reduce_full" [] m) (he1 : ∀ m, EqualSpec T1 m) (hi1 : ∀ m, InferSpec T1 m)
    (hi2 : ∀ m, InferSpec T2 m) (hf2 : ∀ m, TotalSpec R2 "reduce_full" [] m) (o : Opened R1 base z 0 Ps x) (dx : Defines R1 x) (hh : Heads x Hs0) (pb : x.scalar "parameterBase" = base) (pn : x.scalar "parameterCount" = Ps.length)
    (og : x.scalar "originalCount" = types) (few : Ps.length ≤ 65535) (dl : Den x (x.scalar "familyLevel") l0) (room : cost x + 2 ^ 57 ≤ 2 ^ 61)
    (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535)
    (counts : ∀ c, x.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535) (small : recursors ≤ F)
    (rows : ∀ Hs k d, Expanded T1 x Ps.length types l0 Hs0 Hs k 0 d → Hs.length ≤ F → ∀ h, Hs[k]? = some h → ∃ ls us ks number count ns t,
      RowSite T1 ok1 x Ps.length h ls us ks number count ns t ∧ ∀ Hs (i : Nat) d, Expanded T1 x Ps.length types l0 Hs0 Hs k i d → i < number → Hs.length ≤ F → ∃ ns t,
        CellSite T1 ok1 x Ps.length l0 F Hs (x.array "constructorList" (ks + i)) ls us ns t)
    (plain : Valueless x)
    (enter : ∀ v Hs d, Hs.length ≤ F → d ≤ 65535 → FieldsState T1 x base Ps types l0 Hs0 Hs.length 0 Hs d 0 v → R2.good (staged v 2) ∧ Carried R1 R2 v)
    (labels : ∀ q (count : Nat), recursors = count → Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x q → ∀ i : Nat, i < count →
      ∃ t, NameSite q (q.array "constructorList" (start + types + i)) t)
    (gate : ∀ v q Hs d, GroupChecked T1 x v q base Ps l0 Hs0 Hs d start types → GateSite T2 q Ps Hs)
    (finish : ∀ v q r Hs d (large : Int), GroupChecked T1 x v q base Ps l0 Hs0 Hs d start types → Defines R2 q → Opened R2 base (rich q) 0 Ps r →
      (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) → ∀ m, Runs program m "check_recursors" [large] r fun _ e =>
        Q 0 { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") })
    {f : Frame} (f1 : f "start" = start) (f2 : f "types" = types) (f3 : f "recursors" = recursors) (f4 : f "large" = 0) (f5 : f "" = 0) :
    Wp program n (dropParts 18 f_check_inductive.body) f x fun r _ e => match r with
      | .ret v => Q v e
      | .next => Q 1 e
      | _ => True := by
  refine wp_group (k := 18) rfl ?_
  simp
  refine wp_group (k := 19) (a := fieldsGroupLoop) rfl ((fields_group_loop (T := T1) (types := types) K1 P1 hs1 hf1 he1 hi1 o dx hh pb pn few dl (by omega)
    counts size rows (by simp [f2]) (by simp) (by simp [f5])).mono ?_)
  rintro _ g v ⟨rfl, keep, ⟨Hs, d, st, hf, dn⟩ | cr⟩
  rotate_left
  · refine ⟨rfl, ?_⟩
    have c1 := cr.1
    have c2 := cr.2
    refine wp_group (k := 20) rfl ?_
    simp
    refine wp_group (k := 21) (a := flagsLoop) rfl ((flags_loop (types := types) l2 (by simp [keep "types" (by decide) (by decide) (by decide), f2]) (by simp)
      (by omega)).mono ?_)
    rintro _ g1 _ ⟨rfl, keep1, rfl, _⟩
    refine ⟨rfl, ?_⟩
    refine wp_group (k := 22) rfl ?_
    simp
    refine wp_group (k := 23) rfl ?_
    have r1 : g1 "recursors" = recursors := by rw [keep1 _ (by decide)]; simp [keep "recursors" (by decide) (by decide) (by decide), f3]
    simp [binary, truth, r1]
    intro rc
    omega
  refine ⟨rfl, ?_⟩
  have hn : Hs.length ≤ 65535 := by
    have : F ≤ F * (M + 1) := Nat.le_mul_of_pos_right F (by omega)
    omega
  obtain ⟨zv, ov⟩ := st.opened
  have hc := st.heads.count
  refine wp_group (k := 20) rfl ?_
  simp
  refine wp_group (k := 21) (a := flagsLoop) rfl ((flags_loop (types := types) l2 (by simp [keep "types" (by decide) (by decide) (by decide), f2]) (by simp)
    (by rw [hc]; omega)).mono ?_)
  rintro _ g1 _ ⟨rfl, keep1, rfl, fl⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨g2', more2⟩ := enter _ Hs d hf dn st
  rename_i v
  have w2 : Inv R2 { v with scalar := set v.scalar "currentStage" 2 } := ov.went.inv.stage more2 2 g2'
  have d2 : Defines R2 { v with scalar := set v.scalar "currentStage" 2 } := Defines.stage ov.went.inv st.defines (plain.beyond st.beyond (by decide) (by decide) (by decide)) more2 2
  have gv := stage_grow ov.went.inv 2
  have o2 := ov.restart w2 gv rfl (by simp)
  have b2 : Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x { v with scalar := set v.scalar "currentStage" 2 } :=
    (st.beyond.mono (by simp) (by simp)).trans (.scalar gv (by simp))
  have h2 : Heads { v with scalar := set v.scalar "currentStage" 2 } Hs := st.heads.beyond (.scalar gv (by simp : _ ∈ ["currentStage"]) : Beyond [] _ _ _) (by simp) (by simp) (by simp)
  refine wp_group (k := 22) rfl ?_
  simp
  refine wp_group (k := 23) rfl ?_
  have r1 : g1 "recursors" = recursors := by rw [keep1 _ (by decide)]; simp [keep "recursors" (by decide) (by decide) (by decide), f3]
  have r2 : g1 "start" = start := by rw [keep1 _ (by decide)]; simp [keep "start" (by decide) (by decide) (by decide), f1]
  have r3 : g1 "types" = types := by rw [keep1 _ (by decide)]; simp [keep "types" (by decide) (by decide) (by decide), f2]
  have r4 : g1 "large" = 0 := by rw [keep1 _ (by decide)]; simp [keep "large" (by decide) (by decide) (by decide), f4]
  simp [binary, truth, r1, hc]
  intro rc
  refine wp_group (k := 24) rfl ?_
  simp
  refine wp_group (k := 25) (a := clearLoop) rfl ((clear_loop (count := Hs.length) hn (by simp [r1, rc]) (by simp)).mono ?_)
  rintro _ g2 y ⟨rfl, keep2, sc, ar, em⟩
  refine ⟨rfl, ?_⟩
  refine wp_group (k := 26) rfl ?_
  simp
  have arg : ∀ a, a ∉ groupTables → y.array a = v.array a := fun a m => ar a (by rintro rfl; exact m (by decide))
  obtain ⟨w3, g3, c3⟩ := w2.group arg (fun a _ => congrFun sc a)
  have d3 := d2.group g3 arg (fun a _ => congrFun sc a)
  have o3 := o2.restart w3 g3 (ar _ (by decide)) (congrFun sc _)
  have b3' : Beyond ["recursorName"] [] { v with scalar := set v.scalar "currentStage" 2 } y := ⟨g3, fun a _ m => ar a (by simpa using m), fun a _ _ => congrFun sc a⟩
  have b3 := b2.trans (b3'.mono (by simp) (by simp))
  have h3 := h2.beyond b3' (by decide) (by decide) (by simp)
  have q1 : g2 "recursors" = Hs.length := by rw [keep2 _ (by decide)]; simp [r1, rc]
  have q2 : g2 "start" = start := by rw [keep2 _ (by decide)]; simp [r2]
  have q3 : g2 "types" = types := by rw [keep2 _ (by decide)]; simp [r3]
  have q4 : g2 "large" = 0 := by rw [keep2 _ (by decide)]; simp [r4]
  refine wp_group (k := 27) (a := assignLoop) rfl ((assign_loop (start := start) (types := types) (count := Hs.length) (p := Ps.length) o3 d3 l1 l2 hn
    (by rw [b3.scalars _ (by decide) (by decide)]; exact pn) few (by rw [b3.scalars _ (by decide) (by decide), og]; omega) h3.count em (labels y _ rc b3)
    (by simp [q1]) (by simp [q2]) (by simp [q3]) (by simp)).mono ?_)
  rintro _ g4 q ⟨rfl, keep4, ⟨z4, o4⟩, d4, b4', c4, a4, na⟩
  refine ⟨rfl, ?_⟩
  have b4 := b3.trans (b4'.mono (by simp) (by simp))
  have q5 : g4 "large" = 0 := by rw [keep4 _ (by decide)]; simp [q4]
  have gc : GroupChecked T1 x v q base Ps l0 Hs0 Hs d start types := ⟨st, fl, b4, by
      rw [b4'.scalars _ (by decide) (by simp), congrFun sc]; simp, by simp [cost] at c3 c4 ⊢; omega, dn, h3.beyond b4' (by decide) (by decide) (by simp), fun j hj => by
    obtain ⟨i, hi, e1, ⟨re, t, vv, vs, ho, un⟩⟩ := na j hj
    rw [b3.arrays "constructorList" (by decide) (by decide)] at e1 re ho
    refine ⟨i, hi, e1, re.of (fun a m => ?_) ?_, t, vv, vs, ?_, un⟩
    · exact (a4 a (by rintro rfl; revert m; decide)).symm
    · exact (b4'.scalars _ (by decide) (by simp)).symm
    · rw [b4'.arrays _ (by decide) (by decide)]; exact b4'.grow.holds ho⟩
  refine wp_group (k := 28) rfl ?_
  simp
  obtain ⟨c, ls, us, count, hk, e1, e2, e3, e4, e5, e6, e7⟩ := gate v q Hs d gc
  have pv := st.paid
  have ec : cost { v with scalar := set v.scalar "currentStage" 2 } = cost v := by simp [cost]
  have back : ∀ a ∈ fixedCounts, a ∉ ["familyCount", "currentStage"] → q.scalar a = x.scalar a := b4.scalars
  refine eliminates_step (T := T2) (l0 := l0) P2 hi2 hf2 ⟨.refl o4.went.inv, o4.context, o4.top⟩ d4 gc.heads hk e1 e2 few (by rw [back _ (by decide) (by decide)]; exact pb)
    (by rw [back _ (by decide) (by decide)]; exact b4.grow.level _ _ dl) e3 (by omega) e4 e5 e6 e7 (fun r or => ?_) fun r or la => ?_
  all_goals
    simp
    refine wp_group (k := 29) rfl ?_
    simp [q5]
  · refine (finish v q r Hs d 0 gc d4 or (.inl rfl) n).mono fun _ e he => ?_
    refine wp_group (k := 30) rfl ?_
    simp
    simp only [dropParts, f_check_inductive, wp_ret]
    exact he
  · refine (finish v q r Hs d 1 gc d4 or (.inr ⟨rfl, la⟩) n).mono fun _ e he => ?_
    refine wp_group (k := 30) rfl ?_
    simp
    simp only [dropParts, f_check_inductive, wp_ret]
    exact he

/-- The real function `check_inductive`. The settings `R0`, `R1` and `R2` are for the three stages: before the group, with the families visible, and with
the constructors visible. The condition `finish` is for `check_recursors`, and `check_recursors_step` proves its result. -/
theorem check_inductive_step (K0 : Limits R0 ok0) (H0 : Sharing T0 ok0 framed0 shared0) (P0 : Comparing R0) (K1 : Limits R1 ok1) (H1 : Sharing T1 ok1 framed1 shared1)
    (P1 : Comparing R1) (P2 : Comparing R2) {n s ns} {start recursors : Int} {types pcount F M : Nat} {number : Nat → Nat} {starts : Nat → Int} {Q : Int → State → Prop}
    (hs0 : ∀ m, SortSpec T0 m) (hf0 : ∀ m, TotalSpec R0 "reduce_full" [] m) (he0 : ∀ m, EqualSpec T0 m)
    (hs1 : ∀ m, SortSpec T1 m) (hf1 : ∀ m, TotalSpec R1 "reduce_full" [] m) (he1 : ∀ m, EqualSpec T1 m) (hi1 : ∀ m, InferSpec T1 m)
    (hi2 : ∀ m, InferSpec T2 m) (hf2 : ∀ m, TotalSpec R2 "reduce_full" [] m) (w : Inv R0 s) (df : Defines R0 s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 58 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (nm : Names s (s.array "constantLevels" (s.array "constructorList" start)) ns)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T0 ok0 shared0 p (p.array "groupNames" j) t)
    (carry : ∀ Ps, framed0 Ps → framed1 Ps)
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535) (small : recursors ≤ F)
    (plain : Valueless s)
    (enter1 : ∀ p x y Ps l0, Prepared s start types p → TypesRead T0 framed0 p (s.scalar "stackTop") pcount types x Ps l0 → Calmly R0 x y → R1.good (staged y 1) ∧ Carried R0 R1 y)
    (total : before number types ≤ 65535)
    (makers : ∀ p y, Prepared s start types p → Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y →
      y.scalar "currentStage" = 1 → ∀ j : Nat, j < types → Makers y (y.array "groupNames" j) (starts j) (number j) ∧
        ∀ i : Nat, i < number j → ∃ t, TypeSite T1 ok1 shared1 y (y.array "constructorList" (starts j + i)) t)
    (later : ∀ p y x Ps l0, 0 < types → Prepared s start types p → GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      (∀ Hs k d, Expanded T1 x Ps.length types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs k 0 d → Hs.length ≤ F → ∀ h, Hs[k]? = some h →
        ∃ ls us ks number count ns' t, RowSite T1 ok1 x Ps.length h ls us ks number count ns' t ∧ ∀ Hs (i : Nat) d,
          Expanded T1 x Ps.length types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs k i d → i < number → Hs.length ≤ F →
          ∃ ns' t, CellSite T1 ok1 x Ps.length l0 F Hs (x.array "constructorList" (ks + i)) ls us ns' t) ∧
      (∀ v Hs d, Hs.length ≤ F → d ≤ 65535 → FieldsState T1 x (s.scalar "stackTop") Ps types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs.length 0 Hs d 0 v →
        R2.good (staged v 2) ∧ Carried R1 R2 v) ∧
      (∀ q (count : Nat), recursors = count → Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x q → ∀ i : Nat, i < count →
        ∃ t, NameSite q (q.array "constructorList" (start + types + i)) t) ∧
      (∀ v q Hs d, GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types → GateSite T2 q Ps Hs))
    (finish : ∀ p y x v q r Ps l0 Hs d (large : Int), 0 < types → Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number → cost x ≤ cost s + 2 ^ 50 →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types → Defines R2 q →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) → ∀ m,
      Runs program m "check_recursors" [large] r fun _ e => Q 0 { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") }) :
    Runs program n "check_inductive" [start, types, recursors] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_inductive) rfl rfl ?_
    refine check_group_start (T0 := T0) (T1 := T1) (recursors := recursors) (starts := starts) K0 H0 P0 K1 H1 hs0 hf0 he0 hs1 he1 w df l1 l2 (by omega) pc fp nm sites carry plain enter1 total makers
      (fun p y x Ps l0 g pr pos gr cn cx g1 g2 g3 g4 g5 => ?_) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨rows, enter2, labels, gate⟩ := later p y x Ps l0 pos pr gr
    obtain ⟨zx, ox⟩ := gr.opened
    have pick : ∀ a ∈ fixedCounts, a ∉ ["familyLevel", "familyCount", "currentStage"] → x.scalar a = p.scalar a := fun a m q =>
      (gr.beyond.scalars a m (by simp)).trans (gr.before.scalars a m q)
    have countsX : ∀ c, x.array "inductiveConstructorCount" c ≤ (M : Int) := fun c => by
      rw [gr.beyond.arrays _ (by decide) (by simp), gr.before.arrays _ (by decide) (by decide), pr.arrays _ (by decide)]
      exact counts c
    exact check_group_rest (T1 := T1) (T2 := T2) K1 P1 P2 hs1 hf1 he1 hi1 hi2 hf2 ox gr.defines gr.heads (by rw [pick _ (by decide) (by decide), pr.base])
      (by rw [pick _ (by decide) (by decide), gr.count]) (by rw [pick _ (by decide) (by decide), pr.original]) gr.few gr.level (by omega) l1 l2 countsX size small rows
      (((plain.prepared pr).beyond gr.before (by decide) (by decide) (by decide)).beyond gr.beyond (by simp) (by simp) (by simp)) enter2 labels gate
      (fun v q r Hs d large a b c e m => finish p y x v q r Ps l0 Hs d large pos pr gr cx a b c e m) g1 g2 g3 g4 g5
end Lanoda.Shell
