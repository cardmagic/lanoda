import Lanoda.Shell.Inductive
/-! `check_inductive` together with `check_recursors`. -/
namespace Lanoda.Shell
open Kernel
variable {R0 R1 R2 R3 : Setting} {T0 : Typing R0} {T1 : Typing R1} {T2 : Typing R2} {T3 : Typing R3} {ok0 ok1 ok2 : Nat → Term → Prop}
  {framed0 framed1 : List Term → Prop} {shared0 shared1 : List Term → Term → Prop}

/-- Each family that the loop finished is a constant with its levels and its parameters. -/
theorem Expanded.shaped {T : Typing R} {s L types l0 Hs0 Hs k i d} (h : Expanded T s L types l0 Hs0 Hs k i d) :
    ∀ j < k, ∃ c ls us, Hs[j]? = some (c, applied (.const c ls) us) := by
  induction h with
  | start => intro j q; omega
  | constructor _ _ _ _ _ _ cn ih =>
    intro j q
    obtain ⟨c, ls, us, e⟩ := ih j q
    obtain ⟨E, rfl⟩ := cn.fields.extends
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨c, ls, us, by rw [List.append_assoc, List.getElem?_append_left lt]; exact e⟩
  | next _ hk _ _ ih =>
    intro j q
    rcases Nat.lt_succ_iff_lt_or_eq.1 q with q | rfl
    · exact ih j q
    · exact ⟨_, _, _, hk⟩

theorem Expanded.finished {T : Typing R} {s L types l0 Hs0 Hs i d} (h : Expanded T s L types l0 Hs0 Hs Hs.length i d) : Shaped Hs := by
  intro x m
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
  obtain ⟨c, ls, us, e⟩ := h.shaped j lt
  rw [List.getElem?_eq_getElem lt] at e
  exact ⟨ls, us, by rw [Option.some.inj e]⟩

/-- The conditions of `check_recursors_step` for the state `r` before the recursors. -/
structure RecursorsReady (T2 : Typing R2) (T3 : Typing R3) (ok : Nat → Term → Prop) (A : Nat → Term → Term → Prop) (r : State) (base : Int) (Ps : List Term)
    (Hs : List (Int × Term)) (l0 : Level) (large names : Int) (ns : List Nat) (number : Nat → Nat) : Prop where
  universes : Names r names ns
  total : before number Hs.length ≤ 65535
  enter : NamesFit r large names → R2.good (activated r large names)
  families : ∀ z, Since r z → ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite ok z Ps.length h.1 ls us ns t count
  makers : ∀ z1 z2 Ms, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms → (∀ m, ReopenSpec T2 ok base z2 Hs m) ∧
    ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T2 ok z2 Hs (Ps ++ Ms).length h ls us ks number count
  types : NamesFit r large names → ∀ z1 z2 Ms Ns, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms → Minors T2 z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns →
    ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
      RecursorSite T2 ok z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt
  visible : NamesFit r large names → ∀ z1 z2 Ms Ns singleton x, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms →
    Minors T2 z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → TypesDone T2 z2 (Ps ++ Ms ++ Ns) Hs Ps.length names singleton Ns.length Hs.length →
    Opened R2 base z2 0 (Ps ++ Ms ++ Ns) x →
    R3.good (staged x 3) ∧ Carried R2 R3 x
  rules : NamesFit r large names → ∀ z1 z2 z3 Ms Ns singleton, TypesMade T2 r z1 z2 z3 base Hs (eliminationOf large ns) l0 Ps Ms Ns names singleton → Defines R3 z3 →
    (∀ m, ReopenSpec T3 ok base z3 Hs m) ∧ ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us rs ks,
      RulesSite T3 ok A z3 (Ps ++ Ms ++ Ns) Hs h (z3.array "recursorName" j) ls (ns.map .param) us rs ks (number j) ((Ps ++ Ms).length + before number j)

/-- What the kernel proved about the recursors of the group. -/
structure RecursorsMade (T2 : Typing R2) (T3 : Typing R3) (r : State) (base : Int) (Ps : List Term) (Hs : List (Int × Term)) (l0 : Level) (large names : Int)
    (ns : List Nat) (number : Nat → Nat) (e : State) : Prop where
  made : ∃ z1 z2 z3 Ms Ns singleton, NamesFit r large names ∧ TypesMade T2 r z1 z2 z3 base Hs (eliminationOf large ns) l0 Ps Ms Ns names singleton ∧
    Opened R3 base z3 0 (Ps ++ Ms ++ Ns) e ∧ RulesDone T3 z3 (Ps ++ Ms ++ Ns) Hs (Ps ++ Ms).length number (ns.map .param) Hs.length

theorem recursors_finish {A : Nat → Term → Term → Prop} (K : Limits R2 ok2) (E : Families R2) (P : Comparing R2)
    (hf : ∀ m, TotalSpec R2 "reduce_full" [] m) (hs : ∀ m, SortSpec T2 m) (he : ∀ m, EqualSpec T2 m)
    (C3 : RulePairs T3 A) (he3 : ∀ m, EqualSpec T3 m) (hi3 : ∀ m, InferSpec T3 m) {n x v q r base Ps l0 Hs0 Hs d start types ns number} {large : Int}
    {Q : Int → State → Prop} (plain : Valueless x) (dq : Defines R2 q)
    (g : GroupChecked T1 x v q base Ps l0 Hs0 Hs d start types) (o : Opened R2 base (rich q) 0 Ps r)
    (pb : x.scalar "parameterBase" = base) (few : Ps.length ≤ 65535) (dl : Den x (x.scalar "familyLevel") l0) (dn : d ≤ 65535) (room : cost x + 2 ^ 59 ≤ 2 ^ 61)
    (c : RecursorsReady T2 T3 ok2 A r base Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns number)
    (h : ∀ e, RecursorsMade T2 T3 r base Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns number e → Q 0 e) :
    Runs program n "check_recursors" [large] r Q := by
  have bq : Beyond [] [] q r := (beyond_rich q).trans o.went.beyond
  have pv := g.fields.paid
  have pq := g.paid
  have pr := o.went.cost
  rw [rich_cost] at pr
  have plainR : Valueless r := (plain.beyond g.beyond (by decide) (by decide) (by decide)).beyond bq (by simp) (by simp) (by simp)
  have sr : Since q r := ⟨bq.grow, fun a m => bq.arrays a m (by simp), fun a m _ => bq.scalars a m (by simp)⟩
  have dr : Defines R2 r := dq.since (plain.beyond g.beyond (by decide) (by decide) (by decide)) sr
  have seen : NamesFit r large (r.array "constantLevels" (r.array "recursorName" 0)) → ∀ z1 z2 Ms Ns singleton y, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms →
      Minors T2 z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns →
      TypesDone T2 z2 (Ps ++ Ms ++ Ns) Hs Ps.length (r.array "constantLevels" (r.array "recursorName" 0)) singleton Ns.length Hs.length →
      Opened R2 base z2 0 (Ps ++ Ms ++ Ns) y → Inv R3 { y with scalar := set y.scalar "currentStage" 3 } ∧ Defines R3 { y with scalar := set y.scalar "currentStage" 3 } := by
    intro fit z1 z2 Ms Ns singleton y a b c1 oy
    have s2 := a.first.trans a.second
    obtain ⟨gd3, more3⟩ := c.visible fit z1 z2 Ms Ns singleton y a b c1 oy
    exact ⟨oy.went.inv.stage more3 3 gd3,
      Defines.stage oy.went.inv ((dr.since plainR s2).went oy.went) ((plainR.since s2).beyond oy.went.beyond (As := []) (Xs := []) (by simp) (by simp) (by simp)) more3 3⟩
  refine check_recursors_step (T := T2) (T3 := T3) K E P hf hs he C3 he3 hi3 o rfl rfl c.universes ?_ (by omega) few (g.heads.beyond bq (by simp) (by simp) (by simp))
    g.fields.history.finished ?_ c.total (fun q => ⟨o.went.inv.activate (c.enter q), dr.activate o.went.inv⟩) c.families c.makers c.types seen c.rules
    fun z1 z2 z3 Ms Ns singleton v a b c' d' => h v ⟨z1, z2, z3, Ms, Ns, singleton, a, b, c', d'⟩
  · rw [bq.scalars _ (by decide) (by simp), g.beyond.scalars _ (by decide) (by decide)]; exact pb
  · rw [bq.scalars _ (by decide) (by simp), g.beyond.scalars _ (by decide) (by decide)]; exact (g.beyond.grow.trans bq.grow).level _ _ dl

/-- The real function `check_inductive`, with the recursors. When the function accepts the group, each check in `GroupRead`, `GroupChecked` and
`RecursorsMade` was successful. -/
theorem check_inductive_complete {A : Nat → Term → Term → Prop} (K0 : Limits R0 ok0) (H0 : Sharing T0 ok0 framed0 shared0) (P0 : Comparing R0) (K1 : Limits R1 ok1)
    (H1 : Sharing T1 ok1 framed1 shared1) (P1 : Comparing R1) (P2 : Comparing R2) (K2 : Limits R2 ok2) (E2 : Families R2)
    (hs2 : ∀ m, SortSpec T2 m) (he2 : ∀ m, EqualSpec T2 m) (C3 : RulePairs T3 A) (he3 : ∀ m, EqualSpec T3 m) (hi3 : ∀ m, InferSpec T3 m)
    {n s ns} {start recursors : Int} {types pcount F M : Nat} {number : Nat → Nat} {starts : Nat → Int} {Q : Int → State → Prop}
    (hs0 : ∀ m, SortSpec T0 m) (hf0 : ∀ m, TotalSpec R0 "reduce_full" [] m) (he0 : ∀ m, EqualSpec T0 m)
    (hs1 : ∀ m, SortSpec T1 m) (hf1 : ∀ m, TotalSpec R1 "reduce_full" [] m) (he1 : ∀ m, EqualSpec T1 m) (hi1 : ∀ m, InferSpec T1 m)
    (hi2 : ∀ m, InferSpec T2 m) (hf2 : ∀ m, TotalSpec R2 "reduce_full" [] m) (w : Inv R0 s) (df : Defines R0 s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 60 ≤ 2 ^ 61)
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
    (ready : ∀ p y x v q r Ps l0 Hs d (large : Int), Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) → ∃ ns' number',
      RecursorsReady T2 T3 ok2 A r (s.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns' number')
    (h : ∀ p y x v q r Ps l0 Hs d (large : Int) ns' number' e, 0 < types → Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) →
      RecursorsMade T2 T3 r (s.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns' number' e →
      Q 0 { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") }) :
    Runs program n "check_inductive" [start, types, recursors] s Q := by
  refine check_inductive_step (T0 := T0) (T1 := T1) (T2 := T2) (starts := starts) K0 H0 P0 K1 H1 P1 P2 hs0 hf0 he0 hs1 hf1 he1 hi1 hi2 hf2 w df l1 l2 (by omega) pc fp nm
    sites carry counts size small plain enter1 total makers later fun p y x v q r Ps l0 Hs d large pos pr gr cx gc dq or la m => ?_
  obtain ⟨ns', number', c⟩ := ready p y x v q r Ps l0 Hs d large pr gr gc or la
  have pb : x.scalar "parameterBase" = s.scalar "stackTop" := by
    rw [gr.beyond.scalars _ (by decide) (by simp), gr.before.scalars _ (by decide) (by decide), pr.base]
  exact recursors_finish (T1 := T1) (T2 := T2) (T3 := T3) K2 E2 P2 hf2 hs2 he2 C3 he3 hi3
    (((plain.prepared pr).beyond gr.before (by decide) (by decide) (by decide)).beyond gr.beyond (by simp) (by simp) (by simp)) dq gc or pb gr.few gr.level
    gc.steps (by omega) c fun e a => h p y x v q r Ps l0 Hs d large ns' number' e pos pr gr gc or la a
end Lanoda.Shell
