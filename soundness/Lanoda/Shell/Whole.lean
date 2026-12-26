import Lanoda.Shell.Complete
import Lanoda.Shell.Pinned
/-! `check_group`: the declaration of a group of inductive types. -/
namespace Lanoda.Shell
open Kernel

/-- What `check_group` reads before it calls `check_inductive`. The family `j` of the group has `number j` constructors. -/
structure GroupListed (s : State) (start : Int) (types : Nat) (number : Nat → Nat) : Prop where
  first : s.array "declarationStart" (s.scalar "currentDeclaration") = start
  families : s.array "declarationTypes" (s.scalar "currentDeclaration") = types
  low : 0 ≤ start ∧ start ≤ 2 ^ 40
  few : types ≤ 65535
  counts : ∀ j : Nat, j < types → s.array "inductiveConstructorCount" (s.array "constructorList" (start + j)) = number j
  small : ∀ j : Nat, j < types → number j ≤ 2 ^ 40

theorem before_small {number : Nat → Nat} {j k : Nat} (h : ∀ i, i < k → number i ≤ 2 ^ 40) (le : j ≤ k) : before number j ≤ j * 2 ^ 40 := by
  induction j with
  | zero => simp [before]
  | succ j ih =>
    have a := ih (by omega)
    have b := h j (by omega)
    simp only [before]
    omega

/-- The real function `check_group`. When it calls `check_inductive`, each constructor of the declaration is in a family of the group,
and a group with more than one family has no name that the kernel knows. -/
theorem check_group_step {n s} {start : Int} {types : Nat} {number : Nat → Nat} {Q : Int → State → Prop} (l : GroupListed s start types number)
    (group : ∀ m, s.array "declarationConstructors" (s.scalar "currentDeclaration") = (before number types : Nat) →
      (∀ j : Nat, j < types → types = 1 ∨ s.array "nameKnown" (s.array "constructorList" (start + j)) = 0) →
      Runs program m "check_inductive" [start, types, s.array "declarationRecursors" (s.scalar "currentDeclaration")] s fun _ x =>
        Runs program m "pin_inductive" [x.array "constructorList" start] x fun _ y => Q 0 y) :
    Runs program n "check_group" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_group) rfl rfl ?_
    have l1 := l.low
    have l2 := l.few
    simp [f_check_group, l.first, l.families, -wp_loop]
    intros
    refine wp_loop (fun f x => x = s ∧ f "start" = start ∧ f "types" = types ∧ ∃ j : Nat, f "index" = j ∧ j ≤ types ∧ f "count" = before number j ∧
      ∀ i : Nat, i < j → types = 1 ∨ s.array "nameKnown" (s.array "constructorList" (start + i)) = 0)
      ?_ ?_
    · exact ⟨rfl, by simp, by simp, 0, by simp, by omega, by simp [before], fun i q => by omega⟩
    rintro m f x _ ⟨rfl, f1, f2, j, f3, le, f4, known⟩
    have bj := before_small l.small le
    simp [binary, truth, f1, f2, f3, f4]
    refine ⟨fun e => ?_, fun lt => ?_⟩
    · obtain rfl : j = types := by omega
      intro _ _ ec
      intros
      exact (group n ec.symm known).mono fun _ y h => by intros; exact h
    have cj := l.counts j lt
    have sj := l.small j lt
    have ej : wrap (start + j) = start + j := wrap_small (by omega) (by omega)
    simp only [ej, cj]
    have step : (types = 1 ∨ x.array "nameKnown" (x.array "constructorList" (start + j)) = 0) → ∃ k : Nat, wrap ((j : Int) + 1) = k ∧ k ≤ types ∧
        wrap ((before number j : Int) + number j) = before number k ∧
        ∀ i : Nat, i < k → types = 1 ∨ x.array "nameKnown" (x.array "constructorList" (start + i)) = 0 := by
      intro q
      refine ⟨j + 1, by rw [wrap_small (by omega) (by omega)]; omega, by omega, by rw [wrap_small (by omega) (by omega)]; simp [before], fun i h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact known i h
      · exact q
    constructor
    · intro e
      intros
      exact step (.inl (by omega))
    · intro _ _ _ _ _ e
      intros
      exact step (.inr e)

variable {R0 R1 R2 R3 : Setting} {T0 : Typing R0} {T1 : Typing R1} {T2 : Typing R2} {T3 : Typing R3} {ok0 ok1 ok2 : Nat → Term → Prop}
  {framed0 framed1 : List Term → Prop} {shared0 shared1 : List Term → Term → Prop}

/-- The real function `check_group`, with `check_inductive` and `pin_inductive`. -/
theorem check_group_complete {A : Nat → Term → Term → Prop} (P3 : Comparing R3) (K0 : Limits R0 ok0) (H0 : Sharing T0 ok0 framed0 shared0) (P0 : Comparing R0) (K1 : Limits R1 ok1)
    (H1 : Sharing T1 ok1 framed1 shared1) (P1 : Comparing R1) (P2 : Comparing R2) (K2 : Limits R2 ok2) (E2 : Families R2)
    (hs2 : ∀ m, SortSpec T2 m) (he2 : ∀ m, EqualSpec T2 m) (C3 : RulePairs T3 A) (he3 : ∀ m, EqualSpec T3 m) (hi3 : ∀ m, InferSpec T3 m)
    {n s ns} {start : Int} {types pcount F M : Nat} {number : Nat → Nat} {starts : Nat → Int} {N : Int → Int} {Q : Int → State → Prop}
    (hs0 : ∀ m, SortSpec T0 m) (hf0 : ∀ m, TotalSpec R0 "reduce_full" [] m) (he0 : ∀ m, EqualSpec T0 m)
    (hs1 : ∀ m, SortSpec T1 m) (hf1 : ∀ m, TotalSpec R1 "reduce_full" [] m) (he1 : ∀ m, EqualSpec T1 m) (hi1 : ∀ m, InferSpec T1 m)
    (hi2 : ∀ m, InferSpec T2 m) (hf2 : ∀ m, TotalSpec R2 "reduce_full" [] m) (w : Inv R0 s) (df : Defines R0 s) (l : GroupListed s start types number) (room : cost s + 2 ^ 60 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (nm : Names s (s.array "constantLevels" (s.array "constructorList" start)) ns)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T0 ok0 shared0 p (p.array "groupNames" j) t)
    (carry : ∀ Ps, framed0 Ps → framed1 Ps)
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535) (small : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ F)
    (plain : Valueless s)
    (enter1 : ∀ p x y Ps l0, Prepared s start types p → TypesRead T0 framed0 p (s.scalar "stackTop") pcount types x Ps l0 → Calmly R0 x y → R1.good (staged y 1) ∧ Carried R0 R1 y)
    (total : s.array "declarationConstructors" (s.scalar "currentDeclaration") ≤ 65535)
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
      (∀ q (count : Nat), s.array "declarationRecursors" (s.scalar "currentDeclaration") = count → Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x q → ∀ i : Nat, i < count →
        ∃ t, NameSite q (q.array "constructorList" (start + types + i)) t) ∧
      (∀ v q Hs d, GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types → GateSite T2 q Ps Hs))
    (ready : ∀ p y x v q r Ps l0 Hs d (large : Int), Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) → ∃ ns' number',
      RecursorsReady T2 T3 ok2 A r (s.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns' number')
    (pinned : ∀ p y x v q r Ps l0 Hs d (large : Int) ns' number' e, 0 < types → Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) →
      RecursorsMade T2 T3 r (s.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns' number' e →
      Naming R3 N { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") } ∧ ∃ us, Names e (e.array "constantLevels" (e.array "constructorList" start)) us)
    (h : ∀ p y x v q r Ps l0 Hs d (large : Int) ns' number' e, 0 < types → Prepared s start types p →
      GroupRead T0 T1 framed1 shared1 p y x (s.scalar "stackTop") Ps l0 ns types number →
      GroupChecked T1 x v q (s.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs d start types →
      Opened R2 (s.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T2 q Ps.length l0 Hs) →
      RecursorsMade T2 T3 r (s.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) ns' number' e →
      s.array "declarationConstructors" (s.scalar "currentDeclaration") = (before number types : Nat) →
      (∀ j : Nat, j < types → types = 1 ∨ s.array "nameKnown" (s.array "constructorList" (start + j)) = 0) →
      ∀ us v, Calmly R3 { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") } v → (e.array "nameKnown" (e.array "constructorList" start) ∈ [1, 20, 34, 36, 38, 51] →
        ∃ f, standard N (e.array "constructorList" start) us (e.array "nameKnown" (e.array "constructorList" start)) = some f ∧
          Formed { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") } v (e.array "constructorList" start) f) → Q 0 v) :
    Runs program n "check_group" [] s Q := by
  refine check_group_step l fun m ec known => ?_
  exact check_inductive_complete (T0 := T0) (T1 := T1) (T2 := T2) (T3 := T3) (starts := starts) K0 H0 P0 K1 H1 P1 P2 K2 E2 hs2 he2 C3 he3 hi3 hs0 hf0 he0 hs1 hf1 he1 hi1 hi2 hf2
    w df l.low l.few room pc fp nm sites carry counts size small plain enter1 (by omega) makers later ready fun p y x v q r Ps l0 Hs d large ns' number' e a1 a2 a3 a4 a5 a6 a7 => by
      obtain ⟨nw, us, nu⟩ := pinned p y x v q r Ps l0 Hs d large ns' number' e a1 a2 a3 a4 a5 a6 a7
      exact pin_inductive_step P3 nw (nu.moved rfl rfl (by simp)) fun z cz fz => h p y x v q r Ps l0 Hs d large ns' number' e a1 a2 a3 a4 a5 a6 a7 ec known us z cz fz
end Lanoda.Shell
