import Lanoda.Shell.Whole
/-! The facts that one run of `check_inductive` gives, one phase after the other. A run always has the same result. Thus each phase can use the
same run again from the start, with one theory for all stages. The facts of a phase can justify the theory of the next phase. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} {framed : List Term → Prop} {shared : List Term → Term → Prop}

/-- One theory for two stages keeps all reductions. -/
theorem Carried.refl (R : Setting) (s : State) : Carried R R s := ⟨fun _ _ _ _ _ _ _ _ r a => ⟨r, a⟩, fun _ _ _ _ _ _ _ _ _ r => r⟩

theorem wp_known {P : Program} {n c f s} {F : Prop} (h : F) : Wp P n c f s fun _ _ _ => F := fun _ _ _ _ => h

/-- Two results for the same run. -/
theorem Runs.and {P : Program} {n g vs s} {Q Q' : Int → State → Prop} (h : Runs P n g vs s Q) (k : Runs P n g vs s Q') :
    Runs P n g vs s fun r u => Q r u ∧ Q' r u := fun r u e => ⟨h r u e, k r u e⟩

/-- When a run gives the fact `F`, and `F` gives a result for the same run, the run has that result. -/
theorem Runs.next {P : Program} {n g vs s} {Q : Int → State → Prop} {F : Prop} (h : Runs P n g vs s fun _ _ => F) (k : F → Runs P n g vs s Q) :
    Runs P n g vs s Q := fun r u e => k (h r u e) r u e

/-- The first phase: the types of the families are correct in the theory that does not have the group. -/
def TypesKnown (T : Typing R) (framed : List Term → Prop) (s : State) (start : Int) (types pcount : Nat) : Prop :=
  ∃ p x Ps l0, 0 < types ∧ Prepared s start types p ∧ TypesRead T framed p (s.scalar "stackTop") pcount types x Ps l0

theorem types_group (K0 : Limits R ok) (H0 : Sharing T ok framed shared) (P0 : Comparing R) {n s} {start : Int} {types pcount : Nat}
    (hs0 : ∀ m, SortSpec T m) (hf0 : ∀ m, TotalSpec R "reduce_full" [] m) (he0 : ∀ m, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 51 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T ok shared p (p.array "groupNames" j) t)
    {f : Frame} (f1 : f "start" = start) (f2 : f "types" = types) :
    Wp program n (dropParts 0 f_check_inductive.body) f s fun _ _ _ => TypesKnown T framed s start types pcount := by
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
  refine wp_group (k := 10) (a := familiesLoop) rfl ((families_loop (T := T) (types := types) (p := pcount) K0 H0 P0 hs0 hf0 he0 wp dp top pr.base (by rw [pr.count, pc]) fp l2 pos
    (by omega) (by simp [g1]) (by simp) (sites p pr)).mono ?_)
  rintro _ g' x ⟨rfl, keep1, Ps, l0, tr⟩
  exact ⟨rfl, wp_known ⟨p, x, Ps, l0, pos, pr, tr⟩⟩

theorem types_phase (K0 : Limits R ok) (H0 : Sharing T ok framed shared) (P0 : Comparing R) {n s} {start recursors : Int} {types pcount : Nat}
    (hs0 : ∀ m, SortSpec T m) (hf0 : ∀ m, TotalSpec R "reduce_full" [] m) (he0 : ∀ m, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 51 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T ok shared p (p.array "groupNames" j) t) :
    Runs program n "check_inductive" [start, types, recursors] s fun _ _ => TypesKnown T framed s start types pcount := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_inductive) rfl rfl ?_
    refine Wp.mono (Q := fun _ _ _ => TypesKnown T framed s start types pcount) ?_ fun r _ _ h => by cases r <;> first | exact h | trivial
    exact types_group K0 H0 P0 hs0 hf0 he0 w df l1 l2 room pc fp sites (by simp) (by simp)

/-- The second phase: the types of the constructors are correct in the theory that has the families. -/
def FieldsKnown (T : Typing R) (framed : List Term → Prop) (shared : List Term → Term → Prop) (s : State) (start : Int) (ns : List Nat) (types : Nat) (number : Nat → Nat) (F : Nat) : Prop :=
  ∃ p y x v Ps l0 Hs d, Prepared s start types p ∧ GroupRead T T framed shared p y x (s.scalar "stackTop") Ps l0 ns types number ∧
    FieldsState T x (s.scalar "stackTop") Ps types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs.length 0 Hs d 0 v ∧ Hs.length ≤ F

theorem fields_phase (K : Limits R ok) (H : Sharing T ok framed shared) (P : Comparing R) {n s ns} {start recursors : Int} {types pcount F M : Nat}
    {number : Nat → Nat} {starts : Nat → Int}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m) (hi : ∀ m, InferSpec T m)
    (w : Inv R s) (df : Defines R s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 58 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (nm : Names s (s.array "constantLevels" (s.array "constructorList" start)) ns)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T ok shared p (p.array "groupNames" j) t)
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535) (small : recursors ≤ F) (plain : Valueless s)
    (enter : ∀ p x y Ps l0, Prepared s start types p → TypesRead T framed p (s.scalar "stackTop") pcount types x Ps l0 → Calmly R x y → R.good (staged y 1))
    (total : before number types ≤ 65535)
    (makers : ∀ p y, Prepared s start types p → Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y →
      y.scalar "currentStage" = 1 → ∀ j : Nat, j < types → Makers y (y.array "groupNames" j) (starts j) (number j) ∧
        ∀ i : Nat, i < number j → ∃ t, TypeSite T ok shared y (y.array "constructorList" (starts j + i)) t)
    (rows : ∀ p y x Ps l0, Prepared s start types p → GroupRead T T framed shared p y x (s.scalar "stackTop") Ps l0 ns types number →
      ∀ Hs k d, Expanded T x Ps.length types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs k 0 d → Hs.length ≤ F → ∀ h, Hs[k]? = some h →
        ∃ ls us ks number count ns' t, RowSite T ok x Ps.length h ls us ks number count ns' t ∧ ∀ Hs (i : Nat) d,
          Expanded T x Ps.length types l0 (headsOf (p.array "groupNames") (ns.map .param) Ps types) Hs k i d → i < number → Hs.length ≤ F →
          ∃ ns' t, CellSite T ok x Ps.length l0 F Hs (x.array "constructorList" (ks + i)) ls us ns' t) :
    Runs program n "check_inductive" [start, types, recursors] s fun _ _ => FieldsKnown T framed shared s start ns types number F := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_inductive) rfl rfl ?_
    refine Wp.mono (Q := fun _ _ _ => FieldsKnown T framed shared s start ns types number F) ?_ fun r _ _ h => by cases r <;> first | exact h | trivial
    refine check_group_start (T0 := T) (T1 := T) (recursors := recursors) (starts := starts) K H P K H hs hf he hs he w df l1 l2 (by omega) pc fp nm sites (fun _ h => h) plain
      (fun p x y Ps l0 a b c => ⟨enter p x y Ps l0 a b c, .refl _ _⟩) total makers
      (fun p y x Ps l0 f pr pos gr cn cx f1 f2 f3 f4 f5 => ?_) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨zx, o⟩ := gr.opened
    have pick : ∀ a ∈ fixedCounts, a ∉ ["familyLevel", "familyCount", "currentStage"] → x.scalar a = p.scalar a := fun a m q =>
      (gr.beyond.scalars a m (by simp)).trans (gr.before.scalars a m q)
    have countsX : ∀ c, x.array "inductiveConstructorCount" c ≤ (M : Int) := fun c => by
      rw [gr.beyond.arrays _ (by decide) (by simp), gr.before.arrays _ (by decide) (by decide), pr.arrays _ (by decide)]
      exact counts c
    refine wp_group (k := 18) rfl ?_
    simp
    refine wp_group (k := 19) (a := fieldsGroupLoop) rfl ((fields_group_loop (T := T) (types := types) K P hs hf he hi o gr.defines gr.heads
      (by rw [pick _ (by decide) (by decide), pr.base]) (by rw [pick _ (by decide) (by decide), gr.count]) gr.few gr.level (by omega)
      countsX size (rows p y x Ps l0 pr gr) (by simp [f2]) (by simp) (by simp [f5])).mono ?_)
    rintro _ g v ⟨rfl, keep, ⟨Hs, d, st, hf, dn⟩ | cr⟩
    · exact ⟨rfl, wp_known ⟨p, y, x, v, Ps, l0, Hs, d, pr, gr, st, hf⟩⟩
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
end Lanoda.Shell
