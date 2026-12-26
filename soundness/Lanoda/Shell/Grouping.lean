import Lanoda.Shell.Kept
/-! One turn of the job loop for a group. The theory gets the families, the constructors, the recursors, and the rules, and the state is ready for the
next declaration. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W V : World} {us vs : List Nat} {s : State}

theorem computes_constants : ∀ {rs : List Rule} {W : World}, (W.computes rs).constants = W.constants
  | [], _ => rfl
  | r :: rs, W => by
    show ((W.compute r).computes rs).constants = _
    rw [computes_constants]
    rfl

theorem declares_known : ∀ {l : List (Nat × Expr)} {d q}, (W.declares us l).constants d = some q → W.constants d = some q ∨ d ∈ l.map Prod.fst
  | [], _, _, h => .inl h
  | a :: l, d, q, h => by
    simp only [World.declares, World.declare, Env.add] at h
    split at h
    · rename_i e
      exact .inr (by simp [e])
    · exact (declares_known h).imp id fun m => by simp only [List.map_cons, List.mem_cons]; exact .inr m

/-- All facts from the loader about the group that the kernel checks now. `F` and `M` limit the number of the recursors and of the constructors. -/
structure Cohort (W : World) (s : State) (c : Nat) (us : List Nat) (start : Int) (types pcount : Nat) (number name : Nat → Nat) (type : Nat → Expr) (starts : Nat → Int)
    (maker : Nat → Nat → Nat) (form : Nat → Nat → Expr) (recursor : Nat → Nat) (params : Nat → List Nat) (shape : Nat → Expr) (F M : Nat) : Prop where
  grouped : Grouped s c us start types pcount number name type
  loaded : GroupLoaded s types number name starts maker form
  distinct : ∀ i j, i < j → j < types → name i ≠ name j
  fresh : ∀ j, j < types → W.constants (name j) = none
  apart : ((makerList types number maker form).map Prod.fst).Nodup
  new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64
  lone : Lone s
  stocked : Stocked s
  current : ∀ j : Nat, j < types → Current s (name j)
  counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)
  size : F * (M + 1) + M ≤ 65535
  recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)
  makers : MakersLoaded s types number name maker
  sites : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration"))
  kept : RecursorsKept s start types recursor params shape
  rules : RulesKept s types recursor
  last : ∀ d, s.array "constantJob" d = s.scalar "currentDeclaration" → s.array "constantStage" d ≤ 3
  flat : ∀ i, i < types → s.array "recursorSingleton" (recursor i) ≠ 1

/-- Each constant of the declaration is a family, a constructor, or a recursor of the group. -/
theorem Cohort.member {c start types pcount number name type starts maker form recursor params shape F M}
    (p : Cohort W s c us start types pcount number name type starts maker form recursor params shape F M) {d : Int}
    (h : s.array "constantJob" d = s.scalar "currentDeclaration") : (∃ j, j < types ∧ d = name j) ∨ (∃ j i, j < types ∧ i < number j ∧ d = maker j i) ∨
      ∃ i, i < types ∧ d = recursor i := by
  by_cases q : s.array "constantStage" d ≤ 2
  · exact (p.makers.second d h q).imp id .inl
  · exact .inr (.inr (p.kept.third d h (by omega) (p.last d h)))

/-- The entries for the types of the constructors, when the kernel accepted the group. -/
theorem group_makers {c start types pcount number name type starts maker form recursor params shape} {F M : Nat} (as : Assembled W) (df : Definitional W)
    (reg : ∀ V, Assembled V → Regularity V) (f : Filed W s) (p : Cohort W s c us start types pcount number name type starts maker form recursor params shape F M)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61) {n} :
    Runs program n "check_declaration" [] s fun _ w =>
      Finished (W.group us types number name type maker form recursor params shape) (params 0) w ∧
      ∀ j i, j < types → i < number j → ∃ t, Entry s "constantType" (maker j i) us t ∧ Closes t ∧ Sees (fun _ => none) 0 t (form j i) := by
  obtain ⟨g, b, one, fresh, apart, new, lone, stocked, current, counts, size, recursors, ml, rl, rk, rv, _, _⟩ := p
  refine Runs.next ((recursors_theory as df reg f g b (by omega) one fresh apart new lone stocked current counts size recursors ml rl rk).mono fun _ _ h => h)
    fun ⟨_, _, gt, inc, _, _⟩ => ?_
  refine (group_accepted as df reg f g b room one fresh apart new lone stocked current counts size recursors ml rl rk rv).mono fun _ _ ⟨_, _, u, ga, fin⟩ => ⟨fin, ?_⟩
  obtain ⟨sw, inj, uniq, cons, p, y, x, v, q, r, Ps, l0, Hs, d, large, e', _, e, pr, rd, _⟩ := ga
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt
  have tv : ∀ j, j < types → ∃ l, Judge _ (params 0) [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen inc h⟩
  obtain ⟨gx, ax, _⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e inc pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e inc pr rd
  intro j i hj hi
  obtain ⟨t', _, en, _⟩ := cells j i hj hi
  obtain ⟨e1, t, h, cl, st⟩ := b.types j i hj hi
  rw [ax _ (by decide) (by decide), e1] at en
  obtain ⟨⟨ns, a⟩, _⟩ := f.typed (maker j i)
  have nm := en.names
  rw [ax _ (by decide) (by decide)] at nm
  obtain rfl := nm.unique (a.grow gx)
  exact ⟨t, ⟨a, nd, h⟩, cl, st⟩

/-- One turn of the job loop for a group. The new theory is a theory of `Assembled`, and the tables are correct for the next declaration. -/
theorem group_turn {c start types pcount number name type starts maker form recursor params shape} {F M : Nat} (as : Assembled W) (df : Definitional W)
    (reg : ∀ V, Assembled V → Regularity V) (apartness : ∀ V, Assembled V → Separate V (params 0) ∧ Present V (params 0))
    (f : Filed W s) (p : Cohort W s c us start types pcount number name type starts maker form recursor params shape F M)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61) {n m a b u u' r w} (e : call program n "check_declaration" [] s = some (a, u))
    (e' : call program m "release" [] u' = some (b, r)) (h : Handover u u' r w) (cost : w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61) :
    ∃ cs, Eliminators (W.group us types number name type maker form recursor params shape) cs ∧
      Assembled ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) ∧
      Definitional ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) ∧
      Smaller W ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) ∧
      Filed ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) w := by
  obtain ⟨fin, entries⟩ := group_makers as df reg f p room _ _ e
  have mem := @p.member
  obtain ⟨g, bl, one, fresh, apart, new, lone, stocked, current, counts, size, recursors, ml, rl, rk, rv, _, flat⟩ := p
  obtain ⟨_, big, gt, inc, alike, rst⟩ := recursors_theory as df reg f g bl (by omega) one fresh apart new lone stocked current counts size recursors ml rl rk _ _ e
  obtain ⟨case, all, rows, el, av⟩ := group_eliminators as df reg apartness f g bl room one fresh apart new lone stocked current counts size recursors ml rl rk rv _ _ e
  refine ⟨_, el, av, gt.definitional.computes fun q mq => ?_, big.trans smaller_computes, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mq
    exact (el.good x hx).even
  have tu := check_turn f.toDrafted e fin e' h
  have fa := tu.steady
  generalize hcs : ((List.range types).flatMap fun j => (List.range (number j)).map (case j)) = cs at *
  have larger : Smaller W ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) := big.trans smaller_computes
  have known : ∀ {d q}, ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)).constants d = some q →
      W.constants d = some q ∨ (∃ j, j < types ∧ d = name j) ∨ (∃ j i, j < types ∧ i < number j ∧ d = maker j i) ∨ ∃ i, i < types ∧ d = recursor i := by
    intro d q k
    rw [computes_constants] at k
    rcases declares_known k with k | k
    · rcases declares_known k with k | k
      · exact (families_known k).imp id fun ⟨j, a, b⟩ => .inl ⟨j, a, b.symm⟩
      · obtain ⟨a, k1, k2⟩ := List.mem_map.1 k
        obtain ⟨j, hj, k3⟩ := List.mem_flatMap.1 k1
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 k3
        subst k2
        exact .inr (.inr (.inl ⟨j, i, List.mem_range.1 hj, List.mem_range.1 hi, rfl⟩))
    · obtain ⟨a, k1, k2⟩ := List.mem_map.1 k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 k1
      subst k2
      exact .inr (.inr (.inr ⟨i, List.mem_range.1 hi, rfl⟩))
  have early : ∀ {d}, Earlier w d → Earlier s d ∨ (∃ j, j < types ∧ d = name j) ∨ (∃ j i, j < types ∧ i < number j ∧ d = maker j i) ∨ ∃ i, i < types ∧ d = recursor i :=
    fun v => (tu.early v).imp id mem
  have elim : ∀ {d : Int}, Earlier w d → s.array "constantKind" d = 8 → Earlier s d ∨ ∃ i, i < types ∧ d = recursor i := by
    intro d v k
    rcases early v with v | ⟨j, hj, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | v
    · exact .inl v
    · have := (bl.family j hj).1; omega
    · have := (ml.kinds j i hj hi).1; omega
    · exact .inr v
  have pos := f.positive
  have total : ∀ j, j < types → number j ≤ 65535 := fun j hj => by
    have a := before_le (number := number) (i := j + 1) (j := types) hj
    have b := bl.total
    have : before number (j + 1) = before number j + number j := rfl
    omega
  refine tu.filed f.toDrafted cost (fun d v => ?_) (fun {d q} k => ?_) (fun {d q} k => ?_) (fun j m v => ?_) (fun d k hd => ?_) fun d k8 v1 q => ?_
  · have plainly : ∀ {n : Nat} {ps : List Nat} {t : Term} {T : Expr}, (W.group us types number name type maker form recursor params shape).constants n = some ⟨ps, T, none⟩ →
        Entry s "constantType" n ps t → Closes t → Sees (fun _ => none) 0 t T → s.array "constantKind" n ≠ 2 → s.array "constantKind" n ≠ 3 →
        Stated ((W.group us types number name type maker form recursor params shape).computes (cs.map Case.rule)) w n := fun {n ps t T} c1 en cl st k2 k3 =>
      ⟨⟨n, _, t, rfl, smaller_computes.constants c1, tu.entry (by decide) en, cl, st⟩, fun q => by
        rw [fa _ (by decide)] at q
        exact (q.elim k2 k3).elim⟩
    rcases early v with v | ⟨j, hj, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact tu.stated larger (f.stated d v)
    · obtain ⟨_, t, h1, cl, st⟩ := g.families j hj
      have k := (bl.family j hj).1
      exact plainly (gt.families j hj) ⟨by rw [gt.levels j hj]; exact g.levels, gt.nodup, h1⟩ cl st (by omega) (by omega)
    · obtain ⟨t, en, cl, st⟩ := entries j i hj hi
      have k := (ml.kinds j i hj hi).1
      exact plainly (gt.makers j i hj hi) en cl st (by omega) (by omega)
    · obtain ⟨t, en, cl, st⟩ := rk.entries i hi
      have k := (rk.facts i hi).1
      exact plainly (rst i hi) (by rw [← alike i hi]; exact en) cl st (by omega) (by omega)
  · rcases known k with k | ⟨j, hj, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (f.kinds k).imp tu.usual fun h => ⟨by rw [fa _ (by decide)]; exact h.1, tu.ripe h.2⟩
    · exact .inl (tu.usual (.inr (.inl ⟨(bl.family j hj).1, (bl.family j hj).2.2.1⟩)))
    · obtain ⟨k7, _, own, _⟩ := ml.kinds j i hj hi
      refine .inl (tu.usual (.inr (.inr ⟨k7, fun ⟨_, _, x, y, _⟩ => ?_⟩)))
      rw [own] at x y
      exact (bl.family j hj).2.2.1.elim (absurd x) (absurd y)
    · obtain ⟨k8, job, _⟩ := rk.facts i hi
      refine .inr ⟨by rw [fa _ (by decide)]; exact k8, ?_⟩
      unfold Earlier
      rw [fa _ (by decide), job, tu.next]
      omega
  · rw [fa _ (by decide)]
    rcases known k with k | ⟨j, hj, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact f.unnamed k
    · exact (bl.family j hj).2.1
    · exact (ml.kinds j i hj hi).2.1
    · exact (rk.facts i hi).2.2.1
  · rw [fa "knownName" (by decide)] at v
    rcases early v with v | ⟨i, hi, q⟩ | ⟨i, k, hi, hk, q⟩ | ⟨i, hi, q⟩
    · exact f.special j m v
    · exact (bl.family i hi).2.2.2.2 j m q
    · exact (ml.kinds i k hi hk).2.2.2 j m q
    · exact (rk.facts i hi).2.2.2.2 j m q
  · have k8 : s.array "constantKind" d = 8 := by rw [← fa _ (by decide)]; exact hd.kind
    refine Backed.same (s := s) ?_ tu.grow fun a m => fa a (by revert a; decide)
    rcases elim hd.visible k8 with v | ⟨i, hi, rfl⟩
    · refine (f.ruled d k (tu.back hd v)).larger larger fun F kn i => ?_
      have old : Inert (W.group us types number name type maker form recursor params shape) F := fun r hr => i r (families_rules (declares_rules (declares_rules hr)))
      refine el.quiet old fun x hx q => ?_
      subst hcs
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i0, hi0, q'⟩ := (all j i (List.mem_range.1 hj) (List.mem_range.1 hi)).recursor
      rw [q'] at q
      subst q
      obtain ⟨k8, job, _⟩ := rk.facts i0 hi0
      cases z : W.constants (recursor i0) with
      | none => exact kn z
      | some k =>
        rcases f.kinds z with q | ⟨_, _, q⟩
        · have := q.kind; omega
        · omega
    · obtain ⟨_, _, x1, x2, x3⟩ := hd
      simp only [rulePlace] at x3
      rw [fa _ (by decide)] at x1 x2
      rw [fa _ (by decide)] at x2
      rw [fa "ruleConstructor" (by decide), fa "recursorRuleStart" (by decide), fa "constructorIndex" (by decide)] at x3
      subst hcs
      exact group_backed gt rk rv alike total all rows el hi x1 x2 x3
  · unfold Singular at q
    rw [fa _ (by decide)] at k8
    rw [fa "recursorSingleton" (by decide)] at q
    rcases elim ⟨v1, q.2⟩ k8 with v | ⟨i, hi, rfl⟩
    · exact f.singled d k8 v.1 ⟨q.1, v.2⟩
    · exact flat i hi q.1
end Lanoda.Shell
