import Lanoda.Shell.Phase
import Lanoda.Shell.File
/-! The families of a group of inductive types, after a definitional file. The kernel checks the types of the families first. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {s u : State}

/-- The group that the kernel checks now. The loader gives these facts. The family `j` has the name `name j` and the type `type j`. -/
structure Grouped (s : State) (c : Nat) (us : List Nat) (start : Int) (types pcount : Nat) (number : Nat → Nat) (name : Nat → Nat) (type : Nat → Expr) : Prop where
  head : s.array "declName" (s.scalar "currentDeclaration") = c
  kind : s.array "declarationKind" (s.scalar "currentDeclaration") = 6
  first : s.array "constructorList" start = c
  levels : Names s (s.array "constantLevels" c) us
  listed : GroupListed s start types number
  parameters : s.array "inductiveParameters" (s.array "constructorList" start) = pcount
  few : pcount ≤ 65535
  families : ∀ j : Nat, j < types → s.array "constructorList" (start + j) = name j ∧ ∃ t, Holds s (s.array "constantType" (name j)) t ∧ Closes t ∧
    Sees (fun _ => none) 0 t (type j)

/-- `check_declaration` for a group: the final state is the state after `pin_inductive`. -/
theorem group_declaration_at {P : State → Prop} {n c} {start : Int} {types : Nat} {number : Nat → Nat} (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = 6) (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration") (l : ∀ u, Begun us s u → GroupListed u start types number)
    (h : ∀ u, Begun us s u → ∀ m r, r = s.array "declarationRecursors" (s.scalar "currentDeclaration") → Runs program m "check_inductive" [start, types, r] u fun _ x =>
      ∀ m', Runs program m' "pin_inductive" [x.array "constructorList" start] x fun _ y => P y) :
    Runs program n "check_declaration" [] s fun _ u => P u := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_declaration) rfl rfl ?_
    simp [f_check_declaration, binary, truth, en, ek]
    intros
    refine activate_levels_spec (us := us) (nm.moved rfl rfl (by simp)) (by simpa using fresh) fun u ar sc mk nd => ?_
    have begun : Begun us s u := ⟨ar, fun x q => by
      simp at q; rw [sc]; simp [q], by simp [sc], by simp [sc], by simp [sc], by simpa using mk, nd⟩
    exact (check_group_step (Q := fun _ y => P y) (l u begun) fun m _ _ => (h u begun m _ (by rw [begun.arrays _ (by decide), begun.scalars _ (by decide)])).mono fun _ _ f => f m).mono fun _ _ f _ => f

/-- `check_declaration` for a group: each result of `check_inductive` is a result of the whole call. -/
theorem group_declaration {F : Prop} {n c} {start : Int} {types : Nat} {number : Nat → Nat} (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = 6) (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration") (l : ∀ u, Begun us s u → GroupListed u start types number)
    (h : ∀ u, Begun us s u → ∀ m r, r = s.array "declarationRecursors" (s.scalar "currentDeclaration") → Runs program m "check_inductive" [start, types, r] u fun _ _ => F) :
    Runs program n "check_declaration" [] s fun _ _ => F :=
  group_declaration_at (P := fun _ => F) en ek nm fresh l fun u e m r er => (h u e m r er).mono fun _ _ f _ => runs_any fun _ _ => f

/-- When the kernel accepts a group after a definitional file, the type of each family is a type in the theory without the group. -/
theorem families_typed (df : Definitional W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (fire : Firing W us) {c start types pcount number name type}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 51 ≤ 2 ^ 61) {n} :
    Runs program n "check_declaration" [] s fun _ _ => us.Nodup ∧ ∀ j : Nat, j < types → (∃ l, Judge W us [] (typed (type j) (.sort l))) ∧
      s.array "constantLevels" (name j) = s.array "constantLevels" c := by
  have sw := df.founded.tight
  have lw := df.founded.lawful us
  refine group_declaration (us := us) g.head g.kind g.levels (fun m => by have := f.idle m; omega) (start := start) (types := types) (number := number) (fun u b => ?_) fun u b m r _ => ?_
  · have l := g.listed
    have cd := b.scalars "currentDeclaration" (by decide)
    exact ⟨by rw [b.arrays _ (by decide), cd]; exact l.first, by rw [b.arrays _ (by decide), cd]; exact l.families, l.low, l.few,
      fun j q => by rw [b.arrays _ (by decide), b.arrays _ (by decide)]; exact l.counts j q, l.small⟩
  have w := f.begun b
  have gr := (b.grow f.toDrafted).2.2
  let T := typing sw inj uniq cons (plainSetting W us) (plain_meant W us)
  have C : ∀ n, Correct (plainSetting W us) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting W us) (plain_meant W us)
    (plain_tidy df inj uniq cons) plain_maintains (plain_units df) (plain_records df) (plain_hidden df) (plain_computes df uniq fire) plain_singles plain_quotients
    (plain_numbering df) plain_calculates (plain_open df inj uniq cons)
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, b.fuel, b.scalars "walkEpoch" (by decide)]
  have named : ∀ {p}, Prepared u start types p → ∀ j : Nat, j < types → p.array "groupNames" j = name j := fun pr j q => by
    rw [pr.names j q, b.arrays _ (by decide)]; exact (g.families j q).1
  have grown : ∀ {p}, Prepared u start types p → Grow u p := fun pr =>
    (w.group (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars).2.1
  have held : ∀ {p}, Prepared u start types p → ∀ (j : Nat) (t), Holds s (s.array "constantType" (name j)) t → Holds p (p.array "constantType" (name j)) t :=
    fun pr j t h => by
      rw [pr.arrays _ (by decide), b.arrays _ (by decide)]
      exact (grown pr).holds (gr.holds h)
  have sort : ∀ {t x l}, Sees (fun _ => none) 0 t x → TypedAt W us 1 t (.sort l) → Judge W us [] (typed x (.sort l)) := fun st h => by
    obtain ⟨x', S, a, e, j⟩ := (h _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
    cases e
    rwa [a.unique st] at j
  refine Runs.mono (types_phase (T := T) (start := start) (types := types) (pcount := pcount) (limits sw _ (plain_meant W us))
    (sharing sw inj uniq cons _ (plain_meant W us)) plain_maintains.comparing (fun n => (C n).others.sort) (fun n => (C n).full) (fun n => (C n).others.equal)
    w (plain_defines df uniq w.good) g.listed.low g.listed.few (by rw [cu]; exact room)
    (by rw [b.arrays _ (by decide), b.arrays _ (by decide)]; exact g.parameters) g.few fun p pr j q => ?_) fun _ _ k => ⟨b.nodup, fun j q => ?_⟩
  · obtain ⟨_, t, h, cl, st⟩ := g.families j q
    rw [named pr j q]
    exact ⟨t, held pr j t h, cl, ⟨_, _, empty_standing, ⟨_, st⟩, fun q => absurd rfl q⟩, fun l tt => ⟨_, _, _, _, .nil, st, sort st tt⟩⟩
  · obtain ⟨p, x, Ps, l0, _, pr, tr⟩ := k
    obtain ⟨_, t, h, _, st⟩ := g.families j q
    obtain ⟨t', fr⟩ := tr.all j q
    have so := fr.source
    rw [named pr j q] at so
    obtain rfl := so.unique (held pr j _ h)
    obtain ⟨l, tt⟩ := fr.typed
    have uv := fr.universes
    rw [named pr j q, pr.universes, pr.arrays _ (by decide), b.arrays _ (by decide), b.arrays _ (by decide), g.first] at uv
    exact ⟨⟨l, sort st tt⟩, uv⟩

/-- The theory with the first `k` families. A family has a type and no value. -/
def _root_.Lanoda.Full.World.families (W : World) (us : List Nat) (name : Nat → Nat) (type : Nat → Expr) : Nat → World
  | 0 => W
  | k + 1 => (W.families us name type k).declare (name k) us (type k)

theorem families_rules {name : Nat → Nat} {type : Nat → Expr} : ∀ {k r}, (W.families us name type k).rules r → W.rules r
  | 0, _, h => h
  | k + 1, _, h => families_rules (k := k) h

theorem families_shapes {name type} : ∀ k d, (W.families us name type k).shapes d = W.shapes d
  | 0, _ => rfl
  | k + 1, d => families_shapes k d

theorem families_fresh {name type} : ∀ {k d}, (∀ j, j < k → name j ≠ d) → W.constants d = none → (W.families us name type k).constants d = none
  | 0, _, _, h => h
  | k + 1, d, ne, h => by
    have a := ne k (Nat.lt_succ_self k)
    simp only [World.families, World.declare, Env.add]
    rw [if_neg (fun e => a e.symm)]
    exact families_fresh (fun j q => ne j (by omega)) h

theorem families_larger {name type} {k : Nat} (one : ∀ i j, i < j → j < k → name i ≠ name j) (fresh : ∀ j, j < k → W.constants (name j) = none) :
    Smaller W (W.families us name type k) := by
  induction k with
  | zero => exact .refl W
  | succ k ih =>
    refine (ih (fun i j a b => one i j a (by omega)) fun j q => fresh j (by omega)).trans ?_
    exact (smaller_declare (families_fresh (fun j q => one j k q (by omega)) (fresh k (by omega))))

/-- The theory with the families is sealed, lawful, and tame. -/
theorem families_founded (df : Definitional W) {name type} {k : Nat} (one : ∀ i j, i < j → j < k → name i ≠ name j)
    (fresh : ∀ j, j < k → W.constants (name j) = none) (sees : ∀ j, j < k → ∃ t, Sees (fun _ => none) 0 t (type j))
    (ty : ∀ j, j < k → ∃ l, Judge W us [] (typed (type j) (.sort l))) : Founded (W.families us name type k) := by
  induction k with
  | zero => exact df.founded
  | succ k ih =>
    have o : ∀ i j, i < j → j < k → name i ≠ name j := fun i j a b => one i j a (by omega)
    have fr : ∀ j, j < k → W.constants (name j) = none := fun j q => fresh j (by omega)
    obtain ⟨t, st⟩ := sees k (by omega)
    obtain ⟨l, j⟩ := ty k (by omega)
    exact Founded.declare (ih o fr (fun j q => sees j (by omega)) fun j q => ty j (by omega))
      (families_fresh (fun j q => one j k q (by omega)) (fresh k (by omega))) (Judge.larger (families_larger o fr) j) st
      fun ms => projective_none fun d => by rw [show (World.declare _ _ _ _).shapes d = _ from families_shapes (k + 1) d]; exact df.shapes d

/-- When the kernel accepts a group after a definitional file, the theory with its families is ready for the constructors. -/
theorem families_sound (df : Definitional W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (fire : Firing W us) {c start types pcount number name type}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 51 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none) {n} :
    Runs program n "check_declaration" [] s fun _ _ => Founded (W.families us name type types) ∧ Smaller W (W.families us name type types) :=
  (families_typed df inj uniq cons fire f g room).mono fun _ _ ty =>
    ⟨families_founded df one fresh (fun j q => let ⟨_, t, _, _, st⟩ := g.families j q; ⟨t, st⟩) fun j q => (ty.2 j q).1, families_larger one fresh⟩
end Lanoda.Shell
