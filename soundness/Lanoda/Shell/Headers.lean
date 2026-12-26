import Lanoda.Shell.Families
import Lanoda.Shell.Chain
/-! The types of the constructors of a group. The kernel checks them when the families are visible. The theory has the families from the start. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form

section
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} {framed : List Term → Prop} {shared : List Term → Term → Prop}

/-- The kernel accepted the types of the families, and then the headers of the constructors. -/
def HeadersKnown (T : Typing R) (framed : List Term → Prop) (shared : List Term → Term → Prop) (s : State) (start : Int) (ns : List Nat) (types : Nat) (number : Nat → Nat) : Prop :=
  ∃ p y x Ps l0, Prepared s start types p ∧ GroupRead T T framed shared p y x (s.scalar "stackTop") Ps l0 ns types number

theorem headers_phase (K : Limits R ok) (H : Sharing T ok framed shared) (P : Comparing R) {n s ns} {start recursors : Int} {types pcount : Nat}
    {number : Nat → Nat} {starts : Nat → Int}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    (w : Inv R s) (df : Defines R s) (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (room : cost s + 2 ^ 51 ≤ 2 ^ 61)
    (pc : s.array "inductiveParameters" (s.array "constructorList" start) = pcount) (fp : pcount ≤ 65535)
    (nm : Names s (s.array "constantLevels" (s.array "constructorList" start)) ns)
    (sites : ∀ p, Prepared s start types p → ∀ j : Nat, j < types → ∃ t, TypeSite T ok shared p (p.array "groupNames" j) t)
    (plain : Valueless s)
    (enter : ∀ p x y Ps l0, Prepared s start types p → TypesRead T framed p (s.scalar "stackTop") pcount types x Ps l0 → Calmly R x y → R.good (staged y 1))
    (total : before number types ≤ 65535)
    (makers : ∀ p y, Prepared s start types p → Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y →
      y.scalar "currentStage" = 1 → ∀ j : Nat, j < types → Makers y (y.array "groupNames" j) (starts j) (number j) ∧
        ∀ i : Nat, i < number j → ∃ t, TypeSite T ok shared y (y.array "constructorList" (starts j + i)) t) :
    Runs program n "check_inductive" [start, types, recursors] s fun _ _ => HeadersKnown T framed shared s start ns types number := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_inductive) rfl rfl ?_
    refine Wp.mono (Q := fun _ _ _ => HeadersKnown T framed shared s start ns types number) ?_ fun r _ _ h => by cases r <;> first | exact h | trivial
    exact check_group_start (T0 := T) (T1 := T) (recursors := recursors) (starts := starts) K H P K H hs hf he hs he w df l1 l2 room pc fp nm sites (fun _ h => h) plain
      (fun p x y Ps l0 a b c => ⟨enter p x y Ps l0 a b c, .refl _ _⟩) total makers
      (fun p y x Ps l0 _ pr _ gr _ _ _ _ _ _ _ => wp_known ⟨p, y, x, Ps, l0, pr, gr⟩) (by simp) (by simp) (by simp) (by simp)
end

variable {W V : World} {us : List Nat} {s u : State}

/-- The facts about a state before a declaration stay true for a larger theory, when the new constants are not structures and have no known name. -/
theorem Drafted.larger (f : Drafted W s) (b : Smaller W V) (old : ∀ r, V.rules r → W.rules r) (k : ∀ {n : Nat} {q}, V.constants n = some q → W.constants n = some q ∨ Shown s n ∧ s.array "nameKnown" n = 0) :
    Drafted V s :=
  { f with
    stated := fun c e => by
      have st := f.stated c e
      obtain ⟨n, q, t, e1, e2, r⟩ := st.type
      refine ⟨⟨n, q, t, e1, b.constants e2, r⟩, fun z => ?_⟩
      obtain ⟨n, ps, T, X, v, e1, e2, e3, r⟩ := st.value z
      exact ⟨n, ps, T, X, v, e1, b.constants e2, b.rules e3, r⟩
    ruled := fun c k h => (f.ruled c k h).larger b fun _ _ i r hr => i r (old r hr)
    shown := fun q => (k q).elim (fun q => f.shown q) And.left
    unnamed := fun q => (k q).elim (fun q => f.unnamed q) And.right }

theorem Filed.larger (f : Filed W s) (b : Smaller W V) (old : ∀ r, V.rules r → W.rules r) (k : ∀ {n : Nat} {q}, V.constants n = some q → W.constants n = some q ∨ Usual s n ∧ s.array "nameKnown" n = 0) :
    Filed V s :=
  { f.toDrafted.larger b old fun q => (k q).imp id fun h => ⟨.inl h.1, h.2⟩ with kinds := fun q => (k q).elim (fun q => f.kinds q) fun h => .inl h.1 }

theorem grow_staged (s : State) (v : Int) : Grow s (staged s v) := by
  refine ⟨fun _ _ d => den_of_arrays (s := s) (t := staged s v) rfl d, by simp [staged], by simp [staged], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => ?_⟩
  exact Unmoved.both (.apart (as := []) (cs := ["currentStage"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [staged, m]) ‹_›

/-- The next stage: the state stays correct when each new visible constant is in the theory and has no special name. -/
theorem Plain.staged {v : Int} (b : Plain W us s) (new : ∀ c, Visible (staged s v) c → Visible s c ∨ Stated W s c ∧ ∀ k ∈ [1, 2, 3, 21, 22], s.array "knownName" k ≠ c) :
    Plain W us (Shell.staged s v) := by
  have g := grow_staged s v
  have ar : ∀ a ∈ plainNames, (Shell.staged s v).array a = s.array a := fun _ _ => rfl
  have cd : (Shell.staged s v).scalar "currentDeclaration" = s.scalar "currentDeclaration" := by simp [Shell.staged]
  have ps : (Shell.staged s v).scalar "propositionSort" = s.scalar "propositionSort" := by simp [Shell.staged]
  exact {
    stated := fun c e => (new c e).elim (fun e => (b.stated c e).same g ar) fun e => e.1.same g ar
    kinds := fun k => (b.kinds k).imp (fun h => h.same fun _ _ => rfl) fun h => h
    ruled := fun c k h => (b.ruled c k (h.back (fun _ _ => rfl) cd)).same g fun _ _ => rfl
    singled := fun c => by unfold Singular; rw [cd]; exact b.singled c
    unnamed := b.unnamed
    special := fun k m e => (new _ e).elim (b.special k m) fun e => e.2 k m rfl
    names := b.names, count := b.count, bounds := b.bounds
    active := fun m q => b.active m (by rw [cd] at q; exact q)
    checked := fun i q => let ⟨x, A, h, k, r⟩ := b.checked i q; ⟨x, A, g.holds h, g.holds k, r⟩
    plain := fun i q => let ⟨x, A, h, k, r⟩ := b.plain i q; ⟨x, A, g.holds h, g.holds k, r⟩
    parents := b.parents.grow g rfl
    family := fun c q => (b.family c q).same g ar
    cached := b.cached.grow g rfl rfl rfl
    proposition := by rw [ps]; exact g.holds b.proposition }

theorem families_constant {name type} : ∀ {k : Nat} (_ : ∀ i j, i < j → j < k → name i ≠ name j) {j}, j < k →
    (W.families us name type k).constants (name j) = some ⟨us, type j, none⟩
  | 0, _, _, h => absurd h (by omega)
  | k + 1, one, j, h => by
    simp only [World.families, World.declare, Env.add]
    by_cases e : j = k
    · subst e; simp
    · rw [if_neg (one j k (by omega) (by omega))]
      exact families_constant (fun i j a b => one i j a (by omega)) (by omega)

theorem families_known {name type} : ∀ {k d q}, (W.families us name type k).constants d = some q → W.constants d = some q ∨ ∃ j, j < k ∧ name j = d
  | 0, _, _, h => .inl h
  | k + 1, d, q, h => by
    simp only [World.families, World.declare, Env.add] at h
    split at h
    · rename_i e; exact .inr ⟨k, by omega, e.symm⟩
    · exact (families_known h).imp id fun ⟨j, a, b⟩ => ⟨j, by omega, b⟩

/-- The theory with the families is a theory without structures. -/
theorem families_definitional (df : Definitional W) {name type} {k : Nat} (fd : Founded (W.families us name type k)) (small : ∀ j, j < k → name j < 2 ^ 64) :
    Definitional (W.families us name type k) where
  founded := fd
  shapes d := by rw [families_shapes]; exact df.shapes d
  small h := (families_known h).elim (fun h => df.small h) fun ⟨j, a, b⟩ => b ▸ small j a

/-- The theory with the families comes from accepted declarations. -/
theorem families_assembled (as : Assembled W) {name type} {k : Nat} (one : ∀ i j, i < j → j < k → name i ≠ name j)
    (fresh : ∀ j, j < k → W.constants (name j) = none) (sees : ∀ j, j < k → ∃ t, Sees (fun _ => none) 0 t (type j))
    (ty : ∀ j, j < k → ∃ l, Judge W us [] (typed (type j) (.sort l))) : Assembled (W.families us name type k) := by
  induction k with
  | zero => exact as
  | succ k ih =>
    have o : ∀ i j, i < j → j < k → name i ≠ name j := fun i j a b => one i j a (by omega)
    have fr : ∀ j, j < k → W.constants (name j) = none := fun j q => fresh j (by omega)
    obtain ⟨t, st⟩ := sees k (by omega)
    obtain ⟨l, j⟩ := ty k (by omega)
    exact .declare (ih o fr (fun j q => sees j (by omega)) fun j q => ty j (by omega))
      (families_fresh (fun j q => one j k q (by omega)) (fresh k (by omega))) (Judge.larger (families_larger o fr) j) st

/-- More facts from the loader about a group: its constructors, and its constants in the first two stages. The constructor `i` of the family `j` has the
name `maker j i` and the type `form j i`. No family is a structure. -/
structure GroupLoaded (s : State) (types : Nat) (number : Nat → Nat) (name : Nat → Nat) (starts : Nat → Int) (maker : Nat → Nat → Nat) (form : Nat → Nat → Expr) : Prop where
  family : ∀ j : Nat, j < types → s.array "constantKind" (name j) = 6 ∧ s.array "nameKnown" (name j) = 0 ∧
    (s.array "inductiveConstructorCount" (name j) ≠ 1 ∨ s.array "inductiveIndices" (name j) ≠ 0) ∧ name j < 2 ^ 64 ∧
    ∀ k ∈ [1, 2, 3, 21, 22], s.array "knownName" k ≠ name j
  makers : ∀ j : Nat, j < types → Makers s (name j) (starts j) (number j)
  total : before number types ≤ 65535
  first : ∀ c, s.array "constantJob" c = s.scalar "currentDeclaration" → s.array "constantStage" c ≤ 1 → ∃ j, j < types ∧ c = name j
  valueless : Valueless s
  types : ∀ j i : Nat, j < types → i < number j → s.array "constructorList" (starts j + i) = maker j i ∧
    ∃ t, Holds s (s.array "constantType" (maker j i)) t ∧ Closes t ∧ Sees (fun _ => none) 0 t (form j i)

/-- The conditions for the phases of `check_inductive`. The theory `V` has the families of the group. -/
theorem group_sites {V : World} {vs : List Nat} (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs) :
    (∀ p, Prepared u start types p → ∀ j : Nat, j < types →
      ∃ t, TypeSite (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (Limited V vs) (Shared V vs) p (p.array "groupNames" j) t) ∧
    Valueless u ∧
    (∀ p x y Ps l0, Prepared u start types p → TypesRead (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
      (fun Rs => ∃ S G, Laid V vs Rs S G) p (u.scalar "stackTop") pcount types x Ps l0 → Calmly (plainSetting V vs) x y → (plainSetting V vs).good (staged y 1)) ∧
    (∀ p y, Prepared u start types p → Beyond ["familyHead", "familyName"] ["familyLevel", "familyCount", "currentStage"] p y →
      y.scalar "currentStage" = 1 → ∀ j : Nat, j < types → Makers y (y.array "groupNames" j) (starts j) (number j) ∧
        ∀ i : Nat, i < number j → ∃ t, TypeSite (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (Limited V vs) (Shared V vs) y
          (y.array "constructorList" (starts j + i)) t) := by
  have sw := dv.founded.tight
  have w := fv.begun_wide e sub
  have gr := (e.grow fv).2.2
  let T := typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have cd : u.scalar "currentDeclaration" = s.scalar "currentDeclaration" := e.scalars _ (by decide)
  have grown : ∀ {p}, Prepared u start types p → Grow s p := fun pr =>
    gr.trans (w.group (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars).2.1
  have pa : ∀ {p}, Prepared u start types p → ∀ a ∈ fixedNames, a ≠ "groupNames" → p.array a = s.array a := fun pr a m q =>
    (pr.arrays a q).trans (e.arrays a (by rintro rfl; revert m; decide))
  have pd : ∀ {p}, Prepared u start types p → p.scalar "currentDeclaration" = s.scalar "currentDeclaration" := fun pr =>
    (pr.scalars _ (by decide)).trans cd
  have named : ∀ {p}, Prepared u start types p → ∀ j : Nat, j < types → p.array "groupNames" j = name j := fun pr j q => by
    rw [pr.names j q, e.arrays _ (by decide)]; exact (g.families j q).1
  have sort : ∀ {t x l}, Sees (fun _ => none) 0 t x → TypedAt V vs 1 t (.sort l) → Judge V vs [] (typed x (.sort l)) := fun st h => by
    obtain ⟨x', S, a, e, j⟩ := (h _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
    cases e
    rwa [a.unique st] at j
  have site : ∀ {z : State} {c : Int} {t x}, Holds z (z.array "constantType" c) t → Closes t → Sees (fun _ => none) 0 t x →
      TypeSite T (Limited V vs) (Shared V vs) z c t := fun h cl st =>
    ⟨h, cl, ⟨_, _, empty_standing, ⟨_, st⟩, fun q => absurd rfl q⟩, fun l tt => ⟨_, _, _, _, .nil, st, sort st tt⟩⟩
  refine ⟨fun p pr j q => ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, t, h, cl, st⟩ := g.families j q
    rw [named pr j q]
    exact ⟨t, site (by rw [pa pr _ (by decide) (by decide)]; exact (grown pr).holds h) cl st⟩
  · intro c q
    rw [e.arrays _ (by decide), cd] at q
    rw [e.arrays _ (by decide)]
    exact b.valueless c q
  · intro p x y Ps l0 pr tr cy
    have gy : Grow s y := (grown pr).trans (tr.beyond.grow.trans cy.1.grow)
    have ay : ∀ a ∈ fixedNames, a ≠ "groupNames" → y.array a = s.array a := fun a m q =>
      (cy.1.arrays a m).trans ((tr.beyond.arrays a m (by simp)).trans (pa pr a m q))
    have dy : y.scalar "currentDeclaration" = s.scalar "currentDeclaration" :=
      (cy.1.scalars _ (by decide)).trans ((tr.beyond.scalars _ (by decide) (by decide)).trans (pd pr))
    refine Plain.staged (s := y) (W := V) cy.1.inv.good fun d v => ?_
    unfold Visible at v ⊢
    rw [show (staged y 1).array = y.array from rfl, show (staged y 1).scalar "currentDeclaration" = y.scalar "currentDeclaration" by simp [staged],
      show (staged y 1).scalar "currentStage" = 1 by simp [staged]] at v
    rcases v with ⟨v0, v | ⟨v1, v2⟩⟩
    · exact .inl ⟨v0, .inl v⟩
    rw [ay _ (by decide) (by decide), dy] at v1
    rw [ay _ (by decide) (by decide)] at v2
    obtain ⟨j, q, rfl⟩ := b.first d v1 v2
    have k := b.family j q
    obtain ⟨_, t, h, cl, st⟩ := g.families j q
    refine .inr ⟨⟨⟨name j, _, t, rfl, cst j q, ⟨?_, nd, ?_⟩, cl, st⟩, fun z => ?_⟩, fun i m => by rw [ay _ (by decide) (by decide)]; exact k.2.2.2.2 i m⟩
    · rw [ay _ (by decide) (by decide), ty j q]; exact g.levels.grow gy
    · rw [ay _ (by decide) (by decide)]; exact gy.holds h
    · rw [ay _ (by decide) (by decide)] at z
      have := k.1
      omega
  · intro p y pr bd _ j q
    have gy : Grow s y := (grown pr).trans bd.grow
    have ay : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → y.array a = s.array a := fun a m q =>
      (bd.arrays a m (fun h => q (List.mem_cons_of_mem _ h))).trans (pa pr a m (by rintro rfl; exact q (by decide)))
    have mk := b.makers j q
    refine ⟨?_, fun i hi => ?_⟩
    · rw [bd.arrays _ (by decide) (by decide), named pr j q]
      exact ⟨by rw [ay _ (by decide) (by decide)]; exact mk.start, by rw [ay _ (by decide) (by decide)]; exact mk.total, mk.low, mk.small⟩
    · obtain ⟨e1, t, h, cl, st⟩ := b.types j i q hi
      rw [ay "constructorList" (by decide) (by decide), e1]
      exact ⟨t, site (by rw [ay _ (by decide) (by decide)]; exact gy.holds h) cl st⟩

/-- When the kernel accepts a group after a definitional file, the type of each constructor is a type in the theory with the families. -/
theorem makers_typed (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V) {c start types pcount number name type starts maker form}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 51 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none) {n} :
    Runs program n "check_declaration" [] s fun _ _ => Assembled (W.families us name type types) ∧ Definitional (W.families us name type types) ∧ Smaller W (W.families us name type types) ∧
      ∀ j i : Nat, j < types → i < number j → ∃ l, Judge (W.families us name type types) us [] (typed (form j i) (.sort l)) := by
  have r0 := reg W as
  refine Runs.next ((families_typed df (r0.injective _) (r0.unique _) (r0.conservative _) (r0.firing _) f g room).mono fun _ _ h => h) fun ⟨nd, ty⟩ => ?_
  have big : Smaller W (W.families us name type types) := families_larger one fresh
  have dv : Definitional (W.families us name type types) := families_definitional df
    (families_founded df one fresh (fun j q => let ⟨_, t, _, _, st⟩ := g.families j q; ⟨t, st⟩) fun j q => (ty j q).1) fun j q => (b.family j q).2.2.2.1
  have av : Assembled (W.families us name type types) :=
    families_assembled as one fresh (fun j q => let ⟨_, t, _, _, st⟩ := g.families j q; ⟨t, st⟩) fun j q => (ty j q).1
  have cst : ∀ j, j < types → (W.families us name type types).constants (name j) = some ⟨us, type j, none⟩ := fun j q => families_constant one q
  have fv : Filed (W.families us name type types) s := f.larger big (fun _ h => families_rules h) fun q => (families_known q).imp id fun ⟨j, a, e⟩ => by
    subst e
    have k := b.family j a
    exact ⟨.inr (.inl ⟨k.1, k.2.2.1⟩), k.2.1⟩
  generalize W.families us name type types = V at big dv av cst fv ⊢
  have rv := reg V av
  have inj : Injective V us := rv.injective us
  have uniq : Unique V us := rv.unique us
  have cons : Conservative V us := rv.conservative us
  have fire : Firing V us := rv.firing us
  have sw := dv.founded.tight
  have lw := dv.founded.lawful us
  refine Runs.mono (Q := fun _ _ => ∀ j i : Nat, j < types → i < number j → ∃ l, Judge V us [] (typed (form j i) (.sort l))) ?_ fun _ _ h => ⟨av, dv, big, h⟩
  refine group_declaration (us := us) g.head g.kind g.levels (fun m => by have := f.idle m; omega) (start := start) (types := types) (number := number) (fun u b => ?_) fun u e m r _ => ?_
  · have l := g.listed
    have cd := b.scalars "currentDeclaration" (by decide)
    exact ⟨by rw [b.arrays _ (by decide), cd]; exact l.first, by rw [b.arrays _ (by decide), cd]; exact l.families, l.low, l.few,
      fun j q => by rw [b.arrays _ (by decide), b.arrays _ (by decide)]; exact l.counts j q, l.small⟩
  have w := fv.begun e
  have gr := (e.grow fv.toDrafted).2.2
  let T := typing sw inj uniq cons (plainSetting V us) (plain_meant V us)
  have C : ∀ n, Correct (plainSetting V us) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting V us) (plain_meant V us)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, e.fuel, e.scalars "walkEpoch" (by decide)]
  have cd : u.scalar "currentDeclaration" = s.scalar "currentDeclaration" := e.scalars _ (by decide)
  have grown : ∀ {p}, Prepared u start types p → Grow s p := fun pr =>
    gr.trans (w.group (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars).2.1
  have pa : ∀ {p}, Prepared u start types p → ∀ a ∈ fixedNames, a ≠ "groupNames" → p.array a = s.array a := fun pr a m q =>
    (pr.arrays a q).trans (e.arrays a (by rintro rfl; revert m; decide))
  have pd : ∀ {p}, Prepared u start types p → p.scalar "currentDeclaration" = s.scalar "currentDeclaration" := fun pr =>
    (pr.scalars _ (by decide)).trans cd
  have named : ∀ {p}, Prepared u start types p → ∀ j : Nat, j < types → p.array "groupNames" j = name j := fun pr j q => by
    rw [pr.names j q, e.arrays _ (by decide)]; exact (g.families j q).1
  have sort : ∀ {t x l}, Sees (fun _ => none) 0 t x → TypedAt V us 1 t (.sort l) → Judge V us [] (typed x (.sort l)) := fun st h => by
    obtain ⟨x', S, a, e, j⟩ := (h _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
    cases e
    rwa [a.unique st] at j
  obtain ⟨sites, valueless, enter, made⟩ := group_sites dv inj uniq cons fv.toDrafted g b nd (fun j q => (ty j q).2) cst e (fun _ m => m)
  refine Runs.mono (headers_phase (T := T) (start := start) (types := types) (pcount := pcount) (number := number) (starts := starts) (ns := us)
    (limits sw _ (plain_meant V us)) (sharing sw inj uniq cons _ (plain_meant V us)) plain_maintains.comparing (fun n => (C n).others.sort) (fun n => (C n).full)
    (fun n => (C n).others.equal) w (plain_defines dv uniq w.good) g.listed.low g.listed.few (by rw [cu]; exact room)
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide)]; exact g.parameters) g.few
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide), g.first]; exact g.levels.grow gr) sites valueless enter b.total made) fun _ _ k j i hj hi => ?_
  · obtain ⟨p, y, x, Ps, l0, pr, rd⟩ := k
    have bd := rd.before
    have gy : Grow s y := (grown pr).trans bd.grow
    have ay : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → y.array a = s.array a := fun a m q =>
      (bd.arrays a m (fun h => q (List.mem_cons_of_mem _ h))).trans (pa pr a m (by rintro rfl; exact q (by decide)))
    obtain ⟨t', P', hr⟩ := rd.headers j hj i hi
    have so := hr.source
    obtain ⟨e1, t, h, _, st⟩ := b.types j i hj hi
    rw [bd.arrays "groupNames" (by decide) (by decide), named pr j hj, ay "inductiveConstructorStart" (by decide) (by decide), (b.makers j hj).start,
      ay "constructorList" (by decide) (by decide), e1, ay "constantType" (by decide) (by decide)] at so
    obtain rfl := so.unique (gy.holds h)
    obtain ⟨l, tt⟩ := hr.typed
    exact ⟨l, sort st tt⟩

/-- The theory with more constants that have a type and no value. -/
def _root_.Lanoda.Full.World.declares (W : World) (us : List Nat) : List (Nat × Expr) → World
  | [] => W
  | a :: l => (W.declares us l).declare a.1 us a.2

theorem declares_rules : ∀ {cs : List (Nat × Expr)} {W : World} {r}, (W.declares us cs).rules r → W.rules r
  | [], _, _, h => h
  | _ :: cs, _, _, h => declares_rules (cs := cs) h

/-- New constants with distinct names and correct types give a theory that is ready for the next check. -/
theorem declares_ready (as : Assembled W) (df : Definitional W) : ∀ {l : List (Nat × Expr)}, (l.map Prod.fst).Nodup →
    (∀ a ∈ l, W.constants a.1 = none ∧ a.1 < 2 ^ 64 ∧ (∃ t, Sees (fun _ => none) 0 t a.2) ∧ ∃ l, Judge W us [] (typed a.2 (.sort l))) →
    Assembled (W.declares us l) ∧ Definitional (W.declares us l) ∧ Smaller W (W.declares us l) ∧
      ∀ d, d ∉ l.map Prod.fst → (W.declares us l).constants d = W.constants d
  | [], _, _ => ⟨as, df, .refl W, fun _ _ => rfl⟩
  | a :: l, nd, h => by
    obtain ⟨na, nl⟩ := List.nodup_cons.1 nd
    obtain ⟨as', df', b, old⟩ := declares_ready as df nl fun x m => h x (List.mem_cons_of_mem _ m)
    obtain ⟨f, sm, ⟨t, st⟩, k, j⟩ := h a (List.mem_cons_self ..)
    have fr : (W.declares us l).constants a.1 = none := by rw [old _ na]; exact f
    have j' := Judge.larger b j
    refine ⟨.declare as' fr j' st, ⟨Founded.declare df'.founded fr j' st fun ms => projective_none df'.shapes, df'.shapes, fun {d q} e => ?_⟩,
      b.trans (smaller_declare fr), fun d m => ?_⟩
    · simp only [World.declares, World.declare, Env.add] at e
      split at e
      · rename_i e'; rw [e']; exact sm
      · exact df'.small e
    · simp only [List.map_cons, List.mem_cons, not_or] at m
      simp only [World.declares, World.declare, Env.add]
      rw [if_neg m.1]
      exact old d m.2

/-- The constructors of a group with their types. -/
def makerList (types : Nat) (number : Nat → Nat) (maker : Nat → Nat → Nat) (form : Nat → Nat → Expr) : List (Nat × Expr) :=
  (List.range types).flatMap fun j => (List.range (number j)).map fun i => (maker j i, form j i)

/-- When the kernel accepts a group after a definitional file, the theory with its families and its constructors is ready for the recursors. The theorem
does not say that the constructors are positive, or that their universes are small enough. -/
theorem makers_sound (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V) {c start types pcount number name type starts maker form}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 51 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64) {n} :
    Runs program n "check_declaration" [] s fun _ _ => Assembled ((W.families us name type types).declares us (makerList types number maker form)) ∧
      Definitional ((W.families us name type types).declares us (makerList types number maker form)) ∧
      Smaller W ((W.families us name type types).declares us (makerList types number maker form)) := by
  refine (makers_typed as df reg f g b room one fresh).mono fun _ _ ⟨av, dv, big, ty⟩ => ?_
  obtain ⟨x, y, z, _⟩ := declares_ready (us := us) av dv apart fun a m => by
    simp only [makerList, List.mem_flatMap, List.mem_range, List.mem_map] at m
    obtain ⟨j, hj, i, hi, rfl⟩ := m
    obtain ⟨_, t, _, _, st⟩ := b.types j i hj hi
    exact ⟨(new j i hj hi).1, (new j i hj hi).2, ⟨t, st⟩, ty j i hj hi⟩
  exact ⟨x, y, big.trans z⟩
end Lanoda.Shell
