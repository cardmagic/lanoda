import Lanoda.Shell.Plain
import Lanoda.Shell.Turn
import Lanoda.Shell.Constancy
/-! One declaration of a file with only definitions, theorems, and opaque values. The conditions are about the tables of the kernel, and not about
its results. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The kernel checked the constant in an earlier declaration. -/
def Earlier (s : State) (c : Int) : Prop := s.array "constantJob" c ≠ 0 ∧ s.array "constantJob" c < s.scalar "currentDeclaration"

/-- The state before a declaration. The theory `W` has the declarations before it. It can also have constants of the declaration that comes next. -/
structure Drafted (W : World) (s : State) : Prop where
  rested : Rested s
  zeroed : Zeroed s
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"
  epoch : 0 ≤ s.scalar "walkEpoch"
  limit : 0 ≤ s.scalar "fuelLimit"
  cost : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" ≤ 2 ^ 61
  positive : 0 < s.scalar "currentDeclaration"
  epochs : s.scalar "failureEpoch" ≤ s.scalar "currentDeclaration"
  unfolded : ∀ i, s.array "unfoldStamp" i < s.scalar "currentDeclaration"
  idle : ∀ m, s.array "activeLevel" m < s.scalar "currentDeclaration"
  stage : ∀ c, s.array "constantJob" c ≠ 0 → 0 < s.array "constantStage" c
  typed : ∀ c, (∃ us, Names s (s.array "constantLevels" c) us) ∧ (s.array "constantType" c = 0 ∨ ∃ t, Holds s (s.array "constantType" c) t)
  listed : ∀ k, 0 ≤ s.array "knownName" k
  stated : ∀ c, Earlier s c → Stated W s c
  shown : ∀ {n : Nat} {q}, W.constants n = some q → Shown s n
  unnamed : ∀ {n : Nat} {q}, W.constants n = some q → s.array "nameKnown" n = 0
  special : ∀ k ∈ [1, 2, 3, 21, 22], ¬Earlier s (s.array "knownName" k)
  names : ∀ k ∈ [2, 3, 21], ∀ a b, s.array "nameKnown" a = k → s.array "nameKnown" b = k → a = b
  count : ∀ c, s.array "constantKind" c = 7 → 0 ≤ s.array "constructorParameters" c ∧ s.array "constructorParameters" c < 2 ^ 60
  bounds : ∀ c, s.array "constantKind" c = 8 → ∃ a b d e : Nat, s.array "recursorParameters" c = a ∧ s.array "recursorMotives" c = b ∧
    s.array "recursorMinors" c = d ∧ s.array "recursorIndices" c = e ∧ a + b + d ≤ 2 ^ 28 ∧ e ≤ 2 ^ 28
  family : ∀ c, s.array "recursorFamily" c ≠ 0 → FamilyOf s c (s.array "recursorFamily" c)
  ruled : ∀ c k, Ruled s c k → Backed W s c k
  singled : ∀ c, s.array "constantKind" c = 8 → s.array "constantJob" c ≠ 0 → ¬Singular s c
  cached : Cached s
  proposition : Holds s (s.scalar "propositionSort") (.sort .zero)
  one : Den s (s.scalar "oneLevel") (.succ .zero)

/-- The same facts, when each recursor of the theory is from an earlier declaration. -/
structure Filed (W : World) (s : State) : Prop extends Drafted W s where
  kinds : ∀ {n : Nat} {q}, W.constants n = some q → Usual s n ∨ s.array "constantKind" n = 8 ∧ Earlier s n
  shown := fun k => (kinds k).imp id And.left

/-- The declaration that the kernel checks now. The loader gives these facts. -/
structure Pending (W : World) (s : State) (c : Nat) (us : List Nat) (k : Int) (t v : Term) (x y : Expr) : Prop where
  name : s.array "declName" (s.scalar "currentDeclaration") = c
  kind : s.array "declarationKind" (s.scalar "currentDeclaration") = k
  sort : k = 2 ∨ k = 3 ∨ k = 4
  job : s.array "constantJob" c = s.scalar "currentDeclaration"
  alone : ∀ d, s.array "constantJob" d = s.scalar "currentDeclaration" → d = c
  tag : s.array "constantKind" c = k
  unlisted : ∀ j ∈ [1, 2, 3, 21, 22], s.array "knownName" j ≠ c
  unknown : s.array "nameKnown" c = 0
  levels : Names s (s.array "constantLevels" c) us
  type : Holds s (s.array "constantType" c) t
  value : Holds s (s.array "constantValue" c) v
  closedType : Closes t
  closedValue : Closes v
  seesType : Sees (fun _ => none) 0 t x
  seesValue : Sees (fun _ => none) 0 v y
  fresh : W.constants c = none
  small : c < 2 ^ 64

variable {W : World} {us : List Nat} {s u : State}

theorem Begun.grow (f : Drafted W s) (b : Begun us s u) : Core u ∧ Tables u ∧ Grow s u :=
  stores_keep f.rested.core f.rested.tables (fun a m => b.arrays a (by rintro rfl; revert m; decide))
    fun x m => b.scalars x (by intro n; revert m; simp only [List.mem_cons, List.not_mem_nil, or_false] at n; rcases n with rfl | rfl | rfl <;> decide)

/-- After the first assignments of `check_declaration`, the state is correct. -/
theorem Drafted.begun_wide {vs : List Nat} (f : Drafted W s) (b : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs) : Inv (plainSetting W vs) u := by
  obtain ⟨co, ta, gr⟩ := b.grow f
  have ar : ∀ a, a ≠ "activeLevel" → u.array a = s.array a := b.arrays
  have cd : u.scalar "currentDeclaration" = s.scalar "currentDeclaration" := b.scalars _ (by decide)
  have we : u.scalar "walkEpoch" = s.scalar "walkEpoch" := b.scalars _ (by decide)
  have sh : ∀ a ∈ plainNames, a ≠ "activeLevel" → u.array a = s.array a := fun a _ => ar a
  have seen : ∀ {c}, Visible u c → Earlier s c := by
    intro c v
    unfold Visible at v
    rw [ar _ (by decide), ar _ (by decide), cd, b.stage] at v
    refine ⟨v.1, v.2.resolve_right fun q => ?_⟩
    have := f.stage c v.1
    omega
  have empty : ∀ a ∈ cacheNames, ∀ i, u.array a i = 0 := fun a m i => by
    rw [ar a (by rintro rfl; revert m; decide)]; exact f.rested.caches a m i
  have fam : ∀ {c F}, FamilyOf s c F → FamilyOf u c F := by
    rintro c F ⟨ps, x, k, D, b', ls, vs, e, r⟩
    refine ⟨ps, x, k, D, b', ls, vs, e.grow gr (ar _ (by decide)) (ar _ (by decide)), ?_⟩
    rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]
    exact r
  refine ⟨co, ta, fun i => by rw [ar _ (by decide)]; exact f.zeroed i, fun c => by rw [ar _ (by decide), we]; exact f.stamps c, ?_, ?_, ?_, ?_,
    (gr.numerals f.rested.numerals).1⟩
  · refine ⟨by rw [b.fuel]; exact f.limit, by rw [we]; exact f.epoch, ?_, ?_⟩
    · have := f.cost; simp only [Lanoda.Shell.cost, we, b.fuel]; omega
    · rw [b.scalars _ (by decide), f.rested.stack]; decide
  · intro i q
    rw [ar _ (by decide), b.epoch] at q
    exact absurd q (by have := f.unfolded i; omega)
  · intro a m i q
    exact (q (empty a (by clear q; revert a; decide) i)).elim
  · refine Plain.mk (fun c v => ?_) (fun k => (f.shown k).imp (fun h => h.same fun a m => ar a (by rintro rfl; revert m; decide)) fun h => by rwa [ar _ (by decide)]) (fun k => by rw [ar _ (by decide)]; exact f.unnamed k)
      (fun k m v => f.special k m (by rw [ar "knownName" (by decide)] at v; exact seen v)) (by rw [ar _ (by decide)]; exact f.names)
      (fun c => by rw [ar _ (by decide), ar _ (by decide)]; exact f.count c)
      (fun c => by rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]; exact f.bounds c)
      (fun c k h => (f.ruled c k (h.back (fun a m => ar a (by rintro rfl; revert m; decide)) cd)).same gr fun a m => ar a (by rintro rfl; revert m; decide))
      (fun c => by unfold Singular; rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), cd]; exact f.singled c)
      (fun m q => sub m ((b.active m).1 (by rw [← cd]; exact q))) (fun i q => (q (empty _ (by decide) i)).elim) (fun i q => (q (empty _ (by decide) i)).elim)
      (fun i q => (q (empty _ (by decide) i)).elim) (fun c q => ?_)
      (f.cached.grow gr (ar _ (by decide)) (ar _ (by decide)) (ar _ (by decide)))
      (by rw [b.scalars _ (by decide)]; exact gr.holds f.proposition)
    · have st := f.stated c (seen v)
      obtain ⟨n, q, x, e, k, en, cl, sx⟩ := st.type
      refine ⟨⟨n, q, x, e, k, en.grow gr (ar _ (by decide)) (ar _ (by decide)), cl, sx⟩, fun z => ?_⟩
      rw [ar _ (by decide)] at z
      obtain ⟨n, ps, T, V, v, e, k, ru, en, cl, sv⟩ := st.value z
      exact ⟨n, ps, T, V, v, e, k, ru, en.grow gr (ar _ (by decide)) (ar _ (by decide)), cl, sv⟩
    · rw [ar _ (by decide)] at q ⊢; exact fam (f.family c q)

theorem Drafted.begun (f : Drafted W s) (b : Begun us s u) : Inv (plainSetting W us) u := f.begun_wide b fun _ m => m

/-- An accepted declaration keeps the theory definitional. -/
theorem Definitional.define (df : Definitional W) {c : Nat} {k : Int} {T V : Expr} {t v : Term} (fresh : W.constants c = none) (small : c < 2 ^ 64)
    (a : Accepted W us k T V) (st : Sees (fun _ => none) 0 t T) (sv : Sees (fun _ => none) 0 v V) : Definitional (W.define c us T V) where
  founded := df.founded.define_plain df.shapes fresh a st sv
  shapes := df.shapes
  small := by
    intro d q h
    simp only [World.define, Env.add] at h
    split at h
    · subst d; exact small
    · exact df.small h

/-- The state `u` has all facts of a correct state. Only `currentStage` and `stackTop` can differ. -/
def Finished (W : World) (us : List Nat) (u : State) : Prop := ∃ z, Inv (plainSetting W us) z ∧ u.array = z.array ∧
  ∀ x, x ≠ "currentStage" → x ≠ "stackTop" → u.scalar x = z.scalar x

/-- `check_declaration` for a definitional file: the theory accepts the type and the value, and the final state is correct. -/
theorem definitional_check (df : Definitional W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (fire : Firing W us) {c : Nat} {k : Int}
    {t v : Term} {x y : Expr} (f : Filed W s) (p : Pending W s c us k t v x y) {n} :
    Runs program n "check_declaration" [] s fun _ u => Accepted W us k x y ∧ Finished W us u := by
  have start : ∀ u, Begun us s u → Naming (plainSetting W us) (s.array "knownName") u ∧ Defines (plainSetting W us) u ∧
      Holds u (u.array "constantType" c) t ∧ Holds u (u.array "constantValue" c) v := fun u b => by
    have w := f.begun b
    have gr := (b.grow f.toDrafted).2.2
    refine ⟨⟨w, b.arrays _ (by decide), ?_⟩, plain_defines df uniq w.good, ?_, ?_⟩
    · rw [b.scalars _ (by decide)]; exact gr.level _ _ f.one
    · rw [b.arrays _ (by decide)]; exact gr.holds p.type
    · rw [b.arrays _ (by decide)]; exact gr.holds p.value
  refine Runs.mono (declaration_sound (nat := 0) df.founded.tight (df.founded.lawful us) inj uniq cons (plainSetting W us) (plain_meant W us)
    (plain_tidy df inj uniq cons) plain_maintains (plain_units df) (plain_records df) (plain_hidden df) (plain_computes df uniq fire) plain_singles plain_quotients
    (plain_numbering df) plain_calculates (plain_open df inj uniq cons) (N := s.array "knownName") f.listed p.name p.kind p.sort p.levels
    (fun m => by have := f.idle m; omega) start p.closedType p.closedValue p.seesType p.seesValue (K2 := Finished W us)
    fun _ m u z b _ w => certify_operation_other ?_ ⟨z, w.1.inv, rfl, fun x q _ => set_other _ q⟩) fun _ u h => ⟨h.1, ?_⟩
  · have e : z.array "nameKnown" c = 0 := by rw [w.1.arrays _ (by decide), b.arrays _ (by decide)]; exact p.unknown
    exact .inl (by show z.array "nameKnown" c < 4; omega)
  · rcases p.sort with q | q
    · exact h.2.1.operation q
    · exact ⟨u, h.2.1.inv q, rfl, fun _ _ _ => rfl⟩

/-- The work of a declaration keeps each permanent term. -/
theorem Sturdy.grow (h : Core s) (w : Sturdy s u) (nu : Numerals u) : Grow s u where
  level i l d := w.levels.den h.levels d
  nodes := w.nodes.count.2.1
  pairs := w.pairs.more
  node a m i l := w.nodes.stay a m i l.2
  pair a m i l := w.pairs.stay a m i l.2
  numerals _ := ⟨nu, w.naturals.more, w.naturals.low, fun j _ q => w.naturals.stay _ (by decide) j q, fun j _ q => w.naturals.stay _ (by decide) j q,
    fun j _ q => w.naturals.digits j q⟩

/-- The steps of the job loop that write no table of the kernel: the counts and the status of a declaration, and the number of the next one. -/
def loopNames : List String := ["declarationNodes", "declarationFuel", "declarationStatus"]
def loopCounts : List String := ["currentDeclaration", "result", "nodeLow", "nodeSpan", "pairLow", "pairSpan", "levelLow", "levelSpan", "naturalLow", "naturalSpan",
  "limbLow", "limbSpan", "workers"]

/-- Tables that hold no terms, no levels, no names, and no numbers. -/
def aloofNames : List String := loopNames ++ ["constantKind", "constantType", "declarationKind", "declarationTypes", "constructorList"]

theorem Outside.aloof (o : Outside loopNames loopCounts s u) : Outside aloofNames loopCounts s u :=
  ⟨fun a q => o.arrays a fun m => q (List.mem_append_left _ m), o.scalars⟩

theorem Sturdy.beside {p : State} (w : Sturdy p s) (o : Outside aloofNames loopCounts s u) : Sturdy p u := by
  have a : ∀ {l : List String}, (∀ x ∈ l, x ∉ aloofNames) → ∀ x ∈ l, u.array x = s.array x := fun h x m => o.arrays x (h x m)
  have c : ∀ {l : List String}, (∀ x ∈ l, x ∉ loopCounts) → ∀ x ∈ l, u.scalar x = s.scalar x := fun h x m => o.scalars x (h x m)
  exact ⟨caches_reads s u (a (by decide)) (c (by decide)) w.caches, levels_local s u (a (by decide)) (c (by decide)) w.levels,
    nodes_local s u (a (by decide)) (c (by decide)) w.nodes, pairs_local s u (a (by decide)) (c (by decide)) w.pairs,
    naturals_local s u (a (by decide)) (c (by decide)) w.naturals,
    ⟨(o.scalars _ (by decide)).trans w.bases.pair, (o.scalars _ (by decide)).trans w.bases.natural⟩⟩

theorem Rested.beside (r : Rested s) (o : Outside aloofNames loopCounts s u) : Rested u ∧ Grow s u := by
  obtain ⟨co, ta, gr⟩ := stores_keep (t := u) r.core r.tables (fun a m => o.arrays a (by revert a; decide)) fun x m => o.scalars x (by revert x; decide)
  have w := r.sturdy.beside o
  have c1 : u.scalar "nodeCount" = s.scalar "nodeCount" := o.scalars _ (by decide)
  have c2 : u.scalar "pairCount" = s.scalar "pairCount" := o.scalars _ (by decide)
  have c3 : u.scalar "naturalCount" = s.scalar "naturalCount" := o.scalars _ (by decide)
  have c4 : u.scalar "limbCount" = s.scalar "limbCount" := o.scalars _ (by decide)
  refine ⟨⟨co, ta, (gr.numerals r.numerals).1, ?_, fun h => by rw [o.arrays _ (by decide)]; exact r.empty h,
    fun a m i => by rw [o.arrays a (by revert a; decide)]; exact r.caches a m i, by rw [o.scalars _ (by decide)]; exact r.stack⟩, gr⟩
  have n := w.nodes
  have p := w.pairs
  have l := w.naturals
  exact ⟨w.caches, ⟨w.levels.low, Int.le_refl _, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, n.clean, n.chains, by have := n.count; omega, by have := n.base; omega, n.loading, rfl⟩,
    ⟨p.chains, p.low, p.high, Int.le_refl _, fun _ _ _ _ => rfl⟩,
    ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, l.linked, l.chains, l.count, l.used, Int.le_refl _, l.head, l.back, l.fits, l.begin,
      l.rising, fun j a b => by omega⟩,
    ⟨w.bases.pair.trans c2.symm, w.bases.natural.trans c3.symm⟩⟩

/-- From the end of `check_declaration` to the start of the next declaration: `v` is the state before `release`, and `r` is the state after it. -/
structure Handover (u v r w : State) : Prop where
  before : Outside loopNames ["result"] u v
  after : Outside loopNames loopCounts r w
  next : w.scalar "currentDeclaration" = r.scalar "currentDeclaration" + 1

/-- What one turn of the job loop keeps, for each kind of declaration. These facts are not about the theory. `s` is the state before the declaration, and
`w` is the state before the next one. -/
structure Turned (s w : State) : Prop where
  rested : Rested w
  grow : Grow s w
  steady : ∀ a ∈ steadyNames, w.array a = s.array a
  next : w.scalar "currentDeclaration" = s.scalar "currentDeclaration" + 1
  zeroed : Zeroed w
  stamps : ∀ c, w.array "walkStamp" c ≤ w.scalar "walkEpoch"
  epoch : 0 ≤ w.scalar "walkEpoch"
  limit : w.scalar "fuelLimit" = s.scalar "fuelLimit"
  epochs : w.scalar "failureEpoch" ≤ w.scalar "currentDeclaration"
  unfolded : ∀ i, w.array "unfoldStamp" i < w.scalar "currentDeclaration"
  idle : ∀ m, w.array "activeLevel" m < w.scalar "currentDeclaration"
  family : ∀ c, w.array "recursorFamily" c ≠ 0 → FamilyOf w c (w.array "recursorFamily" c)
  cached : Cached w
  proposition : w.scalar "propositionSort" = s.scalar "propositionSort"
  one : w.scalar "oneLevel" = s.scalar "oneLevel"

/-- `check_declaration` with a correct final state, and then `release`. The final state can be correct for a different theory `V`. -/
theorem check_turn {V : World} {vs : List Nat} (f : Drafted W s) {n m a b u u' r w} (e : call program n "check_declaration" [] s = some (a, u))
    (fin : Finished V vs u) (e' : call program m "release" [] u' = some (b, r)) (h : Handover u u' r w) : Turned s w := by
  obtain ⟨z, iz, za, zs⟩ := fin
  have pr : Proper program "check_declaration" [] := fun k f hk hf => by
    cases hk; simp [f_check_declaration, enter] at hf; subst hf; exact ⟨by decide, by decide⟩
  have mem : "check_declaration" ∈ "note_node" :: checkNames := by decide
  have st := sturdy_keep (p := s) n _ (by decide) _ _ pr f.rested.sturdy a u e
  have fx := steady_keep (p := s) n _ mem _ _ pr ⟨fun _ _ => rfl, fun _ _ => rfl⟩ a u e
  have um := unfolds_keep n _ mem _ _ pr ⟨f.epochs, fun i => by have := f.unfolded i; omega⟩ a u e
  have am := actives_keep n _ mem _ _ pr (fun i => by have := f.idle i; omega) a u e
  have du : ∀ {i l}, Den z i l → Den u i l := fun d => den_of_arrays za d
  have nu : Numerals u := by
    have := iz.numerals
    exact ((stores_keep (s := z) (t := u) iz.core iz.tables (fun a _ => congrFun za a) fun x m => zs x (by revert x; decide) (by revert x; decide)).2.2.numerals this).1
  have su : Store u := (stores_keep (s := z) (t := u) iz.core iz.tables (fun a _ => congrFun za a) fun x m => zs x (by revert x; decide) (by revert x; decide)).1.levels
  have gu := (stores_keep (s := z) (t := u) iz.core iz.tables (fun a _ => congrFun za a) fun x m => zs x (by revert x; decide) (by revert x; decide)).2.2
  have gsu := st.grow f.rested.core nu
  have o1 : Outside loopNames loopCounts u u' := ⟨h.before.arrays, fun x q => h.before.scalars x fun m => q (by revert m; simp [loopCounts]; exact fun e => .inr (.inl e))⟩
  have ou := o1.arrays
  have su' : Store u' := by
    have : ∀ a ∈ levelArrays, u'.array a = u.array a := fun a m => ou a (by revert a; decide)
    exact (frame_store su (o1.scalars _ (by decide)) this).1
  obtain ⟨rr, grs, _, or⟩ : Rested r ∧ Grow s r ∧ True ∧ Outside releasedNames releasedCounts u' r :=
    release_spec (n := m) (Q := fun _ r => Rested r ∧ Grow s r ∧ True ∧ Outside releasedNames releasedCounts u' r) f.rested (st.beside o1.aloof) su'
      (fun r a b _ d => ⟨a, b, trivial, d⟩) b r e'
  obtain ⟨rw', grw⟩ := rr.beside h.after.aloof
  have gr := grs.trans grw
  have ar : ∀ a, a ∉ releasedNames → a ∉ loopNames → w.array a = u.array a := fun a p q =>
    (h.after.arrays a q).trans ((or.arrays a p).trans (ou a q))
  have sc : ∀ x, x ∉ releasedCounts → x ∉ loopCounts → w.scalar x = u.scalar x := fun x p q =>
    (h.after.scalars x q).trans ((or.scalars x p).trans (o1.scalars x q))
  have fa : ∀ a ∈ steadyNames, w.array a = s.array a := fun a m => (ar a (by revert a; decide) (by revert a; decide)).trans (fx.arrays a m)
  have cd : w.scalar "currentDeclaration" = s.scalar "currentDeclaration" + 1 := by
    rw [h.next, or.scalars _ (by decide), h.before.scalars _ (by decide), fx.scalars _ (by decide)]
  have cu : u.scalar "currentDeclaration" = s.scalar "currentDeclaration" := fx.scalars _ (by decide)
  have we : w.scalar "walkEpoch" = z.scalar "walkEpoch" := (sc _ (by decide) (by decide)).trans (zs _ (by decide) (by decide))
  have fl : w.scalar "fuelLimit" = s.scalar "fuelLimit" := (sc _ (by decide) (by decide)).trans (fx.scalars _ (by decide))
  have dw : ∀ {i l}, Den u i l → Den w i l := fun d => d.same fun a m => ar a (by revert a; decide) (by revert a; decide)
  have good : Plain V vs z := iz.good
  have pos := f.positive
  exact {
    rested := rw'
    grow := gr
    steady := fa
    next := cd
    zeroed := fun i => by rw [ar _ (by decide) (by decide), za]; exact iz.zeroed i
    stamps := fun i => by rw [ar _ (by decide) (by decide), za, we]; exact iz.stamps i
    epoch := by rw [we]; exact iz.numbers.epoch
    limit := fl
    epochs := by rw [sc _ (by decide) (by decide), cd]; have := um.1; omega
    unfolded := fun i => by rw [ar _ (by decide) (by decide), cd]; have := um.2 i; omega
    idle := fun i => by rw [ar _ (by decide) (by decide), cd]; have := am i; omega
    family := fun d q => by
      rw [ar "recursorFamily" (by decide) (by decide), za] at q ⊢
      obtain ⟨ns, q', j, D, b', ls, vs, en, r1⟩ := good.family d q
      have hu := gu.holds en.holds
      have nmu := en.names.grow gu
      have e1 : z.array "constantType" d = s.array "constantType" d := by rw [← za]; exact congrFun (fx.arrays _ (by decide)) d
      have e2 : z.array "constantLevels" d = s.array "constantLevels" d := by rw [← za]; exact congrFun (fx.arrays _ (by decide)) d
      rw [e1] at hu
      rw [e2] at nmu
      obtain ⟨⟨ns', a⟩, b⟩ := f.typed d
      obtain rfl := (a.grow gsu).unique nmu
      rcases b with b | ⟨t', b⟩
      · have := hu.live.1; omega
      · obtain rfl := (gsu.holds b).unique hu
        refine ⟨ns', t', j, D, b', ls, vs, ⟨by rw [fa _ (by decide)]; exact a.grow gr, en.nodup, by rw [fa _ (by decide)]; exact gr.holds b⟩, ?_⟩
        rw [ar "recursorParameters" (by decide) (by decide), ar "recursorMotives" (by decide) (by decide), ar "recursorMinors" (by decide) (by decide),
          ar "recursorIndices" (by decide) (by decide), za]
        exact r1
    cached := fun i q => by
      rw [ar _ (by decide) (by decide), za] at q
      obtain ⟨a, b, h1, h2, h3⟩ := good.cached i q
      exact ⟨a, b, by rw [ar _ (by decide) (by decide), za]; exact dw (du h1), by rw [ar _ (by decide) (by decide), za]; exact dw (du h2), h3⟩
    proposition := (sc _ (by decide) (by decide)).trans (fx.scalars _ (by decide))
    one := (sc _ (by decide) (by decide)).trans (fx.scalars _ (by decide)) }

theorem Turned.entry {w : State} (t : Turned s w) {fld d ns q} (m : fld ∈ steadyNames) (en : Entry s fld d ns q) : Entry w fld d ns q :=
  en.grow t.grow (t.steady _ (by decide)) (t.steady _ m)

/-- The state before the next declaration is ready for the theory `V`, when the facts about the constants of `V` are true. -/
theorem Turned.filed {V : World} {w : State} (t : Turned s w) (f : Drafted W s) (cost : w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61)
    (stated : ∀ c, Earlier w c → Stated V w c) (kinds : ∀ {n : Nat} {q}, V.constants n = some q → Usual w n ∨ w.array "constantKind" n = 8 ∧ Earlier w n)
    (unnamed : ∀ {n : Nat} {q}, V.constants n = some q → w.array "nameKnown" n = 0) (special : ∀ k ∈ [1, 2, 3, 21, 22], ¬Earlier w (w.array "knownName" k))
    (ruled : ∀ c k, Ruled w c k → Backed V w c k) (singled : ∀ c, w.array "constantKind" c = 8 → w.array "constantJob" c ≠ 0 → ¬Singular w c) : Filed V w where
  rested := t.rested
  zeroed := t.zeroed
  stamps := t.stamps
  epoch := t.epoch
  limit := by rw [t.limit]; exact f.limit
  cost := cost
  positive := by have := f.positive; have := t.next; omega
  epochs := t.epochs
  unfolded := t.unfolded
  idle := t.idle
  stage d := by rw [t.steady _ (by decide), t.steady _ (by decide)]; exact f.stage d
  typed d := by
    rw [t.steady _ (by decide), t.steady _ (by decide)]
    obtain ⟨⟨ns, a⟩, b⟩ := f.typed d
    exact ⟨⟨ns, a.grow t.grow⟩, b.imp id fun ⟨x, h⟩ => ⟨x, t.grow.holds h⟩⟩
  listed j := by rw [t.steady _ (by decide)]; exact f.listed j
  stated := stated
  kinds := kinds
  unnamed := unnamed
  special := special
  names := by rw [t.steady _ (by decide)]; exact f.names
  count d := by rw [t.steady _ (by decide), t.steady _ (by decide)]; exact f.count d
  bounds d := by rw [t.steady _ (by decide), t.steady _ (by decide), t.steady _ (by decide), t.steady _ (by decide), t.steady _ (by decide)]; exact f.bounds d
  ruled := ruled
  singled := singled
  family := t.family
  cached := t.cached
  proposition := by rw [t.proposition]; exact t.grow.holds f.proposition
  one := by rw [t.one]; exact t.grow.level _ _ f.one

/-- A constant that is ready before a turn is ready after it, in each larger theory. -/
theorem Turned.stated {V : World} {w : State} (t : Turned s w) (b : Smaller W V) {d} (q : Stated W s d) : Stated V w d := by
  obtain ⟨a, q', x', e1, e2, e3, e4, e5⟩ := q.type
  refine ⟨⟨a, q', x', e1, b.constants e2, t.entry (by decide) e3, e4, e5⟩, fun g => ?_⟩
  rw [t.steady _ (by decide)] at g
  obtain ⟨a, ps, T, V, v', e1, e2, e3, e4, e5, e6⟩ := q.value g
  exact ⟨a, ps, T, V, v', e1, b.constants e2, b.rules e3, t.entry (by decide) e4, e5, e6⟩

theorem Turned.back {w : State} (t : Turned s w) {c k} (h : Ruled w c k) (e : Earlier s c) : Ruled s c k := by
  obtain ⟨a, _, x1, x2, x3⟩ := h
  simp only [rulePlace] at x3
  rw [t.steady _ (by decide)] at a x1 x2
  rw [t.steady _ (by decide)] at x2
  rw [t.steady "ruleConstructor" (by decide), t.steady "recursorRuleStart" (by decide), t.steady "constructorIndex" (by decide)] at x3
  exact ⟨a, e, x1, x2, x3⟩

theorem Turned.ripe {w : State} (t : Turned s w) {d} (h : Earlier s d) : Earlier w d := by
  have a := h.2
  have b := t.next
  unfold Earlier
  rw [t.steady _ (by decide)]
  exact ⟨h.1, by omega⟩

/-- An earlier constant of the next state is an earlier constant of this state, or it is from this declaration. -/
theorem Turned.early {w : State} (t : Turned s w) {d} (h : Earlier w d) : Earlier s d ∨ s.array "constantJob" d = s.scalar "currentDeclaration" := by
  obtain ⟨j0, j1⟩ := h
  rw [t.steady _ (by decide)] at j0 j1
  rw [t.next] at j1
  by_cases q : s.array "constantJob" d = s.scalar "currentDeclaration"
  · exact .inr q
  · exact .inl ⟨j0, by omega⟩

theorem Turned.usual {w : State} (t : Turned s w) {d} (h : Usual s d) : Usual w d := h.same fun a m => t.steady a (by revert a; decide)

/-- One turn of the job loop for a definitional file. The theory accepts the declaration, and the tables are correct for the next declaration and the
larger theory. `cost` limits the number of the walks: the counter of the kernel has 64 bits. -/
theorem definitional_turn (df : Definitional W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (fire : Firing W us) {c : Nat} {k : Int}
    {t v : Term} {x y : Expr} (f : Filed W s) (p : Pending W s c us k t v x y) {n m a b u u' r w}
    (e : call program n "check_declaration" [] s = some (a, u)) (e' : call program m "release" [] u' = some (b, r)) (h : Handover u u' r w)
    (cost : w.scalar "walkEpoch" + 2 ^ 32 * w.scalar "fuelLimit" ≤ 2 ^ 61) :
    Accepted W us k x y ∧ Definitional (W.define c us x y) ∧ Filed (W.define c us x y) w := by
  obtain ⟨ac, fin⟩ := definitional_check df inj uniq cons fire f p a u e
  have tu := check_turn f.toDrafted e fin e' h
  have fa := tu.steady
  have here : (W.define c us x y).constants c = some ⟨us, x, some y⟩ := by simp [World.define, Env.add]
  have big : Smaller W (W.define c us x y) := ⟨fun {d q} g => by
    have ne : d ≠ c := by rintro rfl; rw [p.fresh] at g; cases g
    simp [World.define, Env.add, ne, g], .inl, id⟩
  have known : ∀ {d q}, (W.define c us x y).constants d = some q → d = c ∨ W.constants d = some q := by
    intro d q g
    simp only [World.define, Env.add] at g
    split at g
    · exact .inl (by assumption)
    · exact .inr g
  have early : ∀ {d}, Earlier w d → Earlier s d ∨ d = c := fun v => (tu.early v).imp id (p.alone _)
  have other : ∀ {d}, Earlier w d → s.array "constantKind" d = 8 → Earlier s d := fun v k => (early v).resolve_right fun q => by
    rw [q, p.tag] at k
    have := p.sort
    omega
  refine ⟨ac, df.define p.fresh p.small ac p.seesType p.seesValue, tu.filed f.toDrafted cost (fun d v => ?_) (fun {d q} g => ?_) (fun {d q} g => ?_) (fun j m v => ?_)
    (fun d j h => ?_) fun d k8 v1 q => ?_⟩
  · rcases early v with v | rfl
    · exact tu.stated big (f.stated d v)
    · exact ⟨⟨c, _, t, rfl, here, tu.entry (by decide) ⟨p.levels, ac.nodup, p.type⟩, p.closedType, p.seesType⟩, fun _ =>
        ⟨c, us, x, y, _, rfl, here, .inr rfl, tu.entry (by decide) ⟨p.levels, ac.nodup, p.value⟩, p.closedValue, p.seesValue⟩⟩
  · rcases known g with rfl | g
    · exact .inl (tu.usual (.inl (by rw [p.tag]; exact p.sort)))
    · exact (f.kinds g).imp tu.usual fun h => ⟨by rw [fa _ (by decide)]; exact h.1, tu.ripe h.2⟩
  · rw [fa _ (by decide)]
    rcases known g with rfl | g
    · exact p.unknown
    · exact f.unnamed g
  · rw [fa "knownName" (by decide)] at v
    exact (early v).elim (f.special j m) (p.unlisted j m)
  · have q := tu.back h (other h.visible (by rw [← fa _ (by decide)]; exact h.kind))
    refine ((f.ruled d j q).larger big fun F kn i r hr => ?_).same tu.grow fun a m => fa a (by revert a; decide)
    rcases hr with h | rfl
    · exact i r h
    · exact ⟨c, rfl, fun e => kn (e ▸ p.fresh)⟩
  · unfold Singular at q
    rw [fa _ (by decide)] at k8
    have v := other ⟨v1, q.2⟩ k8
    exact f.singled d k8 v.1 ⟨by rw [← fa "recursorSingleton" (by decide)]; exact q.1, v.2⟩
end Lanoda.Shell
