import Lanoda.Shell.Gate
import Lanoda.Shell.Types
import Lanoda.Shell.Ready
/-! The theory with the recursors. The kernel accepts the types of the recursors before it makes the recursors visible. Thus the theory can get the
recursors as constants, and the state stays correct in the stage of the rules. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {s u : State}

/-- Facts from the loader about the recursors of a group. The recursor `i` has the name `recursor i`, the universe parameters `params i`, and the type
`shape i`. Only the recursors are in the third stage. -/
structure RecursorsKept (s : State) (start : Int) (types : Nat) (recursor : Nat → Nat) (params : Nat → List Nat) (shape : Nat → Expr) : Prop where
  listed : ∀ i : Nat, i < types → s.array "constructorList" (start + types + i) = recursor i
  facts : ∀ i : Nat, i < types → s.array "constantKind" (recursor i) = 8 ∧ s.array "constantJob" (recursor i) = s.scalar "currentDeclaration" ∧
    s.array "nameKnown" (recursor i) = 0 ∧ recursor i < 2 ^ 64 ∧ ∀ k ∈ [1, 2, 3, 21, 22], s.array "knownName" k ≠ recursor i
  entries : ∀ i : Nat, i < types → ∃ t, Entry s "constantType" (recursor i) (params i) t ∧ Closes t ∧ Sees (fun _ => none) 0 t (shape i)
  apart : ∀ i j, i < j → j < types → recursor i ≠ recursor j
  third : ∀ c, s.array "constantJob" c = s.scalar "currentDeclaration" → 2 < s.array "constantStage" c → s.array "constantStage" c ≤ 3 →
    ∃ i, i < types ∧ c = recursor i

theorem RecursorsKept.stated {start types recursor params shape} (k : RecursorsKept s start types recursor params shape) : RecursorsStated s start types := by
  intro i h
  obtain ⟨t, en, cl, st⟩ := k.entries i h
  rw [k.listed i h]
  exact ⟨(k.facts i h).1, _, t, _, en, cl, st⟩

/-- A function that gives different numbers below `n` for different numbers below `n` gives each number below `n`. -/
theorem onto : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < n) → (∀ i j, i < n → j < n → f i = f j → i = j) → ∀ k, k < n → ∃ i, i < n ∧ f i = k
  | 0, _, _, _, k, h => absurd h (by omega)
  | n + 1, f, lt, inj, k, h => by
    have low : ∀ i, i < n → (if f i = n then f n else f i) < n := by
      intro i q
      have a := lt i (by omega)
      have b := lt n (by omega)
      split
      · have : f n ≠ n := fun e => by have := inj i n (by omega) (by omega) (by omega); omega
        omega
      · omega
    have one : ∀ i j, i < n → j < n → (if f i = n then f n else f i) = (if f j = n then f n else f j) → i = j := by
      intro i j p q e
      by_cases a : f i = n
      · by_cases b : f j = n
        · exact inj i j (by omega) (by omega) (by omega)
        · simp only [a, b, ite_true, ite_false] at e
          have := inj n j (by omega) (by omega) e
          omega
      · by_cases b : f j = n
        · simp only [a, b, ite_true, ite_false] at e
          have := inj i n (by omega) (by omega) e
          omega
        · simp only [a, b, ite_false] at e
          exact inj i j (by omega) (by omega) e
    have ih := onto n _ low one
    by_cases kn : k < n
    · obtain ⟨i, q, e⟩ := ih k kn
      by_cases a : f i = n
      · simp only [a, ite_true] at e; exact ⟨n, by omega, e⟩
      · simp only [a, ite_false] at e; exact ⟨i, by omega, e⟩
    · obtain rfl : k = n := by omega
      by_cases a : f k = k
      · exact ⟨k, by omega, a⟩
      · obtain ⟨i, q, e⟩ := ih (f k) (by have := lt k (by omega); omega)
        by_cases b : f i = k
        · exact ⟨i, by omega, b⟩
        · simp only [b, ite_false] at e
          have := inj i k (by omega) (by omega) e
          omega

theorem Under.unique {t b c : Term} {k m : Nat} (h : Under t k b) (hb : ∀ D x, b ≠ .pi D x) (g : Under t m c) (hc : ∀ D x, c ≠ .pi D x) : k = m ∧ b = c := by
  have shift : ∀ {t k b}, Under t k b → ∀ {D x}, t = .pi D x → k = 0 ∧ b = t ∨ ∃ j, k = j + 1 ∧ Under x j b := by
    intro t k b h
    induction h with
    | none => intro D x _; exact .inl ⟨rfl, rfl⟩
    | some _ ih =>
      intro D x e
      rcases ih e with ⟨rfl, q⟩ | ⟨j, rfl, q⟩
      · rw [e] at q
        cases q
        exact .inr ⟨0, rfl, .none⟩
      · exact .inr ⟨j + 1, rfl, q.some⟩
  have flat : ∀ {t k b}, Under t k b → (∀ D x, t ≠ .pi D x) → k = 0 ∧ b = t := by
    intro t k b h
    induction h with
    | none => intro _; exact ⟨rfl, rfl⟩
    | some _ ih =>
      intro n
      obtain ⟨_, q⟩ := ih n
      exact absurd q.symm (n _ _)
  induction t generalizing k m with
  | pi D x _ ih =>
    rcases shift h rfl with ⟨_, q⟩ | ⟨i, rfl, a⟩
    · exact absurd q (hb _ _)
    rcases shift g rfl with ⟨_, q⟩ | ⟨j, rfl, b⟩
    · exact absurd q (hc _ _)
    obtain ⟨rfl, e⟩ := ih a b
    exact ⟨rfl, e⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := flat h (by simp)
    obtain ⟨rfl, rfl⟩ := flat g (by simp)
    exact ⟨rfl, rfl⟩

theorem applied_variable {v : Nat} {ts : List Term} : ∀ D x, applied (.var v) ts ≠ .pi D x := by
  intro D x
  cases ts <;> simp [applied]

/-- A recursor has one position in its group. -/
theorem Named.unique {c : Int} {p n i j : Nat} (h : Named s p n c i) (k : Named s p n c j) : i = j := by
  obtain ⟨_, t, v, ts, a, b⟩ := h
  obtain ⟨_, t', v', ts', a', b'⟩ := k
  obtain rfl := a.unique a'
  obtain ⟨e, q⟩ := b.unique applied_variable b' applied_variable
  have hv : v = v' := by
    have := congrArg Term.head q
    simpa [head_applied, Term.head] using this
  omega

/-- `check_recursors` up to the stage of the rules, from the state after the elimination check. -/
theorem recursors_start {R1 R2 : Setting} {T1 : Typing R1} {T2 : Typing R2} {ok2 : Nat → Term → Prop} (K : Limits R2 ok2) (E : Families R2) (P : Comparing R2)
    (hf : ∀ m, TotalSpec R2 "reduce_full" [] m) (hs : ∀ m, SortSpec T2 m) (he : ∀ m, EqualSpec T2 m) {n x v q r base Ps l0 Hs0 Hs d start types ns names} {large : Int}
    {Q : Int → State → Prop} (plain : Valueless x) (dq : Defines R2 q)
    (g : GroupChecked T1 x v q base Ps l0 Hs0 Hs d start types) (o : Opened R2 base (rich q) 0 Ps r)
    (pb : x.scalar "parameterBase" = base) (few : Ps.length ≤ 65535) (dl : Den x (x.scalar "familyLevel") l0) (dn : d ≤ 65535) (room : cost x + 2 ^ 59 ≤ 2 ^ 61)
    (en : r.array "constantLevels" (r.array "recursorName" 0) = names) (nm : Names r names ns)
    (enter : NamesFit r large names → R2.good (activated r large names))
    (families : ∀ z, Since r z → ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite ok2 z Ps.length h.1 ls us ns t count)
    (makers : ∀ z1 z2 Ms, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms → (∀ m, ReopenSpec T2 ok2 base z2 Hs m) ∧
      ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T2 ok2 z2 Hs (Ps ++ Ms).length h ls us ks number count)
    (types' : NamesFit r large names → ∀ z1 z2 Ms Ns, MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms → Minors T2 z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns →
      ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
        RecursorSite T2 ok2 z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt)
    (rest : ∀ n z1 z2 Ms Ns singleton v (g : Frame), NamesFit r large names → MotivesMade R2 r z1 z2 base Hs (eliminationOf large ns) Ps Ms →
      Minors T2 z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → (Ps ++ Ms ++ Ns).length ≤ 65535 → SingletonFit z2 Hs l0 singleton →
      TypesDone T2 z2 (Ps ++ Ms ++ Ns) Hs Ps.length names singleton Ns.length Hs.length → Opened R2 base z2 0 (Ps ++ Ms ++ Ns) v →
      Lists v (g "levels") (ns.map .param) → cost v + 2 ^ 56 ≤ 2 ^ 61 → Wp program n (dropParts 21 f_check_recursors.body) g v fun r _ u => Ends Q r u) :
    Runs program n "check_recursors" [large] r Q := by
  have bq : Beyond [] [] q r := (beyond_rich q).trans o.went.beyond
  have pv := g.fields.paid
  have pq := g.paid
  have pr := o.went.cost
  rw [rich_cost] at pr
  have sr : Since q r := ⟨bq.grow, fun a m => bq.arrays a m (by simp), fun a m _ => bq.scalars a m (by simp)⟩
  have dr : Defines R2 r := dq.since (plain.beyond g.beyond (by decide) (by decide) (by decide)) sr
  refine check_recursors_front (T := T2) K E P hf hs he o rfl en nm ?_ (by omega) few (g.heads.beyond bq (by simp) (by simp) (by simp))
    g.fields.history.finished ?_ (fun q => ⟨o.went.inv.activate (enter q), dr.activate o.went.inv⟩) families makers types' rest
  · rw [bq.scalars _ (by decide) (by simp), g.beyond.scalars _ (by decide) (by decide)]; exact pb
  · rw [bq.scalars _ (by decide) (by simp), g.beyond.scalars _ (by decide) (by decide)]; exact (g.beyond.grow.trans bq.grow).level _ _ dl

/-- The universe parameters of the recursors include the universe parameters of the group. -/
theorem NamesFit.includes {r : State} {large names : Int} {ns : List Nat} (fit : NamesFit r large names) (nm : Names r names ns)
    (nu : Names r (r.scalar "familyUniverses") us) : ∀ m ∈ us, m ∈ ns := by
  unfold NamesFit at fit
  split at fit
  · obtain ⟨n, ks, rfl, _, _, h⟩ := nm.some fit.1
    rw [fit.2.1] at h
    obtain rfl := h.unique nu
    exact fun m h => List.mem_cons_of_mem _ h
  · rw [fit] at nm
    obtain rfl := nm.unique nu
    exact fun _ h => h

/-- The facts that connect a state in `check_recursors` with the state before the declaration. -/
structure RecursorPlaces (s r : State) (types : Nat) (recursor : Nat → Nat) (us : List Nat) : Prop where
  grow : ∀ z, Since r z → Grow s z
  arrays : ∀ z, Since r z → ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → z.array a = s.array a
  now : ∀ z, Since r z → z.scalar "currentDeclaration" = s.scalar "currentDeclaration"
  stage : r.scalar "currentStage" = 2
  universes : Names r (r.scalar "familyUniverses") us
  place : ∀ i, i < types → ∃ j, j < types ∧ ∀ z, Since r z → z.array "recursorName" j = recursor i
  back : ∀ j, j < types → ∃ i, i < types ∧ ∀ z, Since r z → z.array "recursorName" j = recursor i

/-- Each recursor of the group has a place in the table `recursorName`. -/
theorem recursor_places {V : World}
    {c start types pcount number name type starts maker form recursor params shape}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (lone : Lone s) (current : ∀ j : Nat, j < types → Current s (name j)) (rk : RecursorsKept s start types recursor params shape)
    (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs)
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r) :
    Hs.length = types ∧ RecursorPlaces s r types recursor us := by
  subst eT
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  obtain ⟨gx, ax, dx, pl, o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have eh := gc.fields.history.none o.lone o.own
  subst eh
  have bq := gc.beyond
  have br : Beyond [] [] q r := (beyond_rich q).trans ov.went.beyond
  have sr : Since q r := ⟨br.grow, fun a m => br.arrays a m (by simp), fun a m _ => br.scalars a m (by simp)⟩
  have aq : ∀ {z}, Since r z → ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → z.array a = s.array a := fun w a m n =>
    ((w.arrays a m).trans (sr.arrays a m)).trans ((bq.arrays a m (fun h => n (List.mem_cons_of_mem _ h))).trans (ax a m (fun h => n (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h <;> simp [h]))))
  have gz : ∀ {z}, Since r z → Grow s z := fun w => (gx.trans bq.grow).trans (sr.grow.trans w.grow)
  have len : (headsOf (p.array "groupNames") (us.map .param) Ps types).length = types := headsOf_length
  have nam := gc.names
  rw [len] at nam
  have lx : ∀ i, i < types → x.array "constructorList" (start + types + i) = recursor i := fun i h => by
    rw [ax _ (by decide) (by decide)]; exact rk.listed i h
  have rz : ∀ {z}, Since r z → z.array "recursorName" = q.array "recursorName" := fun w => (w.arrays _ (by decide)).trans (sr.arrays _ (by decide))
  refine ⟨len, fun z w => gz w, fun z w => aq w, fun z w => ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · exact ((w.scalars _ (by decide) (by decide)).trans (sr.scalars _ (by decide) (by decide))).trans ((bq.scalars _ (by decide) (by decide)).trans dx)
  · exact (br.scalars _ (by decide) (by simp)).trans gc.stage
  · rw [sr.scalars _ (by decide) (by decide), bq.scalars _ (by decide) (by decide), rd.beyond.scalars _ (by decide) (by simp),
      rd.before.scalars _ (by decide) (by decide), pr.universes, e.arrays _ (by decide), e.arrays _ (by decide), g.first]
    exact g.levels.grow (gz (.refl r))
  · let f : Nat → Nat := fun j => if h : j < types then (nam j h).choose else 0
    have ff : ∀ j, j < types → f j < types ∧ q.array "recursorName" j = x.array "constructorList" (start + types + f j) ∧
        Named q Ps.length types (x.array "constructorList" (start + types + f j)) j := fun j h => by
      simp only [f, h, dite_true]; exact (nam j h).choose_spec
    obtain ⟨j, hj, e⟩ := onto types f (fun j h => (ff j h).1) (fun i j hi hj e => by
      have a := (ff i hi).2.2
      rw [e] at a
      exact a.unique (ff j hj).2.2) i hi
    refine ⟨j, hj, fun z w => ?_⟩
    rw [rz w, (ff j hj).2.1, e, lx i hi]
  · obtain ⟨i, hi, e, _⟩ := nam j hj
    exact ⟨i, hi, fun z w => by rw [rz w, e, lx i hi]⟩

/-- The first run of `check_recursors`: the names of the universe parameters are the same for all recursors, and the type of each recursor is a type in the
theory with the families and the constructors. -/
theorem recursors_typed {V : World} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form recursor params shape} {F M : Nat}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (fire : Firing V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    (rk : RecursorsKept s start types recursor params shape) (wide : ∀ i, i < types → ∀ m ∈ params i, m ∈ vs) {n} :
    Runs program n "check_declaration" [] s fun _ _ => 0 < types ∧ (∀ m ∈ us, m ∈ params 0) ∧ (∀ i, i < types → params i = params 0) ∧
      ∀ i, i < types → ∃ l, Judge V vs [] (typed (shape i) (.sort l)) := by
  refine gate_run sub gt inj uniq cons fire g b (by omega) lone stocked current counts size recursors ml rl rfl
    fun u e p y x v q r Ps l0 Hs d large pos pr rd cx gc dq ov la m => ?_
  have pl := recursor_places gt inj uniq cons g b lone current rk e sub rfl pr rd gc ov
  obtain ⟨len, pl⟩ := pl
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  let T := typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have C : ∀ n, Correct (plainSetting V vs) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting V vs) (plain_meant V vs)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have K := limits sw (plainSetting V vs) (plain_meant V vs)
  have hf : ∀ n, TotalSpec (plainSetting V vs) "reduce_full" [] n := fun n => (C n).full
  have he : ∀ n, EqualSpec T n := fun n => (C n).others.equal
  have wideNames : ∀ (i : Nat) ns, i < types → Names s (s.array "constantLevels" (s.array "constructorList" (start + types + i))) ns → ∀ m ∈ ns, m ∈ vs := by
    intro i ns hi nm
    obtain ⟨t, en, _⟩ := rk.entries i hi
    rw [rk.listed i hi] at nm
    obtain rfl := nm.unique en.names
    exact wide i hi
  obtain ⟨ns, nr, wn, total, enter, families, ready⟩ := group_ready (large := large) dv inj uniq cons fv g b nd ty cst tv lone stocked current e sub wideNames rfl K hf he pos pr rd gc ov
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, e.fuel, e.scalars "walkEpoch" (by decide)]
  have valueless := (group_sites dv inj uniq cons fv g b nd ty cst e sub).2.1
  have pb : x.scalar "parameterBase" = u.scalar "stackTop" := by
    rw [rd.beyond.scalars _ (by decide) (by simp), rd.before.scalars _ (by decide) (by decide), pr.base]
  refine recursors_start (T1 := T) (T2 := T) K plain_families plain_maintains.comparing hf (fun n => (C n).others.sort) he
    (((valueless.prepared pr).beyond rd.before (by decide) (by decide) (by decide)).beyond rd.beyond (by simp) (by simp) (by simp)) dq gc ov pb rd.few rd.level
    gc.steps (by omega) rfl nr enter families (fun z1 z2 Ms mm => ready z2 _ (mm.first.trans mm.second) mm.defines mm.cheap (by simp))
    (group_types_ready dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov nr wn)
    fun m z1 z2 Ms Ns singleton w f fit mm mi _ _ td ow _ _ => ?_
  have since := mm.first.trans mm.second
  have same : ∀ i, i < types → params i = ns ∧ ∃ l, Judge V vs [] (typed (shape i) (.sort l)) := by
    intro i hi
    obtain ⟨j, hj, e1⟩ := pl.place i hi
    have qj : Hs[j]? = some (Hs[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨ls, ws, ns', t, M', rn, rt, a, m0, Is, m1, l, _, good⟩ := td j _ (by omega) qj
    have gn := good.names
    have gs := good.sort
    have ge := good.entry
    rw [e1 z2 since] at gn ge
    obtain ⟨t', en, cl, st⟩ := rk.entries i hi
    have en' := en.grow (pl.grow z2 since) (pl.arrays z2 since _ (by decide) (by decide)) (pl.arrays z2 since _ (by decide) (by decide))
    obtain rfl := en'.holds.unique ge.holds
    have nn := en'.names
    rw [gn] at nn
    refine ⟨nn.unique (nr.grow since.grow), l, ?_⟩
    obtain ⟨x', S, a', e', jd⟩ := (gs _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
    cases e'
    rwa [a'.unique st] at jd
  have fact : 0 < types ∧ (∀ m ∈ us, m ∈ params 0) ∧ (∀ i, i < types → params i = params 0) ∧ ∀ i, i < types → ∃ l, Judge V vs [] (typed (shape i) (.sort l)) := by
    refine ⟨pos, ?_, fun i hi => (same i hi).1.trans (same 0 pos).1.symm, fun i hi => (same i hi).2⟩
    rw [(same 0 pos).1]
    exact fit.includes nr pl.universes
  exact Wp.mono (wp_known fact) fun r _ _ h => by cases r <;> first | exact h | trivial

/-- The recursors of a group with their types. -/
def recursorList (types : Nat) (recursor : Nat → Nat) (shape : Nat → Expr) : List (Nat × Expr) := (List.range types).map fun i => (recursor i, shape i)

/-- The theory with the families, the constructors, and the recursors of a group. The recursors do not have computation rules in this theory. -/
def _root_.Lanoda.Full.World.group (W : World) (us : List Nat) (types : Nat) (number name : Nat → Nat) (type : Nat → Expr) (maker : Nat → Nat → Nat)
    (form : Nat → Nat → Expr) (recursor : Nat → Nat) (params : Nat → List Nat) (shape : Nat → Expr) : World :=
  ((W.families us name type types).declares us (makerList types number maker form)).declares (params 0) (recursorList types recursor shape)

/-- When the kernel accepts a group whose earlier families have no parameters, the theory with the families, the constructors, and the recursors is ready. Each constant
has a correct type. -/
theorem recursors_theory (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V)
    {c start types pcount number name type starts maker form recursor params shape} {F M : Nat}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    (rk : RecursorsKept s start types recursor params shape) {n} :
    Runs program n "check_declaration" [] s fun _ _ =>
      Assembled (W.group us types number name type maker form recursor params shape) ∧ Smaller W (W.group us types number name type maker form recursor params shape) ∧
      GroupTheory (W.group us types number name type maker form recursor params shape) s c us types number name type maker form ∧
      (∀ m ∈ us, m ∈ params 0) ∧ (∀ i, i < types → params i = params 0) ∧
      ∀ i, i < types → (W.group us types number name type maker form recursor params shape).constants (recursor i) = some ⟨params 0, shape i, none⟩ := by
  refine Runs.next ((group_theory as df reg f g b (by omega) one fresh apart new ml).mono fun _ _ h => h) fun ⟨av, big, fv, known, gt⟩ => ?_
  have rv := reg _ av
  have wide : ∀ i, i < types → ∀ m ∈ params i, m ∈ us ++ (List.range types).flatMap params := fun i hi m h =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, h⟩)
  refine Runs.next ((recursors_typed (vs := us ++ (List.range types).flatMap params) (fun _ m => List.mem_append_left _ m) gt (rv.injective _) (rv.unique _) (rv.conservative _) (rv.firing _)
    g b room lone stocked current counts size recursors ml rl rk wide).mono fun _ _ h => h) fun ⟨pos, inc, alike, _⟩ => ?_
  refine (recursors_typed (vs := params 0) inc gt (rv.injective _) (rv.unique _) (rv.conservative _) (rv.firing _)
    g b room lone stocked current counts size recursors ml rl rk (fun i hi m h => by rwa [alike i hi] at h)).mono fun _ _ ⟨_, _, _, ty⟩ => ?_
  have names : (recursorList types recursor shape).map Prod.fst = (List.range types).map recursor := by
    simp [recursorList, List.map_map, Function.comp_def]
  have nodup : ((recursorList types recursor shape).map Prod.fst).Nodup := by
    rw [names]
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} _ hj h => ?_)
    exact rk.apart i j h (List.mem_range.1 hj)
  have free : ∀ i, i < types → ((W.families us name type types).declares us (makerList types number maker form)).constants (recursor i) = none := by
    intro i hi
    cases e : ((W.families us name type types).declares us (makerList types number maker form)).constants (recursor i) with
    | none => rfl
    | some k =>
      have k8 := (rk.facts i hi).1
      have job := (rk.facts i hi).2.1
      rcases fv.kinds e with h | ⟨_, _, h⟩
      · have := h.kind
        omega
      · omega
  obtain ⟨av', dv', big', old⟩ := declares_ready (us := params 0) av gt.definitional nodup fun a m => by
    simp only [recursorList, List.mem_map, List.mem_range] at m
    obtain ⟨i, hi, rfl⟩ := m
    obtain ⟨t, _, _, st⟩ := rk.entries i hi
    exact ⟨free i hi, (rk.facts i hi).2.2.2.1, ⟨t, st⟩, ty i hi⟩
  refine ⟨av', big.trans big', ⟨dv', gt.nodup, gt.levels, fun j q => big'.constants (gt.families j q), fun j q => let ⟨l, h⟩ := gt.typed j q; ⟨l, Judge.larger big' h⟩,
    fun j i q r => big'.constants (gt.makers j i q r), gt.drafted.larger big' (fun _ h => declares_rules h) fun {n q} h => ?_⟩, inc, alike, fun i hi => ?_⟩
  · by_cases m : n ∈ (recursorList types recursor shape).map Prod.fst
    · rw [names] at m
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
      have k := rk.facts i (List.mem_range.1 hi)
      exact .inr ⟨.inr k.1, k.2.2.1⟩
    · exact .inl (by rw [← old n m]; exact h)
  · exact declares_constant (a := (recursor i, shape i)) nodup (by
      simp only [recursorList, List.mem_map, List.mem_range]
      exact ⟨i, hi, rfl⟩)

/-- The condition `visible` of `RecursorsReady`: the state stays correct when the recursors are visible. -/
theorem group_visible {V : World} {start types recursor params shape base} (rk : RecursorsKept s start types recursor params shape)
    (alike : ∀ i, i < types → params i = params 0) (rst : ∀ i, i < types → V.constants (recursor i) = some ⟨params 0, shape i, none⟩)
    {r z x : State} {L : Nat} {Ts : List Term} (pl : RecursorPlaces s r types recursor us) (gr : Plain V vs r) (w : Since r z) (ox : Opened (plainSetting V vs) base z L Ts x) :
    (plainSetting V vs).good (staged x 3) := by
  have wx : Since r x := w.trans ox.went.since
  have px : Plain V vs x := ox.went.inv.good
  have ar := pl.arrays x wx
  have ax : ∀ a ∈ fixedNames, x.array a = r.array a := wx.arrays
  have cd := pl.now x wx
  refine Plain.staged (s := x) (W := V) px fun d vis => ?_
  unfold Visible at vis ⊢
  rw [show (staged x 3).array = x.array from rfl, show (staged x 3).scalar "currentDeclaration" = x.scalar "currentDeclaration" by simp [staged],
    show (staged x 3).scalar "currentStage" = 3 by simp [staged]] at vis
  rcases vis with ⟨v0, vis | ⟨v1, v2⟩⟩
  · exact .inl ⟨v0, .inl vis⟩
  by_cases low : x.array "constantStage" d ≤ 2
  · have vr : Visible r d := by
      unfold Visible
      rw [← ax _ (by decide), ← ax _ (by decide), pl.stage, pl.now r (.refl r), ← cd]
      exact ⟨v0, .inr ⟨v1, low⟩⟩
    refine .inr ⟨?_, fun k m e => gr.special k m (by rw [← ax _ (by decide), e]; exact vr)⟩
    obtain ⟨n, q, t, e, k, en, cl, sx⟩ := (gr.stated d vr).type
    refine ⟨⟨n, q, t, e, k, en.grow wx.grow (ax _ (by decide)) (ax _ (by decide)), cl, sx⟩, fun z => ?_⟩
    rw [ax _ (by decide)] at z
    obtain ⟨n, ps, T, X, v, e, k, ru, en, cl, sv⟩ := (gr.stated d vr).value z
    exact ⟨n, ps, T, X, v, e, k, ru, en.grow wx.grow (ax _ (by decide)) (ax _ (by decide)), cl, sv⟩
  · rw [ar _ (by decide) (by decide), cd] at v1
    rw [ar _ (by decide) (by decide)] at v2 low
    obtain ⟨i, hi, rfl⟩ := rk.third d v1 (by omega) v2
    have k := rk.facts i hi
    obtain ⟨t, en, cl, st⟩ := rk.entries i hi
    rw [alike i hi] at en
    refine .inr ⟨⟨⟨recursor i, _, t, rfl, rst i hi, en.grow (pl.grow x wx) (ar _ (by decide) (by decide)) (ar _ (by decide) (by decide)), cl, st⟩, fun z => ?_⟩,
      fun k' m => by rw [ar _ (by decide) (by decide)]; exact k.2.2.2.2 k' m⟩
    rw [ar _ (by decide) (by decide)] at z
    have := k.1
    omega

/-- All conditions of `RecursorsReady`, when the condition `rules` is true. The theory `V` has the families, the constructors, and the recursors. -/
theorem group_recursors_ready {V : World} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form recursor params shape}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (fire : Firing V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (rk : RecursorsKept s start types recursor params shape) (wide : ∀ m ∈ params 0, m ∈ vs) (alike : ∀ i, i < types → params i = params 0)
    (rst : ∀ i, i < types → V.constants (recursor i) = some ⟨params 0, shape i, none⟩) (e : Begun us s u)
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {A : Nat → Term → Term → Prop} {p y x v q r Ps l0 Hs d} {large : Int} (pos : 0 < types) (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r)
    (rules : NamesFit r large (r.array "constantLevels" (r.array "recursorName" 0)) → ∀ z1 z2 z3 Ms Ns singleton,
      TypesMade T r z1 z2 z3 (u.scalar "stackTop") Hs (eliminationOf large (params 0)) l0 Ps Ms Ns (r.array "constantLevels" (r.array "recursorName" 0)) singleton →
      Defines (plainSetting V vs) z3 → (∀ m, ReopenSpec T (Limited V vs) (u.scalar "stackTop") z3 Hs m) ∧ ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us rs ks,
        RulesSite T (Limited V vs) A z3 (Ps ++ Ms ++ Ns) Hs h (z3.array "recursorName" j) ls ((params 0).map .param) us rs ks (number j)
          ((Ps ++ Ms).length + before number j)) :
    RecursorsReady T T (Limited V vs) A r (u.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) (params 0) number := by
  obtain ⟨len, pl⟩ := recursor_places gt inj uniq cons g b lone current rk e sub eT pr rd gc ov
  subst eT
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  let T := typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have C : ∀ n, Correct (plainSetting V vs) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting V vs) (plain_meant V vs)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have named : ∀ (i : Nat) ns, i < types → Names s (s.array "constantLevels" (s.array "constructorList" (start + types + i))) ns → ns = params 0 := by
    intro i ns hi nm
    obtain ⟨t, en, _⟩ := rk.entries i hi
    rw [rk.listed i hi] at nm
    exact (nm.unique en.names).trans (alike i hi)
  obtain ⟨ns, nr, _, total, enter, families, ready⟩ := group_ready (large := large) dv inj uniq cons fv g b nd ty cst tv lone stocked current e sub
    (fun i ns hi nm => by rw [named i ns hi nm]; exact wide) rfl (limits sw (plainSetting V vs) (plain_meant V vs)) (fun n => (C n).full)
    (fun n => (C n).others.equal) pos pr rd gc ov
  obtain rfl : ns = params 0 := by
    obtain ⟨i, hi, e1⟩ := pl.back 0 pos
    have rr := Since.refl r
    have e2 : r.array "recursorName" 0 = recursor i := e1 r rr
    rw [e2, pl.arrays r rr _ (by decide) (by decide)] at nr
    obtain ⟨t, en, _⟩ := rk.entries i hi
    exact (nr.unique (en.names.grow (pl.grow r rr))).trans (alike i hi)
  exact ⟨nr, total, enter, families, fun z1 z2 Ms mm => ready z2 _ (mm.first.trans mm.second) mm.defines mm.cheap (by simp), group_types_ready dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov nr wide,
    fun _ z1 z2 Ms Ns _ y mm _ _ oy => ⟨group_visible rk alike rst pl ov.went.inv.good (mm.first.trans mm.second) oy, .refl _ _⟩, rules⟩
end Lanoda.Shell
