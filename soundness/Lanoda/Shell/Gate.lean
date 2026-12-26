import Lanoda.Shell.Positivity
/-! The stage with the constructors visible, the names of the recursors, and the choice of the elimination, when each earlier family has no parameters. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {s u : State}

/-- The number of arguments of an application. -/
def Term.args : Term → Nat
  | .app f _ => f.args + 1
  | _ => 0

/-- The number of arguments of the result of a function type. -/
def Term.tail : Term → Nat
  | .pi _ b => b.tail
  | t => t.args

theorem args_fill {i D} : ∀ {t : Term} {k}, (t.fill [.free i D] k).args = t.args := by
  intro t
  induction t with
  | app f a x _ => intro k; simp only [Term.fill, Term.args, x]
  | var n =>
    intro k
    simp only [Term.fill]
    split
    · rfl
    · rcases (by omega : n - k = 0 ∨ 0 < n - k) with h | h
      · simp [h, Term.args]
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]; rfl
  | _ => intro k; rfl

theorem tail_fill {i D} : ∀ {t : Term} {k}, (t.fill [.free i D] k).tail = t.tail := by
  intro t
  induction t with
  | pi d b _ y => intro k; simp only [Term.fill, Term.tail, y]
  | app f a _ _ => intro k; exact args_fill (t := .app f a)
  | var n =>
    intro k
    have h := args_fill (i := i) (D := D) (t := .var n) (k := k)
    simp only [Term.fill] at h ⊢
    split
    · rfl
    · rcases (by omega : n - k = 0 ∨ 0 < n - k) with h | h
      · simp [h, Term.tail, Term.args]
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]; rfl
  | _ => intro k; rfl

theorem Like.args {a b} (h : Like a b) : a.args = b.args := by
  induction h with
  | app _ _ x _ => simp only [Term.args, x]
  | _ => rfl

theorem Like.tail {a b} (h : Like a b) : a.tail = b.tail := by
  induction h with
  | pi _ _ _ y => simp only [Term.tail, y]
  | app x _ _ _ => simp only [Term.tail, Term.args, x.args]
  | _ => rfl

theorem args_applied {p} : ∀ {ws : List Term}, (applied p ws).args = p.args + ws.length
  | [] => rfl
  | w :: ws => by
    show (Term.app (applied p ws) w).args = _
    simp only [Term.args, args_applied (ws := ws), List.length_cons]
    omega

theorem applied_args : ∀ {t : Term} {n}, n ≤ t.args → ∃ p ws, applied p ws = t ∧ ws.length = n
  | t, 0, _ => ⟨t, [], rfl, rfl⟩
  | .app f a, n + 1, h => by
    obtain ⟨p, ws, e, l⟩ := applied_args (t := f) (n := n) (by simp only [Term.args] at h; omega)
    exact ⟨p, a :: ws, by rw [← e]; rfl, by simp [l]⟩
  | .var _, n + 1, h | .free _ _, n + 1, h | .sort _, n + 1, h | .const _ _, n + 1, h | .lam _ _, n + 1, h | .pi _ _, n + 1, h
  | .letE _ _ _, n + 1, h | .proj _ _ _, n + 1, h | .natural _ _ _, n + 1, h => by simp [Term.args] at h

theorem applied_name {c d : Int} {ls ms} : ∀ {vs ws : List Term}, applied (.const c ls) vs = applied (.const d ms) ws → c = d
  | [], [], h => (Term.const.inj h).1
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, w :: ws, h => applied_name (Term.app.inj (show Term.app (applied (.const c ls) vs) v = .app (applied (.const d ms) ws) w from h)).1

theorem tail_result {m : Term} (h : ∀ D b, m ≠ .pi D b) : m.tail = m.args := by
  cases m <;> first | rfl | exact absurd rfl (h _ _)

theorem Binders.tail {L t Fs m} (h : Binders L t Fs m) : m.tail = t.tail := by
  induction h with
  | nil => rfl
  | snoc _ ih => rw [tail_fill, ← ih]; rfl

theorem Fielded.tail {R : Setting} {T : Typing R} {z L l0 t Hs Fs m Hs'} (h : Fielded T z L l0 t Hs Fs m Hs') : m.tail = t.tail := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => rw [tail_fill, ← ih]; rfl

/-- Each field that the kernel opens has a type in the context before it. -/
theorem Shared.binders (sw : Sealed W) {Ps m0 Fs m} (r : Shared W us Ps.reverse m0) (h : Binders Ps.length m0 Fs m) :
    Shared W us (Ps ++ Fs).reverse m ∧ ∀ D ∈ Fs, ∃ Rs, Shared W us Rs D := by
  induction h with
  | nil => exact ⟨by simpa using r, by simp⟩
  | snoc _ ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨by simpa [Nat.add_comm] using a.open sw, fun D q => ?_⟩
    rcases List.mem_append.1 q with q | q
    · exact b D q
    · obtain rfl := List.mem_singleton.1 q
      obtain ⟨S, G, x, X, f, v, t⟩ := a
      cases v with
      | pi sD _ =>
        obtain ⟨_, _, hD, _⟩ := pi_inv t
        exact ⟨_, S, G, _, _, f, sD, hD⟩

/-- Facts from the loader about the constructors of the group. No constant is in the first three stages, other than the families and the constructors. -/
structure MakersLoaded (s : State) (types : Nat) (number : Nat → Nat) (name : Nat → Nat) (maker : Nat → Nat → Nat) : Prop where
  kinds : ∀ j i : Nat, j < types → i < number j → s.array "constantKind" (maker j i) = 7 ∧ s.array "nameKnown" (maker j i) = 0 ∧
    s.array "constructorInductive" (maker j i) = name j ∧ ∀ k ∈ [1, 2, 3, 21, 22], s.array "knownName" k ≠ maker j i
  second : ∀ c, s.array "constantJob" c = s.scalar "currentDeclaration" → s.array "constantStage" c ≤ 2 →
    (∃ j, j < types ∧ c = name j) ∨ ∃ j i, j < types ∧ i < number j ∧ c = maker j i

/-- Facts from the loader about the recursors of the group: each one has a name and a type, and no number is too large. -/
def RecursorsLoaded (s : State) (start : Int) (types : Nat) (count : Int) : Prop := ∀ i : Nat, (i : Int) < count →
  ∃ t, NameSite s (s.array "constructorList" (start + types + i)) t

/-- The four conditions of the fields, the constructors, the names of the recursors, and the elimination. -/
theorem group_later {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form} {recursors : Int} {F : Nat}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (mst : ∀ j i, j < types → i < number j → V.constants (maker j i) = some ⟨us, form j i, none⟩)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types recursors) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs) {T : Typing (plainSetting V vs)}
    (eT : T = typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) :
    ∀ p y x Ps l0, 0 < types → Prepared u start types p → GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number →
      (∀ Hs k d, Expanded T x Ps.length types l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs k 0 d → Hs.length ≤ F → ∀ h, Hs[k]? = some h →
        ∃ ls ws ks number count ns' t, RowSite T (Limited V vs) x Ps.length h ls ws ks number count ns' t ∧ ∀ Hs (i : Nat) d,
          Expanded T x Ps.length types l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs k i d → i < number → Hs.length ≤ F →
          ∃ ns' t, CellSite T (Limited V vs) x Ps.length l0 F Hs (x.array "constructorList" (ks + i)) ls ws ns' t) ∧
      (∀ v Hs d, Hs.length ≤ F → d ≤ 65535 → FieldsState T x (u.scalar "stackTop") Ps types l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs.length 0 Hs d 0 v →
        (plainSetting V vs).good (staged v 2) ∧ Carried (plainSetting V vs) (plainSetting V vs) v) ∧
      (∀ q (count : Nat), recursors = count → Beyond ["familyHead", "familyName", "recursorName"] ["familyCount", "currentStage"] x q → ∀ i : Nat, i < count →
        ∃ t, NameSite q (q.array "constructorList" (start + types + i)) t) ∧
      (∀ v q Hs d, GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types → GateSite T q Ps Hs) := by
  subst eT
  intro p y x Ps l0 pos pr rd
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  obtain ⟨gx, ax, dx, pl, o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  refine ⟨fun Hs k d hi _ h q => ?_, fun v Hs d _ _ st => ⟨?_, .refl _ _⟩, fun q n en bq i hi => ?_, fun v q Hs d gc => ?_⟩
  · have eh := hi.none o.lone o.own
    subst eh
    obtain ⟨lt, rfl⟩ := heads_get q
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams k lt
    have mk := b.makers k lt
    have kd := (b.family k lt).1
    have pp := fr.parameters
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
    refine ⟨us.map .param, locals 0 Ps, starts k, number k, _, us, t, o.row (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (e := plain_meant V vs) lw (stocked.moved ax) lt
      ⟨?_, nd, ?_⟩ ⟨?_, ?_, mk.low, mk.small⟩ mt sh rd.few ?_ ?_, fun Hs i d hi lt' _ => ?_⟩
    · rw [ax _ (by decide) (by decide), ty k lt]; exact g.levels.grow gx
    · rw [ax _ (by decide) (by decide)]; exact gx.holds h
    · rw [ax _ (by decide) (by decide)]; exact mk.start
    · rw [ax _ (by decide) (by decide)]; exact mk.total
    · rw [ax _ (by decide) (by decide)]; exact kd
    · rw [ax _ (by decide) (by decide)]; exact pp
    · have eh := hi.none o.lone o.own
      subst eh
      obtain ⟨t, P, en, _, _, mt, sh⟩ := cells k i lt lt'
      exact ⟨us, t, o.cell (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (e := plain_meant V vs) lw (stocked.moved ax) en mt sh⟩
  · obtain ⟨_, ov⟩ := st.opened
    have gv : Grow s v := gx.trans st.beyond.grow
    have av : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → v.array a = s.array a := fun a m q =>
      (st.beyond.arrays a m (fun h => q (List.mem_cons_of_mem _ h))).trans (ax a m q)
    have dy : v.scalar "currentDeclaration" = s.scalar "currentDeclaration" := (st.beyond.scalars _ (by decide) (by decide)).trans dx
    refine Plain.staged (s := v) (W := V) ov.went.inv.good fun c vis => ?_
    unfold Visible at vis ⊢
    rw [show (staged v 2).array = v.array from rfl, show (staged v 2).scalar "currentDeclaration" = v.scalar "currentDeclaration" by simp [staged],
      show (staged v 2).scalar "currentStage" = 2 by simp [staged]] at vis
    rcases vis with ⟨v0, vis | ⟨v1, v2⟩⟩
    · exact .inl ⟨v0, .inl vis⟩
    rw [av _ (by decide) (by decide), dy] at v1
    rw [av _ (by decide) (by decide)] at v2
    rcases ml.second c v1 v2 with ⟨j, q, rfl⟩ | ⟨j, i, q, hi, rfl⟩
    · have k := b.family j q
      obtain ⟨_, t, h, cl, st'⟩ := g.families j q
      refine .inr ⟨⟨⟨name j, _, t, rfl, cst j q, ⟨?_, nd, ?_⟩, cl, st'⟩, fun z => ?_⟩, fun i m => by rw [av _ (by decide) (by decide)]; exact k.2.2.2.2 i m⟩
      · rw [av _ (by decide) (by decide), ty j q]; exact g.levels.grow gv
      · rw [av _ (by decide) (by decide)]; exact gv.holds h
      · rw [av _ (by decide) (by decide)] at z
        have := k.1
        omega
    · have k := ml.kinds j i q hi
      obtain ⟨t', _, en, _⟩ := cells j i q hi
      obtain ⟨e1, t, h, cl, st'⟩ := b.types j i q hi
      have nm := en.names
      rw [ax "constructorList" (by decide) (by decide), e1, ax _ (by decide) (by decide), ← av _ (by decide) (by decide)] at nm
      refine .inr ⟨⟨⟨maker j i, _, t, rfl, mst j i q hi, ⟨nm.grow st.beyond.grow, nd, ?_⟩, cl, st'⟩, fun z => ?_⟩, fun i m => by rw [av _ (by decide) (by decide)]; exact k.2.2.2 i m⟩
      · rw [av _ (by decide) (by decide)]; exact gv.holds h
      · rw [av _ (by decide) (by decide)] at z
        have := k.1
        omega
  · have aq : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → q.array a = s.array a := fun a m z =>
      (bq.arrays a m (fun h => z (List.mem_cons_of_mem _ h))).trans (ax a m (fun h => z (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])))
    obtain ⟨t, ns⟩ := rl i (by omega)
    refine ⟨t, ?_⟩
    rw [aq "constructorList" (by decide) (by decide)]
    exact ⟨by rw [aq _ (by decide) (by decide)]; exact (gx.trans bq.grow).holds ns.source, ns.size,
      by rw [aq "nameText" (by decide) (by decide), aq "textStart" (by decide) (by decide)]; exact ns.start,
      by rw [aq "nameText" (by decide) (by decide), aq "textLength" (by decide) (by decide)]; exact ns.length, ns.real⟩
  · have hi := gc.fields.history
    have eh := hi.none o.lone o.own
    subst eh
    have bq := gc.beyond
    have gq : Grow s q := gx.trans bq.grow
    have aq : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → q.array a = s.array a := fun a m z =>
      (bq.arrays a m (fun h => z (List.mem_cons_of_mem _ h))).trans (ax a m (fun h => z (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])))
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams 0 pos
    have mk := b.makers 0 pos
    have kd := (b.family 0 pos).1
    have sk := stocked _ kd
    have pp := fr.parameters
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
    have q0 : (headsOf (p.array "groupNames") (us.map .param) Ps types)[0]? = some ((name 0 : Int), applied (.const (name 0) (us.map .param)) (locals 0 Ps)) := by
      rw [← o.names 0 pos, List.getElem?_eq_some_iff]
      exact ⟨by rw [headsOf_length]; exact pos, by simp [headsOf]⟩
    refine ⟨name 0, us.map .param, locals 0 Ps, (s.array "inductiveIndices" (name 0)).toNat, q0, ?_, ?_, ?_, ?_, ?_, ?_, fun one => ?_⟩
    · rw [aq _ (by decide) (by decide), locals_length]; exact pp
    · rw [locals_length]; exact rd.few
    · have one : q.scalar "oneLevel" = s.scalar "oneLevel" :=
        (bq.scalars _ (by decide) (by decide)).trans ((rd.beyond.scalars _ (by decide) (by simp)).trans ((rd.before.scalars _ (by decide) (by decide)).trans
          ((pr.scalars _ (by decide)).trans (e.scalars _ (by decide)))))
      rw [one]
      exact gq.level _ _ fv.one
    · rw [aq _ (by decide) (by decide), mk.total]; omega
    · rw [aq _ (by decide) (by decide)]; omega
    · omega
    · rw [aq _ (by decide) (by decide), mk.total] at one
      have n0 : 0 < number 0 := by omega
      obtain ⟨t', P', en, st', _, mt', sh'⟩ := cells 0 0 pos n0
      have ec : q.array "constructorList" (q.array "inductiveConstructorStart" (name 0)) = x.array "constructorList" (starts 0 + (0 : Nat)) := by
        rw [aq _ (by decide) (by decide), aq _ (by decide) (by decide), ax _ (by decide) (by decide), mk.start]; simp
      refine ⟨us, t', ?_, fun a m0 lk sp => ?_⟩
      · rw [ec]
        exact en.grow bq.grow (bq.arrays _ (by decide) (by decide)) (bq.arrays _ (by decide) (by decide))
      have s0 := stripped_shared sw lw mt' sh' lk sp
      refine ⟨s0.closed, fun Fs m bi => ⟨fun D md => ?_, fun np => ?_⟩⟩
      · obtain ⟨Rs, r⟩ := (s0.binders sw bi).2 D md
        refine ⟨r.closed, ?_⟩
        obtain ⟨S, G, z, Z, f, v, k⟩ := r
        exact ⟨S, G, f.standing sw, ⟨z, v⟩, fun _ => ⟨z, Z, v, k⟩⟩
      · rw [headsOf_length] at hi
        have cn : x.array "inductiveConstructorCount" (name 0) = number 0 := by rw [ax _ (by decide) (by decide)]; exact mk.total
        obtain ⟨ns, t2, a2, m2, Fs2, r2, Hs2, G2, en2, lk2, sp2, cs⟩ := hi.all o.lone o.own 0 0 _ _ _ q0 (.inl ⟨pos, by rw [cn]; omega⟩)
        rw [show x.array "inductiveConstructorStart" (name 0) = starts 0 by rw [ax _ (by decide) (by decide)]; exact mk.start] at en2
        obtain rfl := en.names.unique en2.names
        obtain rfl := en.holds.unique en2.holds
        have be := cs.belongs
        rw [cs.none o.lone (o.current 0 pos) q0, cs.fields.none o.lone, List.append_nil] at be
        obtain ⟨c', ls', vs', ws', p', h', ins, hk, eq⟩ := be
        have hk' := hk.symm.trans q0
        obtain rfl := Option.some.inj hk'
        have cc : c' = name 0 := by
          rcases eq with eq | ⟨eq, _⟩
          · exact applied_name (ins.head.trans eq)
          · exact eq.symm
        have ix := ins.indices
        rw [cc, ax _ (by decide) (by decide)] at ix
        have e1 := (bi.tail.trans (stripped mt' (by rwa [own_levels] at lk) sp).tail)
        have e2 := (cs.fields.tail.trans (stripped mt' (by rwa [own_levels] at lk2) sp2).tail)
        rw [tail_result np] at e1
        rw [tail_result cs.result, ← ins.whole, args_applied] at e2
        exact applied_args (by omega)
/-- A new constant of a list has the type from the list. -/
theorem declares_constant : ∀ {l : List (Nat × Expr)} {a}, (l.map Prod.fst).Nodup → a ∈ l → (W.declares us l).constants a.1 = some ⟨us, a.2, none⟩
  | b :: l, a, nd, m => by
    obtain ⟨nb, nl⟩ := List.nodup_cons.1 nd
    simp only [World.declares, World.declare, Env.add]
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have ne : a.1 ≠ b.1 := fun q => nb (q ▸ List.mem_map_of_mem m)
      rw [ite_eq_right ne]
      exact declares_constant nl m

/-- What the kernel knows when it starts with `check_recursors` for a group of the theory `V`. The number `large` is 1 only if the group can eliminate into
each universe. The list `us` has the universe parameters of the group, and `vs` has all universe parameters that the theory permits. -/
def GateKnown (V : World) (us vs : List Nat) (u : State) (start : Int) (types : Nat) (number : Nat → Nat) : Prop :=
  ∃ (sw : Sealed V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (p y x v q r : State) (Ps : List Term) (l0 : Level) (Hs : List (Int × Term)) (d : Nat) (large : Int),
    0 < types ∧ Prepared u start types p ∧
    GroupRead (typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)) (typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs))
      (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number ∧
    GroupChecked (typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)) x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types ∧
    Defines (plainSetting V vs) q ∧ Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r ∧
    (large = 0 ∨ large = 1 ∧ Large (typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)) q Ps.length l0 Hs)

/-- The theory `V` is ready for the phases of `check_inductive`: it has the families and the constructors of the group, with correct types. -/
structure GroupTheory (V : World) (s : State) (c : Nat) (us : List Nat) (types : Nat) (number name : Nat → Nat) (type : Nat → Expr) (maker : Nat → Nat → Nat)
    (form : Nat → Nat → Expr) : Prop where
  definitional : Definitional V
  nodup : us.Nodup
  levels : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c
  families : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩
  typed : ∀ j, j < types → ∃ l, Judge V us [] (typed (type j) (.sort l))
  makers : ∀ j i, j < types → i < number j → V.constants (maker j i) = some ⟨us, form j i, none⟩
  drafted : Drafted V s

/-- When the kernel accepts a group whose earlier families have no parameters, the theory with the families and the constructors is ready. -/
theorem group_theory (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V) {c start types pcount number name type starts maker form}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 58 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64)
    (ml : MakersLoaded s types number name maker) {n} :
    Runs program n "check_declaration" [] s fun _ _ => Assembled ((W.families us name type types).declares us (makerList types number maker form)) ∧ Smaller W ((W.families us name type types).declares us (makerList types number maker form)) ∧ Filed ((W.families us name type types).declares us (makerList types number maker form)) s ∧
      (∀ d q, ((W.families us name type types).declares us (makerList types number maker form)).constants d = some q → W.constants d = some q ∨ (∃ j, j < types ∧ d = name j) ∨ ∃ j i, j < types ∧ i < number j ∧ d = maker j i) ∧
      GroupTheory ((W.families us name type types).declares us (makerList types number maker form)) s c us types number name type maker form := by
  have r0 := reg W as
  refine Runs.next ((families_typed df (r0.injective _) (r0.unique _) (r0.conservative _) (r0.firing _) f g (by omega)).mono fun _ _ h => h) fun ⟨nd, ty⟩ => ?_
  have big : Smaller W (W.families us name type types) := families_larger one fresh
  refine Runs.next ((makers_typed as df reg f g b (by omega) one fresh).mono fun _ _ h => h) fun ⟨av1, dv1, _, mty⟩ => ?_
  obtain ⟨av, dv, big2, old⟩ := declares_ready (us := us) av1 dv1 apart fun a m => by
    simp only [makerList, List.mem_flatMap, List.mem_range, List.mem_map] at m
    obtain ⟨j, hj, i, hi, rfl⟩ := m
    obtain ⟨_, t, _, _, st⟩ := b.types j i hj hi
    exact ⟨(new j i hj hi).1, (new j i hj hi).2, ⟨t, st⟩, mty j i hj hi⟩
  have cst : ∀ j, j < types → ((W.families us name type types).declares us (makerList types number maker form)).constants (name j) = some ⟨us, type j, none⟩ :=
    fun j q => big2.constants (families_constant one q)
  have mst : ∀ j i, j < types → i < number j →
      ((W.families us name type types).declares us (makerList types number maker form)).constants (maker j i) = some ⟨us, form j i, none⟩ := fun j i hj hi =>
    declares_constant (a := (maker j i, form j i)) apart (by
      simp only [makerList, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨j, hj, i, hi, rfl⟩)
  have tv : ∀ j, j < types → ∃ l, Judge ((W.families us name type types).declares us (makerList types number maker form)) us [] (typed (type j) (.sort l)) :=
    fun j q => let ⟨l, h⟩ := (ty j q).1; ⟨l, Judge.larger big2 (Judge.larger big h)⟩
  have known : ∀ d q, ((W.families us name type types).declares us (makerList types number maker form)).constants d = some q → W.constants d = some q ∨ (∃ j, j < types ∧ d = name j) ∨ ∃ j i, j < types ∧ i < number j ∧ d = maker j i := by
    intro n q h
    by_cases m : n ∈ (makerList types number maker form).map Prod.fst
    · simp only [makerList, List.mem_map, List.mem_flatMap, List.mem_range] at m
      obtain ⟨_, ⟨j, hj, i, hi, rfl⟩, rfl⟩ := m
      exact .inr (.inr ⟨j, i, hj, hi, rfl⟩)
    · rw [old n m] at h
      exact (families_known h).imp id fun ⟨j, a, e⟩ => .inl ⟨j, a, e.symm⟩
  have fv : Filed ((W.families us name type types).declares us (makerList types number maker form)) s := f.larger (big.trans big2) (fun _ h => families_rules (declares_rules h)) fun {n q} h => by
    rcases known n q h with h | ⟨j, a, rfl⟩ | ⟨j, i, hj, hi, rfl⟩
    · exact .inl h
    · have k := b.family j a
      exact .inr ⟨.inr (.inl ⟨k.1, k.2.2.1⟩), k.2.1⟩
    · have k := ml.kinds j i hj hi
      have o := (b.family j hj).2.2.1
      refine .inr ⟨.inr (.inr ⟨k.1, fun rc => ?_⟩), k.2.1⟩
      obtain ⟨_, _, r1, r2, _⟩ := rc
      rw [k.2.2.1] at r1 r2
      omega
  exact fun _ _ _ => ⟨av, big.trans big2, fv, known, dv, nd, fun j q => (ty j q).2, cst, tv, mst, fv.toDrafted⟩

/-- The phases of `check_inductive` before `check_recursors`, in a theory that is ready. The rest of the function gets each fact in `rest`. -/
theorem gate_run_at {V : World} {vs : List Nat} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form} {F M : Nat} {P : State → Prop}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (fire : Firing V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 58 ≤ 2 ^ 61)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    (rest : ∀ u, Begun us s u → ∀ p y x v q r Ps l0 Hs d (large : Int), 0 < types → Prepared u start types p →
      GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number → cost x ≤ cost u + 2 ^ 50 →
      GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types → Defines (plainSetting V vs) q →
      Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T q Ps.length l0 Hs) → ∀ m,
      Runs program m "check_recursors" [large] r fun _ e =>
        ∀ m', Runs program m' "pin_inductive" [e.array "constructorList" start] { e with scalar := set e.scalar "stackTop" (e.scalar "parameterBase") } fun _ y => P y) {n} :
    Runs program n "check_declaration" [] s fun _ u => P u := by
  subst eT
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  refine group_declaration_at (us := us) g.head g.kind g.levels (fun m => by have := fv.idle m; omega) (start := start) (types := types) (number := number) (fun u b => ?_) fun u e m r er => ?_
  · have l := g.listed
    have cd := b.scalars "currentDeclaration" (by decide)
    exact ⟨by rw [b.arrays _ (by decide), cd]; exact l.first, by rw [b.arrays _ (by decide), cd]; exact l.families, l.low, l.few,
      fun j q => by rw [b.arrays _ (by decide), b.arrays _ (by decide)]; exact l.counts j q, l.small⟩
  obtain ⟨sites, valueless, enter, made⟩ := group_sites dv inj uniq cons fv g b nd ty cst e sub
  have w := fv.begun_wide e sub
  have gr := (e.grow fv).2.2
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, e.fuel, e.scalars "walkEpoch" (by decide)]
  let T := typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have C : ∀ n, Correct (plainSetting V vs) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting V vs) (plain_meant V vs)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have K := limits sw (plainSetting V vs) (plain_meant V vs)
  have H := sharing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have P : Comparing (plainSetting V vs) := plain_maintains.comparing
  have hs : ∀ n, SortSpec T n := fun n => (C n).others.sort
  have hf : ∀ n, TotalSpec (plainSetting V vs) "reduce_full" [] n := fun n => (C n).full
  have he : ∀ n, EqualSpec T n := fun n => (C n).others.equal
  have hi : ∀ n, InferSpec T n := fun n => (C n).others.infer
  subst er
  refine check_inductive_step (T0 := T) (T1 := T) (T2 := T) (start := start) (types := types) (pcount := pcount) (number := number) (starts := starts) (ns := us) (F := F) (M := M)
    K H P K H P P hs hf he hs hf he hi hi hf w (plain_defines dv uniq w.good) g.listed.low g.listed.few (by rw [cu]; exact room)
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide)]; exact g.parameters) g.few
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide), g.first]; exact g.levels.grow gr) sites (fun _ h => h)
    (fun d => by rw [e.arrays _ (by decide)]; exact counts d) size recursors valueless (fun p x y Ps l0 h1 h2 h3 => ⟨enter p x y Ps l0 h1 h2 h3, .refl _ _⟩) b.total made
    (group_later dv inj uniq cons fv g b nd ty cst tv mst lone stocked current ml rl e sub rfl)
    fun p y x v q r Ps l0 Hs d large pos pr rd cx gc dq ov la m => rest u e p y x v q r Ps l0 Hs d large pos pr rd cx gc dq ov la m

/-- The phases of `check_inductive` before `check_recursors`, in a theory that is ready. The final state is not in the result. -/
theorem gate_run {V : World} {vs : List Nat} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form} {F M : Nat} {A : Prop}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (fire : Firing V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 58 ≤ 2 ^ 61)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    (rest : ∀ u, Begun us s u → ∀ p y x v q r Ps l0 Hs d (large : Int), 0 < types → Prepared u start types p →
      GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number → cost x ≤ cost u + 2 ^ 50 →
      GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types → Defines (plainSetting V vs) q →
      Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r → (large = 0 ∨ large = 1 ∧ Large T q Ps.length l0 Hs) → ∀ m,
      Runs program m "check_recursors" [large] r fun _ _ => A) {n} :
    Runs program n "check_declaration" [] s fun _ _ => A :=
  gate_run_at (P := fun _ => A) sub gt inj uniq cons fire g b room lone stocked current counts size recursors ml rl eT
    fun u e p y x v q r Ps l0 Hs d large pos pr rd cx gc dq ov la m => (rest u e p y x v q r Ps l0 Hs d large pos pr rd cx gc dq ov la m).mono fun _ _ a _ => runs_any fun _ _ => a

/-- When the kernel accepts a group whose earlier families have no parameters, each check before `check_recursors` was correct in the theory with the families and the
constructors. -/
theorem gate_sound {vs : List Nat} (sub : ∀ m ∈ us, m ∈ vs) (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V) {c start types pcount number name type starts maker form} {F M : Nat}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 58 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration"))) {n} :
    Runs program n "check_declaration" [] s fun _ _ =>
      ∃ u, Begun us s u ∧ GateKnown ((W.families us name type types).declares us (makerList types number maker form)) us vs u start types number := by
  refine Runs.next ((group_theory as df reg f g b room one fresh apart new ml).mono fun _ _ h => h) fun ⟨av, _, _, _, gt⟩ => ?_
  have rv := reg _ av
  exact gate_run sub gt (rv.injective vs) (rv.unique vs) (rv.conservative vs) (rv.firing vs) g b room lone stocked current counts size recursors ml rl rfl
    fun u e p y x v q r Ps l0 Hs d large pos pr rd _ gc dq ov la m _ _ _ =>
      ⟨u, e, gt.definitional.founded.tight, rv.injective vs, rv.unique vs, rv.conservative vs, p, y, x, v, q, r, Ps, l0, Hs, d, large, pos, pr, rd, gc, dq, ov, la⟩
end Lanoda.Shell
