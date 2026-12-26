import Lanoda.Shell.Occurrence
/-! `check_declaration` accepts only constructors with strictly positive fields and small universes, when each earlier family has no parameters. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {s u : State}

/-- Facts from the loader about each family of the file. -/
def Stocked (z : State) : Prop := ∀ c, z.array "constantKind" c = 6 →
  0 ≤ z.array "inductiveIndices" c ∧ z.array "inductiveIndices" c ≤ 65535 ∧ z.array "inductiveParameters" c ≤ 65535 ∧ c ∈ members z (z.array "constantJob" c)

theorem own_levels (t : Term) : t.instLevels (assign us (us.map .param)) = t := by
  have e : assign us (us.map .param) = assign [] [] := by
    funext n
    induction us with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, assign]
      split
      · rename_i q; rw [q]
      · rw [ih]; simp [assign]
  rw [e, levels_param]

section
variable {R : Setting} {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {e : Meant W us R}
  {z : State} {ps : List Nat} {Ps : List Term} {names : Int → Int} {name : Nat → Nat} {types : Nat}

theorem OwnTable.sound (o : OwnTable W us ps z Ps names name types) (k : Stocked z) {Xs m} (r : Shared W us (Xs ++ Ps.reverse) m) :
    Sound (typing sw inj uniq cons R e) z m (headsOf names (ps.map .param) Ps types) where
  narrow c _ _ _ q := k c q
  pair c ls vs ws p i h q := by
    obtain ⟨j, q⟩ := List.getElem?_of_mem q
    obtain ⟨lt, q⟩ := heads_get q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
    have w := i.whole
    subst w
    obtain ⟨S, G, x, X, f, v, t⟩ := r.head
    have hd := (o.heads j lt).wide sw (Xs := Xs) ⟨S, G, f⟩
    obtain ⟨S', G', y, Y, f', v', t'⟩ := hd
    obtain ⟨rfl, rfl⟩ := f.unique f'
    rw [o.names j lt]
    exact ⟨S, G, f.standing sw, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩

/-- The kernel strips the parameters from a type `t` that starts with the parameters. -/
theorem stripped_shared {T : Typing R} (sw : Sealed W) (lw : Lawful W us) {t P a m0} (m : Matches T t Ps P) (r : Shared W us Ps.reverse P)
    (l : Like a (t.instLevels (assign ps (ps.map .param)))) (st : Strip a (locals 0 Ps).reverse m0) : Shared W us Ps.reverse m0 :=
  r.like sw lw (stripped m (by rwa [own_levels] at l) st)

theorem OwnTable.cell (lw : Lawful W us) (o : OwnTable W us ps z Ps names name types) (k : Stocked z) {t P l0 c} {F : Nat}
    (en : Entry z "constantType" c ps t) (m : Matches (typing sw inj uniq cons R e) t Ps P) (r : Shared W us Ps.reverse P) :
    CellSite (typing sw inj uniq cons R e) (Limited W us) z Ps.length l0 F (headsOf names (ps.map .param) Ps types) c (ps.map .param) (locals 0 Ps) ps t where
  entry := en
  ready a m0 l st := by
    have h := stripped_shared sw lw m r l st
    have q := h.limited sw
    rw [List.length_reverse] at q
    obtain ⟨S, G, x, X, f, v, _⟩ := h
    exact ⟨⟨S, G, f.standing sw, ⟨x, v⟩, fun q => absurd rfl q⟩, q, Nat.le_zero.1 v.bound⟩
  field a m0 l st Fs D b Hs' Is n h _ po := by
    rw [h.none o.lone]
    have h1 := (stripped_shared sw lw m r l st).fielded sw h
    obtain ⟨S, G, x, X, f, v, t⟩ := h1
    cases v with
    | pi sD _ =>
      obtain ⟨_, _, hD, _⟩ := pi_inv t
      have h2 : Shared W us (Ps ++ Fs).reverse D := ⟨S, G, _, _, f, sD, hD⟩
      have h3 := h2.positive sw e (Is := Is) (m := n) (by simpa [Nat.add_comm] using po)
      exact o.sound k (Xs := Is.reverse ++ Fs.reverse) (by simpa using h3)
  result a m0 l st Fs n Hs' h _ := by
    rw [h.none o.lone]
    exact o.sound k (Xs := Fs.reverse) (by simpa using (stripped_shared sw lw m r l st).fielded sw h)

theorem OwnTable.row (lw : Lawful W us) (o : OwnTable W us ps z Ps names name types) (k : Stocked z) {t P j ks number} (lt : j < types)
    (en : Entry z "constantType" (name j) ps t) (mk : Makers z (name j) ks number) (m : Matches (typing sw inj uniq cons R e) t Ps P) (r : Shared W us Ps.reverse P)
    (few : Ps.length ≤ 65535) (kind : z.array "constantKind" (name j) = 6) (pc : z.array "inductiveParameters" (name j) = Ps.length) :
    RowSite (typing sw inj uniq cons R e) (Limited W us) z Ps.length (names j, applied (.const (names j) (ps.map .param)) (locals 0 Ps)) (ps.map .param) (locals 0 Ps)
      ks number (z.array "inductiveIndices" (name j)).toNat ps t := by
  have s := k _ kind
  rw [o.names j lt]
  refine ⟨rfl, by rw [locals_length]; exact pc, by rw [locals_length]; exact few, by simp only; omega, by omega, mk, en, fun a m0 l st => ?_, ?_⟩
  · have h := stripped_shared sw lw m r l st
    have q := h.limited sw
    rw [List.length_reverse] at q
    exact ⟨h.closed, q⟩
  · obtain ⟨S, G, x, X, f, v, _⟩ := o.heads j lt
    exact ⟨S, G, f.standing sw, ⟨x, v⟩, fun q => absurd rfl q⟩

theorem applied_const {c d : Int} {ls ms} : ∀ {vs ws : List Term}, applied (.const c ls) vs = applied (.const d ms) ws → ls = ms ∧ vs = ws
  | [], [], h => ⟨(Term.const.inj h).2, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, w :: ws, h => by
    obtain ⟨a, b⟩ := Term.app.inj (show Term.app (applied (.const c ls) vs) v = .app (applied (.const d ms) ws) w from h)
    obtain ⟨rfl, rfl⟩ := applied_const a
    exact ⟨rfl, by rw [b]⟩

/-- The history has the check of each constructor. -/
theorem Expanded.all {T : Typing R} {L l0 Hs0 Hs k i d} (l : Lone z) (own : ∀ h ∈ Hs0, Current z h.1) (h : Expanded T z L types l0 Hs0 Hs k i d) :
    ∀ (j i' : Nat) c ls vs, Hs0[j]? = some (c, applied (.const c ls) vs) → (j < k ∧ (i' : Int) < z.array "inductiveConstructorCount" c ∨ j = k ∧ i' < i) →
      ∃ ns t a m0 Fs m Hs' G,
        Entry z "constantType" (z.array "constructorList" (z.array "inductiveConstructorStart" c + i')) ns t ∧
        Like a (t.instLevels (assign ns ls)) ∧ Strip a vs.reverse m0 ∧
        Constructed T z L l0 (z.array "constructorList" (z.array "inductiveConstructorStart" c + i')) j m0 Hs0 Fs m Hs' G := by
  induction h with
  | start => intro j i' _ _ _ _ q; omega
  | @constructor Hs k i d c ls vs ns t a m0 Fs m Hs' G h q lt en lk st cn ih =>
    intro j i' c1 ls1 vs1 q1 o
    have eh := h.none l own
    subst eh
    by_cases x : j = k ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := x
      rw [q] at q1
      obtain ⟨rfl, q2⟩ := Prod.mk.inj (Option.some.inj q1)
      obtain ⟨rfl, rfl⟩ := applied_const q2
      exact ⟨ns, t, a, m0, Fs, m, Hs', G, en, lk, st, cn⟩
    · exact ih j i' c1 ls1 vs1 q1 (by omega)
  | @next Hs k i d c ls vs h q e _ ih =>
    intro j i' c1 ls1 vs1 q1 o
    have eh := h.none l own
    subst eh
    refine ih j i' c1 ls1 vs1 q1 ?_
    rcases o with ⟨a, b⟩ | ⟨a, b⟩
    · by_cases x : j = k
      · subst x
        rw [q] at q1
        have := congrArg Prod.fst (Option.some.inj q1)
        simp only at this
        subst this
        exact .inr ⟨rfl, by omega⟩
      · exact .inl ⟨by omega, b⟩
    · omega
end

/-- What the kernel knows about the families of the group after the headers. The state `x` still has the tables of the state `s`. -/
theorem group_facts {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (lone : Lone s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs) :
    ∀ {p y x Ps l0}, Prepared u start types p → GroupRead (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number →
      Grow s x ∧ (∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → x.array a = s.array a) ∧
      x.scalar "currentDeclaration" = s.scalar "currentDeclaration" ∧ Ps.length = pcount ∧ OwnTable V vs us x Ps (p.array "groupNames") name types ∧
      ∀ j : Nat, j < types → ∃ t P, Holds s (s.array "constantType" (name j)) t ∧ Sees (fun _ => none) 0 t (type j) ∧ Matches (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) t Ps P ∧ Shared V vs Ps.reverse P ∧
        FamilyRead (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) p (name j) t Ps l0 := by
  have sw := dv.founded.tight
  have w := fv.begun_wide e sub
  have gr := (e.grow fv).2.2
  let T := typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
  have closedShared : ∀ {t x}, Sees (fun _ => none) 0 t x → (∃ l, Judge V vs [] (typed x (.sort l))) → Shared V vs [] t := fun st ⟨_, j⟩ => ⟨_, _, _, _, .nil, st, j⟩
  intro p y x Ps l0 pr rd
  have grown : Grow s p := gr.trans (w.group (fun a m => pr.arrays a (by rintro rfl; exact m (by decide))) pr.scalars).2.1
  have gx : Grow s x := grown.trans (rd.before.grow.trans rd.beyond.grow)
  have pa : ∀ a, a ≠ "groupNames" → a ≠ "activeLevel" → p.array a = s.array a := fun a q1 q2 => (pr.arrays a q1).trans (e.arrays a q2)
  have ax : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → x.array a = s.array a := fun a m q =>
    (rd.beyond.arrays a m (by simp)).trans ((rd.before.arrays a m (fun h => q (List.mem_cons_of_mem _ h))).trans
      (pa a (by rintro rfl; exact q (by decide)) (by rintro rfl; revert m; decide)))
  have dx : x.scalar "currentDeclaration" = s.scalar "currentDeclaration" :=
    (rd.beyond.scalars _ (by decide) (by simp)).trans ((rd.before.scalars _ (by decide) (by decide)).trans ((pr.scalars _ (by decide)).trans (e.scalars _ (by decide))))
  have named : ∀ j : Nat, j < types → p.array "groupNames" j = name j := fun j q => by
    rw [pr.names j q, e.arrays _ (by decide)]; exact (g.families j q).1
  have pl : Ps.length = pcount := by
    have h := rd.count
    rw [pr.count, e.arrays _ (by decide), e.arrays _ (by decide), g.parameters] at h
    omega
  have fams : ∀ j : Nat, j < types → ∃ t P, Holds s (s.array "constantType" (name j)) t ∧ Sees (fun _ => none) 0 t (type j) ∧ Matches T t Ps P ∧ Shared V vs Ps.reverse P ∧
      FamilyRead T p (name j) t Ps l0 := fun j q => by
    obtain ⟨t', fr⟩ := rd.families j q
    rw [named j q] at fr
    obtain ⟨_, t, h, cl, st⟩ := g.families j q
    have so := fr.source
    rw [pa _ (by decide) (by decide)] at so
    obtain rfl := so.unique (grown.holds h)
    obtain ⟨P, Is, m, l, sh, _⟩ := fr.shape
    have mt : Matches T t' Ps P := sh.elim (Opens.matches fun x => (Or.inl rfl : Alike V vs x x)) id
    obtain ⟨S, G, z, Z, f1, v1, k1, _⟩ := matched mt st (closedShared st (tv j q)) rd.framed
    exact ⟨t', P, h, st, mt, ⟨S, G, z, Z, f1, v1, k1⟩, fr⟩
  refine ⟨gx, ax, dx, pl, ⟨fun d q => ?_, named, fun j q => ?_, fun j q => (b.family j q).2.2.2.1, fun j q => ?_⟩, fams⟩
  · rw [ax _ (by decide) (by decide)] at q
    rw [ax _ (by decide) (by decide), dx, ax _ (by decide) (by decide)]
    exact lone d q
  · unfold Current
    rw [ax _ (by decide) (by decide), dx]
    exact current j q
  · obtain ⟨t, P, _, st, mt, _, _⟩ := fams j q
    have jc : Judge V vs [] (typed (.const (name j) (us.map .param)) (type j)) := by
      have := Judge.const (us := vs) (G := []) (cst j q) (ls := us.map .param) (by simp) (by
        intro l m
        obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
        exact sub _ m')
      have si := st.instLevels (assign us (us.map .param))
      rw [own_levels] at si
      rwa [si.unique st] at this
    obtain ⟨S, G, y', z, f1, v1, _, k1⟩ := matched_head mt st (closedShared st (tv j q)) (.const _ _) jc rd.framed
    exact ⟨S, G, y', z, f1, v1, k1⟩

/-- The constructors of the group after the headers. -/
theorem group_cells {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (lone : Lone s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs) :
    ∀ {p y x Ps l0}, Prepared u start types p → GroupRead (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number →
      ∀ j i : Nat, j < types → i < number j → ∃ t P, Entry x "constantType" (x.array "constructorList" (starts j + i)) us t ∧ Sees (fun _ => none) 0 t (form j i) ∧
        (∃ l, (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)).typed 1 t (.sort l)) ∧ Matches (typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs)) t Ps P ∧ Shared V vs Ps.reverse P := by
  intro p y x Ps l0 pr rd j i hj hi
  obtain ⟨gx, ax, _, _, o, _⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  obtain ⟨t', P, hr⟩ := rd.headers j hj i hi
  obtain ⟨e1, t, h, _, st⟩ := b.types j i hj hi
  have ay : ∀ a ∈ fixedNames, y.array a = x.array a := fun a m => (rd.beyond.arrays a m (by simp)).symm
  have yn : y.array "groupNames" j = name j := by rw [rd.before.arrays "groupNames" (by decide) (by decide)]; exact o.names j hj
  have key : y.array "constructorList" (y.array "inductiveConstructorStart" (y.array "groupNames" j) + i) = maker j i := by
    rw [yn, ay _ (by decide), ay _ (by decide), ax _ (by decide) (by decide), ax _ (by decide) (by decide), (b.makers j hj).start, e1]
  rw [key] at hr
  have so := rd.beyond.grow.holds hr.source
  rw [ay _ (by decide), ax _ (by decide) (by decide)] at so
  obtain rfl := so.unique (gx.holds h)
  refine ⟨t', P, ⟨?_, nd, ?_⟩, st, hr.typed, hr.starts, hr.shared⟩
  · rw [ax "constructorList" (by decide) (by decide), e1, ← ay _ (by decide), hr.universes, rd.before.scalars _ (by decide) (by decide)]
    exact rd.universes.grow (rd.before.grow.trans rd.beyond.grow)
  · rw [ax "constructorList" (by decide) (by decide), e1, ax _ (by decide) (by decide)]
    exact so

theorem Stocked.moved {s x : State} (k : Stocked s) (ax : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → x.array a = s.array a) : Stocked x := fun d q => by
  simp only [members]
  rw [ax _ (by decide) (by decide)] at q
  rw [ax "inductiveIndices" (by decide) (by decide), ax "inductiveParameters" (by decide) (by decide), ax "constantJob" (by decide) (by decide),
    ax "declarationTypes" (by decide) (by decide), ax "declarationStart" (by decide) (by decide), ax "constructorList" (by decide) (by decide)]
  exact k d q

/-- When the kernel accepts a group whose earlier families have no parameters, each constructor is strictly positive and its universes are small enough. -/
theorem fields_sound (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V) {c start types pcount number name type starts maker form} {F M : Nat}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 58 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) {n} :
    Runs program n "check_declaration" [] s fun _ _ => GroupStrict (W.families us name type types) us name type types pcount number form := by
  have r0 := reg W as
  refine Runs.next ((families_typed df (r0.injective _) (r0.unique _) (r0.conservative _) (r0.firing _) f g (by omega)).mono fun _ _ h => h) fun ⟨nd, ty⟩ => ?_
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
  have tv : ∀ j, j < types → ∃ l, Judge (W.families us name type types) us [] (typed (type j) (.sort l)) := fun j q =>
    let ⟨l, h⟩ := (ty j q).1; ⟨l, Judge.larger big h⟩
  generalize W.families us name type types = V at big dv av cst fv tv ⊢
  have rv := reg V av
  have inj : Injective V us := rv.injective us
  have uniq : Unique V us := rv.unique us
  have cons : Conservative V us := rv.conservative us
  have fire : Firing V us := rv.firing us
  have sw := dv.founded.tight
  have lw := dv.founded.lawful us
  refine group_declaration (us := us) g.head g.kind g.levels (fun m => by have := f.idle m; omega) (start := start) (types := types) (number := number) (fun u b => ?_) fun u e m r er => ?_
  · have l := g.listed
    have cd := b.scalars "currentDeclaration" (by decide)
    exact ⟨by rw [b.arrays _ (by decide), cd]; exact l.first, by rw [b.arrays _ (by decide), cd]; exact l.families, l.low, l.few,
      fun j q => by rw [b.arrays _ (by decide), b.arrays _ (by decide)]; exact l.counts j q, l.small⟩
  obtain ⟨sites, valueless, enter, made⟩ := group_sites dv inj uniq cons fv.toDrafted g b nd (fun j q => (ty j q).2) cst e (fun _ m => m)
  have w := fv.begun e
  have gr := (e.grow fv.toDrafted).2.2
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, e.fuel, e.scalars "walkEpoch" (by decide)]
  let T := typing sw inj uniq cons (plainSetting V us) (plain_meant V us)
  have C : ∀ n, Correct (plainSetting V us) (Checks T) n := checker_correct (nat := 0) sw lw inj uniq cons (plainSetting V us) (plain_meant V us)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have closedShared : ∀ {t x}, Sees (fun _ => none) 0 t x → (∃ l, Judge V us [] (typed x (.sort l))) → Shared V us [] t := fun st ⟨_, j⟩ => ⟨_, _, _, _, .nil, st, j⟩
  have facts := @fun p y x Ps l0 => group_facts (p := p) (y := y) (x := x) (Ps := Ps) (l0 := l0) dv inj uniq cons fv.toDrafted g b nd cst tv lone current e (fun _ m => m)
  have cells := @fun p y x Ps l0 => group_cells (p := p) (y := y) (x := x) (Ps := Ps) (l0 := l0) dv inj uniq cons fv.toDrafted g b nd cst tv lone current e (fun _ m => m)
  refine Runs.mono (fields_phase (T := T) (start := start) (types := types) (pcount := pcount) (number := number) (starts := starts) (ns := us) (F := F) (M := M)
    (limits sw _ (plain_meant V us)) (sharing sw inj uniq cons _ (plain_meant V us)) plain_maintains.comparing (fun n => (C n).others.sort) (fun n => (C n).full)
    (fun n => (C n).others.equal) (fun n => (C n).others.infer) w (plain_defines dv uniq w.good) g.listed.low g.listed.few (by rw [cu]; exact room)
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide)]; exact g.parameters) g.few
    (by rw [e.arrays _ (by decide), e.arrays _ (by decide), g.first]; exact g.levels.grow gr) sites (fun d => by rw [e.arrays _ (by decide)]; exact counts d) size
    (by rw [er]; exact recursors) valueless enter b.total made (fun p y x Ps l0 pr rd Hs k d hi _ h q => ?_)) fun _ _ k => ?_
  · obtain ⟨gx, ax, dx, pl, o, fams⟩ := facts p y x Ps l0 pr rd
    have eh := hi.none o.lone o.own
    subst eh
    obtain ⟨lt, rfl⟩ := heads_get q
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams k lt
    have mk := b.makers k lt
    have kd := (b.family k lt).1
    have pp := fr.parameters
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
    refine ⟨us.map .param, locals 0 Ps, starts k, number k, _, us, t, o.row (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (e := plain_meant V us) lw (stocked.moved ax) lt
      ⟨?_, nd, ?_⟩ ⟨?_, ?_, mk.low, mk.small⟩ mt sh rd.few ?_ ?_, fun Hs i d hi lt' _ => ?_⟩
    · rw [ax _ (by decide) (by decide), (ty k lt).2]; exact g.levels.grow gx
    · rw [ax _ (by decide) (by decide)]; exact gx.holds h
    · rw [ax _ (by decide) (by decide)]; exact mk.start
    · rw [ax _ (by decide) (by decide)]; exact mk.total
    · rw [ax _ (by decide) (by decide)]; exact kd
    · rw [ax _ (by decide) (by decide)]; exact pp
    · have eh := hi.none o.lone o.own
      subst eh
      obtain ⟨t, P, en, _, _, mt, sh⟩ := cells p y x Ps l0 pr rd k i lt lt'
      exact ⟨us, t, o.cell (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (e := plain_meant V us) lw (stocked.moved ax) en mt sh⟩
  · obtain ⟨p, y, x, v, Ps, l0, Hs, d, pr, rd, fs, _⟩ := k
    obtain ⟨gx, ax, dx, pl, o, fams⟩ := facts p y x Ps l0 pr rd
    have hi := fs.history
    have eh := hi.none o.lone o.own
    subst eh
    rw [headsOf_length] at hi
    obtain ⟨S, G, fr⟩ := rd.framed
    refine ⟨G, l0, by rw [fr.length, List.length_reverse, pl], fun j q => ?_, fun j i hj hi' => ?_⟩
    · obtain ⟨t, P, _, st, _, _, rf⟩ := fams j q
      obtain ⟨P, Is, m, l, sh, un, rm, _, le⟩ := rf.shape
      have mt : Matches T t Ps P := sh.elim (Opens.matches fun x => (Or.inl rfl : Alike V us x x)) id
      obtain ⟨S', G', z, Z, f1, v1, k1, u1⟩ := matched mt st (closedShared st (tv j q)) rd.framed
      obtain ⟨rfl, rfl⟩ := fr.unique f1
      refine ⟨z, 0 + Is.length, u1, unrolls_arity sw (plain_meant V us) un (by simp) (fun S G y B f v k => ?_) S G z Z fr v1 k1⟩
      obtain ⟨y', w', s'⟩ := rm S G (f.standing sw) y B v k
      cases w'
      exact .step (s' B k).2 (.sort le)
    · have cn : x.array "inductiveConstructorCount" (name j) = number j := by rw [ax _ (by decide) (by decide)]; exact (b.makers j hj).total
      have q0 : (headsOf (p.array "groupNames") (us.map .param) Ps types)[j]? = some ((name j : Int), applied (.const (name j) (us.map .param)) (locals 0 Ps)) := by
        rw [← o.names j hj, List.getElem?_eq_some_iff]
        exact ⟨by rw [headsOf_length]; exact hj, by simp [headsOf]⟩
      obtain ⟨ns, t, a, m0, Fs, m, Hs', G', en, lk, sp, cs⟩ := hi.all o.lone o.own j i _ _ _ q0 (.inl ⟨hj, by rw [cn]; omega⟩)
      rw [show x.array "inductiveConstructorStart" (name j) = starts j by rw [ax _ (by decide) (by decide)]; exact (b.makers j hj).start] at en
      obtain ⟨t', P, en', st, ⟨l, tt⟩, mt, sh⟩ := cells p y x Ps l0 pr rd j i hj hi'
      obtain rfl := en'.names.unique en.names
      obtain rfl := en'.holds.unique en.holds
      have cl : ∃ l, Judge V us [] (typed (form j i) (.sort l)) := by
        obtain ⟨x', X, a1, a2, a3⟩ := (tt _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
        cases a2
        obtain rfl := a1.unique st
        exact ⟨l, a3⟩
      obtain ⟨S', G1, z, Z, f1, v1, k1, u1⟩ := matched mt st (closedShared st cl) rd.framed
      obtain ⟨rfl, rfl⟩ := fr.unique f1
      have lk' := stripped mt (by rwa [own_levels] at lk) sp
      obtain ⟨y', w', al⟩ := lk'.sees v1
      have sd := (fr.standing sw).2.1
      have eq := Judge.alikened sw lw k1 sd rfl al
      refine ⟨z, y', Z, u1, eq, ?_⟩
      rw [← pl]
      refine o.shapely (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (e := plain_meant V us) cs.fields (fun S G y B f v k => ?_) S G y' Z fr w'
        (eq.regular sw lw sd).2.1
      have be := cs.belongs
      rw [cs.none o.lone (o.current j hj) q0, cs.fields.none o.lone, List.append_nil] at be
      obtain ⟨_, h, es, A, rfl, q, un⟩ := o.found be f v k
      exact .result q un
end Lanoda.Shell
