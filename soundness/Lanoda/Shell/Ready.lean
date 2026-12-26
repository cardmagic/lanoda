import Lanoda.Shell.Gate
/-! The first conditions of `check_recursors`: the universe of the motives, the types of the families, and the fields of the constructors. Each earlier family
has no parameters. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {s u : State}

/-- A context below `L` gives a type to the term `t` and to each term of `H`. -/
def Amid (W : World) (us : List Nat) (H : Term → Prop) (L : Nat) (t : Term) : Prop :=
  ∃ S G x T, Standing W us S G ∧ (∀ n, L ≤ n → S n = none) ∧ Sees S 0 t x ∧ Judge W us G (typed x T) ∧ ∀ h, H h → Typable W us S G h

variable {H : Term → Prop}

theorem Amid.limited {L t} (h : Amid W us H L t) : Limited W us L t :=
  let ⟨S, G, x, T, a, b, c, d, _⟩ := h
  ⟨S, G, x, T, a, b, c, d⟩

theorem Amid.mono {L M t} (h : Amid W us H L t) (le : L ≤ M) : Amid W us H M t :=
  let ⟨S, G, x, T, a, b, c⟩ := h
  ⟨S, G, x, T, a, fun n q => b n (by omega), c⟩

theorem Limited.mono {L M t} (h : Limited W us L t) (le : L ≤ M) : Limited W us M t :=
  let ⟨S, G, x, T, a, b, c⟩ := h
  ⟨S, G, x, T, a, fun n q => b n (by omega), c⟩

theorem Amid.step {L t m} (h : Amid W us H L t) (e : Equal W us t m) : Amid W us H L m := by
  obtain ⟨S, G, x, T, st, no, v, k, r⟩ := h
  obtain ⟨y, w, f⟩ := e S G st x T v k
  exact ⟨S, G, y, T, st, no, w, (f T k).1, r⟩

theorem Amid.domain {L D b} (h : Amid W us H L (.pi D b)) : Amid W us H L D := by
  obtain ⟨S, G, x, T, st, no, v, k, r⟩ := h
  cases v with
  | pi sD sb =>
    obtain ⟨l, m, hD, _⟩ := pi_inv k
    exact ⟨S, G, _, _, st, no, sD, hD, r⟩

theorem Amid.open (sw : Sealed W) {L D b} (h : Amid W us H L (.pi D b)) : Amid W us H (L + 1) (b.fill [.free L D] 0) := by
  have tp := h.limited.top
  simp only [Term.top] at tp
  obtain ⟨S, G, x, T, st, no, v, k, r⟩ := h
  cases v with
  | pi sD sb =>
    obtain ⟨l, m, hD, hb⟩ := pi_inv k
    refine ⟨_, _, _, _, st.push sw (by omega) sD hD, fun n q => by
      simp [Scope.push, show ¬n = L by omega, show ¬n < L by omega], sb.open (D := D) (by omega) rfl, hb, fun h q => ?_⟩
    obtain ⟨y, Y, w, j⟩ := r h q
    exact ⟨_, _, w.grow (w.top st.1 no), j.weaken (D := [_]) sw .zero⟩

theorem Amid.closed {L t} (h : Amid W us H L t) : Closes t :=
  let ⟨_, _, _, _, _, _, v, _⟩ := h
  Nat.le_zero.1 v.bound

theorem Amid.binders (sw : Sealed W) {L m0 Fs m} (r : Amid W us H L m0) (h : Binders L m0 Fs m) :
    Amid W us H (L + Fs.length) m ∧ ∀ D ∈ Fs, Amid W us H (L + Fs.length) D := by
  induction h with
  | nil => exact ⟨r, by simp⟩
  | snoc _ ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨by simpa [Nat.add_assoc] using a.open sw, fun D q => ?_⟩
    rcases List.mem_append.1 q with q | q
    · exact (b D q).mono (by simp)
    · obtain rfl := List.mem_singleton.1 q
      exact a.domain.mono (by simp)

theorem Amid.positive {R : Setting} {C D Is m N} (sw : Sealed W) (e : Meant W us R) (r : Amid W us H N D) (h : Positive R C N D Is m) :
    Amid W us H (N + Is.length) m := by
  induction h with
  | nil _ q => exact r.step (by rw [← e.rel]; exact q)
  | snoc _ _ q _ ih =>
    have := (ih.open sw).step (by rw [← e.rel]; exact q)
    simpa [Nat.add_assoc] using this

/-- The head of an application has a type in the same context. -/
theorem Typable.head {S G p} : ∀ {ws : List Term}, Typable W us S G (applied p ws) → Typable W us S G p
  | [], h => h
  | w :: ws, h => by
    obtain ⟨x, T, v, k⟩ := h
    obtain ⟨y, z, rfl, sy, _⟩ := Sees.of_app (f := applied p ws) (a := w) v
    obtain ⟨A, B, h, _⟩ := app_inv k
    exact Typable.head (ws := ws) ⟨y, _, sy, h⟩

theorem Shared.amid (sw : Sealed W) {Rs t} (r : Shared W us Rs t) (all : ∀ h, H h → Shared W us Rs h) : Amid W us H Rs.length t := by
  obtain ⟨S, G, x, T, f, v, k⟩ := r
  refine ⟨S, G, x, T, f.standing sw, f.none, v, k, fun h q => ?_⟩
  obtain ⟨S', G', y, Y, f', w, j⟩ := all h q
  obtain ⟨rfl, rfl⟩ := f.unique f'
  exact ⟨y, Y, w, j⟩

theorem Plain.activated {large names : Int} {ns : List Nat} (b : Plain W vs s) (nm : Names s names ns) (fit : NamesFit s large names) (wide : ∀ m ∈ ns, m ∈ vs) :
    Plain W vs (activated s large names) := by
  by_cases e : large = 1
  · unfold NamesFit at fit
    rw [ite_eq_left e] at fit
    have ar : ∀ a, a ≠ "activeLevel" → (Shell.activated s large names).array a = s.array a := fun a q => by
      unfold Shell.activated; rw [ite_eq_left e]; exact set_other _ q
    have sc : (Shell.activated s large names).scalar = s.scalar := by unfold Shell.activated; rw [ite_eq_left e]
    have al : (Shell.activated s large names).array "activeLevel" = setAt (s.array "activeLevel") (s.array "pairFirst" names) (s.scalar "currentDeclaration") := by
      unfold Shell.activated; rw [ite_eq_left e]; simp
    generalize Shell.activated s large names = t at ar sc al ⊢
    have g : Grow s t := by
      refine ⟨fun _ _ d => d.same fun a m => ar a (by rintro rfl; revert m; decide), by rw [sc]; exact Int.le_refl _, by rw [sc]; exact Int.le_refl _,
        fun a m _ _ => by rw [ar a (by rintro rfl; revert m; decide)], fun a m _ _ => by rw [ar a (by rintro rfl; revert m; decide)], fun k => ?_⟩
      have un : Unmoved s t := ⟨fun a m => ar a (by rintro rfl; revert m; decide), fun a _ => congrFun sc a⟩
      exact ⟨un.numerals k, un.swells⟩
    have vis : ∀ {c}, Visible t c → Visible s c := fun {c} v => by
      unfold Visible at v ⊢
      rwa [ar _ (by decide), ar _ (by decide), sc] at v
    exact {
      stated := fun c v => by
        have st := b.stated c (vis v)
        obtain ⟨n, q, x, e, k, en, cl, sx⟩ := st.type
        refine ⟨⟨n, q, x, e, k, en.grow g (ar _ (by decide)) (ar _ (by decide)), cl, sx⟩, fun z => ?_⟩
        rw [ar _ (by decide)] at z
        obtain ⟨n, ps, T, V, v, e, k, ru, en, cl, sv⟩ := st.value z
        exact ⟨n, ps, T, V, v, e, k, ru, en.grow g (ar _ (by decide)) (ar _ (by decide)), cl, sv⟩
      kinds := fun k => (b.kinds k).imp (fun h => h.same fun a m => ar a (by rintro rfl; revert m; decide)) fun h => by rwa [ar _ (by decide)]
      ruled := fun c k h => (b.ruled c k (h.back (fun a m => ar a (by rintro rfl; revert m; decide)) (by rw [sc]))).same g fun a m => ar a (by rintro rfl; revert m; decide)
      singled := fun c => by unfold Singular; rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), sc]; exact b.singled c
      unnamed := fun k => by rw [ar _ (by decide)]; exact b.unnamed k
      special := fun k m v => b.special k m (by rw [ar "knownName" (by decide)] at v; exact vis v)
      names := by rw [ar _ (by decide)]; exact b.names
      count := fun c => by rw [ar _ (by decide), ar _ (by decide)]; exact b.count c
      bounds := fun c => by rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]; exact b.bounds c
      active := fun m q => by
        rw [al, sc] at q
        unfold setAt at q
        split at q
        · rename_i h
          cases nm with
          | nil => exact absurd rfl fit.1
          | cons _ pf _ =>
            rw [pf] at h
            obtain rfl : m = _ := by exact_mod_cast h
            exact wide _ (List.mem_cons_self ..)
        · exact b.active m q
      checked := fun i q => by
        rw [ar _ (by decide)] at q ⊢
        obtain ⟨x, A, h, k, r⟩ := b.checked i q
        exact ⟨x, A, g.holds h, g.holds k, r⟩
      plain := fun i q => by
        rw [ar _ (by decide)] at q ⊢
        obtain ⟨x, A, h, k, r⟩ := b.plain i q
        exact ⟨x, A, g.holds h, g.holds k, r⟩
      parents := b.parents.grow g (ar _ (by decide))
      family := fun c q => by
        rw [ar _ (by decide)] at q ⊢
        obtain ⟨ps, x, k, D, b', ls, ws, en, r⟩ := b.family c q
        refine ⟨ps, x, k, D, b', ls, ws, en.grow g (ar _ (by decide)) (ar _ (by decide)), ?_⟩
        rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]
        exact r
      cached := b.cached.grow g (ar _ (by decide)) (ar _ (by decide)) (ar _ (by decide))
      proposition := by rw [sc]; exact g.holds b.proposition }
  · unfold Shell.activated
    rw [ite_eq_right e]
    exact b
theorem Stocked.same {x : State} (k : Stocked s) (ax : ∀ a ∈ ["constantKind", "inductiveIndices", "inductiveParameters", "constantJob", "declarationTypes", "declarationStart", "constructorList"],
    x.array a = s.array a) : Stocked x := fun d q => by
  simp only [members]
  rw [ax _ (by decide)] at q
  rw [ax "inductiveIndices" (by decide), ax "inductiveParameters" (by decide), ax "constantJob" (by decide), ax "declarationTypes" (by decide),
    ax "declarationStart" (by decide), ax "constructorList" (by decide)]
  exact k d q

/-- A type that starts a field of a constructor fits the table of the families. -/
theorem Amid.fitting {R : Setting} {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {e : Meant W us R} {z : State}
    {names : Int → Int} {ps : List Nat} {Ps : List Term} {types L : Nat} (k : Stocked z) {D : Term}
    (r : Amid W us (fun h => ∃ j : Nat, j < types ∧ h = applied (.const (names j) (ps.map .param)) (locals 0 Ps)) L D) :
    Fitting (typing sw inj uniq cons R e) (Limited W us) z (headsOf names (ps.map .param) Ps types) L D := by
  refine ⟨r.closed, fun N le => ⟨(r.mono le).limited, fun Is m po => ⟨fun c _ _ _ q => k c q, fun c ls us' ws p i h q => ?_⟩⟩⟩
  have t := (r.mono le).positive sw e po
  rw [← i.whole] at t
  obtain ⟨S, G, x, T, st, _, v, j, all⟩ := t
  obtain ⟨n, q⟩ := List.getElem?_of_mem q
  obtain ⟨lt, q⟩ := heads_get q
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  exact ⟨S, G, st, Typable.head ⟨x, T, v, j⟩, all _ ⟨n, lt, rfl⟩⟩

/-- The conditions of `RecursorsReady` before the types of the recursors. The first recursor has the universe parameters `ns`. -/
theorem group_ready {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs)
    (wide : ∀ (i : Nat) ns, i < types → Names s (s.array "constantLevels" (s.array "constructorList" (start + types + i))) ns → ∀ m ∈ ns, m ∈ vs)
    {T : Typing (plainSetting V vs)} (eT : T = typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    (K : Limits (plainSetting V vs) (Limited V vs)) (hf : ∀ m, TotalSpec (plainSetting V vs) "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    {p y x v q r Ps l0 Hs d} {large : Int} (pos : 0 < types) (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r) :
    ∃ ns, Names r (r.array "constantLevels" (r.array "recursorName" 0)) ns ∧ (∀ m ∈ ns, m ∈ vs) ∧ before number Hs.length ≤ 65535 ∧
      (NamesFit r large (r.array "constantLevels" (r.array "recursorName" 0)) →
        (plainSetting V vs).good (activated r large (r.array "constantLevels" (r.array "recursorName" 0)))) ∧
      (∀ z, Since r z → ∀ h ∈ Hs, ∃ ls us ns t count, h.2 = applied (.const h.1 ls) us ∧ FamilySite (Limited V vs) z Ps.length h.1 ls us ns t count) ∧
      ∀ z L, Since r z → Defines (plainSetting V vs) z → cost z ≤ 2 ^ 61 → Ps.length ≤ L →
        (∀ m, ReopenSpec T (Limited V vs) (u.scalar "stackTop") z Hs m) ∧
        ∀ h ∈ Hs, ∃ ls us ks number count, GroupSite T (Limited V vs) z Hs L h ls us ks number count := by
  subst eT
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  obtain ⟨gx, ax, dx, pl, o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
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
  have dz : ∀ {z}, Since r z → z.scalar "currentDeclaration" = s.scalar "currentDeclaration" := fun w =>
    ((w.scalars _ (by decide) (by decide)).trans (sr.scalars _ (by decide) (by decide))).trans ((bq.scalars _ (by decide) (by decide)).trans dx)
  have rr := Since.refl r
  have shape : ∀ h ∈ headsOf (p.array "groupNames") (us.map .param) Ps types, ∃ j : Nat, j < types ∧ h = ((name j : Int), applied (.const (name j) (us.map .param)) (locals 0 Ps)) := by
    intro h m
    obtain ⟨j, q⟩ := List.getElem?_of_mem m
    obtain ⟨lt, q⟩ := heads_get q
    rw [o.names j lt] at q
    exact ⟨j, lt, q⟩
  obtain ⟨i, hi, e1, _⟩ := gc.names 0 (by rw [headsOf_length]; exact pos)
  rw [headsOf_length] at hi
  have rn : r.array "recursorName" 0 = s.array "constructorList" (start + types + i) := by
    rw [sr.arrays _ (by decide), show q.array "recursorName" 0 = _ from e1, ax _ (by decide) (by decide)]
  obtain ⟨⟨ns, nm⟩, _⟩ := fv.typed (s.array "constructorList" (start + types + i))
  have nr : Names r (r.array "constantLevels" (r.array "recursorName" 0)) ns := by
    rw [rn, aq rr _ (by decide) (by decide)]
    exact nm.grow (gz rr)
  refine ⟨ns, nr, wide i ns hi nm, by rw [headsOf_length]; exact b.total, fun fit => Plain.activated ov.went.inv.good nr fit (wide i ns hi nm), fun z w h m => ?_, fun z2 L w dz2 cz le1 => ?_⟩
  · obtain ⟨j, lt, rfl⟩ := shape h m
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams j lt
    have kd := (b.family j lt).1
    have sk := stocked _ kd
    have pp := fr.parameters
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
    refine ⟨us.map .param, locals 0 Ps, us, t, (s.array "inductiveIndices" (name j)).toNat, rfl, ?_, ?_, ?_, ?_, ⟨?_, nd, ?_⟩, fun a m0 lk sp => ?_⟩
    · rw [aq w _ (by decide) (by decide), locals_length]; exact pp
    · rw [locals_length]; exact rd.few
    · rw [aq w _ (by decide) (by decide)]; simp only; omega
    · omega
    · rw [aq w _ (by decide) (by decide), ty j lt]; exact g.levels.grow (gz w)
    · rw [aq w _ (by decide) (by decide)]; exact (gz w).holds h
    · have s0 := stripped_shared sw lw mt sh lk sp
      refine ⟨s0.closed, fun N le => ?_⟩
      have := s0.limited sw
      rw [List.length_reverse] at this
      exact this.mono le
  · have lz : Lone z2 := fun d k => by
      rw [aq w _ (by decide) (by decide)] at k
      rw [aq w _ (by decide) (by decide), dz w, aq w _ (by decide) (by decide)]
      exact lone d k
    have kz : Stocked z2 := stocked.same fun a m => aq w a (by revert a; decide) (by revert a; decide)
    have hz : Heads z2 (headsOf (p.array "groupNames") (us.map .param) Ps types) := (gc.heads.since sr).since w
    have pb : z2.scalar "parameterBase" = u.scalar "stackTop" := by
      rw [w.scalars _ (by decide) (by decide), sr.scalars _ (by decide) (by decide), bq.scalars _ (by decide) (by decide), rd.beyond.scalars _ (by decide) (by simp),
        rd.before.scalars _ (by decide) (by decide), pr.base]
    refine ⟨fun m => reopen_lone K hf he lz dz2 hz pb cz, fun h m => ?_⟩
    obtain ⟨j, lt, rfl⟩ := shape h m
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams j lt
    have mk := b.makers j lt
    have kd := (b.family j lt).1
    have sk := stocked _ kd
    have pp := fr.parameters
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
    refine ⟨us.map .param, locals 0 Ps, starts j, number j, (s.array "inductiveIndices" (name j)).toNat, rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_, mk.low, mk.small⟩, fun i hi => ?_⟩
    · rw [aq w _ (by decide) (by decide), locals_length]; exact pp
    · rw [locals_length]; exact rd.few
    · rw [aq w _ (by decide) (by decide)]; simp only; omega
    · omega
    · rw [aq w _ (by decide) (by decide)]; exact mk.start
    · rw [aq w _ (by decide) (by decide)]; exact mk.total
    · obtain ⟨t', P', en, st', _, mt', sh'⟩ := cells j i lt hi
      have cl : z2.array "constructorList" (starts j + i) = x.array "constructorList" (starts j + i) := by
        rw [aq w _ (by decide) (by decide), ax _ (by decide) (by decide)]
      refine ⟨us, t', ?_, fun a m0 lk sp => ?_⟩
      · rw [cl]
        exact en.grow (bq.grow.trans (sr.grow.trans w.grow)) (by rw [aq w _ (by decide) (by decide), ax _ (by decide) (by decide)])
          (by rw [aq w _ (by decide) (by decide), ax _ (by decide) (by decide)])
      · have s0 := stripped_shared sw lw mt' sh' lk sp
        refine ⟨s0.closed, fun N le Fs m bi D md => ?_⟩
        have am := s0.amid sw (H := fun h => ∃ j : Nat, j < types ∧ h = applied (.const (p.array "groupNames" j) (us.map .param)) (locals 0 Ps)) (by
          rintro _ ⟨j, lt, rfl⟩
          rw [o.names j lt]
          exact o.heads j lt)
        rw [List.length_reverse] at am
        exact Amid.fitting kz (((am.mono (by omega)).binders sw bi).2 D md)
end Lanoda.Shell
