import Lanoda.Shell.Heading
/-! The condition `types` of `check_recursors`, for a group whose earlier families have no parameters: the context with the parameters, the motives, and the minor premises is
correct, and the type that the kernel builds for each recursor is a type in the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {s u : State}

/-- Facts from the loader about the declarations of the recursors: the kind, the universe parameters, and a type that has a meaning. -/
def RecursorsStated (s : State) (start : Int) (types : Nat) : Prop := ∀ i : Nat, i < types →
  s.array "constantKind" (s.array "constructorList" (start + types + i)) = 8 ∧
  ∃ rn rt x, Entry s "constantType" (s.array "constructorList" (start + types + i)) rn rt ∧ Closes rt ∧ Sees (fun _ => none) 0 rt x

theorem bears_of {Rs : List Term} {m h : Term} (sw : Sealed W) (lw : Lawful W us) (b : ∃ S G x y, Laid W us Rs S G ∧ Sees S 0 m x ∧ Sees S 0 h y ∧ Judge W us G (typed y x)) :
    Bears W us Rs m h := by
  obtain ⟨S, G, x, y, f, v, vh, k⟩ := b
  obtain ⟨l, q⟩ := k.regular sw lw (f.standing sw).2.1
  exact ⟨S, G, x, y, l, f, v, q, vh, k⟩

theorem Fielded.binders {R : Setting} {T : Typing R} {z L l0 t Hs Fs m Hs'} (h : Fielded T z L l0 t Hs Fs m Hs') : Binders L t Fs m := by
  induction h with
  | nil => exact .nil
  | snoc _ _ _ _ ih => exact ih.snoc

/-- The constructor `k` with the parameters has the type that the kernel read. Its result is the family `c`. -/
theorem maker_makes {R : Setting} {sw : Sealed W} {inj : Injective W vs} {uniq : Unique W vs} {cons : Conservative W vs} {me : Meant W vs R} (lw : Lawful W vs)
    {z z' : State} {k c : Nat} {ls lsc : List Level} {t Ps P a m0 A l0 fam a' m0' Fs' m' Hs Hs' G'} {n : Nat}
    (mt : Matches (typing sw inj uniq cons R me) t Ps P) (st : Sees (fun _ => none) 0 t A) (hA : ∃ i, Judge W vs [] (typed A (.sort i)))
    (hc : Judge W vs [] (typed (.const k ls) A)) (f : ∃ S G, Laid W vs Ps.reverse S G)
    (head : Shared W vs Ps.reverse (applied (.const c lsc) (locals 0 Ps)))
    (lk : Like a t) (sp : Strip a (locals 0 Ps).reverse m0) (lk' : Like a' t) (sp' : Strip a' (locals 0 Ps).reverse m0')
    (cn : Constructed (typing sw inj uniq cons R me) z Ps.length l0 k fam m0' Hs Fs' m' Hs' G')
    (hk : (Hs' ++ G')[fam]? = some ((c : Int), applied (.const c lsc) (locals 0 Ps)))
    (ic : z.array "inductiveIndices" c = n) (ic' : z'.array "inductiveIndices" c = n) :
    Makes W vs z' Ps.reverse c (applied (.const c lsc) (locals 0 Ps)) m0 (made k ls (locals 0 Ps) (locals 0 Ps).length) ∧
      Crowned W vs Ps.reverse n m0 (applied (.const c lsc) (locals 0 Ps)) := by
  obtain ⟨i, hA⟩ := hA
  obtain ⟨S, G, y, w, g, vy, vw, kw⟩ := matched_head mt st ⟨_, _, _, _, .nil, st, hA⟩ (.const _ _) hc f
  have shP : Shared W vs Ps.reverse P := by
    obtain ⟨_, q⟩ := kw.regular sw lw (g.standing sw).2.1
    exact ⟨S, G, w, _, g, vw, q⟩
  have sd := (g.standing sw).2.1
  have near : ∀ {b q}, Like b t → Strip b (locals 0 Ps).reverse q → Like q P := fun l s => stripped mt l s
  have sh0 := shP.like sw lw (near lk sp)
  have sh1 := shP.like sw lw (near lk' sp')
  have e0 : made k ls (locals 0 Ps) (locals 0 Ps).length = applied (.const k ls) (locals 0 Ps) := by simp [made]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e0]
    obtain ⟨j, kz⟩ := kw.regular sw lw sd
    obtain ⟨w', vw', al⟩ := (near lk sp).sees vw
    have eq := Judge.alikened sw lw kz sd rfl al
    exact ⟨S, G, w', y, j, g, vw', (eq.regular sw lw sd).2.1, vy, kw.conv eq⟩
  all_goals
    have bi : Binders Ps.length m0' Fs' m' := cn.fields.binders
    have back := Crowned.back (n := n) sw bi (by simp) sh1 head
    have top : Crowned W vs (Fs'.reverse ++ Ps.reverse) n m' (applied (.const c lsc) (locals 0 Ps)) := by
      obtain ⟨S1, G1, x1, T1, f1, v1, k1⟩ := back.1
      obtain ⟨c1, ls1, us1, ws, p, h, ins, hq, eq⟩ := cn.belongs
      rw [hk] at hq
      obtain rfl := Option.some.inj hq
      have wh := ins.whole
      subst wh
      have hw := head.wide sw (Xs := Fs'.reverse) ⟨_, _, f1⟩
      obtain ⟨_, _, y1, Y1, f2, vh, kh⟩ := hw
      obtain ⟨rfl, rfl⟩ := f1.unique f2
      obtain ⟨hx, es, rfl, sh, al⟩ := v1.applied
      obtain ⟨B, khx⟩ := apps_head k1
      have ca : Alike W vs p (applied (.const c lsc) (locals 0 Ps)) := eq.elim .inl fun q => q.2
      have s := (Alike.at sw cons ca _ _ (f1.standing sw) _ _ _ sh vh khx ⟨_, kh⟩).1
      have c1c : (c1 : Int) = c := by
        rcases eq with e | ⟨e, _⟩
        · rw [← ins.head] at e
          exact applied_name e
        · exact e.symm
      have iw := ins.indices
      rw [c1c, ic] at iw
      refine ⟨S1, G1, _, _, f1, v1, vh, .result s (by rw [← al.length, List.length_reverse]; omega) fun A B q => ?_⟩
      have no := cn.result
      rw [q] at v1
      generalize applied p ws = t at v1 no
      cases v1
      exact no _ _ rfl
    have c1 := back.2 top
    have c0 : Crowned W vs Ps.reverse n m0 (applied (.const c lsc) (locals 0 Ps)) := by
      have cP : Crowned W vs Ps.reverse n P _ := c1.near sw lw uniq sh1 shP fun S x y v w => by
        obtain ⟨x', v', al⟩ := (near lk' sp').sees w
        obtain rfl := v.unique v'
        exact .inl al
      exact cP.near sw lw uniq shP sh0 fun S x y v w => by
        obtain ⟨x', v', al⟩ := (near lk sp).sees v
        obtain rfl := w.unique v'
        exact .inr al
  · intro Xs lx Fs p ws bi' no ix
    have r := (Crowned.binders sw bi' rfl (sh0.wide sw lx) (c0.wide sw lx)).2
    exact r.result no (by omega)
  · exact c0

theorem Makes.wide (sw : Sealed W) {z Rs c h m0 g} (e : Makes W us z Rs c h m0 g) {Xs} (f : ∃ S G, Laid W us (Xs ++ Rs) S G) : Makes W us z (Xs ++ Rs) c h m0 g := by
  refine ⟨e.1.wide sw f, fun Ys ly => ?_⟩
  have := e.2 (Ys ++ Xs) (by simpa using ly)
  simpa using this

theorem Matches.strip {R : Setting} {T : Typing R} {t Ps P} (h : Matches T t Ps P) : Strip t (locals 0 Ps).reverse P := by
  induction h with
  | nil => exact .nil
  | snoc _ _ ih =>
    rw [locals_snoc, List.reverse_cons, Nat.zero_add]
    exact ih.snoc

/-- The motives and the constructors of the group have the correct types in the context of the recursors. -/
theorem group_driven {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (mst : ∀ j i, j < types → i < number j → V.constants (maker j i) = some ⟨us, form j i, none⟩) (rs : RecursorsStated s start types)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs)
    {T : Typing (plainSetting V vs)} (eT : T = typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r) :
    ∀ z1 z2 Ms l, l.Scoped vs → MotivesMade (plainSetting V vs) r z1 z2 (u.scalar "stackTop") Hs l Ps Ms →
      (∃ S G, Laid V vs (Ps ++ Ms).reverse S G) ∧ Ms.length = types ∧ Hs = headsOf (p.array "groupNames") (us.map .param) Ps types ∧
      (∀ (j : Nat) M, j < types → Ms[j]? = some M → ∀ t a m0, Holds s (s.array "constantType" (name j)) t → Like a (t.instLevels (assign us (us.map .param))) →
        Strip a (locals 0 Ps).reverse m0 →
        Ending V vs (Ps ++ Ms).reverse (s.array "inductiveIndices" (name j)).toNat m0 (applied (.const (name j) (us.map .param)) (locals 0 Ps)) ∧
        Drives V vs l (Ps ++ Ms).reverse (s.array "inductiveIndices" (name j)).toNat m0 (applied (.const (name j) (us.map .param)) (locals 0 Ps)) (.free (Ps.length + j) M)) ∧
      Driven V vs l z2 Hs Ps.length (Ps ++ Ms) ∧
      ∀ (fam i : Nat) c ls vs' ns t a m0, Hs[fam]? = some (c, applied (.const c ls) vs') → (i : Int) < z2.array "inductiveConstructorCount" c →
        Entry z2 "constantType" (z2.array "constructorList" (z2.array "inductiveConstructorStart" c + i)) ns t → Like a (t.instLevels (assign ns ls)) → Strip a vs'.reverse m0 →
        Makes V vs z2 (Ps ++ Ms).reverse c (applied (.const c ls) vs') m0 (made (z2.array "constructorList" (z2.array "inductiveConstructorStart" c + i)) ls vs' vs'.length) ∧
          ∃ n : Nat, z2.array "inductiveIndices" c = n ∧ Crowned V vs Ps.reverse n m0 (applied (.const c ls) vs') := by
  subst eT
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  obtain ⟨gx, ax, dx, pl, o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have hist := gc.fields.history
  have eh := hist.none o.lone o.own
  subst eh
  have bq := gc.beyond
  have br : Beyond [] [] q r := (beyond_rich q).trans ov.went.beyond
  have sr : Since q r := ⟨br.grow, fun a m => br.arrays a m (by simp), fun a m _ => br.scalars a m (by simp)⟩
  have aq : ∀ {z}, Since r z → ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → z.array a = s.array a := fun w a m n =>
    ((w.arrays a m).trans (sr.arrays a m)).trans ((bq.arrays a m (fun h => n (List.mem_cons_of_mem _ h))).trans (ax a m (fun h => n (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h <;> simp [h]))))
  have gz : ∀ {z}, Since r z → Grow s z := fun w => (gx.trans bq.grow).trans (sr.grow.trans w.grow)
  have own : ∀ {t : Term}, t.instLevels (assign us (us.map .param)) = t := own_levels _
  have heads := o.heads
  have base : ∀ {z}, Since r z → ∀ (j : Nat) ns t a m0, j < types → Entry z "constantType" (name j) ns t → Like a (t.instLevels (assign ns (us.map .param))) →
      Strip a (locals 0 Ps).reverse m0 → ∀ n : Nat, z.array "inductiveIndices" (name j) = n → Ending V vs Ps.reverse n m0 (applied (.const (name j) (us.map .param)) (locals 0 Ps)) := by
    intro z w j ns t a m0 lt en lk sp n ic
    obtain ⟨t0, P, h, st, mt, sh, fr⟩ := fams j lt
    obtain rfl := en.holds.unique (by rw [aq w _ (by decide) (by decide)]; exact (gz w).holds h)
    obtain rfl := (en.names.unique (by rw [aq w _ (by decide) (by decide), ty j lt]; exact g.levels.grow (gz w))).symm
    obtain ⟨i, hA⟩ := tv j lt
    have hc : Judge V vs [] (typed (.const (name j) (us.map .param)) (type j)) := by
      have := Judge.const (us := vs) (G := []) (cst j lt) (ls := us.map .param) (by simp) (by
        intro l m
        obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
        exact sub _ m')
      have si := st.instLevels (assign us (us.map .param))
      rw [own] at si
      rwa [si.unique st] at this
    refine family_ending lw fr mt st hA hc rd.framed (by rwa [own] at lk) sp ?_
    rw [pr.arrays _ (by decide), e.arrays _ (by decide)]
    rwa [aq w _ (by decide) (by decide)] at ic
  intro z1 z2 Ms l sc mm
  have w := mm.first.trans mm.second
  have baseM : ∀ c ls vs' ns t a m0, (c, applied (.const c ls) vs') ∈ headsOf (p.array "groupNames") (us.map .param) Ps types → Entry z1 "constantType" c ns t →
      Like a (t.instLevels (assign ns ls)) → Strip a vs'.reverse m0 → ∀ n : Nat, z1.array "inductiveIndices" c = n → Ending V vs Ps.reverse n m0 (applied (.const c ls) vs') := by
    intro c ls vs' ns t a m0 m en lk sp n ic
    obtain ⟨j, q⟩ := List.getElem?_of_mem m
    obtain ⟨lt, q⟩ := heads_get q
    rw [o.names j lt] at q
    obtain ⟨rfl, q2⟩ := Prod.mk.inj q
    obtain ⟨rfl, rfl⟩ := applied_const q2
    exact base mm.first j ns t a m0 lt en lk sp n ic
  have laidM := motives_laid sw inj (plain_meant V vs) sc rd.framed baseM mm.made
  have drive := motives_drive sw inj uniq (plain_meant V vs) sc rd.framed baseM mm.made
  have hl : (headsOf (p.array "groupNames") (us.map .param) Ps types).length = types := headsOf_length
  have all := mm.all
  rw [hl] at all
  have indexed : ∀ {z}, Since r z → ∀ j, j < types → z.array "inductiveIndices" (name j) = ((s.array "inductiveIndices" (name j)).toNat : Int) := fun w j lt => by
    have := stocked _ (b.family j lt).1
    rw [aq w _ (by decide) (by decide)]; omega
  have entered : ∀ {z}, Since r z → ∀ j, j < types → ∀ t, Holds s (s.array "constantType" (name j)) t → Entry z "constantType" (name j) us t := fun w j lt t h =>
    ⟨by rw [aq w _ (by decide) (by decide), ty j lt]; exact g.levels.grow (gz w), nd, by rw [aq w _ (by decide) (by decide)]; exact (gz w).holds h⟩
  have drivenAny : ∀ (j : Nat) M, j < types → Ms[j]? = some M → ∀ t a m0, Holds s (s.array "constantType" (name j)) t → Like a (t.instLevels (assign us (us.map .param))) →
      Strip a (locals 0 Ps).reverse m0 →
      Ending V vs (Ps ++ Ms).reverse (s.array "inductiveIndices" (name j)).toNat m0 (applied (.const (name j) (us.map .param)) (locals 0 Ps)) ∧
      Drives V vs l (Ps ++ Ms).reverse (s.array "inductiveIndices" (name j)).toNat m0 (applied (.const (name j) (us.map .param)) (locals 0 Ps)) (.free (Ps.length + j) M) := by
    intro j M lt qM t a m0 h lk sp
    refine ⟨?_, ?_⟩
    · have := base mm.first j us t a m0 lt (entered mm.first j lt t h) lk sp _ (indexed mm.first j lt)
      rw [List.reverse_append]
      exact this.wide sw (by simpa using laidM)
    · refine drive j M qM (name j) _ _ us t a m0 ?_ (entered mm.first j lt t h) lk sp _ (indexed mm.first j lt)
      rw [List.getElem?_eq_getElem (by rw [hl]; exact lt)]
      obtain ⟨_, q⟩ := heads_get (List.getElem?_eq_getElem (l := headsOf (p.array "groupNames") (us.map .param) Ps types) (i := j) (by rw [hl]; exact lt))
      rw [q, o.names j lt]
  have driven : Driven V vs l z2 (headsOf (p.array "groupNames") (us.map .param) Ps types) Ps.length (Ps ++ Ms) := by
    intro k h M q1 q2
    obtain ⟨lt, rfl⟩ := heads_get q1
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at q2
    obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams k lt
    obtain ⟨a, b⟩ := drivenAny k M lt q2 t t P h (by rw [own]; exact .refl _) mt.strip
    rw [o.names k lt]
    exact ⟨_, P, indexed w k lt, a, b⟩
  refine ⟨laidM, all, rfl, drivenAny, driven, fun fam i c ls vs' ns t a m0 q lt en lk sp => ?_⟩
  obtain ⟨hf, q⟩ := heads_get q
  rw [o.names fam hf] at q
  obtain ⟨rfl, q2⟩ := Prod.mk.inj q
  obtain ⟨rfl, rfl⟩ := applied_const q2
  have mk := b.makers fam hf
  have hi : i < number fam := by
    rw [aq w _ (by decide) (by decide), mk.total] at lt
    exact_mod_cast lt
  have cl : z2.array "constructorList" (z2.array "inductiveConstructorStart" (name fam) + i) = maker fam i := by
    rw [aq w _ (by decide) (by decide), aq w _ (by decide) (by decide), mk.start]
    exact (b.types fam i hf hi).1
  have cx : x.array "constructorList" (x.array "inductiveConstructorStart" (name fam) + i) = maker fam i := by
    rw [ax _ (by decide) (by decide), ax _ (by decide) (by decide), mk.start]
    exact (b.types fam i hf hi).1
  have cx' : x.array "constructorList" (starts fam + i) = maker fam i := by
    rw [ax _ (by decide) (by decide)]
    exact (b.types fam i hf hi).1
  obtain ⟨t', P', en', st', ⟨lt', ty'⟩, mt', sh'⟩ := cells fam i hf hi
  rw [cx'] at en'
  rw [cl] at en ⊢
  have gw : Grow x z2 := bq.grow.trans (sr.grow.trans w.grow)
  have en2 := en'.grow gw (by rw [aq w _ (by decide) (by decide), ax _ (by decide) (by decide)]) (by rw [aq w _ (by decide) (by decide), ax _ (by decide) (by decide)])
  obtain rfl := en.holds.unique en2.holds
  obtain rfl := (en.names.unique en2.names).symm
  have q0 : (headsOf (p.array "groupNames") (us.map .param) Ps types)[fam]? = some ((name fam : Int), applied (.const (name fam) (us.map .param)) (locals 0 Ps)) := by
    rw [List.getElem?_eq_getElem (by rw [hl]; exact hf)]
    obtain ⟨_, q⟩ := heads_get (List.getElem?_eq_getElem (l := headsOf (p.array "groupNames") (us.map .param) Ps types) (i := fam) (by rw [hl]; exact hf))
    rw [q, o.names fam hf]
  obtain ⟨ns1, t1, a1, m1, Fs1, m2, Hs1, G1, en1, lk1, sp1, cn⟩ := hist.all o.lone o.own fam i (name fam) (us.map .param) (locals 0 Ps) q0 (.inl ⟨by rw [hl]; exact hf, by rw [ax _ (by decide) (by decide), mk.total]; exact_mod_cast hi⟩)
  rw [cx] at en1 cn
  obtain rfl := en1.holds.unique en'.holds
  obtain rfl := (en1.names.unique en'.names).symm
  have hform : ∃ i', Judge V vs [] (typed (form fam i) (.sort i')) := by
    obtain ⟨y', A', v1, v2, tD⟩ := (ty' _ _ empty_standing ⟨_, st'⟩ fun q => absurd rfl q).has
    cases v2
    obtain rfl := v1.unique st'
    exact ⟨_, tD⟩
  have hc : Judge V vs [] (typed (.const (maker fam i) (us.map .param)) (form fam i)) := by
    have := Judge.const (us := vs) (G := []) (mst fam i hf hi) (ls := us.map .param) (by simp) (by
      intro l m
      obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
      exact sub _ m')
    have si := st'.instLevels (assign us (us.map .param))
    rw [own] at si
    rwa [si.unique st'] at this
  have made := maker_makes (z' := z2) (n := (s.array "inductiveIndices" (name fam)).toNat) lw mt' st' hform hc rd.framed (o.heads fam hf) (by rwa [own] at lk) sp (by rwa [own] at lk1) sp1 cn (by
    rw [cn.none o.lone (o.current fam hf) q0, List.append_nil, cn.fields.none o.lone, List.getElem?_eq_getElem (by rw [hl]; exact hf)]
    obtain ⟨_, q⟩ := heads_get (List.getElem?_eq_getElem (l := headsOf (p.array "groupNames") (us.map .param) Ps types) (i := fam) (by rw [hl]; exact hf))
    rw [q, o.names fam hf]) (by
      have := stocked _ (b.family fam hf).1
      rw [ax _ (by decide) (by decide)]; omega) (indexed w fam hf)
  have := made.1.wide sw (Xs := Ms.reverse) (by simpa using laidM)
  exact ⟨by simpa using this, _, indexed w fam hf, made.2⟩

/-- The condition `types` of `RecursorsReady`. -/
theorem group_types {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (mst : ∀ j i, j < types → i < number j → V.constants (maker j i) = some ⟨us, form j i, none⟩) (rs : RecursorsStated s start types)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs)
    {T : Typing (plainSetting V vs)} (eT : T = typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r) :
    ∀ z1 z2 Ms Ns l, l.Scoped vs → MotivesMade (plainSetting V vs) r z1 z2 (u.scalar "stackTop") Hs l Ps Ms →
      Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → (∃ S G, Laid V vs (Ps ++ Ms ++ Ns).reverse S G) ∧
        ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
          RecursorSite T (Limited V vs) z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt := by
  subst eT
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  obtain ⟨gx, ax, dx, pl, o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have hist := gc.fields.history
  have eh := hist.none o.lone o.own
  subst eh
  have bq := gc.beyond
  have br : Beyond [] [] q r := (beyond_rich q).trans ov.went.beyond
  have sr : Since q r := ⟨br.grow, fun a m => br.arrays a m (by simp), fun a m _ => br.scalars a m (by simp)⟩
  have aq : ∀ {z}, Since r z → ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → z.array a = s.array a := fun w a m n =>
    ((w.arrays a m).trans (sr.arrays a m)).trans ((bq.arrays a m (fun h => n (List.mem_cons_of_mem _ h))).trans (ax a m (fun h => n (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h <;> simp [h]))))
  have gz : ∀ {z}, Since r z → Grow s z := fun w => (gx.trans bq.grow).trans (sr.grow.trans w.grow)
  have own : ∀ {t : Term}, t.instLevels (assign us (us.map .param)) = t := own_levels _
  have heads := o.heads
  intro z1 z2 Ms Ns l sc mm mi
  have w := mm.first.trans mm.second
  obtain ⟨laidM, all, _, drivenAny, driven, makes⟩ := group_driven dv inj uniq cons fv g b nd ty cst tv mst rs lone stocked current e sub rfl pr rd gc ov z1 z2 Ms l sc mm
  have hl : (headsOf (p.array "groupNames") (us.map .param) Ps types).length = types := headsOf_length
  have indexed : ∀ {z}, Since r z → ∀ j, j < types → z.array "inductiveIndices" (name j) = ((s.array "inductiveIndices" (name j)).toNat : Int) := fun w j lt => by
    have := stocked _ (b.family j lt).1
    rw [aq w _ (by decide) (by decide)]; omega
  have entered : ∀ {z}, Since r z → ∀ j, j < types → ∀ t, Holds s (s.array "constantType" (name j)) t → Entry z "constantType" (name j) us t := fun w j lt t h =>
    ⟨by rw [aq w _ (by decide) (by decide), ty j lt]; exact g.levels.grow (gz w), nd, by rw [aq w _ (by decide) (by decide)]; exact (gz w).holds h⟩
  have room : Ps.length + (headsOf (p.array "groupNames") (us.map .param) Ps types).length ≤ (Ps ++ Ms).length := by rw [hl, List.length_append]; omega
  have laidN := minors_laid (me := plain_meant V vs) lw driven room laidM (fun a b c d e f g h i j k l m n => (makes a b c d e f g h i j k l m n).1) mi (fun h q => by
      have := (List.getElem?_eq_some_iff.1 q).1
      omega)
  refine ⟨laidN, fun j h qj => ?_⟩
  have drivenN := driven.wide sw room laidN
  obtain ⟨lt, rfl⟩ := heads_get qj
  have hM : Ms[j]? = some (Ms[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  generalize Ms[j]'(by omega) = M at hM
  obtain ⟨t, P, h, st, mt, sh, fr⟩ := fams j lt
  obtain ⟨i, hi, e1, _⟩ := gc.names j (by rw [hl]; exact lt)
  rw [hl] at hi
  have rn : z2.array "recursorName" j = s.array "constructorList" (start + types + i) := by
    rw [w.arrays _ (by decide), sr.arrays _ (by decide), e1, ax _ (by decide) (by decide)]
  obtain ⟨k8, rl, rt, xr, er, cr, sr'⟩ := rs i hi
  have sk := stocked _ (b.family j lt).1
  have pp := fr.parameters
  rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
  rw [o.names j lt, rn]
  refine ⟨us.map .param, locals 0 Ps, us, t, (s.array "inductiveIndices" (name j)).toNat, M, rl, rt, rfl, ⟨?_, ?_, indexed w j lt, by omega, entered w j lt t h, fun a m0 lk sp => ?_⟩,
    ?_, er.grow (gz w) (aq w _ (by decide) (by decide)) (aq w _ (by decide) (by decide)), by rw [aq w _ (by decide) (by decide)]; exact k8, cr,
    ⟨_, _, empty_standing, ⟨xr, sr'⟩, fun q => absurd rfl q⟩, fun a m0 Is m l' len lk sp ur tyr => ?_⟩
  · rw [aq w _ (by decide) (by decide), locals_length]; exact pp
  · rw [locals_length]; exact rd.few
  · have s0 := stripped_shared sw lw mt sh lk sp
    refine ⟨s0.closed, fun N le => ?_⟩
    have := s0.limited sw
    rw [List.length_reverse] at this
    exact this.mono (by simp at le; omega)
  · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
    exact hM
  · obtain ⟨en, dr⟩ := drivenAny j M lt hM t a m0 h lk sp
    have wd : ∃ S G, Laid V vs (Ns.reverse ++ (Ps ++ Ms).reverse) S G := by simpa using laidN
    have en' := en.wide sw wd
    have dr' := dr.wide sw wd
    rw [← List.reverse_append, ← len] at en' dr'
    obtain ⟨S, G, y1, i1, f1, v1, k1⟩ := recursor_typed sw inj (plain_meant V vs) en' dr' ur
    cases f1
    obtain ⟨y2, A2, v2, _, k2⟩ := (tyr _ _ empty_standing ⟨_, sr'⟩ fun q => absurd rfl q).has
    exact ⟨Nat.le_zero.1 v1.bound, _, _, empty_standing, ⟨_, _, v1, k1⟩, ⟨_, _, v2, k2⟩⟩

/-- The universe of the motives is permitted: it is `Prop` or a parameter of the recursor. -/
theorem elimination_scoped {large names : Int} {ns : List Nat} (fit : NamesFit s large names) (nm : Names s names ns) (wide : ∀ m ∈ ns, m ∈ vs) :
    (eliminationOf large ns).Scoped vs := by
  unfold eliminationOf
  by_cases h : large = 1
  · unfold NamesFit at fit
    rw [ite_eq_left h] at fit ⊢
    cases nm with
    | nil => exact absurd rfl fit.1
    | cons _ _ _ => exact wide _ (by simp)
  · rw [ite_eq_right h]; trivial
/-- `group_types` for the universe of the motives in `RecursorsReady`. -/
theorem group_types_ready {V : World} {vs : List Nat}
    (dv : Definitional V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) {c start types pcount number name type starts maker form}
    (fv : Drafted V s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form) (nd : us.Nodup)
    (ty : ∀ j : Nat, j < types → s.array "constantLevels" (name j) = s.array "constantLevels" c)
    (cst : ∀ j, j < types → V.constants (name j) = some ⟨us, type j, none⟩) (tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)))
    (mst : ∀ j i, j < types → i < number j → V.constants (maker j i) = some ⟨us, form j i, none⟩) (rs : RecursorsStated s start types)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j)) (e : Begun us s u) (sub : ∀ m ∈ us, m ∈ vs)
    {T : Typing (plainSetting V vs)} (eT : T = typing dv.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r)
    {large names : Int} {ns : List Nat} (nm : Names r names ns) (wide : ∀ m ∈ ns, m ∈ vs) :
    NamesFit r large names → ∀ z1 z2 Ms Ns, MotivesMade (plainSetting V vs) r z1 z2 (u.scalar "stackTop") Hs (eliminationOf large ns) Ps Ms →
      Minors T z2 Hs Ps.length (Ps ++ Ms) Hs.length 0 Ns → ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us ns t count M rn rt,
        RecursorSite T (Limited V vs) z2 (Ps ++ Ms ++ Ns) h (z2.array "recursorName" j) ls us ns t count (Ps.length + j) M rn rt :=
  fun fit z1 z2 Ms Ns mm mi => (group_types dv inj uniq cons fv g b nd ty cst tv mst rs lone stocked current e sub eT pr rd gc ov z1 z2 Ms Ns _
    (elimination_scoped fit nm wide) mm mi).2
end Lanoda.Shell
