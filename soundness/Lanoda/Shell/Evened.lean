import Lanoda.Shell.Permits
import Lanoda.Shell.Accepted
/-! Each rule of an accepted group is a correct rule of the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {R : Setting} {s : State}

/-- The minor premise `i` of the family `fam`, with the terms that the kernel used for it. `Ns0` has the minor premises before it. -/
structure Picked (T : Typing R) (z : State) (Hs : List (Int × Term)) (P : Nat) (Ts Ns0 : List Term) (fam i : Nat) (N : Term) (c : Int) (ls : List Level)
    (us : List Term) (ns : List Nat) (t a m0 : Term) (Fs Hy : List Term) (p : Term) (ws : List Term) (M : Term) : Prop where
  family : Hs[fam]? = some (c, applied (.const c ls) us)
  entry : Entry z "constantType" (z.array "constructorList" (z.array "inductiveConstructorStart" c + i)) ns t
  motive : Ts[P + fam]? = some M
  like : Like a (t.instLevels (assign ns ls))
  strip : Strip a us.reverse m0
  binders : Binders (Ts ++ Ns0).length m0 Fs (applied p ws)
  result : ∀ D b, applied p ws ≠ .pi D b
  premises : Premises T z Hs P (Ts ++ Ns0) Fs Fs.length Hy
  indices : z.array "inductiveIndices" c = ws.length
  shape : N = minorType (Ts ++ Ns0).length Fs Hy ws us (.free (P + fam) M) (z.array "constructorList" (z.array "inductiveConstructorStart" c + i)) ls

theorem Minors.pick {T : Typing R} {z Hs P Ts fam j Ns} {number : Nat → Nat} (h : Minors T z Hs P Ts fam j Ns)
    (n : ∀ (k : Nat) h, Hs[k]? = some h → z.array "inductiveConstructorCount" h.1 = number k) : ∀ b i, (b < fam ∧ i < number b) ∨ (b = fam ∧ i < j) →
      ∃ Ns0 Rest N c ls us ns t a m0 Fs Hy p ws M, Ns = Ns0 ++ N :: Rest ∧ Ns0.length = before number b + i ∧
        Picked T z Hs P Ts Ns0 b i N c ls us ns t a m0 Fs Hy p ws M := by
  induction h with
  | nil => intro b i q; omega
  | @next fam j Ns h _ q e ih =>
    intro b i o
    have := n _ _ q
    exact ih b i (by
      by_cases x : b = fam
      · subst x; exact .inr ⟨rfl, by omega⟩
      · exact .inl ⟨by omega, by omega⟩)
  | @snoc fam j Ns c ls us ns t a m0 Fs m Hy p ws M k hm q ek en qM lk sp bi no pr em ic ih =>
    intro b i o
    by_cases x : b = fam ∧ i = j
    · obtain ⟨rfl, rfl⟩ := x
      subst ek em
      exact ⟨Ns, [], _, c, ls, us, ns, t, a, m0, Fs, Hy, p, ws, M, rfl, hm.length n, q, en, qM, lk, sp, bi, no, pr, ic, rfl⟩
    · obtain ⟨Ns0, Rest, N, c', ls', us', ns', t', a', m', Fs', Hy', p', ws', M', e, l, g⟩ := ih b i (by omega)
      exact ⟨Ns0, Rest ++ [minorType (Ts ++ Ns).length Fs Hy ws us (.free (P + fam) M) k ls], N, c', ls', us', ns', t', a', m', Fs', Hy', p', ws', M', by rw [e]; simp, l, g⟩

/-- The number of binders at the start of a type. -/
def _root_.Lanoda.Shell.Term.pies : Term → Nat
  | .pi _ b => pies b + 1
  | _ => 0

theorem pies_fill {n : Nat} {D : Term} : ∀ (t : Term) (k), (t.fill [.free n D] k).pies = t.pies := by
  intro t
  induction t with
  | pi _ b _ ih => intro k; simp only [Term.fill, Term.pies, ih]
  | var i =>
    intro k
    simp only [Term.fill]
    split
    · rfl
    · rcases (by omega : i - k = 0 ∨ 0 < i - k) with h | h
      · simp [h, Term.pies]
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)]; rfl
  | _ => intro k; rfl

theorem Like.pies {a b} (h : Like a b) : a.pies = b.pies := by
  induction h with
  | pi _ _ _ y => simp only [Term.pies, y]
  | _ => rfl

theorem Binders.pies {L t Fs m} (h : Binders L t Fs m) : t.pies = Fs.length + m.pies := by
  induction h with
  | nil => simp
  | snoc _ ih => rw [pies_fill, ih]; simp only [Term.pies, List.length_append, List.length_singleton]; omega

theorem pies_zero : ∀ {m : Term}, (∀ D b, m ≠ .pi D b) → m.pies = 0
  | .pi D b, h => absurd rfl (h D b)
  | .var _, _ | .free _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ | .natural _ _ _, _ | .text _ _, _ => rfl

theorem tail_args : ∀ {m : Term}, (∀ D b, m ≠ .pi D b) → m.tail = m.args
  | .pi D b, h => absurd rfl (h D b)
  | .var _, _ | .free _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ | .natural _ _ _, _ | .text _ _, _ => rfl

/-- Two opened types of the same constructor have the same number of fields, and their results have the same number of arguments. -/
theorem binders_agree {P m0 m0' L L' Fs Fs' m m'} (l : Like m0 P) (l' : Like m0' P) (h : Binders L m0 Fs m) (h' : Binders L' m0' Fs' m')
    (no : ∀ D b, m ≠ .pi D b) (no' : ∀ D b, m' ≠ .pi D b) : Fs'.length = Fs.length ∧ m.args = m'.args := by
  have a := h.pies
  have a' := h'.pies
  rw [pies_zero no, l.pies] at a
  rw [pies_zero no', l'.pies] at a'
  refine ⟨by omega, ?_⟩
  rw [← tail_args no, ← tail_args no', h.tail, h'.tail, l.tail, l'.tail]

/-- When `same_rule` accepts two terms with a type, the terms are equal in the theory. -/
theorem agreed_same {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} {L a b}
    (h : Agreed (typing sw inj uniq cons R me) L a b) : ∀ {S G x y X Y}, Standing W us S G → (∀ n, L ≤ n → S n = none) → Sees S 0 a x → Judge W us G (typed x X) →
      Sees S 0 b y → Judge W us G (typed y Y) → Judge W us G (same x y X) := by
  induction h with
  | same =>
    intro S G x y X Y _ _ v k v' _
    obtain rfl := v.unique v'
    exact .refl k
  | app _ _ ihf iha =>
    intro S G x y X Y st no v k v' k'
    cases v with
    | app v1 v2 =>
      cases v' with
      | app w1 w2 =>
        obtain ⟨A, B, kf, ka, _⟩ := app_inv k
        obtain ⟨A', B', kf', ka', _⟩ := app_inv k'
        have s := Judge.sameApp (ihf st no v1 kf w1 kf') (iha st no v2 ka w2 ka')
        exact (uniq st.2.1 (.app kf ka) k).same s
  | @lam L D E b c q _ ih =>
    intro S G x y X Y st no v k v' k'
    have t := v.top st.1 no
    have t' := v'.top st.1 no
    simp only [Term.top] at t t'
    cases v with
    | lam v1 v2 =>
      cases v' with
      | lam w1 w2 =>
        obtain ⟨B1, l1, kD, kb, _⟩ := lam_inv k
        obtain ⟨B2, l2, kE, kc, _⟩ := lam_inv k'
        have e := (Alike.at sw cons q _ _ st _ _ _ v1 w1 kD ⟨_, kE⟩).1
        have inner := ih (st.push sw (by omega) v1 kD) (fun n h => by simp only [Scope.push]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (v2.open (D := D) (by omega) rfl) kb (w2.open (D := D) (by omega) rfl)
          (Judge.swaps sw kc (.swap .refl e))
        exact (uniq st.2.1 (.lam kD kb) k).same (.sameLam e inner)

/-- The numbers in the arrays of the kernel for the recursor `q` and its rule `i` are the lengths of the three lists of the rule. -/
structure Sized (s : State) (q i : Nat) (N n m : Nat) : Prop where
  shared : s.array "recursorParameters" q + s.array "recursorMotives" q + s.array "recursorMinors" q = N
  indices : s.array "recursorIndices" q = n
  fields : s.array "ruleFields" (s.array "recursorRuleStart" q + i) = m
  few : m ≤ 2 ^ 28

/-- The tables have the rule for the constructor `k` at the place `i` of the recursor `q`. The recursor has `count` rules. -/
structure Row (s : State) (q k : Nat) (i count : Nat) : Prop where
  count : s.array "recursorRuleCount" q = count
  maker : s.array "ruleConstructor" (s.array "recursorRuleStart" q + i) = k
  place : s.array "constructorIndex" k = i

/-- The right side of the rule is equal to a value of the form that the kernel builds. The kernel array `recursorIndices` has the numbers of indices. -/
def Rightly (V : World) (s : State) (r : Rule) (As Cs : List Expr) : Prop :=
  ∃ built, Recurses (fun q n => s.array "recursorIndices" q = (n : Int)) (r.params.map .param) As.length Cs.length (As ++ Cs) built ∧ Judge V r.params [] (same built r.right r.type)

/-- Each rule in the file of an accepted group is a correct rule of the theory. The value in the file is equal in the theory to the value that the kernel
builds. -/
theorem group_evenly {V : World} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form recursor params shape}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs)
    (sep : Separate V vs) (pre : Present V vs) (one : ∀ i j, i < types → j < types → name i = name j → i = j)
    (quiet : ∀ j, j < types → Inert V (name j) ∧ Unspoken V (name j))
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) (ev : params 0 = vs) (alike : ∀ i, i < types → params i = params 0)
    (rst : ∀ i, i < types → V.constants (recursor i) = some ⟨params 0, shape i, none⟩)
    (e : Begun us s u)
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d e'} {large : Int} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r)
    (rm : RecursorsMade T T r (u.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) vs number e')
    (la : large = 0 ∨ large = 1 ∧ Large T q Ps.length l0 Hs) :
    ∀ j i, j < types → i < number j → ∃ i0 Ts Fs ws cs P M val left value kind, i0 < types ∧
      Holds s (s.array "ruleValue" (s.array "recursorRuleStart" (recursor i0) + i)) val ∧
      Sees (fun _ => none) 0 (ruleHead Ts Fs ws (locals 0 Ps) (recursor i0) (maker j i) (vs.map .param) (us.map .param)) left ∧
      Sees (fun _ => none) 0 val value ∧ Evenly V ⟨vs, left, value, kind⟩ ∧
      (∃ built, Sees (fun _ => none) 0 (ruleValue Ts Fs cs P M) built ∧ Judge V vs [] (same built value kind)) ∧
      (r.array "recursorName" j = recursor i0 ∧ Row s (recursor i0) (maker j i) i (number j)) ∧
      ∃ np As Is Cs es, Grounded V vs (recursor i0) (maker j i) (name j) np (vs.map .param) (us.map .param) As Is Cs es left ∧ Sized s (recursor i0) i As.length Is.length Cs.length ∧
        Rightly V s ⟨vs, left, value, kind⟩ As Cs ∧ Passable V ⟨vs, left, value, kind⟩ (name j) np (us.map .param) As Cs es (types = 1 ∧ number j = 1) := by
  intro j i hj hi
  obtain ⟨len, pl⟩ := recursor_places gt inj uniq cons g b lone current rk e sub eT pr rd gc ov
  subst eT
  have gt' := gt
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt'
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  have sw := dv.founded.tight
  have lw := dv.founded.lawful vs
  obtain ⟨gx, ax, dx, pl', o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  obtain ⟨z1, z2, z3, Ms, Ns, singleton, fit, tm, _, done⟩ := rm.made
  have w2 := tm.motives.first.trans tm.motives.second
  have w3 := w2.trans tm.third
  have a2 := pl.arrays z2 w2
  have a3 := pl.arrays z3 w3
  have g2 := pl.grow z2 w2
  have g3 := pl.grow z3 w3
  have nr : Names r (r.array "constantLevels" (r.array "recursorName" 0)) vs := by
    have pos : 0 < types := by omega
    obtain ⟨i, hi, e1⟩ := pl.back 0 pos
    have rr := Since.refl r
    have e2 : r.array "recursorName" 0 = recursor i := e1 r rr
    obtain ⟨t, en, _⟩ := rk.entries i hi
    rw [e2, pl.arrays r rr _ (by decide) (by decide), ← ev, ← alike i hi]
    exact en.names.grow (pl.grow r rr)
  have sc := elimination_scoped (vs := vs) fit nr (fun _ h => h)
  obtain ⟨_, all, eh, drivenAny, _, makes⟩ := group_driven dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov z1 z2 Ms _ sc tm.motives
  obtain ⟨⟨S, G, laid⟩, _⟩ := group_types dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov z1 z2 Ms Ns _ sc tm.motives tm.minors
  subst eh
  have st := laid.standing sw
  have wide1 : ∃ S G, Laid V vs (Ns.reverse ++ (Ps ++ Ms).reverse) S G := ⟨S, G, by simpa using laid⟩
  have wide0 : ∃ S G, Laid V vs ((Ms ++ Ns).reverse ++ Ps.reverse) S G := ⟨S, G, by simpa using laid⟩
  have eTs : (Ms ++ Ns).reverse ++ Ps.reverse = (Ps ++ Ms ++ Ns).reverse := by simp
  have eTs1 : Ns.reverse ++ (Ps ++ Ms).reverse = (Ps ++ Ms ++ Ns).reverse := by simp
  have headAt : ∀ j, j < types → (headsOf (p.array "groupNames") (us.map .param) Ps types)[j]? = some ((name j : Int), applied (.const (name j) (us.map .param)) (locals 0 Ps)) := by
    intro j lt
    have q := List.getElem?_eq_getElem (l := headsOf (p.array "groupNames") (us.map .param) Ps types) (i := j) (by rw [headsOf_length]; exact lt)
    obtain ⟨_, q'⟩ := heads_get q
    rw [q, q', o.names j lt]
  have own : ∀ {ps : List Nat} {t : Term}, t.instLevels (assign ps (ps.map .param)) = t := fun {ps t} => own_levels t
  have facts : ∀ j, ∃ (yj fj rj : Expr) (M : Term), j < types → Ms[j]? = some M ∧ (applied (.const (name j) (us.map .param)) (locals 0 Ps)).top ≤ Ps.length ∧
      Resumes V vs (eliminationOf large vs) S G (s.array "inductiveIndices" (name j)).toNat (applied (.const (name j) (us.map .param)) (locals 0 Ps)) (.free (Ps.length + j) M)
        (applied (.const (z3.array "recursorName" j) (vs.map .param)) (locals 0 (Ps ++ Ms ++ Ns))) yj fj rj ∧
      ∃ i, i < types ∧ z3.array "recursorName" j = recursor i ∧ ∃ Y U, Judge V vs [] (typed (.const (recursor i) (vs.map .param)) (pis G.reverse U)) ∧
        Tracks (s.array "inductiveIndices" (name j)).toNat yj fj Y U := by
    intro j
    by_cases lt : j < types
    · obtain ⟨ls', us', ns, t, M, rn, rt, a, m0, Is, m, l', hd, good⟩ := tm.types j _ (by rw [len]; exact lt) (headAt j lt)
      obtain ⟨rfl, rfl⟩ := applied_const hd
      obtain ⟨tf, P, ht, stf, mt, sh, fr⟩ := fams j lt
      obtain rfl := good.source.holds.unique (by rw [a2 _ (by decide) (by decide)]; exact g2.holds ht)
      obtain rfl := (good.source.names.unique (by rw [a2 _ (by decide) (by decide), ty j lt]; exact g.levels.grow g2)).symm
      have hMs : Ms[j]? = some M := by
        have := good.motive
        rwa [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)] at this
      obtain ⟨en, dr⟩ := drivenAny j M lt hMs t a m0 ht good.like good.strip
      have ix : (s.array "inductiveIndices" (name j)).toNat = Is.length := by
        have := good.indices
        simp only at this
        rw [a2 _ (by decide) (by decide)] at this
        omega
      rw [ix] at en dr ⊢
      have en' := en.wide sw wide1
      have dr' := dr.wide sw wide1
      rw [eTs1] at en' dr'
      obtain ⟨i, hi, e1⟩ := pl.back j lt
      obtain ⟨t8, en8, _, st8⟩ := rk.entries i hi
      obtain rfl := good.entry.holds.unique (by rw [e1 z2 w2, a2 _ (by decide) (by decide)]; exact g2.holds en8.holds)
      obtain ⟨y2, A2, v2, vs2, k2⟩ := (good.sort _ _ empty_standing ⟨_, st8⟩ fun q => absurd rfl q).has
      cases vs2
      obtain rfl := v2.unique st8
      have kq : Judge V vs [] (typed (.const (recursor i) (vs.map .param)) (shape i)) := by
        have := Judge.const (us := vs) (G := []) (rst i hi) (ls := vs.map .param) (by rw [ev]; simp) (by
          intro l m
          obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
          exact m')
        have si := st8.instLevels (assign vs (vs.map .param))
        rw [own] at si
        rw [ev] at this
        rwa [si.unique st8] at this
      obtain ⟨S1, G1, yj, fj, laid1, rs, closed⟩ := resumes sw inj cons (plain_meant V vs) en' dr' good.binders (good.agrees.elim .inl id) st8 k2 kq
      obtain ⟨rfl, rfl⟩ := laid.unique laid1
      rw [e1 z3 w3]
      refine ⟨yj, fj, _, M, fun _ => ⟨hMs, ?_, rs, i, hi, rfl, closed⟩⟩
      have := (o.heads j lt).limited sw
      have := this.top
      rwa [List.length_reverse] at this
    · exact ⟨.bvar 0, .bvar 0, .bvar 0, .var 0, fun h => absurd h lt⟩
  obtain ⟨yf, facts⟩ := Classical.axiomOfChoice facts
  obtain ⟨ff, facts⟩ := Classical.axiomOfChoice facts
  obtain ⟨rf, facts⟩ := Classical.axiomOfChoice facts
  obtain ⟨Mf, facts⟩ := Classical.axiomOfChoice facts
  have total : ∀ (k : Nat) h, (headsOf (p.array "groupNames") (us.map .param) Ps types)[k]? = some h → z2.array "inductiveConstructorCount" h.1 = number k := by
    intro k h q
    obtain ⟨lk, rfl⟩ := heads_get q
    simp only
    rw [o.names k lk, a2 _ (by decide) (by decide)]
    exact (b.makers k lk).total
  have cur : ∀ {z}, Since r z → Current z = Current s := fun {z} w => by
    funext c
    simp only [Current]
    rw [pl.arrays z w _ (by decide) (by decide), pl.now z w]
  have household : Household V vs (Current z3) types Ps.length name yf := by
    refine ⟨fun k lt => ?_, one, fun k lt => by rw [cur w3]; exact current k lt, fun k lt => (b.family k lt).2.2.2.1, fun k lt => (quiet k lt).1, fun k lt => (quiet k lt).2⟩
    obtain ⟨_, _, ⟨_, _, _, _, vh, _⟩, _⟩ := facts k lt
    obtain ⟨n, es, q, e, l, _⟩ := Sees.of_applied vh
    obtain rfl : name k = n := by exact_mod_cast q
    exact ⟨_, es, e, by rw [l, locals_length]⟩
  obtain ⟨Ns0, Rest, N, c', ls', us', ns, t, a, m0', Fs', Hy, p', ws', M0, rfl, lN, pk⟩ := tm.minors.pick total j i (.inl ⟨by rw [len]; exact hj, hi⟩)
  obtain ⟨rfl, hd⟩ := Prod.mk.inj (Option.some.inj ((headAt j hj).symm.trans pk.family))
  obtain ⟨rfl, rfl⟩ := applied_const hd
  obtain ⟨ls3, us3, rs, ks, hd, hrs, mk3, rules⟩ := done j _ (by rw [len]; exact hj) (headAt j hj)
  obtain ⟨rfl, rfl⟩ := applied_const hd
  obtain ⟨ns3, t3, val, M3, a3', m0, Fs, m, cs, rg⟩ := rules i hi
  have mk := b.makers j hj
  obtain ⟨cm, tf, htf, _, _⟩ := b.types j i hj hi
  have ks3 : ks = starts j := by rw [← mk3.start, a3 _ (by decide) (by decide)]; exact mk.start
  have c2 : z2.array "constructorList" (z2.array "inductiveConstructorStart" (name j) + i) = maker j i := by
    rw [a2 _ (by decide) (by decide), a2 _ (by decide) (by decide), mk.start]; exact cm
  have c3 : z3.array "constructorList" (ks + i) = maker j i := by rw [ks3, a3 _ (by decide) (by decide)]; exact cm
  obtain ⟨t1, P1, en1, st1, sty1, mt1, sh1⟩ := cells j i hj hi
  have cx : x.array "constructorList" (starts j + i) = maker j i := by rw [ax _ (by decide) (by decide)]; exact cm
  rw [cx] at en1
  obtain rfl := en1.holds.unique (by rw [ax _ (by decide) (by decide)]; exact gx.holds htf)
  have br : Beyond [] [] q r := (beyond_rich q).trans ov.went.beyond
  have gq : Grow x r := gc.beyond.grow.trans br.grow
  have entries : ∀ {z}, Since r z → Entry z "constantType" (maker j i) us t1 := fun {z} w =>
    en1.grow (gq.trans w.grow) (by rw [pl.arrays z w _ (by decide) (by decide), ax _ (by decide) (by decide)])
      (by rw [pl.arrays z w _ (by decide) (by decide), ax _ (by decide) (by decide)])
  have enp := pk.entry
  rw [c2] at enp
  obtain rfl := enp.holds.unique (entries w2).holds
  obtain rfl := (enp.names.unique (entries w2).names).symm
  have enr := rg.entry
  rw [c3] at enr
  obtain rfl := enr.holds.unique (entries w3).holds
  obtain rfl := (enr.names.unique (entries w3).names).symm
  have near := stripped mt1 (by have := rg.like; rwa [own] at this) rg.strip
  have near' := stripped mt1 (by have := pk.like; rwa [own] at this) pk.strip
  obtain ⟨S', G', w0, B0, f', vw, kw⟩ := sh1.wide sw wide0
  rw [eTs] at f'
  obtain ⟨rfl, rfl⟩ := laid.unique f'
  obtain ⟨x0, v0, a0⟩ := near.sees vw
  obtain ⟨x0', v0', a0'⟩ := near'.sees vw
  have low : m0'.top ≤ Ps.length := by
    have := ((stripped_shared sw lw mt1 sh1 pk.like pk.strip).limited sw).top
    rwa [List.length_reverse] at this
  obtain ⟨lf, ag⟩ := binders_agree near near' rg.binders pk.binders rg.result pk.result
  rw [args_applied] at ag
  obtain ⟨pm, wm, rfl, lm⟩ := applied_args (t := m) (n := ws'.length) (by omega)
  obtain ⟨mkr, nx, inx, crown⟩ := makes j i (name j) _ _ _ _ a3' m0 (headAt j hj) (by
    have := total j _ (headAt j hj)
    simp only at this
    rw [this]; exact_mod_cast hi) (by rw [c2]; exact entries w2) rg.like rg.strip
  rw [c2] at mkr
  have lg : (made (maker j i) (us.map .param) (locals 0 Ps) (locals 0 Ps).length).top ≤ (Ps ++ Ms).length := by
    obtain ⟨_, _, _, _, _, f, _, _, vg, _⟩ := mkr.1
    have := vg.top (f.standing sw).1 f.none
    rwa [List.length_reverse] at this
  have mkw := mkr.wide sw wide1
  rw [eTs1] at mkw
  obtain ⟨⟨_, _, xa, g0, _, f2, va, _, vg, kg⟩, heads⟩ := mkw
  obtain ⟨rfl, rfl⟩ := laid.unique f2
  obtain rfl := va.unique v0
  have t0 : (Ps ++ Ms ++ Ns0).length = (Ps ++ Ms).length + Ns0.length := List.length_append
  have t1 : (Ps ++ Ms).length = Ps.length + Ms.length := List.length_append
  have minor : (Ps ++ Ms ++ (Ns0 ++ N :: Rest))[(Ps ++ Ms).length + before number j + i]? = some N := by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show (Ps ++ Ms).length + before number j + i - (Ps ++ Ms).length - Ns0.length = 0 by omega]
    rfl
  have hM3 := rg.minor
  rw [minor] at hM3
  obtain rfl := Option.some.inj hM3
  have hIx : z3.array "inductiveIndices" = z2.array "inductiveIndices" := by rw [a3 _ (by decide) (by decide), a2 _ (by decide) (by decide)]
  have ic := pk.indices
  obtain ⟨_, _, _, i0, hi0, e3, closed⟩ := facts j hj
  have e1 : ∀ z, Since r z → z.array "recursorName" j = recursor i0 := fun z w => by
    obtain ⟨i1, _, e⟩ := pl.back j hj
    rw [e z w, ← e z3 w3, e3]
  have sh := pk.shape
  rw [c2] at sh
  obtain ⟨left, value, kind, sl, sv, even, ground⟩ := rule_evenly sep pre (sw := sw) (inj := inj) (uniq := uniq) (cons := cons) (me := plain_meant V vs) lw (z := z3) (z' := z2)
    ((cur w2).trans (cur w3).symm) hIx.symm household (Rest := N :: Rest) (T0 := Ps ++ Ms ++ Ns0) (P0 := Ps.length) (fam := j) headsOf_length (by simp) laid
    (fun k h qh => by
      obtain ⟨lk, rfl⟩ := heads_get qh
      obtain ⟨hMk, tp, rs, _⟩ := facts k lk
      rw [o.names k lk]
      have sk := stocked _ (b.family k lk).1
      refine ⟨_, Mf k, ?_, ?_, by simp only; omega, rs⟩
      · simp only
        rw [a3 _ (by decide) (by decide)]; omega
      · have := (List.getElem?_eq_some_iff.1 hMk).1
        rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
        exact hMk)
    v0 v0' (by omega) a0 a0' ⟨_, kw⟩ rg.binders pk.binders lf pk.premises rg.calls minor sh (headAt j hj)
    (by rw [List.getElem?_append_left (by rw [t1, all]; omega)]; exact pk.motive) (by simp only; rw [hIx, ic, lm]) (by simp only; rw [hIx, ic]) vg (by omega) kg
    (fun {As S1 G1 hx B} bd vh kh => by
      have l2 : (Ps ++ Ms ++ (Ns0 ++ N :: Rest)).reverse.length = (Ps ++ Ms ++ (Ns0 ++ N :: Rest)).length := List.length_reverse
      have f3 := Lays.laid laid (by rw [l2]; exact bd)
      obtain ⟨yy, A, vy, eq⟩ := heads [] ⟨S, G, laid⟩ Fs pm wm (by rw [List.nil_append, l2]; exact rg.binders) rg.result (by rw [ic, lm]) S1 G1 hx B f3 vh kh
      obtain ⟨_, tp, ⟨_, _, _, _, vj, _⟩, _⟩ := facts j hj
      have tj := vj.top st.1 (by have := laid.none; rwa [l2] at this)
      obtain rfl := vy.unique (bd.keeps vj tj)
      exact ⟨A, eq⟩)
  have sizes : s.array "recursorParameters" (recursor i0) + s.array "recursorMotives" (recursor i0) + s.array "recursorMinors" (recursor i0) = (Ps ++ Ms ++ (Ns0 ++ N :: Rest)).length ∧
      s.array "recursorIndices" (recursor i0) = s.array "inductiveIndices" (name j) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := tm.types j _ (by rw [len]; exact hj) (headAt j hj)
    have k1 := good.counts.parameters
    have k2 := good.counts.motives
    have k3 := good.counts.minors
    have k4 := good.counts.indices
    simp only at k4
    rw [e1 z2 w2, a2 _ (by decide) (by decide)] at k1 k2 k3
    rw [e1 z2 w2, a2 _ (by decide) (by decide), a2 _ (by decide) (by decide)] at k4
    have sq : Since q r := ⟨br.grow, fun a m => br.arrays a m (by simp), fun a m _ => br.scalars a m (by simp)⟩
    have fc : z2.scalar "familyCount" = types := by
      rw [w2.scalars _ (by decide) (by decide), sq.scalars _ (by decide) (by decide), gc.heads.count, headsOf_length]
    have pc : z2.scalar "parameterCount" = Ps.length := by
      rw [w2.scalars _ (by decide) (by decide), sq.scalars _ (by decide) (by decide), gc.beyond.scalars _ (by decide) (by decide),
        rd.beyond.scalars _ (by decide) (by simp), rd.before.scalars _ (by decide) (by decide), pr.count, e.arrays _ (by decide), e.arrays _ (by decide), pl']
      exact g.parameters
    refine ⟨?_, k4⟩
    rw [k1, k2, k3, fc, pc]
    simp only [List.length_append] at all ⊢
    omega
  have counted : ∀ {k q n : Nat}, k < types → z3.array "recursorName" k = q → Indexed z3 (headsOf (p.array "groupNames") (us.map .param) Ps types) k n →
      s.array "recursorIndices" q = (n : Int) := by
    intro k q' n lk eq ⟨h, qh, ix⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := tm.types k _ (by rw [len]; exact lk) (headAt k lk)
    obtain rfl := Option.some.inj (qh.symm.trans (headAt k lk))
    have k4 := good.counts.indices
    simp only at k4 ix
    obtain ⟨i1, _, e⟩ := pl.back k lk
    rw [e z2 w2, ← e z3 w3, eq, a2 _ (by decide) (by decide), a2 _ (by decide) (by decide)] at k4
    rw [a3 _ (by decide) (by decide)] at ix
    exact k4.trans ix
  have rules : s.array "recursorRuleCount" (recursor i0) = number j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := tm.types j _ (by rw [len]; exact hj) (headAt j hj)
    have := good.counts.rules
    simp only at this
    rw [e1 z2 w2, a2 _ (by decide) (by decide), a2 _ (by decide) (by decide)] at this
    exact this.trans mk.total
  obtain ⟨val', xv, hv, _, vv, _⟩ := rv.value i0 i hi0 (by rw [rules]; omega)
  rw [e1 z3 w3, a3 _ (by decide) (by decide)] at hrs
  have hval := rg.value
  rw [← hrs, a3 _ (by decide) (by decide)] at hval
  have hmaker := rg.maker
  rw [← hrs, a3 _ (by decide) (by decide), c3] at hmaker
  have hplace : s.array "constructorIndex" (maker j i) = i := by
    obtain ⟨t9, P9, h9⟩ := rd.headers j hj i hi
    have ay : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName"] → y.array a = s.array a := fun a m q =>
      (rd.beyond.arrays a m (by simp)).symm.trans (ax a m q)
    have own9 : y.array "groupNames" j = name j := by
      rw [rd.before.arrays _ (by decide) (by decide)]
      exact o.names j hj
    have h8 := h9.place
    rw [own9, ay _ (by decide) (by decide), ay _ (by decide) (by decide), ay _ (by decide) (by decide), mk.start, cm] at h8
    exact h8
  have hcount := rg.count
  rw [← hrs, a3 _ (by decide) (by decide)] at hcount
  obtain rfl := hval.unique (g3.holds hv)
  rw [e1 z3 w3] at sl
  have eq : Judge V vs [] (same value xv kind) := by
    rcases rg.agrees with h | ⟨⟨_, _, kv, _⟩, h⟩
    · rw [h] at sv
      obtain rfl := sv.unique vv
      exact .refl even.right
    · obtain ⟨y2, A2, v2, _, k2⟩ := (kv _ _ empty_standing ⟨_, vv⟩ fun q => absurd rfl q).has
      obtain rfl := v2.unique vv
      exact agreed_same h empty_standing (fun _ _ => rfl) sv even.right v2 k2
  obtain ⟨_, _, _, sa, _, sc'⟩ := even.seen
  obtain ⟨As, Is, Cs, es, grounded, z1', z2', z3', written, S5, B5, laid5, sees5, typed5, sort5⟩ := ground (Ps := Ps) (Xs := (Ms ++ (Ns0 ++ N :: Rest)).reverse) (e1 z3 w3) rfl rfl (by simp) (quiet j hj).1 rg.result
    (by
      have : ws'.length = (s.array "inductiveIndices" (name j)).toNat := by
        rw [a2 _ (by decide) (by decide)] at ic
        omega
      rw [lm, this]; exact closed)
    (fun Cs x vx no => by
      have hform : ∃ i', Judge V vs [] (typed (form j i) (.sort i')) := by
        obtain ⟨_, ty'⟩ := id sty1
        obtain ⟨y', A', v1, v2, tD⟩ := (ty' _ _ empty_standing ⟨_, st1⟩ fun q => absurd rfl q).has
        cases v2
        obtain rfl := v1.unique st1
        exact ⟨_, tD⟩
      obtain ⟨_, hA⟩ := hform
      have hc : Judge V vs [] (typed (.const (maker j i) (us.map .param)) (form j i)) := by
        have := Judge.const (us := vs) (G := []) (mst j i hj hi) (ls := us.map .param) (by simp) (by
          intro l m
          obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
          exact sub _ m')
        have si := st1.instLevels (assign us (us.map .param))
        rw [own] at si
        rwa [si.unique st1] at this
      exact maker_general lw mt1 st1 hA hc near crown (Xs := (Ms ++ (Ns0 ++ N :: Rest)).reverse) (by simpa using laid) vx no)
  have pass : Passable V ⟨vs, left, xv, kind⟩ (name j) Ps.length (us.map .param) As Cs es (types = 1 ∧ number j = 1) := by
    rcases la with rfl | ⟨_, la⟩
    · exact .inl ⟨B5, _, by simp [eliminationOf, Level.Equiv], typed5, sort5⟩
    have sq : Since q r := ⟨br.grow, fun a m => br.arrays a m (by simp), fun a m _ => br.scalars a m (by simp)⟩
    have aq : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → q.array a = s.array a := fun a m n =>
      (sq.arrays a m).symm.trans (pl.arrays r (.refl r) a m n)
    have lw' : wm.length = (s.array "inductiveIndices" (name j)).toNat := by
      rw [a2 _ (by decide) (by decide)] at ic
      omega
    have sd5 := (laid5.standing sw).2.1
    have wide5 : ∃ S G, Laid V vs ((Ms ++ (Ns0 ++ N :: Rest) ++ Fs).reverse ++ Ps.reverse) S G := ⟨_, _, by simpa using laid5⟩
    have wide6 : ∃ S G, Laid V vs (((Ns0 ++ N :: Rest) ++ Fs).reverse ++ (Ps ++ Ms).reverse) S G := ⟨_, _, by simpa using laid5⟩
    have e5 : (Ms ++ (Ns0 ++ N :: Rest) ++ Fs).reverse ++ Ps.reverse = (Ps ++ Ms ++ (Ns0 ++ N :: Rest) ++ Fs).reverse := by simp
    have e6 : ((Ns0 ++ N :: Rest) ++ Fs).reverse ++ (Ps ++ Ms).reverse = (Ps ++ Ms ++ (Ns0 ++ N :: Rest) ++ Fs).reverse := by simp
    cases la with
    | relevant pos =>
      obtain ⟨ls9, us9, ns9, t9, M9, rn9, rt9, a9, m9, Is9, mm9, l9, hd9, good⟩ := tm.types j _ (by rw [len]; exact hj) (headAt j hj)
      obtain ⟨rfl, rfl⟩ := applied_const hd9
      obtain ⟨tf9, P9, ht9, stf9, _, _, fr9⟩ := fams j hj
      obtain rfl := good.source.holds.unique (by rw [a2 _ (by decide) (by decide)]; exact g2.holds ht9)
      obtain rfl := (good.source.names.unique (by rw [a2 _ (by decide) (by decide), ty j hj]; exact g.levels.grow g2)).symm
      have hMs : Ms[j]? = some M9 := by
        have := good.motive
        rwa [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)] at this
      obtain ⟨en, _⟩ := drivenAny j M9 hj hMs t9 a9 m9 ht9 good.like good.strip
      obtain ⟨P', Is', m', l', sh', un, rm', ix, eqv⟩ := fr9.shape
      have mt' : Matches (typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)) t9 Ps P' := sh'.elim (Opens.matches fun x => (Or.inl rfl : Alike V vs x x)) id
      obtain ⟨_, k9⟩ := tv j hj
      obtain ⟨S9, G9, z9, Z9, f9, v9, _, uw⟩ := matched mt' stf9 ⟨_, _, _, _, .nil, stf9, k9⟩ rd.framed
      obtain ⟨m0', k10⟩ := uw.sorted sw ⟨_, k9⟩
      obtain ⟨As9, la9, t10⟩ := un.sorting sw (plain_meant V vs) (f9.standing sw) (by have := f9.none; rwa [List.length_reverse] at this) v9 k10 rm'
      have so : Sorting V vs Ps.reverse Is'.length l' P' := ⟨S9, G9, z9, As9, m0', f9, v9, k10, la9, t10⟩
      have so := so.wide sw wide5
      have en := en.wide sw wide6
      rw [e5] at so
      rw [e6] at en
      obtain ⟨S1, G1, x1, As1, i1, f1, v1, k1, la1, t1⟩ := so
      obtain ⟨S2, G2, x2, y2, l2, f2, v2, k2, vh2, kh2, _⟩ := en
      obtain ⟨rfl, rfl⟩ := laid5.unique f1
      obtain ⟨rfl, rfl⟩ := laid5.unique f2
      have near9 := stripped mt' (by have := good.like; rwa [own] at this) good.strip
      obtain ⟨x3, v3, al3⟩ := near9.sees v1
      obtain rfl := v3.unique v2
      have same9 := (alikened_same sw lw sd5 k1 al3).1
      have kh := t1.typed ((Types.step (.refl _) same9.symm).typed kh2)
      have laid6 := laid5
      rw [← e5] at laid6
      obtain rfl := vh2.unique (laid6.first sw (name j) (us.map .param))
      obtain ⟨_, km⟩ := grounded.major.regular sw lw empty_standing.2.1
      obtain ⟨_, km⟩ := pis_inside km
      rw [apps_append, List.append_nil] at km
      have l5 := sees5.length
      have pr9 : s.array "inductiveIndices" (name j) = Is'.length := by
        rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at ix
        exact ix
      have := sorting_spine inj uniq sd5 (es := es) (by rw [← l5, List.length_reverse, lw', la1, pr9]; simp) kh (by simpa [Nat.add_comm] using km)
      refine .inr (.inl ⟨l', fun v z => pos v ((eqv v).trans z), ?_⟩)
      rw [apps_append]
      simpa [Nat.add_comm] using this
    | empty eh zero =>
      exfalso
      have h0 := headAt j hj
      rw [eh] at h0
      obtain rfl : j = 0 := by
        have := (List.getElem?_eq_some_iff.1 h0).1
        simpa using this
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h0)
      rw [aq _ (by decide) (by decide), mk.total] at zero
      omega
    | single eh one' en9 li9 st9 bi9 no9 ix9 seen =>
      have h0 := headAt j hj
      have t1' := congrArg List.length eh
      rw [headsOf_length] at t1'
      simp only [List.length_singleton] at t1'
      rw [eh] at h0
      obtain rfl : j = 0 := by omega
      obtain ⟨rfl, h1⟩ := Prod.mk.inj (Option.some.inj h0)
      obtain ⟨rfl, rfl⟩ := applied_const h1
      rw [aq _ (by decide) (by decide), mk.total] at one'
      have n1 : number 0 = 1 := by exact_mod_cast one'
      obtain rfl : i = 0 := by omega
      have cq : q.array "constructorList" (q.array "inductiveConstructorStart" (name 0)) = maker 0 0 := by
        rw [aq _ (by decide) (by decide), aq _ (by decide) (by decide), mk.start]
        simpa using cm
      rw [cq] at en9
      have en9 := en9.grow sq.grow (sq.arrays _ (by decide)) (sq.arrays _ (by decide))
      obtain rfl := en9.holds.unique (entries (.refl r)).holds
      obtain rfl := (en9.names.unique (entries (.refl r)).names).symm
      have near9 := stripped mt1 (by rwa [own] at li9) st9
      obtain ⟨x9, v9, a9⟩ := near9.sees vw
      have low9 := ((stripped_shared sw lw mt1 sh1 li9 st9).limited sw).top
      rw [List.length_reverse] at low9
      obtain ⟨len9, _⟩ := binders_agree near near9 rg.binders bi9 rg.result no9
      have nos : ∀ n, (Ps ++ Ms ++ (Ns0 ++ N :: Rest)).length ≤ n → S n = none := by have := laid.none; rwa [List.length_reverse] at this
      obtain ⟨As9, S9, G9, bd9, found⟩ := fields_seen (inj := inj) (uniq := uniq) (cons := cons) (me := plain_meant V vs) lw st nos v0 v9 low9 a0 a9 ⟨_, kw⟩ rg.binders bi9 len9
        (by rw [aq _ (by decide) (by decide)] at ix9; omega) seen
      have f9 := Lays.laid laid (by rw [List.length_reverse]; exact bd9)
      rw [← List.reverse_append] at f9
      obtain ⟨rfl, rfl⟩ := laid5.unique f9
      exact .inr (.inr ⟨⟨t1', n1⟩, fun i hi => found es sees5 i (by rw [← z3']; exact hi)⟩)
  exact ⟨i0, _, Fs, wm, cs, _, _, _, left, xv, kind, hi0, hv, sl, vv,
    ⟨even.left, (eq.regular sw lw empty_standing.2.1).2.1, even.sort, ⟨_, _, _, sa, vv, sc'⟩⟩, ⟨value, sv, eq⟩, ⟨e1 r (.refl r), rules, hmaker, hplace⟩, _, As, Is, Cs, es, grounded, ⟨by rw [sizes.1, z1'], by rw [sizes.2, z2', lm]; rw [a2 _ (by decide) (by decide)] at ic; exact ic, by rw [hcount, z3'], by have := rg.few; omega⟩,
    ⟨value, let ⟨m, calls, h1, h2⟩ := written; ⟨m, calls, h1, fun e m => let ⟨q, n, i, Bs, ds, ⟨k, lk, eq, ix⟩, rest⟩ := h2 e m; ⟨q, n, i, Bs, ds, counted lk eq ix, rest⟩⟩, eq⟩, pass⟩

/-- Each recursor of the group belongs to one family of the group. It has as many rules as the family has constructors. -/
theorem group_rows {V : World} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form recursor params shape}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs)
    (sep : Separate V vs) (pre : Present V vs) (one : ∀ i j, i < types → j < types → name i = name j → i = j)
    (quiet : ∀ j, j < types → Inert V (name j) ∧ Unspoken V (name j))
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) (ev : params 0 = vs) (alike : ∀ i, i < types → params i = params 0)
    (rst : ∀ i, i < types → V.constants (recursor i) = some ⟨params 0, shape i, none⟩)
    (e : Begun us s u)
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d e'} {large : Int} (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r)
    (rm : RecursorsMade T T r (u.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) vs number e') :
    ∀ i0, i0 < types → ∃ j, j < types ∧ r.array "recursorName" j = recursor i0 ∧ s.array "recursorRuleCount" (recursor i0) = number j := by
  intro i0 hi0
  obtain ⟨len, pl⟩ := recursor_places gt inj uniq cons g b lone current rk e sub eT pr rd gc ov
  subst eT
  have gt' := gt
  obtain ⟨dv, nd, ty, cst, tu, mst, fv⟩ := gt'
  have tv : ∀ j, j < types → ∃ l, Judge V vs [] (typed (type j) (.sort l)) := fun j q => let ⟨l, h⟩ := tu j q; ⟨l, Judge.widen sub h⟩
  obtain ⟨_, _, _, _, o, _⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  obtain ⟨z1, z2, z3, Ms, Ns, singleton, fit, tm, _, done⟩ := rm.made
  have w2 := tm.motives.first.trans tm.motives.second
  have a2 := pl.arrays z2 w2
  have pos : 0 < types := by omega
  have g2 := pl.grow z2 w2
  have nr : Names r (r.array "constantLevels" (r.array "recursorName" 0)) vs := by
    obtain ⟨i, hi, e1⟩ := pl.back 0 pos
    have rr := Since.refl r
    have e2 : r.array "recursorName" 0 = recursor i := e1 r rr
    obtain ⟨t, en, _⟩ := rk.entries i hi
    rw [e2, pl.arrays r rr _ (by decide) (by decide), ← ev, ← alike i hi]
    exact en.names.grow (pl.grow r rr)
  have sc := elimination_scoped (vs := vs) fit nr (fun _ h => h)
  obtain ⟨_, all, eh, drivenAny, _, makes⟩ := group_driven dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov z1 z2 Ms _ sc tm.motives
  subst eh
  obtain ⟨j, hj, e1⟩ := pl.place i0 hi0
  have q := List.getElem?_eq_getElem (l := headsOf (p.array "groupNames") (us.map .param) Ps types) (i := j) (by rw [headsOf_length]; exact hj)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := tm.types j _ (by rw [len]; exact hj) q
  obtain ⟨_, q'⟩ := heads_get q
  have := good.counts.rules
  rw [q'] at this
  simp only at this
  rw [o.names j hj, e1 z2 w2, pl.arrays z2 w2 _ (by decide) (by decide), pl.arrays z2 w2 _ (by decide) (by decide)] at this
  exact ⟨j, hj, e1 r (.refl r), this.trans (b.makers j hj).total⟩

/-- The rule `rule` is the rule for the constructor `k` of the recursor `q`. Its right side is the value in the file, and this value is equal to the value
that the kernel builds. -/
def RuleOf (V : World) (us vs : List Nat) (s : State) (q k : Nat) (i : Nat) (rule : Rule) : Prop :=
  ∃ Ts Fs ws Ps cs P M val, Holds s (s.array "ruleValue" (s.array "recursorRuleStart" q + i)) val ∧
    Sees (fun _ => none) 0 (ruleHead Ts Fs ws Ps q k (vs.map .param) (us.map .param)) rule.left ∧
    Sees (fun _ => none) 0 val rule.right ∧ rule.params = vs ∧
    ∃ built, Sees (fun _ => none) 0 (ruleValue Ts Fs cs P M) built ∧ Judge V vs [] (same built rule.right rule.type)

/-- When the kernel accepts a group whose earlier families have no parameters, each constructor has a correct rule, and the theory with all these rules is correct. -/
theorem group_computes (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V)
    {c start types pcount number name type starts maker form recursor params shape} {F M : Nat}
    (apartness : ∀ V, Assembled V → Separate V (params 0) ∧ Present V (params 0))
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) {n} :
    let V := W.group us types number name type maker form recursor params shape
    Runs program n "check_declaration" [] s fun _ _ => ∃ (rule : Nat → Nat → Rule) (owner : Nat → Int),
      (∀ i0, i0 < types → ∃ j, j < types ∧ owner j = recursor i0 ∧ s.array "recursorRuleCount" (recursor i0) = number j) ∧
      (∀ j i, j < types → i < number j → Evenly V (rule j i) ∧ ∃ i0, i0 < types ∧ RuleOf V us (params 0) s (recursor i0) (maker j i) i (rule j i) ∧
        (owner j = recursor i0 ∧ Row s (recursor i0) (maker j i) i (number j)) ∧
        ∃ np As Is Cs es, Grounded V (params 0) (recursor i0) (maker j i) (name j) np ((params 0).map .param) (us.map .param) As Is Cs es (rule j i).left ∧
          Sized s (recursor i0) i As.length Is.length Cs.length ∧ Rightly V s (rule j i) As Cs ∧
          Passable V (rule j i) (name j) np (us.map .param) As Cs es (types = 1 ∧ number j = 1)) ∧
      Definitional (V.computes ((List.range types).flatMap fun j => (List.range (number j)).map (rule j))) := by
  intro V
  refine Runs.next ((recursors_theory as df reg f g b (by omega) one fresh apart new lone stocked current counts size recursors ml rl rk).mono fun _ _ h => h)
    fun ⟨av, _, gt, inc, alike, rst⟩ => ?_
  refine (group_accepted as df reg f g b room one fresh apart new lone stocked current counts size recursors ml rl rk rv).mono fun _ _ ⟨_, _, u, ga, _⟩ => ?_
  obtain ⟨sw, inj, uniq, cons, p, y, x, v, q, r, Ps, l0, Hs, d, large, e', _, e, pr, rd, gc, ov, la, rm⟩ := ga
  obtain ⟨sep, pre⟩ := apartness V av
  have quiet : ∀ j, j < types → Inert V (name j) ∧ Unspoken V (name j) := fun j lt =>
    as.rooted.2.fresh (V := V) (fun _ h => families_rules (declares_rules (declares_rules h))) (fresh j lt)
  have distinct : ∀ i j, i < types → j < types → name i = name j → i = j := fun i j hi hj h => by
    rcases Nat.lt_trichotomy i j with lt | rfl | lt
    · exact absurd h (one i j lt hj)
    · rfl
    · exact absurd h.symm (one j i lt hi)
  have all := group_evenly (V := V) inc gt inj uniq cons sep pre distinct quiet g b lone stocked current rk rv rfl alike rst e rfl pr rd gc ov rm la
  have each : ∀ j, ∃ ρ : Nat → Rule, ∀ i, j < types → i < number j → Evenly V (ρ i) ∧
      ∃ i0, i0 < types ∧ RuleOf V us (params 0) s (recursor i0) (maker j i) i (ρ i) ∧
        (r.array "recursorName" j = recursor i0 ∧ Row s (recursor i0) (maker j i) i (number j)) ∧
        ∃ np As Is Cs es, Grounded V (params 0) (recursor i0) (maker j i) (name j) np ((params 0).map .param) (us.map .param) As Is Cs es (ρ i).left ∧ Sized s (recursor i0) i As.length Is.length Cs.length ∧
          Rightly V s (ρ i) As Cs ∧ Passable V (ρ i) (name j) np (us.map .param) As Cs es (types = 1 ∧ number j = 1) := by
    intro j
    refine Classical.axiomOfChoice (r := fun i (ρ : Rule) => j < types → i < number j → Evenly V ρ ∧ ∃ i0, i0 < types ∧
      RuleOf V us (params 0) s (recursor i0) (maker j i) i ρ ∧
        (r.array "recursorName" j = recursor i0 ∧ Row s (recursor i0) (maker j i) i (number j)) ∧
        ∃ np As Is Cs es, Grounded V (params 0) (recursor i0) (maker j i) (name j) np ((params 0).map .param) (us.map .param) As Is Cs es ρ.left ∧ Sized s (recursor i0) i As.length Is.length Cs.length ∧
          Rightly V s ρ As Cs ∧ Passable V ρ (name j) np (us.map .param) As Cs es (types = 1 ∧ number j = 1)) fun i => ?_
    by_cases h : j < types ∧ i < number j
    · obtain ⟨i0, Ts, Fs, ws, cs, P, M, val, left, value, kind, hi0, hv, sl, sv, ev, bt, gr⟩ := all j i h.1 h.2
      exact ⟨_, fun _ _ => ⟨ev, i0, hi0, ⟨Ts, Fs, ws, _, cs, P, M, val, hv, sl, sv, rfl, bt⟩, gr⟩⟩
    · exact ⟨⟨[], .bvar 0, .bvar 0, .bvar 0⟩, fun a b => absurd ⟨a, b⟩ h⟩
  obtain ⟨ρ, each⟩ := Classical.axiomOfChoice each
  refine ⟨ρ, fun j => r.array "recursorName" j, group_rows (V := V) inc gt inj uniq cons sep pre distinct quiet g b lone stocked current rk rv rfl alike rst e rfl pr rd gc ov rm,
    fun j i hj hi => each j i hj hi, Definitional.computes gt.definitional fun r m => ?_⟩
  obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
  exact (each j i (List.mem_range.1 hj) (List.mem_range.1 hi)).1
end Lanoda.Shell
