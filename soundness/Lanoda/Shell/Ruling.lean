import Lanoda.Shell.Visible
/-! The conditions for the rules of the recursors. The value that the kernel builds for each rule is a closed term of the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {s u : State} {R : Setting}

/-- The term has a meaning in the context `Rs`. It does not have to have a type. -/
def SeenIn (W : World) (us : List Nat) (Rs : List Term) (t : Term) : Prop := ∃ S G x, Laid W us Rs S G ∧ Sees S 0 t x

theorem Shared.seen {Rs t} (h : Shared W us Rs t) : SeenIn W us Rs t := let ⟨S, G, x, _, f, v, _⟩ := h; ⟨S, G, x, f, v⟩

theorem SeenIn.app {Rs f a} (h : SeenIn W us Rs f) (k : SeenIn W us Rs a) : SeenIn W us Rs (.app f a) := by
  obtain ⟨S, G, x, f1, v⟩ := h
  obtain ⟨S', G', y, f2, w⟩ := k
  obtain ⟨rfl, rfl⟩ := f1.unique f2
  exact ⟨S, G, _, f1, .app v w⟩

theorem SeenIn.applied {Rs f} (h : SeenIn W us Rs f) : ∀ {ws : List Term}, (∀ w ∈ ws, SeenIn W us Rs w) → SeenIn W us Rs (applied f ws)
  | [], _ => h
  | w :: ws, k => SeenIn.app (f := Shell.applied f ws) (SeenIn.applied h fun x m => k x (List.mem_cons_of_mem _ m)) (k w (List.mem_cons_self ..))

theorem SeenIn.parts {Rs f} : ∀ {ws : List Term}, SeenIn W us Rs (Shell.applied f ws) → SeenIn W us Rs f ∧ ∀ w ∈ ws, SeenIn W us Rs w
  | [], h => ⟨h, by simp⟩
  | w :: ws, ⟨S, G, x, g, v⟩ => by
    obtain ⟨y, z, rfl, sy, sz⟩ := Sees.of_app (f := Shell.applied f ws) (a := w) v
    obtain ⟨a, b⟩ := SeenIn.parts (f := f) (ws := ws) ⟨S, G, y, g, sy⟩
    refine ⟨a, fun q m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨S, G, z, g, sz⟩
    · exact b q m

/-- Each variable of the context has a meaning. -/
theorem seen_free {Rs i D} (f : ∃ S G, Laid W us Rs S G) (q : Rs.reverse[i]? = some D) : SeenIn W us Rs (.free i D) :=
  let ⟨S, G, f⟩ := f
  ⟨S, G, _, f, .free (f.place q)⟩

theorem seen_locals {As Bs Cs : List Term} (f : ∃ S G, Laid W us (As ++ Bs ++ Cs).reverse S G) : ∀ w ∈ locals As.length Bs, SeenIn W us (As ++ Bs ++ Cs).reverse w := by
  intro w m
  obtain ⟨i, q, rfl⟩ := locals_mem m
  refine seen_free f ?_
  rw [List.reverse_reverse, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left q]
  exact List.getElem?_eq_getElem q

theorem seen_const {Rs ls} {c : Int} {n : Nat} (f : ∃ S G, Laid W us Rs S G) (e : c = n) : SeenIn W us Rs (.const c ls) := by
  subst e
  let ⟨S, G, f⟩ := f
  exact ⟨S, G, _, f, .const n ls⟩

theorem SeenIn.close {Rs D B} (h : SeenIn W us (D :: Rs) B) : SeenIn W us Rs (.lam D (B.bind Rs.length 1 0)) := by
  obtain ⟨S, G, x, f, v⟩ := h
  cases f with
  | cons f lo sD hD => exact ⟨_, _, _, f, .lam sD v.close⟩

theorem abs_lam (L c : Nat) (D B : Term) : (Term.lam D (B.bind (L + c) 1 0)).abs L c = .lam (D.abs L c) (B.abs L (c + 1)) := by
  have := abs_pi L c D B
  by_cases h : c = 0
  · subst h; simp [Term.abs]
  · simp only [Term.abs, h, ite_false, Nat.add_one_ne_zero, Term.bind] at this ⊢
    rw [(Term.pi.inj this).1, (Term.pi.inj this).2]

/-- The function of the last variables has a meaning in the context without these variables. -/
theorem SeenIn.telescope {Rs : List Term} : ∀ {Xs : List Term} {B}, SeenIn W us (Xs ++ Rs) B →
    SeenIn W us Rs (Shell.telescope 5 Rs.length 0 Xs.reverse (B.abs Rs.length Xs.length))
  | [], B, h => by simpa [Shell.telescope, abs_zero] using h
  | D :: Xs, B, h => by
    have := SeenIn.telescope (Xs := Xs) (SeenIn.close h)
    rw [List.length_append, Nat.add_comm Xs.length, abs_lam] at this
    rw [List.reverse_cons, telescope_snoc, List.length_reverse, Nat.zero_add]
    simpa [binder] using this

/-- Two terms that have types in one context with `L` variables. -/
def Coupled (W : World) (us : List Nat) (L : Nat) (a b : Term) : Prop :=
  ∃ Rs S G x y X Y, Rs.length = L ∧ Laid W us Rs S G ∧ Sees S 0 a x ∧ Judge W us G (typed x X) ∧ Sees S 0 b y ∧ Judge W us G (typed y Y)

theorem Shared.coupled {Rs a b} (h : Shared W us Rs a) (k : Shared W us Rs b) : Coupled W us Rs.length a b := by
  obtain ⟨S, G, x, X, f, v, j⟩ := h
  obtain ⟨S', G', y, Y, f', v', j'⟩ := k
  obtain ⟨rfl, rfl⟩ := f.unique f'
  exact ⟨Rs, S, G, x, y, X, Y, rfl, f, v, j, v', j'⟩

/-- `Coupled` satisfies the conditions of `same_rule`. -/
theorem coupled_rules (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us) (e : Meant W us R) :
    RulePairs (typing sw inj uniq cons R e) (Coupled W us) where
  function := by
    rintro L f g a b ⟨Rs, S, G, x, y, X, Y, l, h, v, j, v', j'⟩
    obtain ⟨_, _, rfl, v1, _⟩ := v.of_app
    obtain ⟨_, _, rfl, v2, _⟩ := v'.of_app
    obtain ⟨_, _, j1, _, _⟩ := app_inv j
    obtain ⟨_, _, j2, _, _⟩ := app_inv j'
    exact ⟨Rs, S, G, _, _, _, _, l, h, v1, j1, v2, j2⟩
  argument := by
    rintro L f g a b ⟨Rs, S, G, x, y, X, Y, l, h, v, j, v', j'⟩
    obtain ⟨_, _, rfl, _, v1⟩ := v.of_app
    obtain ⟨_, _, rfl, _, v2⟩ := v'.of_app
    obtain ⟨_, _, _, j1, _⟩ := app_inv j
    obtain ⟨_, _, _, j2, _⟩ := app_inv j'
    exact ⟨Rs, S, G, _, _, _, _, l, h, v1, j1, v2, j2⟩
  domain := by
    rintro L D E b c ⟨Rs, S, G, x, y, X, Y, l, h, v, j, v', j'⟩
    obtain ⟨_, _, rfl, v1, _⟩ := v.of_lam
    obtain ⟨_, _, rfl, v2, _⟩ := v'.of_lam
    obtain ⟨_, _, j1, _, _⟩ := lam_inv j
    obtain ⟨_, _, j2, _, _⟩ := lam_inv j'
    exact ⟨S, G, h.standing sw, ⟨_, _, v1, j1⟩, ⟨_, _, v2, j2⟩⟩
  body := by
    rintro L D E b c ⟨Rs, S, G, x, y, X, Y, rfl, h, v, j, v', j'⟩ same
    have st := h.standing sw
    have t1 := v.top st.1 h.none
    have t2 := v'.top st.1 h.none
    simp only [Term.top] at t1 t2
    obtain ⟨A, x', rfl, v1, w1⟩ := v.of_lam
    obtain ⟨B, y', rfl, v2, w2⟩ := v'.of_lam
    obtain ⟨X', _, j1, k1, _⟩ := lam_inv j
    obtain ⟨Y', _, j2, k2, _⟩ := lam_inv j'
    have eq := (Alike.at sw cons same S G st A B _ v1 v2 j1 ⟨_, j2⟩).1
    refine ⟨D :: Rs, _, _, x', y', X', Y', rfl, h.cons (by omega) v1 j1, w1.open (D := D) (by omega) rfl, k1, ?_, Judge.swaps sw k2 (.swap .refl eq)⟩
    exact w2.open (D := D) (by omega) rfl

/-- The recursive calls in a rule have a meaning in the context of the fields. -/
theorem calls_seen {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R} {z : State} {Hs ls Ts Fs j cs}
    (f : ∃ S G, Laid W us (Ts ++ Fs).reverse S G) (rec : ∀ k : Nat, k < Hs.length → ∃ n : Nat, z.array "recursorName" (k : Int) = (n : Int))
    (h : Calls (typing sw inj uniq cons R me) z Hs ls Ts Fs j cs) : ∀ c ∈ cs, SeenIn W us (Ts ++ Fs).reverse c := by
  induction h with
  | nil => simp
  | absent _ _ _ ih => exact ih
  | @recursive j cs D Is m k ws _ qD po ta ih =>
    intro c mem
    rcases List.mem_cons.1 mem with rfl | mem
    rotate_left
    · exact ih c mem
    obtain ⟨S, G, g⟩ := f
    have lf := (List.getElem?_eq_some_iff.1 qD).1
    have place : (Ts ++ Fs).reverse.reverse[Ts.length + j]? = some D := by
      rw [List.reverse_reverse, List.getElem?_append_right (by omega)]
      simpa using qD
    obtain ⟨S1, G1, x, _, l, g1, v, k1, _⟩ := free_bears sw g place
    have ll : (Ts ++ Fs).reverse.length = (Ts ++ Fs).length := List.length_reverse
    have sm := Shared.positive (Rs := (Ts ++ Fs).reverse) sw me ⟨S1, G1, x, _, g1, v, k1⟩ (by rw [ll]; exact po)
    obtain ⟨p, rfl, _⟩ := ta.whole
    have wide : ∃ S G, Laid W us (Is.reverse ++ (Ts ++ Fs).reverse) S G := let ⟨S, G, _, _, f, _⟩ := sm; ⟨S, G, f⟩
    have parts := (sm.seen).parts.2
    obtain ⟨n, en⟩ := rec k ta.place
    have e1 : Is.reverse ++ (Ts ++ Fs).reverse = ([] ++ Ts ++ (Fs ++ Is)).reverse := by simp
    have e2 : Is.reverse ++ (Ts ++ Fs).reverse = ((Ts ++ Fs) ++ Is ++ []).reverse := by simp
    have shared : ∀ w ∈ locals 0 Ts, SeenIn W us (Is.reverse ++ (Ts ++ Fs).reverse) w := by
      rw [e1] at wide ⊢
      exact seen_locals (As := []) wide
    have own : ∀ w ∈ locals (Ts ++ Fs).length Is, SeenIn W us (Is.reverse ++ (Ts ++ Fs).reverse) w := by
      rw [e2] at wide ⊢
      exact seen_locals wide
    have field : SeenIn W us (Is.reverse ++ (Ts ++ Fs).reverse) (.free (Ts.length + j) D) := by
      refine seen_free wide ?_
      rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      simpa using qD
    have := SeenIn.telescope (Xs := Is.reverse) (((((seen_const (ls := ls) wide en).applied shared).applied parts)).app (field.applied own))
    rw [ll] at this
    simpa [recursiveCall] using this

/-- The value that the kernel builds for a rule is a closed term. -/
theorem rule_seen {Ts Fs cs P M} (f : ∃ S G, Laid W us (Ts ++ Fs).reverse S G) (hM : Ts[P]? = some M) (hc : ∀ c ∈ cs, SeenIn W us (Ts ++ Fs).reverse c) :
    SeenIn W us [] (ruleValue Ts Fs cs P M) := by
  have lt := (List.getElem?_eq_some_iff.1 hM).1
  have minor : SeenIn W us (Ts ++ Fs).reverse (.free P M) := seen_free f (by rw [List.reverse_reverse, List.getElem?_append_left lt]; exact hM)
  have fields : ∀ w ∈ locals Ts.length Fs, SeenIn W us (Ts ++ Fs).reverse w := by
    have e : (Ts ++ Fs).reverse = (Ts ++ Fs ++ []).reverse := by simp
    rw [e] at f ⊢
    exact seen_locals f
  have := SeenIn.telescope (Rs := []) (Xs := (Ts ++ Fs).reverse) (B := applied (applied (.free P M) (locals Ts.length Fs)) cs) (by
    rw [List.append_nil]; exact (minor.applied fields).applied hc)
  simpa [ruleValue, Nat.add_comm] using this

theorem SeenIn.closed {Rs t} (h : SeenIn W us Rs t) : Closes t := let ⟨_, _, _, _, v⟩ := h; Nat.le_zero.1 v.bound

/-- The number of the minor premises. -/
theorem Minors.length {T : Typing R} {z Hs P Ts fam j Ns} {number : Nat → Nat} (h : Minors T z Hs P Ts fam j Ns)
    (n : ∀ (k : Nat) h, Hs[k]? = some h → z.array "inductiveConstructorCount" h.1 = number k) : Ns.length = before number fam + j := by
  induction h with
  | nil => rfl
  | next _ q e ih => have := n _ _ q; simp only [before]; omega
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.length_append, List.length_singleton]; omega

/-- Facts from the loader about the rules of the recursors. Each rule has a closed value. The value has at most `2 ^ 32` functions. -/
structure RulesKept (s : State) (types : Nat) (recursor : Nat → Nat) : Prop where
  low : ∀ i, i < types → 0 ≤ s.array "recursorRuleStart" (recursor i) ∧ s.array "recursorRuleStart" (recursor i) ≤ 2 ^ 40
  value : ∀ i k : Nat, i < types → (k : Int) < s.array "recursorRuleCount" (recursor i) → ∃ rv x,
    Holds s (s.array "ruleValue" (s.array "recursorRuleStart" (recursor i) + k)) rv ∧ Closes rv ∧ Sees (fun _ => none) 0 rv x ∧ functions rv ≤ 2 ^ 32
  place : ∀ k, s.array "constantKind" k = 7 → 0 ≤ s.array "constructorIndex" k

theorem headsOf_get {names : Int → Int} {ls : List Level} {Ps : List Term} {types k h} (q : (headsOf names ls Ps types)[k]? = some h) :
    k < types ∧ h = (names k, applied (.const (names k) ls) (locals 0 Ps)) := heads_get q

/-- The condition `rules` of `RecursorsReady`. -/
theorem group_rules {V : World} (sub : ∀ m ∈ us, m ∈ vs) {c start types pcount number name type starts maker form recursor params shape}
    (gt : GroupTheory V s c us types number name type maker form) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs) (fire : Firing V vs)
    (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) (wide : ∀ m ∈ params 0, m ∈ vs) (alike : ∀ i, i < types → params i = params 0)
    (e : Begun us s u)
    {T : Typing (plainSetting V vs)} (eT : T = typing gt.definitional.founded.tight inj uniq cons (plainSetting V vs) (plain_meant V vs))
    {p y x v q r Ps l0 Hs d} {large : Int} (pos : 0 < types) (pr : Prepared u start types p)
    (rd : GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number)
    (gc : GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types)
    (ov : Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r) :
    NamesFit r large (r.array "constantLevels" (r.array "recursorName" 0)) → ∀ z1 z2 z3 Ms Ns singleton,
      TypesMade T r z1 z2 z3 (u.scalar "stackTop") Hs (eliminationOf large (params 0)) l0 Ps Ms Ns (r.array "constantLevels" (r.array "recursorName" 0)) singleton →
      Defines (plainSetting V vs) z3 → (∀ m, ReopenSpec T (Limited V vs) (u.scalar "stackTop") z3 Hs m) ∧ ∀ (j : Nat) h, Hs[j]? = some h → ∃ ls us rs ks,
        RulesSite T (Limited V vs) (Coupled V vs) z3 (Ps ++ Ms ++ Ns) Hs h (z3.array "recursorName" j) ls ((params 0).map .param) us rs ks (number j)
          ((Ps ++ Ms).length + before number j) := by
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
  obtain ⟨ns, nr, _, _, _, _, ready⟩ := group_ready (large := large) dv inj uniq cons fv g b nd ty cst tv lone stocked current e sub
    (fun i ns hi nm => by rw [named i ns hi nm]; exact wide) rfl (limits sw (plainSetting V vs) (plain_meant V vs)) (fun n => (C n).full)
    (fun n => (C n).others.equal) pos pr rd gc ov
  obtain rfl : ns = params 0 := by
    obtain ⟨i, hi, e1⟩ := pl.back 0 pos
    have rr := Since.refl r
    have e2 : r.array "recursorName" 0 = recursor i := e1 r rr
    rw [e2, pl.arrays r rr _ (by decide) (by decide)] at nr
    obtain ⟨t, en, _⟩ := rk.entries i hi
    exact (nr.unique (en.names.grow (pl.grow r rr))).trans (alike i hi)
  obtain ⟨gx, ax, dx, pl', o, fams⟩ := group_facts dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have cells := group_cells dv inj uniq cons fv g b nd cst tv lone current e sub pr rd
  have eh := gc.fields.history.none o.lone o.own
  subst eh
  intro fit z1 z2 z3 Ms Ns singleton tm dz
  have w2 := tm.motives.first.trans tm.motives.second
  have w := w2.trans tm.third
  have aq := pl.arrays z3 w
  have gz := pl.grow z3 w
  obtain ⟨rs, sites⟩ := ready z3 (Ps ++ Ms ++ Ns).length w dz tm.cheap (by simp only [List.length_append]; omega)
  refine ⟨rs, fun j h qj => ?_⟩
  obtain ⟨lt, rfl⟩ := heads_get qj
  obtain ⟨⟨S, G, laid⟩, _⟩ := group_types dv inj uniq cons fv g b nd ty cst tv mst rk.stated lone stocked current e sub rfl pr rd gc ov z1 z2 Ms Ns _
    (elimination_scoped fit nr wide) tm.motives tm.minors
  obtain ⟨t, P, ht, st, mt, sh, fr⟩ := fams j lt
  have mk := b.makers j lt
  have pp := fr.parameters
  rw [pr.arrays _ (by decide), e.arrays _ (by decide)] at pp
  obtain ⟨i, hi, e1⟩ := pl.back j lt
  have total : ∀ (k : Nat) h, (headsOf (p.array "groupNames") (us.map .param) Ps types)[k]? = some h → z2.array "inductiveConstructorCount" h.1 = number k := by
    intro k h q
    obtain ⟨lk, rfl⟩ := heads_get q
    simp only
    rw [o.names k lk, pl.arrays z2 w2 _ (by decide) (by decide)]
    exact (b.makers k lk).total
  have ln := tm.minors.length total
  rw [len, Nat.add_zero] at ln
  have rules : s.array "recursorRuleCount" (recursor i) = number j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, good⟩ := tm.types j _ (by rw [len]; exact lt) qj
    have := good.counts.rules
    simp only at this
    rw [e1 z2 w2, o.names j lt, pl.arrays z2 w2 _ (by decide) (by decide), pl.arrays z2 w2 _ (by decide) (by decide)] at this
    exact this.trans mk.total
  rw [e1 z3 w, o.names j lt]
  refine ⟨us.map .param, locals 0 Ps, s.array "recursorRuleStart" (recursor i), starts j, rfl, ?_, ?_, ⟨?_, ?_, mk.low, mk.small⟩, by rw [aq _ (by decide) (by decide)],
    rv.low i hi, fun k hk => ?_⟩
  · rw [aq _ (by decide) (by decide), locals_length]; exact pp
  · rw [locals_length]; exact rd.few
  · rw [aq _ (by decide) (by decide)]; exact mk.start
  · rw [aq _ (by decide) (by decide)]; exact mk.total
  obtain ⟨t', P', en, st', _, mt', sh'⟩ := cells j k lt hk
  have cl : z3.array "constructorList" (starts j + k) = x.array "constructorList" (starts j + k) := by
    rw [aq _ (by decide) (by decide), ax _ (by decide) (by decide)]
  have br : Beyond [] [] q r := (beyond_rich q).trans ov.went.beyond
  have en3 : Entry z3 "constantType" (z3.array "constructorList" (starts j + k)) us t' := by
    rw [cl]
    exact en.grow (gc.beyond.grow.trans (br.grow.trans w.grow)) (by rw [aq _ (by decide) (by decide), ax _ (by decide) (by decide)])
      (by rw [aq _ (by decide) (by decide), ax _ (by decide) (by decide)])
  obtain ⟨val, xv, hv, cv, sv, small⟩ := rv.value i k hi (by rw [rules]; omega)
  have inside : before number j + k < Ns.length := by
    have := before_le (number := number) (show j + 1 ≤ types by omega)
    simp only [before] at this
    omega
  have minor : (Ps ++ Ms ++ Ns)[(Ps ++ Ms).length + before number j + k]? = some (Ns[before number j + k]'inside) := by
    rw [List.getElem?_append_right (by omega), show (Ps ++ Ms).length + before number j + k - (Ps ++ Ms).length = before number j + k by omega]
    exact List.getElem?_eq_getElem inside
  have wideTs : ∀ {m0}, Shared V vs Ps.reverse m0 → Shared V vs (Ps ++ Ms ++ Ns).reverse m0 := fun s0 => by
    have := s0.wide sw (Xs := (Ms ++ Ns).reverse) (by rw [← List.reverse_append, ← List.append_assoc]; exact ⟨S, G, laid⟩)
    rwa [← List.reverse_append, ← List.append_assoc] at this
  refine ⟨us, t', val, _, minor, en3, by rw [aq _ (by decide) (by decide)]; exact gz.holds hv, cv, ⟨_, _, empty_standing, ⟨xv, sv⟩, fun q => absurd rfl q⟩, small,
    fun a m0 lk sp => ?_, fun a m0 Fs m cs lk sp bi ca => ?_⟩
  · have s0 := stripped_shared sw lw mt' sh' lk sp
    refine ⟨s0.closed, fun Fs m bi D md => ?_⟩
    have am := s0.amid sw (H := fun h => ∃ j : Nat, j < types ∧ h = applied (.const (p.array "groupNames" j) (us.map .param)) (locals 0 Ps)) (by
      rintro _ ⟨j, lt, rfl⟩
      rw [o.names j lt]
      exact o.heads j lt)
    rw [List.length_reverse] at am
    have kz : Stocked z3 := stocked.same fun a m => aq a (by revert a; decide) (by revert a; decide)
    rw [List.length_append]
    exact Amid.fitting kz (((am.mono (by simp only [List.length_append]; omega)).binders sw bi).2 D md)
  · have s0 := wideTs (stripped_shared sw lw mt' sh' lk sp)
    obtain ⟨S1, G1, _, _, f1, _, _⟩ := (s0.binders sw bi).1
    have seen := rule_seen ⟨S1, G1, f1⟩ minor (calls_seen ⟨S1, G1, f1⟩ (fun k hk => by
      rw [len] at hk
      obtain ⟨i, _, e1⟩ := pl.back k hk
      exact ⟨_, e1 z3 w⟩) ca)
    obtain ⟨S2, G2, x2, f2, v2⟩ := seen
    cases f2
    refine ⟨Nat.le_zero.1 v2.bound, ⟨_, _, empty_standing, ⟨x2, v2⟩, fun q => absurd rfl q⟩, fun X Y tX tY => ?_⟩
    obtain ⟨x1, X1, w1, _, j1⟩ := (tX _ _ empty_standing ⟨_, sv⟩ fun q => absurd rfl q).has
    obtain ⟨x3, X3, w3, _, j2⟩ := (tY _ _ empty_standing ⟨_, v2⟩ fun q => absurd rfl q).has
    have lift : ∀ {t}, Shared V vs [] t → Shared V vs (Ps ++ Ms ++ Ns).reverse t := fun h => by
      have := h.wide sw (Xs := (Ps ++ Ms ++ Ns).reverse) (by rw [List.append_nil]; exact ⟨S, G, laid⟩)
      rwa [List.append_nil] at this
    have := (lift ⟨_, _, _, _, .nil, w3, j2⟩).coupled (lift ⟨_, _, _, _, .nil, w1, j1⟩)
    rwa [List.length_reverse] at this
end Lanoda.Shell
