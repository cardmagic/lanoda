import Lanoda.Shell.Certify
/-! `check_value` and `check_declaration`: a definition, a theorem, or an opaque value. -/
namespace Lanoda.Shell
open Kernel

theorem runs_any {n g vs s} {Q : Int → State → Prop} (h : ∀ r u, Q r u) : Runs program n g vs s Q :=
  fun r u _ => h r u

/-- What is known about the final state. `known` is the number of the known name of the declaration.
The numbers 4 to 17 are the operations that `certify_operation` checks. `K2` is what it gives for a definition. -/
structure Ended (R : Setting) (K2 : State → Prop) (k known : Int) (z : State) : Prop where
  inv : k = 3 ∨ k = 4 → Inv R z
  store : (k = 2 → known < 4 ∨ 17 < known) → Store z
  operation : k = 2 → K2 z

theorem Ended.of {R : Setting} {K2 k known z} (q : k ≠ 2) (h : Inv R z) : Ended R K2 k known z :=
  ⟨fun _ => h, fun _ => h.core.levels, fun e => absurd e q⟩

/-- `certify_operation` does nothing for a name that is not a known operation. -/
theorem certify_operation_other {n c s} {Q : Int → State → Prop}
    (out : s.array "nameKnown" c < 4 ∨ 17 < s.array "nameKnown" c) (h : Q 0 s) :
    Runs program n "certify_operation" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_certify_operation) rfl rfl ?_
    simp [f_certify_operation, binary, truth]
    intros
    exact ⟨fun _ => h, fun _ => ⟨fun _ => by exfalso; omega, fun _ => h⟩⟩

/-- The real function `check_value`, when `infer` and `equal` are correct. When it ends, the type `t` has a
universe, the value `v` has a type `A`, and `A` is equal to `t`. The type of a theorem is a proposition. -/
theorem check_value_step {R : Setting} (P : Comparing R) {T : Typing R} (C : ∀ n, Correct R (Checks T) n)
    {n s c k t v} {N : Int → Int} {G K : Prop} {K2 : State → Prop} (w : Naming R N s) (df : Defines R s) (ht : Holds s (s.array "constantType" c) t)
    (hv : Holds s (s.array "constantValue" c) v) (ct : Closes t) (cv : Closes v) (rt : T.ready 1 t) (rv : T.ready 1 v)
    (fit : ∀ {A l}, T.typed 1 t (.sort l) → T.typed 1 v A → T.both A t)
    (fitS : ∀ {l} S, statement N (s.array "nameKnown" c) = some S → T.typed 1 t (.sort l) →
      T.ready 1 S ∧ ∀ m, T.typed 1 S (.sort m) → T.both t S)
    (hK : ∀ {l}, T.typed 1 t (.sort l) →
      (∀ S, statement N (s.array "nameKnown" c) = some S → T.same t S ∧ ∃ m, T.typed 1 S (.sort m)) → K)
    (h : ∀ l A, T.typed 1 t (.sort l) → (k = 3 → l.Equiv .zero) → T.typed 1 v A → (A = t ∨ T.same A t) → G)
    (hop : k = 2 → ∀ m x, G → Calmly R s x → Runs program m "certify_operation" [c] { x with scalar := set x.scalar "currentStage" 1 } fun _ z => K2 z)
    : Runs program n "check_value" [c, k] s fun _ z => G ∧ Ended R K2 k (s.array "nameKnown" c) z ∧ (k = 3 → K) := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_value) rfl rfl ?_
    have rest : ∀ {u l}, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
        T.typed 1 t (.sort l) → (k = 3 → l.Equiv .zero) →
        Runs program n "infer" [u.array "constantValue" c, 1] u fun _ x =>
          (x.scalar "result" = x.array "constantType" c → G ∧ Calmly R s x) ∧
          Runs program n "equal" [x.scalar "result", x.array "constantType" c] x fun r z => r = 0 → G ∧ Calmly R s z := by
      intro u l wu tu tt z
      rw [wu.arrays _ (by decide)]
      refine (C n).others.infer wu.inv (df.went wu) (wu.grow.holds hv) cv rv fun x A wx tx hx tA cA => ?_
      have wsx := wu.trans wx (by omega)
      rw [wsx.arrays _ (by decide)]
      have htx := wsx.grow.holds ht
      refine ⟨fun e => ?_, ?_⟩
      · rw [e] at hx
        exact ⟨h l A tt z tA (.inl (hx.unique htx)), wsx, tx.trans tu⟩
      · exact (C n).others.equal wsx.inv (df.went wsx) hx htx cA ct (fit tt tA) fun r y wy ty q z' =>
          ⟨h l A tt z tA (.inr (q z')), wsx.trans wy (by omega), by omega⟩
    simp [f_check_value, binary, truth]
    intros
    refine (C n).others.sort w.inv df ht ct rt fun u l wu tu hl tt => ?_
    have last : ∀ {x : State}, G ∧ Calmly R s x → (k = 2 → Runs program n "certify_operation" [c]
          { scalar := set x.scalar "currentStage" 1, array := x.array } fun _ z => G ∧ Ended R K2 k (s.array "nameKnown" c) z ∧ (k = 3 → K)) ∧
        (¬k = 2 → (k = 3 → Runs program n "certify_theorem" [c] x fun _ z => G ∧ Ended R K2 k (s.array "nameKnown" c) z ∧ (k = 3 → K)) ∧ (¬k = 3 → G ∧ Ended R K2 k (s.array "nameKnown" c) x ∧ (k = 3 → K))) := fun g =>
      ⟨fun e => by
          intro r z run
          have k2 := hop e n _ g.1 g.2 r z run
          refine ⟨g.1, ⟨fun q => by omega, fun q => ?_, fun _ => k2⟩, fun q => by omega⟩
          have out := q e
          exact certify_operation_other (Q := fun _ z => Store z) (n := n) (c := c) (by simpa [g.2.1.arrays "nameKnown" (by decide)] using out)
            (g.2.1.inv.core.levels.scalar (by decide)) r z run, fun _ => ⟨fun e => by
          refine certify_theorem_step (N := N) (C _) (w.calm g.2) (df.went g.2.1) (by rw [g.2.1.arrays _ (by decide)]; exact g.2.1.grow.holds ht) ct ?_ ?_
          · rw [g.2.1.arrays _ (by decide)]; exact fun S q => fitS S q tt
          · rw [g.2.1.arrays _ (by decide)]; exact fun z wz q => ⟨g.1, .of (by omega) wz.1.inv, fun _ => hK tt q⟩,
        fun _ => ⟨g.1, .of (by assumption) g.2.1.inv, fun q => by omega⟩⟩⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have num := wu.inv.numbers
      have c1 := num.cost
      have c2 := num.epoch
      have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
      refine equal_levels_spec wu.inv.core.levels wu.inv.zeroed (P.cached wu.inv.good) hl
        (den_zero wu.inv.core.levels) num.fuel (by omega) fun r x cx q => ?_
      have wx := wu.trans (wu.inv.compared P cx) (Int.le_refl _)
      intro r0
      intros
      refine (rest wx ((cx.scalars _ (by decide)).trans tu) tt fun _ => q r0).mono fun _ y e => ?_
      intros
      refine ⟨fun _ => ?_, fun p => last (e.1 p)⟩
      intros
      exact e.2.mono fun _ _ f q => last (f q)
    · intros
      refine (rest wu tu tt fun q => absurd q z).mono fun _ y e => ?_
      intros
      refine ⟨fun _ => ?_, fun p => last (e.1 p)⟩
      intros
      exact e.2.mono fun _ _ f q => last (f q)

/-- The state after `check_declaration` starts the declaration with the universe parameters `us`. -/
structure Begun (us : List Nat) (s u : State) : Prop where
  arrays : ∀ a, a ≠ "activeLevel" → u.array a = s.array a
  scalars : ∀ x, x ∉ ["fuel", "currentStage", "failureEpoch"] → u.scalar x = s.scalar x
  fuel : u.scalar "fuel" = s.scalar "fuelLimit"
  stage : u.scalar "currentStage" = 0
  epoch : u.scalar "failureEpoch" = s.scalar "currentDeclaration"
  active : ∀ m : Nat, u.array "activeLevel" m = s.scalar "currentDeclaration" ↔ m ∈ us
  nodup : us.Nodup

theorem Names.moved {s u i us} (h : Names s i us) (a : u.array "pairFirst" = s.array "pairFirst")
    (b : u.array "pairSecond" = s.array "pairSecond") (c : u.scalar "pairCount" = s.scalar "pairCount") :
    Names u i us := by
  induction h with
  | nil => exact .nil
  | cons p f _ ih => exact .cons (by simpa only [Paired, c] using p) (by rw [a]; exact f) (by rw [b]; exact ih)

/-- The real function `activate_levels`: it marks each parameter, and it rejects a repeated one. -/
theorem activate_levels_spec {n s i us} {Q : Int → State → Prop} (nm : Names s i us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (h : ∀ u, (∀ a, a ≠ "activeLevel" → u.array a = s.array a) → u.scalar = s.scalar →
      (∀ m : Nat, u.array "activeLevel" m = s.scalar "currentDeclaration" ↔ m ∈ us) → us.Nodup → Q 0 u) :
    Runs program n "activate_levels" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_activate_levels) rfl rfl ?_
    simp [f_activate_levels, binary, truth]
    refine wp_loop (fun g u => ∃ xs ys, us = xs ++ ys ∧ xs.Nodup ∧ Names s (g "names") ys ∧
      (∀ a, a ≠ "activeLevel" → u.array a = s.array a) ∧ u.scalar = s.scalar ∧
      (∀ m : Nat, u.array "activeLevel" m = s.scalar "currentDeclaration" ↔ m ∈ xs))
      ⟨[], us, rfl, .nil, by simpa using nm, fun _ _ => rfl, rfl, fun m => by simp [fresh m]⟩ ?_
    rintro k g u _ ⟨xs, ys, rfl, nd, ng, ar, sc, mk⟩
    simp [binary, truth]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain rfl := ng.none z
      simp only [List.append_nil] at h
      exact h u ar sc mk nd
    · generalize g "names" = p at ng z ⊢
      cases ng with
      | nil => exact absurd rfl z
      | @cons _ ns m pr pf rest =>
        rw [ar "pairFirst" (by decide), ar "pairSecond" (by decide), sc, pf]
        intros
        rename_i no _ _ _ _ _ _ _ _
        have no : m ∉ xs := fun q => no ((mk m).2 q)
        refine ⟨xs ++ [m], ns, by simp, ?_, rest, fun a q => by rw [set_other _ q]; exact ar a q, rfl, fun q => ?_⟩
        · refine List.nodup_append.2 ⟨nd, by simp, fun a p b q => ?_⟩
          obtain rfl : b = m := by simpa using q
          exact fun e => no (e ▸ p)
        · by_cases e : q = m
          · subst e; simp [setAt]
          · simp [setAt, e, mk q, show (q : Int) ≠ m by omega]

theorem check_declaration_step {R : Setting} (P : Comparing R) {T : Typing R} (C : ∀ n, Correct R (Checks T) n)
    {n s c k us t v} {N : Int → Int} {G K : Prop} {K2 : State → Prop} (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = k) (kind : k = 2 ∨ k = 3 ∨ k = 4)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t ∧
      Holds u (u.array "constantValue" c) v)
    (ct : Closes t) (cv : Closes v) (rt : T.ready 1 t) (rv : T.ready 1 v)
    (fit : ∀ {A l}, T.typed 1 t (.sort l) → T.typed 1 v A → T.both A t)
    (fitS : ∀ {l} S, statement N (s.array "nameKnown" c) = some S → T.typed 1 t (.sort l) →
      T.ready 1 S ∧ ∀ m, T.typed 1 S (.sort m) → T.both t S)
    (hK : ∀ {l}, T.typed 1 t (.sort l) →
      (∀ S, statement N (s.array "nameKnown" c) = some S → T.same t S ∧ ∃ m, T.typed 1 S (.sort m)) → K)
    (h : us.Nodup → ∀ l A, T.typed 1 t (.sort l) → (k = 3 → l.Equiv .zero) → T.typed 1 v A →
      (A = t ∨ T.same A t) → G)
    (hop : k = 2 → ∀ m u x, Begun us s u → G → Calmly R u x → Runs program m "certify_operation" [c] { x with scalar := set x.scalar "currentStage" 1 } fun _ z => K2 z)
    : Runs program n "check_declaration" [] s fun _ z => G ∧ Ended R K2 k (s.array "nameKnown" c) z ∧ (k = 3 → K) := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_declaration) rfl rfl ?_
    simp [f_check_declaration, binary, truth, en, ek]
    intros
    refine activate_levels_spec (us := us) (nm.moved rfl rfl (by simp)) (by simpa using fresh) fun u ar sc mk nd => ?_
    have begun : Begun us s u := ⟨ar, fun x q => by
      simp at q; rw [sc]; simp [q], by simp [sc], by simp [sc], by simp [sc], by simpa using mk, nd⟩
    obtain ⟨w, df, ht, hv⟩ := start u begun
    have go : Runs program n "check_value" [c, k] u fun _ s' => s'.scalar "stackTop" = 0 → G ∧ Ended R K2 k (s.array "nameKnown" c) s' ∧ (k = 3 → K) :=
      (by rw [← ar "nameKnown" (by decide)]; exact (check_value_step P C w df ht hv ct cv rt rv fit (by rw [ar _ (by decide)]; exact fitS) (by rw [ar _ (by decide)]; exact hK) (h nd) fun q m x => hop q m u x begun).mono fun _ _ g _ => g)
    exact ⟨fun q => by omega, fun _ => ⟨fun q => by omega, fun _ => ⟨fun q => by omega, fun _ => go⟩⟩⟩

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem Sees.shut {j t e} (h : Sees (fun _ => none) j t e) (n) : ∀ {k}, j ≤ k → e.lift n k = e := by
  induction h with
  | var l => intro k q; simp [Expr.lift]; omega
  | free l => cases l
  | app _ _ x y => intro k q; simp [Expr.lift, x q, y q]
  | lam _ _ x y => intro k q; simp [Expr.lift, x q, y (Nat.succ_le_succ q)]
  | pi _ _ x y => intro k q; simp [Expr.lift, x q, y (Nat.succ_le_succ q)]
  | letE _ _ _ x y z => intro k q; simp [Expr.lift, x q, y q, z (Nat.succ_le_succ q)]
  | proj _ _ _ x => intro k q; simp [Expr.lift, x q]
  | _ => intro k q; rfl

/-- The rule that unfolds the constant `c`. -/
def unfolding (c : Nat) (us : List Nat) (T V : Expr) : Rule := ⟨us, .const c (us.map .param), V, T⟩

/-- The theory with one more constant `c`, of the type `T` and with the value `V`. -/
def _root_.Lanoda.Full.World.define (W : World) (c : Nat) (us : List Nat) (T V : Expr) : World where
  constants := W.constants.add c ⟨us, T, some V⟩
  rules r := W.rules r ∨ r = unfolding c us T V
  shapes := W.shapes

/-- A new definition keeps the theory sealed. -/
theorem Sealed.define (sw : Sealed W) {c T V t v} (hT : Sees (fun _ => none) 0 t T) (hV : Sees (fun _ => none) 0 v V) :
    Sealed (W.define c us T V) where
  constant := by
    intro d k h
    simp only [World.define, Env.add] at h
    split at h
    · cases h; exact fun n k => hT.shut n (Nat.zero_le k)
    · exact sw.constant h
  rule := by
    rintro r (h | rfl)
    · exact sw.rule h
    · exact ⟨fun _ _ => rfl, fun n k => hV.shut n (Nat.zero_le k), fun n k => hT.shut n (Nat.zero_le k)⟩
  shape := sw.shape

/-- A new definition keeps each judgment. -/
theorem Judge.define {c ps T V} (fresh : W.constants c = none) {ms G J} (h : Judge W ms G J) :
    Judge (W.define c ps T V) ms G J := by
  have up : ∀ {d k}, W.constants d = some k → (W.define c ps T V).constants d = some k := by
    intro d k h
    simp only [World.define, Env.add]
    split
    · subst d; rw [fresh] at h; cases h
    · exact h
  induction h with
  | bvar a => exact .bvar a
  | sort a => exact .sort a
  | const a b c => exact .const (up a) b c
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | conv _ _ x y => exact .conv x y
  | refl _ x => exact .refl x
  | symm _ x => exact .symm x
  | trans _ _ x y => exact .trans x y
  | sameSort a b c => exact .sameSort a b c
  | sameConst a b c d e => exact .sameConst (up a) b c d e
  | sameApp _ _ x y => exact .sameApp x y
  | sameLam _ _ x y => exact .sameLam x y
  | samePi _ _ x y => exact .samePi x y
  | sameConv _ _ x y => exact .sameConv x y
  | beta _ _ x y => exact .beta x y
  | zeta _ _ _ x y z => exact .zeta x y z
  | eta _ x => exact .eta x
  | irrelevant _ _ _ x y z => exact .irrelevant x y z
  | rule a b c => exact .rule (.inl a) b c
  | proj a b c d e _ g x => exact .proj a b c d e x g
  | sameProj a b c d e _ g x => exact .sameProj a b c d e x g
  | field a b c d e f g _ i x => exact .field a b c d e f g x i
  | record a b c d e _ x => exact .record a b c d e x

theorem assign_same : ∀ {ps : List Nat} {ls : List Level}, ps.Nodup → ps.length = ls.length →
    ps.map (assign ps ls) = ls
  | [], [], _, _ => rfl
  | p :: ps, l :: ls, nd, len => by
    obtain ⟨a, b⟩ := List.nodup_cons.1 nd
    simp only [List.map_cons, assign, if_true, List.cons.injEq, true_and]
    refine (List.map_congr_left fun q m => ?_).trans (assign_same b (by simpa using len))
    exact if_neg fun e : p = q => a (e.symm ▸ m)

/-- The new constant has its type, and it is equal to its value. -/
theorem defined {c T V ms G ls} (nd : us.Nodup) (len : ls.length = us.length) (sc : ∀ l ∈ ls, l.Scoped ms) :
    Judge (W.define c us T V) ms G (typed (.const c ls) (T.inst (assign us ls))) ∧
      Judge (W.define c us T V) ms G (same (.const c ls) (V.inst (assign us ls)) (T.inst (assign us ls))) := by
  refine ⟨.const (k := ⟨us, T, some V⟩) (by simp [World.define, Env.add]) len sc, ?_⟩
  have := Judge.rule (W := W.define c us T V) (us := ms) (G := G) (r := unfolding c us T V) (.inr rfl) len sc
  have e : us.map (Level.inst (assign us ls) ∘ Level.param) = ls := assign_same nd len.symm
  simpa only [unfolding, Expr.inst, List.map_map, e] using this

/-- What a checked definition, theorem, or opaque value means in the theory. -/
structure Accepted (W : World) (us : List Nat) (k : Int) (T V : Expr) : Prop where
  nodup : us.Nodup
  type : ∃ l, Judge W us [] (typed T (.sort l)) ∧ (k = 3 → l.Equiv .zero)
  value : Judge W us [] (typed V T)

/-- Each known constant in a statement has a meaning. -/
theorem statement_sees {N : Int → Int} (pos : ∀ k, 0 ≤ N k) {known S} (h : statement N known = some S) :
    ∃ z, Sees (fun _ => none) 0 S z := by
  have cst : ∀ {j : Nat} (k : Int) (ls), Sees (fun _ => none) j (.const (N k) ls) (.const (N k).toNat ls) := fun {j} k ls => by
    have := Sees.const (S := fun _ => none) (k := j) (N k).toNat ls
    rwa [Int.toNat_of_nonneg (pos k)] at this
  simp only [statement] at h
  repeat' split at h
  all_goals cases h
  all_goals
    simp only [identity, remainderBound, divisionByZero, divisorOfZero, divisorStep, quantified, equation, operation, successor, naturals]
    apply Exists.intro
    repeat' first
      | exact cst _ _
      | exact .var (by decide)
      | apply Sees.app
      | apply Sees.pi

/-- When a theorem has a known name, its type is equal to the statement for that name. -/
def Certified (W : World) (us : List Nat) (N : Int → Int) (known : Int) (T : Expr) : Prop := ∀ S, statement N known = some S →
  ∃ z l, Sees (fun _ => none) 0 S z ∧ Judge W us [] (same T z (.sort l))

/-- When the real function `check_declaration` ends for a definition, a theorem, or an opaque value, its type
and its value are correct in the theory. `Ended` says what is known about the final state.
`start` says that the state is correct after the first assignments. -/
theorem declaration_sound (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (ty : Tidy (typing sw inj uniq cons R e) us) (k0 : Maintains W us R)
    (un : HasUnits W us R) (rc : HasRecords W us R) (hh : HasHidden W us R) (cp : Computes R) (sg : HasSingles W us R)
    (qt : Quotients R)
    {nat : Nat} (nu : Numbering W R nat) (ca : Calculates W us R nat)
    (o : Open (typing sw inj uniq cons R e) (AllFields W)) {N : Int → Int} (pos : ∀ k, 0 ≤ N k) {n s} {c k : Int} {t v : Term} {x y : Expr}
    (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = k) (kind : k = 2 ∨ k = 3 ∨ k = 4)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t ∧
      Holds u (u.array "constantValue" c) v)
    (ct : Closes t) (cv : Closes v) (st : Sees (fun _ => none) 0 t x) (sv : Sees (fun _ => none) 0 v y)
    {K2 : State → Prop} (hop : k = 2 → ∀ m u z, Begun us s u → Accepted W us k x y → Calmly R u z →
      Runs Kernel.program m "certify_operation" [c] { z with scalar := set z.scalar "currentStage" 1 } fun _ z => K2 z) :
    Runs Kernel.program n "check_declaration" [] s fun _ z => Accepted W us k x y ∧ Ended R K2 k (s.array "nameKnown" c) z ∧
      (k = 3 → Certified W us N (s.array "nameKnown" c) x) := by
  have sort : ∀ {l}, TypedAt W us 1 t (.sort l) → Judge W us [] (typed x (.sort l)) := fun h => by
    obtain ⟨x', S, a, b, j⟩ := (h _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
    cases b
    rwa [a.unique st] at j
  have value : ∀ {A}, TypedAt W us 1 v A → ∃ X l, Sees (fun _ => none) 0 A X ∧ Judge W us [] (typed y X) ∧
      Judge W us [] (typed X (.sort l)) := fun h => by
    have g := h _ _ empty_standing ⟨_, sv⟩ fun q => absurd rfl q
    obtain ⟨y', X, a, b, j⟩ := g.has
    obtain ⟨l, X', S, p, q, r⟩ := g.type
    cases q
    rw [a.unique sv] at j
    rw [p.unique b] at r
    exact ⟨X, l, b, j, r⟩
  refine check_declaration_step k0.comparing (T := typing sw inj uniq cons R e) (checker_correct sw lw inj uniq cons R e ty k0 un rc hh cp sg qt nu ca o) en ek kind nm fresh start ct cv
    ⟨_, _, empty_standing, ⟨_, st⟩, fun q => absurd rfl q⟩ ⟨_, _, empty_standing, ⟨_, sv⟩, fun q => absurd rfl q⟩
    (fun tt tA => ?_) (fun S q tt => ?_) (fun tt q S e => ?_) (fun nd l A tt z tA same => ?_) hop
  · obtain ⟨X, l, a, _, b⟩ := value tA
    exact ⟨_, _, empty_standing, ⟨_, _, a, b⟩, ⟨_, _, st, sort tt⟩⟩
  · obtain ⟨z, hz⟩ := statement_sees pos q
    refine ⟨⟨_, _, empty_standing, ⟨z, hz⟩, fun q => absurd rfl q⟩, fun m tm => ?_⟩
    obtain ⟨z', S', a, b, j⟩ := (tm _ _ empty_standing ⟨_, hz⟩ fun q => absurd rfl q).has
    exact ⟨_, _, empty_standing, ⟨_, _, st, sort tt⟩, ⟨_, _, a, j⟩⟩
  · obtain ⟨z, hz⟩ := statement_sees pos e
    obtain ⟨al, m, tm⟩ := q S e
    obtain ⟨z', S', a, b, j⟩ := (tm _ _ empty_standing ⟨_, hz⟩ fun q => absurd rfl q).has
    exact ⟨z', _, a, (Alike.at sw cons al _ _ empty_standing _ _ _ st a (sort tt) ⟨_, j⟩).1⟩
  · obtain ⟨X, m, a, b, d⟩ := value tA
    have js := sort tt
    refine ⟨nd, ⟨l, js, z⟩, ?_⟩
    rcases same with rfl | same
    · rwa [a.unique st] at b
    · exact .conv b (Alike.at sw cons same _ _ empty_standing _ _ _ a st d ⟨_, js⟩).1

end Lanoda.Shell
