import Lanoda.Shell.Computed
/-! The kernel opens the type of a recursive field two times: for the minor premise and for the rule. The two results agree in the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

theorem pis_snoc (A y) : ∀ As, pis (As ++ [A]) y = pis As (.pi A y)
  | [] => rfl
  | B :: As => congrArg (Expr.pi B) (pis_snoc A y As)

/-- The variables `Is` come after the scope `S`, with the numbers from `L`. Their types in the theory are `As`. The numbers of the scope can have a gap
before `L`. -/
inductive Lays (W : World) (us : List Nat) (S : Scope) (G : List Expr) (L : Nat) : List Term → List Expr → Scope → List Expr → Prop
  | nil : Lays W us S G L [] [] S G
  | snoc {Is As S' G' D A l} : Lays W us S G L Is As S' G' → D.top ≤ L + Is.length → Sees S' 0 D A → Judge W us G' (typed A (.sort l)) →
      Lays W us S G L (Is ++ [D]) (As ++ [A]) (S'.push (L + Is.length) D) (A :: G')

theorem Lays.length {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : As.length = Is.length := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem Lays.context {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : G' = As.reverse ++ G := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem Lays.standing (sw : Sealed W) {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') (st : Standing W us S G) : Standing W us S' G' := by
  induction h with
  | nil => exact st
  | snoc _ lo sD kD ih => exact ih.push sw lo sD kD

theorem Lays.none {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') (no : ∀ n, L ≤ n → S n = none) : ∀ n, L + Is.length ≤ n → S' n = none := by
  cases h with
  | nil => simpa using no
  | @snoc Is As S' G' D A l _ _ _ _ =>
    intro n q
    simp only [List.length_append, List.length_singleton] at q
    have q1 : ¬n = L + Is.length := by omega
    have q2 : ¬n < L + Is.length := by omega
    simp [Scope.push, q1, q2]

/-- Equal results make equal products. -/
theorem Lays.fold {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {y z l}, Judge W us G' (same y z (.sort l)) →
    ∃ m, Judge W us G (same (pis As y) (pis As z) (.sort m)) := by
  induction h with
  | nil => exact fun e => ⟨_, e⟩
  | snoc _ _ _ kD ih =>
    intro y z l e
    simp only [pis_snoc]
    exact ih (.samePi (.refl kD) e)

/-- One more binder of a type that the kernel opens. -/
theorem Lays.next (sw : Sealed W) (me : Meant W us R) {S G L Is As S' G' D b m x y i} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = Option.none)
    (bd : Lays W us S G L Is As S' G') (w : Sees S' 0 (.pi D b) y) (ky : Judge W us G' (typed y (.sort i))) (e : Types W us G x (pis As y))
    (q : R (b.fill [.free (L + Is.length) D] 0) m) :
    ∃ A S2 z c, Lays W us S G L (Is ++ [D]) (As ++ [A]) S2 (A :: G') ∧ Sees S2 0 m z ∧ Judge W us (A :: G') (typed z (.sort c)) ∧ Types W us G x (pis (As ++ [A]) z) := by
  have st' := bd.standing sw st
  have tp := w.top (L := L + Is.length) st'.1 (bd.none no)
  simp only [Term.top] at tp
  obtain ⟨A, B, rfl, sA, sB⟩ := w.of_pi
  obtain ⟨a, c, kA, kB⟩ := pi_inv ky
  have bd' := bd.snoc (by omega) sA kA
  have wB := sB.open (L := L + Is.length) (D := D) (by omega) rfl
  obtain ⟨z, w', s⟩ := (show Equal W us _ _ by rw [← me.rel]; exact q) _ _ (bd'.standing sw st) B _ wB kB
  obtain ⟨n, f⟩ := bd'.fold (s _ kB).2
  exact ⟨A, _, z, c, bd', w', (s _ kB).1, by simp only [pis_snoc] at f ⊢; exact e.step f⟩

/-- The kernel opens the type `D`. In the theory, `D` is equal to the product of the opened variables and the result. -/
theorem Positive.unfold (sw : Sealed W) (me : Meant W us R) {C S G L D Is m x l} (st : Standing W us S G) (no : ∀ n, L ≤ n → S n = none)
    (v : Sees S 0 D x) (k : Judge W us G (typed x (.sort l))) (p : Positive R C L D Is m) :
    ∃ As S' G' y i, Lays W us S G L Is As S' G' ∧ Sees S' 0 m y ∧ Judge W us G' (typed y (.sort i)) ∧ Types W us G x (pis As y) := by
  induction p with
  | nil _ q =>
    obtain ⟨y, w, s⟩ := (show Equal W us _ _ by rw [← me.rel]; exact q) S G st x _ v k
    exact ⟨[], S, G, y, _, .nil, w, (s _ k).1, .step (.refl _) (s _ k).2⟩
  | snoc _ _ q _ ih =>
    obtain ⟨As, S', G', y, i, bd, w, ky, e⟩ := ih
    obtain ⟨A, S2, z, c, a, b, c', d⟩ := bd.next sw me st no w ky e q
    exact ⟨_, _, _, z, c, a, b, c', d⟩

/-- The kernel opens only binders without the group. -/
theorem Positive.domains {C : Int → Prop} {L D Is m} (p : Positive R C L D Is m) : ∀ E ∈ Is, ¬E.Mentions C := by
  induction p with
  | nil => simp
  | snoc _ n _ _ ih =>
    intro E h
    rcases List.mem_append.1 h with h | h
    · exact ih E h
    · obtain rfl := List.mem_singleton.1 h; exact n

/-- When no domain and no result uses a constant, the product does not use it. -/
theorem Lays.clean {N : Nat → Prop} {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') (no : ∀ {S : Scope} {t z}, t ∈ Is → Sees S 0 t z → ¬z.Uses N) :
    ∀ {y}, ¬y.Uses N → ¬(pis As y).Uses N := by
  induction h with
  | nil => exact id
  | snoc _ _ sD _ ih =>
    intro y ny
    rw [pis_snoc]
    refine ih (fun m => no (List.mem_append_left _ m)) ?_
    rintro (q | q)
    · exact no (List.mem_append_right _ (List.mem_singleton_self _)) sD q
    · exact ny q

/-- Equal products with results in families have the same number of domains. The families are the same, and their arguments are equal. The second
context can replace the first context. -/
theorem fold_agrees (sep : Separate W us) (inj : Injective W us) {c d : Nat} (nc : Inert W c) (nd : Inert W d) {ls ks} :
    ∀ {As Bs : List Expr} {G : List Expr} {as bs : List Expr}, Lanoda.Full.Sound W us G → Lanoda.Full.Sound W us (As.reverse ++ G) →
      (∃ l, Judge W us (As.reverse ++ G) (typed (apps (.const c ls) as) (.sort l))) →
      Types W us G (pis As (apps (.const c ls) as)) (pis Bs (apps (.const d ks) bs)) →
      As.length = Bs.length ∧ c = d ∧ Matching W us (As.reverse ++ G) as bs ∧
        Types W us (As.reverse ++ G) (apps (.const c ls) as) (apps (.const d ks) bs)
  | [], [], _, _, _, sd, _, ⟨_, k⟩, e => by
    obtain ⟨a, _, b⟩ := sep.family sd nc nd k e
    exact ⟨rfl, a, b, e⟩
  | [], _ :: _, _, _, _, sd, _, _, e => (sep.product sd nc e.symm).elim
  | _ :: _, [], _, _, _, sd, _, _, e => (sep.product sd nd e).elim
  | A :: As, B :: Bs, G, as, bs, sd, sd', k, e => by
    obtain ⟨_, e⟩ := inj sd e
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at sd' k ⊢
    have tail : ∀ {Xs : List Expr}, Lanoda.Full.Sound W us (Xs ++ A :: G) → Lanoda.Full.Sound W us (A :: G) := by
      intro Xs h
      induction Xs with
      | nil => exact h
      | cons _ _ ih => cases h with | cons h _ => exact ih h
    obtain ⟨a, b, m, t⟩ := fold_agrees sep inj nc nd (tail sd') sd' k e
    exact ⟨by simp [a], b, m, t⟩

/-- Equal domains and equal codomains make equal products. -/
theorem Types.product (sw : Sealed W) (lw : Lawful W us) {G A B X Y i j} (sd : Lanoda.Full.Sound W us G) (a : Types W us G A B) (kA : Judge W us G (typed A (.sort i)))
    (x : Types W us (A :: G) X Y) (kX : Judge W us (A :: G) (typed X (.sort j))) : Types W us G (.pi A X) (.pi B Y) := by
  have first : Types W us G (.pi A X) (.pi A Y) := by
    clear kX
    induction x with
    | refl => exact .refl _
    | step _ s ih => exact ih.step (.samePi (.refl kA) s)
  have kY : ∃ k, Judge W us (A :: G) (typed Y (.sort k)) := by
    cases x with
    | refl => exact ⟨_, kX⟩
    | step _ s => exact ⟨_, (s.regular sw lw (sd.cons kA)).2.1⟩
  obtain ⟨k, kY⟩ := kY
  refine first.trans ?_
  clear first x
  have go : ∀ {C}, Types W us G A C → Types W us G (.pi A Y) (.pi C Y) ∧ Judge W us (C :: G) (typed Y (.sort k)) := by
    intro C h
    induction h with
    | refl => exact ⟨.refl _, kY⟩
    | step _ s ih => exact ⟨ih.1.step (.samePi s (.refl ih.2)), Judge.swaps sw ih.2 (.swap .refl s.symm)⟩
  exact (go a).1

/-- When two products are equal and have the same number of domains, equal types can replace their results. -/
theorem fold_replace (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) : ∀ {As Bs : List Expr} {G : List Expr} {y z y' z' : Expr} {l : Level},
    Lanoda.Full.Sound W us G → As.length = Bs.length → Types W us G (pis As y) (pis Bs z) → (∃ m, Judge W us G (typed (pis As y') (.sort m))) →
      Judge W us (As.reverse ++ G) (same y' z' (.sort l)) → Types W us G (pis As y') (pis Bs z')
  | [], [], _, _, _, _, _, _, _, _, _, _, s => .step (.refl _) s
  | [], _ :: _, _, _, _, _, _, _, _, q, _, _, _ => by simp at q
  | _ :: _, [], _, _, _, _, _, _, _, q, _, _, _ => by simp at q
  | A :: As, B :: Bs, G, _, _, _, _, _, sd, q, e, ⟨_, k⟩, s => by
    obtain ⟨a, e⟩ := inj sd e
    obtain ⟨_, _, kA, kX⟩ := pi_inv k
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at s
    exact Types.product sw lw sd a kA (fold_replace sw lw inj (sd.cons kA) (by simpa using q) e ⟨_, kX⟩ s) kX

theorem funs_snoc (A y) : ∀ As, funs (As ++ [A]) y = funs As (.lam A y)
  | [] => rfl
  | B :: As => congrArg (Expr.lam B) (funs_snoc A y As)

theorem Lays.function {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {y z}, Judge W us G' (typed y z) → Judge W us G (typed (funs As y) (pis As z)) := by
  induction h with
  | nil => exact id
  | snoc _ _ _ kD ih =>
    intro y z k
    simp only [pis_snoc, funs_snoc]
    exact ih (.lam kD k)

theorem Lays.product {S G L Is As S' G'} (h : Lays W us S G L Is As S' G') : ∀ {y l}, Judge W us G' (typed y (.sort l)) → ∃ m, Judge W us G (typed (pis As y) (.sort m)) := by
  induction h with
  | nil => exact fun k => ⟨_, k⟩
  | snoc _ _ _ kD ih =>
    intro y l k
    simp only [pis_snoc]
    exact ih (.pi kD k)

/-- A recursive call has the type of its induction hypothesis. The kernel opened the type of the field two times, with the domains `As` and `Bs`. The call
has the type `motive as x` below the domains `As`, and the hypothesis is `motive bs x` below the domains `Bs`. -/
theorem call_fits (sep : Separate W us) (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us) (uniq : Unique W us) {c d : Nat} (nc : Inert W c) (nd : Inert W d)
    {S G L Is As S' G' Bs ls ks ps qs as bs f x v l} (sd : Lanoda.Full.Sound W us G) (sd' : Lanoda.Full.Sound W us G') (b : Lays W us S G L Is As S' G') (len : ps.length = qs.length)
    (k : ∃ i, Judge W us G' (typed (apps (.const c ls) (ps ++ as)) (.sort i)))
    (e : Types W us G (pis As (apps (.const c ls) (ps ++ as))) (pis Bs (apps (.const d ks) (qs ++ bs))))
    (kv : Judge W us G' (typed v (apps f (as ++ [x])))) (kt : Judge W us G' (typed (apps f (as ++ [x])) (.sort l))) :
    c = d ∧ Judge W us G (typed (funs As v) (pis Bs (apps f (bs ++ [x])))) := by
  have cx := b.context
  subst cx
  obtain ⟨la, rfl, m, _⟩ := fold_agrees sep inj nc nd sd sd' k e
  refine ⟨rfl, (fold_replace (l := l) sw lw inj sd la e (b.product kt) ?_).typed (b.function kv)⟩
  exact Matching.motive sw lw inj uniq sd' len m kt

theorem computes_only : ∀ {rs : List Rule} {W : World} {r}, (W.computes rs).rules r → W.rules r ∨ r ∈ rs
  | [], _, _, h => .inl h
  | q :: rs, W, r, h => by
    rcases computes_only (rs := rs) (W := W.compute q) h with (h | rfl) | h
    · exact .inl h
    · exact .inr (List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem head_apps {q : Nat} : ∀ {es : List Expr} {f : Expr}, leftHead f = some q → leftHead (apps f es) = some q
  | [], _, h => h
  | e :: es, f, h => head_apps (es := es) (f := .app f e) h

theorem head_funs {q : Nat} {b : Expr} (h : leftHead b = some q) : ∀ Bs : List Expr, leftHead (funs Bs b) = some q
  | [] => h
  | _ :: Bs => head_funs h Bs

theorem Grounded.head {q k c np : Nat} {lq lk As Is Cs ws left} (h : Grounded W us q k c np lq lk As Is Cs ws left) : leftHead left = some q := by
  rw [h.shape]
  exact head_funs (head_apps rfl) _
end Lanoda.Shell
