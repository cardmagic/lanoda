import Lanoda.Shell.Sound
import Lanoda.Shell.Levelwise
/-! Earlier recursors in the tables of the kernel, and their rules in the theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat}

/-- The constant at the head of the left side of a rule, below the binders. -/
def leftHead : Expr → Option Nat
  | .const c _ => some c
  | .app f _ => leftHead f
  | .lam _ b => leftHead b
  | _ => none

/-- No rule computes the constant `c`. A family of an inductive type is such a constant. -/
def Inert (W : World) (c : Nat) : Prop := ∀ r, W.rules r → ∃ d, leftHead r.left = some d ∧ d ≠ c

/-- The product type with the domains `As`. The first domain is the outer one. -/
def pis : List Expr → Expr → Expr
  | [], y => y
  | A :: As, y => .pi A (pis As y)

/-- The function with the domains `As`. The first domain is the outer one. -/
def funs : List Expr → Expr → Expr
  | [], y => y
  | A :: As, y => .lam A (funs As y)

/-- The last `n` variables of the context. The first element is the oldest variable. -/
def slots : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: slots n

/-- The facts about a recursor `q` and a constructor `k` of the family `c` in the empty context. The names agree with `Reducible`. -/
structure Grounded (W : World) (us : List Nat) (q k c np : Nat) (lq lk : List Level) (As Is Cs ws : List Expr) (left : Expr) : Prop where
  few : np ≤ As.length
  inert : Inert W c
  recursor : ∃ E, Judge W us [] (typed (.const q lq) (pis (As ++ Is ++ [apps (.const c lk) ((slots (As.length + Is.length)).take np ++ (slots (As.length + Is.length)).drop As.length)]) E))
  maker : ∃ X, Judge W us [] (typed (funs As (apps (.const k lk) ((slots As.length).take np))) (pis As (pis Cs X)))
  major : Judge W us [] (typed (funs (As ++ Cs) (apps (.const k lk) ((slots (As.length + Cs.length)).take np ++ (slots (As.length + Cs.length)).drop As.length)))
    (pis (As ++ Cs) (apps (.const c lk) ((slots (As.length + Cs.length)).take np ++ ws))))
  general : ∃ (Ps Cs' ws' : List Expr), Ps.length = np ∧ Cs'.length = Cs.length ∧
    Judge W us [] (typed (.const k lk) (pis (Ps ++ Cs') (apps (.const c lk) ((slots (np + Cs.length)).take np ++ ws'))))
  indices : ws.length = Is.length
  shape : left = funs (As ++ Cs) (apps (.const q lq) ((slots (As.length + Cs.length)).take As.length ++ ws ++
    [apps (.const k lk) ((slots (As.length + Cs.length)).take np ++ (slots (As.length + Cs.length)).drop As.length)]))

/-- In the theory, the recursor `q` with the constructor `k` is equal to its reduct, for all contexts, levels, and arguments. `N`, `n`, and `m` are the numbers
of the shared arguments, the indices, and the fields. `ps` and `us` are the universe parameters of the recursor and of the constructor. -/
def Fires (W : World) (vs : List Nat) (q k : Nat) (ps us : List Nat) (N n m : Nat) (right : Expr) : Prop :=
  ∀ {ls ms : List Level} {G ks is as fs : List Expr} {C : Expr}, Lanoda.Full.Sound W vs G →
    ls.length = ps.length → (∀ l ∈ ls, l.Scoped vs) → ms.length = us.length → (∀ l ∈ ms, l.Scoped vs) →
    ks.length = N → is.length = n → fs.length = m →
    Judge W vs G (typed (apps (.const q ls) (ks ++ is ++ [apps (.const k ms) (as ++ fs)])) C) →
    Judge W vs G (same (apps (.const q ls) (ks ++ is ++ [apps (.const k ms) (as ++ fs)])) (apps (right.inst (assign ps ls)) (ks ++ fs)) C)

/-- Each rule of the theory that has the form of a recursor rule fires. This is a property of the theory, and not of the kernel. `Contracts.lean` proves it
for a definitional theory from `Separate`, `Injective`, and `Unique`. -/
def Firing (W : World) (vs : List Nat) : Prop := ∀ {q j F np : Nat} {ps us : List Nat} {As Is Cs es : List Expr} {r : Rule}, ps.Nodup → us.Nodup → r.params = ps →
  W.rules r → Grounded W ps q j F np (ps.map .param) (us.map .param) As Is Cs es r.left → Fires W vs q j ps us As.length Is.length Cs.length r.right

/-- The rule for the constructor `k` in the table of the recursor `c` is a rule of the theory. -/
def Backed (W : World) (s : State) (c k : Int) : Prop :=
  ∃ (q j F np : Nat) (ps us : List Nat) (As Is Cs es : List Expr) (left right type : Expr) (v : Term), c = q ∧ k = j ∧ RuleEntry s c k Cs.length ps v ∧
    Sees (fun _ => none) 0 v right ∧ s.array "recursorParameters" c + s.array "recursorMotives" c + s.array "recursorMinors" c = As.length ∧
    s.array "recursorIndices" c = Is.length ∧ us.Nodup ∧ W.rules ⟨ps, left, right, type⟩ ∧ W.constants F ≠ none ∧
    Grounded W ps q j F np (ps.map .param) (us.map .param) As Is Cs es left

theorem Grounded.larger (b : Smaller W V) {q k c np : Nat} {lq lk As Is Cs ws left} (inert : Inert V c)
    (h : Grounded W us q k c np lq lk As Is Cs ws left) : Grounded V us q k c np lq lk As Is Cs ws left where
  few := h.few
  inert := inert
  recursor := let ⟨E, r⟩ := h.recursor; ⟨E, Judge.larger b r⟩
  maker := let ⟨E, r⟩ := h.maker; ⟨E, Judge.larger b r⟩
  major := Judge.larger b h.major
  general := let ⟨Ps, Cs', ws', x, y, r⟩ := h.general; ⟨Ps, Cs', ws', x, y, Judge.larger b r⟩
  indices := h.indices
  shape := h.shape

/-- The left side of a recursor rule is not a constant alone. Thus the rule of a definition is not a recursor rule. -/
theorem Grounded.compound {us : List Nat} {q k c np : Nat} {lq lk As Is Cs ws left} (h : Grounded W us q k c np lq lk As Is Cs ws left) (d : Nat) (ls : List Level) :
    left ≠ .const d ls := by
  rw [h.shape]
  cases As ++ Cs with
  | nil => simp only [funs, apps_snoc]; intro e; cases e
  | cons _ _ => intro e; cases e

/-- A larger theory keeps the rules, when it does not compute a constant that the smaller theory does not compute. -/
theorem Backed.larger {V : World} (b : Smaller W V) (quiet : ∀ F, W.constants F ≠ none → Inert W F → Inert V F) {s : State} {c k} (h : Backed W s c k) :
    Backed V s c k := by
  obtain ⟨q, j, F, np, ps, us, As, Is, Cs, es, left, right, type, v, e1, e2, en, sv, n1, n2, nd, ru, kn, gr⟩ := h
  refine ⟨q, j, F, np, ps, us, As, Is, Cs, es, left, right, type, v, e1, e2, en, sv, n1, n2, nd, b.rules ru, fun e => ?_, gr.larger b (quiet F kn gr.inert)⟩
  cases h : W.constants F with
  | none => exact kn h
  | some x => rw [b.constants h] at e; cases e

/-- The arrays that `Ruled` and `Backed` read. -/
def ruledNames : List String := ["constantKind", "constantJob", "constantLevels", "constructorIndex", "recursorRuleCount", "recursorRuleStart", "ruleConstructor", "ruleFields",
  "ruleValue", "recursorParameters", "recursorMotives", "recursorMinors", "recursorIndices"]

theorem Ruled.back {s t : State} {c k} (h : Ruled t c k) (ar : ∀ a ∈ ruledNames, t.array a = s.array a)
    (cd : t.scalar "currentDeclaration" = s.scalar "currentDeclaration") : Ruled s c k := by
  obtain ⟨a, b, c', d, e⟩ := h
  simp only [rulePlace] at e
  rw [ar _ (by decide)] at a b c' d
  rw [ar _ (by decide)] at d
  rw [ar "ruleConstructor" (by decide), ar "recursorRuleStart" (by decide), ar "constructorIndex" (by decide)] at e
  rw [cd] at b
  exact ⟨a, b, c', d, e⟩

theorem Backed.same {s t : State} {c k} (h : Backed W s c k) (g : Grow s t) (ar : ∀ a ∈ ruledNames, t.array a = s.array a) : Backed W t c k := by
  obtain ⟨q, j, F, np, ps, us, As, Is, Cs, es, left, right, type, v, e1, e2, en, sv, n1, n2, r⟩ := h
  have pl : rulePlace t c k = rulePlace s c k := by simp only [rulePlace]; rw [ar "recursorRuleStart" (by decide), ar "constructorIndex" (by decide)]
  refine ⟨q, j, F, np, ps, us, As, Is, Cs, es, left, right, type, v, e1, e2, ⟨?_, en.small, ?_, en.nodup, ?_, en.closes⟩, sv, ?_, ?_, r⟩
  · rw [pl, ar _ (by decide)]; exact en.width
  · rw [ar _ (by decide)]; exact en.names.grow g
  · rw [pl, ar _ (by decide)]; exact g.holds en.value
  · rw [ar _ (by decide), ar _ (by decide), ar _ (by decide)]; exact n1
  · rw [ar _ (by decide)]; exact n2

theorem SeesAll.split {S : Scope} : ∀ {as bs : List Term} {es}, SeesAll S (as ++ bs) es → ∃ e1 e2, es = e1 ++ e2 ∧ SeesAll S as e1 ∧ SeesAll S bs e2
  | [], _, es, h => ⟨[], es, rfl, .nil, h⟩
  | _ :: _, _, _, .cons a h => by
    obtain ⟨e1, e2, rfl, x, y⟩ := SeesAll.split h
    exact ⟨_ :: e1, e2, rfl, .cons a x, y⟩

theorem Alikened.apps : ∀ {as : List Expr} {f g : Expr}, Alikened f g → Alikened (Lanoda.Full.apps f as) (Lanoda.Full.apps g as)
  | [], _, _, h => h
  | _ :: as, _, _, h => Alikened.apps (as := as) (.app h (.refl _))

/-- The reduction of the kernel for a rule that is correct in the theory. -/
theorem Backed.reduces (sw : Sealed W) (lw : Lawful W us) (uniq : Unique W us) (fire : Firing W us) {s : State} {c k} (h : Backed W s c k) : ∃ count ps v, RuleEntry s c k count ps v ∧
    ∀ ls ms (is ks fs qs : List Term) m,
      s.array "recursorParameters" c + s.array "recursorMotives" c + s.array "recursorMinors" c = ks.length →
      s.array "recursorIndices" c = is.length → fs.length = count → Like m (v.instLevels (assign ps ls)) →
      Equal W us (Shell.applied (.const c ls) (Shell.applied (.const k ms) (fs ++ qs) :: (is ++ ks))) (Shell.applied m (fs ++ ks)) := by
  obtain ⟨q, j, F, np, ps, us', As, Is, Cs, es, left, right, type, v, rfl, rfl, en, sv, n1, n2, nd, ru, _, gr⟩ := h
  have fires := @fire _ _ _ _ _ _ _ _ _ _ _ en.nodup nd rfl ru gr
  refine ⟨_, ps, v, en, fun ls ms is ks fs qs m l1 l2 l3 lk S G ag x T sx tx => ?_⟩
  obtain ⟨a, xs, ea, rfl, all⟩ := sx.spine
  obtain rfl : q = a := by exact_mod_cast ea
  rw [show (Shell.applied (.const (j : Int) ms) (fs ++ qs) :: (is ++ ks)).reverse = (ks.reverse ++ is.reverse) ++ [Shell.applied (.const (j : Int) ms) (fs ++ qs)] by simp] at all
  obtain ⟨xs, zs, rfl, all, last⟩ := all.split
  obtain ⟨eks, eis, rfl, sk, si⟩ := all.split
  obtain ⟨z, rfl, sz⟩ : ∃ z, zs = [z] ∧ Sees S 0 (Shell.applied (.const (j : Int) ms) (fs ++ qs)) z := by
    cases last with
    | cons a r => cases r; exact ⟨_, rfl, a⟩
  obtain ⟨b, ys, eb, rfl, inner⟩ := sz.spine
  obtain rfl : j = b := by exact_mod_cast eb
  rw [List.reverse_append] at inner
  obtain ⟨eas, efs, rfl, _, sf⟩ := inner.split
  have k1 := sk.length
  have k2 := si.length
  have k3 := sf.length
  simp only [List.length_reverse] at k1 k2 k3
  obtain ⟨_, hq⟩ := apps_head tx
  obtain ⟨c1, kn1, len1, sc1⟩ := const_inv hq
  obtain ⟨_, gq⟩ := gr.recursor
  obtain ⟨c2, kn2, len2, _⟩ := const_inv gq
  cases kn1.symm.trans kn2
  have tz := tx
  rw [apps_snoc] at tz
  obtain ⟨_, _, _, tz, _⟩ := app_inv tz
  obtain ⟨_, hj⟩ := apps_head tz
  obtain ⟨c3, kn3, len3, sc3⟩ := const_inv hj
  obtain ⟨_, _, _, _, _, gj⟩ := gr.general
  obtain ⟨c4, kn4, len4, _⟩ := const_inv gj
  cases kn3.symm.trans kn4
  simp only [List.length_map] at len2 len4
  have red := fires ag.2.1 (len1.trans len2.symm) sc1 (len3.trans len4.symm) sc3 (by omega) (by omega) (by omega) tx
  obtain ⟨y, sy, al⟩ := lk.sees (sv.instLevels (assign ps ls)).widen
  have body := (sk.append sf).apply sy
  simp only [List.reverse_append, List.reverse_reverse] at body
  obtain ⟨j1, j2, _⟩ := red.regular sw lw ag.2.1
  have eq := Judge.alikened sw lw j2 ag.2.1 rfl (Alikened.apps (as := eks ++ efs) al)
  obtain ⟨_, ty, _⟩ := eq.regular sw lw ag.2.1
  exact ⟨_, body, .of uniq ag.2.1 fun _ => ⟨j1, ty, .trans red eq⟩⟩
end Lanoda.Shell
