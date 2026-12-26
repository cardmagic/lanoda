import Lanoda.Shell.Evened
/-! The reduction of the recursors of an accepted group. In the theory with the new rules, a recursor with a constructor is equal to its reduct. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W V : World} {us vs : List Nat} {s : State}

theorem assign_params : ∀ {ps : List Nat} {ls : List Level}, ps.Nodup → ls.length = ps.length → (ps.map .param).map (Level.inst (assign ps ls)) = ls
  | [], [], _, _ => rfl
  | [], _ :: _, _, l => by simp at l
  | _ :: _, [], _, l => by simp at l
  | p :: ps, l :: ls, nd, len => by
    obtain ⟨a, b⟩ := List.nodup_cons.1 nd
    have ih := assign_params (ps := ps) (ls := ls) b (by simpa using len)
    simp only [List.map_cons, Level.inst, assign, ite_true]
    refine congrArg (l :: ·) (Eq.trans ?_ ih)
    simp only [List.map_map]
    refine List.map_congr_left fun q m => ?_
    have : p ≠ q := fun e => a (e ▸ m)
    simp [Level.inst, this]

theorem own_assign : ∀ (ps : List Nat) (n : Nat), assign ps (ps.map .param) n = .param n
  | [], _ => rfl
  | p :: ps, n => by
    simp only [List.map_cons, assign, own_assign ps n]
    split
    · next h => rw [h]
    · rfl

theorem level_own (ps : List Nat) : ∀ l : Level, l.inst (assign ps (ps.map .param)) = l
  | .zero => rfl
  | .succ a => congrArg Level.succ (level_own ps a)
  | .max a b => by simp only [Level.inst, level_own ps a, level_own ps b]
  | .imax a b => by simp only [Level.inst, level_own ps a, level_own ps b]
  | .param n => own_assign ps n

theorem expr_own (ps : List Nat) (e : Expr) : e.inst (assign ps (ps.map .param)) = e := by
  have l : Level.inst (assign ps (ps.map .param)) = id := funext (level_own ps)
  induction e <;> simp_all [Expr.inst]

/-- The recursor `q` with the constructor `k` is equal to its reduct, for all contexts, levels, and arguments. `N`, `n`, and `m` are the numbers of the
shared arguments, the indices, and the fields. `ps` and `us` are the universe parameters of the recursor and of the constructor. -/
def Contracts (V : World) (q k : Nat) (ps us : List Nat) (N n m : Nat) (right : Expr) : Prop :=
  ∀ {vs : List Nat} {ls ms : List Level} {G ks is as fs : List Expr} {C : Expr}, Separate V vs → Injective V vs → Unique V vs → Lanoda.Full.Sound V vs G →
    ls.length = ps.length → (∀ l ∈ ls, l.Scoped vs) → ms.length = us.length → (∀ l ∈ ms, l.Scoped vs) →
    ks.length = N → is.length = n → fs.length = m →
    Judge V vs G (typed (apps (.const q ls) (ks ++ is ++ [apps (.const k ms) (as ++ fs)])) C) →
    Judge V vs G (same (apps (.const q ls) (ks ++ is ++ [apps (.const k ms) (as ++ fs)])) (apps (right.inst (assign ps ls)) (ks ++ fs)) C)

theorem Grounded.contracts (founded : Founded V) {ps : List Nat} (n1 : ps.Nodup) (n2 : us.Nodup) {q k c np : Nat} {As Is Cs ws} {r : Rule} (rp : r.params = ps)
    (h : Grounded V ps q k c np (ps.map .param) (us.map .param) As Is Cs ws r.left) (rule : V.rules r) :
    Contracts V q k ps us As.length Is.length Cs.length r.right := by
  intro vs ls ms G ks is as fs C sep inj uniq sd e1 s1 e2 s2 l1 l2 l4 t
  have own : ∀ e : Expr, e.inst (assign ps (ps.map .param)) = e := expr_own ps
  have eq := Judge.rule (us := ps) (G := []) rule (ls := ps.map .param) (by simp [rp]) (by
    intro l m
    obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
    exact m')
  rw [rp, own, own, own] at eq
  have a : ∀ p ∈ ps, (assign ps ls p).Scoped vs := fun p m => assign_scoped e1 s1 m
  have b : ∀ p ∈ ps, (if p ∈ us then assign us ms p else .zero : Level).Scoped vs := fun p _ => by
    split
    · exact assign_scoped e2 s2 ‹_›
    · trivial
  have em : (us.map .param).map (Level.inst fun p => if p ∈ us then assign us ms p else .zero) = ms := by
    refine Eq.trans ?_ (assign_params n2 e2)
    simp only [List.map_map]
    refine List.map_congr_left fun p m => ?_
    simp [Level.inst, m]
  have red := h.reduce (g := assign ps ls) (h := fun p => if p ∈ us then assign us ms p else .zero) (vs := vs) (G := G) sep founded.tight founded.tame
    (founded.lawful ps) .nil (founded.lawful vs) inj uniq a b ⟨_, eq⟩ sd (ks := ks) (is := is) (ps := as) (fs := fs) (C := C) l1 l2 l4
  rw [assign_params n1 e1, em] at red
  exact red t

theorem founded_computes : ∀ {rs : List Rule} {W : World}, Founded W → (∀ d, W.shapes d = none) → (∀ r ∈ rs, Evenly W r) →
    Founded (W.computes rs) ∧ ∀ d, (W.computes rs).shapes d = none
  | [], _, fd, no, _ => ⟨fd, no⟩
  | r :: rs, W, fd, no, b => by
    have e := b r (List.mem_cons_self ..)
    exact founded_computes (rs := rs) (W := W.compute r) ⟨fd.tame.compute e, Sealed.compute fd.tight e, fun _ => Lawful.compute fd.tame fd.lawful e (projective_none no)⟩ no
      fun q m => (b q (List.mem_cons_of_mem _ m)).larger (smaller_compute r)

/-- Each theory that accepted declarations build is ready for the next declaration. This is not an assumption. -/
theorem Assembled.founded (h : Assembled W) : Founded W ∧ ∀ d, W.shapes d = none := by
  induction h with
  | bare => exact ⟨bare_founded, fun _ => rfl⟩
  | define _ fresh a st sv ih => exact ⟨ih.1.define_plain ih.2 fresh a st sv, ih.2⟩
  | declare _ fresh j st ih => exact ⟨Founded.declare ih.1 fresh j st fun _ => projective_none ih.2, ih.2⟩
  | recur _ el ih =>
    refine founded_computes ih.1 ih.2 fun r m => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact (el.good x hx).even

/-- The properties of the type theory that stay as assumptions, without `Firing`. -/
structure Basis (W : World) : Prop where
  injective : ∀ us, Injective W us
  unique : ∀ us, Unique W us
  conservative : ∀ us, Conservative W us
  separate : ∀ us, Separate W us

/-- `Firing` is a result of the other properties. Thus `Regularity` has no assumption about the reduction of recursors. -/
theorem Basis.firing (h : Basis W) (as : Assembled W) (vs : List Nat) : Firing W vs := by
  intro q j F np ps us As Is Cs es r n1 n2 rp ru g ls ms G ks is as' fs C
  exact g.contracts as.founded.1 n1 n2 rp ru (h.separate vs) (h.injective vs) (h.unique vs)

theorem Basis.regularity (h : Basis W) (as : Assembled W) : Regularity W := ⟨h.injective, h.unique, h.conservative, h.firing as⟩

/-- Soundness for a file from its first declaration, from the properties in `Basis` only. -/
theorem file_sound_basis (basis : ∀ W, Assembled W → Basis W) {W s w} (f : Filed bare s) (p : Passes bare s W w) : WellTyped W :=
  whole_file_sound (fun V as => (basis V as).regularity as) f p

/-- When the kernel accepts a group whose earlier families have no parameters, the theory with the new rules is correct. In this theory, a recursor of the group with a
constructor of its family is equal to its reduct. The reduct starts with the value of the rule in the file. -/
theorem group_contracts (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V)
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
    Runs program n "check_declaration" [] s fun _ _ => ∃ rule : Nat → Nat → Rule,
      let U := V.computes ((List.range types).flatMap fun j => (List.range (number j)).map (rule j))
      Definitional U ∧ ∀ j i, j < types → i < number j → ∃ i0, i0 < types ∧ RuleOf V us (params 0) s (recursor i0) (maker j i) i (rule j i) ∧
        ∃ N n m, Sized s (recursor i0) i N n m ∧ Contracts U (recursor i0) (maker j i) (params 0) us N n m (rule j i).right := by
  intro V
  refine Runs.next ((recursors_theory as df reg f g b (by omega) one fresh apart new lone stocked current counts size recursors ml rl rk).mono fun _ _ h => h)
    fun ⟨av, _, gt, inc, alike, rst⟩ => ?_
  refine (group_computes as df reg apartness f g b room one fresh apart new lone stocked current counts size recursors ml rl rk rv).mono fun _ _ ⟨rule, _, _, all, du⟩ => ?_
  refine ⟨rule, du, fun j i hj hi => ?_⟩
  obtain ⟨_, i0, hi0, ro, _, np, As, Is, Cs, es, gr, sz, _⟩ := all j i hj hi
  have inert : Inert (V.computes ((List.range types).flatMap fun j => (List.range (number j)).map (rule j))) (name j) := by
    intro r hr
    rcases computes_only hr with h | m
    · exact ((as.rooted.2.fresh (V := V) (fun _ h => families_rules (declares_rules (declares_rules h))) (fresh j hj)).1) r h
    · obtain ⟨j', hj', m⟩ := List.mem_flatMap.1 m
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 m
      obtain ⟨_, i1, hi1, _, _, _, _, _, _, _, gr', _⟩ := all j' i' (List.mem_range.1 hj') (List.mem_range.1 hi')
      refine ⟨_, gr'.head, fun q => ?_⟩
      have k1 := (rk.facts i1 hi1).1
      have k2 := (b.family j hj).1
      rw [q, k2] at k1
      exact absurd k1 (by decide)
  obtain ⟨t, en, _⟩ := rk.entries 0 (by omega)
  have par : (rule j i).params = params 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := ro
    exact h
  exact ⟨i0, hi0, ro, _, _, _, sz, (gr.larger smaller_computes inert).contracts du.founded en.nodup gt.nodup par
    (computes_rule (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩))⟩
end Lanoda.Shell
