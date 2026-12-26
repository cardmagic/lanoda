import Lanoda.Shell.Contracts
/-! The rules of an accepted group satisfy the strict condition for computation rules. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W V : World} {us vs : List Nat} {s : State}

/-- A rule of a theory does not contain a name that is new in the theory. -/
theorem rule_known (df : Definitional W) {r : Rule} (h : W.rules r) {c : Nat} (new : W.constants c = none) : ¬r.left.Uses (· = c) := by
  obtain ⟨k, _⟩ := (df.founded.lawful r.params).rule h (ls := r.params.map .param) (by simp) (by
    intro l m
    obtain ⟨n, m', rfl⟩ := List.mem_map.1 m
    exact m')
  rw [expr_own] at k
  exact Judge.known df.shapes new k rfl

/-- The constructors of a group have different places when they have different names. -/
theorem maker_place {types : Nat} {number : Nat → Nat} {maker : Nat → Nat → Nat} {form : Nat → Nat → Expr} (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    {j i i' : Nat} (hj : j < types) (hi : i < number j) (hi' : i' < number j) (e : maker j i = maker j i') : i = i' := by
  have shape : (makerList types number maker form).map Prod.fst = (List.range types).flatMap fun j => (List.range (number j)).map (maker j) := by
    simp [makerList, List.map_flatMap, List.map_map, Function.comp_def]
  rw [shape] at apart
  have one := (List.pairwise_flatMap.1 apart).1 j (List.mem_range.2 hj)
  have far : ∀ a b, a < b → b < number j → maker j a ≠ maker j b := fun a b lt hb => by
    have := List.pairwise_iff_getElem.1 one a b (by simp; omega) (by simpa using hb) lt
    simpa using this
  rcases Nat.lt_trichotomy i i' with lt | rfl | lt
  · exact absurd e (far _ _ lt hi')
  · rfl
  · exact absurd e.symm (far _ _ lt hi)

/-- The case `x` is the case of the constructor `i` of the family `j`. -/
structure CaseOf (V : World) (us ps : List Nat) (s : State) (types : Nat) (number : Nat → Nat) (recursor : Nat → Nat) (maker : Nat → Nat → Nat) (name : Nat → Nat) (j i : Nat) (x : Case) : Prop where
  maker : x.maker = maker j i
  family : x.family = name j
  recursor : ∃ i0, i0 < types ∧ x.recursor = recursor i0
  params : x.rule.params = ps
  levels : x.levels = us
  rule : RuleOf V us ps s x.recursor x.maker i x.rule
  sized : Sized s x.recursor i x.shared.length x.indices.length x.fields.length
  row : Row s x.recursor x.maker i (number j)
  even : Evenly V x.rule
  grounded : Grounded V x.rule.params x.recursor x.maker x.family x.parameters (x.rule.params.map .param) (x.levels.map .param) x.shared x.indices x.fields x.places x.rule.left
  value : Rightly V s x.rule x.shared x.fields
  passable : Passable V x.rule x.family x.parameters (x.levels.map .param) x.shared x.fields x.places (types = 1 ∧ number j = 1)

/-- When the kernel accepts a group whose earlier families have no parameters, its computation rules satisfy `Eliminators`. Thus the theory with
the rules is a theory of `Assembled`. -/
theorem group_eliminators (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V)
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
    Runs program n "check_declaration" [] s fun _ _ => ∃ case : Nat → Nat → Case, (∀ j i, j < types → i < number j → CaseOf V us (params 0) s types number recursor maker name j i (case j i)) ∧
      (∀ i0, i0 < types → ∃ j, j < types ∧ s.array "recursorRuleCount" (recursor i0) = number j ∧ ∀ i, i < number j → (case j i).recursor = recursor i0) ∧
      let cs := (List.range types).flatMap fun j => (List.range (number j)).map (case j)
      Eliminators V cs ∧ Assembled (V.computes (cs.map Case.rule)) := by
  intro V
  refine Runs.next ((recursors_theory as df reg f g b (by omega) one fresh apart new lone stocked current counts size recursors ml rl rk).mono fun _ _ h => h)
    fun ⟨av, big, gt, _, _, _⟩ => ?_
  refine Runs.next ((fields_sound as df reg f g b (by omega) one fresh lone stocked current counts size recursors).mono fun _ _ h => h) fun strict => ?_
  refine (group_computes as df reg apartness f g b room one fresh apart new lone stocked current counts size recursors ml rl rk rv).mono fun _ _ ⟨rule, owner, rows, all, _⟩ => ?_
  have each : ∀ j i, j < types → i < number j → ∃ x, CaseOf V us (params 0) s types number recursor maker name j i x ∧ owner j = x.recursor := by
    intro j i hj hi
    obtain ⟨ev, i0, hi0, ro, ow, np, As, Is, Cs, es, gr, sz, va, pa⟩ := all j i hj hi
    have par : (rule j i).params = params 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := ro
      exact h
    exact ⟨⟨rule j i, recursor i0, maker j i, name j, np, us, As, Is, Cs, es⟩, ⟨rfl, rfl, ⟨i0, hi0, rfl⟩, par, rfl, ro, sz, ow.2, ev, by simp only [par]; exact gr, va, pa⟩, ow.1⟩
  obtain ⟨case, found⟩ : ∃ case : Nat → Nat → Case, ∀ j i, j < types → i < number j → CaseOf V us (params 0) s types number recursor maker name j i (case j i) ∧ owner j = (case j i).recursor := by
    refine ⟨fun j i => if h : j < types ∧ i < number j then (each j i h.1 h.2).choose else ⟨⟨[], .bvar 0, .bvar 0, .bvar 0⟩, 0, 0, 0, 0, [], [], [], [], []⟩, fun j i hj hi => ?_⟩
    simp only [hj, hi, and_self, dite_true]
    exact (each j i hj hi).choose_spec
  have all := fun j i hj hi => (found j i hj hi).1
  refine ⟨case, all, fun i0 hi0 => ?_, ?_⟩
  · obtain ⟨j, hj, e1, e2⟩ := rows i0 hi0
    refine ⟨j, hj, e2, fun i hi => ?_⟩
    have := (found j i hj hi).2.symm.trans e1
    exact_mod_cast this
  intro cs
  have find : ∀ x ∈ cs, ∃ j i, j < types ∧ i < number j ∧ x = case j i ∧ CaseOf V us (params 0) s types number recursor maker name j i x := by
    intro x m
    obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    exact ⟨j, i, List.mem_range.1 hj, List.mem_range.1 hi, rfl, all j i (List.mem_range.1 hj) (List.mem_range.1 hi)⟩
  have old : ∀ r, V.rules r → W.rules r := fun _ h => families_rules (declares_rules (declares_rules h))
  have kind : ∀ {x j i}, CaseOf V us (params 0) s types number recursor maker name j i x → s.array "constantKind" x.recursor = 8 := fun h => by
    obtain ⟨i0, hi0, e⟩ := h.recursor
    rw [e]
    exact (rk.facts i0 hi0).1
  have made : ∀ {x j i}, CaseOf V us (params 0) s types number recursor maker name j i x → s.array "constantJob" x.recursor = s.scalar "currentDeclaration" := fun h => by
    obtain ⟨i0, hi0, e⟩ := h.recursor
    rw [e]
    exact (rk.facts i0 hi0).2.1
  have unknown : ∀ {c : Nat}, s.array "constantKind" c = 8 → s.array "constantJob" c = s.scalar "currentDeclaration" → W.constants c = none := fun {c} h job => by
    cases e : W.constants c with
    | none => rfl
    | some k =>
      rcases f.kinds e with q | ⟨_, _, q⟩
      · have := q.kind
        omega
      · omega
  have newer : ∀ {j i}, j < types → i < number j → W.constants (maker j i) = none := fun {j i} hj hi => by
    cases e : W.constants (maker j i) with
    | none => rfl
    | some k =>
      have := (families_larger (us := us) (type := type) one fresh).constants e
      rw [(new j i hj hi).1] at this
      cases this
  have inner : Smaller (W.families us name type types) V := by
    refine ⟨fun {c k} h => ?_, fun h => big.rules (families_rules h), fun {c S} h => big.shapes (by rw [families_shapes] at h; exact h)⟩
    rcases families_known h with e | ⟨j, hj, rfl⟩
    · exact big.constants e
    · rw [families_constant one hj] at h
      rw [← h]
      exact gt.families j hj
  have el : Eliminators V cs := by
    refine ⟨fun x m => ?_, fun x m r hr => ?_, fun x m y m' => ?_, fun x m y m' e e' => ?_, fun x m y m' e => ?_, fun x m => ?_,
      ⟨_, us, name, type, types, pcount, number, form, inner, strict, fun x m => ?_⟩, fun x m => ?_⟩
    · obtain ⟨j, i, hj, hi, _, h⟩ := find x m
      refine ⟨h.grounded, h.even, ?_⟩
      rw [h.maker]
      exact (as.rooted.2.fresh (V := V) old (newer hj hi)).1
    · obtain ⟨j, i, hj, hi, _, h⟩ := find x m
      exact rule_known df (old r hr) (unknown (kind h) (made h))
    · obtain ⟨_, _, _, _, _, h⟩ := find x m
      obtain ⟨j, i, hj, hi, _, h'⟩ := find y m'
      have k := kind h
      have k1 := (ml.kinds j i hj hi).1
      have k2 := (b.family j hj).1
      constructor
      · intro q; rw [q, h'.maker] at k; omega
      · intro q; rw [q, h'.family] at k; omega
    · obtain ⟨j, i, hj, hi, ex, h⟩ := find x m
      obtain ⟨j', i', hj', hi', ey, h'⟩ := find y m'
      rw [h.maker, h'.maker] at e'
      have nm : name j = name j' := by
        have a := (ml.kinds j i hj hi).2.2.1
        rw [e', (ml.kinds j' i' hj' hi').2.2.1] at a
        exact_mod_cast a.symm
      obtain rfl : j = j' := by
        rcases Nat.lt_trichotomy j j' with lt | rfl | lt
        · exact absurd nm (one _ _ lt hj')
        · rfl
        · exact absurd nm.symm (one _ _ lt hj)
      rw [ex, ey, maker_place apart hj hi hi' e']
    · obtain ⟨_, _, _, _, _, h⟩ := find x m
      obtain ⟨_, _, _, _, _, h'⟩ := find y m'
      have a := h.sized
      have a' := h'.sized
      rw [e] at a
      have p := a.1.symm.trans a'.1
      have q := a.2.symm.trans a'.2
      exact ⟨by exact_mod_cast p, by exact_mod_cast q⟩
    · obtain ⟨_, _, _, _, _, h⟩ := find x m
      obtain ⟨built, ⟨k, calls, e, each⟩, eq⟩ := h.value
      refine ⟨built, ⟨k, calls, e, fun a ma => ?_⟩, eq⟩
      obtain ⟨q, n, i, As, es, ix, rest⟩ := each a ma
      refine ⟨q, n, i, As, es, fun y my eqy => ?_, rest⟩
      obtain ⟨_, _, _, _, _, h'⟩ := find y my
      have a' := h'.sized.2
      rw [eqy, ix] at a'
      exact_mod_cast a'.symm
    · obtain ⟨j, i, hj, hi, _, h⟩ := find x m
      exact ⟨j, i, hj, hi, h.family, h.levels, by rw [h.maker]; exact gt.makers j i hj hi⟩
    · obtain ⟨j, i, hj, hi, ex, h⟩ := find x m
      rcases h.passable with ⟨B, l, z, k, k'⟩ | ⟨l, z, k⟩ | ⟨⟨t1, n1⟩, h'⟩
      · exact .proof z k k'
      · exact .relevant z k
      · refine .single (fun y m' _ => ?_) h'
        obtain ⟨j', i', hj', hi', ey, _⟩ := find y m'
        obtain rfl : j' = j := by omega
        obtain rfl : i' = i := by omega
        rw [ex, ey]
  exact ⟨el, .recur av el⟩
end Lanoda.Shell
