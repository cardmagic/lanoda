import Lanoda.Shell.Backed
/-! States for a theory of definitions, theorems, and opaque values. All conditions about the kernel state are true for them. The tables can have
constants that the kernel has not checked yet. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full

/-- The theory has only definitions, theorems, and opaque values: no structures, and no literals. -/
structure Definitional (W : World) : Prop where
  founded : Founded W
  shapes : ∀ c, W.shapes c = none
  small : ∀ {c k}, W.constants c = some k → c < 2 ^ 64

/-- The constant is a definition, a theorem, an opaque value, a family that is not a structure, or a constructor of such a family. A family with one
constructor and no indices is not here: the kernel uses the rules for structures before it checks the constructor. -/
def Usual (s : State) (c : Int) : Prop := (s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 ∨ s.array "constantKind" c = 4) ∨
  (s.array "constantKind" c = 6 ∧ (s.array "inductiveConstructorCount" c ≠ 1 ∨ s.array "inductiveIndices" c ≠ 0)) ∨
  (s.array "constantKind" c = 7 ∧ ¬Recorded s c)

theorem Usual.kind {s c} (h : Usual s c) : s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 ∨ s.array "constantKind" c = 4 ∨
    s.array "constantKind" c = 6 ∨ s.array "constantKind" c = 7 := by
  rcases h with (h | h | h) | h | h <;> simp [h]

theorem Usual.single {s c k} (h : Usual s c) (o : Single s c k) : False := by
  rcases h with h | ⟨_, h⟩ | h
  · have := o.1; omega
  · have := o.2.1; have := o.2.2.1; omega
  · have := o.1; have := h.1; omega

theorem Usual.alone {s c} (h : Usual s c) (o : Alone s c) : False := h.single (k := _) ⟨o.1, o.2.1, o.2.2.1, rfl⟩

theorem Usual.recorded {s c} (h : Usual s c) (o : Recorded s c) : False := by
  rcases h with h | h | h
  · have := o.1; omega
  · have := o.1; have := h.1; omega
  · exact h.2 o

/-- The constant is usual, or it is a recursor. The kernel reduces only the recursors of earlier declarations. -/
def Shown (s : State) (c : Int) : Prop := Usual s c ∨ s.array "constantKind" c = 8

theorem Shown.single {s c k} (h : Shown s c) (o : Single s c k) : False :=
  h.elim (fun h => h.single o) fun h => by have := o.1; omega

theorem Shown.alone {s c} (h : Shown s c) (o : Alone s c) : False := h.single (k := _) ⟨o.1, o.2.1, o.2.2.1, rfl⟩

theorem Shown.recorded {s c} (h : Shown s c) (o : Recorded s c) : False :=
  h.elim (fun h => h.recorded o) fun h => by have := o.1; omega

theorem Shown.quotient {s c} (h : Shown s c) (k : s.array "constantKind" c = 5) : False := by
  rcases h with h | h
  · have := h.kind; omega
  · omega

/-- What the state holds for a visible constant: its type and, when the kernel unfolds it, its value. The constant is a definition, a theorem,
an opaque value, a family, or a constructor. -/
structure Stated (W : World) (s : State) (c : Int) : Prop where
  type : ∃ (n : Nat) (q : Constant) (t : Term), c = n ∧ W.constants n = some q ∧ Entry s "constantType" c q.params t ∧ Closes t ∧
    Sees (fun _ => none) 0 t q.type
  value : s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 → ∃ (n : Nat) (ps : List Nat) (T V : Expr) (v : Term), c = n ∧
    W.constants n = some ⟨ps, T, some V⟩ ∧ W.rules (unfolding n ps T V) ∧ Entry s "constantValue" c ps v ∧ Closes v ∧ Sees (fun _ => none) 0 v V

/-- A state for a definitional theory. Each visible constant is in the theory, and each cache entry is correct. The visible constants have no known
name. The numbers of the unchecked constants are small. -/
structure Plain (W : World) (us : List Nat) (s : State) : Prop where
  stated : ∀ c, Visible s c → Stated W s c
  kinds : ∀ {n : Nat} {q}, W.constants n = some q → Shown s n
  unnamed : ∀ {n : Nat} {q}, W.constants n = some q → s.array "nameKnown" n = 0
  special : ∀ k ∈ [1, 2, 3, 21, 22], ¬Visible s (s.array "knownName" k)
  names : ∀ k ∈ [2, 3, 21], ∀ a b, s.array "nameKnown" a = k → s.array "nameKnown" b = k → a = b
  count : ∀ c, s.array "constantKind" c = 7 → 0 ≤ s.array "constructorParameters" c ∧ s.array "constructorParameters" c < 2 ^ 60
  bounds : ∀ c, s.array "constantKind" c = 8 → ∃ a b d e : Nat, s.array "recursorParameters" c = a ∧ s.array "recursorMotives" c = b ∧
    s.array "recursorMinors" c = d ∧ s.array "recursorIndices" c = e ∧ a + b + d ≤ 2 ^ 28 ∧ e ≤ 2 ^ 28
  ruled : ∀ c k, Ruled s c k → Backed W s c k
  singled : ∀ c, s.array "constantKind" c = 8 → s.array "constantJob" c ≠ 0 → ¬Singular s c
  active : ∀ m : Nat, s.array "activeLevel" m = s.scalar "currentDeclaration" → m ∈ us
  checked : ∀ i, s.array "inferChecked" i ≠ 0 → ∃ t A, Holds s i t ∧ Holds s (s.array "inferChecked" i) A ∧ TypedAt W us 1 t A ∧ Closes A
  plain : ∀ i, s.array "inferPlain" i ≠ 0 → ∃ t A, Holds s i t ∧ Holds s (s.array "inferPlain" i) A ∧ TypedAt W us 0 t A ∧ Closes A
  parents : Parents (Alike W us) s
  family : ∀ c, s.array "recursorFamily" c ≠ 0 → FamilyOf s c (s.array "recursorFamily" c)
  cached : Cached s
  proposition : Holds s (s.scalar "propositionSort") (.sort .zero)

/-- The names that `Plain` reads and that a step of `frame` does not change. -/
def plainNames : List String := ["inductiveConstructorCount", "inductiveIndices", "inductiveRecursive", "constructorInductive", "constantKind", "constantJob", "nameKnown", "activeLevel", "constantLevels", "constantType",
  "recursorParameters", "recursorMotives", "recursorMinors", "recursorIndices", "constantStage", "constructorParameters", "constantValue", "knownName",
  "constructorIndex", "recursorRuleCount", "recursorRuleStart", "ruleConstructor", "ruleFields", "ruleValue", "recursorSingleton"]

def usualNames : List String := ["constantKind", "inductiveConstructorCount", "inductiveIndices", "constructorInductive", "inductiveRecursive"]

theorem Usual.same {s t c} (h : Usual s c) (ar : ∀ a ∈ usualNames, t.array a = s.array a) : Usual t c := by
  unfold Usual Recorded at h ⊢
  rw [ar "constantKind" (by decide), ar "inductiveConstructorCount" (by decide), ar "inductiveIndices" (by decide), ar "constructorInductive" (by decide),
    ar "inductiveRecursive" (by decide)]
  exact h

theorem FamilyOf.same {s t c F} (h : FamilyOf s c F) (g : Grow s t) (ar : ∀ a ∈ plainNames, t.array a = s.array a) : FamilyOf t c F := by
  obtain ⟨us, x, k, D, b, ls, vs, e, r⟩ := h
  refine ⟨us, x, k, D, b, ls, vs, e.grow g (ar _ (by decide)) (ar _ (by decide)), ?_⟩
  rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]
  exact r

theorem Stated.same {W s t c} (h : Stated W s c) (g : Grow s t) (ar : ∀ a ∈ plainNames, t.array a = s.array a) : Stated W t c := by
  obtain ⟨n, q, x, e, k, en, cl, sx⟩ := h.type
  refine ⟨⟨n, q, x, e, k, en.grow g (ar _ (by decide)) (ar _ (by decide)), cl, sx⟩, fun z => ?_⟩
  rw [ar _ (by decide)] at z
  obtain ⟨n, ps, T, V, v, e, k, ru, en, cl, sv⟩ := h.value z
  exact ⟨n, ps, T, V, v, e, k, ru, en.grow g (ar _ (by decide)) (ar _ (by decide)), cl, sv⟩

/-- A step that writes no table of constants keeps `Plain`, when the caches stay correct. -/
theorem Plain.step {W us s t} (b : Plain W us s) (g : Grow s t) (ar : ∀ a ∈ plainNames, t.array a = s.array a)
    (cd : t.scalar "currentDeclaration" = s.scalar "currentDeclaration") (cs : t.scalar "currentStage" = s.scalar "currentStage") (ps : t.scalar "propositionSort" = s.scalar "propositionSort")
    (c1 : t.array "inferChecked" = s.array "inferChecked") (c2 : t.array "inferPlain" = s.array "inferPlain")
    (pa : Parents (Alike W us) t) (fa : t.array "recursorFamily" = s.array "recursorFamily") (ca : Cached t) : Plain W us t where
  stated c v := (b.stated c (by
    unfold Visible at v ⊢
    rwa [ar _ (by decide), ar _ (by decide), cd, cs] at v)).same g ar
  kinds k := (b.kinds k).imp (fun h => h.same fun a m => ar a (by revert a; decide)) fun h => by rwa [ar _ (by decide)]
  ruled c k h := (b.ruled c k (h.back (fun a m => ar a (by revert a; decide)) cd)).same g fun a m => ar a (by revert a; decide)
  singled c := by unfold Singular; rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), cd]; exact b.singled c
  unnamed k := by rw [ar _ (by decide)]; exact b.unnamed k
  special k m v := b.special k m (by
    unfold Visible at v ⊢
    rwa [ar "knownName" (by decide), ar _ (by decide), ar _ (by decide), cd, cs] at v)
  names := by rw [ar _ (by decide)]; exact b.names
  count c := by rw [ar _ (by decide), ar _ (by decide)]; exact b.count c
  bounds c := by rw [ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide), ar _ (by decide)]; exact b.bounds c
  active m := by rw [ar _ (by decide), cd]; exact b.active m
  checked i := by
    rw [c1]; intro q
    obtain ⟨x, A, h, k, r⟩ := b.checked i q
    exact ⟨x, A, g.holds h, g.holds k, r⟩
  plain i := by
    rw [c2]; intro q
    obtain ⟨x, A, h, k, r⟩ := b.plain i q
    exact ⟨x, A, g.holds h, g.holds k, r⟩
  parents := pa
  family c := by rw [fa]; intro q; exact (b.family c q).same g ar
  cached := ca
  proposition := by rw [ps]; exact g.holds b.proposition

theorem Parents.grow {P : Term → Term → Prop} {s t} (h : Parents P s) (g : Grow s t) (e : t.array "equalParent" = s.array "equalParent") : Parents P t := by
  intro i q
  rw [e] at q ⊢
  obtain ⟨a, b, x, y, r⟩ := h i q
  exact ⟨a, b, g.holds x, g.holds y, r⟩

theorem Cached.grow {s t} (h : Cached s) (g : Grow s t) (e1 : t.array "comparisonLeft" = s.array "comparisonLeft")
    (e2 : t.array "comparisonRight" = s.array "comparisonRight") (e3 : t.array "comparisonVerdict" = s.array "comparisonVerdict") : Cached t := by
  intro i q
  rw [e3] at q
  obtain ⟨a, b, x, y, r⟩ := h i q
  exact ⟨a, b, by rw [e1]; exact g.level _ _ x, by rw [e2]; exact g.level _ _ y, r⟩

theorem Plain.frame {W us s t} (b : Plain W us s) (g : Grow s t) (o : Outside workNames workCounts s t) : Plain W us t :=
  b.step g (fun a m => o.arrays a (by revert a; decide)) (o.scalars _ (by decide)) (o.scalars _ (by decide)) (o.scalars _ (by decide)) (o.arrays _ (by decide))
    (o.arrays _ (by decide)) (b.parents.grow g (o.arrays _ (by decide))) (o.arrays _ (by decide))
    (b.cached.grow g (o.arrays _ (by decide)) (o.arrays _ (by decide)) (o.arrays _ (by decide)))

/-- The setting for the theory and the states `W` and its states. -/
def plainSetting (W : World) (us : List Nat) : Setting := meaning W us (Plain W us) Plain.frame

theorem plain_meant (W us) : Meant W us (plainSetting W us) := ⟨rfl, rfl⟩

/-- The state after a write to a table that is not a store. -/
theorem Den.same {s t : State} (h : ∀ a ∈ levelArrays, t.array a = s.array a) {i l} (d : Den s i l) : Den t i l := by
  have e1 := h "levelTag" (by decide)
  have e2 := h "levelLeft" (by decide)
  have e3 := h "levelRight" (by decide)
  induction d with
  | zero a => exact .zero (by rw [e1]; exact a)
  | succ a _ x => exact .succ (by rw [e1]; exact a) (by rw [e2]; exact x)
  | max a _ _ x y => exact .max (by rw [e1]; exact a) (by rw [e2]; exact x) (by rw [e3]; exact y)
  | imax a _ _ x y => exact .imax (by rw [e1]; exact a) (by rw [e2]; exact x) (by rw [e3]; exact y)
  | param a x => exact .param (by rw [e1]; exact a) (by rw [e2]; exact x)

theorem grow_beside {s t : State} {x : String} (no : x ∉ numeralNames ++ storeNames) (ar : ∀ a, a ≠ x → t.array a = s.array a)
    (sc : ∀ y, y ≠ "result" → t.scalar y = s.scalar y) : Grow s t := by
  have k : ∀ a ∈ numeralNames ++ storeNames, t.array a = s.array a := fun a m => ar a (by rintro rfl; exact no m)
  refine ⟨fun i l d => d.same fun a m => k a (by revert a; decide), by rw [sc _ (by decide)]; exact Int.le_refl _, by rw [sc _ (by decide)]; exact Int.le_refl _,
    fun a m i _ => congrFun (k a (by revert a; decide)) i, fun a m i _ => congrFun (k a (by revert a; decide)) i,
    Unmoved.both ⟨fun a m => k a (by revert a; decide), fun y m => sc y (by rintro rfl; revert m; decide)⟩⟩

section
variable {W : World} {us : List Nat} (df : Definitional W) (inj : Injective W us) (uniq : Unique W us) (cons : Conservative W us)

theorem plain_tidy : Tidy (typing df.founded.tight inj uniq cons (plainSetting W us) (plain_meant W us)) us where
  declares {s} g := fun c v => by
    obtain ⟨n, q, t, rfl, k, en, cl, st⟩ := (Plain.stated g c v).type
    exact ⟨q.params, t, en, cl, fun ls m k' sc len l => constant_typed df.founded.tight (df.founded.lawful us) k st sc len l k'⟩
  active g := Plain.active g
  cacheChecked g := Plain.checked g
  cachePlain g := Plain.plain g
  noteChecked := by
    intro s i g c
    have b : Plain W us s := g
    have o : ∀ a, a ≠ "inferChecked" → (noted s "inferChecked" i).array a = s.array a := fun a q => set_other _ q
    have gr : Grow s (noted s "inferChecked" i) := grow_beside (by decide) o fun _ _ => rfl
    exact {
      stated := fun c v => (b.stated c v).same gr (fun a m => o a (by rintro rfl; revert m; decide)), kinds := b.kinds
      unnamed := b.unnamed, special := b.special, names := b.names, count := b.count, bounds := b.bounds, active := b.active, checked := c
      ruled := fun c k h => (b.ruled c k (h.back (fun a m => o a (by rintro rfl; revert m; decide)) rfl)).same gr fun a m => o a (by rintro rfl; revert m; decide), singled := b.singled
      plain := fun j q => let ⟨x, A, h, k, r⟩ := b.plain j q; ⟨x, A, gr.holds h, gr.holds k, r⟩
      parents := b.parents.grow gr (o _ (by decide))
      family := fun c q => (b.family c q).same gr fun a m => o a (by rintro rfl; revert m; decide)
      cached := b.cached.grow gr (o _ (by decide)) (o _ (by decide)) (o _ (by decide))
      proposition := gr.holds b.proposition }
  notePlain := by
    intro s i g c
    have b : Plain W us s := g
    have o : ∀ a, a ≠ "inferPlain" → (noted s "inferPlain" i).array a = s.array a := fun a q => set_other _ q
    have gr : Grow s (noted s "inferPlain" i) := grow_beside (by decide) o fun _ _ => rfl
    exact { stated := fun c v => (b.stated c v).same gr (fun a m => o a (by rintro rfl; revert m; decide)), kinds := b.kinds
            unnamed := b.unnamed, special := b.special, names := b.names, count := b.count, bounds := b.bounds, active := b.active, plain := c
            ruled := fun c k h => (b.ruled c k (h.back (fun a m => o a (by rintro rfl; revert m; decide)) rfl)).same gr fun a m => o a (by rintro rfl; revert m; decide), singled := b.singled
            checked := fun j q => let ⟨x, A, h, k, r⟩ := b.checked j q; ⟨x, A, gr.holds h, gr.holds k, r⟩
            parents := b.parents.grow gr (o _ (by decide))
            family := fun c q => (b.family c q).same gr fun a m => o a (by rintro rfl; revert m; decide)
            cached := b.cached.grow gr (o _ (by decide)) (o _ (by decide)) (o _ (by decide))
            proposition := gr.holds b.proposition }

theorem plain_maintains : Maintains W us (plainSetting W us) where
  comparing := {
    cached := fun g => Plain.cached g
    keep := fun {s t} g c w => by
      have b : Plain W us s := g
      refine b.step w (fun a m => c.arrays a (by revert a; decide)) (c.scalars _ (by decide)) (c.scalars _ (by decide)) (c.scalars _ (by decide)) (c.arrays _ (by decide))
        (c.arrays _ (by decide)) (b.parents.grow w (c.arrays _ (by decide))) (c.arrays _ (by decide)) c.cached
    proposition := fun g => Plain.proposition g }
  names s g a b := Plain.names g 21 (by decide) a b
  zero {s a b} g := Plain.names g 2 (by decide) a b
  successor {s a b} g := Plain.names g 3 (by decide) a b
  plain g o q := by have := Plain.unnamed g q; omega
  parents g := Plain.parents g
  keep {s t} g j w := by
    have b : Plain W us s := g
    have o : ∀ a, a ≠ "equalParent" → a ≠ "cacheTouched" → t.array a = s.array a := j.arrays
    exact b.step w (fun a m => o a (by rintro rfl; revert m; decide) (by rintro rfl; revert m; decide)) (j.scalars _ (by decide) (by decide))
      (j.scalars _ (by decide) (by decide)) (j.scalars _ (by decide) (by decide)) (o _ (by decide) (by decide)) (o _ (by decide) (by decide)) j.parents (o _ (by decide) (by decide))
      (b.cached.grow w (o _ (by decide) (by decide)) (o _ (by decide) (by decide)) (o _ (by decide) (by decide)))

theorem plain_families : Families (plainSetting W us) where
  bounds {s c} g q := Plain.bounds g c q
  type {s c} g v := let ⟨_, q, t, _, _, en, _⟩ := (Plain.stated g c v).type; ⟨q.params, t, en⟩
  cached {s c} g q := Plain.family g c q
  store := by
    intro s c F g f
    have b : Plain W us s := g
    have o : ∀ a, a ≠ "recursorFamily" → (familied s c F).array a = s.array a := fun a q => set_other _ q
    have z : ∀ y, y ≠ "result" → (familied s c F).scalar y = s.scalar y := fun y q => set_other _ q
    have gr : Grow s (familied s c F) := grow_beside (by decide) o z
    have ar : ∀ a ∈ plainNames, (familied s c F).array a = s.array a := fun a m => o a (by rintro rfl; revert m; decide)
    have e : (familied s c F).array "recursorFamily" = setAt (s.array "recursorFamily") c F := by simp [familied]
    refine { stated := fun c v => (b.stated c (by unfold Visible at v ⊢; rwa [ar _ (by decide), ar _ (by decide), z _ (by decide), z _ (by decide)] at v)).same gr ar
             kinds := b.kinds, unnamed := b.unnamed
             special := fun k m v => b.special k m (by unfold Visible at v ⊢; rwa [ar "knownName" (by decide), ar _ (by decide), ar _ (by decide), z _ (by decide), z _ (by decide)] at v)
             names := b.names, count := b.count, bounds := b.bounds, active := fun m => ?_
             ruled := fun c k h => (b.ruled c k (h.back (fun a m => o a (by rintro rfl; revert m; decide)) rfl)).same gr fun a m => o a (by rintro rfl; revert m; decide), singled := b.singled
             checked := fun j q => let ⟨x, A, h, k, r⟩ := b.checked j q; ⟨x, A, gr.holds h, gr.holds k, r⟩
             plain := fun j q => let ⟨x, A, h, k, r⟩ := b.plain j q; ⟨x, A, gr.holds h, gr.holds k, r⟩
             parents := b.parents.grow gr (o _ (by decide)), family := fun j q => ?_
             cached := b.cached.grow gr (o _ (by decide)) (o _ (by decide)) (o _ (by decide))
             proposition := by rw [z _ (by decide)]; exact gr.holds b.proposition }
    · rw [ar _ (by decide), z _ (by decide)]; exact b.active m
    · rw [e] at q ⊢
      by_cases k : j = c
      · subst k; simp only [setAt, ite_true]; exact f.same gr ar
      · simp only [setAt, k, ite_false] at q ⊢; exact (b.family j q).same gr ar

/-- The head of an application with a type is a constant of the theory. -/
theorem headed_known {G c ls} : ∀ {X : Expr} {T}, headOf X = .const c ls → Judge W us G (Form.typed X T) → ∃ q, W.constants c = some q := by
  intro X
  induction X with
  | app f a ih => intro T e h; obtain ⟨_, _, k, _⟩ := app_inv h; exact ih e k
  | const c ls => intro T e h; cases e; obtain ⟨q, k, _⟩ := const_inv h; exact ⟨q, k⟩
  | _ => intro T e; cases e

theorem apps_known {G c ls T} {es : List Expr} (h : Judge W us G (Form.typed (apps (.const c ls) es) T)) : ∃ q, W.constants c = some q := by
  obtain ⟨_, k⟩ := apps_head h
  obtain ⟨q, k, _⟩ := const_inv k
  exact ⟨q, k⟩

theorem applied_known {S G ls x T} {c : Int} {vs : List Term} (v : Sees S 0 (applied (.const c ls) vs) x) (h : Judge W us G (Form.typed x T)) :
    ∃ (n : Nat) (q : _), c = n ∧ W.constants n = some q := by
  obtain ⟨_, _, sh, rfl, _⟩ := v.of_applied
  cases sh
  obtain ⟨q, k⟩ := apps_known h
  exact ⟨_, q, rfl, k⟩

/-- An application of a constant that is not a definition, a theorem, or an opaque value has no type. -/
theorem Plain.untyped {s S G ls x T} {c : Int} {vs : List Term} (g : Plain W us s)
    (no : ¬Shown s c)
    (v : Sees S 0 (applied (.const c ls) vs) x) : ¬Judge W us G (Form.typed x T) := by
  intro h
  obtain ⟨n, q, rfl, k⟩ := applied_known v h
  exact no (g.kinds k)

theorem Plain.shown {s c} (g : Plain W us s) (v : Visible s c) : Shown s c := by
  obtain ⟨n, q, t, rfl, k, _⟩ := (g.stated c v).type
  exact g.kinds k

include df uniq in
theorem plain_defines {s} (g : Plain W us s) : Defines (plainSetting W us) s := by
  intro c v k
  obtain ⟨n, ps, T, V, x, rfl, kn, ru, en, cl, sv⟩ := (g.stated c v).value k
  exact ⟨ps, x, en, cl, fun ls m l => constant_unfolds df.founded.tight (df.founded.lawful us) uniq en.nodup kn ru sv l⟩

include df in
theorem plain_literal {n k} : W.constants (literal n) = some k → False := fun h => by
  have := df.small h
  simp only [literal] at this
  omega

include df in
theorem plain_units : HasUnits W us (plainSetting W us) := by
  intro s c G X x y ls sd g al e h
  obtain ⟨_, k⟩ := h.regular df.founded.tight (df.founded.lawful us) sd
  obtain ⟨q, k⟩ := headed_known e k
  exact ((Plain.kinds g k).alone al).elim

theorem plain_open : Open (typing df.founded.tight inj uniq cons (plainSetting W us) (plain_meant W us)) (AllFields W) := by
  refine ⟨fun s g => ⟨Plain.count g, fun c ls vs k j v _ _ _ _ => ?_⟩, fun n _ => ?_, fun n _ => ?_⟩
  · intro S G _ x T v h
    obtain ⟨_, _, y, _, _, rfl, sy⟩ := v.of_proj
    obtain ⟨_, _, _, _, _, q, _⟩ := proj_inv h
    simp [df.shapes] at q
  · rintro s i t c a k ls vs Q w _ one _ ⟨S, G, ag, st, ht⟩ h
    obtain ⟨_, _, _, v, _, k⟩ := (h S G ag st ht).type
    exact (Plain.untyped w.good (fun q => q.single one) v k).elim
  · rintro s i j t m Q ⟨k, ls, vs, rfl, rec, _⟩ w _ _ _ ft
    obtain ⟨S, G, ag, _, ⟨x, A, v, h⟩⟩ := ft.2.2
    exact (Plain.untyped w.good (fun q => q.recorded rec) v h).elim

include df in
theorem plain_records : HasRecords W us (plainSetting W us) := by
  constructor <;> intros <;> simp_all [df.shapes]

include df in
theorem plain_hidden : HasHidden W us (plainSetting W us) := by
  constructor
  · intro s k a q g kn one
    exact ((Plain.kinds g kn).single one).elim
  all_goals intros; simp_all [df.shapes]

include df uniq in
theorem plain_computes (fire : Firing W us) : Computes (plainSetting W us) :=
  { plain_families with rule := fun {_ c k} g q => (Plain.ruled g c k q).reduces df.founded.tight (df.founded.lawful us) uniq fire }

theorem plain_singles : HasSingles W us (plainSetting W us) :=
  ⟨fun {s c F} g k v one => (Plain.singled g c k v.1 one).elim⟩

theorem plain_quotients : Quotients (plainSetting W us) := by
  intro s c k count g q _ _ ls ms ks a r t g' _ _ S G _ x T v h
  exact (Plain.untyped g (fun z => z.quotient q.1) v h).elim

include df in
theorem plain_numbering : Numbering W (plainSetting W us) 0 where
  literal h := (plain_literal df h).elim
  known {s k} g o v := (Plain.special g k (by rcases o with rfl | rfl <;> decide) v).elim
  type {s} g v := (Plain.special g 1 (by decide) v).elim
  zero {s a k} g q h := by have := Plain.unnamed g h; omega
  successor {s a k} g q h := by have := Plain.unnamed g h; omega

theorem plain_calculates : Calculates W us (plainSetting W us) 0 where
  truth {s k} g o v := (Plain.special g k (by rcases o with rfl | rfl <;> decide) v).elim
  equation {s op c k} g a h := by
    have e := (Plain.unnamed g h).symm.trans a.name
    subst e
    exact absurd a.permitted.known (by decide)

include df inj uniq cons in
/-- In a state for a definitional theory, each condition about the state is true. When the real function `infer` accepts a closed term, the theory gives
the term its type. -/
theorem plain_infer (fire : Firing W us) {n s i t x} (w : Inv (plainSetting W us) s) (hd : Holds s i t) (cl : Closes t) (st : Sees (fun _ => none) 0 t x) :
    Runs Kernel.program n "infer" [i, 1] s fun _ u => ∃ T A, Holds u (u.scalar "result") T ∧
      Sees (fun _ => none) 0 T A ∧ Judge W us [] (Form.typed x A) :=
  checker_sound (nat := 0) df.founded.tight (df.founded.lawful us) inj uniq cons (plainSetting W us) (plain_meant W us) (plain_tidy df inj uniq cons)
    plain_maintains (plain_units df) (plain_records df) (plain_hidden df) (plain_computes df uniq fire) plain_singles plain_quotients (plain_numbering df) plain_calculates
    (plain_open df inj uniq cons) w (plain_defines df uniq w.good) hd cl st
end
end Lanoda.Shell
