import Lanoda.Shell.Same
namespace Lanoda.Shell
open Kernel

/-- The rules that the reduction of the kernel needs from a relation between terms. -/
structure Reduces (R : Term → Term → Prop) : Prop where
  refl : ∀ t, R t t
  trans : ∀ {a b c}, R a b → R b c → R a c
  applied : ∀ {t u} (ws), R t u → R (applied t ws) (applied u ws)
  zeta : ∀ {D v b}, R (.letE D v b) (b.fill [v] 0)
  beta : ∀ (ws) {b ds xs}, ds.length = xs.length → (∀ x ∈ xs, Term.bound x = 0) →
    R (Shell.applied (lams ds b) (ws ++ xs)) (Shell.applied (b.fill xs 0) ws)

open Lanoda.Full in
/-- Equality in the typed theory, in each context, has these rules. -/
theorem reduces_equal {W : World} {us} (sw : Sealed W) (inj : Injective W us) :
    Reduces (Equal W us) where
  refl := .refl
  trans := .trans
  applied ws h := h.applied ws
  zeta := .zeta
  beta ws _ _ _ hl hc := .contract sw inj ws hl hc

def Closes (t : Term) : Prop := t.bound = 0

theorem closes_applied {h : Term} : ∀ {vs : List Term}, Closes (applied h vs) ↔
    Closes h ∧ ∀ v ∈ vs, Closes v
  | [] => by simp [applied]
  | a :: vs => by
    have := closes_applied (h := h) (vs := vs)
    simp only [Closes, applied, List.foldr_cons, Term.bound, List.mem_cons, forall_eq_or_imp] at *
    constructor
    · intro q; exact ⟨(this.1 (by omega)).1, by omega, (this.1 (by omega)).2⟩
    · intro q; have := this.2 ⟨q.1, q.2.2⟩; omega

theorem fill_bound {xs : List Term} (hx : ∀ x ∈ xs, Term.bound x = 0) : ∀ (t : Term) (k),
    t.bound ≤ k + xs.length → (t.fill xs k).bound ≤ k := by
  intro t
  induction t with
  | var n =>
    intro k h
    simp only [Term.bound] at h
    simp only [Term.fill]
    split
    · simp only [Term.bound]; omega
    · have l : n - k < xs.length := by omega
      rw [List.getElem?_eq_getElem l, Option.getD_some, hx _ (List.getElem_mem l)]; omega
  | app f a x y =>
    intro k h; simp only [Term.bound, Term.fill] at h ⊢
    have := x k (by omega); have := y k (by omega); omega
  | lam f a x y =>
    intro k h; simp only [Term.bound, Term.fill] at h ⊢
    have := x k (by omega); have := y (k + 1) (by omega); omega
  | pi f a x y =>
    intro k h; simp only [Term.bound, Term.fill] at h ⊢
    have := x k (by omega); have := y (k + 1) (by omega); omega
  | letE t v b x y z =>
    intro k h; simp only [Term.bound, Term.fill] at h ⊢
    have := x k (by omega); have := y k (by omega); have := z (k + 1) (by omega); omega
  | proj f i e x => intro k h; simp only [Term.bound, Term.fill] at h ⊢; exact x k h
  | _ => intro k _; simp [Term.fill, Term.bound]

theorem lams_bound {b : Term} : ∀ {ds : List Term}, Closes (lams ds b) → b.bound ≤ ds.length := by
  have : ∀ (ds : List Term) k, (lams ds b).bound ≤ k → b.bound ≤ k + ds.length := by
    intro ds
    induction ds with
    | nil => intro k h; simpa [lams] using h
    | cons d ds ih =>
      intro k h
      simp only [lams, List.foldr_cons, Term.bound] at h
      have := ih (k + 1) (by simp only [lams]; omega)
      simp only [List.length_cons]; omega
  intro ds h
  simpa using this ds 0 (Nat.le_of_eq h)

/-- A change outside the stores keeps the stores. The memo tables of a walk can change. -/
theorem stores_walk {s t : State} (hs : Core s) (ht : Tables s)
    (ar : ∀ a ∈ nodeNames ++ pairNames ++ levelArrays, t.array a = s.array a)
    (sc : ∀ x ∈ ["levelCount", "nodeCount", "pairCount", "temporaryBase", "loading"],
      t.scalar x = s.scalar x) (nm : Numerals s → Numerals t ∧ Swells s t) : Core t ∧ Tables t ∧ Grow s t := by
  have fs := frame_store (t := t) hs.levels (sc _ (by decide)) fun x hx =>
    ar x (List.mem_append_right _ hx)
  have nc := sc "nodeCount" (by decide)
  have pc := sc "pairCount" (by decide)
  have tb := sc "temporaryBase" (by decide)
  have lo := sc "loading" (by decide)
  have g : Grow s t := by
    refine ⟨fun i l => (fs.2 i l).1, by rw [nc]; exact Int.le_refl _,
      by rw [pc]; exact Int.le_refl _, fun a ha i _ => ?_, fun a ha i _ => ?_, nm⟩
    · exact congrFun (ar a (by revert a; decide)) i
    · exact congrFun (ar a (by revert a; decide)) i
  have lv : ∀ i, Live t i → Live s i := fun i x => by rwa [Live, nc] at x
  have pr : ∀ i, Paired t i → Paired s i := fun i x => by rwa [Paired, pc] at x
  refine ⟨⟨fs.1, by rw [nc]; exact hs.nodeCount, by rw [pc]; exact hs.pairCount,
    fun i x => ?_, by rw [nc, ar _ (by decide)]; exact hs.clean,
    by rw [ar _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [ar _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [ar _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [ar _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [ar _ (by decide), tb, nc]; exact fun k a b => g.slot (ht.next k a b),
      by rw [ar _ (by decide), lo]; exact ht.loading,
      by rw [tb, nc]; exact ht.base⟩, g⟩
  obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
  exact ⟨m, g.holds d, g.facts (lv i x) f⟩

theorem stores_grow {s t : State} (hs : Core s) (ht : Tables s)
    (ar : ∀ a ∈ storeNames, t.array a = s.array a)
    (sc : ∀ x ∈ ["levelCount", "nodeCount", "pairCount", "temporaryBase", "loading"],
      t.scalar x = s.scalar x) (nm : Numerals s → Numerals t ∧ Swells s t) : Core t ∧ Tables t ∧ Grow s t :=
  stores_walk hs ht (fun a m => ar a (by revert a; decide)) sc nm

/-- A step that writes no store and no table of numerals. -/
theorem stores_keep {s t : State} (hs : Core s) (ht : Tables s)
    (ar : ∀ a ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart"] ++ storeNames, t.array a = s.array a)
    (sc : ∀ x ∈ ["limbCount", "naturalCount", "levelCount", "nodeCount", "pairCount", "temporaryBase", "loading"],
      t.scalar x = s.scalar x) : Core t ∧ Tables t ∧ Grow s t :=
  stores_grow hs ht (fun a m => ar a (List.mem_append_right _ m)) (fun x m => sc x (.tail _ (.tail _ m)))
    (Unmoved.both ⟨fun a m => ar a (List.mem_append_left _ m), fun x m => sc x (by revert x; decide)⟩)

def reducedNames : List String := ["reducedCore", "reducedCheap", "reducedFull"]

/-- The tables of numerals. -/
def numeralNames : List String := ["work", "limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart"]
def numeralCounts : List String := ["result", "workSize", "limbCount", "naturalCount"]

def quietNames : List String := "dividend" :: "divisor" :: "quotient" :: "stack" :: "cacheTouched" :: numeralNames ++ storeNames
def quietCounts : List String := "quotientSize" :: "workSize" :: "limbCount" :: "naturalCount" :: "leftTerm" :: "rightTerm" :: "fuel" :: "cacheCount" :: "stackTop" :: storeCounts ++
  ["walkEpoch", "walkBase", "walkCount", "walkLevel", "walkReversed"]

/-- The names of the caches of terms that are not equal. They only make the kernel reject more. -/
def failureNames : List String := ["unequalStamp", "unequalLeft", "unequalRight", "failureStamp",
  "failureLeft", "failureRight"]

/-- The names that a reduction or a failed comparison can change. -/
def workNames : List String := quietNames ++ unfoldNames ++ reducedNames ++ failureNames ++
  ["familyHead", "familyName", "recursorName", "groupNames"]
/-- `workNames` and `workCounts` also have the variables that only `check_inductive` uses. -/
def workCounts : List String := quietCounts ++ ["matchedFamily", "familyCount", "originalCount", "familyLevel", "motiveBase",
  "minorBase", "eliminationLevel", "recursiveSeen", "reflexiveSeen", "parameterCount", "familyUniverses", "parameterBase"]

theorem Outside.work {as s t} (o : Outside as quietCounts s t) : Outside as workCounts s t :=
  ⟨o.arrays, fun a m => o.scalars a fun e => m (List.mem_append_left _ e)⟩

/-- The relation between terms, and the facts that the other functions of the kernel need, such as
correct tables and correct caches of types. The changes that a reduction makes must keep them. -/
structure Setting where
  rel : Term → Term → Prop
  good : State → Prop
  frame : ∀ {s t}, good s → Grow s t → Outside workNames workCounts s t → good t
  /-- Some context gives a type to the term. The kernel reduces only such terms. -/
  able : Term → Prop
  ableStep : ∀ {t m}, able t → rel t m → able m
  ableApp : ∀ {f a}, able (.app f a) → able f ∧ able a
  ableProj : ∀ {c i t}, able (.proj c i t) → able t

instance : CoeFun Setting fun _ => Term → Term → Prop := ⟨Setting.rel⟩

theorem Setting.ableApplied (R : Setting) {h : Term} : ∀ {vs : List Term}, R.able (applied h vs) → R.able h ∧ ∀ v ∈ vs, R.able v
  | [], a => ⟨a, by simp⟩
  | v :: vs, a => by
    obtain ⟨x, y⟩ := R.ableApp (f := applied h vs) (a := v) a
    obtain ⟨p, q⟩ := R.ableApplied x
    refine ⟨p, fun w m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact y
    · exact q w m

open Lanoda.Full in
/-- The setting has its meaning in the typed theory. -/
structure Meant (W : World) (us : List Nat) (R : Setting) : Prop where
  rel : R.rel = Equal W us
  able : R.able = Able W us

open Lanoda.Full in
/-- The laws of `Setting` are true in the typed theory. -/
def meaning (W : World) (us : List Nat) (good : State → Prop)
    (frame : ∀ {s t}, good s → Grow s t → Outside workNames workCounts s t → good t) : Setting where
  rel := Equal W us
  good := good
  frame := frame
  able := Able W us
  ableStep := Able.step
  ableApp := Able.app
  ableProj := Able.proj

open Lanoda.Full in
theorem meaning_meant (W : World) (us : List Nat) (good) (frame) : Meant W us (meaning W us good frame) := ⟨rfl, rfl⟩

/-- One unit of fuel pays for `2 ^ 32` walks. -/
def cost (s : State) : Int := s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel"

structure Numbers (s : State) : Prop where
  fuel : 0 ≤ s.scalar "fuel"
  epoch : 0 ≤ s.scalar "walkEpoch"
  cost : cost s ≤ 2 ^ 61
  stack : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" ≤ 2 ^ 28

/-- The state of the kernel between two steps of a reduction. -/
structure Inv (R : Setting) (s : State) : Prop where
  core : Core s
  tables : Tables s
  zeroed : Zeroed s
  stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch"
  numbers : Numbers s
  unfolded : Unfolded s
  reduced : ∀ a ∈ reducedNames, ∀ i, s.array a i ≠ 0 → ∃ t m, Holds s i t ∧
    Holds s (s.array a i) m ∧ R t m ∧ (Closes t → Closes m) ∧ R.able t
  good : R.good s
  numerals : Numerals s

def invariantNames : List String := ["levelValue", "constantLevels", "constantValue"] ++
  unfoldNames ++ reducedNames

theorem Inv.regroup {R : Setting} {s t} (w : Inv R s) (g : Grow s t) (c : Core t) (b : Tables t)
    (ar : ∀ a ∈ invariantNames, t.array a = s.array a)
    (e : t.scalar "failureEpoch" = s.scalar "failureEpoch")
    (st : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch") (n : Numbers t)
    (o : Outside workNames workCounts s t) : Inv R t := by
  refine ⟨c, b, fun x => by rw [ar _ (by decide)]; exact w.zeroed x, st, n, fun j hj => ?_,
    fun a ha i hi => ?_, R.frame w.good g o, (g.numerals w.numerals).1⟩
  · rw [ar _ (by decide), e] at hj
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded j hj
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [ar _ (by decide)]; exact y1.grow g (ar _ (by decide)) (ar _ (by decide))
    · rw [ar _ (by decide)]; exact g.lists y2
    · rw [ar _ (by decide)]; exact g.holds y3
  · rw [ar a (List.mem_append_right _ ha)] at hi ⊢
    obtain ⟨t, m, x, y, z⟩ := w.reduced a ha i hi
    exact ⟨t, m, g.holds x, g.holds y, z⟩

theorem Inv.next {R : Setting} {s t} (w : Inv R s) (g : Grow s t) (c : Core t) (b : Tables t)
    (ar : ∀ a ∈ invariantNames, t.array a = s.array a)
    (e : t.scalar "failureEpoch" = s.scalar "failureEpoch")
    (st : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch") (n : Numbers t)
    (o : Outside workNames quietCounts s t) : Inv R t := w.regroup g c b ar e st n o.work

def fixedNames : List String := ["constantLevels", "constantValue", "constantType", "constantKind",
  "constantJob", "constantStage", "nameKnown", "knownName", "constructorFields",
  "inductiveParameters", "recursorParameters", "recursorMotives", "recursorMinors", "recursorIndices", "recursorSingleton",
  "inductiveConstructorStart", "constructorList",
  "inductiveConstructorCount", "inductiveIndices", "groupNames", "declarationStart", "declarationTypes", "familyHead", "familyName",
  "recursorName", "ruleConstructor", "ruleFields", "ruleValue",
  "recursorRuleStart", "recursorRuleCount", "inductiveRecursive", "inductiveReflexive", "inductiveNested",
  "constructorInductive", "constructorIndex", "constructorParameters", "nameParent", "nameText", "textStart", "textLength", "textBytes"]
def fixedCounts : List String := ["currentDeclaration", "currentStage", "failureEpoch", "oneLevel", "parameterBase",
  "parameterCount", "familyUniverses", "familyCount", "originalCount", "familyLevel", "motiveBase", "minorBase",
  "eliminationLevel"]

/-- The state after a call. The stack below `base` does not change. -/
structure Went (R : Setting) (base : Int) (s t : State) : Prop where
  inv : Inv R t
  grow : Grow s t
  low : ∀ j < base, t.array "stack" j = s.array "stack" j
  arrays : ∀ a ∈ fixedNames, t.array a = s.array a
  scalars : ∀ x ∈ fixedCounts, t.scalar x = s.scalar x
  cost : cost t ≤ cost s

theorem Went.refl {R : Setting} {s base} (w : Inv R s) : Went R base s s :=
  ⟨w, .refl s, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Int.le_refl _⟩

theorem Went.trans {R : Setting} {s t u b c} (h : Went R b s t) (k : Went R c t u) (l : b ≤ c) :
    Went R b s u :=
  ⟨k.inv, h.grow.trans k.grow, fun j q => (k.low j (by omega)).trans (h.low j q),
    fun a q => (k.arrays a q).trans (h.arrays a q), fun a q => (k.scalars a q).trans (h.scalars a q),
    Int.le_trans k.cost h.cost⟩

/-- A step that changes only the stores, the stack, and counters. -/
theorem Inv.quiet {R : Setting} {s t base} (w : Inv R s) (c : Core t) (b : Tables t) (g : Grow s t)
    (o : Outside quietNames quietCounts s t)
    (st : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch") (n : Numbers t)
    (low : ∀ j < base, t.array "stack" j = s.array "stack" j) (k : cost t ≤ cost s) :
    Went R base s t := by
  refine ⟨w.next g c b (fun a ha => o.arrays a ?_) (o.scalars _ (by decide)) st n
    ⟨fun a ha => o.arrays a fun q => ha (by simp [workNames, q]), o.scalars⟩, g, low,
    fun a ha => o.arrays a ?_, fun x hx => o.scalars x ?_, k⟩
  · revert a; decide
  · revert a; decide
  · revert x; decide

/-- The rule for constants: a visible definition or theorem is related to its value. -/
def Defines (R : Setting) (s : State) : Prop := ∀ c, Visible s c →
  s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 →
  ∃ us v, Entry s "constantValue" c us v ∧ Closes v ∧
    ∀ ls m, Like m (v.instLevels (assign us ls)) → R (.const c ls) m

theorem Defines.went {R : Setting} {base s t} (d : Defines R s) (w : Went R base s t) : Defines R t := by
  intro c v k
  simp only [Visible] at v
  rw [w.arrays _ (by decide), w.arrays _ (by decide), w.scalars _ (by decide),
    w.scalars _ (by decide)] at v
  rw [w.arrays _ (by decide)] at k
  obtain ⟨us, x, e, r⟩ := d c v k
  exact ⟨us, x, e.grow w.grow (w.arrays _ (by decide)) (w.arrays _ (by decide)), r⟩

/-- What `reduce_projection` must do. -/
def ProjectionSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → tagOf s i = 8 →
    Closes t → R.able t →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧ R t m ∧ Closes m) → Q r u) →
    Runs program n "reduce_projection" [i, c] s Q

/-- What `reduce_recursor` must do. It can change the arguments on the stack. It starts walks, and
earlier fuel pays for them. -/
def RecursorSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {z s i t base vs} {Q : Int → State → Prop}, Went R base z s → cost s + 2 ^ 32 ≤ cost z →
    cost z ≤ 2 ^ 61 → Defines R z → Holds s i t → tagOf s i = 3 → Pile s base vs →
    Closes (applied t vs) → R.able (applied t vs) →
    (∀ r u ws, Went R base z u → Grow s u → Pile u base ws → base + ws.length ≤ 2 ^ 28 →
      (r ≠ 0 → ws = vs) → (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧
        R (applied t vs) (applied m ws) ∧ Closes (applied m ws)) → Q r u) →
    Runs program n "reduce_recursor" [i, base] s Q

theorem Pile.went {R : Setting} {s t base vs} (p : Pile s base vs) (w : Went R (base + vs.length) s t)
    (e : t.scalar "stackTop" = s.scalar "stackTop") : Pile t base vs :=
  ⟨by rw [e]; exact p.top, fun i h => by rw [w.low _ (by omega)]; exact w.grow.holds (p.value i h),
    p.range⟩

/-- A step that changes only the stores, the stack, and counters. -/
structure Soft (s t : State) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  outside : Outside quietNames quietCounts s t
  stamps : (∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch") →
    ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"

theorem Soft.trans {s t u} (h : Soft s t) (k : Soft t u) : Soft s u :=
  ⟨k.core, k.tables, h.grow.trans k.grow,
    ⟨fun a m => (k.outside.arrays a m).trans (h.outside.arrays a m),
      fun a m => (k.outside.scalars a m).trans (h.outside.scalars a m)⟩,
    fun q => k.stamps (h.stamps q)⟩

theorem soft_near {s t} (hs : Core s) (ht : Tables s) (n : Near s t) : Soft s t := by
  obtain ⟨x, y⟩ := n.keep hs ht
  refine ⟨x, y, n.grow hs.levels, ⟨fun a m => n.arrays a fun e => m (by simp [e, quietNames]),
    fun a m => n.scalars a (fun e => m (by simp [e, quietCounts]))
      fun e => m (by simp [e, quietCounts, storeCounts])⟩, fun q => ?_⟩
  rw [n.arrays _ (by decide), n.scalars _ (by decide) (by decide)]; exact q

theorem soft_popped {s t base ws m} (p : Popped s t base ws m) : Soft s t :=
  ⟨p.core, p.tables, p.grow, ⟨fun a m => p.outside.arrays a fun e => m (by simp [e, quietNames]),
    fun a m => p.outside.scalars a fun e => m (by
      simp only [quietCounts, List.cons_append, List.mem_cons, List.mem_append] at e ⊢
      grind)⟩, p.stamps⟩

theorem soft_substituted {s t m} (p : Substituted s t m) : Soft s t :=
  ⟨p.core, p.tables, p.grow, ⟨fun a m => p.outside.arrays a fun e => m (by
      simp only [quietNames, storeNames, List.mem_cons, List.mem_append] at e ⊢
      grind),
    fun a m => p.outside.scalars a fun e => m ((by decide : ∀ x ∈ walkScalars, x ∈ quietCounts) a e)⟩,
    fun _ => p.stamps⟩

def spent (s : State) : State := { s with scalar := set s.scalar "fuel" (s.scalar "fuel" - 1) }

theorem soft_spent {s} (hs : Core s) (ht : Tables s) : Soft s (spent s) := by
  obtain ⟨x, y, g⟩ := stores_keep (t := spent s) hs ht (fun _ _ => rfl) fun x hx =>
    set_other _ (by revert x; decide)
  exact ⟨x, y, g, ⟨fun _ _ => rfl, fun a m => set_other _ fun e => m (by simp [e, quietCounts])⟩,
    fun q => by simpa [spent] using q⟩

theorem Soft.went {R : Setting} {s t base} (q : Soft s t) (w : Inv R s) (n : Numbers t)
    (low : ∀ j < base, t.array "stack" j = s.array "stack" j) (k : Shell.cost t ≤ Shell.cost s) :
    Went R base s t :=
  w.quiet q.core q.tables q.grow q.outside (q.stamps w.stamps) n low k

theorem Holds.let_of {s i t} (h : Holds s i t) (e : tagOf s i = 7) : ∃ d a b,
    t = .letE d a b ∧ Paired s (s.array "nodeRight" i) ∧
    Holds s (s.array "pairFirst" (s.array "nodeRight" i)) a ∧
    Holds s (s.array "pairSecond" (s.array "nodeRight" i)) b := by
  cases h with
  | letE v e p x y z => exact ⟨_, _, _, rfl, p, y, z⟩
  | _ => simp_all

theorem push_at {n s v} {Q : Int → State → Prop}
    (top : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" < 2 ^ 62) (h : Q 0 (pushed s v)) :
    Runs program n "push" [v] s Q := push_spec top h

def coreLoop : Stmt := match f_reduce_core.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))))) => l
  | _ => .skip
def coreBody : Stmt := match coreLoop with
  | .loop _ b _ => b
  | _ => .skip

/-- What is true before each pass of the loop. -/
structure Pass (R : Setting) (s : State) (i : Int) (t : Term) (c : Int) (f : Frame)
    (u : State) (h : Term) (vs : List Term) : Prop where
  term : f "term" = i
  cheap : f "cheap" = c
  base : f "base" = s.scalar "stackTop"
  went : Went R (s.scalar "stackTop") s u
  pile : Pile u (s.scalar "stackTop") vs
  top : s.scalar "stackTop" + vs.length ≤ 2 ^ 28
  holds : Holds u (f "head") h
  rel : R t (applied h vs)
  closed : Closes (applied h vs)

set_option maxHeartbeats 2000000 in
theorem core_body {R : Setting} (rr : Reduces R.rel) {n s i t c f u h vs} (hp : ProjectionSpec R n)
    (hr : RecursorSpec R n) (df : Defines R s) (ab : R.able t) (p : Pass R s i t c f u h vs) :
    Wp program n coreBody f u fun r g v => r = .next ∧ ∃ h vs, Pass R s i t c g v h vs := by
  have num := p.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n3 := num.cost
  simp only [cost] at n3
  simp [coreBody, coreLoop, f_reduce_core, binary, truth]
  refine spend_spec num.fuel (by omega) fun fu => ?_
  have q1 := soft_spent p.went.inv.core p.went.inv.tables
  have p1 : Pile (spent u) (s.scalar "stackTop") vs :=
    ⟨by simpa [spent] using p.pile.top, fun j hj => q1.grow.holds (p.pile.value j hj), p.pile.range⟩
  refine unwind_spec (s := spent u) q1.core q1.tables p1 (q1.grow.holds p.holds) p.top
    fun v m new nv lo top cv tv pv dv na ev => ?_
  have q2 := q1.trans (soft_near q1.core q1.tables nv)
  have rel : R t (applied m (vs ++ new)) := by rw [ev]; exact p.rel
  have cl : Closes (applied m (vs ++ new)) := by rw [ev]; exact p.closed
  have aw : R.able (applied m (vs ++ new)) := R.ableStep ab rel
  generalize vs ++ new = ws at top pv ev rel cl aw
  have e1 : v.scalar "walkEpoch" = u.scalar "walkEpoch" := by
    rw [nv.scalars _ (by decide) (by decide)]; simp [spent]
  have e2 : v.scalar "fuel" = u.scalar "fuel" - 1 := by
    rw [nv.scalars _ (by decide) (by decide)]; simp [spent]
  have pt := pv.top
  have pr := pv.range
  have nm : Numbers v := ⟨by omega, by omega, by simp only [cost]; omega, by omega⟩
  have wv : Went R (s.scalar "stackTop") u v :=
    q2.went p.went.inv nm (fun j hj => by simpa [spent] using lo j hj) (by simp only [cost]; omega)
  have done : ∀ g : Frame, g "term" = i → g "cheap" = c → g "base" = s.scalar "stackTop" →
      g "head" = v.scalar "result" → ∃ h vs, Pass R s i t c g v h vs := fun g a b d e =>
    ⟨m, ws, a, b, d, p.went.trans wv (Int.le_refl _), pv, top, by rw [e]; exact dv, rel, cl⟩
  have go : ∀ {x : State} {h' ws'} (g : Frame), g "term" = i → g "cheap" = c →
      g "base" = s.scalar "stackTop" → g "head" = x.scalar "result" →
      Went R (s.scalar "stackTop") u x → Pile x (s.scalar "stackTop") ws' →
      s.scalar "stackTop" + ws'.length ≤ 2 ^ 28 → Holds x (x.scalar "result") h' →
      R (applied m ws) (applied h' ws') → Closes (applied h' ws') →
      ∃ h vs, Pass R s i t c g x h vs := fun g a b d e w1 w2 w3 w4 w5 w6 =>
    ⟨_, _, a, b, d, p.went.trans w1 (Int.le_refl _), w2, w3, by rw [e]; exact w4, rr.trans rel w5, w6⟩
  have stay : ∀ {x : State} (g : Frame), g "term" = i → g "cheap" = c →
      g "base" = s.scalar "stackTop" → g "head" = v.scalar "result" →
      Went R (s.scalar "stackTop") v x → Pile x (s.scalar "stackTop") ws →
      ∃ h vs, Pass R s i t c g x h vs := fun g a b d e w1 w2 =>
    ⟨m, ws, a, b, d, (p.went.trans wv (Int.le_refl _)).trans w1 (Int.le_refl _), w2, top,
      by rw [e]; exact w1.grow.holds dv, rel, cl⟩
  have ccl := closes_applied.1 cl
  have dg := (df.went p.went).went wv
  simp [p.base, p.cheap]
  intros
  refine ⟨fun z => ⟨fun _ => ?_, fun _ => done _ (by simp [p.term]) (by simp [p.cheap])
    (by simp [p.base]) (by simp)⟩, fun _ => ⟨fun z => ?_, fun _ => ⟨fun z => ?_, fun _ =>
    ⟨fun z => ?_, fun _ => done _ (by simp [p.term]) (by simp [p.cheap]) (by simp [p.base])
      (by simp)⟩⟩⟩⟩
  · refine contract_spec cv tv pv dv wv.inv.stamps ⟨by omega, by omega⟩
      fun x ds b ws1 xs e3 e4 e5 px => ?_
    subst e3 e4
    have xc : ∀ y ∈ xs, Term.bound y = 0 := fun y hy => ccl.2 y (by simp [hy])
    have q3 := soft_popped px
    have e3 : x.scalar "fuel" = v.scalar "fuel" := px.outside.scalars _ (by decide)
    have e4 := px.epoch
    have xt := px.pile.top
    simp only [List.length_append] at top pr
    refine go _ (by simp [p.term]) (by simp [p.cheap]) (by simp [p.base]) (by simp)
      ((q2.trans q3).went (base := s.scalar "stackTop") p.went.inv ⟨by omega, by omega,
        by simp only [cost]; omega, by omega⟩ (fun j hj => by
          rw [px.outside.arrays _ (by decide)]; simpa [spent] using lo j hj)
        (by simp only [cost]; omega)) px.pile (by omega) px.holds (rr.beta ws1 e5 xc) ?_
    · refine closes_applied.2 ⟨Nat.le_zero.1 (fill_bound xc b 0 ?_), fun y hy => ccl.2 y (by simp [hy])⟩
      have := lams_bound ccl.1
      omega
  · obtain ⟨ty, a, b, rfl, pq, da, db⟩ := dv.let_of z
    have cb := ccl.1
    simp only [Closes, Term.bound] at cb
    have ac : ∀ y ∈ [a], Term.bound y = 0 := fun y hy => by simp at hy; subst hy; omega
    intros
    refine push_at ⟨by omega, by omega⟩ ?_
    intros
    have nq := near_pushed v (v.array "pairFirst" (v.array "nodeRight" (v.scalar "result")))
    have q3 := soft_near cv tv nq
    generalize ey : pushed v (v.array "pairFirst" (v.array "nodeRight" (v.scalar "result"))) = y at *
    have y1 : y.scalar "stackTop" = v.scalar "stackTop" + 1 := by rw [← ey]; simp [pushed]
    have y2 : y.scalar "walkEpoch" = v.scalar "walkEpoch" := nq.scalars _ (by decide) (by decide)
    have y3 : y.scalar "fuel" = v.scalar "fuel" := nq.scalars _ (by decide) (by decide)
    have y4 : ∀ j, j ≠ v.scalar "stackTop" → y.array "stack" j = v.array "stack" j :=
      fun j hj => by rw [← ey]; simp [pushed, setAt, hj]
    have y5 : y.array "stack" (v.scalar "stackTop") =
        v.array "pairFirst" (v.array "nodeRight" (v.scalar "result")) := by
      rw [← ey]; simp [pushed, setAt]
    have w1 : wrap (y.scalar "stackTop" - 1) = v.scalar "stackTop" := by
      rw [y1, wrap_small (by omega) (by omega)]; omega
    have rd : Ready y (v.scalar "stackTop") false [a] := by
      refine ⟨q3.core, q3.tables, by simp only [List.length_singleton]; omega, fun j hj => ?_,
        q3.stamps wv.inv.stamps, by omega⟩
      obtain rfl : j = 0 := by simpa using hj
      simpa [y5] using q3.grow.holds da
    rw [w1, nq.arrays "pairSecond" (by decide), nq.arrays "nodeRight" (by decide)]
    refine instantiate_spec rd (q3.grow.holds db) fun x sx => ?_
    have x1 : x.scalar "stackTop" = v.scalar "stackTop" + 1 := by
      rw [sx.outside.scalars _ (by decide), y1]
    have x2 : x.scalar "fuel" = v.scalar "fuel" := by rw [sx.outside.scalars _ (by decide), y3]
    have x3 := sx.epoch
    have w2 : wrap (x.scalar "stackTop" - 1) = v.scalar "stackTop" := by
      rw [x1, wrap_small (by omega) (by omega)]; omega
    rw [w2]
    have q4 := soft_substituted sx
    have q5 := soft_near q4.core q4.tables (near_top x (v.scalar "stackTop"))
    have q6 := (q3.trans q4).trans q5
    have xs : ∀ j, j ≠ v.scalar "stackTop" → x.array "stack" j = v.array "stack" j := fun j hj => by
      rw [sx.outside.arrays _ (by decide)]; exact y4 j hj
    refine go _ (by simp [p.term]) (by simp [p.cheap]) (by simp [p.base]) (by simp)
      ((q2.trans q6).went p.went.inv ⟨by simp; omega, by simp; omega, by simp [cost]; omega,
        by simp; omega⟩ (fun j hj => ?_) (by simp [cost]; omega))
      ⟨by simpa using pt, fun j hj => ?_, pr⟩ top
      (by simpa using q5.grow.holds sx.holds) (rr.applied ws rr.zeta)
      (closes_applied.2 ⟨Nat.le_zero.1 (fill_bound ac b 0 (by simp; omega)), ccl.2⟩)
    · show x.array "stack" j = _
      rw [xs j (by omega)]; simpa [spent] using lo j hj
    · show Holds _ (x.array "stack" _) _
      rw [xs _ (by omega)]; exact q6.grow.holds (pv.value j hj)
  · refine hp wv.inv dg dv z ccl.1 (R.ableApplied aw).1 fun r x w1 tp e => ?_
    have px : Pile x (s.scalar "stackTop") ws := pv.went (by rw [← pt]; exact w1) tp
    have w2 : Went R (s.scalar "stackTop") v x :=
      ⟨w1.inv, w1.grow, fun j hj => w1.low j (by omega), w1.arrays, w1.scalars, w1.cost⟩
    refine ⟨fun q => ?_, fun _ => stay _ (by simp [p.term]) (by simp [p.cheap])
      (by simp [p.base]) (by simp) w2 px⟩
    obtain ⟨m', a, b, d⟩ := e q
    exact go _ (by simp [p.term]) (by simp [p.cheap]) (by simp [p.base]) (by simp)
      (wv.trans w2 (Int.le_refl _)) px top a (rr.applied ws b) (closes_applied.2 ⟨d, ccl.2⟩)
  · refine hr wv (by simp only [cost]; omega) p.went.inv.numbers.cost (df.went p.went) dv z pv cl aw
      fun r x ws' w1 g1 px tx e1 e2 => ?_
    refine ⟨fun q => ?_, fun q => ?_⟩
    · obtain ⟨m', a, b, d⟩ := e2 q
      exact go _ (by simp [p.term]) (by simp [p.cheap]) (by simp [p.base]) (by simp)
        w1 px tx a b d
    · obtain rfl := e1 q
      exact ⟨m, ws', by simp [p.term], by simp [p.cheap], by simp [p.base], p.went.trans w1 (Int.le_refl _),
        px, top, by simpa using g1.holds dv, rel, cl⟩

abbrev cached' (s : State) (a : String) (i j : Int) : State where
  scalar := set s.scalar "result" j
  array := set s.array a (setAt (s.array a) i j)

/-- A correct result can go into a cache of reduced terms. -/
theorem Inv.store {R : Setting} {s base a i j t m} (w : Inv R s) (ha : a ∈ reducedNames) (hi : Holds s i t)
    (hj : Holds s j m) (r : R t m) (c : Closes t → Closes m) (ab : R.able t) :
    Went R base s (cached' s a i j) := by
  have out : ∀ b, b ∉ reducedNames → (cached' s a i j).array b = s.array b := fun b hb =>
    set_other _ (by rintro rfl; exact hb ha)
  have sc : ∀ x, x ≠ "result" → (cached' s a i j).scalar x = s.scalar x := fun _ q => set_other _ q
  obtain ⟨x, y, g⟩ := stores_keep (t := cached' s a i j) w.core w.tables
    (fun b hb => out b (by revert b; decide)) fun x hx => sc x (by revert x; decide)
  have n := w.numbers
  refine ⟨⟨x, y, fun x => by rw [out _ (by decide)]; exact w.zeroed x,
    by rw [out _ (by decide), sc _ (by decide)]; exact w.stamps,
    ⟨by rw [sc _ (by decide)]; exact n.fuel, by rw [sc _ (by decide)]; exact n.epoch,
      by simp only [cost, sc _ (show "walkEpoch" ≠ "result" by decide),
        sc _ (show "fuel" ≠ "result" by decide)]; exact n.cost,
      by rw [sc _ (by decide)]; exact n.stack⟩, fun k hk => ?_, fun b hb k hk => ?_,
    R.frame w.good g ⟨fun b hb => out b fun q => hb (by simp [workNames, q]),
      fun x hx => sc x (by rintro rfl; revert hx; decide)⟩, (g.numerals w.numerals).1⟩, g,
    fun k _ => by rw [out _ (by decide)], fun b hb => out b (by revert b; decide),
    fun x hx => sc x (by revert x; decide),
    by simp only [cost, sc _ (show "walkEpoch" ≠ "result" by decide),
        sc _ (show "fuel" ≠ "result" by decide)]; exact Int.le_refl _⟩
  · rw [out _ (by decide), sc _ (by decide)] at hk
    obtain ⟨us, ls, v, m, y1, y2, y3, y4⟩ := w.unfolded k hk
    refine ⟨us, ls, v, m, ?_, ?_, ?_, y4⟩
    · rw [out _ (by decide)]; exact y1.grow g (out _ (by decide)) (out _ (by decide))
    · rw [out _ (by decide)]; exact g.lists y2
    · rw [out _ (by decide)]; exact g.holds y3
  · by_cases e : b = a
    · subst e
      simp only [set_same, setAt] at hk ⊢
      by_cases q : k = i
      · subst q
        simp only [ite_true]
        exact ⟨t, m, g.holds hi, g.holds hj, r, c, ab⟩
      · simp only [q, ite_false] at hk ⊢
        obtain ⟨t', m', x1, x2, x3⟩ := w.reduced b hb k hk
        exact ⟨t', m', g.holds x1, g.holds x2, x3⟩
    · have eb : (cached' s a i j).array b = s.array b := set_other _ e
      rw [eb] at hk ⊢
      obtain ⟨t', m', x1, x2, x3⟩ := w.reduced b hb k hk
      exact ⟨t', m', g.holds x1, g.holds x2, x3⟩

theorem Inv.result {R : Setting} {s base} (w : Inv R s) (i) :
    Went R base s { s with scalar := set s.scalar "result" i } := by
  have n := w.numbers
  exact (soft_near w.core w.tables (near_result s i)).went w
    ⟨by simpa using n.fuel, by simpa using n.epoch, by simpa [cost] using n.cost,
      by simpa using n.stack⟩ (fun _ _ => rfl) (by simp [cost])

theorem Inv.keep {R : Setting} {s base i j t m a} (w : Inv R s) (ha : a ∈ reducedNames) (hi : Holds s i t)
    (hj : Holds s j m) (r : R t m) (c : Closes m) (ab : R.able t) {n} {Q : Int → State → Prop}
    (h : ∀ y, Went R base s (cached' y a i j) →
      (cached' y a i j).scalar "stackTop" = s.scalar "stackTop" → Q 0 y) :
    Runs program n "remember" [i] s Q := by
  refine remember_spec fun y o => h y ?_ (by
    show set y.scalar "result" j "stackTop" = _
    rw [set_other _ (show "stackTop" ≠ "result" by decide)]; exact o.scalars _ (by decide))
  have ys : ∀ z, z ≠ "cacheCount" → y.scalar z = s.scalar z := fun z hz =>
    o.scalars z (by simpa using hz)
  obtain ⟨c1, c2, c3⟩ := stores_keep (t := y) w.core w.tables
    (fun b hb => o.arrays b (by
      intro q; simp only [List.mem_singleton] at q; subst q; revert hb; decide))
    (fun z hz => ys z (by rintro rfl; revert hz; decide))
  have sy : Soft s y := by
    refine ⟨c1, c2, c3, ⟨fun b hb => o.arrays b fun q => hb ?_, fun b hb => o.scalars b fun q => hb ?_⟩,
      fun q => by rw [o.arrays _ (by decide), ys _ (by decide)]; exact q⟩
    · simp only [List.mem_singleton] at q; subst q; decide
    · simp only [List.mem_singleton] at q; subst q; decide
  have ny := w.numbers
  have wy : Went R base s y := sy.went w
    ⟨by rw [ys _ (by decide)]; exact ny.fuel, by rw [ys _ (by decide)]; exact ny.epoch,
      by simp only [cost, ys _ (show "walkEpoch" ≠ "cacheCount" by decide),
        ys _ (show "fuel" ≠ "cacheCount" by decide)]; exact ny.cost,
      by rw [ys _ (by decide)]; exact ny.stack⟩
    (fun j _ => by rw [o.arrays _ (by decide)])
    (by simp only [cost, ys _ (show "walkEpoch" ≠ "cacheCount" by decide),
        ys _ (show "fuel" ≠ "cacheCount" by decide)]; exact Int.le_refl _)
  exact wy.trans (wy.inv.store ha (c3.holds hi) (c3.holds hj) r (fun _ => c) ab) (Int.le_refl _)

/-- The end of `reduce_core`: build the term again and store it. -/
theorem core_tail {R : Setting} {n s i t c f u h vs} {Q : Int → State → Prop} (p : Pass R s i t c f u h vs)
    (hd : Holds s i t) (cl : Closes t) (ab : R.able t)
    (k : ∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) :
    Runs program n "rebuild" [f "head", f "base"] u fun _ x =>
      Runs program n "remember" [f "term"] x fun _ y => ∀ a ∈ reducedNames,
        Q 0 (cached' y a (f "term") (x.scalar "result")) := by
  rw [p.base, p.term]
  refine rebuild_spec p.went.inv.core p.went.inv.tables p.pile p.holds fun x px xe => ?_
  have num := p.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n3 := num.cost
  have n4 := num.stack
  simp only [cost] at n3
  have xf : x.scalar "fuel" = u.scalar "fuel" := px.outside.scalars _ (by decide)
  have xt := px.pile.top
  simp only [List.length_nil] at xt
  have g0 := p.went.cost
  have b0 := px.pile.range
  have pp := p.pile.top
  have wx : Went R (s.scalar "stackTop") s x := p.went.trans ((soft_popped px).went p.went.inv
    ⟨by omega, by omega, by simp only [cost]; omega, by omega⟩
    (fun j _ => by rw [px.outside.arrays _ (by decide)]) (by simp only [cost]; omega))
    (Int.le_refl _)
  have store : ∀ a ∈ reducedNames, Runs program n "remember" [i] x fun _ y =>
      Q 0 (cached' y a i (x.scalar "result")) := fun a ha =>
    wx.inv.keep ha (wx.grow.holds hd) px.holds p.rel p.closed ab fun y wy ty =>
      k _ _ (wx.trans wy (Int.le_refl _)) (by rw [ty, xt]; simp)
        (by simpa using wy.grow.holds px.holds) p.rel p.closed
  exact fun r y e a ha => store a ha r y e

set_option maxHeartbeats 1000000 in
/-- The real function `reduce_core`, when the two functions that it calls are correct. -/
theorem reduce_core_spec {R : Setting} (rr : Reduces R.rel) {n s i t c} {Q : Int → State → Prop}
    (hp : ∀ m ≤ n, ProjectionSpec R m) (hr : ∀ m ≤ n, RecursorSpec R m) (w : Inv R s)
    (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (ab : R.able t)
    (h : ∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) :
    Runs program (n + 1) "reduce_core" [i, c] s Q := by
  refine runs_succ (k := f_reduce_core) rfl rfl ?_
  have early : ∀ j m, Holds s j m → R t m → Closes m →
      Q 0 { s with scalar := set s.scalar "result" j } := fun j m a b d =>
    h _ m (w.result j) (by simp) (by simpa using (w.result (base := 0) j).grow.holds a) b d
  have hit : ∀ a ∈ reducedNames, s.array a i ≠ 0 →
      Q 0 { s with scalar := set s.scalar "result" (s.array a i) } := fun a ha q => by
    obtain ⟨t', m, x, y, z, k⟩ := w.reduced a ha i q
    obtain rfl := hd.unique x
    exact early _ m y z (k.1 cl)
  have loop : ∀ j, ∀ f : Frame, f "term" = i → f "cheap" = c → f "base" = s.scalar "stackTop" →
      f "head" = i → Wp program n coreLoop f { s with scalar := set s.scalar "result" j }
        fun r g u => r = .next ∧ ∃ h vs, Pass R s i t c g u h vs := fun j f a b d e => by
    have wj := w.result (base := s.scalar "stackTop") j
    refine wp_loop (fun g u => ∃ h vs, Pass R s i t c g u h vs) ⟨t, [], a, b, d, wj,
      ⟨by simp, fun _ q => by simp at q, by have := w.numbers.stack; simp; omega⟩,
      by simpa using w.numbers.stack.2, by rw [e]; exact wj.grow.holds hd, rr.refl t, cl⟩ ?_
    rintro m g u le ⟨h', vs, p⟩
    simp [binary, truth]
    refine ⟨fun _ => ⟨h', vs, p⟩, fun _ => ?_⟩
    have b := core_body rr (hp m le) (hr m le) df ab p
    simp [coreBody, coreLoop, f_reduce_core, binary, truth] at b
    exact b
  have ends : ∀ {x f u}, (x = Flow.next ∧ ∃ h vs, Pass R s i t c f u h vs) →
      (x = .next → Runs program n "rebuild" [f "head", f "base"] u fun _ x =>
        Runs program n "remember" [f "term"] x fun _ y => ∀ a ∈ reducedNames,
          Q 0 (cached' y a (f "term") (x.scalar "result"))) := fun ⟨_, h', vs, p⟩ _ =>
    core_tail p hd cl ab h
  have store : ∀ {j} {f : Frame}, f "term" = i → f "cheap" = c → f "base" = s.scalar "stackTop" →
      f "head" = i → Wp program n coreLoop f { s with scalar := set s.scalar "result" j }
        fun r g u => (r = .next → Runs program n "rebuild" [g "head", g "base"] u fun _ x =>
          Runs program n "remember" [g "term"] x fun _ y => ∀ a ∈ reducedNames,
            Q 0 (cached' y a (g "term") (x.scalar "result"))) ∧ r = .next := fun a b d e =>
    (loop _ _ a b d e).mono fun _ _ _ q => ⟨ends q, q.1⟩
  simp [f_reduce_core, binary, truth]
  intros
  have core := hit "reducedCore" (by decide)
  have cheap := hit "reducedCheap" (by decide)
  repeat' first
    | exact early i t hd (rr.refl t) cl
    | exact core (by assumption)
    | exact cheap (by assumption)
    | (refine (store (by simp) (by simp) (by simp) (by simp)).mono ?_
       rintro r g u ⟨q, rfl⟩
       refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
       refine (q rfl).mono fun _ x q => ?_
       refine q.mono fun _ y q => ?_
       have q1 := q "reducedCore" (by decide)
       have q2 := q "reducedCheap" (by decide)
       constructor
       · intros; exact q2
       · intros; exact q1)
    | refine And.intro ?_ ?_
    | intro _

theorem Like.bound {a b : Term} (h : Like a b) : a.bound = b.bound := by
  induction h <;> simp_all [Term.bound]

theorem instLevels_bound (g : Nat → Level) (t : Term) : (t.instLevels g).bound = t.bound := by
  induction t <;> simp_all [Term.bound, Term.instLevels]

/-- What a reduction step from `term` must do. -/
def StepSpec (R : Setting) (name : String) (extra : List Int) (n : Nat) : Prop :=
  ∀ {s i t} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Closes t → R.able t →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → ∃ m, Holds u (u.scalar "result") m ∧ R t m ∧ Closes m) → Q r u) →
    Runs program n name (i :: extra) s Q

/-- What a function that always sets a result must do. Its status is 0. -/
def TotalSpec (R : Setting) (name : String) (extra : List Int) (n : Nat) : Prop :=
  ∀ {s i t} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Closes t → R.able t →
    (∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) →
    Runs program n name (i :: extra) s Q

/-- `unfold` is a correct step. It starts at most three walks. Earlier fuel pays for them. -/
theorem unfold_exact {R : Setting} (rr : Reduces R.rel) {n z s i t c ls vs base} {Q : Int → State → Prop}
    (wz : Went R base z s) (paid : cost s + 3 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (bs : base ≤ s.scalar "stackTop")
    (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (e : t = applied (.const c ls) vs)
    (v : Visible s c) (k : s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3)
    (h : ∀ u m, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → cost u ≤ cost s + 3 → Grow s u → Q 0 u) :
    Runs program n "unfold" [i] s Q := by
  obtain ⟨us, x, en, cx, rx⟩ := df c v k
  have w := wz.inv
  have num := w.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cz : cost z = z.scalar "walkEpoch" + 2 ^ 32 * z.scalar "fuel" := rfl
  simp only [cost] at paid zn
  subst e
  refine unfold_spec ⟨w.core, w.tables, w.zeroed, w.stamps, by omega, by omega⟩ (by omega)
    w.unfolded hd en num.stack fun u ds b ws xs lk e1 e2 uf => ?_
  subst e1
  have ca := (closes_applied.1 cl).2
  have ue := uf.epoch
  have uc : u.scalar "fuel" = s.scalar "fuel" := uf.outside.scalars _ (by decide)
  have ut := uf.top
  refine h u _ ⟨⟨uf.calm.1, uf.calm.2.1, uf.calm.2.2, uf.stamps,
      ⟨by omega, by omega, by simp only [cost]; omega, by omega⟩, uf.cache, fun a ha j hj => ?_,
      R.frame w.good uf.grow ⟨fun a ha => uf.outside.arrays a fun q => ha (by
        simp only [workNames, quietNames, List.cons_append, List.mem_cons, List.mem_append] at q ⊢
        grind), fun a ha => uf.outside.scalars a fun q => ha (by
        simp only [workCounts, quietCounts, List.cons_append, List.mem_cons, List.mem_append] at q ⊢
        grind)⟩, (uf.grow.numerals w.numerals).1⟩,
      wz.grow.trans uf.grow, fun j hj => (uf.low j (by omega)).trans (wz.low j hj),
      fun a ha => (uf.outside.arrays a (by revert a; decide)).trans (wz.arrays a ha),
      fun a ha => (uf.outside.scalars a (by revert a; decide)).trans (wz.scalars a ha),
      by simp only [cost]; omega⟩ ut uf.holds
    (rr.trans (rr.applied _ (rx ls _ lk)) (rr.beta ws e2 fun y hy => ca y (by simp [hy])))
    (closes_applied.2 ⟨Nat.le_zero.1 (fill_bound (fun y hy => ca y (by simp [hy])) b 0 ?_),
      fun y hy => ca y (by simp [hy])⟩) ?_ ?_
  rotate_left 2
  · simp only [cost]; omega
  · exact uf.grow
  · rw [uf.outside.arrays a (by clear hj; revert a; decide)] at hj ⊢
    obtain ⟨t', m', x1, x2, x3⟩ := w.reduced a ha j hj
    exact ⟨t', m', uf.grow.holds x1, uf.grow.holds x2, x3⟩
  · have := lams_bound (ds := ds) (b := b) (by
      rw [Closes, lk.bound, instLevels_bound]; exact cx)
    omega

/-- `unfold` is a correct step, and one unit of fuel pays for it. -/
theorem unfold_step {R : Setting} (rr : Reduces R.rel) {n z s i t c ls vs base} {Q : Int → State → Prop}
    (wz : Went R base z s) (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (bs : base ≤ s.scalar "stackTop")
    (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (e : t = applied (.const c ls) vs)
    (v : Visible s c) (k : s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3)
    (h : ∀ u m, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) :
    Runs program n "unfold" [i] s Q :=
  unfold_exact rr wz (by omega) zn bs df hd cl e v k fun u m a b c d e _ _ => h u m a b c d e

/-- What `reduce_core` must do. Its result is always set, and its status is 0. -/
def CoreSpec (R : Setting) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Closes t → R.able t →
    (∀ u m, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") m → R t m → Closes m → Q 0 u) →
    Runs program n "reduce_core" [i, c] s Q

theorem core_step {R : Setting} (rr : Reduces R.rel) {n} (hp : ∀ m < n, ProjectionSpec R m)
    (hr : ∀ m < n, RecursorSpec R m) : CoreSpec R n := by
  intro s i t c Q w df hd cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    exact reduce_core_spec rr (fun m q => hp m (by omega)) (fun m q => hr m (by omega)) w df hd cl ab h

/-- What is true before each pass of the loop in `reduce_full`. -/
structure Whole (R : Setting) (s : State) (i : Int) (t : Term) (f : Frame) (u : State)
    (m : Term) : Prop where
  term : f "term" = i
  went : Went R (s.scalar "stackTop") s u
  top : u.scalar "stackTop" = s.scalar "stackTop"
  holds : Holds u (f "current") m
  rel : R t m
  closed : Closes m

def fullLoop : Stmt := match f_reduce_full.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))) => l
  | _ => .skip

set_option maxHeartbeats 1000000 in
/-- The real function `reduce_full`, when `reduce_core` and `reduce_natural` are correct steps. -/
theorem reduce_full_step {R : Setting} (rr : Reduces R.rel) {n} (hc : ∀ m < n, CoreSpec R m)
    (hn : ∀ m < n, StepSpec R "reduce_natural" [] m) : TotalSpec R "reduce_full" [] n := by
  intro s i t Q w df hd cl ab h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_reduce_full) rfl rfl ?_
    have early : ∀ j m, Holds s j m → R t m → Closes m →
        Q 0 { s with scalar := set s.scalar "result" j } := fun j m a b d =>
      h _ m (w.result j) (by simp) (by simpa using (w.result (base := 0) j).grow.holds a) b d
    have hit : s.array "reducedFull" i ≠ 0 →
        Q 0 { s with scalar := set s.scalar "result" (s.array "reducedFull" i) } := fun q => by
      obtain ⟨t', m, x, y, z, k⟩ := w.reduced _ (by decide) i q
      obtain rfl := hd.unique x
      exact early _ m y z (k.1 cl)
    have last : ∀ {f u m}, Whole R s i t f u m → Runs program n "remember" [f "term"] u fun _ y =>
        Q 0 (cached' y "reducedFull" (f "term") (f "current")) := fun {f u m} p => by
      rw [p.term]
      refine p.went.inv.keep (base := s.scalar "stackTop") (a := "reducedFull") (by decide)
        (p.went.grow.holds hd) p.holds p.rel p.closed ab fun y wy ty => ?_
      exact h _ m (p.went.trans wy (Int.le_refl _)) (ty.trans p.top)
        (by simpa using wy.grow.holds p.holds) p.rel p.closed
    have store : ∀ {j} {f : Frame}, f "term" = i → f "current" = i →
        Wp program n fullLoop f { s with scalar := set s.scalar "result" j } fun r g u =>
          r = .next ∧ ∃ m, Whole R s i t g u m := fun {j f} a b => by
      have wj := w.result (base := s.scalar "stackTop") j
      refine wp_loop (fun g u => ∃ m, Whole R s i t g u m)
        ⟨t, a, wj, by simp, by rw [b]; exact wj.grow.holds hd, rr.refl t, cl⟩ ?_
      rintro m g u le ⟨t1, p⟩
      simp [binary, truth]
      have num := p.went.inv.numbers
      have n1 := num.fuel
      have n2 := num.epoch
      have n3 := num.cost
      have n4 := num.stack
      have cu : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
      refine spend_spec num.fuel (by omega) fun fu => ?_
      have q1 := soft_spent p.went.inv.core p.went.inv.tables
      have cs : cost (spent u) + 2 ^ 32 = cost u := by simp [cost, spent]; omega
      have ts : (spent u).scalar "stackTop" = s.scalar "stackTop" := by simpa [spent] using p.top
      have w1 : Went R (s.scalar "stackTop") u (spent u) := q1.went p.went.inv
        ⟨by simp [spent]; omega, by simp [spent]; omega, by omega, by simp [spent]; omega⟩
        (fun _ _ => rfl) (by omega)
      have d1 := (df.went p.went).went w1
      refine Runs.mono (Q := fun r a => ∃ t2, Went R (s.scalar "stackTop") (spent u) a ∧
        a.scalar "stackTop" = s.scalar "stackTop" ∧ Holds a (a.scalar "result") t2 ∧ R t1 t2 ∧
        Closes t2) ?_ ?_
      · refine hc m (by omega) w1.inv d1 (q1.grow.holds p.holds) p.closed (R.ableStep ab p.rel) fun a t2 wa ta b d e => ?_
        have wa : Went R ((spent u).scalar "stackTop") (spent u) a := wa
        have ta : a.scalar "stackTop" = (spent u).scalar "stackTop" := ta
        rw [ts] at wa ta
        exact ⟨t2, wa, ta, b, d, e⟩
      · rintro _ a ⟨t2, wa, ta, ha, ra, ca⟩
        have da := d1.went wa
        refine hn m (by omega) wa.inv da ha ca (R.ableStep (R.ableStep ab p.rel) ra) fun r b wb tb e => ?_
        rw [ta] at wb tb
        have wub := (w1.trans wa (Int.le_refl _)).trans wb (Int.le_refl _)
        refine ⟨fun z => ?_, fun _ => ?_⟩
        · obtain ⟨t3, hb, rb, cb⟩ := e z
          exact ⟨t3, by simp [p.term], p.went.trans wub (Int.le_refl _), tb, by simpa using hb,
            rr.trans p.rel (rr.trans ra rb), cb⟩
        · have hb := wb.grow.holds ha
          refine unfoldable_spec wb.inv.core hb fun r j e => ?_
          have wj := wb.inv.result (base := s.scalar "stackTop") j
          have wuj := wub.trans wj (Int.le_refl _)
          have hj := wj.grow.holds hb
          refine ⟨fun z => ?_, fun _ => ?_⟩
          · obtain ⟨c, ls, vs, e1, e2, e3, _⟩ := e z
            refine unfold_step rr (z := u) (base := s.scalar "stackTop") wuj ?_ n3
              (by simp [tb]) ((da.went wb).went wj) hj ca e1 (by simpa [Visible] using e2) e3
              fun v m' wv tv hv rv cv => ?_
            · have := wa.cost; have := wb.cost; have := wj.cost; omega
            · exact ⟨m', by simp [p.term], p.went.trans wv (Int.le_refl _), by rw [tv]; simp [tb],
                by simpa using hv, rr.trans p.rel (rr.trans ra rv), cv⟩
          · exact ⟨t2, by simp [p.term], p.went.trans wuj (Int.le_refl _), by simp [tb],
              by simpa using hj, rr.trans p.rel ra, ca⟩
    have done : ∀ {j} {f : Frame}, f "term" = i → f "current" = i →
        Wp program n fullLoop f { s with scalar := set s.scalar "result" j } fun r g u =>
          (r = .next → Runs program n "remember" [g "term"] u fun _ y =>
            Q 0 (cached' y "reducedFull" (g "term") (g "current"))) ∧ r = .next := fun a b =>
      (store a b).mono fun _ _ _ ⟨q, _, p⟩ => ⟨fun _ => last p, q⟩
    simp [f_reduce_full, binary, truth]
    intros
    repeat' first
      | exact early i t hd (rr.refl t) cl
      | exact hit (by assumption)
      | (refine (done (by simp) (by simp)).mono ?_
         rintro r g u ⟨q, rfl⟩
         refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
         refine (q rfl).mono fun _ y q => ?_
         intros
         exact q)
      | refine And.intro ?_ ?_
      | intro _

end Lanoda.Shell
