import Lanoda.Shell.Joinrec
/-! The loops of `check_inductive`. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} {framed : List Term → Prop} {shared : List Term → Term → Prop}

/-- The tables and the scalars that describe a group. No reduction reads them. -/
def groupTables : List String := ["familyHead", "familyName", "recursorName", "groupNames"]
def groupCounts : List String := ["matchedFamily", "familyCount", "originalCount", "familyLevel", "motiveBase", "minorBase", "eliminationLevel",
  "recursiveSeen", "reflexiveSeen", "parameterCount", "familyUniverses", "parameterBase"]

/-- The state `t` comes after `s`. Only the tables `As` and the scalars `Xs` can be different. -/
structure Beyond (As Xs : List String) (s t : State) : Prop where
  grow : Grow s t
  arrays : ∀ a ∈ fixedNames, a ∉ As → t.array a = s.array a
  scalars : ∀ x ∈ fixedCounts, x ∉ Xs → t.scalar x = s.scalar x

theorem Beyond.refl {As Xs} (s) : Beyond As Xs s s := ⟨.refl s, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem Beyond.trans {As Xs s t u} (h : Beyond As Xs s t) (k : Beyond As Xs t u) : Beyond As Xs s u :=
  ⟨h.grow.trans k.grow, fun a m n => (k.arrays a m n).trans (h.arrays a m n), fun x m n => (k.scalars x m n).trans (h.scalars x m n)⟩
theorem Beyond.mono {As Xs As' Xs' s t} (h : Beyond As Xs s t) (a : ∀ x ∈ As, x ∈ As') (b : ∀ x ∈ Xs, x ∈ Xs') : Beyond As' Xs' s t :=
  ⟨h.grow, fun x m n => h.arrays x m fun q => n (a x q), fun x m n => h.scalars x m fun q => n (b x q)⟩
theorem Went.beyond {As Xs base s t} (w : Went R base s t) : Beyond As Xs s t := ⟨w.grow, fun a m _ => w.arrays a m, fun x m _ => w.scalars x m⟩
theorem beyond_rich {As Xs} (s) : Beyond As Xs s (rich s) :=
  ⟨grow_rich s, fun _ _ _ => rfl, fun x m _ => by
    have : x ≠ "fuel" := by rintro rfl; revert m; decide
    simp [rich, this]⟩

/-- A change of the tables and the scalars of a group. -/
theorem Inv.group {s t} (w : Inv R s) (ar : ∀ a, a ∉ groupTables → t.array a = s.array a) (sc : ∀ x, x ∉ groupCounts → t.scalar x = s.scalar x) :
    Inv R t ∧ Grow s t ∧ cost t = cost s := by
  obtain ⟨c1, c2, c3⟩ := stores_keep (t := t) w.core w.tables (fun a m => ar a (by revert a; decide)) fun x m => sc x (by revert x; decide)
  have num := w.numbers
  have e1 := sc "fuel" (by decide)
  have e2 := sc "walkEpoch" (by decide)
  have e3 := sc "stackTop" (by decide)
  have ec : cost t = cost s := by simp only [cost, e1, e2]
  exact ⟨w.regroup c3 c1 c2 (fun a m => ar a (by revert a; decide)) (sc "failureEpoch" (by decide)) (by rw [e2, ar "walkStamp" (by decide)]; exact w.stamps)
    ⟨by rw [e1]; exact num.fuel, by rw [e2]; exact num.epoch, by rw [ec]; exact num.cost, by rw [e3]; exact num.stack⟩
    ⟨fun a m => ar a fun q => m (by clear m; revert a; decide), fun x m => sc x fun q => m (by clear m; revert x; decide)⟩, c3, ec⟩

theorem Defines.group {s t} (d : Defines R s) (g : Grow s t) (ar : ∀ a, a ∉ groupTables → t.array a = s.array a)
    (sc : ∀ x, x ∉ groupCounts → t.scalar x = s.scalar x) : Defines R t := by
  intro c v k
  simp only [Visible, ar "constantJob" (by decide), ar "constantStage" (by decide), sc "currentDeclaration" (by decide), sc "currentStage" (by decide)] at v
  rw [ar "constantKind" (by decide)] at k
  obtain ⟨us, x, e, r⟩ := d c v k
  exact ⟨us, x, e.grow g (ar _ (by decide)) (ar _ (by decide)), r⟩

theorem Beyond.scalar {As Xs s x v} (g : Grow s { s with scalar := set s.scalar x v }) (m : x ∈ Xs) : Beyond As Xs s { s with scalar := set s.scalar x v } :=
  ⟨g, fun _ _ _ => rfl, fun y _ q => set_other _ (by rintro rfl; exact q m)⟩

/-- One part of the function `check_inductive`. -/
theorem wp_group {k n a f s} {Q : Flow → Frame → State → Prop}
    (e : dropParts k f_check_inductive.body = .seq a (dropParts (k + 1) f_check_inductive.body))
    (h : Wp program n a f s fun r g x => r = .next ∧ Wp program n (dropParts (k + 1) f_check_inductive.body) g x Q) :
    Wp program n (dropParts k f_check_inductive.body) f s Q := by
  rw [e, wp_seq]
  exact h.mono fun r g x ⟨e, w⟩ => ⟨fun _ => w, fun q => absurd e q⟩

/-- The loop that reads the names of the families. -/
def namesLoop : Stmt := firstPart (dropParts 7 f_check_inductive.body)

theorem names_loop {n s} {types : Nat} {start : Int} {f : Frame} (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535)
    (f1 : f "start" = start) (f2 : f "types" = types) (f3 : f "position" = 0) :
    Wp program n namesLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ x.scalar = s.scalar ∧
      (∀ a, a ≠ "groupNames" → x.array a = s.array a) ∧ ∀ j : Nat, j < types → x.array "groupNames" j = s.array "constructorList" (start + j) := by
  simp only [namesLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ types ∧ x.scalar = s.scalar ∧
      (∀ a, a ≠ "groupNames" → x.array a = s.array a) ∧ ∀ j : Nat, j < k → x.array "groupNames" j = s.array "constructorList" (start + j))
    ⟨fun _ _ => rfl, 0, by simpa using f3, by omega, rfl, fun _ _ => rfl, fun j q => absurd q (by omega)⟩ ?_
  rintro p g x _ ⟨keep, k, gi, le, sc, ar, all⟩
  have g1 : g "start" = start := by rw [keep _ (by decide)]; exact f1
  have g2 : g "types" = types := by rw [keep _ (by decide)]; exact f2
  simp [binary, truth, gi, g1, g2]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = types := by omega
    exact ⟨by simpa using keep, sc, by simpa using ar, all⟩
  rw [wrap_small (n := start + k) (by omega) (by omega), wrap_small (by omega) (by omega)]
  intros
  refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, k + 1, by omega, by omega, sc, fun a q => by rw [set_other _ q]; exact ar a q, fun j q => ?_⟩
  by_cases e : j = k
  · subst e; simp [setAt, ar "constructorList" (by decide)]
  · simp only [setAt]
    rw [ite_eq_right (by omega)]
    exact all j (by omega)

/-- What the kernel knows about the type `t` of the family `c` of a group with the parameters `Ps` and the universe `l0`. -/
structure FamilyRead (T : Typing R) (s : State) (c : Int) (t : Term) (Ps : List Term) (l0 : Level) : Prop where
  source : Holds s (s.array "constantType" c) t
  universes : s.array "constantLevels" c = s.scalar "familyUniverses"
  parameters : s.array "inductiveParameters" c = Ps.length
  typed : ∃ l, T.typed 1 t (.sort l)
  shape : ∃ P Is m l, (Opens 0 t Ps P ∨ Matches T t Ps P) ∧ Unrolls R Ps.length P Is m ∧ R m (.sort l) ∧ s.array "inductiveIndices" c = Is.length ∧
    l0.Equiv l

/-- The conditions for the type `t` of a family. -/
structure TypeSite (T : Typing R) (ok : Nat → Term → Prop) (shared : List Term → Term → Prop) (s : State) (c : Int) (t : Term) : Prop where
  source : Holds s (s.array "constantType" c) t
  closed : Closes t
  ready : T.ready 1 t
  shared : ∀ l, T.typed 1 t (.sort l) → shared [] t

/-- The state `x` after the types of the first `k` families. The stack has the parameters `Ps`. -/
structure TypesRead (T : Typing R) (framed : List Term → Prop) (s : State) (base : Int) (p k : Nat) (x : State) (Ps : List Term) (l0 : Level) : Prop where
  opened : ∃ z, Opened R base z 0 Ps x
  defines : Defines R x
  beyond : Beyond [] ["familyLevel"] s x
  paid : cost x ≤ cost s + 2 ^ 32 * k
  count : Ps.length = p
  closed : ∀ D ∈ Ps, Term.bound D = 0
  framed : framed Ps.reverse
  level : Den x (x.scalar "familyLevel") l0
  all : ∀ j : Nat, j < k → ∃ t, FamilyRead T s (s.array "groupNames" j) t Ps l0

/-- The loop for the types of the families. -/
def familiesLoop : Stmt := firstPart (dropParts 10 f_check_inductive.body)

theorem families_loop (K : Limits R ok) (H : Sharing T ok framed shared) (P : Comparing R) {n s base} {types p : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m) (w : Inv R s) (df : Defines R s)
    (sb : s.scalar "stackTop" = base) (pb : s.scalar "parameterBase" = base) (pc : s.scalar "parameterCount" = p) (fp : p ≤ 65535) (l2 : types ≤ 65535) (l3 : 0 < types)
    (room : cost s + 2 ^ 50 ≤ 2 ^ 61) (f2 : f "types" = types) (f3 : f "position" = 0)
    (site : ∀ j : Nat, j < types → ∃ t, TypeSite T ok shared s (s.array "groupNames" j) t) :
    Wp program n familiesLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ ∃ Ps l0, TypesRead T framed s base p types x Ps l0 := by
  simp only [familiesLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ types ∧ ((k = 0 ∧ x = s) ∨
      0 < k ∧ ∃ Ps l0, TypesRead T framed s base p k x Ps l0))
    ⟨fun _ _ => rfl, 0, by simpa using f3, by omega, .inl ⟨rfl, rfl⟩⟩ ?_
  rintro m g x _ ⟨keep, k, gi, le, st⟩
  have g2 : g "types" = types := by rw [keep _ (by decide)]; exact f2
  simp [binary, truth, gi, g2]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = types := by omega
    rcases st with ⟨e, _⟩ | ⟨_, st⟩
    · omega
    · exact ⟨by simpa using keep, st⟩
  obtain ⟨t, si⟩ := site k lt
  rw [wrap_small (by omega) (by omega)]
  have next : ∀ y, ¬y = "position" → set g "position" ((k : Int) + 1) y = f y := fun y q => by rw [set_other _ q]; exact keep y q
  rcases st with ⟨rfl, rfl⟩ | ⟨pos, Ps, l0, ⟨z, ox⟩, dx, bx, cx, lp, cp, fr, dl, all⟩
  · refine check_family_first (T := T) K hs hf w df rfl si.source si.closed si.ready (fun l ty => by simpa using H.limited (si.shared l ty)) pc (by rw [pb, sb]) (by omega) fun v Ps j fa => ?_
    refine ⟨next, 1, by simp, by omega, .inr ⟨by omega, Ps, ?_⟩⟩
    have ne : ∀ y, y ∉ groupCounts → (set v.scalar "familyLevel" j) y = v.scalar y := fun y q => set_other _ (by rintro rfl; exact q (by decide))
    obtain ⟨w1, g1, c1⟩ := fa.opened.went.inv.group (t := { v with scalar := set v.scalar "familyLevel" j }) (fun _ _ => rfl) ne
    have vc := fa.opened.went.cost
    have rc := rich_cost x
    obtain ⟨P0, Is, m0, l, op, un, re, ic, de⟩ := fa.shape
    obtain ⟨l1, ty⟩ := fa.typed
    refine ⟨l, ⟨⟨_, by rw [← sb]; exact fa.opened.restart w1 g1 rfl (ne "stackTop" (by decide))⟩, (df.rich.went fa.opened.went).group g1 (fun _ _ => rfl) ne,
      ((beyond_rich x).trans fa.opened.went.beyond).trans (.scalar g1 (by simp)), by rw [c1]; omega, fa.count, fa.closed,
      H.frame (H.opens op (si.shared l1 ty)), by simpa using g1.level _ _ de, fun i hi => ?_⟩⟩
    obtain rfl : i = 0 := by omega
    exact ⟨t, si.source, by simpa [rich] using fa.universes, by rw [fa.count]; exact fa.parameters, fa.typed,
      P0, Is, m0, l, .inl op, by rw [fa.count]; exact un, re, ic, fun _ => rfl⟩
  · have gn : x.array "groupNames" k = s.array "groupNames" k := by rw [bx.arrays _ (by decide) (by decide)]
    have old : ∀ a ∈ fixedNames, x.array a = s.array a := fun a q => bx.arrays a q (by simp)
    have k1 : (k : Int) * 1 ≤ 65535 := by omega
    refine check_family_later (T := T) K H P hs hf he ⟨.refl ox.went.inv, ox.context, ox.top⟩ dx gn (by omega)
      (by rw [old _ (by decide)]; exact bx.grow.holds si.source) si.closed si.ready si.shared (by omega) cp fr
      (by rw [bx.scalars _ (by decide) (by decide), lp]; exact pc) (by rw [bx.scalars _ (by decide) (by decide)]; exact pb) dl (by omega) fun v re => ?_
    have vc := re.opened.went.cost
    have rc := rich_cost x
    have bv := (beyond_rich (As := []) (Xs := ["familyLevel"]) x).trans re.opened.went.beyond
    refine ⟨next, k + 1, by omega, by omega, .inr ⟨by omega, Ps, l0, ⟨⟨_, re.opened⟩, dx.rich.went re.opened.went, bx.trans bv, by omega, lp, cp, fr, ?_, fun i hi => ?_⟩⟩⟩
    · rw [re.opened.went.scalars _ (by decide)]
      simpa [rich] using bv.grow.level _ _ dl
    by_cases e : i = k
    · subst e
      have u1 := re.universes
      have u2 := re.parameters
      obtain ⟨P0, Is, m0, l, op, un, rm, ic, le⟩ := re.shape
      change x.array _ _ = _ at u1 u2 ic
      rw [old _ (by decide)] at u1 u2 ic
      refine ⟨t, si.source, ?_, u2, re.typed, P0, Is, m0, l, .inr op, un, rm, ic, le⟩
      rw [u1, ← bx.scalars "familyUniverses" (by decide) (by decide)]; simp [rich]
    · exact all i (by omega)

/-- The families of the group with their parameters. -/
def headsOf (names : Int → Int) (ls : List Level) (Ps : List Term) (k : Nat) : List (Int × Term) :=
  (List.range k).map fun j : Nat => (names j, applied (.const (names j) ls) (locals 0 Ps))

theorem headsOf_length {names ls Ps k} : (headsOf names ls Ps k).length = k := by simp [headsOf]
theorem headsOf_succ {names ls Ps k} : headsOf names ls Ps (k + 1) = headsOf names ls Ps k ++ [(names k, applied (.const (names k) ls) (locals 0 Ps))] := by
  simp [headsOf, List.range_succ]

/-- The state with the family `c` at the place `k` of the table. The number `r` is its head. -/
def enrolled (v : State) (k r c : Int) : State :=
  { scalar := set v.scalar "familyCount" (k + 1)
    array := set (set v.array "familyHead" (setAt (v.array "familyHead") k r)) "familyName" (setAt (v.array "familyName") k c) }

/-- The loop that writes the table of families. -/
def headsLoop : Stmt := firstPart (dropParts 14 f_check_inductive.body)

theorem heads_loop {n base z s Ps lv ls} {types : Nat} {f : Frame} (o : Opened R base z 0 Ps s) (df : Defines R s)
    (pb : s.scalar "parameterBase" = base) (pc : s.scalar "parameterCount" = Ps.length) (fc : s.scalar "familyCount" = 0) (l2 : types ≤ 65535)
    (few : Ps.length ≤ 65535) (closed : ∀ D ∈ Ps, Term.bound D = 0) (hl : Lists s lv ls)
    (f1 : f "large" = lv) (f2 : f "types" = types) (f3 : f "position" = 0) :
    Wp program n headsLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ (∃ z, Opened R base z 0 Ps x) ∧ Defines R x ∧
      Beyond ["familyHead", "familyName"] ["familyCount"] s x ∧ cost x ≤ cost s ∧ Heads x (headsOf (s.array "groupNames") ls Ps types) := by
  simp only [headsLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ types ∧ (∃ z, Opened R base z 0 Ps x) ∧ Defines R x ∧
      Beyond ["familyHead", "familyName"] ["familyCount"] s x ∧ cost x ≤ cost s ∧ Heads x (headsOf (s.array "groupNames") ls Ps k))
    ⟨fun _ _ => rfl, 0, by simpa using f3, by omega, ⟨z, o⟩, df, .refl s, Int.le_refl _,
      ⟨by simpa [headsOf] using fc, by simp [headsOf], fun k q => absurd q (by simp [headsOf]), fun k q => absurd q (by simp [headsOf]), by simp [headsOf]⟩⟩ ?_
  rintro m g x _ ⟨keep, k, gi, le, ⟨z1, ox⟩, dx, bx, cx, hh⟩
  have g1 : g "large" = lv := by rw [keep _ (by decide)]; exact f1
  have g2 : g "types" = types := by rw [keep _ (by decide)]; exact f2
  have gn : x.array "groupNames" = s.array "groupNames" := bx.arrays _ (by decide) (by decide)
  simp [binary, truth, gi, g1, g2, gn]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = types := by omega
    exact ⟨by simpa using keep, ⟨z1, ox⟩, dx, bx, cx, hh⟩
  intros
  refine cell_step ox.went.inv (.const (bx.grow.lists hl)) fun u cu hu => ?_
  have ou := ox.later cu.1 (Int.le_refl _) cu.2
  rw [ou.went.scalars "parameterBase" (by decide), ← ox.went.scalars "parameterBase" (by decide), bx.scalars "parameterBase" (by decide) (by decide), pb,
    ou.went.scalars "parameterCount" (by decide), ← ox.went.scalars "parameterCount" (by decide), bx.scalars "parameterCount" (by decide) (by decide), pc]
  refine apply_locals (Ps := []) (Is := Ps) (b := base) (by simpa using ou) hu (by simp) fun v ov cv hv => ?_
  have hc := (hh.went cu.1).went cv.1
  have len := headsOf_length (names := s.array "groupNames") (ls := ls) (Ps := Ps) (k := k)
  have vf : v.scalar "familyCount" = k := by rw [hc.count, len]
  have vn : v.array "groupNames" = s.array "groupNames" := by rw [cv.1.arrays _ (by decide), cu.1.arrays _ (by decide), gn]
  rw [vf, vn, wrap_small (by omega) (by omega)]
  intros
  change _ ∧ ∃ k1 : Nat, _ ∧ _ ∧ (∃ z, Opened R base z 0 Ps (enrolled v k (v.scalar "result") (s.array "groupNames" k))) ∧
    Defines R (enrolled v k (v.scalar "result") (s.array "groupNames" k)) ∧
    Beyond _ _ s (enrolled v k (v.scalar "result") (s.array "groupNames" k)) ∧ cost (enrolled v k (v.scalar "result") (s.array "groupNames" k)) ≤ _ ∧
    Heads (enrolled v k (v.scalar "result") (s.array "groupNames" k)) _
  generalize et : enrolled v k (v.scalar "result") (s.array "groupNames" k) = y
  have ar : ∀ a, a ≠ "familyHead" → a ≠ "familyName" → y.array a = v.array a := fun a q1 q2 => by
    subst et; simp only [enrolled]; rw [set_other _ q2, set_other _ q1]
  have sc : ∀ a, a ≠ "familyCount" → y.scalar a = v.scalar a := fun a q => by subst et; simp only [enrolled]; exact set_other _ q
  have arg : ∀ a, a ∉ groupTables → y.array a = v.array a := fun a q => ar a (by rintro rfl; exact q (by decide)) (by rintro rfl; exact q (by decide))
  have scg : ∀ a, a ∉ groupCounts → y.scalar a = v.scalar a := fun a q => sc a (by rintro rfl; exact q (by decide))
  obtain ⟨w1, a2, a3⟩ := ov.went.inv.group arg scg
  have uc := cu.1.cost
  have vc := cv.1.cost
  refine ⟨fun z q => by rw [set_other _ q]; exact keep z q, k + 1, by omega, by omega,
    ⟨_, (show Opened R base _ 0 Ps v by simpa using ov).restart w1 a2 (ar _ (by decide) (by decide)) (sc _ (by decide))⟩,
    ((dx.went cu.1).went cv.1).group a2 arg scg, ((bx.trans cu.1.beyond).trans cv.1.beyond).trans ⟨a2, fun a _ q => ar a (by simp at q; exact q.1) (by simp at q; exact q.2),
      fun a _ q => sc a (by simpa using q)⟩, by omega, ?_⟩
  rw [headsOf_succ]
  refine hc.add (r := v.scalar "result") a2 (by rw [len]; omega) (a2.holds (by simpa using hv)) ?_ (by subst et; simp [enrolled, len]) (by subst et; simp [enrolled, len]) (by subst et; simp [enrolled, len])
  refine closes_applied.2 ⟨rfl, fun D q => ?_⟩
  simp only [locals, List.mem_reverse, List.mem_mapIdx] at q
  obtain ⟨i, hi, rfl⟩ := q
  rfl

/-- What the kernel knows about the type `t` and the numbers of the constructor `c`. It is the constructor `i` of the family `owner`. -/
structure HeaderRead (T : Typing R) (shared : List Term → Term → Prop) (s : State) (c owner i : Int) (t : Term) (Ps : List Term) (P : Term) : Prop where
  source : Holds s (s.array "constantType" c) t
  kind : s.array "constantKind" c = 7
  job : s.array "constantJob" c = s.scalar "currentDeclaration"
  family : s.array "constructorInductive" c = owner
  place : s.array "constructorIndex" c = i
  parameters : s.array "constructorParameters" c = Ps.length
  universes : s.array "constantLevels" c = s.scalar "familyUniverses"
  known : s.array "nameKnown" c = 0 ∨ s.array "nameParent" c = owner
  typed : ∃ l, T.typed 1 t (.sort l)
  starts : Matches T t Ps P
  shared : shared Ps.reverse P

/-- The headers of the first `k` constructors of the family `owner`. -/
def HeadersRead (T : Typing R) (shared : List Term → Term → Prop) (s : State) (owner : Int) (Ps : List Term) (k : Nat) : Prop :=
  ∀ i : Nat, i < k → ∃ t P, HeaderRead T shared s (s.array "constructorList" (s.array "inductiveConstructorStart" owner + i)) owner i t Ps P

/-- The state during the loops for the headers. -/
structure HeadersState (R : Setting) (s : State) (base : Int) (Ps : List Term) (count : Nat) (x : State) : Prop where
  opened : ∃ z, Opened R base z 0 Ps x
  defines : Defines R x
  beyond : Beyond [] [] s x
  paid : cost x ≤ cost s + 2 ^ 32 * count

def headersLoop : Stmt := firstPart (dropParts 17 f_check_inductive.body)
def ownHeadersLoop : Stmt := match headersLoop with
  | .loop _ (.seq _ (.seq _ l)) _ => l
  | _ => .skip

theorem own_headers_loop (K : Limits R ok) (H : Sharing T ok framed shared) {n s base Ps x0 c ks} {done number j : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m) (st : HeadersState R s base Ps done x0) (few : Ps.length ≤ 65535)
    (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse) (pc : s.scalar "parameterCount" = Ps.length) (pb : s.scalar "parameterBase" = base)
    (room : cost s + 2 ^ 50 ≤ 2 ^ 61) (total : done + number ≤ 65535) (gn : s.array "groupNames" j = c) (mk : Makers s c ks number)
    (site : ∀ i : Nat, i < number → ∃ t, TypeSite T ok shared s (s.array "constructorList" (ks + i)) t)
    (f1 : f "owner" = c) (f2 : f "position" = j) (f3 : f "index" = 0) :
    Wp program n ownHeadersLoop f x0 fun r g x => r = .next ∧ (∀ y, y ≠ "index" → g y = f y) ∧ HeadersState R s base Ps (done + number) x ∧
      HeadersRead T shared s c Ps number := by
  simp only [ownHeadersLoop, headersLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → g y = f y) ∧ ∃ k : Nat, g "index" = k ∧ k ≤ number ∧ HeadersState R s base Ps (done + k) x ∧
      HeadersRead T shared s c Ps k) ⟨fun _ _ => rfl, 0, by simpa using f3, by omega, by simpa using st, fun i q => absurd q (by omega)⟩ ?_
  rintro m g x _ ⟨keep, k, gi, le, ⟨⟨z, ox⟩, dx, bx, cx⟩, all⟩
  have g1 : g "owner" = c := by rw [keep _ (by decide)]; exact f1
  have g2 : g "position" = j := by rw [keep _ (by decide)]; exact f2
  have old : ∀ a ∈ fixedNames, x.array a = s.array a := fun a q => bx.arrays a q (by simp)
  have l1 := mk.low
  have l2 := mk.small
  simp [binary, truth, gi, g1, g2, old "inductiveConstructorCount" (by decide), old "inductiveConstructorStart" (by decide), old "constructorList" (by decide),
    mk.start, mk.total]
  intros
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = number := by omega
    exact ⟨by simpa using keep, ⟨⟨z, ox⟩, dx, bx, cx⟩, all⟩
  obtain ⟨t, si⟩ := site k lt
  rw [wrap_small (n := ks + k) (by omega) (by omega), wrap_small (n := (k : Int) + 1) (by omega) (by omega)]
  intros
  refine check_header (T := T) K H hs he ⟨.refl ox.went.inv, ox.context, ox.top⟩ dx (by rw [old _ (by decide)]; exact bx.grow.holds si.source)
    si.closed si.ready si.shared few closed fr (by rw [bx.scalars _ (by decide) (by simp)]; exact pc) (by rw [bx.scalars _ (by decide) (by simp)]; exact pb)
    (by omega) fun v P0 hd sp => ?_
  have vc := hd.opened.went.cost
  have rc := rich_cost x
  refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, k + 1, by omega, by omega,
    ⟨⟨_, hd.opened⟩, dx.rich.went hd.opened.went, (bx.trans (beyond_rich x)).trans hd.opened.went.beyond, by omega⟩, fun i hi => ?_⟩
  by_cases e : i = k
  · subst e
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, _, _, k8, k9⟩ := hd
    change x.array _ _ = _ at k1 k2 k3 k4 k5 k6
    change x.array _ _ = _ ∨ x.array _ _ = _ at k7
    have cur : ∀ y ∈ fixedCounts, (rich x).scalar y = s.scalar y := fun y q => by
      rw [(beyond_rich (As := []) (Xs := []) x).scalars _ q (by simp), bx.scalars _ q (by simp)]
    rw [cur _ (by decide)] at k2 k6
    rw [old _ (by decide)] at k1 k2 k3 k4 k5 k6
    rw [old "nameKnown" (by decide), old "nameParent" (by decide), old "groupNames" (by decide), gn] at k7
    rw [old "groupNames" (by decide), gn] at k3
    exact ⟨t, P0, by rw [mk.start]; exact ⟨si.source, k1, k2, k3, k4, k5, k6, k7, k8, k9, sp⟩⟩
  · exact all i (by omega)

theorem headers_loop (K : Limits R ok) (H : Sharing T ok framed shared) {n s base Ps z} {number : Nat → Nat} {starts : Nat → Int} {types : Nat} {f : Frame}
    (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m) (o : Opened R base z 0 Ps s) (df : Defines R s) (few : Ps.length ≤ 65535)
    (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse) (pc : s.scalar "parameterCount" = Ps.length) (pb : s.scalar "parameterBase" = base)
    (room : cost s + 2 ^ 50 ≤ 2 ^ 61) (total : before number types ≤ 65535) (l2 : types ≤ 65535)
    (mk : ∀ j : Nat, j < types → Makers s (s.array "groupNames" j) (starts j) (number j))
    (site : ∀ j : Nat, j < types → ∀ i : Nat, i < number j → ∃ t, TypeSite T ok shared s (s.array "constructorList" (starts j + i)) t)
    (f1 : f "types" = types) (f2 : f "position" = 0) :
    Wp program n headersLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "position" → g y = f y) ∧
      HeadersState R s base Ps (before number types) x ∧ ∀ j : Nat, j < types → HeadersRead T shared s (s.array "groupNames" j) Ps (number j) := by
  simp only [headersLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "index" → y ≠ "owner" → y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ types ∧
      HeadersState R s base Ps (before number k) x ∧ ∀ j : Nat, j < k → HeadersRead T shared s (s.array "groupNames" j) Ps (number j))
    ⟨fun _ _ _ _ => rfl, 0, by simpa using f2, by omega, ⟨⟨z, o⟩, df, .refl s, by simp [before]⟩, fun i q => absurd q (by omega)⟩ ?_
  rintro m g x _ ⟨keep, k, gi, le, st, all⟩
  have g1 : g "types" = types := by rw [keep _ (by decide) (by decide) (by decide)]; exact f1
  have gn : x.array "groupNames" = s.array "groupNames" := st.beyond.arrays _ (by decide) (by simp)
  simp [binary, truth, gi, g1, gn]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = types := by omega
    exact ⟨by simpa using keep, st, all⟩
  intros
  have b1 : before number (k + 1) ≤ before number types := before_le lt
  simp only [before] at b1
  have loop := fun (f : Frame) f1 f2 f3 => own_headers_loop (n := m) (f := f) (T := T) K H hs he st few closed fr pc pb room (by omega) (rfl : _ = s.array "groupNames" k)
    (mk k lt) (site k lt) f1 f2 f3
  simp only [ownHeadersLoop, headersLoop, firstPart, dropParts, f_check_inductive] at loop
  refine (loop _ (by simp) (by simpa using gi) (by simp)).mono fun r g' x' ⟨er, keep', st', re⟩ => ?_
  subst er
  have g3 : g' "position" = k := by rw [keep' _ (by decide)]; simpa using gi
  simp only [g3]
  rw [wrap_small (by omega) (by omega)]
  refine ⟨fun y q1 q2 q3 => ?_, k + 1, by omega, by omega, by simpa [before] using st', fun i hi => ?_⟩
  · rw [set_other _ q3, keep' _ q1]
    simp [q1, q2]
    exact keep y q1 q2 q3
  · by_cases e : i = k
    · subst e; exact re
    · exact all i (by omega)

/-- The loop that compares the three flags of each family. -/
def flagsLoop : Stmt := firstPart (dropParts 21 f_check_inductive.body)

theorem flags_loop {n s} {types : Nat} {f : Frame} (l2 : types ≤ 65535) (f1 : f "types" = types) (f2 : f "position" = 0)
    (fc : 0 ≤ s.scalar "familyCount" ∧ s.scalar "familyCount" ≤ 2 ^ 40) :
    Wp program n flagsLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ x = s ∧ ∀ j : Nat, j < types →
      s.array "inductiveRecursive" (s.array "groupNames" j) = s.scalar "recursiveSeen" ∧
      s.array "inductiveReflexive" (s.array "groupNames" j) = s.scalar "reflexiveSeen" ∧
      s.array "inductiveNested" (s.array "groupNames" j) = s.scalar "familyCount" - types := by
  simp only [flagsLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ x = s ∧ ∃ k : Nat, g "position" = k ∧ k ≤ types ∧ ∀ j : Nat, j < k →
      s.array "inductiveRecursive" (s.array "groupNames" j) = s.scalar "recursiveSeen" ∧
      s.array "inductiveReflexive" (s.array "groupNames" j) = s.scalar "reflexiveSeen" ∧
      s.array "inductiveNested" (s.array "groupNames" j) = s.scalar "familyCount" - types)
    ⟨fun _ _ => rfl, rfl, 0, by simpa using f2, by omega, fun i q => absurd q (by omega)⟩ ?_
  rintro m g x _ ⟨keep, rfl, k, gi, le, all⟩
  have g1 : g "types" = types := by rw [keep _ (by decide)]; exact f1
  simp [binary, truth, gi, g1]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = types := by omega
    exact ⟨by simpa using keep, all⟩
  rw [wrap_small (n := x.scalar "familyCount" - types) (by omega) (by omega), wrap_small (by omega) (by omega)]
  intros
  refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, k + 1, by omega, by omega, fun i hi => ?_⟩
  by_cases e : i = k
  · subst e; exact ⟨by assumption, by assumption, by assumption⟩
  · exact all i (by omega)

theorem fits_below : ∀ {n : Nat} {l : List Nat}, l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons a l => exact absurd (h a (by simp)) (by omega)
  | n + 1, l, d, h => by
    have e := fits_below (n := n) (l := l.erase n) (d.erase n) fun x m => by
      have := h x (List.mem_of_mem_erase m)
      have : x ≠ n := by rintro rfl; exact (d.mem_erase_iff.1 m).1 rfl
      omega
    rw [List.length_erase] at e
    split at e <;> omega

/-- When `n` different numbers are less than `n`, each number less than `n` is one of them. -/
theorem fills_below {n : Nat} {l : List Nat} (d : l.Nodup) (h : ∀ x ∈ l, x < n) (e : l.length = n) : ∀ i, i < n → i ∈ l := by
  intro i hi
  apply Classical.byContradiction
  intro q
  have := fits_below (n := n) (l := i :: l) (List.nodup_cons.2 ⟨q, d⟩) (fun x m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact hi
    · exact h x m)
  simp at this
  omega

/-- The loop that clears the names of the recursors. -/
def clearLoop : Stmt := firstPart (dropParts 25 f_check_inductive.body)

theorem clear_loop {n s} {count : Nat} {f : Frame} (l2 : count ≤ 65535) (f1 : f "recursors" = count) (f2 : f "position" = 0) :
    Wp program n clearLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ x.scalar = s.scalar ∧
      (∀ a, a ≠ "recursorName" → x.array a = s.array a) ∧ ∀ j : Nat, j < count → x.array "recursorName" j = 0 := by
  simp only [clearLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ count ∧ x.scalar = s.scalar ∧
      (∀ a, a ≠ "recursorName" → x.array a = s.array a) ∧ ∀ j : Nat, j < k → x.array "recursorName" j = 0)
    ⟨fun _ _ => rfl, 0, by simpa using f2, by omega, rfl, fun _ _ => rfl, fun j q => absurd q (by omega)⟩ ?_
  rintro p g x _ ⟨keep, k, gi, le, sc, ar, all⟩
  have g1 : g "recursors" = count := by rw [keep _ (by decide)]; exact f1
  simp [binary, truth, gi, g1]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = count := by omega
    exact ⟨by simpa using keep, sc, by simpa using ar, all⟩
  rw [wrap_small (by omega) (by omega)]
  intros
  refine ⟨fun y q => by rw [set_other _ q]; exact keep y q, k + 1, by omega, by omega, sc, fun a q => by rw [set_other _ q]; exact ar a q, fun j q => ?_⟩
  by_cases e : j = k
  · subst e; simp [setAt]
  · simp only [setAt]
    rw [ite_eq_right (by omega)]
    exact all j (by omega)

/-- The conditions for the recursor `c` with the type `t`. -/
structure NameSite (s : State) (c : Int) (t : Term) : Prop where
  source : Holds s (s.array "constantType" c) t
  size : ∀ k b, Under t k b → k ≤ 2 ^ 40
  start : 0 ≤ s.array "textStart" (s.array "nameText" c) ∧ s.array "textStart" (s.array "nameText" c) ≤ 2 ^ 60
  length : s.array "textLength" (s.array "nameText" c) ≤ 2 ^ 60
  real : c ≠ 0

/-- The recursor `c` belongs to the family `position`: its name is correct, and the head of its result is the motive of the family. -/
def Named (s : State) (p count : Nat) (c : Int) (position : Nat) : Prop := Recursor s c position ∧ ∃ t v vs, Holds s (s.array "constantType" c) t ∧
  Under t (v + 1 + p + position) (applied (.var v) vs)

/-- The loop that gives a recursor to each family. -/
def assignLoop : Stmt := firstPart (dropParts 27 f_check_inductive.body)

theorem assign_loop {n s base z Ps} {start : Int} {types count p : Nat} {f : Frame} (o : Opened R base z 0 Ps s) (df : Defines R s)
    (l1 : 0 ≤ start ∧ start ≤ 2 ^ 40) (l2 : types ≤ 65535) (l3 : count ≤ 65535) (pc : s.scalar "parameterCount" = p) (fp : p ≤ 65535)
    (og : 0 ≤ s.scalar "originalCount" ∧ s.scalar "originalCount" ≤ 2 ^ 40) (fc : s.scalar "familyCount" = count)
    (empty : ∀ j : Nat, j < count → s.array "recursorName" j = 0)
    (site : ∀ i : Nat, i < count → ∃ t, NameSite s (s.array "constructorList" (start + types + i)) t)
    (f1 : f "recursors" = count) (f2 : f "start" = start) (f3 : f "types" = types) (f4 : f "position" = 0) :
    Wp program n assignLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "position" → g y = f y) ∧ (∃ z, Opened R base z 0 Ps x) ∧ Defines R x ∧
      Beyond ["recursorName"] [] s x ∧ cost x = cost s ∧ (∀ a, a ≠ "recursorName" → x.array a = s.array a) ∧ ∀ j : Nat, j < count → ∃ i : Nat, i < count ∧
        x.array "recursorName" j = s.array "constructorList" (start + types + i) ∧ Named s p count (s.array "constructorList" (start + types + i)) j := by
  simp only [assignLoop, firstPart, dropParts, f_check_inductive]
  refine wp_loop (fun g x => (∀ y, y ≠ "position" → g y = f y) ∧ ∃ k : Nat, g "position" = k ∧ k ≤ count ∧ (∃ z, Opened R base z 0 Ps x) ∧ Defines R x ∧
      Beyond ["recursorName"] [] s x ∧ cost x = cost s ∧ (∀ a, a ≠ "recursorName" → x.array a = s.array a) ∧
      ∃ qs : List Nat, qs.Nodup ∧ (∀ q ∈ qs, q < count) ∧ qs.length = k ∧ ∀ j ∈ qs, ∃ i : Nat, i < count ∧
        x.array "recursorName" j = s.array "constructorList" (start + types + i) ∧ Named s p count (s.array "constructorList" (start + types + i)) j)
    ⟨fun _ _ => rfl, 0, by simpa using f4, by omega, ⟨z, o⟩, df, .refl s, rfl, fun _ _ => rfl, [], by simp, by simp, rfl, by simp⟩ ?_
  rintro m g x _ ⟨keep, k, gi, le, ⟨z1, ox⟩, dx, bx, cx, ar, qs, nd, lo, lq, all⟩
  have g1 : g "recursors" = count := by rw [keep _ (by decide)]; exact f1
  have g2 : g "start" = start := by rw [keep _ (by decide)]; exact f2
  have g3 : g "types" = types := by rw [keep _ (by decide)]; exact f3
  simp [binary, truth, gi, g1, g2, g3]
  refine ⟨fun e => ?_, fun lt => ?_⟩
  · obtain rfl : k = count := by omega
    exact ⟨by simpa using keep, ⟨z1, ox⟩, dx, bx, cx, by simpa using ar, fun j hj => all j (fills_below nd lo lq j hj)⟩
  have lt : k < count := by omega
  obtain ⟨t, si⟩ := site k lt
  rw [ar "constructorList" (by decide), wrap_small (n := start + types) (by omega) (by omega), wrap_small (n := start + types + k) (by omega) (by omega),
    wrap_small (n := (k : Int) + 1) (by omega) (by omega)]
  intros
  refine assign_recursor_step (p := p) ox.went.inv.core (by rw [ar _ (by decide)]; exact bx.grow.holds si.source) si.size
    (by rw [bx.scalars _ (by decide) (by simp)]; exact pc) fp (by rw [bx.scalars _ (by decide) (by simp)]; exact og)
    (by rw [ar "nameText" (by decide), ar "textStart" (by decide)]; exact si.start)
    (by rw [ar "nameText" (by decide), ar "textLength" (by decide)]; exact si.length) fun q c v vs j un ec lq' free re => ?_
  rw [bx.scalars _ (by decide) (by simp), fc] at lq'
  have c0 := si.real
  change _ ∧ ∃ k1 : Nat, _ ∧ _ ∧ (∃ z, Opened R base z 0 Ps { assigned x q (s.array "constructorList" (start + types + k)) with scalar := set x.scalar "result" j }) ∧ _
  have w1 := ox.went.inv.result (base := x.scalar "stackTop") j
  have o1 := ox.later w1 (Int.le_refl _) (by simp)
  obtain ⟨w2, a2, a3⟩ := o1.went.inv.group (t := { assigned x q (s.array "constructorList" (start + types + k)) with scalar := set x.scalar "result" j })
    (fun a m => set_other _ (by rintro rfl; exact m (by decide))) fun _ _ => rfl
  have d2 := (dx.went w1).group a2 (fun a m => set_other _ (by rintro rfl; exact m (by decide))) fun _ _ => rfl
  have b2 : Beyond ["recursorName"] [] { x with scalar := set x.scalar "result" j }
      { assigned x q (s.array "constructorList" (start + types + k)) with scalar := set x.scalar "result" j } :=
    ⟨a2, fun a _ m => set_other _ (by simpa using m), fun _ _ _ => rfl⟩
  have fr : q ∉ qs := fun m => by
    obtain ⟨i, hi, e, _⟩ := all q m
    obtain ⟨_, si'⟩ := site i hi
    exact si'.real (e.symm.trans free)
  refine ⟨fun y m => by rw [set_other _ m]; exact keep y m, k + 1, by omega, by omega, ⟨_, o1.restart w2 a2 (by simp [assigned]) rfl⟩, d2,
    (bx.trans w1.beyond).trans b2, by rw [a3, ← cx]; simp [cost], fun a m => (set_other _ m).trans (ar a m), q :: qs, List.nodup_cons.2 ⟨fr, nd⟩,
    fun y m => ?_, by simp [lq], fun y m => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · omega
    · exact lo y m
  · by_cases e : y = q
    · subst e
      refine ⟨k, lt, by simp [assigned, setAt], re.of (fun a m => ar a (by rintro rfl; revert m; decide)) (bx.scalars _ (by decide) (by simp)), t, v, vs, si.source, ?_⟩
      rw [← ec]; exact un
    · obtain ⟨i, hi, e1, e2⟩ := all y ((List.mem_cons.1 m).resolve_left e)
      refine ⟨i, hi, ?_, e2⟩
      simp only [assigned, set_same, setAt]
      rw [ite_eq_right (by omega)]
      exact e1
end Lanoda.Shell
