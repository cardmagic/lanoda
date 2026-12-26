import Lanoda.Shell.Enlarge
/-! Universe parameters in the typed theory. A judgment stays true when levels replace its parameters, and equal levels give equal
terms. Thus a checked declaration keeps the theory lawful. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form
variable {W : World} {us ms : List Nat} {g h : Nat → Level}

def _root_.Lanoda.Full.Form.inst (g : Nat → Level) : Form → Form
  | typed e A => typed (e.inst g) (A.inst g)
  | same a b A => same (a.inst g) (b.inst g) (A.inst g)

theorem inst_subst (g) (a e : Expr) : ∀ k, (e.subst a k).inst g = (e.inst g).subst (a.inst g) k := by
  induction e with
  | bvar i =>
    intro k
    simp only [Expr.inst, Expr.subst]
    repeat' split
    all_goals first | rfl | exact (inst_lift ..).symm
  | _ => intros; simp_all [Expr.inst, Expr.subst]

theorem inst_apps (g) : ∀ (as : List Expr) (e : Expr), (apps e as).inst g = apps (e.inst g) (as.map (Expr.inst g))
  | [], _ => rfl
  | a :: as, e => inst_apps g as (.app e a)

theorem _root_.Lanoda.Full.Peel.inst (g) {T as B} (p : Peel T as B) : Peel (T.inst g) (as.map (Expr.inst g)) (B.inst g) := by
  induction p with
  | nil => exact .nil
  | cons _ ih => rw [inst_subst] at ih; exact .cons ih

/-- Each level in the term has only the parameters `ps`. -/
def Levelled (ps : List Nat) : Expr → Prop
  | .bvar _ => True
  | .sort l => l.Scoped ps
  | .const _ ls => ∀ l ∈ ls, l.Scoped ps
  | .app f a => Levelled ps f ∧ Levelled ps a
  | .lam d b => Levelled ps d ∧ Levelled ps b
  | .pi d b => Levelled ps d ∧ Levelled ps b
  | .letE t b v => Levelled ps t ∧ Levelled ps b ∧ Levelled ps v
  | .proj _ _ e => Levelled ps e

theorem within_of_subst {ps} {a e : Expr} : ∀ {k}, Levelled ps (e.subst a k) → Levelled ps e := by
  induction e with
  | bvar i => intros; trivial
  | sort | const => exact id
  | app f a x y => exact fun q => ⟨x q.1, y q.2⟩
  | lam f a x y | pi f a x y => exact fun q => ⟨x q.1, y q.2⟩
  | letE t b v x y z => exact fun q => ⟨x q.1, y q.2.1, z q.2.2⟩
  | proj _ _ _ x => exact fun q => x q

theorem Judge.within {G J} (j : Judge W us G J) : ∀ {e A}, J = typed e A → Levelled us e := by
  induction j with
  | conv _ _ x _ => intro e A q; cases q; exact x rfl
  | bvar => intro e A q; cases q; trivial
  | sort a => intro e A q; cases q; exact a
  | const _ _ c => intro e A q; cases q; exact c
  | app _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | lam _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | pi _ _ x y => intro e A q; cases q; exact ⟨x rfl, y rfl⟩
  | letE _ _ _ x y z => intro e A q; cases q; exact ⟨x rfl, within_of_subst (z rfl), y rfl⟩
  | proj _ _ _ _ _ _ _ x => intro e A q; cases q; have := x rfl; exact this
  | _ => intro e A q; cases q

theorem scoped_inst (k : ∀ p ∈ us, (g p).Scoped ms) : ∀ {l : Level}, l.Scoped us → (l.inst g).Scoped ms
  | .zero, _ => trivial
  | .succ a, q => scoped_inst (l := a) k q
  | .max _ _, q => ⟨scoped_inst k q.1, scoped_inst k q.2⟩
  | .imax _ _, q => ⟨scoped_inst k q.1, scoped_inst k q.2⟩
  | .param _, q => k _ q

theorem equiv_inst (k : ∀ p ∈ us, (g p).Equiv (h p)) : ∀ {l : Level}, l.Scoped us → (l.inst g).Equiv (l.inst h)
  | .zero, _ => fun _ => rfl
  | .succ _, q => equiv_succ (equiv_inst k q)
  | .max _ _, q => equiv_max (equiv_inst k q.1) (equiv_inst k q.2)
  | .imax _ _, q => equiv_imax (equiv_inst k q.1) (equiv_inst k q.2)
  | .param _, q => k _ q

theorem equiv_same (g) {l m : Level} (q : l.Equiv m) : (l.inst g).Equiv (m.inst g) := fun v => by
  rw [inst_eval, inst_eval]; exact q _

theorem all_inst (k : ∀ p ∈ us, (g p).Scoped ms) {ls : List Level} (q : ∀ l ∈ ls, l.Scoped us) :
    ∀ l ∈ ls.map (Level.inst g), l.Scoped ms := by
  intro l m
  obtain ⟨a, n, rfl⟩ := List.mem_map.1 m
  exact scoped_inst k (q a n)

theorem levels_inst (g) {ls ks} (q : LevelsEquiv ls ks) : LevelsEquiv (ls.map (Level.inst g)) (ks.map (Level.inst g)) := by
  induction q with
  | nil => exact .nil
  | cons a _ ih => exact .cons (equiv_same g a) ih

theorem levels_vary (k : ∀ p ∈ us, (g p).Equiv (h p)) : ∀ {ls : List Level}, (∀ l ∈ ls, l.Scoped us) →
    LevelsEquiv (ls.map (Level.inst g)) (ls.map (Level.inst h))
  | [], _ => .nil
  | l :: _, q => .cons (equiv_inst k (q l (by simp))) (levels_vary k fun m p => q m (by simp [p]))

theorem assign_inst (g) {p} : ∀ {ps ls}, ls.length = ps.length → p ∈ ps → (assign ps ls p).inst g = assign ps (ls.map (Level.inst g)) p
  | q :: ps, [], len, _ => by simp at len
  | q :: ps, l :: ls, len, m => by
    simp only [assign, List.map_cons]
    split
    · rfl
    · rename_i ne
      exact assign_inst g (by simpa using len) ((List.mem_cons.1 m).resolve_left fun e => ne e.symm)

theorem level_assign (g) {ps ls} (len : ls.length = ps.length) : ∀ {l : Level}, l.Scoped ps →
    (l.inst (assign ps ls)).inst g = l.inst (assign ps (ls.map (Level.inst g)))
  | .zero, _ => rfl
  | .succ _, q => congrArg Level.succ (level_assign g len q)
  | .max _ _, q => by simp only [Level.inst, level_assign g len q.1, level_assign g len q.2]
  | .imax _ _, q => by simp only [Level.inst, level_assign g len q.1, level_assign g len q.2]
  | .param _, q => assign_inst g len q

theorem Levelled.assign (g) {ps ls} (len : ls.length = ps.length) {e : Expr} (w : Levelled ps e) :
    (e.inst (assign ps ls)).inst g = e.inst (assign ps (ls.map (Level.inst g))) := by
  induction e with
  | bvar => rfl
  | sort l => exact congrArg Expr.sort (level_assign g len w)
  | const c ks =>
    simp only [Expr.inst, List.map_map]
    exact congrArg (Expr.const c) (List.map_congr_left fun l m => level_assign g len (w l m))
  | app f a x y => simp only [Expr.inst, x w.1, y w.2]
  | lam f a x y | pi f a x y => simp only [Expr.inst, x w.1, y w.2]
  | letE t b v x y z => simp only [Expr.inst, x w.1, y w.2.1, z w.2.2]
  | proj _ _ _ x => simp only [Expr.inst, x w]

theorem assign_scoped {p} : ∀ {ps ls}, ls.length = ps.length → (∀ l ∈ ls, l.Scoped ms) → p ∈ ps → (assign ps ls p).Scoped ms
  | _ :: _, [], len, _, _ => by simp at len
  | q :: ps, l :: ls, len, sc, m => by
    simp only [assign]
    split
    · exact sc l (by simp)
    · rename_i ne
      exact assign_scoped (by simpa using len) (fun k n => sc k (by simp [n])) ((List.mem_cons.1 m).resolve_left fun e => ne e.symm)

theorem assign_equiv {ls ks} (q : LevelsEquiv ls ks) : ∀ ps p, (assign ps ls p).Equiv (assign ps ks p) := by
  induction q with
  | nil => intro ps p; cases ps <;> exact fun _ => rfl
  | cons a _ ih =>
    intro ps p
    cases ps with
    | nil => exact fun _ => rfl
    | cons r ps =>
      simp only [assign]
      split
      · exact a
      · exact ih ps p

/-- The declarations of the theory use only their own universe parameters. -/
structure Tame (W : World) : Prop where
  constant : ∀ {c k}, W.constants c = some k → Levelled k.params k.type
  rule : ∀ {r}, W.rules r → Levelled r.params r.left ∧ Levelled r.params r.right ∧ Levelled r.params r.type
  shape : ∀ {c S i T}, W.shapes c = some S → S.field i = some T → Levelled S.levels T

/-- A judgment stays true when levels replace the universe parameters. -/
theorem Judge.inst (tm : Tame W) (k : ∀ p ∈ us, (g p).Scoped ms) {G J} (j : Judge W us G J) :
    Judge W ms (G.map (Expr.inst g)) (J.inst g) := by
  induction j with
  | @bvar G i A q =>
    have := Judge.bvar (W := W) (us := ms) (G := G.map (Expr.inst g)) (i := i) (A := A.inst g) (by simp [q])
    rwa [inst_lift] at this
  | sort a => exact .sort (scoped_inst k a)
  | const a len c =>
    simp only [Form.inst, (tm.constant a).assign g len]
    exact .const a (by simpa using len) (all_inst k c)
  | app _ _ x y => simp only [Form.inst, inst_subst]; exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => simp only [Form.inst, inst_subst] at z; exact .letE x y z
  | conv _ _ x y => exact .conv x y
  | refl _ x => exact .refl x
  | symm _ x => exact .symm x
  | trans _ _ x y => exact .trans x y
  | sameSort a b c => exact .sameSort (scoped_inst k a) (scoped_inst k b) (equiv_same g c)
  | sameConst a len c e q =>
    simp only [Form.inst, (tm.constant a).assign g len]
    exact .sameConst a (by simpa using len) (all_inst k c) (all_inst k e) (levels_inst g q)
  | sameApp _ _ x y => simp only [Form.inst, inst_subst]; exact .sameApp x y
  | sameLam _ _ x y => exact .sameLam x y
  | samePi _ _ x y => exact .samePi x y
  | sameConv _ _ x y => exact .sameConv x y
  | beta _ _ x y => simp only [Form.inst, inst_subst]; exact .beta x y
  | zeta _ _ _ x y z => simp only [Form.inst, inst_subst] at z ⊢; exact .zeta x y z
  | eta _ x => simp only [Form.inst, Expr.inst, ← inst_lift]; exact .eta x
  | irrelevant _ _ _ x y z => exact .irrelevant x y z
  | rule a len c =>
    obtain ⟨p, q, r⟩ := tm.rule a
    simp only [Form.inst, p.assign g len, q.assign g len, r.assign g len]
    exact .rule a (by simpa using len) (all_inst k c)
  | proj a b len c n _ q x =>
    have q := q.inst g
    rw [(tm.shape a b).assign g len, List.map_append] at q
    simp only [Form.inst, inst_apps] at x
    exact .proj a b (by simpa using len) (all_inst k c) (by simpa using n) x q
  | sameProj a b len c n _ q x =>
    have q := q.inst g
    rw [(tm.shape a b).assign g len, List.map_append] at q
    simp only [Form.inst, inst_apps] at x
    exact .sameProj a b (by simpa using len) (all_inst k c) (by simpa using n) x q
  | field a b len c n s e _ q x =>
    have q := q.inst g
    rw [(tm.shape a b).assign g len, List.map_append] at q
    simp only [List.map_cons, List.map_nil, inst_apps, List.map_append] at q
    simp only [Form.inst, inst_apps, List.map_append] at x
    simp only [Form.inst, Expr.inst, inst_apps, List.map_append]
    exact .field a b (by simpa using len) (all_inst k c) (by simpa using n) (by simpa using s) (by simp [e]) x q
  | record a b len c n _ x =>
    simp only [Form.inst, inst_apps] at x
    have := Judge.record a b (by simpa using len) (all_inst k c) (by simpa using n) x
    simpa only [Form.inst, inst_apps, List.map_append, List.map_map, Function.comp_def, Expr.inst] using this

theorem _root_.Lanoda.Full.Sound.inst (tm : Tame W) (k : ∀ p ∈ us, (g p).Scoped ms) {G} (s : Lanoda.Full.Sound W us G) :
    Lanoda.Full.Sound W ms (G.map (Expr.inst g)) := by
  induction s with
  | nil => exact .nil
  | cons _ j ih => exact .cons ih (Judge.inst tm k j)

/-- Equal levels give equal terms. -/
theorem Judge.vary (tm : Tame W) (sw : Sealed W) (lw : Lawful W ms) (k : ∀ p ∈ us, (g p).Scoped ms)
    (k' : ∀ p ∈ us, (h p).Scoped ms) (q : ∀ p ∈ us, (g p).Equiv (h p)) {G J} (j : Judge W us G J) :
    Lanoda.Full.Sound W us G → ∀ {e A}, J = typed e A → Judge W ms (G.map (Expr.inst g)) (same (e.inst g) (e.inst h) (A.inst g)) := by
  induction j with
  | bvar a => intro _ e A r; cases r; exact .refl (Judge.inst tm k (.bvar a))
  | sort a => intro _ e A r; cases r; exact .sameSort (scoped_inst k a) (scoped_inst k' a) (equiv_inst q a)
  | const a len c =>
    intro _ e A r; cases r
    rw [(tm.constant a).assign g len]
    exact .sameConst a (by simpa using len) (all_inst k c) (all_inst k' c) (levels_vary q c)
  | app _ _ x y => intro s e A r; cases r; rw [inst_subst]; exact .sameApp (x s rfl) (y s rfl)
  | lam t _ x y => intro s e A r; cases r; exact .sameLam (x s rfl) (y (s.cons t) rfl)
  | pi t _ x y => intro s e A r; cases r; exact .samePi (x s rfl) (y (s.cons t) rfl)
  | letE _ _ _ x y z =>
    intro s e A r; cases r
    have x := x s rfl
    have y := y s rfl
    have z := z s rfl
    have s := s.inst tm k
    obtain ⟨x1, x2, _⟩ := x.regular sw lw s
    obtain ⟨y1, y2, _⟩ := y.regular sw lw s
    obtain ⟨z1, z2, _⟩ := z.regular sw lw s
    simp only [inst_subst] at z z1 z2
    exact .trans (.zeta x1 y1 z1) (.trans z (.symm (.zeta x2 (.conv y2 x) z2)))
  | conv _ t x _ => intro s e A r; cases r; exact .sameConv (x s rfl) (Judge.inst tm k t)
  | proj a b len c n _ p x =>
    intro s e A r; cases r
    have p := p.inst g
    rw [(tm.shape a b).assign g len, List.map_append] at p
    have x := x s rfl
    simp only [inst_apps] at x
    exact .sameProj a b (by simpa using len) (all_inst k c) (by simpa using n) x p
  | _ => intro _ e A r; cases r

/-- The part of `Lawful` about structures. -/
structure Projective (W : World) (us : List Nat) : Prop where
  fieldType : ∀ {G c i S T ls ps e B}, Lanoda.Full.Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (typed e (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
    ∃ l, Judge W us G (typed B (.sort l))
  fieldSame : ∀ {G c i S T ls ps e e' B}, Lanoda.Full.Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (same e e' (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
    ∃ B' l, Peel (T.inst (assign S.levels ls)) (ps ++ [e']) B' ∧ Judge W us G (same B' B (.sort l))
  fieldValue : ∀ {G c i S T ls ps as a B}, Lanoda.Full.Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    as.length = S.size → as[i]? = some a →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ as)) (apps (.const c ls) ps)) →
    Peel (T.inst (assign S.levels ls)) (ps ++ [apps (.const S.maker ls) (ps ++ as)]) B →
    Judge W us G (typed a B)
  record : ∀ {G c S ls ps e}, Lanoda.Full.Sound W us G → W.shapes c = some S → (∀ i < S.size, (S.field i).isSome) →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (typed e (apps (.const c ls) ps)) →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ (List.range S.size).map (.proj c · e))) (apps (.const c ls) ps))

/-- A theory without structures has no condition about them. -/
theorem projective_none (none : ∀ c, W.shapes c = none) : Projective W us := by
  constructor <;> intros <;> simp_all

variable {c : Nat} {T V : Expr}

theorem Accepted.assigned (tm : Tame W) {l} (t : Judge W us [] (typed T (.sort l))) {ls} (len : ls.length = us.length)
    (sc : ∀ l ∈ ls, l.Scoped ms) : ∃ l, Judge W ms [] (typed (T.inst (assign us ls)) (.sort l)) :=
  ⟨_, Judge.inst tm (fun _ m => assign_scoped len sc m) t⟩

theorem type_levels (tm : Tame W) (sw : Sealed W) (lw : Lawful W ms) {l} (t : Judge W us [] (typed T (.sort l))) {ls ks}
    (len : ls.length = us.length) (sc : ∀ l ∈ ls, l.Scoped ms) (sk : ∀ l ∈ ks, l.Scoped ms) (q : LevelsEquiv ls ks) :
    ∃ l, Judge W ms [] (same (T.inst (assign us ls)) (T.inst (assign us ks)) (.sort l)) :=
  ⟨_, Judge.vary tm sw lw (fun _ m => assign_scoped len sc m) (fun _ m => assign_scoped (q.length ▸ len) sk m)
    (fun p _ => assign_equiv q us p) t .nil rfl⟩

/-- An accepted declaration keeps the theory tame. -/
theorem Tame.define (tm : Tame W) {k : Int} (a : Accepted W us k T V) : Tame (W.define c us T V) := by
  obtain ⟨_, ⟨l, t, _⟩, v⟩ := a
  refine ⟨?_, ?_, tm.shape⟩
  · intro d q e
    simp only [World.define, Env.add] at e
    split at e
    · cases e; exact Judge.within t rfl
    · exact tm.constant e
  · rintro r (e | rfl)
    · exact tm.rule e
    · refine ⟨?_, Judge.within v rfl, Judge.within t rfl⟩
      intro l m
      obtain ⟨p, n, rfl⟩ := List.mem_map.1 m
      exact n

/-- An accepted declaration keeps the theory lawful, for all lists of universe parameters. The condition `pr` is about the structures. -/
theorem Lawful.define (tm : Tame W) (sw : Sealed W) (lw : ∀ ms, Lawful W ms) (fresh : W.constants c = none) {k : Int}
    (a : Accepted W us k T V) (pr : Projective (W.define c us T V) ms) : Lawful (W.define c us T V) ms := by
  obtain ⟨nd, ⟨l, t, _⟩, v⟩ := a
  have up : ∀ {G J}, Judge W ms G J → Judge (W.define c us T V) ms G J := fun j => Judge.define fresh j
  refine ⟨?_, ?_, ?_, pr.fieldType, pr.fieldSame, pr.fieldValue, pr.record⟩
  · intro d q ls e len sc
    simp only [World.define, Env.add] at e
    split at e
    · cases e; obtain ⟨l, j⟩ := Accepted.assigned tm t len sc; exact ⟨l, up j⟩
    · obtain ⟨l, j⟩ := (lw ms).type e len sc; exact ⟨l, up j⟩
  · intro d q ls ks e len sc sk r
    simp only [World.define, Env.add] at e
    split at e
    · cases e; obtain ⟨l, j⟩ := type_levels tm sw (lw ms) t len sc sk r; exact ⟨l, up j⟩
    · obtain ⟨l, j⟩ := (lw ms).levels e len sc sk r; exact ⟨l, up j⟩
  · rintro r ls (e | rfl) len sc
    · obtain ⟨x, y, l, z⟩ := (lw ms).rule e len sc; exact ⟨up x, up y, l, up z⟩
    · obtain ⟨m, j⟩ := Accepted.assigned tm t len sc
      refine ⟨?_, up (Judge.inst tm (fun _ m => assign_scoped len sc m) v), m, up j⟩
      have q : us.map (Level.inst (assign us ls) ∘ Level.param) = ls := assign_same nd len.symm
      simpa only [unfolding, Expr.inst, List.map_map, q] using (defined (W := W) (c := c) (T := T) (V := V) (G := []) nd len sc).1

/-- A constant with a type and no value keeps the theory lawful. -/
theorem Lawful.declare (tm : Tame W) (sw : Sealed W) (lw : ∀ ms, Lawful W ms) (fresh : W.constants c = none) {l}
    (t : Judge W us [] (typed T (.sort l))) (pr : Projective (W.declare c us T) ms) : Lawful (W.declare c us T) ms := by
  have up : ∀ {G J}, Judge W ms G J → Judge (W.declare c us T) ms G J := fun j => Judge.larger (smaller_declare fresh) j
  refine ⟨?_, ?_, ?_, pr.fieldType, pr.fieldSame, pr.fieldValue, pr.record⟩
  · intro d q ls e len sc
    simp only [World.declare, Env.add] at e
    split at e
    · cases e; obtain ⟨l, j⟩ := Accepted.assigned tm t len sc; exact ⟨l, up j⟩
    · obtain ⟨l, j⟩ := (lw ms).type e len sc; exact ⟨l, up j⟩
  · intro d q ls ks e len sc sk r
    simp only [World.declare, Env.add] at e
    split at e
    · cases e; obtain ⟨l, j⟩ := type_levels tm sw (lw ms) t len sc sk r; exact ⟨l, up j⟩
    · obtain ⟨l, j⟩ := (lw ms).levels e len sc sk r; exact ⟨l, up j⟩
  · intro r ls e len sc
    obtain ⟨x, y, l, z⟩ := (lw ms).rule e len sc; exact ⟨up x, up y, l, up z⟩

theorem Tame.declare (tm : Tame W) {l} (t : Judge W us [] (typed T (.sort l))) : Tame (W.declare c us T) := by
  refine ⟨?_, tm.rule, tm.shape⟩
  intro d q e
  simp only [World.declare, Env.add] at e
  split at e
  · cases e; exact Judge.within t rfl
  · exact tm.constant e

/-- What a theory needs before the next declaration. -/
structure Founded (W : World) : Prop where
  tame : Tame W
  tight : Sealed W
  lawful : ∀ us, Lawful W us

/-- After the kernel accepts a definition, a theorem, or an opaque value, the theory with the new constant is ready for the next declaration. -/
theorem Founded.define (r : Founded W) (fresh : W.constants c = none) {k : Int} {t v : Term} (a : Accepted W us k T V)
    (st : Sees (fun _ => none) 0 t T) (sv : Sees (fun _ => none) 0 v V) (pr : ∀ ms, Projective (W.define c us T V) ms) :
    Founded (W.define c us T V) :=
  ⟨r.tame.define a, Sealed.define r.tight st sv, fun ms => Lawful.define r.tame r.tight r.lawful fresh a (pr ms)⟩

/-- The same result for a theory without structures. It has no condition about structures. -/
theorem Founded.define_plain (r : Founded W) (plain : ∀ d, W.shapes d = none) (fresh : W.constants c = none) {k : Int} {t v : Term}
    (a : Accepted W us k T V) (st : Sees (fun _ => none) 0 t T) (sv : Sees (fun _ => none) 0 v V) : Founded (W.define c us T V) :=
  r.define fresh a st sv fun _ => projective_none plain

theorem Founded.declare (r : Founded W) (fresh : W.constants c = none) {l} {t : Term} (j : Judge W us [] (typed T (.sort l)))
    (st : Sees (fun _ => none) 0 t T) (pr : ∀ ms, Projective (W.declare c us T) ms) : Founded (W.declare c us T) :=
  ⟨r.tame.declare j, Sealed.declare r.tight st, fun ms => Lawful.declare r.tame r.tight r.lawful fresh j (pr ms)⟩
end Lanoda.Shell
