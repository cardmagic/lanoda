import Lanoda.Rename
/-! The type of a term is a type, and the two sides of an equality have its type. -/
namespace Lanoda.Full
open Form

/-- The types and the rules of the environment are correct for the theory. The checks of a declaration
must make this true. No proof of that is here. -/
structure Lawful (W : World) (us : List Nat) : Prop where
  type : ∀ {c k ls}, W.constants c = some k → ls.length = k.params.length → (∀ l ∈ ls, l.Scoped us) →
    ∃ l, Judge W us [] (typed (k.type.inst (assign k.params ls)) (.sort l))
  levels : ∀ {c k ls ms}, W.constants c = some k → ls.length = k.params.length →
    (∀ l ∈ ls, l.Scoped us) → (∀ l ∈ ms, l.Scoped us) → LevelsEquiv ls ms →
      ∃ l, Judge W us [] (same (k.type.inst (assign k.params ls)) (k.type.inst (assign k.params ms)) (.sort l))
  rule : ∀ {r ls}, W.rules r → ls.length = r.params.length → (∀ l ∈ ls, l.Scoped us) →
    Judge W us [] (typed (r.left.inst (assign r.params ls)) (r.type.inst (assign r.params ls))) ∧
    Judge W us [] (typed (r.right.inst (assign r.params ls)) (r.type.inst (assign r.params ls))) ∧
    ∃ l, Judge W us [] (typed (r.type.inst (assign r.params ls)) (.sort l))
  fieldType : ∀ {G c i S T ls ps e B}, Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (typed e (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
    ∃ l, Judge W us G (typed B (.sort l))
  fieldSame : ∀ {G c i S T ls ps e e' B}, Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (same e e' (apps (.const c ls) ps)) → Peel (T.inst (assign S.levels ls)) (ps ++ [e]) B →
    ∃ B' l, Peel (T.inst (assign S.levels ls)) (ps ++ [e']) B' ∧ Judge W us G (same B' B (.sort l))
  fieldValue : ∀ {G c i S T ls ps as a B}, Sound W us G → W.shapes c = some S → S.field i = some T →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    as.length = S.size → as[i]? = some a →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ as)) (apps (.const c ls) ps)) →
    Peel (T.inst (assign S.levels ls)) (ps ++ [apps (.const S.maker ls) (ps ++ as)]) B →
    Judge W us G (typed a B)
  record : ∀ {G c S ls ps e}, Sound W us G → W.shapes c = some S → (∀ i < S.size, (S.field i).isSome) →
    ls.length = S.levels.length → (∀ l ∈ ls, l.Scoped us) → ps.length = S.params →
    Judge W us G (typed e (apps (.const c ls) ps)) →
    Judge W us G (typed (apps (.const S.maker ls) (ps ++ (List.range S.size).map (.proj c · e)))
      (apps (.const c ls) ps))

variable {W : World} {us : List Nat}

theorem empty_renames {f G} : Renames f [] G := fun q => by simp at q

theorem Sound.look (sw : Sealed W) {G} (h : Sound W us G) : ∀ {i : Nat} {A : Expr}, G[i]? = some A →
    ∃ l, Judge W us G (typed (A.lift (i + 1) 0) (.sort l)) := by
  induction h with
  | nil => intro i A q; simp at q
  | @cons G A l _ t ih =>
    intro i B q
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at q
      subst q
      exact ⟨l, t.weaken (D := [A]) sw .zero⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at q
      obtain ⟨l, r⟩ := ih q
      have := r.weaken (D := [A]) sw .zero
      simp only [Form.lift, List.length_singleton] at this
      rw [Expr.lift_merge B (i + 1) 1 0 0 (by omega) (by omega)] at this
      exact ⟨l, this⟩

theorem universe_scoped {G l T} (h : Judge W us G (typed (.sort l) T)) : l.Scoped us := by
  generalize e : typed (.sort l) T = J at h
  induction h generalizing T with
  | sort x => cases e; exact x
  | conv _ s ih _ => cases e; exact ih rfl
  | _ => cases e

theorem product_inv {G A B T} (h : Judge W us G (typed (.pi A B) T)) : ∃ l m,
    Judge W us G (typed A (.sort l)) ∧ Judge W us (A :: G) (typed B (.sort m)) := by
  generalize e : typed (.pi A B) T = J at h
  induction h generalizing T with
  | pi x y => cases e; exact ⟨_, _, x, y⟩
  | conv _ s ih _ => cases e; exact ih rfl
  | _ => cases e

theorem lift_top_var (e : Expr) : ∀ k, (e.lift 1 (k + 1)).subst (.bvar 0) k = e := by
  induction e with
  | bvar i =>
    intro k
    simp only [Expr.lift]
    split
    · simp only [Expr.subst]
      split
      · rfl
      · rw [if_pos (by omega)]; simp only [Expr.lift, Nat.not_lt_zero, ite_false]; congr 1; omega
    · simp only [Expr.subst]
      rw [if_neg (by omega), if_neg (by omega)]; congr 1
  | sort | const => intros; rfl
  | app _ _ x y => intro k; simp only [Expr.lift, Expr.subst, x, y]
  | proj _ _ _ x => intro k; simp only [Expr.lift, Expr.subst, x]
  | lam _ _ x y | pi _ _ x y => intro k; simp only [Expr.lift, Expr.subst, x, y]
  | letE _ _ _ x y z => intro k; simp only [Expr.lift, Expr.subst, x, y, z]

/-- The first type of the context can change to an equal type. -/
theorem Judge.exchange (sw : Sealed W) {G A A' l e T} (s : Judge W us G (same A A' (.sort l)))
    (h : Judge W us (A :: G) (typed e T)) : Judge W us (A' :: G) (typed e T) := by
  have a := h.weaken (D := [A']) sw (Insert.succ .zero)
  have b : Judge W us (A' :: G) (typed (.bvar 0) (A.lift 1 0)) :=
    .conv (.bvar (A := A') rfl) (.symm (s.weaken (D := [A']) sw .zero))
  have c := Judge.replace sw b a .zero
  simpa [Form.lift, Form.subst, lift_top_var] using c

/-- Equal arguments give equal types. -/
theorem same_type {G A B a b l m} (hA : Judge W us G (typed A (.sort l)))
    (hB : Judge W us (A :: G) (typed B (.sort m))) (ta : Judge W us G (typed a A))
    (tb : Judge W us G (typed b A)) (e : Judge W us G (same a b A)) :
    Judge W us G (same (B.subst a 0) (B.subst b 0) (.sort m)) :=
  (Judge.symm (.beta hB ta)).trans ((Judge.sameApp (.refl (.lam hA hB)) e).trans (.beta hB tb))

theorem _root_.Lanoda.LevelsEquiv.length {as bs} (h : LevelsEquiv as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- What `Judge.regular` says about each judgement. -/
def Fine (W : World) (us : List Nat) (G : List Expr) : Form → Prop
  | typed _ A => ∃ l, Judge W us G (typed A (.sort l))
  | same a b A => Judge W us G (typed a A) ∧ Judge W us G (typed b A) ∧ ∃ l, Judge W us G (typed A (.sort l))

theorem Judge.regular (sw : Sealed W) (lw : Lawful W us) {G J} (h : Judge W us G J) :
    Sound W us G → Fine W us G J := by
  have up : ∀ {G J}, Judge W us [] J → Judge W us G (J.lift G.length 0) := fun {G J} h => by
    have := h.weaken (D := G) sw .zero
    rwa [List.append_nil] at this
  induction h with
  | bvar q => exact fun g => g.look sw q
  | sort x => exact fun _ => ⟨_, .sort x⟩
  | @const G c k ls x y z =>
    intro _
    obtain ⟨l, h⟩ := lw.type x y z
    have := up (G := G) h
    simp only [Form.lift, (sw.constant x).inst _ _ _] at this
    exact ⟨l, this⟩
  | app _ y ih _ =>
    intro g
    obtain ⟨_, t⟩ := ih g
    obtain ⟨_, m, _, tB⟩ := product_inv t
    exact ⟨m, Judge.replace sw y tB .zero⟩
  | lam x _ _ ih =>
    intro g
    obtain ⟨m, t⟩ := ih (g.cons x)
    exact ⟨_, .pi x t⟩
  | pi x _ ih1 ih2 =>
    intro g
    obtain ⟨_, a⟩ := ih1 g
    obtain ⟨_, b⟩ := ih2 (g.cons x)
    exact ⟨_, .sort ⟨universe_scoped a, universe_scoped b⟩⟩
  | letE _ _ _ _ _ ih => exact ih
  | conv _ _ _ ih => exact fun g => ⟨_, (ih g).2.1⟩
  | refl x ih => exact fun g => ⟨x, x, ih g⟩
  | symm _ ih => exact fun g => ⟨(ih g).2.1, (ih g).1, (ih g).2.2⟩
  | trans _ _ x y => exact fun g => ⟨(x g).1, (y g).2.1, (x g).2.2⟩
  | sameSort x y z =>
    exact fun _ => ⟨.sort x, .conv (.sort y) (.sameSort (l := .succ _) (m := .succ _) y x fun v => by
      simp only [Level.eval, z v]), _, .sort x⟩
  | @sameConst G c k ls ms x y z a b =>
    intro _
    obtain ⟨l, h⟩ := lw.levels x y z a b
    have len := b.length.symm.trans y
    obtain ⟨_, t⟩ := lw.type x y z
    have h := up (G := G) h
    have t := up (G := G) t
    simp only [Form.lift, (sw.constant x).inst _ _ _] at h t
    exact ⟨.const x y z, .conv (.const x len a) (.symm h), _, t⟩
  | sameApp _ e x y =>
    intro g
    obtain ⟨tf, tg, _, t⟩ := x g
    obtain ⟨ta, tb, _⟩ := y g
    obtain ⟨_, m, tA, tB⟩ := product_inv t
    exact ⟨.app tf ta, .conv (.app tg tb) (.symm (same_type tA tB ta tb e)), m, Judge.replace sw ta tB .zero⟩
  | sameLam s _ x y =>
    intro g
    obtain ⟨tA, tA', _⟩ := x g
    obtain ⟨tb, tb', m, tB⟩ := y (g.cons tA)
    exact ⟨.lam tA tb, .conv (.lam tA' (Judge.exchange sw s tb')) (.symm (.samePi s (.refl tB))), _, .pi tA tB⟩
  | samePi s _ x y =>
    intro g
    obtain ⟨tA, tA', _, a⟩ := x g
    obtain ⟨tB, tB', _, b⟩ := y (g.cons tA)
    exact ⟨.pi tA tB, .pi tA' (Judge.exchange sw s tB'), _, .sort ⟨universe_scoped a, universe_scoped b⟩⟩
  | sameConv _ s x y => exact fun g => ⟨.conv (x g).1 s, .conv (x g).2.1 s, _, (y g).2.1⟩
  | beta _ y ih1 ih2 =>
    rename_i x
    intro g
    obtain ⟨l, tA⟩ := ih2 g
    obtain ⟨m, tB⟩ := ih1 (g.cons tA)
    exact ⟨.app (.lam tA x) y, Judge.replace sw y x .zero, m, Judge.replace sw y tB .zero⟩
  | zeta x y z _ _ ih => exact fun g => ⟨.letE x y z, z, ih g⟩
  | @eta G e A B x ih =>
    intro g
    obtain ⟨_, t⟩ := ih g
    obtain ⟨_, _, tA, _⟩ := product_inv t
    have a := x.weaken (D := [A]) sw .zero
    simp only [Form.lift, Expr.lift, List.length_singleton] at a
    have b := Judge.app a (.bvar (i := 0) rfl)
    rw [lift_top_var] at b
    exact ⟨.lam tA b, x, _, t⟩
  | irrelevant p h k => exact fun _ => ⟨h, k, _, p⟩
  | proj h f a b c t p _ => exact fun g => lw.fieldType g h f a b c t p
  | sameProj h f a b c e p ih =>
    intro g
    obtain ⟨t, t', _⟩ := ih g
    obtain ⟨_, _, p', s⟩ := lw.fieldSame g h f a b c e p
    exact ⟨.proj h f a b c t p, .conv (.proj h f a b c t' p') s, lw.fieldType g h f a b c t p⟩
  | field h f a b c n q t p _ =>
    exact fun g => ⟨.proj h f a b c t p, lw.fieldValue g h f a b c n q t p, lw.fieldType g h f a b c t p⟩
  | record h f a b c t ih => exact fun g => ⟨t, lw.record g h f a b c t, ih g⟩
  | @rule G r ls x y z =>
    intro _
    obtain ⟨a, b, c⟩ := sw.rule x
    obtain ⟨p, q, l, r⟩ := lw.rule x y z
    have p := up (G := G) p
    have q := up (G := G) q
    have r := up (G := G) r
    simp only [Form.lift, a.inst _ _ _, b.inst _ _ _, c.inst _ _ _] at p q r
    exact ⟨p, q, l, r⟩

end Lanoda.Full
