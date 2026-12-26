import Lanoda.Full
namespace Lanoda

theorem Expr.lift_zero (e : Expr) : ∀ k, e.lift 0 k = e := by
  induction e <;> intro k <;> simp_all [Expr.lift]

theorem Expr.lift_lift (e : Expr) (m n : Nat) : ∀ j k, j ≤ k →
    (e.lift m j).lift n (k + m) = (e.lift n k).lift m j := by
  induction e with
  | bvar i =>
    intro j k h
    simp only [Expr.lift]
    repeat' split
    all_goals simp only [Expr.lift]
    all_goals repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j k h; simp only [Expr.lift, x j k h, y j k h]
  | proj _ _ _ x => intro j k h; simp only [Expr.lift, x j k h]
  | lam f a x y | pi f a x y =>
    intro j k h
    have := y (j + 1) (k + 1) (by omega)
    simp only [Expr.lift, x j k h, ← this, Nat.add_right_comm]
  | letE t b v x y z =>
    intro j k h
    have := y (j + 1) (k + 1) (by omega)
    simp only [Expr.lift, x j k h, z j k h, ← this, Nat.add_right_comm]

theorem Expr.lift_merge (e : Expr) (m n : Nat) : ∀ j k, j ≤ k → k ≤ j + m →
    (e.lift m j).lift n k = e.lift (m + n) j := by
  induction e with
  | bvar i =>
    intro j k h g
    simp only [Expr.lift]
    split
    all_goals simp only [Expr.lift]
    all_goals split
    all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j k h g; simp only [Expr.lift, x j k h g, y j k h g]
  | proj _ _ _ x => intro j k h g; simp only [Expr.lift, x j k h g]
  | lam f a x y | pi f a x y =>
    intro j k h g
    simp only [Expr.lift, x j k h g, y (j + 1) (k + 1) (by omega) (by omega)]
  | letE t b v x y z =>
    intro j k h g
    simp only [Expr.lift, x j k h g, z j k h g, y (j + 1) (k + 1) (by omega) (by omega)]

theorem Expr.lift_subst (e a : Expr) (n k : Nat) : ∀ j,
    (e.subst a j).lift n (k + j) = (e.lift n (k + j + 1)).subst (a.lift n k) j := by
  induction e with
  | bvar i =>
    intro j
    simp only [Expr.lift, Expr.subst]
    by_cases h : i = j
    · subst h
      simp only [Nat.lt_irrefl, ite_false, ite_true, show i < k + i + 1 by omega, Expr.subst]
      exact Expr.lift_lift a i n 0 k (by omega)
    · repeat' split
      all_goals simp only [Expr.lift, Expr.subst]
      all_goals repeat' split
      all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j; simp only [Expr.lift, Expr.subst, x j, y j]
  | proj _ _ _ x => intro j; simp only [Expr.lift, Expr.subst, x j]
  | lam f a x y | pi f a x y =>
    intro j; have := y (j + 1)
    simp only [Expr.lift, Expr.subst, x j, ← Nat.add_assoc] at this ⊢; rw [this]
  | letE t b v x y z =>
    intro j; have := y (j + 1)
    simp only [Expr.lift, Expr.subst, x j, z j, ← Nat.add_assoc] at this ⊢; rw [this]

theorem Expr.subst_cancel (e a : Expr) (n : Nat) : ∀ j k, j ≤ k → k ≤ j + n →
    (e.lift (n + 1) j).subst a k = e.lift n j := by
  induction e with
  | bvar i =>
    intro j k h g
    simp only [Expr.lift]
    split
    all_goals simp only [Expr.subst]
    all_goals repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j k h g; simp only [Expr.lift, Expr.subst, x j k h g, y j k h g]
  | proj _ _ _ x => intro j k h g; simp only [Expr.lift, Expr.subst, x j k h g]
  | lam f a x y | pi f a x y =>
    intro j k h g
    simp only [Expr.lift, Expr.subst, x j k h g, y (j + 1) (k + 1) (by omega) (by omega)]
  | letE t b v x y z =>
    intro j k h g
    simp only [Expr.lift, Expr.subst, x j k h g, z j k h g,
      y (j + 1) (k + 1) (by omega) (by omega)]

theorem Expr.subst_lift (e a : Expr) (m : Nat) : ∀ j k, j ≤ k →
    (e.lift m j).subst a (k + m) = (e.subst a k).lift m j := by
  induction e with
  | bvar i =>
    intro j k h
    by_cases q : i = k
    · subst q
      simp only [Expr.lift, Expr.subst, show ¬i < j by omega, ite_false, Nat.lt_irrefl, ite_true]
      rw [Expr.lift_merge a i m 0 j (by omega) (by omega)]
    · simp only [Expr.lift, Expr.subst]
      repeat' split
      all_goals simp only [Expr.lift, Expr.subst]
      all_goals repeat' split
      all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j k h; simp only [Expr.lift, Expr.subst, x j k h, y j k h]
  | proj _ _ _ x => intro j k h; simp only [Expr.lift, Expr.subst, x j k h]
  | lam f a x y | pi f a x y =>
    intro j k h
    have := y (j + 1) (k + 1) (by omega)
    simp only [Expr.lift, Expr.subst, x j k h, ← this, Nat.add_right_comm]
  | letE t b v x y z =>
    intro j k h
    have := y (j + 1) (k + 1) (by omega)
    simp only [Expr.lift, Expr.subst, x j k h, z j k h, ← this, Nat.add_right_comm]

theorem Expr.subst_subst (e x a : Expr) (k : Nat) : ∀ j,
    (e.subst x j).subst a (k + j) = (e.subst a (k + j + 1)).subst (x.subst a k) j := by
  induction e with
  | bvar i =>
    intro j
    by_cases p : i = j
    · subst p
      simp only [Expr.subst, Nat.lt_irrefl, ite_false, ite_true, show i < k + i + 1 by omega]
      exact Expr.subst_lift x a i 0 k (by omega)
    · by_cases q : i = k + j + 1
      · subst q
        simp only [Expr.subst, show ¬k + j + 1 < j by omega, show ¬k + j + 1 = j by omega,
          Nat.lt_irrefl, ite_false, ite_true, Nat.add_sub_cancel]
        exact (Expr.subst_cancel a _ (k + j) 0 j (by omega) (by omega)).symm
      · simp only [Expr.subst]
        repeat' split
        all_goals simp only [Expr.subst]
        all_goals repeat' split
        all_goals first | rfl | omega | (congr 1; omega)
  | sort | const => intros; rfl
  | app f a x y => intro j; simp only [Expr.subst, x j, y j]
  | proj _ _ _ x => intro j; simp only [Expr.subst, x j]
  | lam f a x y | pi f a x y =>
    intro j; have := y (j + 1)
    simp only [Expr.subst, x j, ← Nat.add_assoc] at this ⊢; rw [this]
  | letE t b v x y z =>
    intro j; have := y (j + 1)
    simp only [Expr.subst, x j, z j, ← Nat.add_assoc] at this ⊢; rw [this]

namespace Full
open Form

def Form.lift (n k : Nat) : Form → Form
  | typed e A => typed (e.lift n k) (A.lift n k)
  | same a b A => same (a.lift n k) (b.lift n k) (A.lift n k)

def Form.subst (x : Expr) (k : Nat) : Form → Form
  | typed e A => typed (e.subst x k) (A.subst x k)
  | same a b A => same (a.subst x k) (b.subst x k) (A.subst x k)

/-- A term with no variable that is open. -/
def Shut (e : Expr) : Prop := ∀ n k, e.lift n k = e

theorem inst_lift (g) (e : Expr) (n) : ∀ k, (e.inst g).lift n k = (e.lift n k).inst g := by
  induction e with
  | bvar i => intro k; simp only [Expr.inst, Expr.lift]; split <;> rfl
  | _ => intros; simp_all [Expr.inst, Expr.lift]

theorem Shut.inst {e} (h : Shut e) (g) : Shut (e.inst g) := fun n k => by rw [inst_lift, h]

theorem Shut.subst {e} (h : Shut e) (x k) : e.subst x k = e := by
  have := Expr.subst_cancel e x 0 k k (by omega) (by omega)
  rwa [h, h] at this

/-- The terms of the environment have no open variables. -/
structure Sealed (W : World) : Prop where
  constant : ∀ {c k}, W.constants c = some k → Shut k.type
  rule : ∀ {r}, W.rules r → Shut r.left ∧ Shut r.right ∧ Shut r.type
  shape : ∀ {c S i T}, W.shapes c = some S → S.field i = some T → Shut T

inductive Insert (D : List Expr) : Nat → List Expr → List Expr → Prop
  | zero {G} : Insert D 0 G (D ++ G)
  | succ {k G G' A} : Insert D k G G' → Insert D (k + 1) (A :: G) (A.lift D.length k :: G')

theorem Insert.look {D k G G'} (h : Insert D k G G') : ∀ {i A}, G[i]? = some A →
    ∃ B, G'[if i < k then i else i + D.length]? = some B ∧
      B.lift ((if i < k then i else i + D.length) + 1) 0 = (A.lift (i + 1) 0).lift D.length k := by
  induction h with
  | zero =>
    intro i A q
    refine ⟨A, by simpa [List.getElem?_append_right] using q, ?_⟩
    simp only [Nat.not_lt_zero, ite_false]
    rw [Expr.lift_merge A (i + 1) D.length 0 0 (by omega) (by omega)]
    congr 1; omega
  | @succ k G G' X _ ih =>
    intro i A q
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at q
      subst q
      refine ⟨X.lift D.length k, by simp, ?_⟩
      simp only [Nat.zero_lt_succ, ite_true, Nat.zero_add]
      exact (Expr.lift_lift X 1 D.length 0 k (by omega)).symm
    | succ i =>
      simp only [List.getElem?_cons_succ] at q
      obtain ⟨B, x, y⟩ := ih q
      by_cases l : i < k
      · simp only [l, ite_true, show i + 1 < k + 1 by omega] at x y ⊢
        refine ⟨B, by simpa using x, ?_⟩
        rw [← Expr.lift_merge B (i + 1) 1 0 0 (by omega) (by omega), y,
          ← Expr.lift_merge A (i + 1) 1 0 0 (by omega) (by omega)]
        exact (Expr.lift_lift _ 1 D.length 0 k (by omega)).symm
      · simp only [l, ite_false, show ¬i + 1 < k + 1 by omega] at x y ⊢
        refine ⟨B, by rw [show i + 1 + D.length = i + D.length + 1 by omega]; simpa using x, ?_⟩
        rw [show i + 1 + D.length + 1 = i + D.length + 1 + 1 by omega,
          ← Expr.lift_merge B (i + D.length + 1) 1 0 0 (by omega) (by omega), y,
          ← Expr.lift_merge A (i + 1) 1 0 0 (by omega) (by omega)]
        exact (Expr.lift_lift _ 1 D.length 0 k (by omega)).symm

variable {W : World} {us : List Nat}

theorem lift_top (B a : Expr) (n k) :
    (B.subst a 0).lift n k = (B.lift n (k + 1)).subst (a.lift n k) 0 := Expr.lift_subst B a n k 0

theorem subst_top (B x a : Expr) (k) :
    (B.subst x 0).subst a k = (B.subst a (k + 1)).subst (x.subst a k) 0 := Expr.subst_subst B x a k 0

/-- A lift of the parts of an application. -/
theorem lift_apps (h : Expr) (as : List Expr) (n k) : (apps h as).lift n k = apps (h.lift n k) (as.map (·.lift n k)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => simp only [apps, ih, List.map_cons, Expr.lift]

theorem Peel.lift {T as B} (h : Peel T as B) (n k) : Peel (T.lift n k) (as.map (·.lift n k)) (B.lift n k) := by
  induction h with
  | nil => exact .nil
  | cons _ ih => rw [lift_top] at ih; exact .cons ih

/-- A substitution of the parts of an application. -/
theorem subst_apps (h : Expr) (as : List Expr) (a k) : (apps h as).subst a k = apps (h.subst a k) (as.map (·.subst a k)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => simp only [apps, ih, List.map_cons, Expr.subst]

theorem Peel.subst {T as B} (h : Peel T as B) (a k) : Peel (T.subst a k) (as.map (·.subst a k)) (B.subst a k) := by
  induction h with
  | nil => exact .nil
  | cons _ ih => rw [subst_top] at ih; exact .cons ih

/-- A longer context keeps each judgement. -/
theorem Judge.weaken (sw : Sealed W) {D G J} (h : Judge W us G J) : ∀ {k G'}, Insert D k G G' →
    Judge W us G' (J.lift D.length k) := by
  induction h with
  | @bvar G i A q =>
    intro k G' s
    obtain ⟨B, x, y⟩ := s.look q
    have := Judge.bvar (W := W) (us := us) x
    rw [y] at this
    simp only [Form.lift, Expr.lift]
    split <;> simp_all
  | sort x => intro k G' s; exact .sort x
  | const x y z =>
    intro k G' s
    simp only [Form.lift, Expr.lift, (sw.constant x).inst _ _ _]
    exact .const x y z
  | app _ _ x y => intro k G' s; simp only [Form.lift, lift_top]; exact .app (x s) (y s)
  | lam _ _ x y => intro k G' s; exact .lam (x s) (y s.succ)
  | pi _ _ x y => intro k G' s; exact .pi (x s) (y s.succ)
  | letE _ _ _ x y z =>
    intro k G' s
    have := z s
    simp only [Form.lift, lift_top] at this
    exact .letE (x s) (y s) this
  | conv _ _ x y => intro k G' s; exact .conv (x s) (y s)
  | refl _ x => intro k G' s; exact .refl (x s)
  | symm _ x => intro k G' s; exact .symm (x s)
  | trans _ _ x y => intro k G' s; exact .trans (x s) (y s)
  | sameSort x y z => intro k G' s; exact .sameSort x y z
  | sameConst x y z a b =>
    intro k G' s
    simp only [Form.lift, Expr.lift, (sw.constant x).inst _ _ _]
    exact .sameConst x y z a b
  | sameApp _ _ x y => intro k G' s; simp only [Form.lift, lift_top]; exact .sameApp (x s) (y s)
  | sameLam _ _ x y => intro k G' s; exact .sameLam (x s) (y s.succ)
  | samePi _ _ x y => intro k G' s; exact .samePi (x s) (y s.succ)
  | sameConv _ _ x y => intro k G' s; exact .sameConv (x s) (y s)
  | beta _ _ x y => intro k G' s; simp only [Form.lift, lift_top]; exact .beta (x s.succ) (y s)
  | zeta _ _ _ x y z =>
    intro k G' s
    have := z s
    simp only [Form.lift, lift_top] at this ⊢
    exact .zeta (x s) (y s) this
  | @eta G e A B _ x =>
    intro k G' s
    have := Judge.eta (x s)
    rw [← Expr.lift_lift e 1 D.length 0 k (by omega)] at this
    simpa [Form.lift, Expr.lift] using this
  | irrelevant _ _ _ x y z => intro k G' s; exact .irrelevant (x s) (y s) (z s)
  | @proj G c i S T ls ps e B h f l1 l2 l3 _ p ih =>
    intro k G' s
    refine .proj (ps := ps.map (·.lift D.length k)) h f l1 l2 (by simpa using l3) (by simpa [Form.lift, lift_apps, Expr.lift] using ih s) ?_
    have := p.lift D.length k
    rwa [((sw.shape h f).inst _) _ _, List.map_append] at this
  | @sameProj G c i S T ls ps e e' B h f l1 l2 l3 _ p ih =>
    intro k G' s
    refine .sameProj (ps := ps.map (·.lift D.length k)) h f l1 l2 (by simpa using l3) (by simpa [Form.lift, lift_apps, Expr.lift] using ih s) ?_
    have := p.lift D.length k
    rwa [((sw.shape h f).inst _) _ _, List.map_append] at this
  | @field G c i S T ls ps as x B h f l1 l2 l3 n q _ p ih =>
    intro k G' s
    have := p.lift D.length k
    rw [((sw.shape h f).inst _) _ _, List.map_append] at this
    simp only [Form.lift, Expr.lift, lift_apps, List.map_append] at this ih ⊢
    exact .field (a := x.lift D.length k) (ps := ps.map (·.lift D.length k)) (as := as.map (·.lift D.length k)) h f l1 l2 (by simpa using l3) (by simpa using n) (by simp [q]) (ih s) (by simpa [lift_apps, Expr.lift] using this)
  | @record G c S ls ps e h f l1 l2 l3 _ ih =>
    intro k G' s
    have := Judge.record (ps := ps.map (·.lift D.length k)) h f l1 l2 (by simpa using l3) (by simpa [Form.lift, lift_apps, Expr.lift] using ih s)
    simpa [Form.lift, lift_apps, Expr.lift, List.map_append, Function.comp_def] using this
  | rule x y z =>
    intro k G' s
    obtain ⟨a, b, c⟩ := sw.rule x
    simp only [Form.lift, a.inst _ _ _, b.inst _ _ _, c.inst _ _ _]
    exact .rule x y z

/-- Remove the variable at `k`, which has the type `T` in the context `H`. -/
inductive Remove (a T : Expr) (H : List Expr) : Nat → List Expr → List Expr → Prop
  | zero : Remove a T H 0 (T :: H) H
  | succ {k G G' A} : Remove a T H k G G' → Remove a T H (k + 1) (A :: G) (A.subst a k :: G')

theorem Remove.look (sw : Sealed W) {a T H} (ha : Judge W us H (typed a T)) {k G G'}
    (h : Remove a T H k G G') : ∀ {i A}, G[i]? = some A →
    Judge W us G' (typed ((Expr.bvar i).subst a k) ((A.lift (i + 1) 0).subst a k)) := by
  induction h with
  | zero =>
    intro i A q
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at q
      subst q
      simpa [Expr.subst, Expr.lift_zero, Expr.subst_cancel T a 0 0 0] using ha
    | succ i =>
      simp only [List.getElem?_cons_succ] at q
      have := Judge.bvar (W := W) (us := us) q
      simpa [Expr.subst, Expr.subst_cancel A a (i + 1) 0 0] using this
  | @succ k G G' X _ ih =>
    intro i A q
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at q
      subst q
      have := Judge.bvar (W := W) (us := us) (G := X.subst a k :: G') (i := 0)
        (A := X.subst a k) (by simp)
      rw [Expr.subst_lift X a 1 0 k (by omega)]
      simpa [Expr.subst] using this
    | succ i =>
      simp only [List.getElem?_cons_succ] at q
      have := (ih q).weaken sw (D := [X.subst a k]) (k := 0) .zero
      simp only [Form.lift, List.length_singleton] at this
      rw [← Expr.subst_lift _ a 1 0 k (by omega), ← Expr.subst_lift _ a 1 0 k (by omega),
        Expr.lift_merge A (i + 1) 1 0 0 (by omega) (by omega)] at this
      simpa [Expr.lift] using this

/-- A well typed value can replace a variable in each judgement. -/
theorem Judge.replace (sw : Sealed W) {a T H} (ha : Judge W us H (typed a T)) {G J}
    (h : Judge W us G J) : ∀ {k G'}, Remove a T H k G G' → Judge W us G' (J.subst a k) := by
  induction h with
  | bvar q => intro k G' s; exact s.look sw ha q
  | sort x => intro k G' s; exact .sort x
  | const x y z =>
    intro k G' s
    simp only [Form.subst, Expr.subst, ((sw.constant x).inst _).subst]
    exact .const x y z
  | app _ _ x y => intro k G' s; simp only [Form.subst, subst_top]; exact .app (x s) (y s)
  | lam _ _ x y => intro k G' s; exact .lam (x s) (y s.succ)
  | pi _ _ x y => intro k G' s; exact .pi (x s) (y s.succ)
  | letE _ _ _ x y z =>
    intro k G' s
    have := z s
    simp only [Form.subst, subst_top] at this
    exact .letE (x s) (y s) this
  | conv _ _ x y => intro k G' s; exact .conv (x s) (y s)
  | refl _ x => intro k G' s; exact .refl (x s)
  | symm _ x => intro k G' s; exact .symm (x s)
  | trans _ _ x y => intro k G' s; exact .trans (x s) (y s)
  | sameSort x y z => intro k G' s; exact .sameSort x y z
  | sameConst x y z a b =>
    intro k G' s
    simp only [Form.subst, Expr.subst, ((sw.constant x).inst _).subst]
    exact .sameConst x y z a b
  | sameApp _ _ x y => intro k G' s; simp only [Form.subst, subst_top]; exact .sameApp (x s) (y s)
  | sameLam _ _ x y => intro k G' s; exact .sameLam (x s) (y s.succ)
  | samePi _ _ x y => intro k G' s; exact .samePi (x s) (y s.succ)
  | sameConv _ _ x y => intro k G' s; exact .sameConv (x s) (y s)
  | beta _ _ x y => intro k G' s; simp only [Form.subst, subst_top]; exact .beta (x s.succ) (y s)
  | zeta _ _ _ x y z =>
    intro k G' s
    have := z s
    simp only [Form.subst, subst_top] at this ⊢
    exact .zeta (x s) (y s) this
  | @eta G e A B _ x =>
    intro k G' s
    have := Judge.eta (x s)
    rw [← Expr.subst_lift e a 1 0 k (by omega)] at this
    simpa [Form.subst, Expr.subst] using this
  | irrelevant _ _ _ x y z => intro k G' s; exact .irrelevant (x s) (y s) (z s)
  | @proj G c i S T ls ps e B h f l1 l2 l3 _ p ih =>
    intro k G' s
    refine .proj (ps := ps.map (·.subst a k)) h f l1 l2 (by simpa using l3) (by simpa [Form.subst, subst_apps, Expr.subst] using ih s) ?_
    have := p.subst a k
    rwa [((sw.shape h f).inst _).subst, List.map_append] at this
  | @sameProj G c i S T ls ps e e' B h f l1 l2 l3 _ p ih =>
    intro k G' s
    refine .sameProj (ps := ps.map (·.subst a k)) h f l1 l2 (by simpa using l3) (by simpa [Form.subst, subst_apps, Expr.subst] using ih s) ?_
    have := p.subst a k
    rwa [((sw.shape h f).inst _).subst, List.map_append] at this
  | @field G c i S T ls ps as x B h f l1 l2 l3 n q _ p ih =>
    intro k G' s
    have := p.subst a k
    rw [((sw.shape h f).inst _).subst, List.map_append] at this
    simp only [Form.subst, Expr.subst, subst_apps, List.map_append] at this ih ⊢
    exact .field (a := x.subst a k) (ps := ps.map (·.subst a k)) (as := as.map (·.subst a k)) h f l1 l2 (by simpa using l3) (by simpa using n) (by simp [q]) (ih s) (by simpa [subst_apps, Expr.subst] using this)
  | @record G c S ls ps e h f l1 l2 l3 _ ih =>
    intro k G' s
    have := Judge.record (ps := ps.map (·.subst a k)) h f l1 l2 (by simpa using l3) (by simpa [Form.subst, subst_apps, Expr.subst] using ih s)
    simpa [Form.subst, subst_apps, Expr.subst, List.map_append, Function.comp_def] using this
  | rule x y z =>
    intro k G' s
    obtain ⟨a, b, c⟩ := sw.rule x
    simp only [Form.subst, (a.inst _).subst, (b.inst _).subst, (c.inst _).subst]
    exact .rule x y z

/-- The result of a beta step has the same type. -/
theorem beta_typed (sw : Sealed W) (inj : Injective W us) {G A b a T} (sd : Sound W us G)
    (h : Judge W us G (typed (.app (.lam A b) a) T)) : Judge W us G (typed (b.subst a 0) T) := by
  obtain ⟨A', B', x, y, z⟩ := app_inv h
  obtain ⟨B, _, _, p, q⟩ := lam_inv x
  obtain ⟨r, t⟩ := inj sd q
  have := Judge.replace sw (r.symm.typed y) (t.typed p) .zero
  exact z.typed this

end Full
end Lanoda
