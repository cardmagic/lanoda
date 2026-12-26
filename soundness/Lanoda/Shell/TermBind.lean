import Lanoda.Shell.Memo
namespace Lanoda.Shell
open Kernel

/-- Replace the free variables `L, ..., L + c - 1` by bound variables. -/
def Term.bind (L c : Nat) : Term → Nat → Term
  | .free n t, k => if n < L then .free n t else .var (k + (c - 1 - (n - L)))
  | .app f a, k => .app (f.bind L c k) (a.bind L c k)
  | .lam d b, k => .lam (d.bind L c k) (b.bind L c (k + 1))
  | .pi d b, k => .pi (d.bind L c k) (b.bind L c (k + 1))
  | .letE t v b, k => .letE (t.bind L c k) (v.bind L c k) (b.bind L c (k + 1))
  | .proj f i e, k => .proj f i (e.bind L c k)
  | t, _ => t

theorem bind_low (L c) : ∀ {t : Term} {k}, t.top ≤ L → t.bind L c k = t := by
  intro t
  induction t with
  | free n t => intro k h; simp only [Term.top] at h; simp [Term.bind, show n < L by omega]
  | app f a x y => intro k h; simp only [Term.top] at h; rw [Term.bind, x (by omega), y (by omega)]
  | lam f a x y => intro k h; simp only [Term.top] at h; rw [Term.bind, x (by omega), y (by omega)]
  | pi f a x y => intro k h; simp only [Term.top] at h; rw [Term.bind, x (by omega), y (by omega)]
  | letE t v b x y z =>
    intro k h; simp only [Term.top] at h
    rw [Term.bind, x (by omega), y (by omega), z (by omega)]
  | proj f i e x => intro k h; simp only [Term.top] at h; rw [Term.bind, x h]
  | _ => intros; rfl

structure Binding (s : State) (L c : Nat) : Prop where
  level : s.scalar "walkLevel" = L
  count : s.scalar "walkCount" = c
  range : 0 ≤ s.scalar "walkBase" ∧ s.scalar "walkBase" ≤ 2 ^ 40 ∧ L ≤ 2 ^ 40 ∧ c ≤ 2 ^ 40

theorem Binding.step {s t L c} (b : Binding s L c) (h : Step s t) : Binding t L c := by
  have sc := h.outside.scalars
  exact ⟨by rw [sc _ (by decide)]; exact b.level, by rw [sc _ (by decide)]; exact b.count,
    by rw [sc _ (by decide)]; exact b.range⟩

abbrev Binds (L c : Nat) : Term → Nat → Term → Prop := fun t k m => m = t.bind L c k

set_option maxHeartbeats 1000000 in
/-- The real function `abstract_walk`. -/
theorem abstract_walk_spec {L c : Nat} : ∀ {n s i t} {k : Nat} {Q : Int → State → Prop},
    Memo (Binds L c) s → Binding s L c → Holds s i t → k + t.height ≤ 2 ^ 40 →
    (∀ u, Memo (Binds L c) u → Step s u → Holds u (u.scalar "result") (t.bind L c k) → Q 0 u) →
    Runs program n "abstract_walk" [i, k] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i t k Q w b hd hk h
    refine runs_succ (k := f_abstract_walk) rfl rfl ?_
    have f := w.core.of hd
    have ft := f.top
    have next : wrap ((k : Int) + 1) = (k + 1 : Nat) := by
      rw [wrap_small (by omega) (by omega)]; rfl
    have keep : ∀ {q m}, Holds s q m → m = t.bind L c k →
        Q 0 { s with scalar := set s.scalar "result" q } := fun {q _} d e => by
      obtain ⟨x, y⟩ := w.result (i := q)
      exact h _ x y (by simpa using e ▸ y.grow.holds d)
    have hit : ∀ {q}, s.array "walkStamp" q = s.scalar "walkEpoch" → s.array "walkKey" q = i →
        s.array "walkOffset" q = k →
        Q 0 { s with scalar := set s.scalar "result" (s.array "walkResult" q) } := fun {q} x y z => by
      obtain ⟨r, l, m, x1, x2, x3, x4⟩ := w.cache q x
      rw [y] at x1
      have : l = k := by omega
      subst this
      exact keep x3 (by rw [x4, hd.unique x1])
    have save : ∀ {u q}, Memo (Binds L c) u → Step s u →
        Holds u (u.scalar "result") (t.bind L c k) → Q 0 (cached u q i k) := fun {_ q} wu mu du => by
      obtain ⟨x, y⟩ := wu.record (c := q) (mu.grow.holds hd) du rfl
      exact h _ x (mu.trans y) (y.grow.holds du)
    have same : (s.array "nodeFree" i ≤ L) →
        Q 0 { s with scalar := set s.scalar "result" i } := fun z =>
      keep hd (bind_low L c (by omega)).symm
    cases hd with
    | free v e x y =>
      rename_i ty m
      simp only [tagOf] at e
      simp only [Term.top] at ft
      have r := b.range
      simp [f_abstract_walk, binary, truth, e, x, b.level, b.count]
      intros
      refine ⟨same, fun _ => ?_⟩
      intro _ _ _ _ _ _ lt
      intros
      have w1 : wrap ((L : Int) + c) = L + c := wrap_small (by omega) (by omega)
      rw [w1] at lt
      have w2 : wrap (wrap (wrap ((k : Int) + c) - 1) - wrap ((m : Int) - L)) =
          (k + (c - 1 - (m - L)) : Nat) := by
        simp only [Term.height] at hk
        rw [wrap_small (n := (k : Int) + c) (by omega) (by omega),
          wrap_small (n := (k : Int) + c - 1) (by omega) (by omega),
          wrap_small (n := (m : Int) - L) (by omega) (by omega), wrap_small (by omega) (by omega)]
        omega
      rw [w2]
      refine memo_node (Q := fun _ u => Q 0 u) w .var fun u wu mu du => h u wu mu ?_
      simpa [Term.bind, show ¬m < L by omega] using du
    | app v e x y =>
      simp only [tagOf] at e
      simp only [Term.height] at hk
      simp [f_abstract_walk, binary, truth, e, b.level, next]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact ih w b x (by omega) fun a wa ma da =>
            ih wa (b.step ma) (ma.grow.holds y) (by omega) fun u wu mu du =>
              memo_node wu (.app (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz
        | refine And.intro ?_ ?_
        | intro _
    | lam v e x y =>
      simp only [tagOf] at e
      simp only [Term.height] at hk
      simp [f_abstract_walk, binary, truth, e, b.level, next]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact ih w b x (by omega) fun a wa ma da =>
            ih (k := k + 1) wa (b.step ma) (ma.grow.holds y) (by omega) fun u wu mu du =>
              memo_node wu (.lam (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz
        | refine And.intro ?_ ?_
        | intro _
    | pi v e x y =>
      simp only [tagOf] at e
      simp only [Term.height] at hk
      simp [f_abstract_walk, binary, truth, e, b.level, next]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact ih w b x (by omega) fun a wa ma da =>
            ih (k := k + 1) wa (b.step ma) (ma.grow.holds y) (by omega) fun u wu mu du =>
              memo_node wu (.pi (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz
        | refine And.intro ?_ ?_
        | intro _
    | letE v e p x y z =>
      simp only [tagOf] at e
      simp only [Term.height] at hk
      simp [f_abstract_walk, binary, truth, e, b.level, next]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact ih w b x (by omega) fun a wa ma da => by
            intros
            rw [ma.grow.first p]
            exact ih wa (b.step ma) (ma.grow.holds y) (by omega) fun u wu mu du => by
              intros
              rw [(ma.trans mu).grow.second p]
              exact ih (k := k + 1) wu (b.step (ma.trans mu)) ((ma.trans mu).grow.holds z)
                (by omega) fun r wr mr dr => memo_let wr ((mu.trans mr).grow.holds da)
                  (mr.grow.holds du) dr fun z wz mz hz => by
                    intros; exact save wz (((ma.trans mu).trans mr).trans mz) hz
        | refine And.intro ?_ ?_
        | intro _
    | proj v e p x y z q =>
      simp only [tagOf] at e
      simp only [Term.height] at hk
      simp [f_abstract_walk, binary, truth, e, b.level]
      intros
      refine ⟨same, fun _ => ?_⟩
      subst y z
      repeat' first
        | exact hit (by assumption) (by assumption) (by assumption)
        | exact ih w b x (by omega) fun a wa ma da =>
            memo_node wa (.proj da (ma.grow.paired p) (by rw [ma.grow.second p]; exact q)) fun z wz mz hz => by
              rw [ma.grow.first p, ma.grow.second p] at hz
              intros; exact save wz (ma.trans mz) hz
        | refine And.intro ?_ ?_
        | intro _
    | var v e =>
      have z : s.array "nodeFree" i ≤ L := by rw [ft]; simp [Term.top]
      simp only [tagOf] at e
      simp [f_abstract_walk, binary, truth, e, b.level, z]
      intros
      exact ⟨same z, fun y => absurd z (by omega)⟩
    | sort v e =>
      have z : s.array "nodeFree" i ≤ L := by rw [ft]; simp [Term.top]
      simp only [tagOf] at e
      simp [f_abstract_walk, binary, truth, e, b.level, z]
      intros
      exact ⟨same z, fun y => absurd z (by omega)⟩
    | const v e =>
      have z : s.array "nodeFree" i ≤ L := by rw [ft]; simp [Term.top]
      simp only [tagOf] at e
      simp [f_abstract_walk, binary, truth, e, b.level, z]
      intros
      exact ⟨same z, fun y => absurd z (by omega)⟩
    | natural v e =>
      have z : s.array "nodeFree" i ≤ L := by rw [ft]; simp [Term.top]
      simp only [tagOf] at e
      simp [f_abstract_walk, binary, truth, e, b.level, z]
      intros
      exact ⟨same z, fun y => absurd z (by omega)⟩
    | text v e =>
      have z : s.array "nodeFree" i ≤ L := by rw [ft]; simp [Term.top]
      simp only [tagOf] at e
      simp [f_abstract_walk, binary, truth, e, b.level, z]
      intros
      exact ⟨same z, fun y => absurd z (by omega)⟩

end Lanoda.Shell
