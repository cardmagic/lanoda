import Lanoda.Shell.Memo
import Lanoda.Theory
namespace Lanoda.Shell
open Kernel

def Term.instLevels (g : Nat → Level) : Term → Term
  | .sort l => .sort (l.inst g)
  | .const c ls => .const c (ls.map (Level.inst g))
  | .app f a => .app (f.instLevels g) (a.instLevels g)
  | .lam f a => .lam (f.instLevels g) (a.instLevels g)
  | .pi f a => .pi (f.instLevels g) (a.instLevels g)
  | .letE t v b => .letE (t.instLevels g) (v.instLevels g) (b.instLevels g)
  | .proj f i e => .proj f i (e.instLevels g)
  | .free n t => .free n (t.instLevels g)
  | t => t

theorem closed_map (g : Nat → Level) : ∀ {ls : List Level}, (∀ l ∈ ls, Closed l) →
    ls.map (Level.inst g) = ls
  | [], _ => rfl
  | l :: ls, h => by
    rw [List.map_cons, closed_inst g (h l (by simp)), closed_map g fun x hx => h x (by simp [hx])]

theorem plain_inst (g) : ∀ {t : Term}, t.Plain → t.instLevels g = t
  | .sort l, h => by rw [Term.instLevels, closed_inst g h]
  | .const c ls, h => by rw [Term.instLevels, closed_map g h]
  | .app f a, h => by rw [Term.instLevels, plain_inst g h.1, plain_inst g h.2]
  | .lam f a, h => by rw [Term.instLevels, plain_inst g h.1, plain_inst g h.2]
  | .pi f a, h => by rw [Term.instLevels, plain_inst g h.1, plain_inst g h.2]
  | .letE t v b, h => by
    rw [Term.instLevels, plain_inst g h.1, plain_inst g h.2.1, plain_inst g h.2.2]
  | .proj _ _ e, h => by rw [Term.instLevels, plain_inst g (t := e) h]
  | .free _ t, h => by rw [Term.instLevels, plain_inst g (t := t) h]
  | .var _, _ | .natural _ _ _, _ | .text _ _, _ => rfl

theorem levels_refl : ∀ ls : List Level, LevelsEquiv ls ls
  | [] => .nil
  | l :: ls => .cons (fun _ => rfl) (levels_refl ls)

/-- `Tight` for each level in two lists. -/
inductive TightAll : List Level → List Level → Prop
  | nil : TightAll [] []
  | cons {a b as bs} : Tight a b → TightAll as bs → TightAll (a :: as) (b :: bs)

theorem TightAll.equiv {as bs} (h : TightAll as bs) : LevelsEquiv as bs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.1 ih

theorem TightAll.scoped {us as bs} (h : TightAll as bs) : (∀ l ∈ bs, l.Scoped us) → ∀ l ∈ as, l.Scoped us := by
  induction h with
  | nil => exact fun _ l m => by cases m
  | cons a _ ih =>
    intro q l m
    rcases List.mem_cons.1 m with rfl | m
    · exact a.2 us (q _ (by simp))
    · exact ih (fun k n => q k (by simp [n])) l m

/-- Equal terms, up to equal values of the universe levels. The first term uses only universe parameters of the second term. -/
inductive Like : Term → Term → Prop
  | refl (a) : Like a a
  | sort {l m} : Tight l m → Like (.sort l) (.sort m)
  | const {ls ms} (c) : TightAll ls ms → Like (.const c ls) (.const c ms)
  | app {f g a b} : Like f g → Like a b → Like (.app f a) (.app g b)
  | lam {f g a b} : Like f g → Like a b → Like (.lam f a) (.lam g b)
  | pi {f g a b} : Like f g → Like a b → Like (.pi f a) (.pi g b)
  | letE {t u v w a b} : Like t u → Like v w → Like a b → Like (.letE t v a) (.letE u w b)
  | proj {a b} (f i) : Like a b → Like (.proj f i a) (.proj f i b)

abbrev Rewrites (g : Nat → Level) : Term → Nat → Term → Prop := fun t _ m => Like m (t.instLevels g)

theorem Bound.step {s t g} (b : Bound s g) (h : Step s t) : Bound t g := fun n => by
  rw [h.outside.arrays "levelValue" (by decide)]
  exact ⟨(b n).1, fun k => h.grow.level _ _ ((b n).2 k)⟩

theorem level_list_spec {R g} : ∀ {n s p ls} {Q : Int → State → Prop}, Memo R s → Bound s g →
    Lists s p ls → (∀ u ms, Memo R u → Step s u → Lists u (u.scalar "result") ms →
      TightAll ms (ls.map (Level.inst g)) → Q 0 u) →
    Runs program n "instantiate_level_list" [p] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s p ls Q w b hl h
    refine runs_succ (k := f_instantiate_level_list) rfl rfl ?_
    simp [f_instantiate_level_list, binary, truth]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain ⟨x, y⟩ := w.result (i := 0)
      rw [hl.none z] at h
      exact h _ [] x y (by simpa using Lists.nil) .nil
    · intros
      obtain ⟨l, ks, rfl, pr, dl, dr⟩ := hl.some z
      refine ih w b dr fun a ms wa ma da qa => ?_
      intros
      rw [ma.grow.first pr]
      refine instantiate_level_spec wa.core.levels (b.step ma) (ma.grow.level _ _ dl) fun u bu => ?_
      obtain ⟨wu, mu⟩ := bu.memo wa
      obtain ⟨m, dm, qm⟩ := bu.means
      refine memo_pair wu fun v wv mv pv x y => ?_
      refine h v (m :: ms) wv ((ma.trans mu).trans mv) (.cons pv ?_ ?_) (.cons qm qa)
      · rw [x]; exact mv.grow.level _ _ dm
      · rw [y]; exact (mu.trans mv).grow.lists da

set_option maxHeartbeats 1000000 in
/-- The real function `universe_walk`. -/
theorem universe_walk_spec {g} : ∀ {n s i t} {Q : Int → State → Prop},
    Memo (Rewrites g) s → Bound s g → Holds s i t →
    (∀ u m, Memo (Rewrites g) u → Step s u → Holds u (u.scalar "result") m →
      Like m (t.instLevels g) → Q 0 u) →
    Runs program n "universe_walk" [i] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i t Q w b hd h
    refine runs_succ (k := f_universe_walk) rfl rfl ?_
    have f := w.core.of hd
    have keep : ∀ {q m}, Holds s q m → Like m (t.instLevels g) →
        Q 0 { s with scalar := set s.scalar "result" q } := fun {q _} d e => by
      obtain ⟨x, y⟩ := w.result (i := q)
      exact h _ _ x y (by simpa using y.grow.holds d) e
    have hit : ∀ {q}, s.array "walkStamp" q = s.scalar "walkEpoch" → s.array "walkKey" q = i →
        Q 0 { s with scalar := set s.scalar "result" (s.array "walkResult" q) } := fun {q} x y => by
      obtain ⟨r, l, m, x1, x2, x3, x4⟩ := w.cache q x
      rw [y] at x1
      exact keep x3 (hd.unique x1 ▸ x4)
    have save : ∀ {u q m}, Memo (Rewrites g) u → Step s u → Holds u (u.scalar "result") m →
        Like m (t.instLevels g) → Q 0 (cached u q i 0) := fun {_ q _} wu mu du e => by
      obtain ⟨x, y⟩ := wu.record (c := q) (k := 0) (mu.grow.holds hd) du e
      exact h _ _ x (mu.trans y) (y.grow.holds du) e
    have same : s.array "nodeTag" i < 16 →
        Q 0 { s with scalar := set s.scalar "result" i } := fun z =>
      keep hd (by rw [plain_inst g (f.plain z)]; exact .refl _)
    cases hd with
    | sort v e x =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine instantiate_level_spec w.core.levels b x fun u bu => ?_
      obtain ⟨wu, mu⟩ := bu.memo w
      obtain ⟨m, dm, qm⟩ := bu.means
      exact memo_node wu (.sort dm) fun z wz mz hz => h z _ wz (mu.trans mz) hz (.sort qm)
    | const v e x y =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine level_list_spec w b y fun u ms wu mu du qu => ?_
      rw [x]
      exact memo_node wu (.const du) fun z wz mz hz => h z _ wz (mu.trans mz) hz (.const _ qu)
    | app v e x y =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | exact ih w b x fun a t1 wa ma da q1 =>
            ih wa (b.step ma) (ma.grow.holds y) fun u t2 wu mu du q2 =>
              memo_node wu (.app (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz (.app q1 q2)
        | refine And.intro ?_ ?_
        | intro _
    | lam v e x y =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | exact ih w b x fun a t1 wa ma da q1 =>
            ih wa (b.step ma) (ma.grow.holds y) fun u t2 wu mu du q2 =>
              memo_node wu (.lam (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz (.lam q1 q2)
        | refine And.intro ?_ ?_
        | intro _
    | pi v e x y =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | exact ih w b x fun a t1 wa ma da q1 =>
            ih wa (b.step ma) (ma.grow.holds y) fun u t2 wu mu du q2 =>
              memo_node wu (.pi (mu.grow.holds da) du) fun z wz mz hz => by
                intros; exact save wz ((ma.trans mu).trans mz) hz (.pi q1 q2)
        | refine And.intro ?_ ?_
        | intro _
    | letE v e p x y z =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | exact ih w b x fun a t1 wa ma da q1 => by
            intros
            rw [ma.grow.first p]
            exact ih wa (b.step ma) (ma.grow.holds y) fun u t2 wu mu du q2 => by
              intros
              rw [(ma.trans mu).grow.second p]
              exact ih wu (b.step (ma.trans mu)) ((ma.trans mu).grow.holds z)
                fun r t3 wr mr dr q3 => memo_let wr ((mu.trans mr).grow.holds da)
                  (mr.grow.holds du) dr fun z wz mz hz => by
                    intros; exact save wz (((ma.trans mu).trans mr).trans mz) hz (.letE q1 q2 q3)
        | refine And.intro ?_ ?_
        | intro _
    | proj v e p x y z qk =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      subst y z
      repeat' first
        | exact hit (by assumption) (by assumption)
        | exact ih w b x fun a t1 wa ma da q1 =>
            memo_node wa (.proj da (ma.grow.paired p) (by rw [ma.grow.second p]; exact qk)) fun z wz mz hz => by
              rw [ma.grow.first p, ma.grow.second p] at hz
              intros; exact save wz (ma.trans mz) hz (.proj _ _ q1)
        | refine And.intro ?_ ?_
        | intro _
    | var v e =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | refine And.intro ?_ ?_
        | intro _
    | natural v e =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | refine And.intro ?_ ?_
        | intro _
    | text v e =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | refine And.intro ?_ ?_
        | intro _
    | free v e =>
      simp only [tagOf] at e
      simp [f_universe_walk, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      repeat' first
        | exact hit (by assumption) (by assumption)
        | refine And.intro ?_ ?_
        | intro _

end Lanoda.Shell
