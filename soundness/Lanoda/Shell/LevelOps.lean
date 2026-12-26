import Lanoda.Shell.LevelStore
namespace Lanoda.Shell
open Kernel

theorem den_of_arrays {s t : State} (h : t.array = s.array) {i l} (d : Den s i l) : Den t i l := by
  induction d with
  | zero a => exact .zero (h ▸ a)
  | succ a _ ih => exact .succ (h ▸ a) (h ▸ ih)
  | max a _ _ x y => exact .max (h ▸ a) (h ▸ x) (h ▸ y)
  | imax a _ _ x y => exact .imax (h ▸ a) (h ▸ x) (h ▸ y)
  | param a e => exact .param (h ▸ a) (h ▸ e)

theorem Store.scalar {s : State} (h : Store s) {x v} (hx : x ≠ "levelCount") :
    Store { s with scalar := set s.scalar x v } := by
  have e : set s.scalar x v "levelCount" = s.scalar "levelCount" := set_other _ (Ne.symm hx)
  refine ⟨by simpa [e] using h.count, by simpa [e] using h.fresh, ?_, h.opened, h.zero, h.null, h.plain⟩
  intro i hi
  obtain ⟨l, d, c⟩ := h.den i hi
  exact ⟨l, den_of_arrays (s := s) (t := ⟨set s.scalar x v, s.array⟩) rfl d, c⟩

theorem extends_result (s : State) (v) :
    Extends s { s with scalar := set s.scalar "result" v } := by
  refine ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" v, s.array⟩) rfl d, fun _ _ => rfl, ?_, by simp⟩
  intro x hx
  simp only [levelScalars, List.mem_cons, not_or] at hx
  simp [set, hx]

/-- The level `a` has the value of `b`, and it uses only parameters of `b`. -/
def Tight (a b : Level) : Prop := a.Equiv b ∧ ∀ us, b.Scoped us → a.Scoped us

theorem Tight.refl (a : Level) : Tight a a := ⟨fun _ => rfl, fun _ => id⟩
theorem Tight.trans {a b c : Level} (h : Tight a b) (k : Tight b c) : Tight a c :=
  ⟨fun v => (h.1 v).trans (k.1 v), fun us q => h.2 us (k.2 us q)⟩
theorem Tight.succ {a b : Level} (h : Tight a b) : Tight (.succ a) (.succ b) := ⟨fun v => congrArg (· + 1) (h.1 v), h.2⟩
theorem Tight.max {a b c e : Level} (h : Tight a b) (k : Tight c e) : Tight (.max a c) (.max b e) :=
  ⟨fun v => by simp only [Level.eval, h.1 v, k.1 v], fun us q => ⟨h.2 us q.1, k.2 us q.2⟩⟩
theorem Tight.imax {a b c e : Level} (h : Tight a b) (k : Tight c e) : Tight (.imax a c) (.imax b e) :=
  ⟨fun v => by simp only [Level.eval, h.1 v, k.1 v], fun us q => ⟨h.2 us q.1, k.2 us q.2⟩⟩

def Means (s : State) (i : Int) (l : Level) : Prop := ∃ m, Den s i m ∧ Tight m l

theorem Means.mono {s t i l} (h : Means s i l) (e : Extends s t) : Means t i l :=
  let ⟨m, d, q⟩ := h; ⟨m, e.keep _ _ d, q⟩

theorem Means.equiv {s i l m} (h : Means s i l) (e : Tight l m) : Means s i m :=
  let ⟨k, d, q⟩ := h; ⟨k, d, q.trans e⟩

theorem Den.means {s i l} (h : Den s i l) : Means s i l := ⟨l, h, .refl l⟩

/-- The outcome of an operation that builds a level and spends no fuel. -/
structure Built (s t : State) (l : Level) : Prop where
  store : Store t
  ext : Extends s t
  fuel : t.scalar "fuel" = s.scalar "fuel"
  means : Means t (t.scalar "result") l

theorem built_result {s : State} {i l} (h : Store s) (m : Means s i l) :
    Built s { s with scalar := set s.scalar "result" i } l :=
  ⟨h.scalar (by decide), extends_result _ _, by simp, by simpa using m.mono (extends_result s i)⟩

theorem Built.trans {s t u l m} (h : Built s t l) (k : Built t u m) : Built s u m :=
  ⟨k.store, h.ext.trans k.ext, k.fuel.trans h.fuel, k.means⟩

theorem den_zero {s} (h : Store s) : Den s 1 .zero := .zero h.zero

theorem make_built {n s j k l L Q} (hs : Store s) (sh : Shape s j k l L)
    (h : ∀ t, Built s t L → Q 0 t) : Runs program n "make_level" [j, k, l] s Q :=
  make_level_spec hs sh fun t a b c e => h t ⟨a, b, c, e.means⟩

theorem successor_spec {n s i l Q} (hs : Store s) (hi : Den s i l)
    (h : ∀ t, Built s t (.succ l) → Q 0 t) : Runs program n "level_successor" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_successor) rfl rfl ?_
    simp [f_level_successor]
    exact make_built hs (.succ hi) h

theorem maximum_spec {n s i j a b Q} (hs : Store s) (hi : Den s i a) (hj : Den s j b)
    (h : ∀ t, Built s t (.max a b) → Q 0 t) :
    Runs program n "level_maximum" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_maximum) rfl rfl ?_
    have left : (i = j ∨ j = 1) → a.Equiv (.max a b) := by
      rintro (rfl | rfl) v
      · rw [hi.unique hj]; exact (Nat.max_self _).symm
      · rw [hj.unique (den_zero hs)]; exact (Nat.max_zero _).symm
    have right : i = 1 → b.Equiv (.max a b) := by
      rintro rfl v
      rw [hi.unique (den_zero hs)]; exact (Nat.zero_max _).symm
    simp [f_level_maximum, binary, truth]
    have l := fun c => h _ (built_result hs (hi.means.equiv ⟨left c, fun _ q => q.1⟩))
    have r := fun c => h _ (built_result hs (hj.means.equiv ⟨right c, fun _ q => q.2⟩))
    have m := make_built (n := n) (Q := fun _ => Q 0) hs (.max hi hj) h
    grind

theorem impredicative_spec {n s i j a b Q} (hs : Store s) (hi : Den s i a) (hj : Den s j b)
    (h : ∀ t, Built s t (.imax a b) → Q 0 t) :
    Runs program n "level_impredicative" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_impredicative) rfl rfl ?_
    have right : (j = 1 ∨ i = 1 ∨ i = j) → b.Equiv (.imax a b) := by
      rintro (rfl | rfl | rfl) v
      · rw [hj.unique (den_zero hs)]; rfl
      · rw [hi.unique (den_zero hs)]; simp only [Level.eval]; split
        · assumption
        · exact (Nat.zero_max _).symm
      · rw [hi.unique hj]; simp only [Level.eval]; split
        · assumption
        · exact (Nat.max_self _).symm
    have upper : s.array "levelTag" j = 2 → (Level.max a b).Equiv (.imax a b) := by
      intro e v
      cases hj <;> first | omega | simp [Level.eval]
    simp [f_level_impredicative, binary, truth]
    have r := fun c => h _ (built_result hs (hj.means.equiv ⟨right c, fun _ q => q.2⟩))
    have m := make_built (n := n) (Q := fun _ => Q 0) hs (.imax hi hj) h
    have u := fun c => maximum_spec (n := n) (Q := fun _ => Q 0) hs hi hj fun t b =>
      h t ⟨b.store, b.ext, b.fuel, b.means.equiv ⟨upper c, fun _ q => q⟩⟩
    grind

theorem equiv_succ {a b : Level} (h : a.Equiv b) : (Level.succ a).Equiv (.succ b) :=
  fun v => congrArg (· + 1) (h v)
theorem equiv_max {a b c e : Level} (h : a.Equiv b) (k : c.Equiv e) :
    (Level.max a c).Equiv (.max b e) := fun v => by simp only [Level.eval, h v, k v]
theorem equiv_imax {a b c e : Level} (h : a.Equiv b) (k : c.Equiv e) :
    (Level.imax a c).Equiv (.imax b e) := fun v => by simp only [Level.eval, h v, k v]

theorem inst_eval (v : Nat → Nat) (g : Nat → Level) : ∀ l : Level,
    (l.inst g).eval v = l.eval fun n => (g n).eval v
  | .zero => rfl
  | .succ a => by simp only [Level.inst, Level.eval, inst_eval v g a]
  | .max a b => by simp only [Level.inst, Level.eval, inst_eval v g a, inst_eval v g b]
  | .imax a b => by simp only [Level.inst, Level.eval, inst_eval v g a, inst_eval v g b]
  | .param n => rfl

theorem closed_inst (g : Nat → Level) : ∀ {l : Level}, Closed l → l.inst g = l
  | .zero, _ => rfl
  | .succ a, h => by rw [Level.inst, closed_inst g (l := a) h]
  | .max a b, h => by rw [Level.inst, closed_inst g h.1, closed_inst g h.2]
  | .imax a b, h => by rw [Level.inst, closed_inst g h.1, closed_inst g h.2]

def Bound (s : State) (g : Nat → Level) : Prop := ∀ n : Nat,
  (s.array "levelValue" n = 0 → g n = .param n) ∧
  (s.array "levelValue" n ≠ 0 → Den s (s.array "levelValue" n) (g n))

theorem Extends.levelValue {s t} (h : Extends s t) :
    t.array "levelValue" = s.array "levelValue" := h.arrays _ (by decide)

theorem Bound.mono {s t g} (h : Bound s g) (e : Extends s t) : Bound t g := fun n => by
  rw [e.levelValue]; exact ⟨(h n).1, fun k => e.keep _ _ ((h n).2 k)⟩

theorem Den.right_max {s i a b} (h : Den s i (.max a b)) : Den s (s.array "levelRight" i) b := by
  cases h; assumption
theorem Den.right_imax {s i a b} (h : Den s i (.imax a b)) : Den s (s.array "levelRight" i) b := by
  cases h; assumption

theorem instantiate_level_spec {g : Nat → Level} : ∀ {n s i l Q}, Store s → Bound s g → Den s i l →
    (∀ t, Built s t (l.inst g) → Q 0 t) → Runs program n "instantiate_level" [i] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i l Q hs hg hd h
    refine runs_succ (k := f_instantiate_level) rfl rfl ?_
    have same : s.array "levelOpen" i = 0 →
        Q 0 { s with scalar := set s.scalar "result" i } := fun o =>
      h _ (built_result hs (by rw [closed_inst g (closed_of_open hs hd o)]; exact hd.means))
    cases hd with
    | zero e =>
      simp [f_instantiate_level, binary, truth, e]
      intros
      exact ⟨same, fun o => absurd (hs.plain i e) o⟩
    | succ e a =>
      simp [f_instantiate_level, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine ih hs hg a fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      refine successor_spec bt.store dm fun u bu => ?_
      exact h u (bt.trans ⟨bu.store, bu.ext, bu.fuel, bu.means.equiv qm.succ⟩)
    | max e a b =>
      have whole := Den.max e a b
      simp [f_instantiate_level, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine ih hs hg a fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      intro _ _
      have hb := (bt.ext.keep _ _ whole).right_max
      refine ih bt.store (hg.mono bt.ext) hb fun u bu => ?_
      obtain ⟨k, dk, qk⟩ := bu.means
      refine maximum_spec bu.store (bu.ext.keep _ _ dm) dk fun w bw => ?_
      exact h w ((bt.trans bu).trans
        ⟨bw.store, bw.ext, bw.fuel, bw.means.equiv (qm.max qk)⟩)
    | imax e a b =>
      have whole := Den.imax e a b
      simp [f_instantiate_level, binary, truth, e]
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine ih hs hg a fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      intro _ _
      have hb := (bt.ext.keep _ _ whole).right_imax
      refine ih bt.store (hg.mono bt.ext) hb fun u bu => ?_
      obtain ⟨k, dk, qk⟩ := bu.means
      refine impredicative_spec bu.store (bu.ext.keep _ _ dm) dk fun w bw => ?_
      exact h w ((bt.trans bu).trans
        ⟨bw.store, bw.ext, bw.fuel, bw.means.equiv (qm.imax qk)⟩)
    | @param _ k e e' =>
      simp [f_instantiate_level, binary, truth, e, e']
      intros
      refine ⟨same, fun _ => ?_⟩
      intros
      refine ⟨fun z => ?_, fun z => h _ (built_result hs ((hg k).2 z).means)⟩
      have b := built_result hs (Den.param e e').means
      have c : set (set s.scalar "result" (s.array "levelValue" k)) "result" i =
          set s.scalar "result" i := by funext x; simp only [set]; split <;> rfl
      rw [c]
      exact h _ (by rw [Level.inst, (hg k).1 z]; exact b)

end Lanoda.Shell
