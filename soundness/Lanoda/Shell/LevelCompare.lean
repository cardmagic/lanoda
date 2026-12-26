import Lanoda.Shell.LevelOps
namespace Lanoda.Shell
open Kernel

theorem Den.imax_of {s i l} (h : Den s i l) (e : s.array "levelTag" i = 4) :
    ∃ a b, l = .imax a b ∧ Den s (s.array "levelLeft" i) a ∧ Den s (s.array "levelRight" i) b := by
  cases h <;> first | omega | exact ⟨_, _, rfl, by assumption, by assumption⟩

theorem Den.max_of {s i l} (h : Den s i l) (e : s.array "levelTag" i = 3) :
    ∃ a b, l = .max a b ∧ Den s (s.array "levelLeft" i) a ∧ Den s (s.array "levelRight" i) b := by
  cases h <;> first | omega | exact ⟨_, _, rfl, by assumption, by assumption⟩

theorem Den.succ_of {s i l} (h : Den s i l) (e : s.array "levelTag" i = 2) :
    ∃ a, l = .succ a ∧ Den s (s.array "levelLeft" i) a := by
  cases h <;> first | omega | exact ⟨_, rfl, by assumption⟩

theorem Den.param_of {s i l} (h : Den s i l) (e : s.array "levelTag" i = 5) :
    ∃ n : Nat, l = .param n ∧ s.array "levelLeft" i = n := by
  cases h <;> first | omega | exact ⟨_, rfl, by assumption⟩

theorem nat_max (a b : Nat) : Nat.max a b = max a b := rfl

theorem spread_max (a b c : Level) :
    (Level.max (.imax a b) (.imax a c)).Equiv (.imax a (.max b c)) := by
  intro v
  simp only [Level.eval, nat_max]
  by_cases hy : b.eval v = 0 <;> by_cases hz : c.eval v = 0
  · simp [hy, hz]
  · simp [hy, hz]
  · simp [hy, hz]
  · have : max (b.eval v) (c.eval v) ≠ 0 := by omega
    simp only [hy, hz, this, ite_false]; omega

theorem spread_imax (a b c : Level) :
    (Level.max (.imax a c) (.imax b c)).Equiv (.imax a (.imax b c)) := by
  intro v
  simp only [Level.eval, nat_max]
  by_cases hz : c.eval v = 0
  · simp [hz]
  · have : max (b.eval v) (c.eval v) ≠ 0 := by omega
    simp only [hz, this, ite_false]; omega

theorem distribute_spec {n s i a b Q} (hs : Store s) (hi : Den s i (.imax a b))
    (h : ∀ t, Built s t (.imax a b) → Q 0 t) :
    Runs program n "distribute_level" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_distribute_level) rfl rfl ?_
    obtain ⟨_, _, e, da, db⟩ := hi.imax_of (by cases hi; assumption)
    cases e
    simp [f_distribute_level, binary, truth]
    intros
    constructor
    · intro e _ _
      obtain ⟨x, y, rfl, dx, dy⟩ := db.max_of e
      refine impredicative_spec hs da dx fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      obtain ⟨_, _, e', _, dy'⟩ := ((bt.ext.keep _ _ db)).max_of (by
        have := bt.ext.keep _ _ db; cases this; assumption)
      cases e'
      intros
      refine impredicative_spec bt.store (bt.ext.keep _ _ da) dy' fun u bu => ?_
      obtain ⟨k, dk, qk⟩ := bu.means
      refine maximum_spec bu.store (bu.ext.keep _ _ dm) dk fun w bw => ?_
      exact h w ((bt.trans bu).trans ⟨bw.store, bw.ext, bw.fuel,
        (bw.means.equiv (qm.max qk)).equiv ⟨spread_max a x y, fun _ q => by simp only [Level.Scoped] at q ⊢; grind⟩⟩)
    · intro _ _ _ e _ _
      obtain ⟨x, y, rfl, dx, dy⟩ := db.imax_of e
      refine impredicative_spec hs da dy fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      refine maximum_spec bt.store dm (bt.ext.keep _ _ db) fun w bw => ?_
      exact h w (bt.trans ⟨bw.store, bw.ext, bw.fuel,
        (bw.means.equiv (qm.max (.refl _))).equiv ⟨spread_imax a x y, fun _ q => by simp only [Level.Scoped] at q ⊢; grind⟩⟩)

theorem spread_spec : ∀ {n s i l Q}, Store s → Den s i l →
    (∀ t, Built s t l → Q 0 t) → Runs program n "spread_level" [i] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i l Q hs hd h
    refine runs_succ (k := f_spread_level) rfl rfl ?_
    have b0 := built_result hs hd.means
    have d0 := b0.ext.keep _ _ hd
    have same := h _ b0
    simp [f_spread_level, binary, truth]
    intros
    refine ⟨fun e _ _ => ?_, fun _ => ⟨fun e _ _ => ?_, fun _ =>
      ⟨fun _ => same, fun e _ _ _ _ => ⟨fun _ => ?_, fun _ => same⟩⟩⟩⟩
    · obtain ⟨a, rfl, da⟩ := d0.succ_of e
      refine ih b0.store da fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      refine successor_spec bt.store dm fun u bu => ?_
      exact h u ((b0.trans bt).trans ⟨bu.store, bu.ext, bu.fuel, bu.means.equiv qm.succ⟩)
    · obtain ⟨a, b, rfl, da, db⟩ := d0.max_of e
      refine ih b0.store da fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      intros
      refine ih bt.store (bt.ext.keep _ _ d0).right_max fun u bu => ?_
      obtain ⟨k, dk, qk⟩ := bu.means
      refine maximum_spec bu.store (bu.ext.keep _ _ dm) dk fun w bw => ?_
      exact h w (((b0.trans bt).trans bu).trans
        ⟨bw.store, bw.ext, bw.fuel, bw.means.equiv (qm.max qk)⟩)
    · obtain ⟨a, b, rfl, da, db⟩ := d0.imax_of e
      refine distribute_spec b0.store d0 fun t bt => ?_
      obtain ⟨m, dm, qm⟩ := bt.means
      refine ih bt.store dm fun u bu => ?_
      exact h u ((b0.trans bt).trans ⟨bu.store, bu.ext, bu.fuel, bu.means.equiv qm⟩)

theorem Den.left_max {s i a b} (h : Den s i (.max a b)) : Den s (s.array "levelLeft" i) a := by
  cases h; assumption

theorem Den.left_imax {s i a b} (h : Den s i (.imax a b)) : Den s (s.array "levelLeft" i) a := by
  cases h; assumption

/-- Only `result` changes. -/
structure Quiet (s t : State) : Prop where
  arrays : t.array = s.array
  scalars : ∀ x, x ≠ "result" → t.scalar x = s.scalar x

theorem Quiet.trans {s t u} (h : Quiet s t) (k : Quiet t u) : Quiet s u :=
  ⟨k.arrays.trans h.arrays, fun x m => (k.scalars x m).trans (h.scalars x m)⟩

theorem Quiet.den {s t i l} (h : Quiet s t) (d : Den s i l) : Den t i l :=
  den_of_arrays h.arrays d

theorem Quiet.store {s t} (h : Quiet s t) (k : Store s) : Store t := by
  have c := h.scalars "levelCount" (by decide)
  refine ⟨by rw [c]; exact k.count, by rw [c, h.arrays]; exact k.fresh, ?_,
    by rw [h.arrays]; exact k.opened, by rw [h.arrays]; exact k.zero, by rw [h.arrays]; exact k.null,
    by rw [h.arrays]; exact k.plain⟩
  rw [h.arrays]
  intro i hi
  obtain ⟨l, d, e⟩ := k.den i hi
  exact ⟨l, h.den d, e⟩

theorem Quiet.ext {s t} (h : Quiet s t) : Extends s t := by
  refine ⟨fun _ _ => h.den, fun a _ => by rw [h.arrays], fun x hx => h.scalars x ?_,
    Int.le_of_eq (h.scalars _ (by decide))⟩
  rintro rfl
  exact hx (by decide)

theorem open_impredicative_spec : ∀ {n s i l} {Q : Int → State → Prop}, Den s i l →
    (∀ r t, Quiet s t → (r = 0 → ∃ k : Nat, t.scalar "result" = k) → Q r t) →
    Runs program n "open_impredicative" [i] s Q := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro s i l Q hd h
    refine runs_succ (k := f_open_impredicative) rfl rfl ?_
    have fail := h 1 s ⟨rfl, fun _ _ => rfl⟩ (by omega)
    have one : ∀ {j m}, Den s j m → Runs program n "open_impredicative" [j] s
        fun r t => (r = 0 → Q 0 t) ∧ (¬r = 0 → Q 1 t) := fun {_ _} dj =>
      ih dj fun r t q k => ⟨fun z => h 0 t q fun _ => k z, fun _ => h 1 t q (by omega)⟩
    have two : ∀ {j m} (x : State → Int) {b}, Den s j m → (∀ t, Quiet s t → Den t (x t) b) →
        Runs program n "open_impredicative" [j] s fun r t => (r = 0 → Q 0 t) ∧
          (¬r = 0 → Runs program n "open_impredicative" [x t] t
            fun r t => (r = 0 → Q 0 t) ∧ (¬r = 0 → Q 1 t)) := fun {_ _} x {_} dj dx =>
      ih dj fun r t q k => ⟨fun z => h 0 t q fun _ => k z, fun _ =>
        ih (dx t q) fun r u q' k' => ⟨fun z => h 0 u (q.trans q') fun _ => k' z,
          fun _ => h 1 u (q.trans q') (by omega)⟩⟩
    cases hd with
    | zero e => simp [f_open_impredicative, binary, truth, e]; intros; exact fail
    | param e _ => simp [f_open_impredicative, binary, truth, e]; intros; exact fail
    | succ e a => simp [f_open_impredicative, binary, truth, e]; intros; exact one a
    | max e a b =>
      have whole := Den.max e a b
      simp [f_open_impredicative, binary, truth, e]
      intro _ _ _ _
      refine Runs.mono (two (fun t => t.array "levelRight" i) a fun t q => (q.den whole).right_max)
        fun r t k => ⟨k.1, fun z _ _ => k.2 z⟩
    | imax e a b =>
      have whole := Den.imax e a b
      simp [f_open_impredicative, binary, truth, e]
      intros
      refine ⟨fun e' _ _ _ _ => ?_, fun _ _ _ => ?_⟩
      · obtain ⟨m, _, hm⟩ := b.param_of e'
        exact h 0 _ ⟨rfl, fun x hx => set_other _ hx⟩ fun _ => ⟨m, by simpa using hm⟩
      · refine Runs.mono (two (fun t => t.array "levelLeft" i) b fun t q =>
          (q.den whole).left_imax) fun r t k => ⟨k.1, fun z _ _ => k.2 z⟩

theorem frame_store {s t : State} (hs : Store s) (c : t.scalar "levelCount" = s.scalar "levelCount")
    (h : ∀ a ∈ levelArrays, t.array a = s.array a) :
    Store t ∧ (∀ i l, Den s i l ↔ Den t i l) := by
  have ht := h "levelTag" (by decide)
  have hl := h "levelLeft" (by decide)
  have hr := h "levelRight" (by decide)
  have ho := h "levelOpen" (by decide)
  have go : ∀ {s t : State}, t.array "levelTag" = s.array "levelTag" →
      t.array "levelLeft" = s.array "levelLeft" → t.array "levelRight" = s.array "levelRight" →
      ∀ i l, Den s i l → Den t i l := by
    intro s t ht hl hr i l d
    induction d with
    | zero a => exact .zero (ht ▸ a)
    | succ a _ ih => exact .succ (ht ▸ a) (hl ▸ ih)
    | max a _ _ x y => exact .max (ht ▸ a) (hl ▸ x) (hr ▸ y)
    | imax a _ _ x y => exact .imax (ht ▸ a) (hl ▸ x) (hr ▸ y)
    | param a e => exact .param (ht ▸ a) (hl ▸ e)
  refine ⟨⟨by rw [c]; exact hs.count, by rw [c, ht]; exact hs.fresh, ?_, by rw [ho]; exact hs.opened,
    by rw [ht]; exact hs.zero, by rw [ht]; exact hs.null, by rw [ht, ho]; exact hs.plain⟩,
    fun i l => ⟨go ht hl hr i l, go ht.symm hl.symm hr.symm i l⟩⟩
  rw [ht, ho]
  intro i hi
  obtain ⟨l, d, e⟩ := hs.den i hi
  exact ⟨l, go ht hl hr i l d, e⟩

def Zeroed (s : State) : Prop := ∀ i, s.array "levelValue" i = 0

def Room (s : State) (d : Int) : Prop :=
  0 ≤ s.scalar "fuel" ∧ -(2 ^ 62) ≤ d - s.scalar "fuel" ∧ d + s.scalar "fuel" ≤ 2 ^ 62

def AtMost (a b : Level) (d : Int) : Prop := ∀ v, (a.eval v : Int) ≤ b.eval v + d

structure After (s t : State) : Prop where
  store : Store t
  ext : Extends s t
  fuel : 0 ≤ t.scalar "fuel"

def AtMostSpec (g : String) (pre : List Int) (n : Nat) : Prop :=
  ∀ {s i j a b d} {Q : Int → State → Prop}, Store s → Zeroed s → Den s i a → Den s j b → Room s d →
    (∀ r t, After s t → (r = 0 → AtMost a b d) → Q r t) →
    Runs program n g (pre ++ [i, j, d]) s Q

theorem split_cases {a b : Level} {d : Int} {k : Nat}
    (h0 : AtMost (a.inst fun n => if n = k then .zero else .param n)
      (b.inst fun n => if n = k then .zero else .param n) d)
    (h1 : AtMost (a.inst fun n => if n = k then .succ (.param k) else .param n)
      (b.inst fun n => if n = k then .succ (.param k) else .param n) d) : AtMost a b d := by
  intro v
  rcases hk : v k with _ | m
  · have e : (fun n => Level.eval v (if n = k then .zero else .param n)) = v := by
      funext n; split
      · subst n; exact hk.symm
      · rfl
    simpa only [inst_eval, e] using h0 v
  · have e : (fun n => Level.eval (fun n => if n = k then m else v n)
        (if n = k then .succ (.param k) else .param n)) = v := by
      funext n; split
      · subst n; simp [Level.eval, hk]
      · simp [Level.eval, *]
    simpa only [inst_eval, e] using h1 fun n => if n = k then m else v n

set_option maxHeartbeats 1600000 in
theorem level_at_most_step {n} (ih : AtMostSpec "level_at_most" [] n)
    (sp : ∀ k : Nat, AtMostSpec "split_level" [(k : Int)] n) :
    AtMostSpec "level_at_most" [] (n + 1) := by
  intro s i j a b d Q hs hz ha hb hr h
  refine runs_succ (k := f_level_at_most) rfl rfl ?_
  have low : wrap (d - 1) = d - 1 := wrap_small (by have := hr; unfold Room at this; omega)
    (by have := hr; unfold Room at this; omega)
  have high : wrap (d + 1) = d + 1 := wrap_small (by have := hr; unfold Room at this; omega)
    (by have := hr; unfold Room at this; omega)
  simp [f_level_at_most, binary, truth, low, high]
  intros
  refine spend_spec hr.1 (by have := hr; unfold Room at this; omega) fun fuel => ?_
  generalize hu : State.mk (set s.scalar "fuel" (s.scalar "fuel" - 1)) s.array = u
  have ua : u.array = s.array := by rw [← hu]
  have uf : u.scalar "fuel" = s.scalar "fuel" - 1 := by rw [← hu]; simp
  have us : Store u := by rw [← hu]; exact hs.scalar (by decide)
  have ue : Extends s u := by
    refine ⟨fun _ _ => den_of_arrays ua, fun _ _ => by rw [ua], fun x hx => ?_, by omega⟩
    simp only [levelScalars, List.mem_cons, not_or] at hx
    rw [← hu]; simp [set, hx]
  have da := ue.keep _ _ ha
  have db := ue.keep _ _ hb
  have base : After u u := ⟨us, .refl u, by omega⟩
  have fin : ∀ {t}, After u t → AtMost a b d → Q 0 t := fun k e =>
    h 0 _ ⟨k.store, ue.trans k.ext, k.fuel⟩ fun _ => e
  have bad : ∀ {t}, After u t → Q 1 t := fun k =>
    h 1 _ ⟨k.store, ue.trans k.ext, k.fuel⟩ (by omega)
  have built : ∀ {t w l}, After u t → Built t w l → After u w := fun k b =>
    ⟨b.store, k.ext.trans b.ext, by rw [b.fuel]; exact k.fuel⟩
  have zero : ∀ {t}, After u t → Zeroed t := fun k i => by
    rw [k.ext.levelValue, ua]; exact hz i
  have room : ∀ {t e}, After u t → d - 1 ≤ e → e ≤ d + 1 → Room t e := fun k _ _ => by
    have f0 := k.fuel
    have f1 := k.ext.fuel
    unfold Room at hr ⊢; omega
  have next : ∀ {t x y a' b' e} {R : State → Prop}, After u t → Den t x a' → Den t y b' →
      d - 1 ≤ e → e ≤ d + 1 → (∀ w, After t w → After u w → R w) →
      (∀ w, After u w → AtMost a' b' e → Q 0 w) →
      Runs program n "level_at_most" [x, y, e] t fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → R w) :=
    fun k dx dy l1 l2 no yes => ih k.store (zero k) dx dy (room k l1 l2) fun r w j c =>
      have j' : After u w := ⟨j.store, k.ext.trans j.ext, j.fuel⟩
      ⟨fun z => yes w j' (c z), fun _ => no w j j'⟩
  have last : ∀ {t x y a' b' e}, After u t → Den t x a' → Den t y b' →
      d - 1 ≤ e → e ≤ d + 1 → (AtMost a' b' e → AtMost a b d) →
      Runs program n "level_at_most" [x, y, e] t fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) :=
    fun k dx dy l1 l2 c => next k dx dy l1 l2 (fun _ _ j => bad j) fun _ j z => fin j (c z)
  have cut : ∀ {t} {k : Nat}, After u t → Runs program n "split_level" [(k : Int), i, j, d] t
      fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun {_} {m} k =>
    sp m k.store (zero k) (k.ext.keep _ _ da) (k.ext.keep _ _ db) (room k (by omega) (by omega))
      fun r w j c => ⟨fun z => fin ⟨j.store, k.ext.trans j.ext, j.fuel⟩ (c z),
        fun _ => bad ⟨j.store, k.ext.trans j.ext, j.fuel⟩⟩
  have c22 : s.array "levelTag" i = 2 → s.array "levelTag" j = 2 →
      Runs program n "level_at_most" [u.array "levelLeft" i, u.array "levelLeft" j, d] u
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e e' => by
    obtain ⟨x, rfl, dx⟩ := da.succ_of (ua ▸ e)
    obtain ⟨y, rfl, dy⟩ := db.succ_of (ua ▸ e')
    exact last base dx dy (by omega) (by omega) fun k v => by
      have := k v; simp only [Level.eval]; omega
  have c2 : s.array "levelTag" i = 2 →
      Runs program n "level_at_most" [u.array "levelLeft" i, j, d - 1] u
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e => by
    obtain ⟨x, rfl, dx⟩ := da.succ_of (ua ▸ e)
    exact last base dx db (by omega) (by omega) fun k v => by
      have := k v; simp only [Level.eval]; omega
  have cx2 : s.array "levelTag" j = 2 →
      Runs program n "level_at_most" [i, u.array "levelLeft" j, d + 1] u
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e => by
    obtain ⟨y, rfl, dy⟩ := db.succ_of (ua ▸ e)
    exact last base da dy (by omega) (by omega) fun k v => by
      have := k v; simp only [Level.eval]; omega
  have c3 : s.array "levelTag" i = 3 →
      Runs program n "level_at_most" [u.array "levelLeft" i, j, d] u fun r w =>
        (r = 0 → 0 ≤ i → i < (program.width "levelRight").capacity →
          Runs program n "level_at_most" [w.array "levelRight" i, j, d] w
            fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w)) ∧ (¬r = 0 → Q 1 w) := fun e => by
    obtain ⟨x, y, rfl, dx, dy⟩ := da.max_of (ua ▸ e)
    refine ih us (zero base) dx db (room base (by omega) (by omega)) fun r w j c =>
      ⟨fun z _ _ => ?_, fun _ => bad j⟩
    exact last j (j.ext.keep _ _ da).right_max (j.ext.keep _ _ db) (by omega) (by omega)
      fun k v => by
        have := k v; have := c z v; simp only [Level.eval, nat_max]; omega
  have c4 : s.array "levelTag" i = 4 → Runs program n "distribute_level" [i] u fun _ w =>
      Runs program n "level_at_most" [w.scalar "result", j, d] w
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e => by
    obtain ⟨x, y, rfl, dx, dy⟩ := da.imax_of (ua ▸ e)
    refine distribute_spec us da fun w b => ?_
    obtain ⟨m, dm, qm⟩ := b.means
    exact last (built base b) dm (b.ext.keep _ _ db) (by omega) (by omega)
      fun k v => by have := k v; rw [qm.1 v] at this; exact this
  have cx4 : s.array "levelTag" j = 4 → Runs program n "distribute_level" [j] u fun _ w =>
      Runs program n "level_at_most" [i, w.scalar "result", d] w
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e => by
    obtain ⟨x, y, rfl, dx, dy⟩ := db.imax_of (ua ▸ e)
    refine distribute_spec us db fun w b => ?_
    obtain ⟨m, dm, qm⟩ := b.means
    exact last (built base b) (b.ext.keep _ _ da) dm (by omega) (by omega)
      fun k v => by have := k v; rw [qm.1 v] at this; exact this
  have name : ∀ {i a}, Den u i a → s.array "levelTag" i = 4 →
      u.array "levelTag" (u.array "levelRight" i) = 5 →
      ∃ m : Nat, u.array "levelLeft" (u.array "levelRight" i) = m := fun d e e' => by
    obtain ⟨_, _, rfl, _, dy⟩ := d.imax_of (ua ▸ e)
    obtain ⟨m, _, hm⟩ := dy.param_of e'
    exact ⟨m, hm⟩
  have c45 : s.array "levelTag" i = 4 → u.array "levelTag" (u.array "levelRight" i) = 5 →
      Runs program n "split_level" [u.array "levelLeft" (u.array "levelRight" i), i, j, d] u
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e e' => by
    obtain ⟨m, hm⟩ := name da e e'
    rw [hm]; exact cut base
  have cx45 : s.array "levelTag" j = 4 → u.array "levelTag" (u.array "levelRight" j) = 5 →
      Runs program n "split_level" [u.array "levelLeft" (u.array "levelRight" j), i, j, d] u
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w) := fun e e' => by
    obtain ⟨m, hm⟩ := name db e e'
    rw [hm]; exact cut base
  have cx3 : s.array "levelTag" j = 3 → Runs program n "open_impredicative" [j] u fun r w =>
      (r = 0 → Runs program n "split_level" [w.scalar "result", i, j, d] w
        fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w)) ∧
      (¬r = 0 → Runs program n "spread_level" [j] w fun _ w =>
        (¬w.scalar "result" = j → Runs program n "level_at_most" [i, w.scalar "result", d] w
          fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w)) ∧
        (w.scalar "result" = j → 0 ≤ j → j < (program.width "levelLeft").capacity →
          Runs program n "level_at_most" [i, w.array "levelLeft" j, d] w fun r w =>
            (r = 0 → Q 0 w) ∧ (¬r = 0 → 0 ≤ j → j < (program.width "levelRight").capacity →
              Runs program n "level_at_most" [i, w.array "levelRight" j, d] w
                fun r w => (r = 0 → Q 0 w) ∧ (¬r = 0 → Q 1 w)))) := fun e => by
    obtain ⟨x, y, rfl, dx, dy⟩ := db.max_of (ua ▸ e)
    refine open_impredicative_spec db fun r w q k => ?_
    have aw : After u w := ⟨q.store us, q.ext, by rw [q.scalars _ (by decide)]; exact base.fuel⟩
    refine ⟨fun z => ?_, fun _ => ?_⟩
    · obtain ⟨m, hm⟩ := k z
      rw [hm]; exact cut aw
    refine spread_spec aw.store (q.den db) fun x b => ?_
    have ax := built aw b
    refine ⟨fun _ => ?_, fun _ _ _ => ?_⟩
    · obtain ⟨m, dm, qm⟩ := b.means
      exact last ax (ax.ext.keep _ _ da) dm (by omega) (by omega)
        fun k v => by have := k v; rw [qm.1 v] at this; exact this
    · have whole := ax.ext.keep _ _ db
      refine next ax (ax.ext.keep _ _ da) whole.left_max (by omega) (by omega)
        (fun w bw aw _ _ => ?_) fun w aw k => fin aw fun v => by
          have := k v; simp only [Level.eval, nat_max]; omega
      exact last aw (aw.ext.keep _ _ da) (aw.ext.keep _ _ db).right_max (by omega) (by omega)
        fun k v => by have := k v; simp only [Level.eval, nat_max]; omega
  have same : 0 ≤ d → i = j → Q 0 u := fun p e => fin base fun v => by
    subst e; rw [da.unique db]; omega
  have least : 0 ≤ d → i = 1 → Q 0 u := fun p e => fin base fun v => by
    subst e; rw [da.unique (den_zero us)]; simp only [Level.eval]; omega
  have none := bad base
  repeat' first
    | exact none
    | exact same (by assumption) (by assumption)
    | exact least (by assumption) (by assumption)
    | exact c22 (by assumption) (by assumption)
    | exact c2 (by assumption)
    | exact cx2 (by assumption)
    | exact c3 (by assumption)
    | exact c45 (by assumption) (by assumption)
    | exact c4 (by assumption)
    | exact cx45 (by assumption) (by assumption)
    | exact cx4 (by assumption)
    | exact cx3 (by assumption)
    | refine And.intro ?_ ?_
    | intro _

def put (s : State) (k v : Int) : State :=
  { s with array := set s.array "levelValue" (setAt (s.array "levelValue") k v) }

theorem put_store {s k v} (h : Store s) :
    Store (put s k v) ∧ (∀ i l, Den s i l ↔ Den (put s k v) i l) := by
  refine frame_store h rfl fun a ha => set_other _ ?_
  rintro rfl
  exact absurd ha (by decide)

theorem put_ext {s k v u} (h : Store s) (hz : Zeroed s) (hu : Store u) (e : Extends (put s k v) u) :
    Extends s (put u k 0) := by
  refine ⟨fun i l d => (put_store hu).2 _ _ |>.1 (e.keep _ _ ((put_store h).2 _ _ |>.1 d)), ?_,
    e.scalars, e.fuel⟩
  intro a ha
  have := e.arrays a ha
  by_cases ea : a = "levelValue"
  · subst ea
    funext m
    simp only [put, set_same] at this ⊢
    rw [this]
    simp only [setAt]
    split
    · exact (hz m).symm
    · rfl
  · simp only [put, set_other _ ea] at this ⊢
    exact this

def pick (k : Nat) (G : Level) : Nat → Level := fun n => if n = k then G else .param n

theorem put_bound {s w G} {k : Nat} (h : Store s) (hz : Zeroed s) (d : Den s w G) :
    Bound (put s k w) (pick k G) := by
  have w0 : w ≠ 0 := by rintro rfl; exact d.tag_ne h.null
  intro n
  by_cases e : n = k
  · subst e
    simp only [put, set_same, setAt, pick, ite_true]
    exact ⟨fun z => absurd z w0, fun _ => ((put_store h).2 _ _).1 d⟩
  · have e' : (n : Int) ≠ k := by omega
    simp only [put, set_same, setAt, pick, e, e', ite_false]
    exact ⟨fun _ => trivial, fun z => absurd (hz n) z⟩

theorem pick_equiv {k G H} (h : G.Equiv H) (l : Level) :
    (l.inst (pick k G)).Equiv (l.inst (pick k H)) := by
  intro v
  rw [inst_eval, inst_eval]
  congr 1
  funext n
  simp only [pick]
  split
  · exact h v
  · rfl

theorem split_phase {n s t i j a b d w G} {k : Nat} {R : State → Prop} {S : State → Prop}
    (ih : AtMostSpec "level_at_most" [] n) (hz : Zeroed s) (hr : Room s d) (at0 : After s t)
    (ha : Den s i a) (hb : Den s j b) (dg : Den t w G)
    (yes : ∀ u, After s u → AtMost (a.inst (pick k G)) (b.inst (pick k G)) d → R u)
    (no : ∀ u, After s u → S u) :
    Runs program n "instantiate_level" [i] (put t k w) fun _ m =>
      Runs program n "instantiate_level" [j] m fun _ u =>
        Runs program n "level_at_most" [m.scalar "result", u.scalar "result", d] (put u k 0)
          fun r v => (r = 0 → R v) ∧ (¬r = 0 → S v) := by
  have zeroed : ∀ {t}, Extends s t → Zeroed t := fun e i => by rw [e.levelValue]; exact hz i
  have tz := zeroed at0.ext
  have ps := put_store (k := k) (v := w) at0.store
  have bound := put_bound (k := k) at0.store tz dg
  refine instantiate_level_spec ps.1 bound ((ps.2 _ _).1 (at0.ext.keep _ _ ha)) fun m bm => ?_
  refine instantiate_level_spec bm.store (bound.mono bm.ext)
    (bm.ext.keep _ _ ((ps.2 _ _).1 (at0.ext.keep _ _ hb))) fun u bu => ?_
  have e0 := put_ext at0.store tz bu.store (bm.ext.trans bu.ext)
  obtain ⟨x, dx, qx⟩ := bm.means
  obtain ⟨y, dy, qy⟩ := bu.means
  have su := put_store (k := k) (v := 0) bu.store
  have hf : (put u k 0).scalar "fuel" = t.scalar "fuel" := bu.fuel.trans bm.fuel
  have f0 := at0.fuel
  have f1 := at0.ext.fuel
  have f2 := (bm.ext.trans bu.ext).fuel
  refine ih su.1 (zeroed (at0.ext.trans e0)) ((su.2 _ _).1 (bu.ext.keep _ _ dx))
    ((su.2 _ _).1 dy) (by unfold Room at hr ⊢; omega) fun r v av c => ?_
  have jv : After s v := ⟨av.store, (at0.ext.trans e0).trans av.ext, av.fuel⟩
  exact ⟨fun z => yes v jv fun g => by have := c z g; rw [qx.1 g, qy.1 g] at this; exact this,
    fun _ => no v jv⟩

theorem split_level_step {n} (ih : AtMostSpec "level_at_most" [] n) (k : Nat) :
    AtMostSpec "split_level" [(k : Int)] (n + 1) := by
  intro s i j a b d Q hs hz ha hb hr h
  refine runs_succ (k := f_split_level) rfl rfl ?_
  simp [f_split_level]
  intros
  rw [hz]
  have no : ∀ u, After s u → Q 1 u := fun u k => h 1 u k (by omega)
  refine Runs.mono (split_phase (k := k)
    (R := fun t => AtMost (a.inst (pick k .zero)) (b.inst (pick k .zero)) d ∧ After s t)
    ih hz hr ⟨hs, .refl s, hr.1⟩ ha hb (den_zero hs)
    (fun _ x y => ⟨y, x⟩) no) fun _ _ g => Runs.mono g ?_
  intro _ _ g
  intros
  refine Runs.mono g fun r t1 g => ⟨fun z => ?_, g.2⟩
  obtain ⟨c0, a1⟩ := g.1 z
  refine make_built a1.store .param fun t2 b2 => ?_
  obtain ⟨m, dm, qm⟩ := b2.means
  refine successor_spec b2.store dm fun t3 b3 => ?_
  obtain ⟨g, dg, qg⟩ := b3.means
  have a3 : After s t3 := ⟨b3.store, (a1.ext.trans b2.ext).trans b3.ext, by
    rw [b3.fuel, b2.fuel]; exact a1.fuel⟩
  have qq : g.Equiv (.succ (.param k)) := fun v => (qg.1 v).trans (equiv_succ qm.1 v)
  intros
  refine Runs.mono (split_phase (k := k) (R := Q 0) ih hz hr a3 ha hb dg
    (fun u au c1 => h 0 u au fun _ => split_cases c0 fun v => ?_) no) fun _ _ g => Runs.mono g ?_
  · have := c1 v
    rw [pick_equiv qq a v, pick_equiv qq b v] at this
    exact this
  · intro _ _ g
    intros
    exact g

theorem level_specs : ∀ n, AtMostSpec "level_at_most" [] n ∧
    ∀ k : Nat, AtMostSpec "split_level" [(k : Int)] n
  | 0 => ⟨by intros _ _ _ _ _ _ _ _ _ _ _ _ _; exact runs_zero,
      by intros _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact runs_zero⟩
  | n + 1 => ⟨level_at_most_step (level_specs n).1 (level_specs n).2,
      split_level_step (level_specs n).1⟩

def Cached (s : State) : Prop := ∀ i, s.array "comparisonVerdict" i = 1 →
  ∃ a b, Den s (s.array "comparisonLeft" i) a ∧ Den s (s.array "comparisonRight" i) b ∧ a.Equiv b

theorem Cached.mono {s t} (h : Cached s) (e : Extends s t) : Cached t := by
  intro i hi
  rw [e.arrays _ (by decide)] at hi
  obtain ⟨a, b, x, y, q⟩ := h i hi
  exact ⟨a, b, by rw [e.arrays _ (by decide)]; exact e.keep _ _ x,
    by rw [e.arrays _ (by decide)]; exact e.keep _ _ y, q⟩

structure Compared (s t : State) : Prop where
  store : Store t
  cached : Cached t
  keep : ∀ i l, Den s i l → Den t i l
  arrays : ∀ a, a ∉ "comparisonLeft" :: "comparisonRight" :: "comparisonVerdict" :: levelArrays →
    t.array a = s.array a
  scalars : ∀ x, x ∉ levelScalars → t.scalar x = s.scalar x
  fuel : 0 ≤ t.scalar "fuel" ∧ t.scalar "fuel" ≤ s.scalar "fuel"

theorem compared_of_after {s t} (hc : Cached s) (k : After s t) : Compared s t := by
  refine ⟨k.store, hc.mono k.ext, k.ext.keep, fun a ha => k.ext.arrays a ?_, k.ext.scalars,
    k.fuel, k.ext.fuel⟩
  intro m
  exact ha (by simp [m])

def record (t : State) (g i j v : Int) : State where
  scalar := t.scalar
  array := set (set (set t.array "comparisonLeft" (setAt (t.array "comparisonLeft") g i))
    "comparisonRight" (setAt (t.array "comparisonRight") g j))
    "comparisonVerdict" (setAt (t.array "comparisonVerdict") g v)

theorem compared_record {s t i j v a b g} (hc : Cached s) (k : After s t) (da : Den t i a)
    (db : Den t j b) (q : v = 1 → a.Equiv b) : Compared s (record t g i j v) := by
  unfold record
  generalize hu : State.mk _ _ = u
  have us := congrArg State.scalar hu.symm
  have ua := congrArg State.array hu.symm
  simp only at us ua
  have fs := frame_store (t := u) k.store (by rw [us]) (by
    intro x hx
    rw [ua]
    simp only [levelArrays, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have ct := hc.mono k.ext
  refine ⟨fs.1, ?_, fun i l d => (fs.2 _ _).1 (k.ext.keep _ _ d), ?_, ?_, ?_⟩
  · intro x hx
    simp only [ua, set_same, ne_eq, String.reduceEq, not_false_eq_true, set_other, setAt] at hx ⊢
    by_cases e : x = g
    · simp only [e, ite_true] at hx ⊢
      exact ⟨a, b, (fs.2 _ _).1 da, (fs.2 _ _).1 db, q hx⟩
    · simp only [e, ite_false] at hx ⊢
      obtain ⟨m, l, dm, dl, e'⟩ := ct x hx
      exact ⟨m, l, (fs.2 _ _).1 dm, (fs.2 _ _).1 dl, e'⟩
  · intro x hx
    simp only [List.mem_cons, not_or] at hx
    rw [ua, set_other _ hx.2.2.1, set_other _ hx.2.1, set_other _ hx.1]
    exact k.ext.arrays x hx.2.2.2
  · intro x hx; rw [us]; exact k.ext.scalars x hx
  · rw [us]; exact ⟨k.fuel, k.ext.fuel⟩

/-- The real function `equal_levels` accepts only levels with equal values. -/
theorem equal_levels_spec {n s i j a b} {Q : Int → State → Prop} (hs : Store s) (hz : Zeroed s)
    (hc : Cached s) (ha : Den s i a) (hb : Den s j b) (f0 : 0 ≤ s.scalar "fuel")
    (f1 : s.scalar "fuel" ≤ 2 ^ 62)
    (h : ∀ r t, Compared s t → (r = 0 → a.Equiv b) → Q r t) :
    Runs program n "equal_levels" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_levels) rfl rfl ?_
    simp [f_equal_levels, binary, truth]
    generalize bits (· &&& ·) (wrap (wrap (i * 6364136223846793005) + j) / 128) 1048575 = g
    have start : After s s := ⟨hs, .refl s, f0⟩
    have room : ∀ {t}, After s t → Room t 0 := fun k => by
      have := k.fuel; have := k.ext.fuel; unfold Room; omega
    have hit : s.array "comparisonLeft" g = i → s.array "comparisonRight" g = j →
        s.array "comparisonVerdict" g = 1 → Q 0 s := fun x y z =>
      h 0 s (compared_of_after hc start) fun _ => by
        obtain ⟨m, l, dm, dl, e⟩ := hc g z
        rw [x] at dm; rw [y] at dl
        rw [ha.unique dm, hb.unique dl]; exact e
    have same : i = j → Q 0 s := fun e => h 0 s (compared_of_after hc start) fun _ => by
      subst e; rw [ha.unique hb]; exact fun _ => rfl
    have none : Q 1 s := h 1 s (compared_of_after hc start) (by omega)
    have full : Runs program n "level_at_most" [i, j, 0] s fun r t =>
        After s t ∧ (r = 0 → AtMost a b 0) :=
      (level_specs n).1 hs hz ha hb (room start) fun _ _ x y => ⟨x, y⟩
    have back : ∀ {t}, After s t → Runs program n "level_at_most" [j, i, 0] t fun r w =>
        After s w ∧ (r = 0 → AtMost b a 0) := fun {t} k =>
      (level_specs n).1 k.store (fun i => by rw [k.ext.levelValue]; exact hz i)
        (k.ext.keep _ _ hb) (k.ext.keep _ _ ha) (room k)
        fun _ _ x y => ⟨⟨x.store, k.ext.trans x.ext, x.fuel⟩, y⟩
    have no : ∀ {t}, After s t → Q 1 (record t g i j 0) := fun k => h 1 _
      (compared_record (g := g) (v := 0) hc k (k.ext.keep _ _ ha) (k.ext.keep _ _ hb) (by omega))
      (by omega)
    have run : Runs program n "level_at_most" [i, j, 0] s _ := Runs.mono full fun r t x =>
      And.intro (fun z : r = 0 => Runs.mono (back x.1) fun r w y =>
        have q : r = 0 → a.Equiv b := fun e v => by
          have := x.2 z v; have := y.2 e v; omega
        And.intro (fun e : r = 0 => h 0 _ (compared_record (g := g) (v := 1) hc y.1
          (y.1.ext.keep _ _ ha) (y.1.ext.keep _ _ hb) fun _ => q e) fun _ => q e)
          (fun _ : ¬r = 0 => no y.1)) (fun _ : ¬r = 0 => no x.1)
    refine ⟨same, fun _ _ _ => ⟨fun _ => ?_, fun x _ _ => ⟨fun y _ _ => ⟨hit x y, fun _ => none⟩,
      fun _ => ?_⟩⟩⟩
    all_goals
      refine Runs.mono run fun r t x => ⟨fun z => Runs.mono (x.1 z) fun r w y => ⟨?_, ?_⟩, ?_⟩
      · intros; exact y.1 (by assumption)
      · intros; exact y.2 (by assumption)
      · intros; exact x.2 (by assumption)

end Lanoda.Shell
