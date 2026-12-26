import Lanoda.Model
namespace Lanoda

abbrev Offsets := List (Option Nat × Nat)

def Level.positive (s : Nat → Bool) : Level → Bool
  | .zero => false
  | .succ _ => true
  | .param p => s p
  | .max a b => a.positive s || b.positive s
  | .imax _ b => b.positive s

def Level.normalize (s : Nat → Bool) : Level → Nat → Offsets
  | .zero, h => [(none, h)]
  | .param p, h => if s p then [(some p, h + 1), (none, h + 1)] else [(none, h)]
  | .succ a, h => a.normalize s (h + 1)
  | .max a b, h => a.normalize s h ++ b.normalize s h
  | .imax a b, h =>
    if b.positive s then a.normalize s h ++ b.normalize s h else [(none, h)]

def Level.names : Level → List Nat
  | .zero => []
  | .param p => [p]
  | .succ a => a.names
  | .max a b => a.names ++ b.names
  | .imax a b => a.names ++ b.names

def height (k : Option Nat) : Offsets → Option Nat
  | [] => none
  | (j, h) :: es =>
    if j = k then some (match height k es with | some m => Nat.max h m | none => h)
    else height k es

def sameOffsets (a b : Offsets) : Bool :=
  (a ++ b).all fun e => height e.1 a == height e.1 b

def assignments : List Nat → List (Nat → Bool)
  | [] => [fun _ => false]
  | p :: ps => (assignments ps).flatMap fun s =>
      [fun n => if n = p then false else s n, fun n => if n = p then true else s n]

def levelsEqual (a b : Level) : Bool :=
  let ps := (a.names ++ b.names).eraseDups
  a == b || (ps.length ≤ 6 && (assignments ps).all fun s =>
    sameOffsets (a.normalize s 0) (b.normalize s 0))

def weight (v : Nat → Nat) : Option Nat → Nat
  | none => 0
  | some p => v p - 1

def value (v : Nat → Nat) : Offsets → Nat
  | [] => 0
  | (k, h) :: es => Nat.max (weight v k + h) (value v es)

theorem value_append (v) : ∀ a b, value v (a ++ b) = Nat.max (value v a) (value v b)
  | [], b => by simp [value]
  | (k, h) :: a, b => by
    simp only [List.cons_append, value, value_append v a b]
    exact (Nat.max_assoc ..).symm

def Agree (v : Nat → Nat) (s : Nat → Bool) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, s p = true ↔ v p ≠ 0

theorem positive_eval {v s} : ∀ {l : Level}, Agree v s l.names →
    (l.positive s = true ↔ l.eval v ≠ 0)
  | .zero, _ => by simp [Level.positive, Level.eval]
  | .succ a, _ => by simp [Level.positive, Level.eval]
  | .param p, h => by simpa [Level.positive, Level.eval] using h p (by simp [Level.names])
  | .max a b, h => by
    have ha := positive_eval (l := a) fun p m => h p (by simp [Level.names, m])
    have hb := positive_eval (l := b) fun p m => h p (by simp [Level.names, m])
    simp only [Level.positive, Bool.or_eq_true, ha, hb, Level.eval]
    change (a.eval v ≠ 0 ∨ b.eval v ≠ 0) ↔ max (a.eval v) (b.eval v) ≠ 0
    omega
  | .imax a b, h => by
    have hb := positive_eval (l := b) fun p m => h p (by simp [Level.names, m])
    simp only [Level.positive, hb, Level.eval]
    split
    · simp [*]
    · change _ ↔ max (a.eval v) (b.eval v) ≠ 0
      omega

theorem normalize_value {v s} : ∀ {l : Level} {h}, Agree v s l.names →
    value v (l.normalize s h) = l.eval v + h
  | .zero, h, _ => by simp [Level.normalize, Level.eval, value, weight]
  | .succ a, h, g => by
    rw [Level.normalize, normalize_value (l := a) g, Level.eval]; omega
  | .param p, h, g => by
    have hp := g p (by simp [Level.names])
    simp only [Level.normalize, Level.eval]
    split
    · next hs =>
      have := hp.1 hs
      simp only [value, weight]
      change max _ (max _ 0) = _
      omega
    · next hs =>
      have : v p = 0 := Classical.byContradiction fun hv => hs (hp.2 hv)
      simp only [value, weight]
      change max _ 0 = _
      omega
  | .max a b, h, g => by
    have ha := normalize_value (l := a) (h := h) fun p m => g p (by simp [Level.names, m])
    have hb := normalize_value (l := b) (h := h) fun p m => g p (by simp [Level.names, m])
    rw [Level.normalize, value_append, ha, hb, Level.eval]
    change max _ _ = max _ _ + h
    omega
  | .imax a b, h, g => by
    have ga : Agree v s a.names := fun p m => g p (by simp [Level.names, m])
    have gb : Agree v s b.names := fun p m => g p (by simp [Level.names, m])
    have hp := positive_eval gb
    simp only [Level.normalize, Level.eval]
    split
    · next hs =>
      rw [ite_eq_right (hp.1 hs), value_append, normalize_value ga, normalize_value gb]
      change max _ _ = max _ _ + h
      omega
    · next hs =>
      have : b.eval v = 0 := Classical.byContradiction fun hv => hs (hp.2 hv)
      simp [this, value, weight]

theorem height_mem {k m} : ∀ {es : Offsets}, height k es = some m → (k, m) ∈ es
  | [], h => by simp [height] at h
  | (j, n) :: es, h => by
    simp only [height] at h
    split at h
    · next hj =>
      subst hj
      cases hh : height j es with
      | none => rw [hh] at h; cases h; exact List.mem_cons_self
      | some x =>
        rw [hh] at h
        have ih := height_mem hh
        simp only [Option.some.injEq] at h
        change max n x = m at h
        rcases Nat.le_total n x with hx | hx
        · rw [Nat.max_eq_right hx] at h; subst h; exact List.mem_cons_of_mem _ ih
        · rw [Nat.max_eq_left hx] at h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (height_mem h)

theorem height_ge {k n} : ∀ {es : Offsets}, (k, n) ∈ es → ∃ m, height k es = some m ∧ n ≤ m
  | (j, x) :: es, h => by
    simp only [height]
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp only [ite_true]
      cases height k es with
      | none => exact ⟨n, rfl, Nat.le_refl _⟩
      | some y => exact ⟨_, rfl, Nat.le_max_left ..⟩
    · obtain ⟨m, hm, hn⟩ := height_ge h
      split
      · rw [hm]; exact ⟨_, rfl, Nat.le_trans hn (Nat.le_max_right ..)⟩
      · exact ⟨m, hm, hn⟩

theorem value_ge {v k n} : ∀ {es : Offsets}, (k, n) ∈ es → weight v k + n ≤ value v es
  | (j, x) :: es, h => by
    simp only [value]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact Nat.le_max_left ..
    · exact Nat.le_trans (value_ge h) (Nat.le_max_right ..)

theorem value_le {v m} : ∀ {es : Offsets}, (∀ k n, (k, n) ∈ es → weight v k + n ≤ m) →
    value v es ≤ m
  | [], _ => Nat.zero_le _
  | (_, _) :: _, h => Nat.max_le.2 ⟨h _ _ List.mem_cons_self,
      value_le fun k n hk => h k n (List.mem_cons_of_mem _ hk)⟩

theorem value_mono {v a b} (h : ∀ e ∈ a, height e.1 a = height e.1 b) :
    value v a ≤ value v b :=
  value_le fun k n hk => by
    obtain ⟨m, hm, hn⟩ := height_ge hk
    have : weight v k + m ≤ value v b := value_ge (height_mem ((h _ hk).symm.trans hm))
    omega

theorem sameOffsets_value {v a b} (h : sameOffsets a b = true) : value v a = value v b := by
  simp only [sameOffsets, List.all_append, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact Nat.le_antisymm (value_mono h.1) (value_mono fun e he => (h.2 e he).symm)

theorem assignments_complete (v : Nat → Nat) : ∀ ps, ∃ s ∈ assignments ps, Agree v s ps
  | [] => ⟨_, List.mem_cons_self, fun _ h => by cases h⟩
  | p :: ps => by
    obtain ⟨s, hs, ha⟩ := assignments_complete v ps
    by_cases hv : v p = 0
    · refine ⟨fun n => if n = p then false else s n,
        List.mem_flatMap.2 ⟨s, hs, by simp⟩, fun q hq => ?_⟩
      by_cases h : q = p
      · subst h; simp [hv]
      · simpa [h] using ha q ((List.mem_cons.1 hq).resolve_left h)
    · refine ⟨fun n => if n = p then true else s n,
        List.mem_flatMap.2 ⟨s, hs, by simp⟩, fun q hq => ?_⟩
      by_cases h : q = p
      · subst h; simp [hv]
      · simpa [h] using ha q ((List.mem_cons.1 hq).resolve_left h)

theorem levelsEqual_sound (a b : Level) (h : levelsEqual a b = true) : a.Equiv b := by
  intro v
  simp only [levelsEqual, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with rfl | ⟨_, h⟩
  · rfl
  obtain ⟨s, hs, hv⟩ := assignments_complete v (a.names ++ b.names).eraseDups
  have hm : ∀ p, p ∈ a.names ∨ p ∈ b.names → (s p = true ↔ v p ≠ 0) := fun p hp =>
    hv p (List.mem_eraseDups.2 (List.mem_append.2 hp))
  have := sameOffsets_value (v := v) (h s hs)
  rwa [normalize_value fun p hp => hm p (.inl hp),
    normalize_value fun p hp => hm p (.inr hp)] at this

def lanodaLevels : LevelTest := ⟨levelsEqual, levelsEqual_sound⟩

end Lanoda
