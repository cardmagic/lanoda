import Lanoda.Shell.Logic
/-! The meaning of the stored numerals. A numeral is a list of limbs. Each limb has 30 bits, and the
lowest limb comes first. -/
namespace Lanoda.Shell

/-- The number that `k` limbs of the array `a` give, from the place `b`. -/
def worth (a : Int → Int) (b : Int) : Nat → Int
  | 0 => 0
  | k + 1 => worth a b k + a (b + k) * 1073741824 ^ k

def Digits (a : Int → Int) (b : Int) (k : Nat) : Prop :=
  ∀ i : Nat, i < k → 0 ≤ a (b + i) ∧ a (b + i) < 1073741824

theorem worth_congr {a c : Int → Int} {b e : Int} : ∀ {k : Nat}, (∀ i : Nat, i < k → a (b + i) = c (e + i)) →
    worth a b k = worth c e k
  | 0, _ => rfl
  | k + 1, h => by
    rw [worth, worth, worth_congr (k := k) fun i q => h i (by omega), h k (by omega)]

theorem Digits.congr {a c : Int → Int} {b e : Int} {k : Nat} (h : Digits a b k)
    (q : ∀ i : Nat, i < k → a (b + i) = c (e + i)) : Digits c e k := fun i l => q i l ▸ h i l

theorem Digits.less {a b k m} (h : Digits a b k) (l : m ≤ k) : Digits a b m := fun i q => h i (by omega)

theorem radix_pos (k : Nat) : (0 : Int) < 1073741824 ^ k := Int.pow_pos (by decide)

theorem radix_mono {m k : Nat} (h : m ≤ k) : (1073741824 : Int) ^ m ≤ 1073741824 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have a : (0 : Int) < 1073741824 ^ m := Int.pow_pos (by decide)
  have b : (0 : Int) < 1073741824 ^ d := Int.pow_pos (by decide)
  have c := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 1073741824 ^ d by omega) (Int.le_of_lt a)
  rw [Int.pow_add]; omega

theorem worth_bounds {a b} : ∀ {k}, Digits a b k → 0 ≤ worth a b k ∧ worth a b k < 1073741824 ^ k
  | 0, _ => by simp [worth]
  | k + 1, h => by
    have ih := worth_bounds (h.less (Nat.le_succ k))
    obtain ⟨x, y⟩ := h k (by omega)
    have p := radix_pos k
    have l := Int.mul_nonneg x (Int.le_of_lt p)
    have u := Int.mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt y) (Int.le_of_lt p)
    rw [worth, Int.pow_succ]
    constructor
    · omega
    · have e : (1073741824 - 1 : Int) * 1073741824 ^ k = 1073741824 ^ k * 1073741824 - 1073741824 ^ k := by grind
      omega

theorem worth_high {a b k} (h : Digits a b (k + 1)) (n : a (b + k) ≠ 0) : 1073741824 ^ k ≤ worth a b (k + 1) := by
  have ih := worth_bounds (h.less (Nat.le_succ k))
  obtain ⟨x, _⟩ := h k (by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a (b + k) by omega) (Int.le_of_lt (radix_pos k))
  rw [worth]; omega

/-- The stored numeral `j`. -/
structure Written (s : State) (j : Int) : Prop where
  start : 0 ≤ s.array "naturalStart" j
  size : 0 ≤ s.array "naturalSize" j
  fits : s.array "naturalStart" j + s.array "naturalSize" j ≤ s.scalar "limbCount"
  digits : Digits (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j).toNat
  top : 0 < s.array "naturalSize" j →
    s.array "limbs" (s.array "naturalStart" j + (s.array "naturalSize" j - 1)) ≠ 0

/-- The value of `hash` in `hash_work` after `i` limbs. -/
def blend (a : Int → Int) (b w : Int) : Nat → Int
  | 0 => w
  | i + 1 => wrap (wrap (wrap (blend a b w i * 6364136223846793005) + a (b + i)) + 1)

/-- The place in `naturalHead` for a numeral of `w` limbs. -/
def slotOf (a : Int → Int) (b w : Int) : Int :=
  bits (· &&& ·) (bits (· ^^^ ·) (blend a b w w.toNat) (blend a b w w.toNat / 8589934592)) 65535

theorem blend_congr {a c : Int → Int} {b e w : Int} : ∀ {k : Nat}, (∀ i : Nat, i < k → a (b + i) = c (e + i)) →
    blend a b w k = blend c e w k
  | 0, _ => rfl
  | k + 1, h => by rw [blend, blend, blend_congr (k := k) fun i q => h i (by omega), h k (by omega)]

theorem slot_congr {a c : Int → Int} {b e w : Int} (h : ∀ i : Nat, i < w.toNat → a (b + i) = c (e + i)) :
    slotOf a b w = slotOf c e w := by rw [slotOf, slotOf, blend_congr h]

/-- The chain that starts at the entry `c` contains the entry `j`. The entry 0 ends each chain. -/
inductive Chained (next : Int → Int) : Int → Int → Prop
  | here {c} : c ≠ 0 → Chained next c c
  | there {c j} : c ≠ 0 → Chained next (next c) j → Chained next c j

theorem Chained.zero {next j} (h : Chained next 0 j) : False := by
  cases h with
  | here q => exact q rfl
  | there q => exact q rfl

theorem Chained.step {next c j} (h : Chained next c j) (n : j ≠ c) : Chained next (next c) j := by
  cases h with
  | here => exact absurd rfl n
  | there _ k => exact k

theorem Chained.congr {next next' : Int → Int} {m : Int} (e : ∀ j, 0 ≤ j → j < m → next' j = next j)
    (b : ∀ j, 0 ≤ j → j < m → 0 ≤ next j ∧ next j < m) {c j} (h : Chained next c j) : 0 ≤ c → c < m → Chained next' c j := by
  induction h with
  | here q => intros; exact .here q
  | there q _ ih =>
    intro x y
    refine .there q ?_
    rw [e _ x y]
    exact ih (b _ x y).1 (b _ x y).2

/-- The tables of numerals are correct. -/
structure Numerals (s : State) : Prop where
  count : 1 ≤ s.scalar "naturalCount" ∧ s.scalar "naturalCount" ≤ 16777216
  used : 0 ≤ s.scalar "limbCount" ∧ s.scalar "limbCount" ≤ 16777216
  head : ∀ j, 0 ≤ s.array "naturalHead" j ∧ s.array "naturalHead" j < s.scalar "naturalCount"
  next : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" →
    0 ≤ s.array "naturalNext" j ∧ s.array "naturalNext" j < s.scalar "naturalCount"
  entry : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" → Written s j
  linked : ∀ j, 0 < j → j < s.scalar "naturalCount" → Chained (s.array "naturalNext")
    (s.array "naturalHead" (slotOf (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j))) j
  single : ∀ i j, 0 < i → i < s.scalar "naturalCount" → 0 < j → j < s.scalar "naturalCount" →
    s.array "naturalSize" i = s.array "naturalSize" j →
    (∀ k : Nat, k < (s.array "naturalSize" i).toNat →
      s.array "limbs" (s.array "naturalStart" i + k) = s.array "limbs" (s.array "naturalStart" j + k)) → i = j

/-- An empty store is correct, so the condition `Numerals` is possible. -/
theorem numerals_empty {s : State} (z : ∀ a j, s.array a j = 0) (c : s.scalar "naturalCount" = 1)
    (l : s.scalar "limbCount" = 0) : Numerals s := by
  refine ⟨by omega, by omega, fun j => ?_, fun j _ _ => ?_, fun j _ _ => ⟨?_, ?_, ?_, fun i q => ?_, fun q => ?_⟩, fun j a b => by omega, fun i j a b => by omega⟩ <;>
    simp [z, c, l] at *

/-- The entry `j` is a stored numeral with the value `n`. -/
structure Numeral (s : State) (j n : Int) : Prop where
  real : 0 < j
  high : j < s.scalar "naturalCount"
  value : worth (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j).toNat = n

theorem Numeral.low {s j n} (h : Numeral s j n) : 0 ≤ j := Int.le_of_lt h.real

/-- Equal values have equal limbs. -/
theorem worth_digits {a c : Int → Int} {b e : Int} : ∀ {k : Nat}, Digits a b k → Digits c e k →
    worth a b k = worth c e k → ∀ i : Nat, i < k → a (b + i) = c (e + i)
  | 0, _, _, _, i, q => by omega
  | k + 1, h1, h2, v, i, q => by
    have x := worth_bounds (h1.less (Nat.le_succ k))
    have y := worth_bounds (h2.less (Nat.le_succ k))
    have p := radix_pos k
    simp only [worth] at v
    have e1 : a (b + k) = c (e + k) := by
      rcases Int.lt_trichotomy (a (b + k)) (c (e + k)) with l | l | l
      · have := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt l) (Int.le_of_lt p)
        rw [Int.add_mul] at this; omega
      · exact l
      · have := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt l) (Int.le_of_lt p)
        rw [Int.add_mul] at this; omega
    by_cases z : i = k
    · rw [z]; exact e1
    · exact worth_digits (h1.less (Nat.le_succ k)) (h2.less (Nat.le_succ k)) (by rw [e1] at v; omega) i (by omega)

/-- A numeral with more limbs is larger. -/
theorem Written.larger {s i j} (h : Written s i) (g : Written s j) (l : s.array "naturalSize" i < s.array "naturalSize" j) :
    worth (s.array "limbs") (s.array "naturalStart" i) (s.array "naturalSize" i).toNat <
      worth (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j).toNat := by
  have := h.size
  obtain ⟨k, hk⟩ : ∃ k : Nat, s.array "naturalSize" j = (k : Int) + 1 := ⟨(s.array "naturalSize" j - 1).toNat, by omega⟩
  have t := g.top (by omega)
  have dg := g.digits
  rw [hk] at t dg ⊢
  rw [show ((k : Int) + 1).toNat = k + 1 by omega] at dg ⊢
  rw [show (k : Int) + 1 - 1 = k by omega] at t
  have x := worth_bounds h.digits
  have y := worth_bounds (dg.less (Nat.le_succ k))
  have m := radix_mono (show (s.array "naturalSize" i).toNat ≤ k by omega)
  have z := (dg k (by omega)).1
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ s.array "limbs" (s.array "naturalStart" j + k) by omega)
    (Int.le_of_lt (radix_pos k))
  rw [worth]; omega

/-- One number has one stored numeral. -/
theorem Numeral.unique {s i j n} (k : Numerals s) (h : Numeral s i n) (g : Numeral s j n) : i = j := by
  have x := k.entry i h.low h.high
  have y := k.entry j g.low g.high
  have v := h.value.trans g.value.symm
  have e : s.array "naturalSize" i = s.array "naturalSize" j := by
    rcases Int.lt_trichotomy (s.array "naturalSize" i) (s.array "naturalSize" j) with l | l | l
    · have := x.larger y l; omega
    · exact l
    · have := y.larger x l; omega
  refine k.single i j h.real h.high g.real g.high e fun m q => ?_
  have d2 := y.digits
  rw [← e] at v d2
  exact worth_digits x.digits d2 v m q

/-- Each numeral in `s` stays the same in `t`. -/
structure Swells (s t : State) : Prop where
  count : s.scalar "naturalCount" ≤ t.scalar "naturalCount"
  used : s.scalar "limbCount" ≤ t.scalar "limbCount"
  start : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" → t.array "naturalStart" j = s.array "naturalStart" j
  size : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" → t.array "naturalSize" j = s.array "naturalSize" j
  limbs : ∀ j, 0 ≤ j → j < s.scalar "limbCount" → t.array "limbs" j = s.array "limbs" j

theorem Swells.refl (s) : Swells s s :=
  ⟨Int.le_refl _, Int.le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem Swells.trans {s t u} (h : Swells s t) (k : Swells t u) : Swells s u :=
  ⟨Int.le_trans h.count k.count, Int.le_trans h.used k.used,
    fun j a b => (k.start j a (Int.lt_of_lt_of_le b h.count)).trans (h.start j a b),
    fun j a b => (k.size j a (Int.lt_of_lt_of_le b h.count)).trans (h.size j a b),
    fun j a b => (k.limbs j a (Int.lt_of_lt_of_le b h.used)).trans (h.limbs j a b)⟩

theorem Written.limb {s t j} (e : Written s j) (w : Swells s t) (a : 0 ≤ j) (b : j < s.scalar "naturalCount") (i : Nat)
    (q : i < (s.array "naturalSize" j).toNat) :
    s.array "limbs" (s.array "naturalStart" j + i) = t.array "limbs" (t.array "naturalStart" j + i) := by
  have := e.start; have := e.fits
  rw [w.start j a b, w.limbs _ (by omega) (by omega)]

theorem Written.swells {s t j} (e : Written s j) (w : Swells s t) (a : 0 ≤ j) (b : j < s.scalar "naturalCount") :
    Written t j := by
  have q1 := w.start j a b
  have q2 := w.size j a b
  have := e.start; have := e.size; have := e.fits; have := w.used
  refine ⟨by omega, by omega, by omega, ?_, fun q => ?_⟩
  · rw [q2]; exact e.digits.congr (e.limb w a b)
  · rw [q1, q2, w.limbs _ (by omega) (by omega)]; exact e.top (by omega)

theorem Numeral.swells {s t j n} (h : Numeral s j n) (k : Numerals s) (w : Swells s t) : Numeral t j n := by
  refine ⟨h.real, Int.lt_of_lt_of_le h.high w.count, ?_⟩
  rw [← h.value, w.size j h.low h.high]
  exact (worth_congr ((k.entry j h.low h.high).limb w h.low h.high)).symm

/-- A state with the same stored numerals. -/
structure Unmoved (s t : State) : Prop where
  arrays : ∀ a, a ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart"] → t.array a = s.array a
  scalars : ∀ a, a ∈ ["limbCount", "naturalCount"] → t.scalar a = s.scalar a

theorem Unmoved.refl (s) : Unmoved s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Unmoved.trans {s t u} (h : Unmoved s t) (k : Unmoved t u) : Unmoved s u :=
  ⟨fun a m => (k.arrays a m).trans (h.arrays a m), fun a m => (k.scalars a m).trans (h.scalars a m)⟩
theorem Unmoved.swells {s t} (h : Unmoved s t) : Swells s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (first | rw [h.scalars _ (by decide)] | rw [h.arrays _ (by decide)]) <;>
    exact Int.le_refl _
theorem Unmoved.numerals {s t} (h : Unmoved s t) (k : Numerals s) : Numerals t := by
  have w := h.swells
  have c := h.scalars "naturalCount" (by decide)
  refine ⟨by rw [c]; exact k.count, by rw [h.scalars _ (by decide)]; exact k.used,
    by rw [c, h.arrays _ (by decide)]; exact k.head, by rw [c, h.arrays _ (by decide)]; exact k.next,
    fun j a b => (k.entry j a (c ▸ b)).swells w a (c ▸ b), ?_, ?_⟩
  · rw [c, h.arrays "naturalNext" (by decide), h.arrays "naturalHead" (by decide), h.arrays "limbs" (by decide),
      h.arrays "naturalStart" (by decide), h.arrays "naturalSize" (by decide)]
    exact k.linked
  · rw [c, h.arrays "limbs" (by decide), h.arrays "naturalStart" (by decide), h.arrays "naturalSize" (by decide)]
    exact k.single

theorem Unmoved.both {s t} (h : Unmoved s t) (k : Numerals s) : Numerals t ∧ Swells s t := ⟨h.numerals k, h.swells⟩

theorem Unmoved.of {s t : State} (a : t.array "limbs" = s.array "limbs") (b : t.array "naturalHead" = s.array "naturalHead")
    (c : t.array "naturalNext" = s.array "naturalNext") (d : t.array "naturalSize" = s.array "naturalSize")
    (e : t.array "naturalStart" = s.array "naturalStart") (f : t.scalar "limbCount" = s.scalar "limbCount")
    (g : t.scalar "naturalCount" = s.scalar "naturalCount") : Unmoved s t := by
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  · rcases m with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rcases m with rfl | rfl <;> assumption

theorem Unmoved.apart {s t : State} {as cs : List String} (a : ∀ x, x ∉ as → t.array x = s.array x)
    (b : ∀ x, x ∉ cs → t.scalar x = s.scalar x)
    (p : ∀ x ∈ ["limbs", "naturalHead", "naturalNext", "naturalSize", "naturalStart"], x ∉ as := by decide)
    (q : ∀ x ∈ ["limbCount", "naturalCount"], x ∉ cs := by decide) : Unmoved s t :=
  ⟨fun x m => a x (p x m), fun x m => b x (q x m)⟩

/-- The step does not write a table of numerals. -/
macro "kept" : tactic => `(tactic| exact Unmoved.both (Unmoved.of (by first | rfl | simp [*]) (by first | rfl | simp [*])
  (by first | rfl | simp [*]) (by first | rfl | simp [*]) (by first | rfl | simp [*]) (by first | rfl | simp [*]) (by first | rfl | simp [*])))

end Lanoda.Shell
