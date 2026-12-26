import Lanoda.Shell.Numerals
/-! The division of the stored numerals. -/
namespace Lanoda.Shell
open Kernel

theorem worth_cons (a : Int → Int) (b : Int) (m : Nat) : worth a b (m + 1) = a b + 1073741824 * worth a (b + 1) m := by
  rw [Nat.add_comm, worth_split]; simp [worth]; grind

/-- One step of a division from the highest limb to the lowest limb. -/
theorem down_step {x W P l r r' q t Q : Int} (h : x = W + l * P + P * 1073741824 * (r + t * Q))
    (e : r * 1073741824 + l = t * q + r') : x = W + P * (r' + t * (q + 1073741824 * Q)) := by
  have : P * (r * 1073741824 + l) = P * (t * q + r') := by rw [e]
  grind

theorem quotient_unique {x y q r : Int} (h : x = r + y * q) (r0 : 0 ≤ r) (r1 : r < y) : q = x / y ∧ r = x % y := by
  subst h
  have y0 : y ≠ 0 := by omega
  rw [Int.add_mul_ediv_left _ _ y0, Int.add_mul_emod_self_left, Int.ediv_eq_zero_of_lt r0 r1, Int.emod_eq_of_lt r0 r1]
  omega

/-- The guess is too large, so the next smaller guess is still not too small. -/
theorem guess_high {g v1 v2 vl rest top u2 ul P U V : Int} (g0 : 0 ≤ g) (P0 : 0 < P)
    (hV : V = v1 * (P * 1073741824) + v2 * P + vl) (hU : U = top * (P * 1073741824) + u2 * P + ul)
    (ht : g * v1 + rest = top) (vl0 : 0 ≤ vl) (ul1 : ul < P) (big : U < 1073741824 * V) (V0 : 0 < V)
    (c : 1073741823 < g ∨ rest * 1073741824 + u2 < g * v2) : U < g * V := by
  rcases c with c | c
  · have := Int.mul_le_mul_of_nonneg_right (show (1073741824 : Int) ≤ g by omega) (Int.le_of_lt V0)
    omega
  · have a := Int.mul_le_mul_of_nonneg_right (show rest * 1073741824 + u2 + 1 ≤ g * v2 by omega) (Int.le_of_lt P0)
    have b := Int.mul_nonneg g0 vl0
    have e : g * V = g * v1 * (P * 1073741824) + g * v2 * P + g * vl := by rw [hV]; grind
    have f : U = g * v1 * (P * 1073741824) + (rest * 1073741824 + u2 + 1) * P + (ul - P) := by rw [hU, ← ht]; grind
    omega

theorem guess_first {g v1 v2 vl rest top u2 ul P U V : Int} (g0 : 0 ≤ g) (P0 : 0 < P)
    (hV : V = v1 * (P * 1073741824) + v2 * P + vl) (hU : U = top * (P * 1073741824) + u2 * P + ul)
    (ht : v1 * g + rest = top) (r1 : rest < v1) (vl0 : 0 ≤ vl) (v20 : 0 ≤ v2) (ul1 : ul < P) (u21 : u2 < 1073741824) :
    U < g * V + V := by
  have a := Int.mul_le_mul_of_nonneg_right (show u2 + 1 ≤ 1073741824 by omega) (Int.le_of_lt P0)
  have b := Int.mul_le_mul_of_nonneg_right (show top + 1 ≤ v1 * g + v1 by omega) (show 0 ≤ P * 1073741824 by omega)
  have c := Int.mul_nonneg (show 0 ≤ g + 1 by omega) (show 0 ≤ v2 * P + vl by have := Int.mul_nonneg v20 (Int.le_of_lt P0); omega)
  have e : g * V + V = (v1 * g + v1) * (P * 1073741824) + (g + 1) * (v2 * P + vl) := by rw [hV]; grind
  have f : U = (top + 1) * (P * 1073741824) + ((u2 + 1) * P - 1073741824 * P) + (ul - P) := by rw [hU]; grind
  omega

/-- The final guess is at most one too large, and it is one limb. -/
theorem guess_low {g v1 v2 vl rest top u2 ul P U V : Int} (g0 : 0 ≤ g) (P0 : 0 < P)
    (hV : V = v1 * (P * 1073741824) + v2 * P + vl) (hU : U = top * (P * 1073741824) + u2 * P + ul)
    (ht : g * v1 + rest = top) (vl0 : 0 ≤ vl) (vl1 : vl < P) (v20 : 0 ≤ v2) (v21 : v2 < 1073741824) (v10 : 1 ≤ v1)
    (ul0 : 0 ≤ ul) (u20 : 0 ≤ u2) (big : U < 1073741824 * V)
    (c : 1073741823 < rest ∨ (g ≤ 1073741823 ∧ g * v2 ≤ rest * 1073741824 + u2)) :
    g ≤ 1073741823 ∧ g * V < U + V := by
  have PB : 0 < P * 1073741824 := by omega
  have low : v2 * P + vl < P * 1073741824 := by
    have := Int.mul_le_mul_of_nonneg_right (show v2 + 1 ≤ 1073741824 by omega) (Int.le_of_lt P0)
    rw [Int.add_mul] at this; omega
  have v2P := Int.mul_nonneg v20 (Int.le_of_lt P0)
  have u2P := Int.mul_nonneg u20 (Int.le_of_lt P0)
  have one := Int.mul_le_mul_of_nonneg_right v10 (Int.le_of_lt PB)
  rcases c with c | ⟨c1, c2⟩
  · have tb : top < (v1 + 1) * 1073741824 := by
      refine Int.lt_of_mul_lt_mul_right (a := P * 1073741824) ?_ (Int.le_of_lt PB)
      have : (v1 + 1) * 1073741824 * (P * 1073741824) = 1073741824 * (v1 * (P * 1073741824) + P * 1073741824) := by grind
      omega
    have g1 : g < 1073741824 := by
      refine Int.lt_of_mul_lt_mul_right (a := v1) ?_ (by omega)
      rw [Int.add_mul] at tb
      omega
    refine ⟨by omega, ?_⟩
    have a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt low) g0
    have b := Int.mul_le_mul_of_nonneg_right (show g - rest ≤ 0 by omega) (Int.le_of_lt PB)
    have e : g * V = g * v1 * (P * 1073741824) + g * (v2 * P + vl) := by rw [hV]; grind
    have f : top * (P * 1073741824) = g * v1 * (P * 1073741824) + rest * (P * 1073741824) := by rw [← ht]; grind
    rw [Int.sub_mul] at b
    omega
  · refine ⟨c1, ?_⟩
    have a := Int.mul_le_mul_of_nonneg_right c2 (Int.le_of_lt P0)
    have b := Int.mul_le_mul c1 (Int.le_of_lt vl1) vl0 (by decide)
    have e : g * V = g * v1 * (P * 1073741824) + g * v2 * P + g * vl := by rw [hV]; grind
    have f : U = g * v1 * (P * 1073741824) + (rest * 1073741824 + u2) * P + ul := by rw [hU, ← ht]; grind
    omega

theorem low_part (x : Int) {s : Nat} (h : s < 30) : bits (· &&& ·) x (2 ^ s - 1) = x % 2 ^ s := by
  have a : ∀ s : Fin 30, BitVec.ofInt 64 ((2 : Int) ^ s.val - 1) = BitVec.ofNat 64 (2 ^ s.val - 1) := by decide
  have b : 2 ^ s ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have c : ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) := by simp
  have dv : (2 ^ s : Nat) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  replace a : BitVec.ofInt 64 ((2 : Int) ^ s - 1) = BitVec.ofNat 64 (2 ^ s - 1) := a ⟨s, h⟩
  have e : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 (2 ^ s - 1)).toNat = (x % 2 ^ s).toNat := by
    rw [a, BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, c]
    have q : (x % ((2 ^ 64 : Nat) : Int)) % ((2 ^ s : Nat) : Int) = x % ((2 ^ s : Nat) : Int) := Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 dv)
    rw [← q]
    have := Int.emod_nonneg x (show ((2 ^ 64 : Nat) : Int) ≠ 0 by decide)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le this
    rw [hy, Int.toNat_natCast, ← Int.natCast_emod, Int.toNat_natCast]
  have l := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ s by omega)
  have l0 := Int.emod_nonneg x (show (2 : Int) ^ s ≠ 0 by omega)
  simp only [bits]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e]
  omega

def divisionNames : List String := ["work", "dividend", "divisor", "quotient"]
def divisionCounts : List String := ["result", "workSize", "quotientSize", "fuel"]

theorem Outside.unmoved {s u : State} (o : Outside divisionNames divisionCounts s u) : Unmoved s u :=
  ⟨fun a m => o.arrays a fun h => by revert a; decide, fun a m => o.scalars a fun h => by revert a; decide⟩

/-- The work limbs hold the remainder, and `quotient` holds the quotient. -/
structure Divided (s u : State) (x y : Int) : Prop where
  outside : Outside divisionNames divisionCounts s u
  low : 0 ≤ u.scalar "fuel"
  high : u.scalar "fuel" ≤ s.scalar "fuel"
  length : 0 ≤ u.scalar "quotientSize" ∧ u.scalar "quotientSize" ≤ 16777217
  quotient : Digits (u.array "quotient") 0 (u.scalar "quotientSize").toNat
  value : worth (u.array "quotient") 0 (u.scalar "quotientSize").toNat = x / y
  size : 0 ≤ u.scalar "workSize" ∧ u.scalar "workSize" ≤ 16777216
  rest : Digits (u.array "work") 0 (u.scalar "workSize").toNat
  remains : worth (u.array "work") 0 (u.scalar "workSize").toNat = x % y

theorem load_work_spec {n s j x} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x)
    (h : ∀ u : State, (∀ a, a ≠ "work" → u.array a = s.array a) → (∀ a, a ≠ "workSize" → u.scalar a = s.scalar a) →
      u.scalar "workSize" = s.array "naturalSize" j → Digits (u.array "work") 0 (s.array "naturalSize" j).toNat →
      worth (u.array "work") 0 (s.array "naturalSize" j).toNat = x → Q 0 u) :
    Runs program n "load_work" [j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have := ej.start; have := ej.size; have := ej.fits; have := k.used
    refine runs_succ (k := f_load_work) rfl rfl ?_
    simp [f_load_work]
    intro _ _
    refine wp_loop (fun f u => f "natural" = j ∧ (∀ a, a ≠ "work" → u.array a = s.array a) ∧ (∀ a, a ≠ "workSize" → u.scalar a = s.scalar a) ∧
      u.scalar "workSize" = s.array "naturalSize" j ∧ ∃ i : Nat, f "index" = i ∧ (i : Int) ≤ s.array "naturalSize" j ∧
        ∀ o : Nat, o < i → u.array "work" o = row s j o) ?_ ?_
    · exact ⟨by simp, fun _ _ => rfl, fun a m => by simp [m], by simp, 0, by simp, ej.size, fun o q => by omega⟩
    rintro m f u _ ⟨f1, a1, a2, a3, i, f2, f3, f4⟩
    simp [binary, truth, f1, a3, f2]
    have dg := ej.row_digits (s.array "naturalSize" j).toNat
    refine ⟨fun le => ?_, fun lt => ?_⟩
    · have q : ∀ o : Nat, o < (s.array "naturalSize" j).toNat → row s j (0 + o) = u.array "work" (0 + o) := fun o z => by
        rw [Int.zero_add, f4 o (by omega)]
      refine h u a1 a2 a3 (dg.congr q) ?_
      rw [← worth_congr q, hj.row k (by omega)]
    · have e1 := a1 "naturalStart" (by decide)
      rw [e1, wrap_small (by omega) (by omega), wrap_small (by omega) (by omega)]
      intros
      refine ⟨fun a z => by simp [z, a1 a z], a2, i + 1, by simp, by omega, fun o z => ?_⟩
      by_cases w : o = i
      · subst w; simp only [setAt, ite_true, row]; rw [ite_eq_left lt, a1 _ (by decide)]
      · simp [setAt, show (o : Int) ≠ i by omega, f4 o (by omega)]

theorem setAt_above {a : Int → Int} {p v : Int} {b : Int} {m : Nat} (h : p < b) : worth (setAt a p v) b m = worth a b m :=
  worth_congr fun i _ => by simp [setAt, show b + (i : Int) ≠ p by omega]

theorem Digits.cons {a : Int → Int} {i : Nat} {v : Int} {m : Nat} (h : Digits a (i + 1 : Nat) m) (v0 : 0 ≤ v) (v1 : v < 1073741824) :
    Digits (setAt a i v) i (m + 1) := by
  intro o q
  by_cases z : o = 0
  · subst z; simp [setAt, v0, v1]
  · have := h (o - 1) (by omega)
    rw [show ((i + 1 : Nat) : Int) + ((o - 1 : Nat) : Int) = (i : Int) + o by omega] at this
    simpa [setAt, show (i : Int) + o ≠ i by omega, z] using this

theorem worth_setAt {a : Int → Int} {i : Nat} {v : Int} {m : Nat} :
    worth (setAt a i v) i (m + 1) = v + 1073741824 * worth a (i + 1 : Nat) m := by
  rw [worth_cons, show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega, setAt_above (by omega)]; simp [setAt]

/-- The bounds of one step of a division by one limb. -/
theorem limb_step {r l t : Int} (r0 : 0 ≤ r) (r1 : r < t) (l0 : 0 ≤ l) (l1 : l < 1073741824) (t1 : t ≤ 1073741824) :
    0 ≤ (r * 1073741824 + l) / t ∧ (r * 1073741824 + l) / t < 1073741824 ∧ 0 ≤ (r * 1073741824 + l) % t ∧
      (r * 1073741824 + l) % t < t ∧ r * 1073741824 + l = t * ((r * 1073741824 + l) / t) + (r * 1073741824 + l) % t := by
  have t0 : 0 < t := by omega
  refine ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_lt_of_lt_mul t0 ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ t0,
    (Int.mul_ediv_add_emod _ _).symm⟩
  rw [Int.mul_comm]
  have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ t by omega) (show (0 : Int) ≤ 1073741824 by decide)
  omega

theorem divide_small_spec {n s j x t} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x)
    (fl : 0 ≤ s.scalar "fuel") (t0 : 0 < t) (t1 : t < 1073741824) (h : ∀ u, Divided s u x t → Q 0 u) :
    Runs program n "divide_small" [j, t] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have := ej.start; have := ej.size; have := ej.fits; have := k.used
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le ej.size
    refine runs_succ (k := f_divide_small) rfl rfl ?_
    simp [f_divide_small]
    intro _ _
    refine wp_loop (fun f u => f "left" = j ∧ f "digit" = t ∧ f "size" = z ∧ u.scalar = s.scalar ∧
      (∀ a, a ≠ "quotient" → u.array a = s.array a) ∧ 0 ≤ f "rest" ∧ f "rest" < t ∧
      ∃ i o : Nat, f "index" = i ∧ i + o = z ∧ Digits (u.array "quotient") i o ∧
        x = worth (row s j) 0 i + 1073741824 ^ i * (f "rest" + t * worth (u.array "quotient") i o)) ?_ ?_
    · refine ⟨by simp, by simp, by simp [hz], rfl, fun _ _ => rfl, by simp, by simpa using t0, z, 0, by simp [hz], by omega,
        fun i q => by omega, ?_⟩
      simp [worth, hj.row k (show _ ≤ (z : Int) by omega)]
    rintro m f u _ ⟨f1, f2, f3, a1, a2, r0, r1, i, o, f4, f5, dg, f6⟩
    simp [binary, truth, f1, f2, f3, f4]
    refine ⟨fun le _ _ _ => ?_, fun lt => ?_⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : o = z := by omega
      simp only [worth, Int.pow_zero, Int.one_mul, Int.zero_add, Int.natCast_zero] at f6 dg
      obtain ⟨q1, q2⟩ := quotient_unique f6 r0 r1
      refine h _ ⟨⟨fun a m => ?_, fun a m => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only
        rw [set_other _ (by rintro rfl; exact m (by decide))]; exact a2 a (by rintro rfl; exact m (by decide))
      · simp only
        rw [set_other _ (by rintro rfl; exact m (by decide)), set_other _ (by rintro rfl; exact m (by decide)), a1]
      · simpa [a1] using fl
      · simp [a1]
      · simp; omega
      · simpa using dg
      · simpa using q1
      · simp
      · intro c q; simp at q; subst q; simp [setAt]; omega
      · simpa [worth, setAt] using q2
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      have w0 : wrap (((p + 1 : Nat) : Int) - 1) = p := by rw [wrap_small (by omega) (by omega)]; omega
      have e1 := a2 "naturalStart" (by decide)
      have e2 := a2 "limbs" (by decide)
      have b1 := ej.row_digits z p (by omega)
      have r3 : row s j p = u.array "limbs" (u.array "naturalStart" j + p) := by
        simp only [row]; rw [ite_eq_left (by omega), e1, e2]
      simp only [Int.zero_add] at b1
      obtain ⟨s1, s2, s3, s4, s5⟩ := limb_step r0 r1 b1.1 b1.2 (Int.le_of_lt t1)
      rw [w0, wrap_small (n := u.array "naturalStart" j + p) (by rw [e1]; omega) (by rw [e1]; omega), ← r3,
        wrap_small (n := f "rest" * 1073741824) (by omega) (by omega), wrap_small (n := f "rest" * 1073741824 + row s j p) (by omega) (by omega),
        Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega),
        wrap_small (n := (f "rest" * 1073741824 + row s j p) / t) (by omega) (by omega),
        wrap_small (n := (f "rest" * 1073741824 + row s j p) % t) (by omega) (by omega)]
      intros
      refine ⟨a1, fun a z => by simp [z, a2 a z], s3, s4, p, rfl, o + 1, by omega, dg.cons s1 s2, ?_⟩
      rw [worth_setAt]
      refine down_step (l := row s j p) (r := f "rest") ?_ s5
      rw [f6, worth, Int.zero_add, Int.pow_succ]

theorem Digits.set {a : Int → Int} {p v : Int} {i : Nat} (h : Digits a p i) (v0 : 0 ≤ v) (v1 : v < 1073741824) :
    Digits (setAt a (p + i) v) p (i + 1) := by
  intro o q
  by_cases z : o = i
  · subst z; simp [setAt, v0, v1]
  · have := h o (by omega)
    simpa [setAt, show p + (o : Int) ≠ p + i by omega, show (o : Int) ≠ i by omega] using this

theorem worth_set {a : Int → Int} {p v : Int} {i : Nat} : worth (setAt a (p + i) v) p (i + 1) = worth a p i + v * 1073741824 ^ i := by
  rw [worth, worth_congr (c := a) (e := p) fun o q => by simp [setAt, show (o : Int) ≠ i by omega]]
  simp [setAt]

theorem subtract_step {W U G c b u l w y P t g : Int} (h : W = U - G + (c + b) * P) (e1 : c + g = l + 1073741824 * y)
    (e2 : t = u - l - b + w * 1073741824) : W + t * P = U + u * P - (G + g * P) + (y + w) * (P * 1073741824) := by
  have : g = l + 1073741824 * y - c := by omega
  subst this; subst e2; grind

theorem mask_borrow {b : Int} (l : -1073741824 ≤ b) (h : b < 1073741824) :
    b % 1073741824 = b + (if b < 0 then 1 else 0) * 1073741824 := by split <;> omega

theorem add_step {W Y V c u v l y P : Int} (h : W + c * P = Y + V) (e : l + 1073741824 * y = c + (u + v)) :
    W + l * P + y * (P * 1073741824) = Y + u * P + (V + v * P) := by
  have : l = c + (u + v) - 1073741824 * y := by omega
  subst this; grind

/-- The last limb after the addition has the correct value, and the carry out of it is one. -/
theorem add_top {X Y W T V P c u l y R : Int} (hR : R = P * 1073741824) (P0 : 0 < P) (h : X + c * P = Y + V) (e : l + 1073741824 * y = u + c) (hW : W = X + l * P)
    (hY : Y + u * P = T - V + R) (T0 : 0 ≤ T) (W1 : W < R) (c1 : c ≤ 1) (u1 : u < 1073741824) (c0 : 0 ≤ c) (u0 : 0 ≤ u)
    (l0 : 0 ≤ l) (l1 : l < 1073741824) : W = T := by
  have z : y = 0 ∨ y = 1 := by omega
  have q : W + y * R = T + R := by
    have : l = u + c - 1073741824 * y := by omega
    subst this; subst hW; subst hR; grind
  rcases z with rfl | rfl
  · omega
  · omega

/-- The state in `divide_step`: only the limbs of the dividend from `p` to `p + m` can change. -/
structure Within (s u : State) (p : Int) (m : Nat) : Prop where
  scalar : u.scalar = s.scalar
  arrays : ∀ a, a ≠ "dividend" → u.array a = s.array a
  other : ∀ a, (a < p ∨ p + m < a) → u.array "dividend" a = s.array "dividend" a

theorem Within.store {s u : State} {p : Int} {m : Nat} (h : Within s u p m) {i : Int} (v : Int) (i0 : 0 ≤ i) (i1 : i ≤ m) :
    Within s { u with array := set u.array "dividend" (setAt (u.array "dividend") (p + i) v) } p m :=
  ⟨h.scalar, fun a q => by rw [← h.arrays a q]; simp [q], fun a q => by
    rw [← h.other a q]; simp [setAt, show a ≠ p + i by omega]⟩

/-- What one step of the long division does. `n` is the number of limbs of the divisor. -/
structure Stepped (s u : State) (p : Nat) (n : Nat) (V : Int) : Prop where
  scalar : u.scalar = s.scalar
  arrays : ∀ a, a ≠ "dividend" → a ≠ "quotient" → u.array a = s.array a
  other : ∀ a, (a < (p : Int) ∨ (p : Int) + n < a) → u.array "dividend" a = s.array "dividend" a
  digits : Digits (u.array "dividend") p (n + 1)
  quotient : ∃ q, u.array "quotient" = setAt (s.array "quotient") p q ∧ 0 ≤ q ∧ q < 1073741824 ∧
    worth (s.array "dividend") p (n + 1) = worth (u.array "dividend") p (n + 1) + V * q
  less : worth (u.array "dividend") p (n + 1) < V

set_option maxHeartbeats 2000000 in
theorem divide_step_spec {n s} {p c : Nat} {V : Int} {Q : Int → State → Prop} (cap : p + c < 16777216)
    (dv : Digits (s.array "divisor") 0 (c + 2)) (hV : worth (s.array "divisor") 0 (c + 2) = V)
    (Vl : 1073741824 ^ (c + 1) ≤ V) (dd : Digits (s.array "dividend") p (c + 3))
    (big : worth (s.array "dividend") p (c + 3) < 1073741824 * V)
    (h : ∀ u, Stepped s u p (c + 2) V → Q 0 u) :
    Runs program n "divide_step" [p, ((c + 2 : Nat) : Int)] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_divide_step) rfl rfl ?_
    have P0 := radix_pos c
    have b0 := worth_bounds (dv.less (show c ≤ c + 2 by omega))
    have b1 : 0 ≤ s.array "divisor" c ∧ s.array "divisor" c < 1073741824 := by simpa using dv c (by omega)
    have b2 : 0 ≤ s.array "divisor" ((c : Int) + 1) ∧ s.array "divisor" ((c : Int) + 1) < 1073741824 := by simpa using dv (c + 1) (by omega)
    have a0 := worth_bounds (dd.less (show c ≤ c + 3 by omega))
    have a1 : 0 ≤ s.array "dividend" (p + c) ∧ s.array "dividend" (p + c) < 1073741824 := dd c (by omega)
    have a2 : 0 ≤ s.array "dividend" (p + ((c : Int) + 1)) ∧ s.array "dividend" (p + ((c : Int) + 1)) < 1073741824 := by simpa using dd (c + 1) (by omega)
    have a3 : 0 ≤ s.array "dividend" (p + ((c : Int) + 2)) ∧ s.array "dividend" (p + ((c : Int) + 2)) < 1073741824 := by simpa using dd (c + 2) (by omega)
    have Ub := worth_bounds dd
    have Vb := worth_bounds dv
    rw [hV] at Vb
    obtain ⟨U, hU⟩ : ∃ U, worth (s.array "dividend") p (c + 3) = U := ⟨_, rfl⟩
    rw [hU] at Ub big
    have eV : V = s.array "divisor" ((c : Int) + 1) * (1073741824 ^ c * 1073741824) + s.array "divisor" c * 1073741824 ^ c +
        worth (s.array "divisor") 0 c := by
      rw [← hV, worth, worth, Int.pow_succ]; simp; omega
    have eU : U = (s.array "dividend" (p + ((c : Int) + 2)) * 1073741824 + s.array "dividend" (p + ((c : Int) + 1))) * (1073741824 ^ c * 1073741824) +
        s.array "dividend" (p + c) * 1073741824 ^ c + worth (s.array "dividend") p c := by
      rw [← hU, worth, worth, worth, Int.pow_succ, Int.pow_succ]; simp; grind
    have v1 : 1 ≤ s.array "divisor" ((c : Int) + 1) := by
      by_cases z : s.array "divisor" ((c : Int) + 1) = 0
      · have := (worth_bounds (dv.less (show c + 1 ≤ c + 2 by omega))).2
        rw [← hV, worth] at Vl; simp [z] at Vl; omega
      · omega
    have w1 : wrap ((p : Int) + ((c : Int) + 2)) = p + ((c : Int) + 2) := wrap_small (by omega) (by omega)
    have w2 : wrap ((p : Int) + ((c : Int) + 2) - 1) = p + ((c : Int) + 1) := by rw [wrap_small (by omega) (by omega)]; omega
    have w3 : wrap ((p : Int) + ((c : Int) + 2) - 2) = p + c := by rw [wrap_small (by omega) (by omega)]; omega
    have w4 : wrap ((c : Int) + 2 - 1) = (c : Int) + 1 := by rw [wrap_small (by omega) (by omega)]; omega
    have w5 : wrap (c : Int) = c := wrap_small (by omega) (by omega)
    have finish : ∀ (x : State) (g : Int), 0 ≤ g → g < 1073741824 →
        Within s x p (c + 2) → Digits (x.array "dividend") p (c + 3) → U = worth (x.array "dividend") p (c + 3) + V * g →
        worth (x.array "dividend") p (c + 3) < V →
        Q 0 { x with array := set x.array "quotient" (setAt (x.array "quotient") p g) } := by
      intro x g g0 g1 wi dx e l
      refine h _ ⟨wi.scalar, fun a m1 m2 => by simp [m2, wi.arrays a m1], fun a m => by simpa using wi.other a (by omega), by simpa using dx,
        ⟨g, by simp [wi.arrays "quotient" (by decide)], g0, g1, by rw [hU]; simpa using e⟩, by simpa using l⟩
    simp only [f_divide_step, wp_seq, wp_setLoc]
    simp [binary, w1, w2, w4]
    have t0 := Int.mul_nonneg (show 0 ≤ s.array "dividend" (p + ((c : Int) + 2)) * 1073741824 + s.array "dividend" (p + ((c : Int) + 1)) by omega) (show (0 : Int) ≤ 1 by decide)
    rw [wrap_small (n := s.array "dividend" (p + ((c : Int) + 2)) * 1073741824) (by omega) (by omega),
      wrap_small (n := s.array "dividend" (p + ((c : Int) + 2)) * 1073741824 + s.array "dividend" (p + ((c : Int) + 1))) (by omega) (by omega),
      Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
    obtain ⟨top, ht⟩ : ∃ t, s.array "dividend" (p + ((c : Int) + 2)) * 1073741824 + s.array "dividend" (p + ((c : Int) + 1)) = t := ⟨_, rfl⟩
    rw [ht] at eU ⊢
    obtain ⟨vh, hvh⟩ : ∃ t, s.array "divisor" ((c : Int) + 1) = t := ⟨_, rfl⟩
    rw [hvh] at b2 eV v1 ⊢
    have q0 := Int.ediv_nonneg (show 0 ≤ top by omega) (show 0 ≤ vh by omega)
    have q1 := Int.ediv_le_self vh (show 0 ≤ top by omega)
    have q2 := Int.emod_nonneg top (show vh ≠ 0 by omega)
    have q3 := Int.emod_lt_of_pos top (show 0 < vh by omega)
    have q4 := Int.mul_ediv_add_emod top vh
    rw [wrap_small (n := top / vh) (by omega) (by omega), wrap_small (n := top % vh) (by omega) (by omega)]
    intros
    refine (wp_loop (Q := fun r f u => r = .next ∧ u = s ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "borrow" = 0 ∧ f "carry" = 0 ∧
        0 ≤ f "guess" ∧ f "guess" ≤ 1073741823 ∧ U < f "guess" * V + V ∧ f "guess" * V < U + V)
      (fun f u => u = s ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "borrow" = 0 ∧ f "carry" = 0 ∧
        0 ≤ f "guess" ∧ f "guess" ≤ top ∧ 0 ≤ f "rest" ∧ f "rest" < 2147483648 ∧ f "guess" * vh + f "rest" = top ∧ U < f "guess" * V + V) ?_ ?_).mono ?_
    · refine ⟨rfl, by simp, by simp, by simp, by simp, by simpa using q0, by simpa using q1, by simpa using q2, by simp; omega, by simp; grind, ?_⟩
      simp
      exact guess_first q0 P0 eV eU q4 q3 b0.1 b1.1 a0.2 a1.2
    · rintro m f u _ ⟨rfl, f1, f2, f3, f4, g0, g1, g2, g3, g4, g5⟩
      simp [binary, truth, f1, f2, f3, f4, w1, w3, w4, w5, hvh]
      have V0 : 0 < V := by have := radix_pos (c + 1); omega
      have down : f "rest" ≤ 1073741823 → (1073741823 < f "guess" ∨ f "rest" * 1073741824 + u.array "dividend" (p + c) < f "guess" * u.array "divisor" c) →
          0 ≤ wrap (f "guess" - 1) ∧ wrap (f "guess" - 1) ≤ top ∧ 0 ≤ wrap (f "rest" + vh) ∧ wrap (f "rest" + vh) < 2147483648 ∧
            wrap (f "guess" - 1) * vh + wrap (f "rest" + vh) = top ∧ U < wrap (f "guess" - 1) * V + V := fun l q => by
        have z := guess_high g0 P0 eV eU g4 b0.1 a0.2 big V0 q
        have g6 : 0 < f "guess" := by
          refine Int.pos_of_mul_pos_left (b := V) ?_ V0 <;> omega
        rw [wrap_small (n := f "guess" - 1) (by omega) (by omega), wrap_small (n := f "rest" + vh) (by omega) (by omega)]
        refine ⟨by omega, by omega, by omega, by omega, by rw [← g4]; grind, by rw [Int.sub_mul]; omega⟩
      have out : (1073741823 < f "rest" ∨ (f "guess" ≤ 1073741823 ∧ f "guess" * u.array "divisor" c ≤ f "rest" * 1073741824 + u.array "dividend" (p + c))) →
          0 ≤ f "guess" ∧ f "guess" ≤ 1073741823 ∧ U < f "guess" * V + V ∧ f "guess" * V < U + V := fun q => by
        have z := guess_low g0 P0 eV eU g4 b0.1 b0.2 b1.1 b1.2 v1 a0.1 a1.1 big q
        exact ⟨g0, z.1, g5, z.2⟩
      refine ⟨fun q => out (.inl q), fun l => ⟨fun q _ _ => down l (.inl q), fun q => ?_⟩⟩
      intros
      have pr := digit_product (c := 0) (a := 0) (d := f "guess") (m := u.array "divisor" c) (by decide) (by decide) (by decide) (by decide) g0 (by omega) b1.1 b1.2
      rw [wrap_small (n := f "guess" * u.array "divisor" c) (by omega) (by omega), wrap_small (n := f "rest" * 1073741824) (by omega) (by omega),
        wrap_small (n := f "rest" * 1073741824 + u.array "dividend" (p + c)) (by omega) (by omega)]
      exact ⟨fun z => out (.inr ⟨q, z⟩), fun z _ _ => down l (.inr z)⟩
    rintro _ f u ⟨rfl, rfl, f1, f2, f3, f4, g0, g1, g2, g3⟩
    simp
    obtain ⟨g, hg⟩ : ∃ g, f "guess" = g := ⟨_, rfl⟩
    rw [hg] at g0 g1 g2 g3
    refine (wp_loop (Q := fun r f x => r = .next ∧ Within u x p (c + 2) ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "guess" = g ∧
        0 ≤ f "borrow" ∧ f "borrow" ≤ 1 ∧ 0 ≤ f "carry" ∧ f "carry" < 1073741824 ∧ x.array "dividend" (p + ((c : Int) + 2)) = u.array "dividend" (p + ((c : Int) + 2)) ∧
        Digits (x.array "dividend") p (c + 2) ∧ worth (x.array "dividend") p (c + 2) = worth (u.array "dividend") p (c + 2) - g * V +
          (f "carry" + f "borrow") * 1073741824 ^ (c + 2))
      (fun f x => Within u x p (c + 2) ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "guess" = g ∧
        0 ≤ f "borrow" ∧ f "borrow" ≤ 1 ∧ 0 ≤ f "carry" ∧ f "carry" < 1073741824 ∧ ∃ i : Nat, f "index" = i ∧ i ≤ c + 2 ∧
          (∀ a : Nat, i ≤ a → x.array "dividend" (p + a) = u.array "dividend" (p + a)) ∧
        Digits (x.array "dividend") p i ∧ worth (x.array "dividend") p i = worth (u.array "dividend") p i - worth (u.array "divisor") 0 i * g +
          (f "carry" + f "borrow") * 1073741824 ^ i) ?_ ?_).mono ?_
    · exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by simp [f1], by simp [f2], by simp [hg], by simp [f3], by simp [f3], by simp [f4], by simp [f4],
        0, by simp, by omega, fun _ _ => rfl, fun i q => by omega, by simp [worth, f3, f4]⟩
    · rintro m f x _ ⟨wi, f1, f2, f3, b3, b4, c3, c4, i, f4, f5, f6, dg, f7⟩
      simp [binary, truth, low_limb, f1, f2, f3, f4]
      refine ⟨fun le => ?_, fun lt => ?_⟩
      · obtain rfl : i = c + 2 := by omega
        refine ⟨wi, b3, b4, c3, c4, by simpa using f6 (c + 2) (by omega), dg, by rw [f7, hV, Int.mul_comm g]⟩
      · have x1 := dv i (by omega)
        have x2 := dd i (by omega)
        simp only [Int.zero_add] at x1
        obtain ⟨y1, y2, y3⟩ := digit_product c3 c4 (a := 0) (by decide) (by decide) g0 (by omega) x1.1 x1.2
        rw [Int.zero_add] at y3
        rw [wi.arrays "divisor" (by decide), wrap_small (n := (p : Int) + i) (by omega) (by omega), f6 i (by omega),
          wrap_small (n := g * u.array "divisor" i) (by omega) (by omega), wrap_small (n := f "carry" + g * u.array "divisor" i) (by omega) (by omega)]
        have m1 := Int.emod_nonneg (f "carry" + g * u.array "divisor" i) (show (1073741824 : Int) ≠ 0 by decide)
        have m2 := Int.emod_lt_of_pos (f "carry" + g * u.array "divisor" i) (show (0 : Int) < 1073741824 by decide)
        have m3 := Int.emod_add_mul_ediv (f "carry" + g * u.array "divisor" i) 1073741824
        generalize (f "carry" + g * u.array "divisor" i) % 1073741824 = lo at *
        generalize hy : (f "carry" + g * u.array "divisor" i) / 1073741824 = hi at *
        have m4 : 0 ≤ hi := by omega
        rw [wrap_small (n := u.array "dividend" (p + i) - lo) (by omega) (by omega),
          wrap_small (n := u.array "dividend" (p + i) - lo - f "borrow") (by omega) (by omega), wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
        have mb := mask_borrow (b := u.array "dividend" (p + i) - lo - f "borrow") (by omega) (by omega)
        have n1 := Int.emod_nonneg (u.array "dividend" (p + i) - lo - f "borrow") (show (1073741824 : Int) ≠ 0 by decide)
        have n2 := Int.emod_lt_of_pos (u.array "dividend" (p + i) - lo - f "borrow") (show (0 : Int) < 1073741824 by decide)
        generalize (u.array "dividend" (p + i) - lo - f "borrow") % 1073741824 = di at *
        intros
        have next : ∀ w : Int, di = u.array "dividend" (p + i) - lo - f "borrow" + w * 1073741824 →
            Within u { scalar := x.scalar, array := set x.array "dividend" (setAt (x.array "dividend") (p + i) di) } p (c + 2) ∧ 0 ≤ hi ∧
              hi < 1073741824 ∧ ∃ o : Nat, (i : Int) + 1 = o ∧ o ≤ c + 2 ∧
                (∀ a : Nat, o ≤ a → setAt (x.array "dividend") (p + i) di (p + a) = u.array "dividend" (p + a)) ∧
                Digits (setAt (x.array "dividend") (p + i) di) p o ∧ worth (setAt (x.array "dividend") (p + i) di) p o =
                  worth (u.array "dividend") p o - worth (u.array "divisor") 0 o * g + (hi + w) * 1073741824 ^ o := fun w hw => by
          refine ⟨wi.store _ (by omega) (by omega), m4, y3, i + 1, by simp, by omega, fun a z => ?_, dg.set n1 n2, ?_⟩
          · rw [setAt, ite_eq_right (by omega)]; exact f6 a (by omega)
          · rw [worth_set, worth, worth, Int.pow_succ, Int.zero_add, subtract_step f7 m3.symm hw]; grind
        refine ⟨fun z => ?_, fun z => ?_⟩
        · have := next 0 (by rw [mb, ite_eq_right (by omega)])
          simpa using this
        · exact next 1 (by rw [mb, ite_eq_left z])
    · rintro _ f x ⟨rfl, wi, f1, f2, f3, b3, b4, c3, c4, f6, dg, f7⟩
      simp [f1, f2, f3, w1, f6, low_limb]
      rw [wrap_small (n := u.array "dividend" (p + ((c : Int) + 2)) - f "carry") (by omega) (by omega),
        wrap_small (n := u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow") (by omega) (by omega)]
      have mb := mask_borrow (b := u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow") (by omega) (by omega)
      have n1 := Int.emod_nonneg (u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow") (show (1073741824 : Int) ≠ 0 by decide)
      have n2 := Int.emod_lt_of_pos (u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow") (show (0 : Int) < 1073741824 by decide)
      generalize (u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow") % 1073741824 = di at *
      intros
      have wj := wi.store (i := (c : Int) + 2) di (by omega) (by omega)
      have dj : Digits (setAt (x.array "dividend") (p + ((c : Int) + 2)) di) p (c + 3) := by simpa using dg.set (i := c + 2) n1 n2
      have wv : worth (setAt (x.array "dividend") (p + ((c : Int) + 2)) di) p (c + 3) = U - g * V +
          (if u.array "dividend" (p + ((c : Int) + 2)) - f "carry" - f "borrow" < 0 then 1 else 0) * 1073741824 ^ (c + 3) := by
        have e := worth_set (a := x.array "dividend") (p := p) (i := c + 2) (v := di)
        have e2 : U = worth (u.array "dividend") p (c + 2) + u.array "dividend" (p + ((c : Int) + 2)) * 1073741824 ^ (c + 2) := by rw [← hU, worth]; simp
        rw [show ((c + 2 : Nat) : Int) = (c : Int) + 2 by omega] at e
        rw [show c + 3 = c + 2 + 1 from rfl, e, f7, e2, mb, Int.pow_succ (n := c + 2)]; grind
      have dgb := worth_bounds dj
      refine ⟨fun neg => ?_, fun pos => ?_⟩
      · rw [ite_eq_left neg] at wv
        have g4 : 1 ≤ g := by
          by_cases z : g = 0
          · subst z; have := radix_pos (c + 3); omega
          · omega
        rw [wrap_small (n := g - 1) (by omega) (by omega)]
        have y3 : 0 ≤ di := n1
        obtain ⟨y, hy⟩ : ∃ y : State, State.mk x.scalar (set x.array "dividend" (setAt (x.array "dividend") (p + ((c : Int) + 2)) di)) = y := ⟨_, rfl⟩
        have yd : y.array "dividend" = setAt (x.array "dividend") (p + ((c : Int) + 2)) di := by rw [← hy]; simp
        have yt : y.array "dividend" (p + ((c : Int) + 2)) = di := by rw [yd]; simp [setAt]
        rw [hy] at wj ⊢
        rw [← yd] at dj wv dgb
        have yv : y.array "divisor" = u.array "divisor" := wj.arrays _ (by decide)
        refine (wp_loop (Q := fun r f x => r = .next ∧ Within u x p (c + 2) ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "guess" = g - 1 ∧
            0 ≤ f "carry" ∧ f "carry" ≤ 1 ∧ x.array "dividend" (p + ((c : Int) + 2)) = di ∧
            Digits (x.array "dividend") p (c + 2) ∧ worth (x.array "dividend") p (c + 2) + f "carry" * 1073741824 ^ (c + 2) = worth (y.array "dividend") p (c + 2) + V)
          (fun f x => Within u x p (c + 2) ∧ f "position" = p ∧ f "size" = (c : Int) + 2 ∧ f "guess" = g - 1 ∧
            0 ≤ f "carry" ∧ f "carry" ≤ 1 ∧ ∃ i : Nat, f "index" = i ∧ i ≤ c + 2 ∧
              (∀ a : Nat, i ≤ a → x.array "dividend" (p + a) = y.array "dividend" (p + a)) ∧
            Digits (x.array "dividend") p i ∧ worth (x.array "dividend") p i + f "carry" * 1073741824 ^ i =
              worth (y.array "dividend") p i + worth (u.array "divisor") 0 i) ?_ ?_).mono ?_
        · exact ⟨wj, by simp [f1], by simp [f2], by simp, by simp, by simp, 0, by simp, by omega, fun _ _ => rfl, fun i q => by omega, by simp [worth]⟩
        · rintro m f x _ ⟨wi, f1, f2, f3, c3, c4, i, f4, f5, f6, dg, f7⟩
          simp [binary, truth, low_limb, f1, f2, f3, f4]
          refine ⟨fun le => ?_, fun lt => ?_⟩
          · obtain rfl : i = c + 2 := by omega
            refine ⟨wi, c3, c4, by have := f6 (c + 2) (by omega); rw [← yt]; simpa using this, dg, by rw [f7, hV]⟩
          · have x1 := dv i (by omega)
            have x2 := dj i (by omega)
            simp only [Int.zero_add] at x1
            rw [wi.arrays "divisor" (by decide), wrap_small (n := (p : Int) + i) (by omega) (by omega), f6 i (by omega),
              wrap_small (n := y.array "dividend" (p + i) + u.array "divisor" i) (by omega) (by omega),
              wrap_small (n := f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) (by omega) (by omega), wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
            have m1 := Int.emod_nonneg (f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) (show (1073741824 : Int) ≠ 0 by decide)
            have m2 := Int.emod_lt_of_pos (f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) (show (0 : Int) < 1073741824 by decide)
            have m3 := Int.emod_add_mul_ediv (f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) 1073741824
            generalize (f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) % 1073741824 = lo at *
            generalize (f "carry" + (y.array "dividend" (p + i) + u.array "divisor" i)) / 1073741824 = hi at *
            intros
            refine ⟨wi.store _ (by omega) (by omega), by omega, by omega, i + 1, by simp, by omega, fun a z => ?_, dg.set m1 m2, ?_⟩
            · rw [setAt, ite_eq_right (by omega)]; exact f6 a (by omega)
            · rw [worth_set, worth, worth, Int.pow_succ, Int.zero_add, add_step f7 m3]
        · rintro _ f z ⟨rfl, wi, f1, f2, f3, c3, c4, f6, dg, f7⟩
          simp [f1, f2, f3, w1, f6]
          rw [wrap_small (n := di + f "carry") (by omega) (by omega)]
          have m1 := Int.emod_nonneg (di + f "carry") (show (1073741824 : Int) ≠ 0 by decide)
          have m2 := Int.emod_lt_of_pos (di + f "carry") (show (0 : Int) < 1073741824 by decide)
          have m3 := Int.emod_add_mul_ediv (di + f "carry") 1073741824
          generalize (di + f "carry") % 1073741824 = lo at *
          have wk := wi.store (i := (c : Int) + 2) lo (by omega) (by omega)
          have dk : Digits (setAt (z.array "dividend") (p + ((c : Int) + 2)) lo) p (c + 3) := by simpa using dg.set (i := c + 2) m1 m2
          have e := worth_set (a := z.array "dividend") (p := p) (i := c + 2) (v := lo)
          rw [show ((c + 2 : Nat) : Int) = (c : Int) + 2 by omega] at e
          have e2 := wv
          rw [show c + 3 = c + 2 + 1 from rfl, worth, show ((c + 2 : Nat) : Int) = (c : Int) + 2 by omega, yt] at e2
          have fin := add_top (T := U - (g - 1) * V) (Int.pow_succ (1073741824 : Int) (c + 2)) (radix_pos _) f7 m3 e
            (by rw [e2, Int.sub_mul]; omega) (by rw [Int.sub_mul]; omega) (worth_bounds dk).2 c4 n2 c3 n1 m1 m2
          intros
          have := finish _ (g - 1) (by omega) (by omega) wk (by simpa using dk) (by simp only [set_same]; rw [show c + 3 = c + 2 + 1 from rfl, fin]; grind)
            (by simp only [set_same]; rw [show c + 3 = c + 2 + 1 from rfl, fin, Int.sub_mul]; omega)
          simpa using this
      · rw [ite_eq_right (by omega)] at wv
        have := finish _ g g0 (by omega) wj (by simpa using dj) (by simp only [set_same]; rw [wv]; grind) (by simp only [set_same]; omega)
        intros
        simpa using this

abbrev Frames (s u : State) : Prop := Outside divisionNames divisionCounts s u

theorem Frames.put {s u : State} (h : Frames s u) {a : String} (m : a ∈ divisionNames) (v) :
    Frames s { u with array := set u.array a v } :=
  ⟨fun b q => (set_other _ (by rintro rfl; exact q m)).trans (h.arrays b q), h.scalars⟩
theorem Frames.count {s u : State} (h : Frames s u) {a : String} (m : a ∈ divisionCounts) (v) :
    Frames s { u with scalar := set u.scalar a v } :=
  ⟨h.arrays, fun b q => (set_other _ (by rintro rfl; exact q m)).trans (h.scalars b q)⟩

/-- The loop that shifts a numeral to the left. -/
def shiftLoop (source bound target : String) : Stmt :=
  .loop (.arith (.bin "<" (.loc "index") (.loc bound))) (.seq (.setLoc "carry" (.bin "+" (.loc "carry") (.bin "<<" (.load "limbs" (.bin "+" (.load "naturalStart" (.loc source)) (.loc "index"))) (.loc "shift")))) (.seq (.store target (.loc "index") (.bin "&" (.loc "carry") (.lit (1073741823)))) (.setLoc "carry" (.bin ">>" (.loc "carry") (.lit (30)))))) (.setLoc "index" (.bin "+" (.loc "index") (.lit 1)))

theorem shift_bound {s : Nat} (h : s < 30) : (1 : Int) ≤ 2 ^ s ∧ (2 : Int) ^ s ≤ 536870912 := by
  have : ∀ s : Fin 30, (1 : Int) ≤ 2 ^ s.val ∧ (2 : Int) ^ s.val ≤ 536870912 := by decide
  exact this ⟨s, h⟩

theorem shift_limb {c l t : Int} (c0 : 0 ≤ c) (c1 : c < t) (l0 : 0 ≤ l) (l1 : l < 1073741824) (t1 : t ≤ 536870912) :
    0 ≤ l * t ∧ l * t < 576460752303423488 ∧ 0 ≤ (c + l * t) / 1073741824 ∧ (c + l * t) / 1073741824 < t := by
  have a := Int.mul_nonneg l0 (show 0 ≤ t by omega)
  have b := Int.mul_le_mul_of_nonneg_right (show l ≤ 1073741823 by omega) (show 0 ≤ t by omega)
  refine ⟨a, by omega, Int.ediv_nonneg (by omega) (by decide), by omega⟩

theorem shift_step {W L P c l t b y : Int} (h : W + c * P = L * t) (e : b + 1073741824 * y = c + l * t) :
    W + b * P + y * (P * 1073741824) = (L + l * P) * t := by
  have : b = c + l * t - 1073741824 * y := by omega
  subst this; grind

/-- The shift loop keeps the other parts of the state and of the frame. -/
theorem shift_loop {n : Nat} {s u : State} {f : Frame} {j x : Int} {z t : Nat} {source bound target : String}
    (which : (source = "right" ∧ bound = "size" ∧ target = "divisor") ∨ (source = "left" ∧ bound = "length" ∧ target = "dividend"))
    {Q : Flow → Frame → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hz : s.array "naturalSize" j = z)
    (o : Frames s u) (f1 : f source = j) (f2 : f bound = z) (f3 : f "shift" = t) (t1 : t < 30) (f4 : f "carry" = 0) (f5 : f "index" = 0)
    (h : ∀ (g : Frame) (v : State), Frames s v → v.scalar = u.scalar → (∀ a, a ≠ target → v.array a = u.array a) →
      (∀ a, a ≠ "carry" → a ≠ "index" → g a = f a) → 0 ≤ g "carry" → g "carry" < 2 ^ t → Digits (v.array target) 0 z →
      worth (v.array target) 0 z + g "carry" * 1073741824 ^ z = x * 2 ^ t → Q .next g v) :
    Wp program n (shiftLoop source bound target) f u Q := by
  have ej := k.entry j hj.low hj.high
  have := ej.start; have := ej.size; have := ej.fits; have := k.used
  have tb := shift_bound t1
  refine wp_loop (fun g v => Frames s v ∧ v.scalar = u.scalar ∧ (∀ a, a ≠ target → v.array a = u.array a) ∧
    (∀ a, a ≠ "carry" → a ≠ "index" → g a = f a) ∧ 0 ≤ g "carry" ∧ g "carry" < 2 ^ t ∧ ∃ i : Nat, g "index" = i ∧ i ≤ z ∧
      Digits (v.array target) 0 i ∧ worth (v.array target) 0 i + g "carry" * 1073741824 ^ i = worth (row s j) 0 i * 2 ^ t)
    ⟨o, rfl, fun _ _ => rfl, fun _ _ _ => rfl, by omega, by omega, 0, by simpa using f5, by omega, fun i q => by omega, by simp [worth, f4]⟩ ?_
  rintro m g v _ ⟨a1, a2, a3, a4, c0, c1, i, g1, g2, dg, g3⟩
  have g4 : g source = j := by rw [← f1]; rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact a4 _ (by decide) (by decide)
  have g5 : g bound = z := by rw [← f2]; rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact a4 _ (by decide) (by decide)
  have g6 : g "shift" = t := by rw [← f3]; exact a4 _ (by decide) (by decide)
  simp [binary, truth, low_limb, g1, g4, g5, g6]
  refine ⟨fun le => ?_, fun lt => ?_⟩
  · obtain rfl : i = z := by omega
    exact h g v a1 a2 a3 a4 c0 c1 dg (by rw [g3, hj.row k (by omega)])
  · intro _ _ _ _
    have b1 := ej.row_digits z i (by omega)
    have e1 := a1.arrays "naturalStart" (by decide)
    have r3 : row s j i = v.array "limbs" (v.array "naturalStart" j + i) := by
      simp only [row]; rw [ite_eq_left (by omega), e1, a1.arrays "limbs" (by decide)]
    simp only [Int.zero_add] at b1
    obtain ⟨y1, y2, y3, y4⟩ := shift_limb c0 c1 b1.1 b1.2 tb.2
    rw [wrap_small (n := v.array "naturalStart" j + i) (by rw [e1]; omega) (by rw [e1]; omega), ← r3, wrap_small (n := row s j i * 2 ^ t) (by omega) (by omega),
      wrap_small (n := g "carry" + row s j i * 2 ^ t) (by omega) (by omega), wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
    have m1 := Int.emod_nonneg (g "carry" + row s j i * 2 ^ t) (show (1073741824 : Int) ≠ 0 by decide)
    have m2 := Int.emod_lt_of_pos (g "carry" + row s j i * 2 ^ t) (show (0 : Int) < 1073741824 by decide)
    have m3 := Int.emod_add_mul_ediv (g "carry" + row s j i * 2 ^ t) 1073741824
    generalize (g "carry" + row s j i * 2 ^ t) % 1073741824 = lo at *
    generalize (g "carry" + row s j i * 2 ^ t) / 1073741824 = hi at *
    intros
    refine ⟨a1.put (by rcases which with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide) _, a2, fun a q => by simp [q, a3 a q],
      fun a q1 q2 => by simp [q1, q2, a4 a q1 q2], y3, y4, i + 1, by simp, by omega, ?_, ?_⟩
    · simpa using dg.snoc m1 m2
    · rw [worth_snoc, worth, Int.pow_succ, Int.zero_add]; exact shift_step g3 m3

theorem low_shift {t : Nat} (h : t < 30) (x : Int) : bits (· &&& ·) x (wrap (wrap (2 ^ t) - 1)) = x % 2 ^ t := by
  have tb := shift_bound h
  rw [wrap_small (n := (2 : Int) ^ t) (by omega) (by omega), wrap_small (n := (2 : Int) ^ t - 1) (by omega) (by omega)]
  exact low_part x h

/-- The loop that shifts the remainder to the right. -/
def restoreLoop : Stmt :=
  .loop (.arith (.bin ">" (.loc "index") (.lit 0))) (.seq (.seq (.setLoc "index" (.bin "-" (.loc "index") (.lit 1))) (.setLoc "carry" (.bin "+" (.bin "<<" (.loc "carry") (.lit (30))) (.load "dividend" (.loc "index"))))) (.seq (.store "work" (.loc "index") (.bin ">>" (.loc "carry") (.loc "shift"))) (.setLoc "carry" (.bin "&" (.loc "carry") (.bin "-" (.bin "<<" (.lit 1) (.loc "shift")) (.lit 1)))))) .skip

theorem restore_loop {n : Nat} {s u : State} {f : Frame} {z t : Nat} {x : Int} {Q : Flow → Frame → State → Prop}
    (o : Frames s u) (dg : Digits (u.array "dividend") 0 z) (hx : worth (u.array "dividend") 0 z = x) (cap : z ≤ 16777216)
    (f1 : f "index" = z) (f2 : f "carry" = 0) (f3 : f "shift" = t) (t1 : t < 30)
    (h : ∀ (g : Frame) (v : State), Frames s v → v.scalar = u.scalar → (∀ a, a ≠ "work" → v.array a = u.array a) →
      Digits (v.array "work") 0 z → worth (v.array "work") 0 z = x / 2 ^ t → Q .next g v) :
    Wp program n restoreLoop f u Q := by
  have tb := shift_bound t1
  refine wp_loop (fun g v => Frames s v ∧ v.scalar = u.scalar ∧ (∀ a, a ≠ "work" → v.array a = u.array a) ∧ g "shift" = t ∧
    0 ≤ g "carry" ∧ g "carry" < 2 ^ t ∧ ∃ i o : Nat, g "index" = i ∧ i + o = z ∧ Digits (v.array "work") i o ∧
      x = worth (u.array "dividend") 0 i + 1073741824 ^ i * (g "carry" + 2 ^ t * worth (v.array "work") i o))
    ⟨o, rfl, fun _ _ => rfl, f3, by omega, by omega, z, 0, f1, by omega, fun i q => by omega, by simp [worth, f2, hx]⟩ ?_
  rintro m g v _ ⟨a1, a2, a3, g3, c0, c1, i, o, g1, g2, dw, e⟩
  simp [binary, truth, g1, g3]
  refine ⟨fun le => ?_, fun lt => ?_⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : o = z := by omega
    simp only [worth, Int.pow_zero, Int.one_mul, Int.zero_add, Int.natCast_zero] at e dw
    exact h g v a1 a2 a3 dw (quotient_unique e c0 c1).1
  · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have w0 : wrap (((p + 1 : Nat) : Int) - 1) = p := by rw [wrap_small (by omega) (by omega)]; omega
    have b1 := dg p (by omega)
    simp only [Int.zero_add] at b1
    obtain ⟨s1, s2, s3, s4, s5⟩ := limb_step c0 c1 b1.1 b1.2 (show (2 : Int) ^ t ≤ 1073741824 by omega)
    rw [w0, a3 "dividend" (by decide), wrap_small (n := g "carry" * 1073741824) (by omega) (by omega),
      wrap_small (n := g "carry" * 1073741824 + u.array "dividend" p) (by omega) (by omega), low_shift t1]
    intros
    refine ⟨a1.put (by decide) _, a2, fun a q => by simp [q, a3 a q], s3, s4, p, rfl, o + 1, by omega, dw.cons s1 s2, ?_⟩
    rw [worth_setAt]
    refine down_step (l := u.array "dividend" p) (r := g "carry") ?_ s5
    rw [e, worth, Int.zero_add, Int.pow_succ]

/-- The shifted top limb has at most 30 bits. -/
theorem top_room {l : Int} {t : Nat} (t1 : t < 30) (h : l * 2 ^ t < 1073741824) : (l + 1) * 2 ^ t ≤ 1073741824 := by
  have a := shift_bound t1
  have e : (1073741824 : Int) = 2 ^ (30 - t) * 2 ^ t := by
    rw [← Int.pow_add, show 30 - t + t = 30 by omega]; decide
  have : l < 2 ^ (30 - t) := Int.lt_of_mul_lt_mul_right (a := (2 : Int) ^ t) (by rw [← e]; exact h) (by omega)
  have := Int.mul_le_mul_of_nonneg_right (show l + 1 ≤ 2 ^ (30 - t) by omega) (show (0 : Int) ≤ 2 ^ t by omega)
  rw [← e] at this; exact this

/-- The main loop of the long division. -/
def longLoop : Stmt :=
  .loop (.arith (.bin ">" (.loc "index") (.lit 0))) (.seq (.seq (.setLoc "index" (.bin "-" (.loc "index") (.lit 1))) (.setGlob "fuel" (.bin "-" (.glob "fuel") (.lit 1)))) (.seq (.ite (.arith (.bin ">=" (.glob "fuel") (.lit 0))) .skip .reject) (.run (.call "divide_step" [(.loc "index"), (.loc "size")])))) .skip

theorem long_loop {n : Nat} {s u : State} {f : Frame} {c z t : Nat} {X V : Int} {Q : Flow → Frame → State → Prop}
    (o : Frames s u) (cap : z + c + 2 ≤ 16777217) (f1 : f "index" = z) (f2 : f "size" = ((c + 2 : Nat) : Int)) (f3 : f "shift" = t)
    (fl : 0 ≤ u.scalar "fuel" ∧ u.scalar "fuel" ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (dv : Digits (u.array "divisor") 0 (c + 2)) (hV : worth (u.array "divisor") 0 (c + 2) = V) (Vl : 1073741824 ^ (c + 1) ≤ V)
    (dd : Digits (u.array "dividend") 0 (z + (c + 2))) (hX : worth (u.array "dividend") 0 (z + (c + 2)) = X)
    (less : worth (u.array "dividend") z (c + 2) < V)
    (h : ∀ (g : Frame) (v : State), Frames s v → 0 ≤ v.scalar "fuel" → v.scalar "fuel" ≤ s.scalar "fuel" →
      v.scalar "quotientSize" = u.scalar "quotientSize" → g "size" = ((c + 2 : Nat) : Int) → g "shift" = t →
      Digits (v.array "quotient") 0 z → Digits (v.array "dividend") 0 (c + 2) → worth (v.array "dividend") 0 (c + 2) < V →
      X = worth (v.array "dividend") 0 (c + 2) + V * worth (v.array "quotient") 0 z → Q .next g v) :
    Wp program n longLoop f u Q := by
  refine wp_loop (fun g v => Frames s v ∧ 0 ≤ v.scalar "fuel" ∧ v.scalar "fuel" ≤ s.scalar "fuel" ∧
    v.scalar "quotientSize" = u.scalar "quotientSize" ∧ g "size" = ((c + 2 : Nat) : Int) ∧ g "shift" = t ∧ v.array "divisor" = u.array "divisor" ∧
    ∃ i o : Nat, g "index" = i ∧ i + o = z ∧ Digits (v.array "quotient") i o ∧ Digits (v.array "dividend") 0 (i + (c + 2)) ∧
      worth (v.array "dividend") i (c + 2) < V ∧ X = worth (v.array "dividend") 0 (i + (c + 2)) + 1073741824 ^ i * (V * worth (v.array "quotient") i o))
    ⟨o, fl.1, fl.2.1, rfl, f2, f3, rfl, z, 0, f1, by omega, fun i q => by omega, dd, less, by rw [hX, worth]; simp⟩ ?_
  rintro m g v _ ⟨a1, l0, l1, a2, g2, g3, a3, i, o, g1, io, dq, de, le, e⟩
  simp [binary, truth, g1, g2]
  refine ⟨fun z0 => ?_, fun lt => ?_⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : o = z := by omega
    simp only [Nat.zero_add, Int.pow_zero, Int.one_mul, Int.natCast_zero] at e dq de le
    exact h g v a1 l0 l1 a2 g2 g3 dq de le e
  · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have w0 : wrap (((p + 1 : Nat) : Int) - 1) = p := by rw [wrap_small (by omega) (by omega)]; omega
    rw [w0, wrap_small (n := v.scalar "fuel" - 1) (by omega) (by omega)]
    intro fu
    have x1 := de p (by omega)
    simp only [Int.zero_add] at x1
    have dp : Digits (v.array "dividend") p (c + 3) := fun a q => by
      have := de (p + a) (by omega)
      rwa [show (0 : Int) + ((p + a : Nat) : Int) = p + a by omega] at this
    have ce := worth_cons (v.array "dividend") p (c + 2)
    rw [show (p : Int) + 1 = ((p + 1 : Nat) : Int) by omega] at ce
    have := divide_step_spec (n := m) (s := { v with scalar := set v.scalar "fuel" (v.scalar "fuel" - 1) }) (p := p) (c := c) (V := V)
      (Q := fun _ x => Frames s x ∧ 0 ≤ x.scalar "fuel" ∧ x.scalar "fuel" ≤ s.scalar "fuel" ∧
        x.scalar "quotientSize" = u.scalar "quotientSize" ∧ x.array "divisor" = u.array "divisor" ∧
        ∃ i_1 o : Nat, (p : Int) = i_1 ∧ i_1 + o = z ∧ Digits (x.array "quotient") i_1 o ∧ Digits (x.array "dividend") 0 (i_1 + (c + 2)) ∧
          worth (x.array "dividend") i_1 (c + 2) < V ∧ X = worth (x.array "dividend") 0 (i_1 + (c + 2)) + 1073741824 ^ i_1 * (V * worth (x.array "quotient") i_1 o))
      (by omega) (by simpa [a3] using dv) (by simpa [a3] using hV) Vl dp (by show worth (v.array "dividend") p (c + 2 + 1) < _; omega) ?_
    · refine this.mono ?_
      rintro _ x ⟨b1, b2, b3, b4, b5, b6⟩
      obtain ⟨i', o', d1, d2, d3, d4, d5, d6⟩ := b6
      exact ⟨b1, b2, b3, b4, g3, b5, i', d1, o', d2, d3, d4, d5, d6⟩
    · rintro x ⟨sc, ar, ot, dx, ⟨q, q1, q2, q3, q4⟩, lx⟩
      have fr : Frames s x := ⟨fun a q => by rw [ar a (by rintro rfl; exact q (by decide)) (by rintro rfl; exact q (by decide))]; exact a1.arrays a q,
        fun a q => by rw [sc]; exact (set_other _ (by rintro rfl; exact q (by decide))).trans (a1.scalars a q)⟩
      have xb := worth_bounds (dx.less (show c + 2 ≤ c + 2 + 1 by omega))
      have Vb := (worth_bounds dv).2
      rw [hV] at Vb
      have xt := dx (c + 2) (by omega)
      have top : x.array "dividend" (p + (c + 2 : Nat)) = 0 := by
        by_cases w : x.array "dividend" (p + (c + 2 : Nat)) = 0
        · exact w
        · have := worth_high dx w
          omega
      have same : worth (x.array "dividend") p (c + 2 + 1) = worth (x.array "dividend") p (c + 2) := by rw [worth, top]; simp
      refine ⟨fr, by rw [sc]; simpa using fu, by rw [sc]; simp; omega, by rw [sc]; simpa using a2, by rw [ar _ (by decide) (by decide)]; exact a3,
        p, o + 1, rfl, by omega, ?_, ?_, by omega, ?_⟩
      · rw [q1]; exact dq.cons q2 q3
      · intro a w
        by_cases y : a < p
        · rw [ot _ (by omega)]; exact de a (by omega)
        · have := dx (a - p) (by omega)
          rwa [show (p : Int) + ((a - p : Nat) : Int) = 0 + a by omega] at this
      · rw [q1, worth_setAt, worth_split, Int.zero_add, ← same, e, show p + 1 + (c + 2) = p + (c + 2 + 1) by omega, worth_split, Int.zero_add,
          Int.pow_succ]
        have lo : worth (x.array "dividend") 0 p = worth (v.array "dividend") 0 p := worth_congr fun a w => by rw [ot _ (by omega)]
        have q4 : worth (v.array "dividend") p (c + 2 + 1) = worth (x.array "dividend") p (c + 2 + 1) + V * q := q4
        rw [lo, q4]; grind

/-- A division of shifted numbers gives the same quotient, and the shifted remainder. -/
theorem unshift {x y q r t : Int} (t0 : 0 < t) (e : x * t = r + y * t * q) (r0 : 0 ≤ r) (r1 : r < y * t) : q = x / y ∧ r / t = x % y := by
  obtain rfl : r = (x - y * q) * t := by grind
  rw [Int.mul_ediv_cancel _ (show t ≠ 0 by omega)]
  exact quotient_unique (by omega) (Int.nonneg_of_mul_nonneg_left r0 t0) (Int.lt_of_mul_lt_mul_right r1 (Int.le_of_lt t0))

set_option maxHeartbeats 1000000 in
theorem divide_large_spec {n s j l x y} {c z : Nat} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62) (hc : s.array "naturalSize" l = ((c + 2 : Nat) : Int))
    (hz : s.array "naturalSize" j = ((z + (c + 1) : Nat) : Int)) (h : ∀ u, Divided s u x y → Q 0 u) :
    Runs program n "divide_large" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have el := k.entry l hl.low hl.high
    have := ej.start; have := ej.fits; have := k.used
    have := el.start; have := el.fits
    have hx := hj.row k (m := z + (c + 1)) (by omega)
    have hy := hl.row k (m := c + 2) (by omega)
    have x0 := (worth_bounds (ej.row_digits (z + (c + 1)))).1
    have t2 := el.row_digits (c + 2) (c + 1) (by omega)
    have t3 : row s l (0 + (c + 1 : Nat)) = s.array "limbs" (s.array "naturalStart" l + ((c + 1 : Nat) : Int)) := by
      simp only [row, Int.zero_add]; rw [ite_eq_left (by omega)]
    have t4 : row s l (0 + (c + 1 : Nat)) ≠ 0 := by
      have := el.top (by omega)
      rw [hc, show ((c + 2 : Nat) : Int) - 1 = (c + 1 : Nat) by omega] at this
      rw [t3]; exact this
    have yb := worth_bounds ((el.row_digits (c + 2)).less (show c + 1 ≤ c + 2 by omega))
    have yl := worth_high (el.row_digits (c + 2)) t4
    rw [hy] at yl
    rw [worth] at hy
    obtain ⟨tp, htp⟩ : ∃ tp, row s l (0 + (c + 1 : Nat)) = tp := ⟨_, rfl⟩
    rw [htp] at t2 t3 t4 hy
    refine runs_succ (k := f_divide_large) rfl rfl ?_
    have parts : ∀ (f : Frame) (P : Flow → Frame → State → Prop), f "left" = j → f "right" = l → f "size" = ((c + 2 : Nat) : Int) →
        f "length" = ((z + (c + 1) : Nat) : Int) → f "top" = tp → f "shift" = 0 → f "carry" = 0 →
        (∀ (g : Frame) (v : State), Divided s v x y → P (.ret 0) g v) →
        Wp program n (dropParts 6 f_divide_large.body) f s P := by
      intro f P f1 f2 f3 f4 f5 f6 f7 fin
      have shape : dropParts 6 f_divide_large.body = .seq (firstPart (dropParts 6 f_divide_large.body)) (.seq (.setLoc "index" (.lit 0))
        (.seq (shiftLoop "right" "size" "divisor") (.seq (.setLoc "carry" (.lit 0)) (.seq (.setLoc "index" (.lit 0))
        (.seq (shiftLoop "left" "length" "dividend") (.seq (firstPart (dropParts 12 f_divide_large.body)) (.seq longLoop
        (.seq (firstPart (dropParts 14 f_divide_large.body)) (.seq restoreLoop (.ret 0)))))))))) := rfl
      rw [shape]
      generalize hs1 : shiftLoop "right" "size" "divisor" = s1
      generalize hs2 : shiftLoop "left" "length" "dividend" = s2
      generalize hs3 : longLoop = s3
      generalize hs4 : restoreLoop = s4
      simp only [f_divide_large, dropParts, firstPart, wp_seq]
      refine (wp_loop (Q := fun r g v => r = .next ∧ v = s ∧ (∀ a, a ≠ "top" → a ≠ "shift" → g a = f a) ∧ ∃ t : Nat, g "shift" = t ∧ t < 30 ∧ tp * 2 ^ t < 1073741824)
        (fun g v => v = s ∧ (∀ a, a ≠ "top" → a ≠ "shift" → g a = f a) ∧ ∃ t : Nat, g "shift" = t ∧ t < 30 ∧ g "top" = tp * 2 ^ t ∧ tp * 2 ^ t < 1073741824) ?_ ?_).mono ?_
      · exact ⟨rfl, fun _ _ _ => rfl, 0, by simpa using f6, by omega, by simpa using f5, by simpa using t2.2⟩
      · rintro m g v _ ⟨rfl, g1, t, g2, g3, g4, g5⟩
        simp [binary, truth, g2, g4]
        refine ⟨fun _ => ⟨g1, t, rfl, g3, g5⟩, fun lt => ?_⟩
        have p0 := (shift_bound g3).1
        have p1 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ tp by omega) (show (0 : Int) ≤ 2 ^ t by omega)
        have t29 : t < 29 := by
          by_cases e : t = 29
          · subst e; omega
          · omega
        rw [wrap_small (n := tp * 2 ^ t * 2) (by omega) (by omega), wrap_small (n := (t : Int) + 1) (by omega) (by omega)]
        exact ⟨fun a q1 q2 => by simp [q1, q2, g1 a q1 q2], t + 1, by simp, by omega, by rw [Int.pow_succ]; grind, by rw [Int.pow_succ]; grind⟩
      rintro _ g v ⟨rfl, rfl, g1, t, g2, t1, room⟩
      have room := top_room t1 room
      have tb := shift_bound t1
      refine ⟨fun _ => ?_, by simp⟩
      simp only [wp_setLoc, ev_lit]
      refine ⟨fun _ => ?_, by simp⟩
      rw [← hs1]
      refine shift_loop (.inl ⟨rfl, rfl, rfl⟩) k hl hc (.refl v) (by simp [g1, f2]) (by simp [g1, f3]) (by simp [g2]) t1 (by simp [g1, f7]) (by simp)
        fun g' v1 o1 e1 e2 e3 c0 c1 d1 w1 => ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, by simp⟩, by simp⟩, by simp⟩
      have cz : g' "carry" = 0 := by
        have a := Int.mul_le_mul_of_nonneg_right room (Int.le_of_lt (radix_pos (c + 1)))
        have b := Int.mul_lt_mul_of_pos_right (show y < (tp + 1) * 1073741824 ^ (c + 1) by rw [← hy, Int.add_mul]; omega) (show (0 : Int) < 2 ^ t by omega)
        have e : (tp + 1) * 1073741824 ^ (c + 1) * 2 ^ t = (tp + 1) * 2 ^ t * 1073741824 ^ (c + 1) := by grind
        have q := worth_bounds d1
        by_cases w : g' "carry" = 0
        · exact w
        · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g' "carry" by omega) (Int.le_of_lt (radix_pos (c + 2)))
          have p : (1073741824 : Int) ^ (c + 2) = 1073741824 ^ (c + 1) * 1073741824 := Int.pow_succ _ _
          omega
      rw [cz, Int.zero_mul, Int.add_zero] at w1
      have g2' : g' "shift" = t := by rw [e3 _ (by decide) (by decide)]; simp [g2]
      have g3' : ∀ a, a ≠ "top" → a ≠ "shift" → a ≠ "carry" → a ≠ "index" → g' a = f a := fun a q1 q2 q3 q4 => by
        rw [e3 a q3 q4, set_other _ q4]; exact g1 a q1 q2
      rw [← hs2]
      refine shift_loop (.inr ⟨rfl, rfl, rfl⟩) k hj hz o1 (by simp [g3', f1]) (by simp [g3', f4]) (by simp [g2']) t1 (by simp) (by simp)
        fun g'' v2 o2 e4 e5 e6 c2 c3 d2 w2 => ⟨fun _ => ?_, by simp⟩
      have g4 : g'' "shift" = t := by rw [e6 _ (by decide) (by decide)]; simp [g2']
      have g5 : g'' "size" = ((c + 2 : Nat) : Int) := by rw [e6 _ (by decide) (by decide)]; simp [g3', f3]
      have g6 : g'' "length" = ((z + (c + 1) : Nat) : Int) := by rw [e6 _ (by decide) (by decide)]; simp [g3', f4]
      have v2d : v2.array "divisor" = v1.array "divisor" := e5 _ (by decide)
      rw [Int.mul_comm] at room
      have V0 : 1073741824 ^ (c + 1) ≤ y * 2 ^ t := by
        have := Int.mul_le_mul yl tb.1 (by decide) (by omega)
        omega
      have dz : Digits (setAt (v2.array "dividend") ((z + (c + 1) : Nat) : Int) (g'' "carry")) 0 (z + (c + 2)) := d2.snoc c2 (by omega)
      have wz : worth (setAt (v2.array "dividend") ((z + (c + 1) : Nat) : Int) (g'' "carry")) 0 (z + (c + 2)) = x * 2 ^ t := by
        rw [← w2]; exact worth_snoc
      have wl : worth (setAt (v2.array "dividend") ((z + (c + 1) : Nat) : Int) (g'' "carry")) z (c + 2) < y * 2 ^ t := by
        have low : Digits (v2.array "dividend") z (c + 1) := fun a q => by
          have := d2 (z + a) (by omega)
          rwa [show (0 : Int) + ((z + a : Nat) : Int) = z + a by omega] at this
        have e := worth_set (a := v2.array "dividend") (p := z) (i := c + 1) (v := g'' "carry")
        rw [show (z : Int) + ((c + 1 : Nat) : Int) = ((z + (c + 1) : Nat) : Int) by omega] at e
        rw [show c + 2 = c + 1 + 1 from rfl, e]
        have a := (worth_bounds low).2
        have b := Int.mul_le_mul_of_nonneg_right (show g'' "carry" + 1 ≤ 2 ^ t by omega) (Int.le_of_lt (radix_pos (c + 1)))
        have q := Int.mul_le_mul_of_nonneg_right yl (show (0 : Int) ≤ 2 ^ t by omega)
        rw [Int.add_mul, Int.mul_comm (2 ^ t)] at b
        omega
      have y1 : wrap (((z + (c + 1) : Nat) : Int) - ((c + 2 : Nat) : Int)) = z - 1 := by rw [wrap_small (by omega) (by omega)]; omega
      have y2 : wrap ((z : Int) - 1 + 1) = z := by rw [wrap_small (by omega) (by omega)]; omega
      simp only [wp_store, wp_setGlob, ev_loc, ev_bin, binary, g5, g6, ne_eq, String.reduceEq, not_false_eq_true, Option.some.injEq, forall_eq', y1, y2,
        ev_lit, ev_glob, set_same, not_true_eq_false, false_implies, true_implies, and_true]
      intros
      rw [← hs3]
      have fu2 : v2.scalar "fuel" = v.scalar "fuel" := by rw [e4, e1]
      refine long_loop (s := v) (c := c) (z := z) (t := t) (X := x * 2 ^ t) (V := y * 2 ^ t) ((o2.put (by decide) _).count (by decide) _) (by omega) (by simp)
        (by simp [g5]) (by simp [g4]) (by simp [fu2]; omega) (by simpa [v2d] using d1) (by simpa [v2d] using w1) V0 (by simpa using dz) (by simpa using wz) (by simpa using wl)
        fun g3 v3 o3 l0 l1 e7 h1 h2 dq dr less e8 => ⟨fun _ => ?_, by simp⟩
      simp only [h1, ne_eq, not_true_eq_false, false_implies, true_implies, and_true]
      simp [h1]
      rw [← hs4]
      refine restore_loop (z := c + 2) (t := t) (x := worth (v3.array "dividend") 0 (c + 2)) (o3.count (by decide) _) (by simpa using dr) (by simp) (by omega)
        (by simp) (by simp) (by simp [h2]) t1 fun g4 v4 o4 e9 e10 dw ww => ?_
      simp
      obtain ⟨u1, u2⟩ := unshift (show (0 : Int) < 2 ^ t by omega) e8 (worth_bounds dr).1 less
      have q4 : v4.array "quotient" = v3.array "quotient" := e10 _ (by decide)
      have s1 : v4.scalar "quotientSize" = z := by rw [e9]; simp [e7]
      have s2 : v4.scalar "workSize" = ((c + 2 : Nat) : Int) := by rw [e9]; simp
      have s3 : v4.scalar "fuel" = v3.scalar "fuel" := by rw [e9]; simp
      refine fin g4 v4 ⟨o4, by omega, by omega, by omega, ?_, ?_, by omega, ?_, ?_⟩
      · rw [q4, s1]; exact dq
      · rw [q4, s1]; exact u1
      · rw [s2]; exact dw
      · rw [s2]; exact ww.trans u2
    have first : f_divide_large.body = .seq (.setLoc "size" (.load "naturalSize" (.loc "right"))) (.seq (.setLoc "length" (.load "naturalSize" (.loc "left")))
      (.seq (.setLoc "top" (.load "limbs" (.bin "-" (.bin "+" (.load "naturalStart" (.loc "right")) (.loc "size")) (.lit 1))))
      (.seq (.setLoc "shift" (.lit 0)) (.seq (.setLoc "index" (.lit 0)) (.seq (.setLoc "carry" (.lit 0)) (dropParts 6 f_divide_large.body)))))) := rfl
    rw [first]
    generalize dropParts 6 f_divide_large.body = tail at parts ⊢
    have w : wrap (wrap (s.array "naturalStart" l + ((c + 2 : Nat) : Int)) - 1) = s.array "naturalStart" l + ((c + 1 : Nat) : Int) := by
      rw [wrap_small (n := s.array "naturalStart" l + ((c + 2 : Nat) : Int)) (by omega) (by omega), wrap_small (by omega) (by omega)]; omega
    simp only [wp_seq, wp_setLoc, ev_load, ev_bin, ev_loc, ev_lit, binary, set_same, set_other, ne_eq, String.reduceEq, not_false_eq_true, hc, hz,
      Option.some.injEq, forall_eq', w, ← t3, not_true_eq_false, false_implies, true_implies, and_true]
    intros
    exact parts _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) fun g v dv => h v dv

theorem Numeral.positive {s j x} (k : Numerals s) (hj : Numeral s j x) (n : s.array "naturalSize" j ≠ 0) : 0 < x := by
  have ej := k.entry j hj.low hj.high
  have := ej.size
  obtain ⟨c, hc⟩ : ∃ c : Nat, s.array "naturalSize" j = ((c + 1 : Nat) : Int) := ⟨(s.array "naturalSize" j - 1).toNat, by omega⟩
  have t : Shell.row s j (0 + (c : Int)) ≠ 0 := by
    have := ej.top (by omega)
    rw [hc, show ((c + 1 : Nat) : Int) - 1 = c by omega] at this
    simp only [Shell.row, Int.zero_add]; rwa [ite_eq_left (by omega)]
  have a := worth_high (ej.row_digits (c + 1)) t
  rw [hj.row k (by omega)] at a
  have := radix_pos c
  omega

theorem Numeral.nonnegative {s j x} (k : Numerals s) (hj : Numeral s j x) : 0 ≤ x := by
  have ej := k.entry j hj.low hj.high
  have := ej.size
  have := (worth_bounds (ej.row_digits (s.array "naturalSize" j).toNat)).1
  rwa [hj.row k (by omega)] at this

theorem Numeral.zero {s j x} (hj : Numeral s j x) (n : s.array "naturalSize" j = 0) : x = 0 := by
  rw [← hj.value, n]; rfl

/-- The changes that a division can make. -/
structure Splits (s u : State) : Prop where
  numerals : Numerals u
  swells : Swells s u
  outside : Outside (divisionNames ++ numeralNames) (divisionCounts ++ numeralCounts) s u
  low : 0 ≤ u.scalar "fuel"
  high : u.scalar "fuel" ≤ s.scalar "fuel"

theorem Splits.trans {s t u} (h : Splits s t) (k : Splits t u) : Splits s u :=
  ⟨k.numerals, h.swells.trans k.swells, h.outside.trans k.outside, k.low, Int.le_trans k.high h.high⟩

theorem Splits.result {s u} (h : Splits s u) (v) : Splits s { u with scalar := set u.scalar "result" v } := by
  have d := (Drafts.result u v).still
  exact ⟨d.numerals h.numerals, h.swells.trans d.swells,
    ⟨h.outside.arrays, fun a m => (set_other _ (by rintro rfl; exact m (by decide))).trans (h.outside.scalars a m)⟩,
    by simpa using h.low, by simpa using h.high⟩

theorem natural_divide_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (h : ∀ u, Splits s u → Numeral u (u.scalar "result") (x / y) → Numeral u (u.scalar "quotientSize") (x % y) → Q 0 u) :
    Runs program n "natural_divide" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have x0 := hj.nonnegative k
    have y0 := hl.nonnegative k
    refine runs_succ (k := f_natural_divide) rfl rfl ?_
    have rest : ∀ (f : Frame) (v : State), Divided s v x y → Wp program n (dropParts 4 f_natural_divide.body) f v
        fun r _ s' => match r with
          | .ret v => Q v s'
          | .next => Q 1 s'
          | _ => True := by
      intro f v dv
      simp only [f_natural_divide, dropParts, wp_seq, wp_run, tests_call, evs_nil]
      have kv := dv.outside.unmoved.numerals k
      refine intern_step kv dv.size.1 (by have := dv.size.2; omega) dv.rest dv.remains fun t kt wt ht ot => ⟨fun _ => ?_, fun q => absurd rfl q⟩
      simp [binary]
      have et := ot.arrays "quotient" (by decide)
      have es := ot.scalars "quotientSize" (by decide)
      have ef := ot.scalars "fuel" (by decide)
      have qs := dv.length
      obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le qs.1
      have dq := dv.quotient
      have vq := dv.value
      rw [hz] at qs dq vq
      simp only [Int.toNat_natCast] at dq vq
      refine (wp_loop (Q := fun r g u => r = .next ∧ g "rest" = t.scalar "result" ∧ Drafts t u ∧ u.scalar "workSize" = z ∧
          Digits (u.array "work") 0 z ∧ worth (u.array "work") 0 z = x / y)
        (fun g u => g "rest" = t.scalar "result" ∧ Drafts t u ∧ u.scalar "workSize" = z ∧ ∃ i : Nat, g "index" = i ∧ i ≤ z ∧
          Digits (u.array "work") 0 i ∧ worth (u.array "work") 0 i = worth (v.array "quotient") 0 i) ?_ ?_).mono ?_
      · exact ⟨by simp, ⟨fun _ _ => rfl, fun a m _ => set_other _ m⟩, by simp [es, hz], 0, by simp, by omega, fun i q => by omega, rfl⟩
      · rintro m g u _ ⟨g1, dr, u1, i, g2, g3, dg, g4⟩
        have u2 : u.scalar "quotientSize" = z := by rw [dr.scalars _ (by decide) (by decide), es, hz]
        simp [binary, truth, g2, u2]
        refine ⟨fun le => ?_, fun lt => ?_⟩
        · obtain rfl : i = z := by omega
          exact ⟨g1, dr, u1, dg, g4.trans vq⟩
        · rw [wrap_small (n := (i : Int) + 1) (by omega) (by omega), dr.arrays "quotient" (by decide), et]
          have b := dq i (by omega)
          simp only [Int.zero_add] at b
          intros
          refine ⟨g1, dr.work _, u1, i + 1, by simp, by omega, by simpa using dg.snoc b.1 b.2, ?_⟩
          rw [worth_snoc, g4, worth, Int.zero_add]
      · rintro _ g u ⟨rfl, g1, dr, u1, dg, g4⟩
        have ku := dr.still.numerals kt
        refine ⟨fun _ => ?_, by simp⟩
        refine intern_step ku (by omega) (by omega) (by simpa [u1] using dg) (by simpa [u1] using g4) fun w kw ww hw ow => ?_
        simp [g1]
        have cw : (fun a => if a = "quotientSize" then t.scalar "result" else w.scalar a) = set w.scalar "quotientSize" (t.scalar "result") := rfl
        have um : Unmoved w { w with scalar := set w.scalar "quotientSize" (t.scalar "result") } :=
          ⟨fun _ _ => rfl, fun a m => set_other _ (by rintro rfl; simp at m)⟩
        have fu : w.scalar "fuel" = v.scalar "fuel" := by
          rw [ow.scalars _ (by decide), dr.scalars _ (by decide) (by decide), ef]
        have ht' := (ht.swells kt dr.still.swells).swells ku ww
        refine h _ ⟨um.numerals kw, (((dv.outside.unmoved.swells.trans wt).trans dr.still.swells).trans ww).trans um.swells, ⟨fun a m => ?_, fun a m => ?_⟩,
          by simpa [fu] using dv.low, by simpa [fu] using dv.high⟩ (by simpa using hw.swells kw um.swells) (by simpa using ht'.swells kw um.swells)
        · have m1 : a ∉ divisionNames := fun q => m (List.mem_append_left _ q)
          have m2 : a ∉ numeralNames := fun q => m (List.mem_append_right _ q)
          exact (ow.arrays a m2).trans ((dr.outside.arrays a m2).trans ((ot.arrays a m2).trans (dv.outside.arrays a m1)))
        · have m1 : a ∉ divisionCounts := fun q => m (List.mem_append_left _ q)
          have m2 : a ∉ numeralCounts := fun q => m (List.mem_append_right _ q)
          exact (set_other _ (by rintro rfl; exact m1 (by decide))).trans
            ((ow.scalars a m2).trans ((dr.outside.scalars a m2).trans ((ot.scalars a m2).trans (dv.outside.scalars a m1))))
    have first : f_natural_divide.body = .seq (.setLoc "rest" (.lit 0)) (.seq (.setLoc "index" (.lit 0)) (.seq (.setGlob "quotientSize" (.lit 0))
      (.seq (firstPart (dropParts 3 f_natural_divide.body)) (dropParts 4 f_natural_divide.body)))) := rfl
    rw [first]
    generalize dropParts 4 f_natural_divide.body = tail at rest ⊢
    have lift : ∀ {v u : State}, Frames s v → v.scalar "fuel" = s.scalar "fuel" → Divided v u x y → Divided s u x y := fun a b c =>
      ⟨a.trans c.outside, c.low, b ▸ c.high, c.length, c.quotient, c.value, c.size, c.rest, c.remains⟩
    have plain : ∀ v : State, Frames s v → v.scalar "fuel" = s.scalar "fuel" → v.scalar "quotientSize" = 0 → x / y = 0 → x % y = x →
        Runs program n "load_work" [j] v fun _ u => Divided s u x y := by
      intro v a b c e1 e2
      have kv := a.unmoved.numerals k
      have jv := hj.swells k a.unmoved.swells
      refine load_work_spec kv jv fun u u1 u2 u3 u4 u5 => ?_
      have ev := kv.entry j jv.low jv.high
      have := ev.start; have := ev.size; have := ev.fits; have := kv.used
      have q0 : u.scalar "quotientSize" = 0 := by rw [u2 _ (by decide), c]
      have f0 : u.scalar "fuel" = s.scalar "fuel" := by rw [u2 _ (by decide), b]
      refine ⟨⟨fun a' m => ?_, fun a' m => ?_⟩, by omega, by omega, by omega, ?_, ?_, by omega, by rw [u3]; exact u4, by rw [u3, e2]; exact u5⟩
      · exact (u1 a' (by rintro rfl; exact m (by decide))).trans (a.arrays a' m)
      · exact (u2 a' (by rintro rfl; exact m (by decide))).trans (a.scalars a' m)
      · rw [q0]; exact fun i q => by simp at q
      · rw [q0, e1]; rfl
    simp only [f_natural_divide, dropParts, firstPart, wp_seq, wp_setLoc, wp_setGlob, ev_lit, wp_ite, wp_run, tests_call, tests_arith, evs_cons, evs_nil,
      ne_eq, not_true_eq_false, false_implies, true_implies, and_true]
    obtain ⟨v, hv⟩ : ∃ v : State, State.mk (set s.scalar "quotientSize" 0) s.array = v := ⟨_, rfl⟩
    have a0 : Frames s v := by rw [← hv]; exact Frames.count (.refl s) (by decide) _
    have a1 : v.scalar "fuel" = s.scalar "fuel" := by rw [← hv]; simp
    have a2 : v.scalar "quotientSize" = 0 := by rw [← hv]; simp
    rw [hv]
    simp [binary, truth]
    generalize set (set (set (set (fun _ => 0) "right" l) "left" j) "rest" 0) "index" 0 = f
    have kv := a0.unmoved.numerals k
    have jv := hj.swells k a0.unmoved.swells
    have lv := hl.swells k a0.unmoved.swells
    intro _ _
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have z := lv.zero e
      subst z
      exact (plain v a0 a1 a2 (by simp) (by simp)).mono fun _ u du => rest f u du
    refine natural_compare_spec kv jv lv fun c hc => ?_
    obtain ⟨w, hw⟩ : ∃ w : State, { v with scalar := set v.scalar "result" c } = w := ⟨_, rfl⟩
    have b0 : Frames s w := by rw [← hw]; exact a0.count (by decide) _
    have b1 : w.scalar "fuel" = s.scalar "fuel" := by rw [← hw]; simpa using a1
    have b2 : w.scalar "quotientSize" = 0 := by rw [← hw]; simpa using a2
    have b3 : w.scalar "result" = c := by rw [← hw]; simp
    have b4 : w.array = v.array := by rw [← hw]
    rw [hw, b3, b4]
    refine ⟨fun lt => ?_, fun ge _ _ => ?_⟩
    · have xy : x < y := by omega
      exact (plain w b0 b1 b2 (Int.ediv_eq_zero_of_lt x0 xy) (Int.emod_eq_of_lt x0 xy)).mono fun _ u du => rest f u du
    have yx : y ≤ x := by omega
    have kw := b0.unmoved.numerals k
    have jw := hj.swells k b0.unmoved.swells
    have lw := hl.swells k b0.unmoved.swells
    have ej := kw.entry j jw.low jw.high
    have el := kw.entry l lw.low lw.high
    have := el.size; have := ej.size
    rw [← b4] at e ⊢
    obtain ⟨c, hc⟩ : ∃ c : Nat, w.array "naturalSize" l = ((c + 1 : Nat) : Int) := ⟨(w.array "naturalSize" l - 1).toNat, by omega⟩
    refine ⟨fun one _ _ _ _ => ?_, fun more => ?_⟩
    · have val := lw.value
      have pos := lw.positive kw e
      have dig := el.digits 0 (by omega)
      simp only [one, Int.toNat_one, worth, Int.pow_zero, Int.mul_one, Int.zero_add, Int.natCast_zero, Int.add_zero] at val dig
      rw [val] at dig ⊢
      exact divide_small_spec kw jw (by omega) pos dig.2 fun u du => rest f u (lift b0 b1 du)
    · obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have t : row w l (0 + ((c + 1 : Nat) : Int)) ≠ 0 := by
        have := el.top (by omega)
        rw [hc, show ((c + 1 + 1 : Nat) : Int) - 1 = (c + 1 : Nat) by omega] at this
        simp only [row, Int.zero_add]; rwa [ite_eq_left (by omega)]
      have big := worth_high (el.row_digits (c + 1 + 1)) t
      rw [lw.row kw (by omega)] at big
      have long : ((c + 1 : Nat) : Int) < w.array "naturalSize" j := by
        by_cases q : w.array "naturalSize" j ≤ ((c + 1 : Nat) : Int)
        · have := (worth_bounds (ej.row_digits (c + 1))).2
          rw [jw.row kw q] at this
          omega
        · omega
      exact divide_large_spec (c := c) (z := (w.array "naturalSize" j - (c + 1)).toNat) kw jw lw (by omega) hc (by omega)
        fun u du => rest f u (lift b0 b1 du)

theorem natural_remainder_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (h : ∀ u, Splits s u → Numeral u (u.scalar "result") (x % y) → Q 0 u) :
    Runs program n "natural_remainder" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_remainder) rfl rfl ?_
    simp [f_natural_remainder]
    refine natural_divide_spec k hj hl fl fun u su _ hr => h _ (su.result _) ?_
    exact ⟨hr.real, by simpa using hr.high, hr.value⟩

theorem common_step {a b : Int} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Int.gcd (b % a) a = Int.gcd a b := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le a0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le b0
  rw [← Int.natCast_emod]
  exact (Nat.gcd_rec a b).symm

theorem natural_common_divisor_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (h : ∀ u, Splits s u → Numeral u (u.scalar "result") (Int.gcd x y) → Q 0 u) :
    Runs program n "natural_common_divisor" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_common_divisor) rfl rfl ?_
    simp [f_natural_common_divisor]
    refine wp_loop (fun f u => Splits s u ∧ ∃ a b, Numeral u (f "left") a ∧ Numeral u (f "right") b ∧ Int.gcd a b = Int.gcd x y)
      ⟨⟨k, .refl s, .refl s, fl.1, Int.le_refl _⟩, x, y, by simpa using hj, by simpa using hl, rfl⟩ ?_
    rintro m f u _ ⟨su, a, b, ha, hb, e⟩
    have a0 := ha.nonnegative su.numerals
    have b0 := hb.nonnegative su.numerals
    simp [binary, truth]
    intro _ _
    refine ⟨fun z => ?_, fun z => ?_⟩
    · refine h _ (su.result _) ?_
      have := ha.zero z
      subst this
      rw [Int.gcd_zero_left] at e
      rw [← e, Int.natAbs_of_nonneg b0]
      exact ⟨by simpa using hb.real, by simpa using hb.high, by simpa using hb.value⟩
    · refine natural_remainder_spec su.numerals hb ha ⟨su.low, Int.lt_of_le_of_lt su.high fl.2⟩ fun v sv hv => ?_
      exact ⟨su.trans sv, b % a, hv, a, ha.swells su.numerals sv.swells, (common_step a0 b0).trans e⟩

end Lanoda.Shell
