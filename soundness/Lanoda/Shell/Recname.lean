import Lanoda.Shell.Rule
/-! The names of the recursors, and the place of each recursor in the table of families. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R}

/-- The text at `start` has `length` bytes, and it ends in `_` and the decimal digits of `n`. -/
inductive Suffix (s : State) (start : Int) : Int → Nat → Prop
  | done : s.array "textBytes" (start + 3) = 95 → Suffix s start 4 0
  | digit {length n} : 0 < n → 3 < length → s.array "textBytes" (start + length) = 48 + (n % 10 : Nat) →
      Suffix s start length (n / 10) → Suffix s start (length + 1) n

/-- The name `c` is `rec` below the family at `position`. For a nested family, it is `rec_1`, `rec_2`, and so on below the first family. -/
structure Recursor (s : State) (c : Int) (position : Nat) : Prop where
  plain : s.array "nameNumeric" c = 0
  letters : s.array "textBytes" (s.array "textStart" (s.array "nameText" c)) = 114 ∧
    s.array "textBytes" (s.array "textStart" (s.array "nameText" c) + 1) = 101 ∧
    s.array "textBytes" (s.array "textStart" (s.array "nameText" c) + 2) = 99
  first : (position : Int) < s.scalar "originalCount" → s.array "nameParent" c = s.array "groupNames" position ∧
    s.array "textLength" (s.array "nameText" c) = 3
  nested : ∀ k : Nat, (position : Int) = s.scalar "originalCount" + k → s.array "nameParent" c = s.array "groupNames" 0 ∧
    Suffix s (s.array "textStart" (s.array "nameText" c)) (s.array "textLength" (s.array "nameText" c)) (k + 1)

/-- The loop of `expect_recursor_name`. It reads the digits from the last one to the first one. -/
def digitsLoop : Stmt := match dropParts 7 f_expect_recursor_name.body with
  | .seq l _ => l
  | _ => .skip

theorem digits_loop {n s start} {k : Nat} {f : Frame} (fs : f "start" = start) (fk : f "suffix" = k) (small : k ≤ 2 ^ 41)
    (ts : 0 ≤ start ∧ start ≤ 2 ^ 60) (tl : 3 ≤ f "length" ∧ f "length" ≤ 2 ^ 60) :
    Wp program n digitsLoop f s fun r g x => r = .next ∧ x = s ∧ g "start" = start ∧ g "position" = f "position" ∧
      (k = 0 → g "length" = f "length") ∧
      (g "length" = 4 → s.array "textBytes" (start + 3) = 95 → Suffix s start (f "length") k) := by
  simp only [digitsLoop, dropParts, f_expect_recursor_name]
  refine wp_loop (fun g x => x = s ∧ g "start" = start ∧ g "position" = f "position" ∧ (k = 0 → g "length" = f "length") ∧
      3 ≤ g "length" ∧ g "length" ≤ 2 ^ 60 ∧ ∃ m : Nat, g "suffix" = m ∧ m ≤ 2 ^ 41 ∧ (k = 0 → m = 0) ∧
        (Suffix s start (g "length") m → Suffix s start (f "length") k))
    ⟨rfl, fs, rfl, fun _ => rfl, tl.1, tl.2, k, fk, small, id, id⟩ ?_
  rintro p g x _ ⟨rfl, gs, gp, g0, l3, l6, m, gm, ms, m0, back⟩
  simp [binary, truth, gs, gm]
  refine ⟨fun e => ⟨gp, g0, fun l4 b => ?_⟩, fun e => ?_⟩
  · subst e
    exact back (by rw [l4]; exact .done b)
  · have w1 : wrap (g "length" - 1) = g "length" - 1 := wrap_small (by omega) (by omega)
    have w2 : wrap (start + (g "length" - 1)) = start + (g "length" - 1) := wrap_small (by omega) (by omega)
    have w3 : wrap ((m : Int).tmod 10) = (m % 10 : Nat) := by
      rw [Int.tmod_eq_emod_of_nonneg (by omega), wrap_small (by omega) (by omega)]; omega
    have w4 : wrap ((m : Int) / 10) = (m / 10 : Nat) := by
      rw [wrap_small (by omega) (by omega)]; omega
    rw [w1, w2, w3, w4]
    intro l4 _ _ byte
    rw [wrap_small (by omega) (by omega)] at byte
    refine ⟨gp, fun z => absurd (m0 z) (by omega), by omega, by omega, m / 10, rfl, by omega, fun z => by have := m0 z; omega, fun q => back ?_⟩
    have := Suffix.digit (s := x) (start := start) (length := g "length" - 1) (n := m) (by omega) (by omega) byte q
    rwa [show g "length" - 1 + 1 = g "length" by omega] at this

theorem Suffix.of {s t : State} {start length n} (e : t.array "textBytes" = s.array "textBytes") (h : Suffix t start length n) :
    Suffix s start length n := by
  induction h with
  | done a => exact .done (e ▸ a)
  | digit a b c _ ih => exact .digit a b (e ▸ c) ih

theorem Recursor.of {s t : State} {c k} (h : Recursor t c k)
    (e : ∀ a ∈ ["nameNumeric", "textBytes", "textStart", "nameText", "nameParent", "groupNames", "textLength"], t.array a = s.array a)
    (o : t.scalar "originalCount" = s.scalar "originalCount") : Recursor s c k := by
  obtain ⟨a, b, f, g⟩ := h
  simp only [e "nameNumeric" (by decide), e "textBytes" (by decide), e "textStart" (by decide), e "nameText" (by decide),
    e "nameParent" (by decide), e "groupNames" (by decide), e "textLength" (by decide), o] at a b f g
  exact ⟨a, b, f, fun k q => ⟨(g k q).1, (g k q).2.of (e _ (by decide))⟩⟩

/-- The real function `expect_recursor_name`. -/
theorem expect_recursor_name_step {n s c} {position : Nat} {Q : Int → State → Prop} (few : position ≤ 2 ^ 40)
    (og : 0 ≤ s.scalar "originalCount" ∧ s.scalar "originalCount" ≤ 2 ^ 40)
    (ts : 0 ≤ s.array "textStart" (s.array "nameText" c) ∧ s.array "textStart" (s.array "nameText" c) ≤ 2 ^ 60)
    (tl : s.array "textLength" (s.array "nameText" c) ≤ 2 ^ 60) (h : Recursor s c position → Q 0 s) :
    Runs program n "expect_recursor_name" [c, position] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_recursor_name) rfl rfl ?_
    have w1 : wrap (s.array "textStart" (s.array "nameText" c) + 1) = s.array "textStart" (s.array "nameText" c) + 1 := wrap_small (by omega) (by omega)
    have w2 : wrap (s.array "textStart" (s.array "nameText" c) + 2) = s.array "textStart" (s.array "nameText" c) + 2 := wrap_small (by omega) (by omega)
    have w3 : wrap (s.array "textStart" (s.array "nameText" c) + 3) = s.array "textStart" (s.array "nameText" c) + 3 := wrap_small (by omega) (by omega)
    have loop := fun (k : Nat) (f : Frame) fs fk small tl => digits_loop (n := n) (s := s) (k := k) (f := f) (start := s.array "textStart" (s.array "nameText" c)) fs fk small ts tl
    simp only [digitsLoop, dropParts, f_expect_recursor_name] at loop
    by_cases lt : (position : Int) < s.scalar "originalCount"
    · have nl : ¬s.scalar "originalCount" ≤ position := by omega
      simp [f_expect_recursor_name, binary, truth, lt, nl, w1, w2]
      intros
      rename_i num _ _ par len _ _ b0 _ _ b1 _ _ b2
      refine (loop 0 _ (by simp) (by simp) (by omega) (by simpa using ⟨len, tl⟩)).mono fun r g x ⟨er, ex, gs, gp, g0, _⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
      subst ex
      simp at gp
      rw [gp]
      refine ⟨fun q => absurd q (by omega), fun _ l => h ⟨num, ⟨b0, b1, b2⟩, fun _ => ⟨par, ?_⟩, fun k e => by omega⟩⟩
      have := g0 rfl
      simp at this
      omega
    · have nl : s.scalar "originalCount" ≤ position := by omega
      obtain ⟨k, ek⟩ : ∃ k : Nat, (position : Int) = s.scalar "originalCount" + k := ⟨(position - s.scalar "originalCount").toNat, by omega⟩
      have w4 : wrap (wrap ((position : Int) - s.scalar "originalCount") + 1) = (k + 1 : Nat) := by
        rw [wrap_small (n := (position : Int) - s.scalar "originalCount") (by omega) (by omega), wrap_small (by omega) (by omega)]; omega
      simp [f_expect_recursor_name, binary, truth, lt, nl, w1, w2, w4]
      intros
      rename_i num _ _ par len _ _ b0 _ _ b1 _ _ b2
      refine (loop (k + 1) _ (by simp) (by simp) (by omega) (by simpa using ⟨len, tl⟩)).mono fun r g x ⟨er, ex, gs, gp, _, su⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
      subst ex
      simp at gp
      rw [gp, gs, w3]
      refine ⟨fun _ l4 _ _ b3 => h ⟨num, ⟨b0, b1, b2⟩, fun q => absurd q lt, fun k' e => ?_⟩, fun q => absurd q (by omega)⟩
      obtain rfl : k' = k := by omega
      exact ⟨par, by simpa using su l4 b3⟩

theorem Holds.var_of {s i t} (h : Holds s i t) (e : tagOf s i = 1) : ∃ v : Nat, t = .var v ∧ s.array "nodeLeft" i = v := by
  cases h with
  | var _ _ q => exact ⟨_, rfl, q⟩
  | _ => simp_all

/-- A term is `count` binders around the body. -/
inductive Under : Term → Nat → Term → Prop
  | none {t} : Under t 0 t
  | some {t k D b} : Under t k (.pi D b) → Under t (k + 1) b

/-- The write of `assign_recursor`. -/
def assigned (s : State) (k c : Int) : State := { s with array := set s.array "recursorName" (setAt (s.array "recursorName") k c) }

/-- The real function `assign_recursor`. The result type of the recursor `c` starts with the motive at `position`. -/
theorem assign_recursor_step {n s c t} {p : Nat} {Q : Int → State → Prop} (hs : Core s) (hd : Holds s (s.array "constantType" c) t)
    (size : ∀ k b, Under t k b → k ≤ 2 ^ 40) (pc : s.scalar "parameterCount" = p) (fp : p ≤ 65535)
    (og : 0 ≤ s.scalar "originalCount" ∧ s.scalar "originalCount" ≤ 2 ^ 40)
    (ts : 0 ≤ s.array "textStart" (s.array "nameText" c) ∧ s.array "textStart" (s.array "nameText" c) ≤ 2 ^ 60)
    (tl : s.array "textLength" (s.array "nameText" c) ≤ 2 ^ 60)
    (h : ∀ (position count v : Nat) vs j, Under t count (applied (.var v) vs) → count = v + 1 + p + position →
      (position : Int) < s.scalar "familyCount" → s.array "recursorName" position = 0 → Recursor s c position →
      Q 0 { assigned s position c with scalar := set s.scalar "result" j }) :
    Runs program n "assign_recursor" [c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_assign_recursor) rfl rfl ?_
    simp [f_assign_recursor]
    intros
    refine Wp.mono (wp_loop (fun f x => x = s ∧ f "name" = c ∧ ∃ (k : Nat) (b : Term), f "count" = k ∧ Under t k b ∧ Holds s (f "type") b)
      (Q := fun r f x => r = .next ∧ x = s ∧ f "name" = c ∧ ∃ (k : Nat) (b : Term), f "count" = k ∧ Under t k b ∧ Holds s (f "type") b)
      ⟨rfl, by simp, 0, t, by simp, .none, by simpa using hd⟩ ?_) ?_
    · rintro q f x _ ⟨rfl, fn, k, b, fk, un, hb⟩
      simp [binary, truth, fk]
      intros
      refine ⟨fun _ => ⟨fn, k, rfl, b, un, hb⟩, fun e => ?_⟩
      obtain ⟨D, b', rfl, _, hb'⟩ := hb.pi_parts e
      have := size _ _ un
      intros
      exact ⟨fn, k + 1, by rw [wrap_small (by omega) (by omega)]; simp, b', .some un, hb'⟩
    · rintro r f x ⟨er, rfl, fn, k, b, fk, un, hb⟩
      refine ⟨fun _ => ?_, fun q => absurd er q⟩
      refine head_of_spec hs hb fun j m vs hm nm em => ?_
      have sz := size _ _ un
      simp [binary, truth, fk]
      intro _ _ tag
      obtain ⟨v, rfl, hv⟩ := hm.var_of tag
      have hv : x.array "nodeLeft" j = v := hv
      subst em
      rw [hv, pc]
      intro _ _ lt _ _
      have w1 : wrap (wrap (wrap ((k : Int) - 1) - v) - p) = (k : Int) - 1 - v - p := by
        rw [wrap_small (n := (k : Int) - 1) (by omega) (by omega), wrap_small (n := (k : Int) - 1 - v) (by omega) (by omega), wrap_small (by omega) (by omega)]
      rw [w1, fn]
      intro lo hi _ _ free _ _ _ _
      obtain ⟨position, ep⟩ : ∃ q : Nat, (k : Int) - 1 - v - p = q := ⟨((k : Int) - 1 - v - p).toNat, by omega⟩
      rw [ep] at free hi ⊢
      refine expect_recursor_name_step (by omega) (by simpa using og) (by simpa using ts) (by simpa using tl) fun rn => ?_
      exact h position k v vs j un (by omega) hi free (rn.of (fun a q => set_other _ (by rintro rfl; revert q; decide)) (by simp))
end Lanoda.Shell
