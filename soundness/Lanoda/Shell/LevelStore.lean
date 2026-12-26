import Lanoda.Shell.Logic
import Lanoda.Shell.Kernel
import Lanoda.Syntax
namespace Lanoda.Shell
open Kernel

attribute [simp] ev_bin

@[simp] theorem set_same {α} (f : String → α) (x v) : set f x v x = v := by simp [set]
@[simp] theorem set_other {α} (f : String → α) {x y v} (h : y ≠ x) : set f x v y = f y := by
  simp [set, h]

@[simp] theorem truth_ne (b : Bool) : (truth b != 0) = b := by cases b <;> rfl
@[simp] theorem truth_eq_zero (b : Bool) : truth b = 0 ↔ b = false := by cases b <;> simp [truth]

theorem wrap_small {n : Int} (h : -(2 ^ 63) ≤ n) (k : n < 2 ^ 63) : wrap n = n := by
  simp only [wrap, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

inductive Den (s : State) : Int → Level → Prop
  | zero {i} : s.array "levelTag" i = 1 → Den s i .zero
  | succ {i a} : s.array "levelTag" i = 2 → Den s (s.array "levelLeft" i) a → Den s i (.succ a)
  | max {i a b} : s.array "levelTag" i = 3 → Den s (s.array "levelLeft" i) a →
      Den s (s.array "levelRight" i) b → Den s i (.max a b)
  | imax {i a b} : s.array "levelTag" i = 4 → Den s (s.array "levelLeft" i) a →
      Den s (s.array "levelRight" i) b → Den s i (.imax a b)
  | param {i} {n : Nat} : s.array "levelTag" i = 5 → s.array "levelLeft" i = n → Den s i (.param n)

theorem Den.tag_ne {s i l} (h : Den s i l) : s.array "levelTag" i ≠ 0 := by cases h <;> omega

theorem Den.unique {s i l m} (h : Den s i l) (k : Den s i m) : l = m := by
  induction h generalizing m with
  | zero h => cases k <;> first | rfl | omega
  | succ h _ ih => cases k <;> first | omega | (rename_i _ k; rw [ih k])
  | max h _ _ iha ihb => cases k <;> first | omega | (rename_i _ ka kb; rw [iha ka, ihb kb])
  | imax h _ _ iha ihb => cases k <;> first | omega | (rename_i _ ka kb; rw [iha ka, ihb kb])
  | param h e => cases k <;> first | omega | (rename_i _ e'; rw [e] at e'; congr 1; omega)

def Closed : Level → Prop
  | .zero => True
  | .succ a => Closed a
  | .max a b => Closed a ∧ Closed b
  | .imax a b => Closed a ∧ Closed b
  | .param _ => False

structure Store (s : State) : Prop where
  count : 1 ≤ s.scalar "levelCount"
  fresh : ∀ i, s.scalar "levelCount" ≤ i → s.array "levelTag" i = 0
  den : ∀ i, s.array "levelTag" i ≠ 0 →
    ∃ l, Den s i l ∧ (s.array "levelOpen" i = 0 → Closed l)
  opened : ∀ i, 0 ≤ s.array "levelOpen" i ∧ s.array "levelOpen" i ≤ 1
  zero : s.array "levelTag" 1 = 1
  null : s.array "levelTag" 0 = 0
  plain : ∀ i, s.array "levelTag" i = 1 → s.array "levelOpen" i = 0

def levelArrays : List String :=
  ["levelTag", "levelLeft", "levelRight", "levelOpen", "levelNext", "levelHead"]

def levelScalars : List String := ["result", "levelCount", "fuel"]

structure Extends (s t : State) : Prop where
  keep : ∀ i l, Den s i l → Den t i l
  arrays : ∀ a, a ∉ levelArrays → t.array a = s.array a
  scalars : ∀ x, x ∉ levelScalars → t.scalar x = s.scalar x
  fuel : t.scalar "fuel" ≤ s.scalar "fuel"

theorem Extends.refl (s) : Extends s s :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, Int.le_refl _⟩
theorem Extends.trans {s t u} (h : Extends s t) (k : Extends t u) : Extends s u :=
  ⟨fun i l d => k.keep i l (h.keep i l d), fun a m => (k.arrays a m).trans (h.arrays a m),
    fun a m => (k.scalars a m).trans (h.scalars a m), Int.le_trans k.fuel h.fuel⟩

theorem spend_spec {n s Q} (h0 : 0 ≤ s.scalar "fuel") (h1 : s.scalar "fuel" < 2 ^ 63)
    (h : 1 ≤ s.scalar "fuel" →
      Q 0 { s with scalar := set s.scalar "fuel" (s.scalar "fuel" - 1) }) :
    Runs program n "spend" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_spend) rfl rfl ?_
    have hw : wrap (s.scalar "fuel" - 1) = s.scalar "fuel" - 1 := wrap_small (by omega) (by omega)
    simp [f_spend, binary, hw]
    intro h2
    exact h (by omega)

inductive Shape (s : State) : Int → Int → Int → Level → Prop
  | zero {l r} : Shape s 1 l r .zero
  | succ {l r a} : Den s l a → Shape s 2 l r (.succ a)
  | max {l r a b} : Den s l a → Den s r b → Shape s 3 l r (.max a b)
  | imax {l r a b} : Den s l a → Den s r b → Shape s 4 l r (.imax a b)
  | param {r} {n : Nat} : Shape s 5 n r (.param n)

theorem Shape.den {s t i j k l L} (h : Shape s j k l L) (e : ∀ i l, Den s i l → Den t i l)
    (ht : t.array "levelTag" i = j) (hl : t.array "levelLeft" i = k)
    (hr : t.array "levelRight" i = l) : Den t i L := by
  cases h with
  | zero => exact .zero ht
  | succ a => exact .succ ht (hl ▸ e _ _ a)
  | max a b => exact .max ht (hl ▸ e _ _ a) (hr ▸ e _ _ b)
  | imax a b => exact .imax ht (hl ▸ e _ _ a) (hr ▸ e _ _ b)
  | param => exact .param ht hl

theorem Shape.tag_ne {s j k l L} (h : Shape s j k l L) : j ≠ 0 := by cases h <;> decide

theorem den_grow {s t : State} {c : Int} (h0 : s.array "levelTag" c = 0)
    (ht : ∀ i, i ≠ c → t.array "levelTag" i = s.array "levelTag" i)
    (hl : ∀ i, i ≠ c → t.array "levelLeft" i = s.array "levelLeft" i)
    (hr : ∀ i, i ≠ c → t.array "levelRight" i = s.array "levelRight" i) :
    ∀ i l, Den s i l → Den t i l := by
  intro i l h
  induction h with
  | @zero i h => exact .zero (by rw [ht i (by rintro rfl; omega)]; exact h)
  | @succ i a h _ ih =>
    have hi : i ≠ c := by rintro rfl; omega
    exact .succ ((ht i hi).trans h) (hl i hi ▸ ih)
  | @max i a b h _ _ iha ihb =>
    have hi : i ≠ c := by rintro rfl; omega
    exact .max ((ht i hi).trans h) (hl i hi ▸ iha) (hr i hi ▸ ihb)
  | @imax i a b h _ _ iha ihb =>
    have hi : i ≠ c := by rintro rfl; omega
    exact .imax ((ht i hi).trans h) (hl i hi ▸ iha) (hr i hi ▸ ihb)
  | @param i n h e =>
    have hi : i ≠ c := by rintro rfl; omega
    exact .param ((ht i hi).trans h) ((hl i hi).trans e)

theorem bits_or_one {a b : Int} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    bits (· ||| ·) a b ≤ 1 := by
  have x : a = 0 ∨ a = 1 := by omega
  have y : b = 0 ∨ b = 1 := by omega
  rcases x with rfl | rfl <;> rcases y with rfl | rfl <;> decide

theorem bits_or_zero {a b : Int} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : bits (· ||| ·) a b = 0) : a = 0 ∧ b = 0 := by
  have h' : (BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) = 0#64 :=
    BitVec.eq_of_toInt_eq (by simpa [bits] using h)
  obtain ⟨x, y⟩ := BitVec.or_eq_zero_iff.1 h'
  have hx := congrArg BitVec.toInt x
  have hy := congrArg BitVec.toInt y
  change wrap a = 0 at hx
  change wrap b = 0 at hy
  rw [wrap_small (by omega) (by omega)] at hx hy
  exact ⟨hx, hy⟩

theorem store_grow {s t : State} {j k l L} (hs : Store s) (sh : Shape s j k l L)
    (hc : t.scalar "levelCount" = s.scalar "levelCount" + 1)
    (ht : t.array "levelTag" = setAt (s.array "levelTag") (s.scalar "levelCount") j)
    (hl : t.array "levelLeft" = setAt (s.array "levelLeft") (s.scalar "levelCount") k)
    (hr : t.array "levelRight" = setAt (s.array "levelRight") (s.scalar "levelCount") l)
    (ho : ∃ o, 0 ≤ o ∧ o ≤ 1 ∧ (o = 0 → Closed L) ∧ (j = 1 → o = 0) ∧
      t.array "levelOpen" = setAt (s.array "levelOpen") (s.scalar "levelCount") o) :
    Store t ∧ (∀ i l, Den s i l → Den t i l) ∧ Den t (s.scalar "levelCount") L := by
  obtain ⟨o, o0, o1, oc, oz, ho⟩ := ho
  have h0 := hs.fresh _ (Int.le_refl _)
  have grow := den_grow (t := t) h0 (by intro i hi; simp [ht, setAt, hi])
    (by intro i hi; simp [hl, setAt, hi]) (by intro i hi; simp [hr, setAt, hi])
  have new : Den t (s.scalar "levelCount") L :=
    sh.den grow (by simp [ht, setAt]) (by simp [hl, setAt]) (by simp [hr, setAt])
  have c := hs.count
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, grow, new⟩
  · intro i hi
    have : i ≠ s.scalar "levelCount" := by omega
    simp only [ht, setAt, this, ite_false]
    exact hs.fresh i (by omega)
  · intro i hi
    by_cases e : i = s.scalar "levelCount"
    · subst e; exact ⟨L, new, by simpa [ho, setAt] using oc⟩
    · simp only [ht, setAt, e, ite_false] at hi
      obtain ⟨m, hm, hz⟩ := hs.den i hi
      exact ⟨m, grow _ _ hm, by simpa [ho, setAt, e] using hz⟩
  · intro i
    simp only [ho, setAt]
    split
    · exact ⟨o0, o1⟩
    · exact hs.opened i
  · have : s.array "levelTag" 1 = 1 := hs.zero
    have e : (1 : Int) ≠ s.scalar "levelCount" := by intro e; rw [← e] at h0; omega
    simpa [ht, setAt, e] using this
  · have e : (0 : Int) ≠ s.scalar "levelCount" := by omega
    simpa [ht, setAt, e] using hs.null
  · intro i
    simp only [ho, ht, setAt]
    split
    · exact oz
    · exact hs.plain i

theorem closed_of_open {s i l} (hs : Store s) (h : Den s i l) (o : s.array "levelOpen" i = 0) :
    Closed l := by
  obtain ⟨m, hm, hc⟩ := hs.den i h.tag_ne
  exact h.unique hm ▸ hc o

theorem grown {s : State} {j k l o h g L} {Q : Int → State → Prop} (hs : Store s)
    (sh : Shape s j k l L)
    (small : s.scalar "levelCount" < 67108864) (o0 : 0 ≤ o) (o1 : o ≤ 1) (oc : o = 0 → Closed L) (oz : j = 1 → o = 0)
    (q : ∀ t, Store t → Extends s t → t.scalar "fuel" = s.scalar "fuel" →
      Den t (t.scalar "result") L → Q 0 t) :
    Q 0 { scalar := set (set s.scalar "result" (s.scalar "levelCount")) "levelCount"
            (wrap (s.scalar "levelCount" + 1)),
          array := set (set (set (set (set (set s.array
            "levelTag" (setAt (s.array "levelTag") (s.scalar "levelCount") j))
            "levelLeft" (setAt (s.array "levelLeft") (s.scalar "levelCount") k))
            "levelRight" (setAt (s.array "levelRight") (s.scalar "levelCount") l))
            "levelOpen" (setAt (s.array "levelOpen") (s.scalar "levelCount") o))
            "levelNext" g) "levelHead" h } := by
  have c := hs.count
  have hw : wrap (s.scalar "levelCount" + 1) = s.scalar "levelCount" + 1 :=
    wrap_small (by omega) (by omega)
  generalize ht : State.mk _ _ = t
  have ts := congrArg State.scalar ht.symm
  have ta := congrArg State.array ht.symm
  simp only at ts ta
  obtain ⟨a, b, e⟩ := store_grow (t := t) hs sh
    (by simp [ts, hw]) (by simp [ta]) (by simp [ta]) (by simp [ta]) ⟨o, o0, o1, oc, oz, by simp [ta]⟩
  refine q _ a ⟨b, ?_, ?_, by simp [ts]⟩ (by simp [ts]) (by simpa [ts] using e)
  · intro x hx
    simp only [levelArrays, List.mem_cons, not_or] at hx
    simp [ta, set, hx]
  · intro x hx
    simp only [levelScalars, List.mem_cons, not_or] at hx
    simp [ts, set, hx]

theorem make_level_spec {n s j k l L Q} (hs : Store s) (sh : Shape s j k l L)
    (h : ∀ t, Store t → Extends s t → t.scalar "fuel" = s.scalar "fuel" →
      Den t (t.scalar "result") L → Q 0 t) :
    Runs program n "make_level" [j, k, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_make_level) rfl rfl ?_
    simp [f_make_level, binary]
    intro _ _
    refine wp_loop (fun f t => t = s ∧ f "tag" = j ∧ f "left" = k ∧ f "right" = l)
      (by simp) ?_
    rintro m f t _ ⟨rfl, hj, hk, hl⟩
    have hit : ∀ i, t.array "levelTag" i = j → t.array "levelLeft" i = k →
        t.array "levelRight" i = l → Q 0 { t with scalar := set t.scalar "result" i } := by
      intro i a b c
      have keep : ∀ x m, Den t x m → Den { t with scalar := set t.scalar "result" i } x m :=
        fun x m d => den_grow (t := { t with scalar := set t.scalar "result" i }) (c := t.scalar "levelCount") (hs.fresh _ (Int.le_refl _))
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ d
      refine h _ ⟨by simpa using hs.count, by simpa using hs.fresh, ?_, hs.opened, hs.zero, hs.null, hs.plain⟩
        ⟨keep, fun _ _ => rfl, ?_, by simp⟩ (by simp) ?_
      · intro x hx
        obtain ⟨m, hm, hc⟩ := hs.den x hx
        exact ⟨m, keep _ _ hm, hc⟩
      · intro x hx
        simp only [levelScalars, List.mem_cons, not_or] at hx
        simp [set, hx]
      · simpa using sh.den keep a b c
    have w : (program.width "levelTag").capacity = 67108864 := rfl
    have open1 := hs.opened k
    have open2 := hs.opened l
    simp [binary, hj, hk, hl, truth]
    refine ⟨?_, ?_⟩
    · intro _
      cases sh with
      | zero =>
        simp; intros; exact grown hs .zero (by omega) (by omega) (by omega) (fun _ => trivial) (by omega) h
      | param =>
        simp; intros; exact grown hs .param (by omega) (by omega) (by omega) (by omega) (by omega) h
      | succ a =>
        simp; intros
        exact grown hs (.succ a) (by omega) open1.1 open1.2 (fun e => by have z := closed_of_open hs a e; exact z) (by omega) h
      | max a b =>
        simp; intros
        exact grown hs (.max a b) (by omega) (by assumption) (bits_or_one open1 open2)
          (fun e => have z := bits_or_zero open1 open2 e
            ⟨closed_of_open hs a z.1, closed_of_open hs b z.2⟩) (by omega) h
      | imax a b =>
        simp; intros
        exact grown hs (.imax a b) (by omega) (by assumption) (bits_or_one open1 open2)
          (fun e => have z := bits_or_zero open1 open2 e
            ⟨closed_of_open hs a z.1, closed_of_open hs b z.2⟩) (by omega) h
    · intro _
      grind

end Lanoda.Shell
