import Lanoda.Shell.TermUniverses
namespace Lanoda.Shell
open Kernel

def begin (s : State) (base count level : Int) : State where
  scalar := set (set (set (set s.scalar "walkEpoch" (s.scalar "walkEpoch" + 1)) "walkBase" base)
    "walkCount" count) "walkLevel" level
  array := s.array

theorem begin_memo {s R b c l} (hs : Core s) (ht : Tables s)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch") :
    Memo R (begin s b c l) ∧ Grow s (begin s b c l) := by
  have g : Grow s (begin s b c l) :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := begin s b c l) rfl d, by simp [begin],
      by simp [begin], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  have lv : Store (begin s b c l) :=
    (((hs.levels.scalar (x := "walkEpoch") (by decide)).scalar (x := "walkBase")
      (by decide)).scalar (x := "walkCount") (by decide)).scalar (x := "walkLevel") (by decide)
  refine ⟨⟨hs.scalars lv (by simp [begin]) (by simp [begin]) rfl g.numerals,
    ⟨fun h => g.slot (ht.permanent h), fun h => g.slot (ht.head h),
      fun k a b => g.slot (ht.next k a (by simpa [begin] using b)),
      by simpa [begin] using ht.loading, by simpa [begin] using ht.base⟩, fun c h => ?_, fun c => ?_⟩, g⟩
  · have := stamps c
    simp [begin] at h
    omega
  · have := stamps c
    simp [begin]
    omega

/-- The stack holds the free variables `L, L + 1, ...` from `base`. -/
structure Frees (s : State) (base : Int) (L c : Nat) : Prop where
  first : c ≠ 0 → s.array "nodeLeft" (s.array "stack" base) = L
  range : 0 ≤ base ∧ base ≤ 2 ^ 40 ∧ L ≤ 2 ^ 40 ∧ c ≤ 2 ^ 40

/-- The real function `abstract` makes bound variables from free variables. -/
theorem abstract_spec {n s base i t} {L c : Nat} {Q : Int → State → Prop} (hs : Core s)
    (ht : Tables s) (hd : Holds s i t) (fr : Frees s base L c)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch")
    (ep : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62)
    (h : ∀ u, Kept s u →
      Holds u (u.scalar "result") (if c = 0 then t else t.bind L c 0) → Q 0 u) :
    Runs program n "abstract" [i, base, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_abstract) rfl rfl ?_
    have f := hs.of hd
    have ew : wrap (s.scalar "walkEpoch" + 1) = s.scalar "walkEpoch" + 1 :=
      wrap_small (by omega) (by omega)
    have still : t = (if c = 0 then t else t.bind L c 0) →
        Q 0 { s with scalar := set s.scalar "result" i } := fun e => by
      have k := kept_result (i := i) hs ht stamps
      exact h _ k (by simpa using e ▸ k.grow.holds hd)
    have high : (t.height : Int) ≤ 2 ^ 40 := by
      have := f.height; have := hd.live.2; have := ht.base; omega
    simp [f_abstract, binary, truth, ew, f.top]
    intros
    refine ⟨fun z => still ?_, fun _ => ⟨fun z => still (by simp [z]), fun z => ?_⟩⟩
    · split
      · rfl
      · exact (bind_low L c (by omega)).symm
    · intros
      rw [fr.first z]
      obtain ⟨w, g⟩ := begin_memo (b := base) (c := c) (l := L) (R := Binds L c) hs ht stamps
      have b : Binding (begin s base c L) L c :=
        ⟨by simp [begin], by simp [begin], by simp [begin]; have := fr.range; omega⟩
      refine abstract_walk_spec (k := 0) w b (g.holds hd) (by omega) fun u wu mu du => ?_
      refine h u ⟨wu.core, wu.tables, g.trans mu.grow, ⟨mu.outside.arrays, fun y hy => ?_⟩,
        wu.stamps, ?_⟩ (by simpa [z] using du)
      · simp only [List.mem_append, not_or, List.mem_cons] at hy
        rw [mu.outside.scalars y hy.1]
        simp [begin, set, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1]
      · rw [mu.outside.scalars _ (by decide)]
        simp [begin]
        omega

end Lanoda.Shell
