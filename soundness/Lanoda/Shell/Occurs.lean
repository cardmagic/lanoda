import Lanoda.Shell.Pinned
/-! `occurs`: the test that a term contains a constant of the current declaration. -/
namespace Lanoda.Shell
open Kernel

/-- A constant of the current declaration. -/
def Current (s : State) (c : Int) : Prop := s.array "constantJob" c = s.scalar "currentDeclaration"

/-- The term contains a constant for which `P` holds. The type of a free variable does not count. -/
def Term.Mentions (P : Int → Prop) : Term → Prop
  | .const c _ => P c
  | .app f a | .lam f a | .pi f a => f.Mentions P ∨ a.Mentions P
  | .letE t v b => t.Mentions P ∨ v.Mentions P ∨ b.Mentions P
  | .proj c _ e => e.Mentions P ∨ P c
  | _ => False

def scanNames : List String := ["walkStamp", "walkKey", "walkOffset", "walkResult"]

/-- The state `v` during the walk. Only the memo tables of the walk differ from `b`, and each entry is correct. -/
structure Scan (b v : State) : Prop where
  arrays : ∀ a, a ∉ scanNames → v.array a = b.array a
  scalars : v.scalar = b.scalar
  memo : ∀ j t, v.array "walkStamp" j = b.scalar "walkEpoch" → Holds b (v.array "walkKey" j) t →
    (v.array "walkResult" j = 1 ↔ t.Mentions (Current b))
  stamps : ∀ j, v.array "walkStamp" j ≤ b.scalar "walkEpoch"

/-- The state after the walk saves a result. -/
def scanned (b v : State) (j e i r : Int) : State where
  scalar := b.scalar
  array := set (set (set (set v.array "walkStamp" (setAt (v.array "walkStamp") j e))
    "walkKey" (setAt (v.array "walkKey") j i)) "walkOffset" (setAt (v.array "walkOffset") j 0))
    "walkResult" (setAt (v.array "walkResult") j r)

theorem Scan.save {b v : State} (h : Scan b v) {j i r t} (hi : Holds b i t) (q : r = 1 ↔ t.Mentions (Current b)) :
    Scan b (scanned b v j (b.scalar "walkEpoch") i r) := by
  refine ⟨fun a m => ?_, rfl, fun k t' => ?_, fun k => ?_⟩
  · simp only [scanNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at m
    simp [scanned, m, h.arrays a (by simpa [scanNames] using m)]
  · by_cases l : k = j
    · subst l
      simp [scanned, setAt]
      intro hk
      rw [hk.unique hi]; exact q
    · simpa [scanned, setAt, l] using h.memo k t'
  · by_cases l : k = j
    · subst l; simp [scanned, setAt]
    · simpa [scanned, setAt, l] using h.stamps k

set_option hygiene false in
macro "scan" : tactic => `(tactic| repeat' first
  | (refine (ih (by assumption) (by assumption)).mono fun r u w => ?_
     have hu := w.1
     have hr := w.2
     clear w
     try simp only [hu.arrays "nodeRight" (by decide), hu.arrays "pairFirst" (by decide), hu.arrays "pairSecond" (by decide),
       hu.arrays "constantJob" (by decide), hu.scalars])
  | exact Scan.save (by assumption) hi' (by simp_all [Term.Mentions, Current])
  | assumption
  | exact (hit (by assumption) (by assumption)).1 (by assumption)
  | exact absurd ((hit (by assumption) (by assumption)).2 (by assumption)) (by assumption)
  | refine And.intro ?_ ?_
  | intro _
  | (simp_all [Term.Mentions, Current]; done))

set_option maxHeartbeats 8000000 in
theorem occurs_walk_scan (b : State) : ∀ (n : Nat) {i t v}, Holds b i t → Scan b v →
    Runs program n "occurs_walk" [i] v fun r u => Scan b u ∧ (r = 0 ↔ t.Mentions (Current b)) := by
  intro n
  induction n with
  | zero => intros; exact runs_zero
  | succ n ih =>
    intro i t v hi hv
    refine runs_succ (k := f_occurs_walk) rfl rfl ?_
    simp [f_occurs_walk, binary, truth]
    have ar : ∀ a, a ∉ scanNames → v.array a = b.array a := hv.arrays
    have memo := hv.memo (bits (fun x1 x2 => x1 &&& x2) (wrap (i * 5)) 1048575)
    generalize bits (fun x1 x2 => x1 &&& x2) (wrap (i * 5)) 1048575 = slot at memo ⊢
    rw [ar "nodeTag" (by decide), ar "constantJob" (by decide), ar "nodeLeft" (by decide), hv.scalars]
    have tag : bits (fun x1 x2 => x1 &&& x2) (b.array "nodeTag" i) 15 = tagOf b i := rfl
    rw [tag]
    have hi' := hi
    have hit : v.array "walkStamp" slot = b.scalar "walkEpoch" → v.array "walkKey" slot = i →
        (v.array "walkResult" slot = 1 ↔ t.Mentions (Current b)) := fun a c => memo t a (c ▸ hi)
    clear memo
    cases hi with
    | const _ e x _ =>
      simp only [e]
      simp [Term.Mentions, Current, x]
      intros
      exact ⟨fun e => ⟨hv, e⟩, fun e => ⟨hv, e⟩⟩
    | var _ e | sort _ e | natural _ e | text _ e | free _ e => simp [e, Term.Mentions]; intros; exact hv
    | app _ e x y | lam _ e x y | pi _ e x y =>
      simp only [e]
      simp
      scan
    | letE _ e p x y z =>
      simp only [e]
      simp
      scan
    | proj _ e p x f _ _ =>
      simp only [e]
      simp
      scan

/-- The real function `occurs`. It gives 0 when the term contains a constant of the current declaration. Only the memo
tables, the walk number, and nothing else change. -/
theorem occurs_spec {n i t s} (hi : Holds s i t) (core : Core s) (tables : Tables s) (num : Numerals s)
    (old : ∀ j, s.array "walkStamp" j ≤ s.scalar "walkEpoch") (small : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62) :
    Runs program n "occurs" [i] s fun r u => Outside scanNames ["walkEpoch"] s u ∧ u.scalar "walkEpoch" = s.scalar "walkEpoch" + 1 ∧
      (∀ j, u.array "walkStamp" j ≤ u.scalar "walkEpoch") ∧ (r = 0 ↔ t.Mentions (Current s)) := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_occurs) rfl rfl ?_
    simp [f_occurs, binary, truth]
    rw [wrap_small (by omega) (by omega)]
    obtain ⟨_, _, g⟩ := stores_grow (t := { s with scalar := set s.scalar "walkEpoch" (s.scalar "walkEpoch" + 1) }) core tables
      (fun _ _ => rfl) (fun x q => set_other _ (by revert x; decide)) fun h => Unmoved.both (.apart (as := []) (cs := ["walkEpoch"]) (fun _ _ => rfl) fun x m => set_other _ (by simpa using m)) h
    refine (occurs_walk_scan _ n (g.holds hi) ⟨fun _ _ => rfl, rfl, fun j t e => ?_, fun j => by have := old j; simp; omega⟩).mono fun r u w => ?_
    · have := old j
      simp at e
      omega
    · obtain ⟨a, b⟩ := w
      have o : Outside scanNames ["walkEpoch"] s u := ⟨a.arrays, fun x m => by
        rw [a.scalars]; exact set_other _ (by simpa using m)⟩
      have e : u.scalar "walkEpoch" = s.scalar "walkEpoch" + 1 := by rw [a.scalars]; simp
      have c : Current { s with scalar := set s.scalar "walkEpoch" (s.scalar "walkEpoch" + 1) } = Current s := by
        funext x; simp [Current]
      rw [c] at b
      have st : ∀ j, u.array "walkStamp" j ≤ u.scalar "walkEpoch" := fun j => by rw [a.scalars]; exact a.stamps j
      exact ⟨fun z => ⟨o, e, st, b.1 z⟩, fun z => ⟨o, e, st, fun q => z (b.2 q)⟩⟩

end Lanoda.Shell
