import Lanoda.Shell.LevelCompare
import Lanoda.Shell.TermInst
namespace Lanoda.Shell
open Kernel

/-- The level store after the kernel makes level 1, with some fuel. -/
def first : State where
  scalar := set (set (fun _ => 0) "levelCount" 2) "fuel" 1000
  array := set (fun _ _ => 0) "levelTag" fun i => if i = 1 then 1 else 0

theorem first_store : Store first := by
  refine ⟨by decide, ?_, ?_, fun _ => by simp [first, set], by simp [first, set],
    by simp [first, set], fun _ _ => by simp [first, set]⟩
  · intro i hi
    have : (2 : Int) ≤ i := by simpa [first, set] using hi
    have : i ≠ 1 := by omega
    simp [first, set, this]
  · intro i hi
    have e : i = 1 := by simpa [first, set] using hi
    subst e
    exact ⟨.zero, .zero (by simp [first, set]), fun _ => trivial⟩

theorem first_zeroed : Zeroed first := fun _ => by simp [first, set]
theorem first_cached : Cached first := fun _ h => by simp [first, set] at h

def verdict (build : List (String × List Int)) (i j : Int) : Option Int := do
  let s ← build.foldlM (fun s c => (call program 60 c.1 c.2 s).map (·.2)) first
  (call program 60 "equal_levels" [i, j] s).map (·.1)

/-- Levels 2 and 3 are parameters 1 and 2. Levels 4 and 5 are their two maxima. -/
def maxima : List (String × List Int) := [("make_level", [5, 1, 0]), ("make_level", [5, 2, 0]),
  ("level_maximum", [2, 3]), ("level_maximum", [3, 2])]

/-- Level 2 is `u`, level 4 is `imax 1 u` and level 5 is `max 1 u`. Levels 4 and 2 are equal. -/
def impredicative : List (String × List Int) := [("make_level", [5, 1, 0]), ("level_successor", [1]),
  ("level_impredicative", [3, 2]), ("level_maximum", [3, 2])]

/-- info: (some 0, some 1, some 1, some 0) -/
#guard_msgs in
#eval (verdict maxima 4 5, verdict maxima 2 3, verdict impredicative 4 5, verdict impredicative 4 2)

/-- The empty term store, while the kernel loads an export. -/
def empty : State where
  scalar := set (set (set first.scalar "nodeCount" 1) "pairCount" 1) "loading" 1
  array := first.array

theorem empty_core : Core empty := by
  have none : ∀ i, ¬Live empty i := fun i h => by
    have := h.1; have := h.2; simp [empty, set] at this; omega
  have nopair : ∀ i, ¬Paired empty i := fun i h => by
    have := h.1; have := h.2; simp [empty, set] at this; omega
  have levels := ((first_store.scalar (x := "nodeCount") (v := 1) (by decide)).scalar
    (x := "pairCount") (v := 1) (by decide)).scalar (x := "loading") (v := 1) (by decide)
  exact ⟨levels, by simp [empty], by simp [empty], fun i h => absurd h (none i),
    fun _ _ => by simp [empty, first, set], fun _ => .inl (by simp [empty, first, set]),
    fun i h => absurd h (nopair i)⟩

theorem empty_tables : Tables empty :=
  ⟨fun _ => .inl (by simp [empty, first, set]), fun _ => .inl (by simp [empty, first, set]),
    fun _ _ _ => .inl (by simp [empty, first, set]), fun _ _ => by simp [empty, first, set],
    by simp [empty, first, set]⟩

/-- Nodes 1 to 5 are `#0`, `#1`, `Prop`, `#0 #1` and `fun _ : Prop => #0 #1`. The program puts
`Prop` for the free variable of node 5. The result is `fun _ : Prop => #0 Prop`. -/
def substitution : Option (List Int) := do
  let s ← [("make_node", [1, 0, 0]), ("make_node", [1, 1, 0]), ("make_node", [2, 1, 0]),
    ("make_node", [4, 1, 2]), ("make_node", [5, 3, 4]), ("push", [3])].foldlM
      (fun s (c : String × List Int) => (call program 60 c.1 c.2 s).map (·.2)) empty
  let (_, s) ← call program 60 "instantiate" [5, 0, 1] s
  let node := s.scalar "result"
  let body := s.array "nodeRight" node
  return [s.array "nodeTag" node, s.array "nodeLeft" node, s.array "nodeTag" body,
    s.array "nodeLeft" body, s.array "nodeRight" body, s.array "nodeBound" node]

/-- info: some [5, 3, 4, 1, 3, 0] -/
#guard_msgs in
#eval substitution

end Lanoda.Shell
