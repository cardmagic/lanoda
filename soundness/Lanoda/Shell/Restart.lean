import Lanoda.Shell.Recursors
/-! A new start state after a change of the scalars that a normal step keeps. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The state with much more fuel. The proof uses it as the start of the loops of `check_recursors`. -/
def lavish (s : State) : State := { s with scalar := set s.scalar "fuel" (s.scalar "fuel" + 2 ^ 24) }

theorem lavish_cost (s : State) : cost (lavish s) = cost s + 2 ^ 56 := by
  simp only [cost, lavish, set_same, set_other _ (show "walkEpoch" ≠ "fuel" by decide)]; omega

theorem lavish_other {s : State} {x} (h : x ≠ "fuel") : (lavish s).scalar x = s.scalar x := set_other _ h

theorem lavish_up (s : State) : Grow s (lavish s) :=
  ⟨fun _ _ d => den_of_arrays (s := s) (t := lavish s) rfl d, by simp [lavish], by simp [lavish], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ =>
    Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [lavish, m]) ‹_›⟩

theorem lavish_down (s : State) : Grow (lavish s) s :=
  ⟨fun _ _ d => den_of_arrays (s := lavish s) (t := s) rfl d, by simp [lavish], by simp [lavish], fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ =>
    Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [lavish, m]) ‹_›⟩

theorem lavish_went {s base} (w : Inv R s) : Went R base (lavish s) s :=
  ⟨w, lavish_down s, fun _ _ => rfl, fun _ _ => rfl,
    fun x h => (lavish_other (by rintro rfl; revert h; decide)).symm, by rw [lavish_cost]; omega⟩

/-- The same stack opens the same context from a new start state. -/
theorem Opened.restart {R' : Setting} {base z Ts s t} (o : Opened R base z 0 Ts s) (w : Inv R' t) (g : Grow s t)
    (st : t.array "stack" = s.array "stack") (tp : t.scalar "stackTop" = s.scalar "stackTop") : Opened R' base (lavish t) 0 Ts t :=
  ⟨lavish_went w, ⟨fun i h => by rw [st]; exact g.holds (o.context.entry i h), o.context.range⟩, by rw [tp]; exact o.top⟩

/-- A constant that the kernel sees has a correct definition also in the start state. -/
theorem Defines.lavish {s} (d : Defines R s) : Defines R (lavish s) := by
  intro c v k
  obtain ⟨us, x, e, r⟩ := d c (by simpa [Visible, Shell.lavish] using v) k
  exact ⟨us, x, e.grow (lavish_up s) rfl rfl, r⟩

/-- A change of a scalar that only `check_recursors` uses. -/
theorem Inv.assign {s x} (w : Inv R s) (v : Int) (m : x ∈ ["motiveBase", "minorBase", "eliminationLevel"]) :
    Inv R { s with scalar := set s.scalar x v } ∧ Grow s { s with scalar := set s.scalar x v } := by
  have ne : ∀ y, y ∉ ["motiveBase", "minorBase", "eliminationLevel"] → (set s.scalar x v) y = s.scalar y := fun y q =>
    set_other _ (by rintro rfl; exact q m)
  obtain ⟨a, b, g⟩ := stores_keep (t := { s with scalar := set s.scalar x v }) w.core w.tables (fun _ _ => rfl)
    fun y q => ne y (by revert y; decide)
  have n := w.numbers
  refine ⟨w.regroup g a b (fun _ _ => rfl) (ne _ (by decide)) (fun c => by
      show _ ≤ set s.scalar x v "walkEpoch"; rw [ne _ (by decide)]; exact w.stamps c) ⟨?_, ?_, ?_, ?_⟩ ⟨fun _ _ => rfl, fun y q => ne y fun e => q ?_⟩, g⟩
  · show 0 ≤ set s.scalar x v "fuel"; rw [ne _ (by decide)]; exact n.fuel
  · show 0 ≤ set s.scalar x v "walkEpoch"; rw [ne _ (by decide)]; exact n.epoch
  · have : cost { s with scalar := set s.scalar x v } = cost s := by simp only [cost, ne "walkEpoch" (by decide), ne "fuel" (by decide)]
    rw [this]; exact n.cost
  · show 0 ≤ set s.scalar x v "stackTop" ∧ set s.scalar x v "stackTop" ≤ _; rw [ne _ (by decide)]; exact n.stack
  · clear q; revert e; revert y; decide

/-- The scalars that `check_recursors` changes. -/
def movedCounts : List String := ["currentStage", "motiveBase", "minorBase", "eliminationLevel"]

/-- The state `t` comes after the state `s` in the same group. -/
structure Since (s t : State) : Prop where
  grow : Grow s t
  arrays : ∀ a ∈ fixedNames, t.array a = s.array a
  scalars : ∀ x ∈ fixedCounts, x ∉ movedCounts → t.scalar x = s.scalar x

theorem Since.refl (s) : Since s s := ⟨.refl s, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Since.trans {s t u} (h : Since s t) (k : Since t u) : Since s u :=
  ⟨h.grow.trans k.grow, fun a m => (k.arrays a m).trans (h.arrays a m), fun x m n => (k.scalars x m n).trans (h.scalars x m n)⟩
theorem Since.lavish {s t} (h : Since s t) : Since s (lavish t) :=
  h.trans ⟨lavish_up t, fun _ _ => rfl, fun _ m _ => lavish_other (by rintro rfl; revert m; decide)⟩
theorem Went.since {base s t} (w : Went R base s t) : Since s t := ⟨w.grow, w.arrays, fun x m _ => w.scalars x m⟩
theorem Went.after {base s t} (w : Went R base (Shell.lavish s) t) : Since s t := (Since.refl s).lavish.trans w.since
theorem Since.assign {s x v} (g : Grow s { s with scalar := set s.scalar x v }) (m : x ∈ movedCounts) :
    Since s { s with scalar := set s.scalar x v } :=
  ⟨g, fun _ _ => rfl, fun y _ q => set_other _ (by rintro rfl; exact q m)⟩

/-- The facts after a change of a scalar that only `check_recursors` uses. -/
theorem Opened.assign {base z Ts u x} (o : Opened R base z 0 Ts u) (d : Defines R u) (v : Int) (m : x ∈ ["motiveBase", "minorBase", "eliminationLevel"]) :
    Since u { u with scalar := set u.scalar x v } ∧ Defines R { u with scalar := set u.scalar x v } ∧ cost { u with scalar := set u.scalar x v } = cost u ∧
      Opened R base (Shell.lavish { u with scalar := set u.scalar x v }) 0 Ts { u with scalar := set u.scalar x v } := by
  obtain ⟨w, g⟩ := o.went.inv.assign v m
  have ne : ∀ y, y ∉ ["motiveBase", "minorBase", "eliminationLevel"] → (set u.scalar x v) y = u.scalar y := fun y q =>
    set_other _ (by rintro rfl; exact q m)
  refine ⟨.assign g (by simp only [movedCounts]; exact .tail _ m), fun c q k => ?_, by simp only [cost, ne "walkEpoch" (by decide), ne "fuel" (by decide)],
    o.restart w g rfl (ne _ (by decide))⟩
  simp only [Visible, ne "currentDeclaration" (by decide), ne "currentStage" (by decide)] at q
  obtain ⟨us, y, e, r⟩ := d c q k
  exact ⟨us, y, e.grow g rfl rfl, r⟩

theorem Heads.since {s t Hs} (h : Heads s Hs) (w : Since s t) : Heads t Hs :=
  ⟨by rw [w.scalars _ (by decide) (by decide)]; exact h.count, h.few, fun k q => by rw [w.arrays _ (by decide)]; exact h.name k q,
    fun k q => by rw [w.arrays _ (by decide)]; exact w.grow.holds (h.head k q), h.closed⟩
end Lanoda.Shell
