import Lanoda.Shell.Expand
import Lanoda.Shell.Joinrec
/-! A change of the stage: more constants of the current declaration become visible. -/
namespace Lanoda.Shell
open Kernel
variable {R R' : Setting}

theorem stage_grow {R : Setting} {s} (w : Inv R s) (v : Int) : Grow s { s with scalar := set s.scalar "currentStage" v } :=
  (stores_keep (t := { s with scalar := set s.scalar "currentStage" v }) w.core w.tables (fun _ _ => rfl) fun y q => set_other _ (by rintro rfl; revert q; decide)).2.2

/-- The state `s` in the stage `v`. -/
def staged (s : State) (v : Int) : State := { s with scalar := set s.scalar "currentStage" v }

/-- No constant of the current declaration has a value. This is true for a group of inductive types. -/
def Valueless (s : State) : Prop := ∀ c, s.array "constantJob" c = s.scalar "currentDeclaration" →
  s.array "constantKind" c ≠ 2 ∧ s.array "constantKind" c ≠ 3

theorem Valueless.beyond {As Xs s t} (h : Valueless s) (b : Beyond As Xs s t) (a1 : "constantJob" ∉ As) (a2 : "constantKind" ∉ As)
    (a3 : "currentDeclaration" ∉ Xs) : Valueless t := by
  intro c q
  rw [b.arrays _ (by decide) a1, b.scalars _ (by decide) a3] at q
  rw [b.arrays _ (by decide) a2]
  exact h c q

/-- The larger theory `R'` keeps the reductions that the state `s` uses: the entries of the caches, and the definitions.
A condition for all terms would be false. In the smaller theory, `Equal` is true for each term without a type, such as a new constant. -/
structure Carried (R R' : Setting) (s : State) : Prop where
  reduced : ∀ a ∈ reducedNames, ∀ i t m, s.array a i ≠ 0 → Holds s i t → Holds s (s.array a i) m → R t m → R.able t →
    R' t m ∧ R'.able t
  defined : ∀ c us v, Visible s c → s.array "constantKind" c = 2 ∨ s.array "constantKind" c = 3 → Entry s "constantValue" c us v →
    ∀ ls m, Like m (v.instLevels (assign us ls)) → R (.const c ls) m → R' (.const c ls) m

/-- A constant with a value that is visible in the new stage was visible before. Thus the definitions stay correct. -/
theorem Defines.stage {s} (w : Inv R s) (d : Defines R s) (p : Valueless s) (more : Carried R R' s) (v : Int) : Defines R' (staged s v) := by
  intro c q k
  have g := stage_grow w v
  have old : Visible s c := by
    refine ⟨q.1, ?_⟩
    rcases q.2 with e | ⟨e, _⟩
    · exact .inl (by simpa [staged] using e)
    · exact absurd k (by have := p c (by simpa [staged] using e); simpa [staged] using this)
  obtain ⟨us, x, e, cl, r⟩ := d c old k
  exact ⟨us, x, e.grow g rfl rfl, cl, fun ls m l => more.defined c us x old k e ls m l (r ls m l)⟩

/-- The invariant stays true in the new stage, when the larger theory accepts the state. -/
theorem Inv.stage {s} (w : Inv R s) (more : Carried R R' s) (v : Int) (g : R'.good (staged s v)) : Inv R' (staged s v) := by
  obtain ⟨a, b, gr⟩ := stores_keep (t := staged s v) w.core w.tables (fun _ _ => rfl) fun y q => set_other _ (by rintro rfl; revert q; decide)
  have n := w.numbers
  have ec : cost (staged s v) = cost s := by simp [cost, staged]
  refine ⟨a, b, w.zeroed, by simpa [staged] using w.stamps, ⟨by simpa [staged] using n.fuel, by simpa [staged] using n.epoch, by rw [ec]; exact n.cost, by simpa [staged] using n.stack⟩,
    fun i q => ?_, fun x m i q => ?_, g, ?_⟩
  · obtain ⟨us, ls, x, m, e, l, h, k⟩ := w.unfolded i (by simpa [staged] using q)
    exact ⟨us, ls, x, m, e.grow gr rfl rfl, gr.lists l, gr.holds h, k⟩
  · obtain ⟨t, y, h, k, r, c⟩ := w.reduced x m i q
    have a := more.reduced x m i t y q h k r c.2
    exact ⟨t, y, gr.holds h, gr.holds k, a.1, c.1, a.2⟩
  · exact (gr.numerals w.numerals).1

/-- `Since` can change the stage, but no constant of the current declaration has a value. -/
theorem Defines.since {s t} (d : Defines R s) (p : Valueless s) (h : Since s t) : Defines R t := by
  intro c v k
  simp only [Visible, h.arrays "constantJob" (by decide), h.scalars "currentDeclaration" (by decide) (by decide)] at v
  rw [h.arrays "constantKind" (by decide)] at k
  have old : Visible s c := by
    refine ⟨v.1, ?_⟩
    rcases v.2 with e | ⟨e, _⟩
    · exact .inl e
    · exact absurd k (by have := p c e; omega)
  obtain ⟨us, x, e, r⟩ := d c old k
  exact ⟨us, x, e.grow h.grow (h.arrays _ (by decide)) (h.arrays _ (by decide)), r⟩

theorem Valueless.since {s t} (d : Valueless s) (h : Since s t) : Valueless t := by
  intro c q
  rw [h.arrays _ (by decide), h.scalars _ (by decide) (by decide)] at q
  rw [h.arrays _ (by decide)]
  exact d c q

/-- A new active universe parameter changes only the table of active parameters. -/
theorem Inv.activate {s large names} (w : Inv R s) (g : R.good (activated s large names)) : Inv R (activated s large names) := by
  have sc : (activated s large names).scalar = s.scalar := by unfold activated; split <;> rfl
  have ar : ∀ a, a ≠ "activeLevel" → (activated s large names).array a = s.array a := by
    intro a q; unfold activated; split
    · exact set_other _ q
    · rfl
  obtain ⟨a, b, gr⟩ := stores_keep (t := activated s large names) w.core w.tables (fun a m => ar a (by rintro rfl; revert m; decide)) fun y _ => congrFun sc y
  have n := w.numbers
  have ec : cost (activated s large names) = cost s := by simp only [cost, sc]
  refine ⟨a, b, fun i => by rw [ar _ (by decide)]; exact w.zeroed i, fun c => by rw [ar _ (by decide), sc]; exact w.stamps c,
    ⟨by rw [sc]; exact n.fuel, by rw [sc]; exact n.epoch, by rw [ec]; exact n.cost, by rw [sc]; exact n.stack⟩, fun i q => ?_, fun x m i q => ?_, g, (gr.numerals w.numerals).1⟩
  · rw [ar _ (by decide), sc] at q
    obtain ⟨us, ls, x, m, e, l, h, k⟩ := w.unfolded i q
    refine ⟨us, ls, x, m, ?_, ?_, ?_, k⟩
    · rw [ar "unfoldName" (by decide)]; exact e.grow gr (ar _ (by decide)) (ar _ (by decide))
    · rw [ar _ (by decide)]; exact gr.lists l
    · rw [ar _ (by decide)]; exact gr.holds h
  · have e := ar x (by rintro rfl; revert m; decide)
    rw [e] at q ⊢
    obtain ⟨t, y, h, k, r, c⟩ := w.reduced x m i q
    exact ⟨t, y, gr.holds h, gr.holds k, r, c⟩

theorem Defines.activate {s large names} (w : Inv R s) (d : Defines R s) : Defines R (activated s large names) := by
  have sc : (activated s large names).scalar = s.scalar := by unfold activated; split <;> rfl
  have ar : ∀ a, a ≠ "activeLevel" → (activated s large names).array a = s.array a := by
    intro a q; unfold activated; split
    · exact set_other _ q
    · rfl
  obtain ⟨_, _, gr⟩ := stores_keep (t := activated s large names) w.core w.tables (fun a m => ar a (by rintro rfl; revert m; decide)) fun y _ => congrFun sc y
  intro c v k
  simp only [Visible, ar "constantJob" (by decide), ar "constantStage" (by decide), sc] at v
  rw [ar "constantKind" (by decide)] at k
  obtain ⟨us, x, e, r⟩ := d c v k
  exact ⟨us, x, e.grow gr (ar _ (by decide)) (ar _ (by decide)), r⟩
end Lanoda.Shell
