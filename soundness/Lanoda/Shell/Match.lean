import Lanoda.Shell.Positive
/-! `match_family`: the kernel finds the family of a recursive field. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R}

theorem flagged_grow {v} (w : Inv R v) {x} (hx : x ∈ ["matchedFamily", "recursiveSeen", "reflexiveSeen"]) (k : Int) :
    Grow v { v with scalar := set v.scalar x k } := by
  have sc : ∀ y, y ≠ x → set v.scalar x k y = v.scalar y := fun y m => set_other _ m
  exact (stores_grow (t := { v with scalar := set v.scalar x k }) w.core w.tables (fun _ _ => rfl)
    (fun y m => sc y (by rintro rfl; simp at m hx; grind)) fun q => Unmoved.both ⟨fun _ _ => rfl, fun y m => sc y (by rintro rfl; simp at m hx; grind)⟩ q).2.2

theorem matched_grow {v} (w : Inv R v) (k : Int) : Grow v { v with scalar := set v.scalar "matchedFamily" k } := flagged_grow w (by simp) k

/-- The kernel sets a variable that no step reads. -/
theorem Opened.flagged {base z Ts v} (o : Opened R base z 0 Ts v) {x} (hx : x ∈ ["matchedFamily", "recursiveSeen", "reflexiveSeen"]) (k : Int) :
    Opened R base z 0 Ts { v with scalar := set v.scalar x k } := by
  have w := o.went.inv
  have sc : ∀ y, y ≠ x → set v.scalar x k y = v.scalar y := fun y m => set_other _ m
  have ne : ∀ y ∈ ["failureEpoch", "fuel", "walkEpoch", "stackTop"], y ≠ x := by
    rintro y m rfl
    simp at m hx; grind
  have e1 := sc "fuel" (ne _ (by simp))
  have e2 := sc "walkEpoch" (ne _ (by simp))
  have e3 := sc "stackTop" (ne _ (by simp))
  obtain ⟨c1, c2, c3⟩ := stores_grow (t := { v with scalar := set v.scalar x k }) w.core w.tables (fun _ _ => rfl)
    (fun y m => sc y (by rintro rfl; simp at m hx; grind)) fun q => Unmoved.both ⟨fun _ _ => rfl, fun y m => sc y (by rintro rfl; simp at m hx; grind)⟩ q
  have ec : cost { v with scalar := set v.scalar x k } = cost v := by simp only [cost, e1, e2]
  have num := w.numbers
  refine ⟨⟨w.regroup c3 c1 c2 (fun _ _ => rfl) (sc "failureEpoch" (ne _ (by simp))) (by simp only [e2]; exact w.stamps)
    ⟨by simp only [e1]; exact num.fuel, by simp only [e2]; exact num.epoch, by rw [ec]; exact num.cost, by simp only [e3]; exact num.stack⟩
    ⟨fun _ _ => rfl, fun y m => sc y (by rintro rfl; simp [workCounts] at m hx; grind)⟩, o.went.grow.trans c3, o.went.low, o.went.arrays,
    fun y m => (sc y (by rintro rfl; simp at hx; rcases hx with rfl | rfl | rfl <;> revert m <;> decide)).trans (o.went.scalars y m), by rw [ec]; exact o.went.cost⟩,
    ⟨fun i hi => c3.holds (o.context.entry i hi), o.context.range⟩, by simp only [e3]; exact o.top⟩

theorem Opened.matched {base z Ts v} (o : Opened R base z 0 Ts v) (k : Int) :
    Opened R base z 0 Ts { v with scalar := set v.scalar "matchedFamily" k } := o.flagged (by simp) k

/-- The term is the inductive type `c` with parameters `us` and indices `ws`. No index mentions the group. -/
structure Instance (z : State) (t : Term) (c : Int) (ls : List Level) (us ws : List Term) (p : Term) : Prop where
  whole : applied p ws = t
  head : applied (.const c ls) us = p
  kind : z.array "constantKind" c = 6
  parameters : (us.length : Int) = z.array "inductiveParameters" c
  indices : (ws.length : Int) = z.array "inductiveIndices" c
  positive : ∀ a ∈ ws, ¬a.Mentions (Current z)

/-- The table of families holds the terms `Hs`. -/
structure Heads (s : State) (Hs : List (Int × Term)) : Prop where
  count : s.scalar "familyCount" = Hs.length
  few : Hs.length ≤ 2 ^ 40
  name : ∀ k (h : k < Hs.length), s.array "familyName" k = Hs[k].1
  head : ∀ k (h : k < Hs.length), Holds s (s.array "familyHead" k) Hs[k].2
  closed : ∀ h ∈ Hs, Closes h.2

theorem Heads.went {Hs base s u} (h : Heads s Hs) (w : Went R base s u) : Heads u Hs :=
  ⟨by rw [w.scalars _ (by decide)]; exact h.count, h.few, fun k q => by rw [w.arrays _ (by decide)]; exact h.name k q,
    fun k q => by rw [w.arrays _ (by decide)]; exact w.grow.holds (h.head k q), h.closed⟩

/-- The real function `match_family`. With the result 1, the type is not a family that the kernel accepts. With the result 0, the term is an
`Instance` of an old family of the table, or `register_group` adds a new group. -/
theorem match_family_step {n base z Ts s i t Hs} {Q : Int → State → Prop} (he : ∀ m, EqualSpec T m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (hh : Heads z Hs) (paid : cost s + 2 ^ 17 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (hd : Holds s i t) (cl : Closes t)
    (narrow : ∀ c ls vs, applied (.const c ls) vs = t → z.array "constantKind" c = 6 →
      0 ≤ z.array "inductiveIndices" c ∧ z.array "inductiveIndices" c ≤ 65535)
    (pair : ∀ c ls us ws p, Instance z t c ls us ws p → ∀ h, (c, h) ∈ Hs → T.both p h)
    (no : ∀ v, Opened R base z 0 Ts v → cost v ≤ cost s + 2 ^ 17 → Q 1 v)
    (old : ∀ v c ls us ws p (k : Nat) h, Opened R base z 0 Ts v → cost v ≤ cost s + 2 ^ 17 → Grow s v → Instance z t c ls us ws p →
      Hs[k]? = some h → p = h.2 ∨ (h.1 = c ∧ T.same p h.2) → v.scalar "matchedFamily" = k → Q 0 v)
    (new : ∀ m v c ls us ws p j, Opened R base z 0 Ts v → cost v ≤ cost s + 2 ^ 17 → Grow s v → Instance z t c ls us ws p → Holds v j p →
      z.array "constantJob" c < z.scalar "currentDeclaration" → (p.top : Int) ≤ z.scalar "parameterCount" →
      Runs program m "register_group" [c, j] v fun _ x => Q 0 x) :
    Runs program n "match_family" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have w := o.went.inv
    refine runs_succ (k := f_match_family) rfl rfl ?_
    simp [f_match_family, binary, truth]
    refine head_of_spec w.core hd fun j m vs hj nm em => ?_
    have res : ∀ {v} (j : Int), Opened R base z 0 Ts v → Opened R base z 0 Ts { v with scalar := set v.scalar "result" j } := by
      intro v j a
      have q := soft_near a.went.inv.core a.went.inv.tables (near_result v j)
      have num := a.went.inv.numbers
      have ec : cost { v with scalar := set v.scalar "result" j } = cost v := by simp [cost]
      exact ⟨a.went.paid q ⟨by simpa using num.fuel, by simpa using num.epoch, by rw [ec]; exact num.cost, by simpa using num.stack⟩
        (fun _ _ => rfl) (by rw [ec]; exact a.went.cost), ⟨fun i hi => q.grow.holds (a.context.entry i hi), a.context.range⟩,
        by simpa using a.top⟩
    have cres : ∀ (v : State) (j : Int), cost { v with scalar := set v.scalar "result" j } = cost v := fun v j => by simp [cost]
    have o1 := res j o
    simp
    intro _ _
    refine ⟨fun tag => ?_, fun _ => no _ o1 (by rw [cres]; omega)⟩
    obtain ⟨ls, rfl, _⟩ := hj.const_of tag
    simp only at em ⊢
    generalize ec : s.array "nodeLeft" j = c at em ⊢
    intro _ _ _ _ _ _
    refine ⟨fun kind => ?_, fun _ => no _ o1 (by rw [cres]; omega)⟩
    have kz : z.array "constantKind" c = 6 := by rw [← o.went.arrays "constantKind" (by decide)]; exact kind
    obtain ⟨n0, n1⟩ := narrow c ls vs em kz
    have ei : s.array "inductiveIndices" c = z.array "inductiveIndices" c := by rw [o.went.arrays _ (by decide)]
    rw [ei]
    obtain ⟨N, eN⟩ := Int.eq_ofNat_of_zero_le n0
    rw [eN]
    have g1 := (soft_near w.core w.tables (near_result s j)).grow
    refine family_prefix_spec o1.went.inv.core.levels (g1.holds hd) (by omega) ⟨fun q => absurd q (by decide), fun _ => no _ o1 (by rw [cres]; omega)⟩
      fun jp p ws wl wt hp => ⟨fun _ => ?_, fun q => absurd rfl q⟩
    have o2 := res jp o1
    simp only [set_same]
    refine argument_count_spec hp (hp.height o2.went.inv.core o2.went.inv.tables) fun m' us nm' eu => ?_
    have o3 := res us.length o2
    have e := applied_append (h := m') ws us
    rw [eu, wt, ← em] at e
    obtain ⟨rfl, evs⟩ := applied_inj nm' rfl e
    simp
    intro _ _
    refine ⟨fun ep => ?_, fun _ => no _ o3 (by simp only [cost, set_other _ (show "walkEpoch" ≠ "result" by decide), set_other _ (show "fuel" ≠ "result" by decide)]; omega)⟩
    have hh3 := hh.went o3.went
    have hp3 := (soft_near o2.went.inv.core o2.went.inv.tables (near_result _ us.length)).grow.holds hp
    have hd3 := (soft_near o2.went.inv.core o2.went.inv.tables (near_result _ us.length)).grow.holds
      ((soft_near o1.went.inv.core o1.went.inv.tables (near_result _ jp)).grow.holds (g1.holds hd))
    have g3 := (g1.trans (soft_near o1.went.inv.core o1.went.inv.tables (near_result _ jp)).grow).trans
      (soft_near o2.went.inv.core o2.went.inv.tables (near_result _ us.length)).grow
    have cl' : Closes p := by rw [← wt] at cl; exact (closes_applied.1 cl).1
    have made : (∀ a ∈ ws, ¬a.Mentions (Current z)) → Instance z t c ls us ws p := fun q =>
      ⟨wt, eu, kz, by rw [← o3.went.arrays "inductiveParameters" (by decide)]; simpa using ep, by rw [eN, wl], q⟩
    have few : ws.length ≤ 65535 := by omega
    refine Wp.mono (wp_loop (fun g x => ∃ ws1 ws2, ws = ws2 ++ ws1 ∧ Holds x (g "term") (applied p ws1) ∧ g "count" = ws1.length ∧
      (∀ a ∈ ws2, ¬a.Mentions (Current z)) ∧ Opened R base z 0 Ts x ∧ cost x ≤ cost s + ws2.length ∧ g "prefix" = jp ∧ g "name" = c ∧
      Holds x jp p ∧ Grow s x)
      (Q := fun r g x => r = .next ∧ (∀ a ∈ ws, ¬a.Mentions (Current z)) ∧ Opened R base z 0 Ts x ∧ cost x ≤ cost s + 65535 ∧
        g "prefix" = jp ∧ g "name" = c ∧ Holds x jp p ∧ Grow s x)
      ⟨ws, [], rfl, by rw [wt]; simpa using hd3, by simp [wl], by simp, o3, by simp [cost], by simp, by simp, hp3, g3⟩ ?_)
      fun r g x ⟨er, pos, ox, cx, gp, gn, px, gx⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    · rintro k g x _ ⟨ws1, ws2, ew, ht, gc, pos, ox, cx, gp, gn, px, gx⟩
      have ll : ws.length = ws2.length + ws1.length := by rw [ew]; simp
      simp [binary, truth, gc]
      refine ⟨fun done => ?_, fun more => ?_⟩
      rotate_left
      · cases ws1 with
        | nil => simp at more
        | cons a ws1 =>
          have ht' : Holds x (g "term") (.app (applied p ws1) a) := ht
          have live := ht'.live
          obtain ⟨hl, hr⟩ : Holds x (x.array "nodeLeft" (g "term")) (applied p ws1) ∧ Holds x (x.array "nodeRight" (g "term")) a := by
            cases ht' with
            | app v e q1 q2 => exact ⟨q1, q2⟩
          intros
          refine occurs_step ox (by omega) zn hr fun r y oy gy cy ty my r3 => ?_
          intros
          rw [gy.node "nodeLeft" (by simp) _ live]
          simp only [List.length_cons] at ll
          refine ⟨ws1, ws2 ++ [a], by simp [ew], gy.holds hl, ?_, ?_, oy, by simp; omega, gp, gn, gy.holds px, gx.trans gy⟩
          · simp only [List.length_cons]
            rw [wrap_small (by omega) (by omega)]; omega
          · intro b hb
            rcases List.mem_append.1 hb with q | q
            · exact pos b q
            · simp at q; subst q; exact fun q => r3 (my.2 q)
      · have : ws1 = [] := by cases ws1 with
          | nil => rfl
          | cons a l => simp at done
        subst this
        exact ⟨by simpa [ew] using pos, ox, by omega, gp, gn, px, gx⟩
    have ins := made pos
    have hx := hh.went ox.went
    refine Wp.mono (wp_loop (fun g y => y = x ∧ 0 ≤ g "index" ∧ g "prefix" = jp ∧ g "name" = c)
      (Q := fun r g y => (∃ k : Nat, ∃ h, r = .ret 0 ∧ Hs[k]? = some h ∧ p = h.2 ∧ y = { x with scalar := set x.scalar "matchedFamily" k }) ∨
        (r = .next ∧ y = x ∧ g "prefix" = jp ∧ g "name" = c))
      ⟨rfl, by simp, by simpa using gp, by simpa using gn⟩ ?_) ?_
    · rintro k g y _ ⟨rfl, i0, gp, gn⟩
      simp [binary, truth, hx.count]
      refine ⟨fun _ => ⟨gp, gn⟩, fun more => ?_⟩
      obtain ⟨m, em⟩ : ∃ m : Nat, g "index" = (m : Int) := Int.eq_ofNat_of_zero_le i0
      have lm : m < Hs.length := by omega
      have fw := hx.few
      intro _ _
      refine ⟨fun eq => ?_, fun _ => ⟨by rw [wrap_small (by omega) (by omega)]; omega, gp, gn⟩⟩
      have := hx.head m lm
      rw [em] at eq
      rw [eq, gp] at this
      exact ⟨m, Hs[m].1, Hs[m].2, by simp [lm], px.unique this, by rw [em]⟩
    rintro r g y (⟨k, h, rfl, hk, ph, rfl⟩ | ⟨rfl, rfl, gp, gn⟩)
    · refine ⟨fun q => by simp at q, fun _ => ?_⟩
      exact old _ c ls us ws p k h (ox.matched k) (by simp [cost] at *; omega) (gx.trans (matched_grow ox.went.inv k)) ins hk (.inl ph) (by simp)
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    refine Wp.mono (wp_loop (fun g u => Opened R base z 0 Ts u ∧ cost u ≤ cost s + 65535 ∧ (Holds u jp p ∧ Grow s u) ∧ 0 ≤ g "index" ∧ g "prefix" = jp ∧
        g "name" = c)
      (Q := fun r g u => (r = .ret 0 ∧ Q 0 u) ∨
        (r = .next ∧ Opened R base z 0 Ts u ∧ cost u ≤ cost s + 65535 ∧ (Holds u jp p ∧ Grow s u) ∧ g "prefix" = jp ∧ g "name" = c))
      ⟨ox, cx, ⟨px, gx⟩, by simp, by simpa using gp, by simpa using gn⟩ ?_) ?_
    · rintro m g u _ ⟨ou, cu, ⟨pu, gu⟩, i0, gp, gn⟩
      have hu := hh.went ou.went
      simp [binary, truth, hu.count]
      refine ⟨fun _ => ⟨ou, cu, ⟨pu, gu⟩, gp, gn⟩, fun more => ?_⟩
      obtain ⟨k, ek⟩ : ∃ k : Nat, g "index" = (k : Int) := Int.eq_ofNat_of_zero_le i0
      have lk : k < Hs.length := by omega
      have fw := hu.few
      have next : 0 ≤ wrap (g "index" + 1) := by rw [wrap_small (by omega) (by omega)]; omega
      intro _ _
      refine ⟨fun same => ?_, fun _ => ⟨ou, cu, ⟨pu, gu⟩, next, gp, gn⟩⟩
      intro _ _
      have nk := hu.name k lk
      have hk := hu.head k lk
      rw [ek] at same ⊢
      rw [nk, gn] at same
      rw [gp]
      have mem : (c, Hs[k].2) ∈ Hs := by rw [← same]; exact List.getElem_mem lk
      refine he m ou.went.inv (dz.went ou.went) pu hk cl' (hu.closed _ (List.getElem_mem lk)) (pair c ls us ws p ins _ mem) fun r x wx tx eq => ?_
      have ox := ou.later wx (Int.le_refl _) tx
      have cx := wx.cost
      refine ⟨fun r0 => ?_, fun _ => ⟨ox, by omega, ⟨wx.grow.holds pu, gu.trans wx.grow⟩, by rw [← ek]; exact next, by first | exact gp | rfl, gn⟩⟩
      exact old _ c ls us ws p k Hs[k] (ox.matched k) (by simp [cost] at *; omega) ((gu.trans wx.grow).trans (matched_grow ox.went.inv k)) ins (by simp [lk]) (.inr ⟨same, eq r0⟩) (by simp)
    rintro r g u (⟨rfl, q⟩ | ⟨rfl, ou, cu, ⟨pu, gu⟩, gp, gn⟩)
    · exact ⟨fun q => by simp at q, fun _ => q⟩
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    rw [gn, gp, ou.went.arrays "constantJob" (by decide), ou.went.scalars "currentDeclaration" (by decide),
      ou.went.scalars "parameterCount" (by decide)]
    have top : u.array "nodeFree" jp = p.top := by
      obtain ⟨m, hm, f⟩ := ou.went.inv.core.facts jp pu.live
      rw [hm.unique pu] at f; exact f.top
    rw [top]
    intro _ _
    refine ⟨fun early => ?_, fun _ => no _ ou (by omega)⟩
    intro _ _
    exact ⟨fun low => new n u c ls us ws p jp ou (by omega) gu ins pu early low, fun _ => no _ ou (by omega)⟩
end Lanoda.Shell
