import Lanoda.Shell.Members
/-! `eliminates_to_sorts`: the test that a family can eliminate into each universe. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R}

/-- The kernel opens the binders `Fs` of `t` with no reduction. -/
inductive Binders (L : Nat) (t : Term) : List Term → Term → Prop
  | nil : Binders L t [] t
  | snoc {Fs D b} : Binders L t Fs (.pi D b) → Binders L t (Fs ++ [D]) (b.fill [.free (L + Fs.length) D] 0)

/-- The loop of `open_fields`. The function `eliminates_to_sorts` has the same loop. -/
def openLoop : Stmt := match dropParts 3 f_open_fields.body with
  | .seq l _ => l
  | _ => .skip

theorem open_loop {n base z s Ps t} {f : Frame} (o : Opened R base z 0 Ps s) (pb : z.scalar "parameterBase" = base)
    (paid : cost s + 2 ^ 17 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (few : Ps.length ≤ 65535) (hd : Holds s (f "type") t) (cl : Closes t) :
    Wp program n openLoop f s fun r g x => r = .next ∧ (∀ y, y ≠ "type" → g y = f y) ∧ (∀ D b, ¬Holds x (g "type") (.pi D b)) ∧
      ∃ Fs, Opened R base z 0 (Ps ++ Fs) x ∧ cost x ≤ cost s + Fs.length ∧ Grow s x ∧ (Ps ++ Fs).length ≤ 65535 ∧ ∃ m, Holds x (g "type") m ∧
        Closes m ∧ Binders Ps.length t Fs m := by
  simp only [openLoop, dropParts, f_open_fields]
  refine wp_loop (fun g x => (∀ y, y ≠ "type" → g y = f y) ∧
      ∃ Fs, Opened R base z 0 (Ps ++ Fs) x ∧ cost x ≤ cost s + Fs.length ∧ Grow s x ∧ (Ps ++ Fs).length ≤ 65535 ∧ ∃ m, Holds x (g "type") m ∧
        Closes m ∧ Binders Ps.length t Fs m)
    ⟨fun _ _ => rfl, [], by simpa using o, by simp, .refl s, by simpa using few, t, hd, cl, .nil⟩ ?_
  rintro k g x _ ⟨keep, Fs, ox, cx, gx, fw, m, hx, cm, bi⟩
  have ln : (Ps ++ Fs).length = Ps.length + Fs.length := by simp
  simp [binary, truth]
  intros
  refine ⟨fun tag => ⟨keep, fun D b q => tag (by cases q with | pi _ t _ _ => exact t), Fs, ox, cx, gx, by simpa using fw, m, hx, cm, bi⟩, fun tag => ?_⟩
  obtain ⟨D, b, rfl, dD, db⟩ := hx.pi_parts tag
  have live := hx.live
  intros
  refine push_local_step ox (by rw [ox.went.scalars _ (by decide), pb]) dD fun q oq gq cq fq => ?_
  have qn := oq.went.inv.numbers.stack
  have liveq := gq.right live
  have qt := oq.top
  have qr := oq.context.range
  simp only [List.length_append, List.length_singleton] at fq qt
  intros
  rw [wrap_small (by omega) (by omega)]
  refine last_step oq (by omega) zn (by rw [liveq]; exact gq.holds db) fun p op gp cp hp => ?_
  rw [Nat.zero_add] at hp
  refine ⟨fun y q => by simp [set_other _ q, keep y q], Fs ++ [D], by simpa using op, by simp; omega,
    (gx.trans gq).trans gp, by simp; omega, b.fill [.free (Ps ++ Fs).length D] 0, by simpa using hp, ?_, ?_⟩
  · simp only [Closes, Term.bound] at cm
    exact Nat.le_zero.1 (fill_bound (by simp [Term.bound]) b 0 (by simp; omega))
  · rw [ln]; exact bi.snoc
/-- The kernel can write the type `D` as a proposition. -/
def Prop0 (T : Typing R) (D : Term) : Prop := ∃ l : Level, T.typed 0 D (.sort l) ∧ l.Equiv .zero

/-- The field `i` is a proposition, or it is an index of the result `m`. -/
def Seen (T : Typing R) (L : Nat) (Fs : List Term) (m : Term) (count : Nat) (i : Nat) (h : i < Fs.length) : Prop :=
  Prop0 T Fs[i] ∨ ∃ p ws, applied p ws = m ∧ ws.length ≤ count ∧ .free (L + i) Fs[i] ∈ ws

/-- Why a group can eliminate into each universe. -/
inductive Large (T : Typing R) (s : State) (L : Nat) (l0 : Level) (Hs : List (Int × Term)) : Prop
  | relevant : (∀ v, l0.eval v ≠ 0) → Large T s L l0 Hs
  | empty {c h} : Hs = [(c, h)] → s.array "inductiveConstructorCount" c = 0 → Large T s L l0 Hs
  | single {c ls us ns t a m0 Fs m} {count : Nat} : Hs = [(c, applied (.const c ls) us)] → s.array "inductiveConstructorCount" c = 1 →
      Entry s "constantType" (s.array "constructorList" (s.array "inductiveConstructorStart" c)) ns t →
      Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders L m0 Fs m → (∀ D b, m ≠ .pi D b) →
      s.array "inductiveIndices" c = count → (∀ i h, Seen T L Fs m count i h) → Large T s L l0 Hs

/-- The real function `eliminates_to_sorts`. -/
theorem eliminates_step (P : Comparing R) {n base s Ps Hs c ls us l0} {count : Nat} {Q : Int → State → Prop}
    (hi : ∀ m, InferSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m)
    (o : Opened R base s 0 Ps s) (df : Defines R s) (hh : Heads s Hs) (hk : Hs[0]? = some (c, applied (.const c ls) us))
    (pc : s.array "inductiveParameters" c = us.length) (few : us.length ≤ 65535) (fewer : Ps.length ≤ 65535)
    (pb : s.scalar "parameterBase" = base) (dl : Den s (s.scalar "familyLevel") l0) (one : Den s (s.scalar "oneLevel") (.succ .zero))
    (room : cost s + 2 ^ 32 ≤ 2 ^ 61) (nc : 0 ≤ s.array "inductiveConstructorCount" c)
    (ic : s.array "inductiveIndices" c = count) (small : count ≤ 65535)
    (entry : s.array "inductiveConstructorCount" c = 1 → ∃ ns t,
      Entry s "constantType" (s.array "constructorList" (s.array "inductiveConstructorStart" c)) ns t ∧
      ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0 ∧
        (∀ Fs m, Binders Ps.length m0 Fs m → (∀ D ∈ Fs, Closes D ∧ T.ready 0 D) ∧
          ((∀ D b, m ≠ .pi D b) → ∃ p ws, applied p ws = m ∧ ws.length = count)))
    (no : ∀ v, Opened R base (rich s) 0 Ps v → Q 1 v)
    (yes : ∀ v, Opened R base (rich s) 0 Ps v → Large T s Ps.length l0 Hs → Q 0 v) :
    Runs program n "eliminates_to_sorts" [] s Q := by
  have w := o.went.inv
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_eliminates_to_sorts) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have e1 := hh.name 0 lk
    rw [ek] at e1
    simp only [Int.ofNat_zero] at e1
    have num := w.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n4 := num.stack
    have ot := o.top
    have rc := rich_cost s
    have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
    have oz : Opened R base (rich s) 0 Ps s := ⟨rich_went w, o.context, o.top⟩
    have rb : (rich s).scalar "parameterBase" = base := by rw [← pb]; simp [rich]
    simp [f_eliminates_to_sorts, binary, truth, e1]
    intro _
    refine level_never_zero_spec w.core.levels w.zeroed one dl n1 (by omega) fun r u au nz => ?_
    have wu := w.compared (base := s.scalar "stackTop") P (compared_of_after (P.cached w.good) au)
    have ou := oz.later wu (Int.le_refl _) (au.ext.scalars _ (by decide))
    have hu := hh.went wu
    have uc := wu.cost
    refine ⟨fun r0 => yes u ou (.relevant (nz r0)), fun _ => ⟨fun _ => no u ou, fun one' => ?_⟩⟩
    have single : Hs = [(c, applied (.const c ls) us)] := by
      have := hu.count
      rw [one'] at this
      have : Hs.length = 1 := by omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 this
      simpa using ek
    intro _ _
    simp only [wu.arrays "inductiveConstructorCount" (by decide), wu.arrays "inductiveConstructorStart" (by decide),
      wu.arrays "constructorList" (by decide)]
    refine ⟨fun le _ _ => ⟨fun z => yes u ou (.empty single z), fun nz' => ?_⟩, fun _ => no u ou⟩
    have c1 : s.array "inductiveConstructorCount" c = 1 := by omega
    obtain ⟨ns, t, en, ready⟩ := entry c1
    intro _ _ _ _
    refine family_member_step (fam := 0) ou (by omega) (by omega) hu hk (by rw [wu.arrays _ (by decide)]; exact pc) few
      (en.grow wu.grow (wu.arrays _ (by decide)) (wu.arrays _ (by decide))) fun x a m0 ox gx cx lk' st hx => ?_
    obtain ⟨cm, rest⟩ := ready a m0 lk' st
    have loop := fun (f : Frame) hd => open_loop (f := f) (n := n) (t := m0) ox rb (by omega) (by omega) fewer hd cm
    simp only [openLoop, dropParts, f_open_fields] at loop
    refine (loop _ (by simpa using hx)).mono fun r g y ⟨er, keep, tag, Fs, oy, cy, gy, fw, m, hy, cm, bi⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have np : ∀ D b, m ≠ .pi D b := fun D b q => tag D b (q ▸ hy)
    obtain ⟨rf, sh⟩ := rest Fs m bi
    have gb : g "base" = s.scalar "stackTop" := by rw [keep _ (by decide)]; simp
    have gf : g "family" = c := by rw [keep _ (by decide)]; simp
    have gv : g "verdict" = 1 := by rw [keep _ (by decide)]; simp
    simp only [List.length_append] at fw
    rw [gb]
    have oty := oy.top
    have orr := oy.context.range
    simp only [List.length_append] at oty orr
    have small' : (count : Int) ≤ 65535 := by omega
    refine Wp.mono (wp_loop (fun f v => (∀ x ∈ ["base", "type", "family"], f x = g x) ∧ Opened R base (rich s) 0 (Ps ++ Fs) v ∧ Grow y v ∧
        ∃ i : Nat, i ≤ Fs.length ∧ f "index" = s.scalar "stackTop" + i ∧
          (f "verdict" = 1 → ∀ j (h : j < Fs.length), j < i → Seen T Ps.length Fs m count j h))
      (Q := fun r f v => r = .next ∧ f "base" = g "base" ∧ Opened R base (rich s) 0 (Ps ++ Fs) v ∧
          (f "verdict" = 1 → ∀ j (h : j < Fs.length), Seen T Ps.length Fs m count j h))
      ⟨by simp, oy, .refl y, 0, by omega, by simp, fun _ j _ q => absurd q (by omega)⟩ ?_) ?_
    rotate_left
    · rintro r f v ⟨er, fb, ov, all⟩
      refine ⟨fun _ => ?_, fun q => absurd er q⟩
      rw [fb, gb]
      have back := ov.restore ot
      exact ⟨fun ve => yes _ back (.single single c1 en lk' st bi np ic (all ve)), fun _ => no _ back⟩
    rintro k f v _ ⟨kf, ov, gv', i, le, fi, all⟩
    have fb := kf "base" (by simp)
    have ft := kf "type" (by simp)
    have ff := kf "family" (by simp)
    have ovt := ov.top
    simp only [List.length_append] at ovt
    simp [binary, truth, fi]
    refine ⟨fun done => ⟨fb, ov, fun ve j h => all ve j h (by omega)⟩, fun more => ?_⟩
    have li : i < Fs.length := by omega
    have hv := ov.context.entry (Ps.length + i) (by simp; omega)
    rw [show base + ((Ps.length + i : Nat) : Int) = s.scalar "stackTop" + i by omega] at hv
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at hv
    have hD : Holds v (v.array "nodeRight" (v.array "stack" (s.scalar "stackTop" + i))) Fs[i] := by
      cases hv with
      | free _ _ _ q => exact q
    obtain ⟨cD, rD⟩ := rf Fs[i] (List.getElem_mem li)
    have wk : wrap (s.scalar "stackTop" + i + 1) = s.scalar "stackTop" + (i + 1 : Nat) := by rw [wrap_small (by omega) (by omega)]; omega
    have more' : ∀ (e : f "verdict" = 1), Seen T Ps.length Fs m count i li → ∀ j (h : j < Fs.length), j < i + 1 → Seen T Ps.length Fs m count j h := by
      intro e se j h l
      by_cases q : j = i
      · subst q; exact se
      · exact all e j h (by omega)
    rw [tests_not]
    simp
    rw [fi]
    intros
    refine is_proposition_step P T (fun m _ => hi m) (fun m _ => hf m) ov.went.inv ((df.rich).went ov.went) hD cD rD fun r x wx tx pr => ?_
    have ox := ov.later wx (Int.le_refl _) tx
    refine ⟨fun _ => ?_, fun r0 => ⟨⟨fb, ft, ff⟩, ox, gv'.trans wx.grow, i + 1, by omega, wk, fun e => more' e (.inl (pr r0))⟩⟩
    rw [tests_not]
    simp
    rw [ft, ff, gf, fi, ox.went.arrays "inductiveIndices" (by decide), show (rich s).array "inductiveIndices" c = count from ic]
    have hx' := ox.context.entry (Ps.length + i) (by simp; omega)
    rw [show base + ((Ps.length + i : Nat) : Int) = s.scalar "stackTop" + i by omega] at hx'
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Nat.zero_add] at hx'
    intros
    refine result_has_index_spec ((gv'.trans wx.grow).holds hy) hx' (by omega)
      ⟨fun _ => ⟨⟨fb, rfl, rfl⟩, ox, gv'.trans wx.grow, i + 1, by omega, wk⟩, fun q => absurd q (by decide)⟩
      (fun p ws e mem lw => ⟨fun q => absurd rfl q, fun _ => ⟨⟨fb, rfl, rfl⟩, ox, gv'.trans wx.grow, i + 1, by omega, wk,
        fun e' => more' e' (.inr ⟨p, ws, e, lw, mem⟩)⟩⟩) (sh np)

/-- The real function `open_fields`. -/
theorem open_fields_step {n base z s Ps Hs c ls us ns t k} {fam : Nat} {Q : Int → State → Prop}
    (o : Opened R base z 0 Ps s) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 18 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (fewer : Ps.length ≤ 65535) (hh : Heads s Hs) (hk : Hs[fam]? = some (c, applied (.const c ls) us))
    (pc : s.array "inductiveParameters" c = us.length) (few : us.length ≤ 65535) (en : Entry s "constantType" k ns t)
    (closed : ∀ a m0, Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Closes m0)
    (h : ∀ v a m0 Fs m, Opened R base z 0 (Ps ++ Fs) v → Grow s v → cost v ≤ cost s + 2 + Fs.length → (Ps ++ Fs).length ≤ 65535 →
      Like a (t.instLevels (assign ns ls)) → Strip a us.reverse m0 → Binders Ps.length m0 Fs m → (∀ D b, m ≠ .pi D b) →
      Holds v (v.scalar "result") m → Closes m → Q 0 v) :
    Runs program n "open_fields" [k, fam] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_open_fields) rfl rfl ?_
    simp [f_open_fields]
    refine family_member_step (fam := fam) o (by omega) zn hh hk pc few en fun x a m0 ox gx cx lk st hx => ?_
    have loop := fun (f : Frame) hd => open_loop (f := f) (n := n) (t := m0) ox pb (by omega) zn fewer hd (closed a m0 lk st)
    simp only [openLoop, dropParts, f_open_fields] at loop
    refine (loop _ (by simpa using hx)).mono fun r g y ⟨er, _, tag, Fs, oy, cy, gy, fw, m, hy, cm, bi⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have wr := oy.went.inv.result (base := y.scalar "stackTop") (g "type")
    have cr : cost { y with scalar := set y.scalar "result" (g "type") } = cost y := by simp [cost]
    exact h _ a m0 Fs m (oy.later wr (Int.le_refl _) (by simp)) ((gx.trans gy).trans wr.grow) (by rw [cr]; omega) fw lk st bi
      (fun D b q => tag D b (q ▸ hy)) (by simpa using wr.grow.holds hy) cm
end Lanoda.Shell
