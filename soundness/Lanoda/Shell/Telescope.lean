import Lanoda.Shell.TermAbstract
namespace Lanoda.Shell
open Kernel

def Term.abs (t : Term) (L c : Nat) : Term := if c = 0 then t else t.bind L c 0

def binder (tag : Int) (d b : Term) : Term := if tag = 5 then .lam d b else .pi d b

/-- Bind the free variables `L + i, ...` with the types `Ts` around `body`. -/
def telescope (tag : Int) (L : Nat) : Nat → List Term → Term → Term
  | _, [], b => b
  | i, T :: Ts, b => binder tag (T.abs L i) (telescope tag L (i + 1) Ts b)

/-- As `Kept`, after at most `e` walks. -/
structure KeptBy (e : Nat) (s t : State) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  outside : Outside storeNames (storeCounts ++ ["walkEpoch", "walkBase", "walkCount", "walkLevel"]) s t
  stamps : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + e

theorem KeptBy.then {e s t u} (h : KeptBy e s t) (k : Kept t u) : KeptBy (e + 1) s u :=
  ⟨k.core, k.tables, h.grow.trans k.grow,
    ⟨fun a m => (k.outside.arrays a m).trans (h.outside.arrays a m),
      fun a m => (k.outside.scalars a m).trans (h.outside.scalars a m)⟩, k.stamps, by
    have := h.epoch; have := k.epoch; omega⟩

theorem KeptBy.node {e s t u m} (h : KeptBy e s t) (k : Made t u m) : KeptBy e s u := by
  have st := k.moved.step
  have ar : u.array "walkStamp" = t.array "walkStamp" := k.outside.arrays _ (by decide)
  have sc : u.scalar "walkEpoch" = t.scalar "walkEpoch" := k.outside.scalars _ (by decide)
  exact ⟨k.core, k.tables, h.grow.trans k.grow,
    ⟨fun a m => (st.outside.arrays a m).trans (h.outside.arrays a m),
      fun a m => (st.outside.scalars a fun x => m (List.mem_append_left _ x)).trans
        (h.outside.scalars a m)⟩, by rw [ar, sc]; exact h.stamps, by rw [sc]; exact h.epoch⟩

/-- The stack holds one free variable for each type in `Ts`. -/
structure Context (s : State) (base : Int) (L : Nat) (Ts : List Term) : Prop where
  entry : ∀ i (h : i < Ts.length), Holds s (s.array "stack" (base + i)) (.free (L + i) Ts[i])
  range : 0 ≤ base ∧ base ≤ 2 ^ 40 ∧ L ≤ 2 ^ 40 ∧ Ts.length ≤ 2 ^ 40

theorem Holds.free_of {s i n t} (h : Holds s i (.free n t)) :
    s.array "nodeLeft" i = n ∧ Holds s (s.array "nodeRight" i) t := by
  cases h; exact ⟨by assumption, by assumption⟩

theorem Context.kept {e s u base L Ts} (c : Context s base L Ts) (k : KeptBy e s u) :
    Context u base L Ts :=
  ⟨fun i h => by rw [k.outside.arrays "stack" (by decide)]; exact k.grow.holds (c.entry i h), c.range⟩

theorem Context.frees {s base L Ts i} (c : Context s base L Ts) (hi : i ≤ Ts.length) :
    Frees s base L i := by
  refine ⟨fun z => ?_, by have := c.range; omega⟩
  have := (c.entry 0 (by omega)).free_of.1
  simpa using this

/-- The real function `bind_telescope` binds a context around a term. -/
theorem bind_telescope_spec {n s base i t j} {L : Nat} {Ts : List Term}
    {Q : Int → State → Prop} (hs : Core s) (ht : Tables s) (hj : j = 5 ∨ j = 6) (hd : Holds s i t)
    (cx : Context s base L Ts) (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch")
    (ep : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" + Ts.length < 2 ^ 61)
    (h : ∀ u, KeptBy (Ts.length + 1) s u →
      Holds u (u.scalar "result") (telescope j L 0 Ts (t.abs L Ts.length)) → Q 0 u) :
    Runs program n "bind_telescope" [j, i, base, Ts.length] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_bind_telescope) rfl rfl ?_
    have r := cx.range
    simp [f_bind_telescope, binary, truth]
    refine abstract_spec hs ht hd (cx.frees (Nat.le_refl _)) stamps (by omega) fun u ku du => ?_
    have k0 : KeptBy 1 s u := ⟨ku.core, ku.tables, ku.grow, ku.outside, ku.stamps, ku.epoch⟩
    refine wp_loop (fun f v => f "tag" = j ∧ f "base" = base ∧ ∃ x : Nat, x ≤ Ts.length ∧
      f "index" = x ∧ KeptBy (Ts.length - x + 1) s v ∧
      Holds v (f "bound") (telescope j L x (Ts.drop x) (t.abs L Ts.length)))
      ⟨by simp, by simp, Ts.length, Nat.le_refl _, by simp, by simpa using k0,
        by simpa [telescope, Term.abs] using du⟩ ?_
    rintro m f v _ ⟨f1, f2, x, hx, f3, kv, dv⟩
    simp [binary, truth, f1, f2, f3]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · subst z
      have kr := kept_result (i := f "bound") kv.core kv.tables kv.stamps
      refine h _ ⟨kr.core, kr.tables, kv.grow.trans kr.grow,
        ⟨kv.outside.arrays, fun a m => (kr.outside.scalars a m).trans (kv.outside.scalars a m)⟩,
        kr.stamps, by simpa using kv.epoch⟩ (by simpa using kr.grow.holds dv)
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      have w1 : wrap (((y + 1 : Nat) : Int) - 1) = y := by
        rw [wrap_small (by omega) (by omega)]; omega
      have w2 : wrap (base + (y : Int)) = base + y := wrap_small (by omega) (by omega)
      have cv := cx.kept kv
      obtain ⟨_, e2⟩ := (cv.entry y (by omega)).free_of
      rw [w1, w2]
      intros
      have ev := kv.epoch
      refine abstract_spec kv.core kv.tables e2 (cv.frees (by omega)) kv.stamps
        ⟨by omega, by omega⟩ fun a ka da => ?_
      have kw := kv.then ka
      have db := ka.grow.holds dv
      have cell : Cell a j (a.scalar "result") (f "bound")
          (binder j (Ts[y].abs L y) (telescope j L (y + 1) (Ts.drop (y + 1))
            (t.abs L Ts.length))) := by
        rcases hj with rfl | rfl
        · simpa [binder, Term.abs] using Cell.lam da db
        · simpa [binder, Term.abs] using Cell.pi da db
      refine make_node_spec ka.core ka.tables cell fun b mb => ?_
      refine ⟨y, by omega, rfl, ?_, ?_⟩
      · have e : Ts.length - (y + 1) + 1 + 1 = Ts.length - y + 1 := by omega
        exact e ▸ kw.node mb
      · rw [List.drop_eq_getElem_cons (by omega : y < Ts.length)]
        exact mb.holds

end Lanoda.Shell
