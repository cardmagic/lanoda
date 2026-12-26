import Lanoda.Shell.TermUniverse
import Lanoda.Shell.TermBind
namespace Lanoda.Shell
open Kernel

/-- A list of parameter names in the pair store. -/
inductive Names (s : State) : Int → List Nat → Prop
  | nil : Names s 0 []
  | cons {p ns} {n : Nat} : Paired s p → s.array "pairFirst" p = n →
      Names s (s.array "pairSecond" p) ns → Names s p (n :: ns)

theorem Names.none {s p ns} (h : Names s p ns) (z : p = 0) : ns = [] := by
  cases h with
  | nil => rfl
  | cons q => have := q.1; omega

theorem Names.some {s p ns} (h : Names s p ns) (z : p ≠ 0) : ∃ (n : Nat) (ks : List Nat),
    ns = n :: ks ∧ Paired s p ∧ s.array "pairFirst" p = n ∧ Names s (s.array "pairSecond" p) ks := by
  cases h with
  | nil => exact absurd rfl z
  | cons q d r => exact ⟨_, _, rfl, q, d, r⟩

theorem Names.grow {s t p ns} (g : Grow s t) (h : Names s p ns) : Names t p ns := by
  induction h with
  | nil => exact .nil
  | cons q d _ ih => exact .cons (g.paired q) (by rw [g.first q]; exact d) (by rw [g.second q]; exact ih)

/-- States that differ only in the active universe substitution. -/
structure Apart (s t : State) : Prop where
  scalar : t.scalar = s.scalar
  array : ∀ a, a ≠ "levelValue" → t.array a = s.array a

theorem Apart.trans {s t u} (h : Apart s t) (k : Apart t u) : Apart s u :=
  ⟨k.scalar.trans h.scalar, fun a m => (k.array a m).trans (h.array a m)⟩

theorem put_apart (s k v) : Apart s (put s k v) := ⟨rfl, fun _ h => set_other _ h⟩

theorem Apart.symm {s t} (h : Apart s t) : Apart t s :=
  ⟨h.scalar.symm, fun a m => (h.array a m).symm⟩

theorem Apart.grow {s t} (h : Apart s t) (hs : Store s) : Grow s t := by
  have fs := frame_store (t := t) hs (by rw [h.scalar]) fun x hx => h.array x (by
    rintro rfl; exact absurd hx (by decide))
  refine ⟨fun i l => (fs.2 i l).1, by rw [h.scalar]; exact Int.le_refl _,
    by rw [h.scalar]; exact Int.le_refl _, fun a ha i _ => ?_, fun a ha i _ => ?_,
    Unmoved.both ⟨fun a m => h.array a (by rintro rfl; simp at m), fun x _ => by rw [h.scalar]⟩⟩
  all_goals
    refine congrFun (h.array a ?_) i
    rintro rfl
    exact absurd ha (by decide)

theorem Apart.memo {R s t} (h : Apart s t) (w : Memo R s) : Memo R t := by
  have hs := w.core
  have ht := w.tables
  have g := h.grow hs.levels
  have fs := frame_store (t := t) hs.levels (by rw [h.scalar]) fun x hx => h.array x (by
    rintro rfl; exact absurd hx (by decide))
  have lv : ∀ i, Live t i → Live s i := fun i x => by rwa [Live, h.scalar] at x
  have pr : ∀ i, Paired t i → Paired s i := fun i x => by rwa [Paired, h.scalar] at x
  refine ⟨⟨fs.1, by rw [h.scalar]; exact hs.nodeCount, by rw [h.scalar]; exact hs.pairCount,
    fun i x => ?_, by rw [h.scalar, h.array _ (by decide)]; exact hs.clean,
    by rw [h.array _ (by decide)]; exact fun x => (hs.pairHead x).imp id g.paired,
    by rw [h.array _ (by decide)]; exact fun q x => (hs.pairNext q (pr q x)).imp id g.paired⟩,
    ⟨by rw [h.array _ (by decide)]; exact fun v => g.slot (ht.permanent v),
      by rw [h.array _ (by decide)]; exact fun v => g.slot (ht.head v),
      by rw [h.array _ (by decide), h.scalar]; exact fun k a b => g.slot (ht.next k a b),
      by rw [h.array _ (by decide), h.scalar]; exact ht.loading,
      by rw [h.scalar]; exact ht.base⟩, fun c hc => ?_,
    by rw [h.array _ (by decide), h.scalar]; exact w.stamps⟩
  · obtain ⟨m, d, f⟩ := hs.facts i (lv i x)
    exact ⟨m, g.holds d, g.facts (lv i x) f⟩
  · rw [h.array _ (by decide), h.scalar] at hc
    obtain ⟨r, k, q, x1, x2, x3, x4⟩ := w.cache c hc
    exact ⟨r, k, q, by rw [h.array _ (by decide)]; exact g.holds x1,
      by rw [h.array _ (by decide)]; exact x2, by rw [h.array _ (by decide)]; exact g.holds x3, x4⟩

theorem assign_out : ∀ {ns ls n}, n ∉ ns → assign ns ls n = .param n
  | [], _, _, _ => by simp [assign]
  | _ :: _, [], _, _ => by simp [assign]
  | p :: ps, l :: ls, n, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [assign, show ¬p = n from fun e => h.1 e.symm, ite_false]
    exact assign_out h.2

/-- What an operation on terms leaves for the next operation. -/
structure Kept (s t : State) : Prop where
  core : Core t
  tables : Tables t
  grow : Grow s t
  outside : Outside storeNames (storeCounts ++ ["walkEpoch", "walkBase", "walkCount", "walkLevel"]) s t
  stamps : ∀ c, t.array "walkStamp" c ≤ t.scalar "walkEpoch"
  epoch : s.scalar "walkEpoch" ≤ t.scalar "walkEpoch" ∧
    t.scalar "walkEpoch" ≤ s.scalar "walkEpoch" + 1

theorem kept_result {s i} (hs : Core s) (ht : Tables s)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch") :
    Kept s { s with scalar := set s.scalar "result" i } := by
  have g : Grow s { s with scalar := set s.scalar "result" i } :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := ⟨set s.scalar "result" i, s.array⟩) rfl d,
      Int.le_refl _, Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  exact ⟨hs.scalars (hs.levels.scalar (by decide)) rfl rfl,
    ⟨fun h => g.slot (ht.permanent h), fun h => g.slot (ht.head h),
      fun k a b => g.slot (ht.next k a b), ht.loading, ht.base⟩, g,
    ⟨fun _ _ => rfl, fun x hx => set_other _ fun e => hx (by simp [e, storeCounts])⟩, stamps,
    by simp; omega⟩

/-- A new epoch makes the cache empty. -/
def epoch (s : State) : State :=
  { s with scalar := set s.scalar "walkEpoch" (s.scalar "walkEpoch" + 1) }

theorem epoch_memo {s R} (hs : Core s) (ht : Tables s)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch") :
    Memo R (epoch s) ∧ Grow s (epoch s) := by
  have g : Grow s (epoch s) :=
    ⟨fun _ _ d => den_of_arrays (s := s) (t := epoch s) rfl d, by simp [epoch], by simp [epoch],
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, by kept⟩
  refine ⟨⟨hs.scalars (hs.levels.scalar (by decide)) (by simp [epoch]) (by simp [epoch]) rfl g.numerals,
    ⟨fun h => g.slot (ht.permanent h), fun h => g.slot (ht.head h),
      fun k a b => g.slot (ht.next k a (by simpa [epoch] using b)),
      by simpa [epoch] using ht.loading, by simpa [epoch] using ht.base⟩, fun c h => ?_, fun c => ?_⟩, g⟩
  · have := stamps c
    simp [epoch] at h
    omega
  · have := stamps c
    simp [epoch]
    omega

theorem Names.back {s t p ns} (a : Apart s t) (hs : Store s) (h : Names t p ns) : Names s p ns := by
  have g := a.grow hs
  have pr : ∀ {i}, Paired t i → Paired s i := fun x => by rwa [Paired, a.scalar] at x
  induction h with
  | nil => exact .nil
  | cons q d _ ih =>
    exact .cons (pr q) (by rw [← g.first (pr q)]; exact d) (by rw [← g.second (pr q)]; exact ih)

/-- The names in `rest` still wait for a value. -/
structure Assigning (s t : State) (ns : List Nat) (ls : List Level) (rest : List Nat)
    (left : List Level) : Prop where
  apart : Apart s t
  nodup : rest.Nodup
  wait : ∀ m ∈ rest, t.array "levelValue" (m : Nat) = 0 ∧ assign ns ls m = assign rest left m
  free : ∀ m : Nat, m ∉ rest → t.array "levelValue" m = 0 → assign ns ls m = .param m
  done : ∀ m : Nat, t.array "levelValue" m ≠ 0 →
    Den s (t.array "levelValue" m) (assign ns ls m)
  only : ∀ x, t.array "levelValue" x ≠ 0 → ∃ m ∈ ns, x = (m : Nat)

theorem Assigning.next {s t ns ls n ks l left v} (hs : Store s) (sub : n ∈ ns)
    (a : Assigning s t ns ls (n :: ks) (l :: left)) (d : Den s v l) :
    Assigning s (put t n v) ns ls ks left := by
  have v0 : v ≠ 0 := by rintro rfl; exact d.tag_ne hs.null
  have nk := (List.nodup_cons.1 a.nodup).1
  have at' : ∀ x, (put t n v).array "levelValue" x =
      if x = n then v else t.array "levelValue" x := fun x => by simp [put, setAt]
  refine ⟨a.apart.trans (put_apart _ _ _), (List.nodup_cons.1 a.nodup).2, fun m hm => ?_,
    fun m hm hz => ?_, fun m hz => ?_, fun x hx => ?_⟩
  · have ne : m ≠ n := by rintro rfl; exact nk hm
    obtain ⟨x, y⟩ := a.wait m (by simp [hm])
    refine ⟨by rw [at', if_neg (by omega)]; exact x, y.trans ?_⟩
    simp [assign, show ¬n = m from fun e => ne e.symm]
  · rw [at'] at hz
    by_cases e : m = n
    · subst e; simp at hz; exact absurd hz v0
    · rw [if_neg (by omega)] at hz
      exact a.free m (by simp [e, hm]) hz
  · rw [at'] at hz ⊢
    by_cases e : m = n
    · subst e
      rw [if_pos rfl, (a.wait m (by simp)).2]
      simpa [assign] using d
    · rw [if_neg (by omega)] at hz ⊢
      exact a.done m hz
  · rw [at'] at hx
    by_cases e : x = n
    · exact ⟨n, sub, e⟩
    · rw [if_neg e] at hx; exact a.only x hx

set_option maxHeartbeats 1000000 in
/-- The real function `instantiate_universes` replaces the universe parameters. -/
theorem instantiate_universes_spec {n s i p q t ns ls}
    {Q : Int → State → Prop} (hs : Core s) (ht : Tables s) (hz : Zeroed s) (hd : Holds s i t)
    (hn : Names s p ns) (hl : Lists s q ls) (nd : ns.Nodup)
    (stamps : ∀ c, s.array "walkStamp" c ≤ s.scalar "walkEpoch")
    (ep : 0 ≤ s.scalar "walkEpoch" ∧ s.scalar "walkEpoch" < 2 ^ 62)
    (h : ∀ u m, Kept s u → Zeroed u →
      Holds u (u.scalar "result") m → Like m (t.instLevels (assign ns ls)) → Q 0 u) :
    Runs program n "instantiate_universes" [i, p, q] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_instantiate_universes) rfl rfl ?_
    have still : Like t (t.instLevels (assign ns ls)) →
        Q 0 { s with scalar := set s.scalar "result" i } := fun e => by
      have k := kept_result (i := i) hs ht stamps
      exact h _ t k hz (by simpa using k.grow.holds hd) e
    have f := hs.of hd
    simp [f_instantiate_universes, binary, truth]
    intros
    refine ⟨fun z => still (by rw [plain_inst _ (f.plain z)]; exact .refl _), fun _ =>
      ⟨fun z => still ?_, fun z => ?_⟩⟩
    · have e : assign ns ls = Level.param := by
        funext m; rw [hn.none z]; simp [assign]
      have id : ∀ l : Level, l.inst Level.param = l := fun l => by
        induction l with
        | zero => rfl
        | succ a x => rw [Level.inst, x]
        | max a b x y => rw [Level.inst, x, y]
        | imax a b x y => rw [Level.inst, x, y]
        | param n => rfl
      have : t.instLevels Level.param = t := by
        clear hd f h still
        induction t with
        | sort l => rw [Term.instLevels, id]
        | const c ls =>
          rw [Term.instLevels]
          congr 1
          exact (List.map_congr_left fun l _ => id l).trans (List.map_id _)
        | _ => simp_all [Term.instLevels]
      rw [e, this]
      exact .refl _
    refine wp_loop (fun f u => f "term" = i ∧ f "names" = p ∧ ∃ rest left,
      Names s (f "name") rest ∧ Lists s (f "level") left ∧ (∀ m ∈ rest, m ∈ ns) ∧
      Assigning s u ns ls rest left) ⟨by simp, by simp, ns, ls, by simpa using hn, by simpa using hl,
        fun _ h => h, ⟨⟨rfl, fun _ _ => rfl⟩, nd, fun m _ => ⟨hz m, rfl⟩,
          fun m x _ => assign_out x, fun m x => absurd (hz m) x, fun x y => absurd (hz x) y⟩⟩ ?_
    rintro m f u _ ⟨f1, f2, rest, left, nm, lv, sub, a⟩
    have ga := a.apart.grow hs.levels
    simp [binary, truth]
    refine ⟨fun z1 z2 => ?_, fun z1 z2 => ?_⟩
    · rw [nm.none z1] at a
      have bound : Bound u (assign ns ls) := fun k =>
        ⟨fun x => a.free k (by simp) x, fun x => ga.level _ _ (a.done k x)⟩
      have es : u.scalar "walkEpoch" = s.scalar "walkEpoch" := by rw [a.apart.scalar]
      have ew : wrap (u.scalar "walkEpoch" + 1) = u.scalar "walkEpoch" + 1 := by
        rw [es]; exact wrap_small (by omega) (by omega)
      rw [ew, f1, f2]
      have w0 : Memo (fun _ _ _ => True) (epoch s) := (epoch_memo hs ht stamps).1
      have ae : Apart (epoch s) (epoch u) := ⟨by simp [epoch, a.apart.scalar], a.apart.array⟩
      have wt := ae.memo w0
      have w1 : Memo (Rewrites (assign ns ls)) (epoch u) := by
        refine ⟨wt.core, wt.tables, fun c hc => ?_, wt.stamps⟩
        have := stamps c
        simp [epoch, es, a.apart.array "walkStamp" (by decide)] at hc
        omega
      have g1 : Grow s (epoch u) := (epoch_memo (R := fun _ _ _ => True) hs ht stamps).2.trans
        (ae.grow w0.core.levels)
      have b1 : Bound (epoch u) (assign ns ls) := fun k =>
        ⟨(bound k).1, fun x => den_of_arrays (s := u) (t := epoch u) rfl ((bound k).2 x)⟩
      refine universe_walk_spec w1 b1 (g1.holds hd) fun v k wv mv dv qv => ?_
      have gv := g1.trans mv.grow
      have only : ∀ x, v.array "levelValue" x ≠ 0 → ∃ m ∈ ns, x = (m : Nat) := fun x hx => by
        rw [mv.outside.arrays _ (by decide)] at hx
        exact a.only x hx
      refine wp_loop (fun f r => Apart v r ∧ ∃ rest, Names v (f "name") rest ∧
        ∀ x, r.array "levelValue" x ≠ 0 → ∃ m ∈ rest, x = (m : Nat))
        ⟨⟨rfl, fun _ _ => rfl⟩, ns, by simpa using hn.grow gv, only⟩ ?_
      rintro _ f' r _ ⟨ar, rest', nm', on'⟩
      simp [binary, truth]
      refine ⟨fun z => ?_, fun z => ?_⟩
      · have wr := ar.memo wv
        have gr := ar.grow wv.core.levels
        rw [nm'.none z] at on'
        have kp : Kept s r := by
          refine ⟨wr.core, wr.tables, gv.trans gr, ⟨fun y hy => ?_, fun y hy => ?_⟩, wr.stamps, ?_⟩
          · by_cases e : y = "levelValue"
            · subst e
              funext x
              rw [hz x]
              apply Classical.byContradiction
              intro x'
              obtain ⟨_, x, _⟩ := on' x x'
              cases x
            · rw [ar.array y e, mv.outside.arrays y hy]
              exact a.apart.array y e
          · simp only [List.mem_append, not_or, List.mem_cons] at hy
            rw [ar.scalar, mv.outside.scalars y hy.1]
            simp [set, hy.2.1, a.apart.scalar]
          · rw [ar.scalar, mv.outside.scalars _ (by decide)]
            simp [es]
            omega
        refine h r k kp (fun x => ?_) (by
          rw [ar.scalar]; exact gr.holds dv) qv
        apply Classical.byContradiction
        intro x'
        obtain ⟨_, x, _⟩ := on' x x'
        cases x
      · obtain ⟨k', ks, rfl, pr, e1, nr⟩ := nm'.some z
        have gr := ar.grow wv.core.levels
        intros
        rw [gr.first pr, e1]
        have ap := ar.trans (put_apart r k' 0)
        refine ⟨ap, ks, ?_, fun x hx => ?_⟩
        · rw [ar.array "pairSecond" (by decide)]; exact nr
        · by_cases e : x = k'
          · subst e; simp [setAt] at hx
          · simp [setAt, e] at hx
            obtain ⟨y, hy, e2⟩ := on' x hx
            rcases List.mem_cons.1 hy with rfl | hy
            · exact absurd e2 e
            · exact ⟨y, hy, e2⟩
    · obtain ⟨k, ks, rfl, pr, e1, nr⟩ := nm.some z1
      obtain ⟨l, kl, rfl, pl, dl, lr⟩ := lv.some z2
      intros
      refine ⟨f1, f2, ks, by rw [ga.second pr]; exact nr, kl, by rw [ga.second pl]; exact lr,
        fun m hm => sub m (by simp [hm]), ?_⟩
      rw [ga.first pr, ga.first pl, e1]
      exact a.next hs.levels (sub k (by simp)) dl

end Lanoda.Shell
