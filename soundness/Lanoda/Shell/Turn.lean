import Lanoda.Shell.Keep
/-! `check_declaration` and then `release`: each permanent term keeps its meaning, for each kind of declaration. -/
namespace Lanoda.Shell
open Kernel

/-- The state `s` during the work on a declaration. `p` is the state before the work. -/
structure Sturdy (p s : State) : Prop where
  caches : CachesListed s
  levels : LevelsKept p s
  nodes : NodesChained p s
  pairs : PairsChained p s
  naturals : NaturalsChained p s
  bases : BasesKept p s

/-- Each function that `check_declaration` can call keeps `Sturdy`, for each kind of declaration. -/
theorem sturdy_keep {p} : ∀ n, Keeps program checkNames (Sturdy p) n := by
  intro n g hg vs s pr h r u e
  have m : g ∈ "note_node" :: checkNames := List.mem_cons_of_mem _ hg
  exact ⟨caches_keep n g m vs s pr h.caches r u e, levels_keep n g m vs s pr h.levels r u e,
    nodes_keep n g hg vs s pr h.nodes r u e, pairs_keep n g m vs s pr h.pairs r u e,
    naturals_keep n g m vs s pr h.naturals r u e, bases_keep n g m vs s pr h.bases r u e⟩

/-- The real function `load_work`, with a condition only for the start of the limbs. -/
theorem load_work_any {n s j} {Q : Int → State → Prop} (lo : 0 ≤ s.array "naturalStart" j) (hi : s.array "naturalStart" j ≤ 2 ^ 40)
    (h : ∀ u, Outside ["work"] ["workSize"] s u → u.scalar "workSize" = s.array "naturalSize" j →
      (∀ k : Nat, k < (s.array "naturalSize" j).toNat → u.array "work" k = s.array "limbs" (s.array "naturalStart" j + k)) →
      Q 0 u) :
    Runs program n "load_work" [j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_load_work) rfl rfl ?_
    have cap : (program.width "work").capacity ≤ 2 ^ 40 := by decide
    have cap' : (program.width "limbs").capacity ≤ 2 ^ 40 := by decide
    simp [f_load_work, binary]
    intros
    refine wp_loop (fun f u => f "natural" = j ∧ Outside ["work"] ["workSize"] s u ∧ u.scalar "workSize" = s.array "naturalSize" j ∧
      0 ≤ f "index" ∧ (f "index").toNat ≤ (s.array "naturalSize" j).toNat ∧
      ∀ k : Nat, k < (f "index").toNat → u.array "work" k = s.array "limbs" (s.array "naturalStart" j + k))
      ⟨by simp, ⟨fun _ _ => rfl, fun x q => by simp at q; simp [q]⟩, by simp, by simp, by simp, by simp⟩ ?_
    rintro m f u _ ⟨a, o, b, c, e, l⟩
    simp [binary, truth, a]
    refine ⟨fun q => h u o b fun k hk => l k (by omega), fun q => ?_⟩
    intros
    rw [wrap_small (n := f "index" + 1) (by omega) (by omega)]
    refine ⟨⟨fun x q => ?_, fun x q => o.scalars x q⟩, b, by omega, by omega, fun k hk => ?_⟩
    · have := o.arrays x q; simp at q; simp [q, this]
    · by_cases z : (k : Int) = f "index"
      · have e1 := o.arrays "limbs" (by decide)
        have e2 := o.arrays "naturalStart" (by decide)
        rw [setAt, if_pos z, e1, e2, z, wrap_small (by omega) (by omega)]
      · rw [setAt, if_neg z]; exact l k (by omega)

/-- The state `v` after `release_naturals` removes the newest numeral of `u`. -/
structure Dropped (u v : State) : Prop where
  arrays : ∀ a, a ∉ ["work", "naturalHead"] → v.array a = u.array a
  scalars : ∀ x, x ∉ ["workSize", "result", "naturalCount", "limbCount"] → v.scalar x = u.scalar x
  head : v.array "naturalHead" = setAt (u.array "naturalHead") (naturalSlot u (u.scalar "naturalCount" - 1))
    (u.array "naturalNext" (u.scalar "naturalCount" - 1))
  count : v.scalar "naturalCount" = u.scalar "naturalCount" - 1
  limbs : v.scalar "limbCount" = u.array "naturalStart" (u.scalar "naturalCount" - 1)

/-- The removal of the newest numeral keeps the chains, when that numeral is not in the state `p`. -/
theorem Dropped.keep {p u v : State} (d : Dropped u v) (c : NaturalsChained p u) (p0 : 0 ≤ p.scalar "limbCount")
    (p1 : 1 ≤ p.scalar "naturalCount") (new : p.scalar "naturalCount" < u.scalar "naturalCount") : NaturalsChained p v := by
  have e1 := d.arrays "limbs" (by decide)
  have e2 := d.arrays "naturalStart" (by decide)
  have e3 := d.arrays "naturalSize" (by decide)
  have e4 := d.arrays "naturalNext" (by decide)
  have sl : ∀ j, naturalSlot v j = naturalSlot u j := fun j => by simp only [naturalSlot, e1, e2, e3]
  have cn := d.count
  have cl := d.limbs
  have cc := c.count
  have cu := c.used
  have lt := c.limbs (u.scalar "naturalCount" - 1) (by omega) (by omega)
  have bt := c.begin (u.scalar "naturalCount" - 1) (by omega) (by omega)
  have hd : ∀ h, v.array "naturalHead" h = u.array "naturalHead" h ∧ h ≠ naturalSlot u (u.scalar "naturalCount" - 1) ∨
      v.array "naturalHead" h = u.array "naturalNext" (u.scalar "naturalCount" - 1) ∧ h = naturalSlot u (u.scalar "naturalCount" - 1) := fun h => by
    rw [d.head]
    by_cases e : h = naturalSlot u (u.scalar "naturalCount" - 1)
    · exact .inr ⟨by simp [setAt, e], e⟩
    · exact .inl ⟨by simp [setAt, e], e⟩
  have dec : ∀ p, 0 < p → p < u.scalar "naturalCount" → u.array "naturalNext" p ≠ 0 →
      0 < u.array "naturalNext" p ∧ u.array "naturalNext" p < p := fun p a b q => by
    have := c.back p a b
    exact ⟨by omega, (c.chains.next p a b q).1⟩
  refine ⟨by omega, fun a ha j q => ?_, fun i q => by rw [e1]; exact c.digits i q, fun j a b => ?_,
    ⟨by rw [e4]; exact c.chains.null, fun h q => ?_, fun j a b => ?_, fun i j a b x => ?_⟩, by omega, by omega, by omega,
    fun h q => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun i j a b x => ?_, fun j a b => ?_⟩
  · rw [d.arrays a (by revert a; decide)]; exact c.stay a ha j q
  · have l := c.linked j a (by omega)
    rw [sl, e4]
    rcases hd (naturalSlot u j) with ⟨e, _⟩ | ⟨e, same⟩
    · rw [e]; exact l
    · rw [e]
      have t := c.linked (u.scalar "naturalCount" - 1) (by omega) (by omega)
      rw [← same] at t
      have nz : u.array "naturalHead" (naturalSlot u j) ≠ 0 := fun z => by rw [z] at t; exact t.zero
      obtain ⟨x, y⟩ := c.head _ nz
      have := t.newest dec x y
      have eq : u.array "naturalHead" (naturalSlot u j) = u.scalar "naturalCount" - 1 := by omega
      rw [eq] at l
      cases l with
      | here => omega
      | there _ l => exact l
  · rw [sl]
    rcases hd h with ⟨e, _⟩ | ⟨e, same⟩
    · rw [e] at q ⊢; exact c.chains.head h q
    · rw [e] at q ⊢; rw [same]; exact (c.chains.next _ (by omega) (by omega) q).2
  · rw [e4, sl, sl]; exact c.chains.next j a (by omega)
  · rw [e2, e3]; exact c.chains.start i j a b (by omega)
  · rcases hd h with ⟨e, ne⟩ | ⟨e, _⟩
    · rw [e] at q ⊢
      have := c.head h q
      have : u.array "naturalHead" h ≠ u.scalar "naturalCount" - 1 := fun x => ne (by rw [← x, c.chains.head h q])
      omega
    · rw [e] at q ⊢
      have := dec _ (by omega) (by omega) q
      omega
  · rw [e4]; exact c.back j a (by omega)
  · rw [e2, e3, cl]; exact c.chains.start j _ a (by omega) (by omega)
  · rw [e2, cl]; exact c.rising j _ a (by omega) (by omega)
  · rw [e2]; exact c.rising i j a b (by omega)
  · rw [e2]; exact c.limbs j a (by omega)

/-- The names that `release_naturals` can change. -/
def droppedNames : List String := ["work", "naturalHead"]
def droppedCounts : List String := ["workSize", "result", "naturalCount", "limbCount"]

/-- The real function `release_naturals`: only the numerals of the state `p` stay. -/
theorem release_naturals_spec {n p s} {Q : Int → State → Prop} (c : NaturalsChained p s) (p0 : 0 ≤ p.scalar "limbCount")
    (p1 : 1 ≤ p.scalar "naturalCount") (base : s.scalar "naturalBase" = p.scalar "naturalCount")
    (h : ∀ u, Outside droppedNames droppedCounts s u → u.scalar "naturalCount" = p.scalar "naturalCount" →
      NaturalsChained p u → Q 0 u) :
    Runs program n "release_naturals" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_release_naturals) rfl rfl ?_
    simp [f_release_naturals, binary, truth]
    refine wp_loop (fun _ u => Outside droppedNames droppedCounts s u ∧ NaturalsChained p u)
      ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, c⟩ ?_
    rintro i g u _ ⟨o, c⟩
    have eb : u.scalar "naturalBase" = p.scalar "naturalCount" := (o.scalars _ (by decide)).trans base
    have cnt := c.count
    have more := c.more
    simp [binary, truth, eb]
    refine ⟨fun z => h u o (by omega) c, fun z => ?_⟩
    rw [wrap_small (by omega) (by omega)]
    have l1 := c.limbs (u.scalar "naturalCount" - 1) (by omega) (by omega)
    have l2 := c.begin (u.scalar "naturalCount" - 1) (by omega) (by omega)
    have l3 := c.used
    refine load_work_any (by omega) (by omega) fun v ov vw vd => ?_
    refine hash_work_any ?_
    have slot : slotOf (v.array "work") 0 (v.scalar "workSize") = naturalSlot u (u.scalar "naturalCount" - 1) := by
      rw [vw, naturalSlot]
      exact slot_congr fun i q => by rw [← vd i q]; simp
    rw [slot]
    have ec : v.scalar "naturalCount" = u.scalar "naturalCount" := ov.scalars _ (by decide)
    have e1 := ov.arrays "naturalNext" (by decide)
    have e2 := ov.arrays "naturalStart" (by decide)
    have e3 := ov.arrays "naturalHead" (by decide)
    simp [ec, e1, e2]
    rw [wrap_small (by omega) (by omega)]
    intros
    generalize ey : State.mk _ _ = y
    have ys := congrArg State.scalar ey.symm
    have ya := congrArg State.array ey.symm
    simp only at ys ya
    have dr : Dropped u y := by
      refine ⟨fun a q => ?_, fun x q => ?_, ?_, by simp [ys], by simp [ys]⟩
      · simp at q; simp [ya, q, ov.arrays a (by simp [q])]
      · simp at q; simp [ys, q, ov.scalars x (by simp [q])]
      · simp [ya, e3]
    exact ⟨⟨fun a q => (dr.arrays a q).trans (o.arrays a q), fun x q => (dr.scalars x q).trans (o.scalars x q)⟩,
      dr.keep c p0 p1 z⟩

/-- The state between two declarations: only permanent terms, and empty caches. -/
structure Rested (s : State) : Prop where
  core : Core s
  tables : Tables s
  numerals : Numerals s
  sturdy : Sturdy s s
  empty : ∀ h, s.array "temporaryHead" h = 0
  caches : ∀ a ∈ cacheNames, ∀ i, s.array a i = 0
  stack : s.scalar "stackTop" = 0

/-- The names that `release` can change. -/
def releasedNames : List String := ["work", "naturalHead", "pairHead", "temporaryHead", "nodeFree", "cacheTouched"] ++ cacheNames
def releasedCounts : List String := ["workSize", "result", "naturalCount", "limbCount", "pairCount", "nodeCount",
  "touchedTotal", "cacheCount", "stackTop"]

/-- The real function `release`: when the work started in a correct state `p` between two declarations, `release`
makes such a state again, and each permanent term keeps its meaning. `levels` is the one condition for the result
of the work: the store of universe levels is correct. -/
theorem release_spec {n p s} {Q : Int → State → Prop} (hp : Rested p) (w : Sturdy p s) (levels : Store s)
    (h : ∀ r, Rested r → Grow p r → r.scalar "nodeCount" = p.scalar "nodeCount" →
      Outside releasedNames releasedCounts s r → Q 0 r) :
    Runs program n "release" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have wn := w.nodes
    have wp := w.pairs
    have wm := w.naturals
    have c0 := hp.numerals.count
    have u0 := hp.numerals.used
    have k1 := wn.count
    refine runs_succ (k := f_release) rfl rfl ?_
    simp [f_release, binary, truth]
    refine release_caches_spec w.caches.1 w.caches.2.1 (by have := w.caches.2; omega) fun a oa ca za => ?_
    have a1 : ∀ x, x ∉ "cacheTouched" :: cacheNames → a.array x = s.array x := oa.arrays
    have a2 : ∀ x, x ∉ ["touchedTotal", "cacheCount"] → a.scalar x = s.scalar x := oa.scalars
    have na := nodes_local (p := p) s a (fun x hx => a1 x (by revert x; decide)) (fun x hx => a2 x (by revert x; decide)) wn
    have ka := na.count
    refine release_nodes_spec na.chains (by rw [na.base]; exact ka.1) (by rw [na.base]; exact ka.2.1)
      (by omega) na.clean fun b ob cb hb kb zb => ?_
    rw [na.base] at cb kb zb
    have b1 : ∀ x, x ∉ ["temporaryHead", "nodeFree"] ++ "cacheTouched" :: cacheNames → b.array x = s.array x := fun x q => by
      simp only [List.mem_append, not_or] at q
      exact (ob.arrays x q.1).trans (a1 x q.2)
    have b2 : ∀ x, x ∉ ["nodeCount", "touchedTotal", "cacheCount"] → b.scalar x = s.scalar x := fun x q => by
      simp only [List.mem_cons, not_or] at q
      exact (ob.scalars x (by simp [q])).trans (a2 x (by simp [q]))
    have pb := pairs_local (p := p) s b (fun x hx => b1 x (by revert x; decide)) (fun x hx => b2 x (by revert x; decide)) wp
    have bb : b.scalar "pairBase" = p.scalar "pairCount" := (b2 _ (by decide)).trans w.bases.pair
    refine release_pairs_spec pb.chains (by rw [bb]; exact hp.core.pairCount) (by rw [bb]; exact pb.more)
      (by have := pb.high; omega) fun c oc cc hc => ?_
    rw [bb] at cc
    have c3 : ∀ x, x ∉ ["pairHead", "temporaryHead", "nodeFree"] ++ "cacheTouched" :: cacheNames → c.array x = s.array x := fun x q => by
      simp only [List.mem_append, List.mem_cons, not_or] at q
      exact (oc.arrays x (by simp [q])).trans (b1 x (by simp only [List.mem_append, List.mem_cons, not_or]; simp [q]))
    have c4 : ∀ x, x ∉ ["pairCount", "nodeCount", "touchedTotal", "cacheCount"] → c.scalar x = s.scalar x := fun x q => by
      simp only [List.mem_cons, not_or] at q
      exact (oc.scalars x (by simp [q])).trans (b2 x (by simp [q]))
    have nc := naturals_local (p := p) s c (fun x hx => c3 x (by revert x; decide)) (fun x hx => c4 x (by revert x; decide)) wm
    refine release_naturals_spec nc u0.1 c0.1 ((c4 _ (by decide)).trans w.bases.natural) fun e oe ce ke => ?_
    generalize er : State.mk _ _ = r
    have rs := congrArg State.scalar er.symm
    have ra := congrArg State.array er.symm
    simp only at rs ra
    have r1 : ∀ x, x ∉ ["work", "naturalHead"] → r.array x = c.array x := fun x q => by rw [ra]; exact oe.arrays x q
    have r2 : ∀ x, x ∉ "stackTop" :: droppedCounts → r.scalar x = c.scalar x := fun x q => by
      simp only [List.mem_cons, not_or] at q
      rw [rs, set_other _ q.1]; exact oe.scalars x (by simpa using q.2)
    have r3 : ∀ x, x ∉ releasedNames → r.array x = s.array x := fun x q => by
      simp only [releasedNames, List.mem_append, List.mem_cons, not_or] at q
      exact (r1 x (by simp [q])).trans (c3 x (by simp only [List.mem_append, List.mem_cons, not_or]; simp [q]))
    have r4 : ∀ x, x ∉ releasedCounts → r.scalar x = s.scalar x := fun x q => by
      simp only [releasedCounts, List.mem_cons, not_or] at q
      exact (r2 x (by simp [droppedCounts, q])).trans (c4 x (by simp [q]))
    have n1 : r.scalar "nodeCount" = p.scalar "nodeCount" := by
      rw [r2 _ (by decide), oc.scalars _ (by decide), cb]
    have n2 : r.scalar "pairCount" = p.scalar "pairCount" := by
      rw [r2 _ (by decide), cc]
    have nn := naturals_local (p := p) e r (fun x _ => by rw [ra]) (fun x hx => by
      rw [rs]; refine set_other _ ?_; rintro rfl; exact absurd hx (by decide)) ke
    have n3 : r.scalar "naturalCount" = p.scalar "naturalCount" := by
      rw [rs, set_other _ (by decide), ce]
    have fs := frame_store (t := r) levels (r4 _ (by decide)) fun x hx => r3 x (by revert x; decide)
    have five : ∀ x ∈ ["nodeTag", "nodeLeft", "nodeRight", "nodeBound", "nodeFree"], ∀ i, i < p.scalar "nodeCount" →
        r.array x i = p.array x i := fun x hx i l => by
      rw [← na.stay x hx i l]
      by_cases q : x = "nodeFree"
      · subst q; rw [r1 _ (by decide), oc.arrays _ (by decide), kb i l]
      · have q' : x ∉ ["work", "naturalHead"] ∧ x ∉ ["pairHead"] ∧ x ∉ ["temporaryHead", "nodeFree"] := by revert x; decide
        rw [r1 _ q'.1, oc.arrays _ q'.2.1, ob.arrays _ q'.2.2]
    have two : ∀ x ∈ ["pairFirst", "pairSecond", "pairNext"], ∀ i, i < p.scalar "pairCount" → r.array x i = p.array x i := fun x hx i l => by
      rw [← wp.stay x hx i l, r3 x (by revert x; decide)]
    have sw : Swells p r := ⟨nn.more, nn.low, fun j _ l => nn.stay _ (by decide) j l, fun j _ l => nn.stay _ (by decide) j l,
      fun j _ l => nn.digits j l⟩
    have nr : Numerals r := by
      refine ⟨nn.count, nn.used, fun x => ?_, fun j j0 j1 => ?_, fun j j0 j1 => (hp.numerals.entry j j0 (by omega)).swells sw j0 (by omega),
        nn.linked, fun i j i0 i1 j0 j1 z q => ?_⟩
      · by_cases z : r.array "naturalHead" x = 0
        · rw [z]; exact ⟨by omega, by omega⟩
        · have := nn.head x z; omega
      · rw [nn.stay _ (by decide) j (by omega), n3]; exact hp.numerals.next j j0 (by omega)
      · refine hp.numerals.single i j i0 (by omega) j0 (by omega) ?_ fun k hk => ?_
        · rw [← sw.size i (by omega) (by omega), ← sw.size j (by omega) (by omega)]; exact z
        · have e1 := sw.size i (by omega) (by omega)
          have e2 := sw.size j (by omega) (by omega)
          rw [(hp.numerals.entry i (by omega) (by omega)).limb sw (by omega) (by omega) k hk,
            (hp.numerals.entry j (by omega) (by omega)).limb sw (by omega) (by omega) k (by rw [← e2, ← z, e1]; exact hk)]
          exact q k (by rw [e1]; exact hk)
    have gr : Grow p r := ⟨fun i l q => (fs.2 i l).1 (w.levels.den hp.core.levels q), by omega, by omega, fun x hx i li => five x hx i li.2,
      fun x hx i li => two x hx i li.2, fun _ => ⟨nr, sw⟩⟩
    have pc : PairChains r := by
      have q : ∀ i, pairSlot r i = pairSlot c i := fun i => by
        simp only [pairSlot]; rw [r1 _ (by decide), r1 _ (by decide)]
      refine ⟨?_, ?_⟩
      · simp only [q, Paired]; rw [r1 _ (by decide), r2 _ (by decide)]; exact hc.head
      · simp only [q, Paired]; rw [r1 _ (by decide), r2 _ (by decide)]; exact hc.next
    have clean : ∀ i, r.scalar "nodeCount" ≤ i → r.array "nodeFree" i = 0 := fun i q => by
      rw [r1 _ (by decide), oc.arrays _ (by decide)]; exact zb i (by omega)
    have hd : ∀ x, r.array "temporaryHead" x = 0 := fun x => by
      rw [r1 _ (by decide), oc.arrays _ (by decide)]; exact hb x
    have tb : r.scalar "temporaryBase" = r.scalar "nodeCount" := by rw [r4 _ (by decide), wn.base, n1]
    have ld : r.scalar "loading" = 0 := (r4 _ (by decide)).trans wn.loading
    have emp : ∀ x ∈ cacheNames, ∀ i, r.array x i = 0 := fun x hx i => by
      have q : x ∉ ["temporaryHead", "nodeFree"] ∧ x ∉ ["pairHead"] ∧ x ∉ ["work", "naturalHead"] := by revert x; decide
      rw [r1 _ q.2.2, oc.arrays _ q.2.1, ob.arrays _ q.1]; exact za x hx i
    have kn := nn.count
    have ku := nn.used
    refine h r ⟨⟨fs.1, by omega, by have := hp.core.pairCount; omega, fun i li => ?_, clean, fun x => ?_, fun x q => ?_⟩,
      ⟨fun x => ?_, fun x => .inl (hd x), fun k k0 k1 => by omega, fun q => by omega, by omega⟩, nr,
      ⟨⟨fun x m i q => absurd (emp x m i) q, ?_⟩, ⟨by have := fs.1.count; omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
        ⟨fun _ _ _ _ => rfl, clean, ⟨fun x q => absurd (hd x) q, fun i a b => by omega⟩, by omega, tb, ld, rfl⟩,
        ⟨pc, by have := hp.core.pairCount; omega, by have := pb.high; have := pb.more; omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
        ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, nn.linked, nn.chains, kn, ku, Int.le_refl _, nn.head, nn.back, nn.fits,
          nn.begin, nn.rising, fun j a b => by omega⟩,
        ⟨by rw [r4 _ (by decide), w.bases.pair, n2], by rw [r4 _ (by decide), w.bases.natural, n3]⟩⟩, hd, emp, by simp [rs]⟩ gr n1 ⟨r3, r4⟩
    · have lp : Live p i := ⟨li.1, by have := li.2; omega⟩
      obtain ⟨m, d, f⟩ := hp.core.facts i lp
      exact ⟨m, gr.holds d, gr.facts lp f⟩
    · by_cases z : r.array "pairHead" x = 0
      · exact .inl z
      · exact .inr (pc.head x z).1
    · by_cases z : r.array "pairNext" x = 0
      · exact .inl z
      · obtain ⟨a, b, _⟩ := pc.next x q z
        exact .inr ⟨a, by have := q.2; omega⟩
    · rw [r3 _ (by decide), wn.table]; exact gr.slot (hp.tables.permanent x)
    · have : r.scalar "cacheCount" = 0 := by
        rw [r2 _ (by decide), oc.scalars _ (by decide), ob.scalars _ (by decide), ca]
      omega

/-- `check_declaration` and then `release`, for each kind of declaration: axioms, quotients, inductive types,
definitions, theorems, and opaque values. The work cannot change a permanent term. The one condition is that the store
of universe levels is correct after the work. -/
theorem turn_sound {p : State} {n m : Nat} (hp : Rested p) :
    Runs program n "check_declaration" [] p fun _ u => Store u →
      Runs program m "release" [] u fun _ r => Rested r ∧ ∀ i t, Holds p i t → Holds r i t := by
  intro x u e st
  have w := sturdy_keep (p := p) n _ (by decide) _ _ (fun k f hk hf => by
    cases hk; simp [f_check_declaration, enter] at hf; subst hf; exact ⟨by decide, by decide⟩) hp.sturdy x u e
  exact release_spec hp w st fun r hr g _ _ => ⟨hr, fun i t h => g.holds h⟩

open Lanoda.Full in
/-- `check_declaration` and then `release`, for a theorem, an opaque value, or a definition whose name is not a known operation. The type and the value are correct in the theory,
the state after `release` is ready for the next declaration, and each permanent term keeps its meaning. This theorem
does not need the condition about universe levels. -/
theorem declaration_turn {W : World} {us : List Nat} (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e' : Meant W us R)
    (ty : Tidy (typing sw inj uniq cons R e') us) (k0 : Maintains W us R)
    (un : HasUnits W us R) (rc : HasRecords W us R) (hh : HasHidden W us R) (cp : Computes R) (sg : HasSingles W us R)
    (qt : Quotients R)
    {nat : Nat} (nu : Numbering W R nat) (ca : Calculates W us R nat)
    (o : Open (typing sw inj uniq cons R e') (AllFields W)) {N : Int → Int} (pos : ∀ k, 0 ≤ N k) {n m s} {c k : Int} {t v : Term} {x y : Expr}
    (hp : Rested s) (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = k) (kind : k = 2 ∨ k = 3 ∨ k = 4)
    (out : k = 2 → s.array "nameKnown" c < 4 ∨ 17 < s.array "nameKnown" c)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t ∧
      Holds u (u.array "constantValue" c) v)
    (ct : Closes t) (cv : Closes v) (st : Sees (fun _ => none) 0 t x) (sv : Sees (fun _ => none) 0 v y) :
    Runs program n "check_declaration" [] s fun _ u => Accepted W us k x y ∧
      (k = 3 → Certified W us N (s.array "nameKnown" c) x) ∧
      Runs program m "release" [] u fun _ r => Rested r ∧ ∀ i t, Holds s i t → Holds r i t := by
  intro z u e
  obtain ⟨a, b, d⟩ := declaration_sound sw lw inj uniq cons R e' ty k0 un rc hh cp sg qt nu ca o pos en ek kind nm fresh start ct cv st sv
    (K2 := fun _ => True) (fun _ _ _ _ _ _ _ => runs_any fun _ _ => trivial) z u e
  exact ⟨a, d, turn_sound hp z u e (b.store out)⟩

/-- A state without terms. -/
def blank : State where
  scalar x := if x ∈ ["nodeCount", "pairCount", "naturalCount", "temporaryBase", "pairBase", "naturalBase"] then 1
    else if x = "levelCount" then 2 else 0
  array a i := if a = "levelTag" ∧ i = 1 then 1 else 0

/-- The condition `Rested` is possible: the state without terms has it. -/
theorem blank_rested : Rested blank := by
  have z : ∀ a, a ≠ "levelTag" → ∀ i, blank.array a i = 0 := fun a q i => by simp [blank, q]
  have t : ∀ i, blank.array "levelTag" i = if i = 1 then 1 else 0 := fun i => by simp [blank]
  have n1 : blank.scalar "nodeCount" = 1 := by decide
  have n2 : blank.scalar "pairCount" = 1 := by decide
  have n3 : blank.scalar "naturalCount" = 1 := by decide
  have n4 : blank.scalar "limbCount" = 0 := by decide
  have n5 : blank.scalar "levelCount" = 2 := by decide
  have n6 : blank.scalar "temporaryBase" = 1 := by decide
  have n7 : blank.scalar "loading" = 0 := by decide
  have n8 : blank.scalar "cacheCount" = 0 := by decide
  have st : Store blank := by
    refine ⟨by omega, fun i q => by rw [t, if_neg (by omega)], fun i q => ?_, fun i => by simp [z], by simp [t], by simp [t], fun i _ => z _ (by decide) i⟩
    have : i = 1 := Classical.byContradiction fun c => q (by rw [t, if_neg c])
    exact ⟨.zero, .zero (by rw [t, if_pos this]), fun _ => by simp [Closed]⟩
  have nm := numerals_empty (s := { blank with array := fun _ _ => 0 }) (fun _ _ => rfl) n3 n4
  have nu : Numerals blank := (Unmoved.of (s := { blank with array := fun _ _ => 0 }) (t := blank) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i) (by funext i; exact z _ (by decide) i)
    (by funext i; exact z _ (by decide) i) rfl rfl).numerals nm
  have emp : ∀ a ∈ cacheNames, ∀ i, blank.array a i = 0 := fun a m => z a (by rintro rfl; revert m; decide)
  refine ⟨⟨st, by omega, by omega, fun i l => ?_, fun i _ => z _ (by decide) i, fun h => .inl (z _ (by decide) h), fun p _ => .inl (z _ (by decide) p)⟩,
    ⟨fun h => .inl (z _ (by decide) h), fun h => .inl (z _ (by decide) h), fun h _ _ => .inl (z _ (by decide) h), fun q => by omega, by omega⟩, nu,
    ⟨⟨fun a m i q => absurd (emp a m i) q, by omega⟩, ⟨by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun i _ => z _ (by decide) i, ⟨fun h q => absurd (z _ (by decide) h) q, fun i a b => by omega⟩, by omega, by omega, n7, rfl⟩,
      ⟨⟨fun h q => absurd (z _ (by decide) h) q, fun p q => by have := q.1; have := q.2; omega⟩, by omega, by omega, Int.le_refl _, fun _ _ _ _ => rfl⟩,
      ⟨Int.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl, fun j a b => by omega,
        ⟨z _ (by decide) 0, fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun i j a b c => by omega⟩, by omega, by omega, Int.le_refl _,
        fun h q => absurd (z _ (by decide) h) q, fun j a b => by omega, fun j a b => by rw [z _ (by decide), z _ (by decide)]; omega,
        fun j a b => by rw [z _ (by decide)]; omega, fun i j a b c => by omega, fun j a b => by omega⟩,
      ⟨by decide, by decide⟩⟩, fun h => z _ (by decide) h, emp, by decide⟩
  have := l.1; have := l.2; omega

end Lanoda.Shell
