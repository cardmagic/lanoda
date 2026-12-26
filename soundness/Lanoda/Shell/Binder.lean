import Lanoda.Shell.Infer
namespace Lanoda.Shell
open Kernel

/-- The local variables `L, L + 1, ...` with the types `Ts`, from the newest to the oldest. -/
def locals (L : Nat) (Ts : List Term) : List Term :=
  (Ts.mapIdx fun i T => Term.free (L + i) T).reverse

theorem locals_length (L Ts) : (locals L Ts).length = Ts.length := by simp [locals]

theorem locals_snoc (L Ts D) : locals L (Ts ++ [D]) = .free (L + Ts.length) D :: locals L Ts := by
  simp [locals, List.mapIdx_append]

theorem locals_mem {L Ts x} (h : x ∈ locals L Ts) :
    ∃ i, ∃ q : i < Ts.length, x = .free (L + i) Ts[i] := by
  simp only [locals, List.mem_reverse, List.mem_mapIdx] at h
  obtain ⟨i, q, e⟩ := h
  exact ⟨i, q, e.symm⟩

theorem locals_bound {L Ts} : ∀ x ∈ locals L Ts, Term.bound x = 0 := fun x h => by
  obtain ⟨_, _, rfl⟩ := locals_mem h; rfl

theorem locals_top {L Ts} : ∀ x ∈ locals L Ts, Term.top x ≤ L + Ts.length := fun x h => by
  obtain ⟨_, _, rfl⟩ := locals_mem h; simp only [Term.top]; omega

theorem fill_top {xs : List Term} {n} (hx : ∀ x ∈ xs, Term.top x ≤ n) : ∀ {t : Term} {k},
    t.top ≤ n → (t.fill xs k).top ≤ n := by
  intro t
  induction t with
  | var m =>
    intro k _
    simp only [Term.fill]
    split
    · simp [Term.top]
    · cases q : xs[m - k]? with
      | some v => exact hx v (List.mem_of_getElem? q)
      | none => simp [Term.top]
  | app f a x y =>
    intro k h; simp only [Term.top, Term.fill] at h ⊢
    have := x (k := k) (by omega); have := y (k := k) (by omega); omega
  | lam f a x y =>
    intro k h; simp only [Term.top, Term.fill] at h ⊢
    have := x (k := k) (by omega); have := y (k := k + 1) (by omega); omega
  | pi f a x y =>
    intro k h; simp only [Term.top, Term.fill] at h ⊢
    have := x (k := k) (by omega); have := y (k := k + 1) (by omega); omega
  | letE t v b x y z =>
    intro k h; simp only [Term.top, Term.fill] at h ⊢
    have := x (k := k) (by omega); have := y (k := k) (by omega)
    have := z (k := k + 1) (by omega); omega
  | proj f i e x => intro k h; simp only [Term.top, Term.fill] at h ⊢; exact x h
  | _ => intro k h; exact h

/-- Two abstractions of neighboring variables are one abstraction. -/
theorem bind_bind (L c : Nat) : ∀ {t : Term} {k},
    (t.bind (L + c) 1 k).bind L c (k + 1) = t.bind L (c + 1) k := by
  intro t
  induction t with
  | free n t =>
    intro k
    simp only [Term.bind]
    by_cases h : n < L + c
    · by_cases g : n < L
      · simp [Term.bind, h, g]
      · simp only [h, g, ite_true, ite_false, Term.bind]; congr 1; omega
    · simp only [h, show ¬n < L by omega, ite_false, Term.bind]; congr 1; omega
  | app f a x y => intro k; simp only [Term.bind, x, y]
  | lam f a x y => intro k; simp only [Term.bind, x, y]
  | pi f a x y => intro k; simp only [Term.bind, x, y]
  | letE t v b x y z => intro k; simp only [Term.bind, x, y, z]
  | proj f i e x => intro k; simp only [Term.bind, x]
  | _ => intro k; rfl

theorem bind_bound {L c n : Nat} (pos : 0 < c) : ∀ {t : Term} {k}, k + c ≤ n → t.bound ≤ k →
    (t.bind L c k).bound ≤ n := by
  intro t
  induction t generalizing n with
  | free m t => intro k h _; simp only [Term.bind]; split <;> simp only [Term.bound] <;> omega
  | app f a x y =>
    intro k h g; simp only [Term.bind, Term.bound] at g ⊢
    have := x (n := n) (k := k) h (by omega); have := y (n := n) (k := k) h (by omega); omega
  | lam f a x y =>
    intro k h g; simp only [Term.bind, Term.bound] at g ⊢
    have := x (n := n) (k := k) h (by omega)
    have := y (n := n + 1) (k := k + 1) (by omega) (by omega); omega
  | pi f a x y =>
    intro k h g; simp only [Term.bind, Term.bound] at g ⊢
    have := x (n := n) (k := k) h (by omega)
    have := y (n := n + 1) (k := k + 1) (by omega) (by omega); omega
  | letE t v b x y z =>
    intro k h g; simp only [Term.bind, Term.bound] at g ⊢
    have := x (n := n) (k := k) h (by omega); have := y (n := n) (k := k) h (by omega)
    have := z (n := n + 1) (k := k + 1) (by omega) (by omega); omega
  | proj f i e x => intro k h g; simp only [Term.bind, Term.bound] at g ⊢; exact x h g
  | _ => intro k h g; simp only [Term.bind, Term.bound] at g ⊢; omega

theorem abs_bound {L c n : Nat} {t : Term} (h : c ≤ n) (k : t.bound = 0) : (t.abs L c).bound ≤ n := by
  simp only [Term.abs]
  split
  · omega
  · exact bind_bound (by omega) (by omega) (by omega)

theorem telescope_bound {j L B} : ∀ {Ts : List Term} {i}, (∀ T ∈ Ts, Term.bound T = 0) →
    Term.bound B ≤ i + Ts.length → (telescope j L i Ts B).bound ≤ i
  | [], i, _, h => h
  | T :: Ts, i, k, h => by
    have a := abs_bound (L := L) (Nat.le_refl i) (k T (by simp))
    have b := telescope_bound (j := j) (L := L) (B := B) (Ts := Ts) (i := i + 1)
      (fun x hx => k x (by simp [hx])) (by simp at h; omega)
    simp only [telescope, binder]
    split <;> simp only [Term.bound] <;> omega

theorem abs_pi (L c : Nat) (D B : Term) :
    (Term.pi D (B.bind (L + c) 1 0)).abs L c = .pi (D.abs L c) (B.abs L (c + 1)) := by
  by_cases h : c = 0
  · subst h; simp [Term.abs]
  · simp only [Term.abs, h, ite_false, Nat.add_one_ne_zero, Term.bind]
    rw [show (1 : Nat) = 0 + 1 from rfl, bind_bind]

theorem telescope_snoc (j L D b) : ∀ (Ts : List Term) (i), telescope j L i (Ts ++ [D]) b =
    telescope j L i Ts (binder j (D.abs L (i + Ts.length)) b)
  | [], i => by simp [telescope]
  | T :: Ts, i => by
    simp only [List.cons_append, telescope, telescope_snoc j L D b Ts (i + 1), List.length_cons]
    rw [show i + 1 + Ts.length = i + (Ts.length + 1) by omega]

/-- `push` stops the run when the stack is full. -/
theorem push_room {n s v} {Q : Int → State → Prop}
    (top : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" ≤ 2 ^ 28)
    (h : s.scalar "stackTop" < 2 ^ 28 → Q 0 (pushed s v)) : Runs program n "push" [v] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push) rfl rfl ?_
    have w : wrap (s.scalar "stackTop" + 1) = s.scalar "stackTop" + 1 :=
      wrap_small (by omega) (by omega)
    have cap : (program.width "stack").capacity = 268435456 := by decide
    simp [f_push, binary, w]
    intros
    exact h (by omega)

theorem soft_kept {e s t} (k : KeptBy e s t) : Soft s t :=
  ⟨k.core, k.tables, k.grow, ⟨fun a m => k.outside.arrays a fun e => m (by simp [quietNames, e]),
    fun a m => k.outside.scalars a fun e => m (by
      simp only [quietCounts, List.cons_append, List.mem_cons, List.mem_append] at e ⊢; grind)⟩,
    fun _ => k.stamps⟩

/-- The state while the kernel opens binders. The stack holds a local variable for each binder. -/
structure Opened (R : Setting) (base : Int) (z : State) (L : Nat) (Ts : List Term) (u : State) :
    Prop where
  went : Went R base z u
  context : Context u base L Ts
  top : u.scalar "stackTop" = base + Ts.length

theorem Opened.later {R : Setting} {base z L Ts u v b} (o : Opened R base z L Ts u)
    (w : Went R b u v) (hb : u.scalar "stackTop" ≤ b)
    (e : v.scalar "stackTop" = u.scalar "stackTop") : Opened R base z L Ts v := by
  have t := o.top
  exact ⟨o.went.trans w (by omega),
    ⟨fun i h => by rw [w.low _ (by omega)]; exact w.grow.holds (o.context.entry i h), o.context.range⟩,
    by rw [e]; exact t⟩

/-- `instantiate_telescope` puts the local variables into a term. Earlier fuel pays for it. -/
theorem open_term {R : Setting} {n base z L Ts u j b} {Q : Int → State → Prop}
    (o : Opened R base z L Ts u) (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (hd : Holds u j b)
    (h : ∀ x, Opened R base z L Ts x → Grow u x → cost x ≤ cost u + 1 →
      Holds x (x.scalar "result") (b.fill (locals L Ts) 0) → Q 0 x) :
    Runs program n "instantiate_telescope" [j, base, Ts.length] u Q := by
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have pr := o.context.range
  have tp := o.top
  have rd : Ready u base true (locals L Ts) := by
    refine ⟨o.went.inv.core, o.went.inv.tables, by rw [locals_length]; omega, fun k hk => ?_,
      o.went.inv.stamps, by omega⟩
    rw [locals_length] at hk
    have := o.context.entry (Ts.length - 1 - k) (by omega)
    simp only [locals, List.getElem_reverse, List.getElem_mapIdx, List.length_mapIdx, ite_true,
      List.length_reverse]
    rwa [show base + ((Ts.length - 1 - k : Nat) : Int) = base + Ts.length - 1 - k by omega] at this
  have go := instantiate_telescope_spec (n := n) (Q := Q) rd hd fun x sx => by
    have q4 := soft_substituted sx
    have x1 : x.scalar "stackTop" = u.scalar "stackTop" := sx.outside.scalars _ (by decide)
    have x2 : x.scalar "fuel" = u.scalar "fuel" := sx.outside.scalars _ (by decide)
    have x3 := sx.epoch
    have xs : x.array "stack" = u.array "stack" := sx.outside.arrays _ (by decide)
    have cx : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
    exact h x ⟨o.went.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs])
      (by omega), ⟨fun i hi => by rw [xs]; exact sx.grow.holds (o.context.entry i hi), pr⟩,
      by rw [x1]; exact o.top⟩ sx.grow (by omega) sx.holds
  rwa [locals_length] at go

theorem soft_made {s t m} (k : Made s t m) : Soft s t :=
  ⟨k.core, k.tables, k.grow, ⟨fun a m => k.outside.arrays a fun e => m (by
      simp only [quietNames, storeNames, List.mem_cons, List.mem_append] at e ⊢; grind),
    fun a m => k.outside.scalars a fun e => m (by clear m; revert a; decide)⟩, fun q => by
      rw [k.outside.arrays _ (by decide), k.outside.scalars _ (by decide)]; exact q⟩

/-- `make_node` and `push` make a new local variable of the type `D`. -/
theorem open_local {R : Setting} {n base z L Ts u i D a} {Q : Int → State → Prop}
    (o : Opened R base z L Ts u) (hd : Holds u i D) (ha : a = (L + Ts.length : Nat))
    (h : ∀ x, Opened R base z L (Ts ++ [D]) x → Grow u x → cost x = cost u →
      L + (Ts ++ [D]).length ≤ 65535 → Q 0 x) :
    Runs program n "make_node" [11, a, i] u fun _ y =>
      Runs program n "push" [y.scalar "result"] y Q := by
  subst ha
  refine make_node_spec o.went.inv.core o.went.inv.tables (.free hd) fun y my => ?_
  have q1 := soft_made my
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n3 := num.cost
  have n4 := num.stack
  have pr := o.context.range
  have tp := o.top
  have y1 : y.scalar "stackTop" = u.scalar "stackTop" := my.outside.scalars _ (by decide)
  have y2 : y.scalar "walkEpoch" = u.scalar "walkEpoch" := my.outside.scalars _ (by decide)
  have y3 : y.scalar "fuel" = u.scalar "fuel" := my.outside.scalars _ (by decide)
  have ys : y.array "stack" = u.array "stack" := my.outside.arrays _ (by decide)
  refine push_room (by rw [y1]; exact n4) fun room => ?_
  have q2 := soft_near my.core my.tables (near_pushed y (y.scalar "result"))
  have g := q1.trans q2
  have hx := q2.grow.holds my.holds
  have big := (my.core.of my.holds).numbers
  simp only [Term.top] at big
  have x1 : (pushed y (y.scalar "result")).scalar "stackTop" = u.scalar "stackTop" + 1 := by
    simp [pushed, y1]
  have x2 : (pushed y (y.scalar "result")).scalar "walkEpoch" = u.scalar "walkEpoch" := by
    simp [pushed, y2]
  have x3 : (pushed y (y.scalar "result")).scalar "fuel" = u.scalar "fuel" := by simp [pushed, y3]
  have cx : cost (pushed y (y.scalar "result")) = cost u := by simp only [cost, x2, x3]
  have x4 : ∀ j, j ≠ u.scalar "stackTop" →
      (pushed y (y.scalar "result")).array "stack" j = u.array "stack" j := fun j hj => by
    simp [pushed, setAt, hj, y1, ys]
  have x5 : (pushed y (y.scalar "result")).array "stack" (u.scalar "stackTop") = y.scalar "result" := by
    simp [pushed, setAt, y1]
  have cz := o.went.cost
  refine h _ ⟨o.went.paid g ⟨by omega, by omega, by omega, by omega⟩ (fun j hj => x4 j (by omega))
    (by omega), ⟨fun k hk => ?_, by simp; omega⟩, by rw [x1, tp]; simp; omega⟩ g.grow cx
    (by simp; omega)
  simp only [List.length_append, List.length_singleton] at hk
  by_cases e : k = Ts.length
  · subst e
    rw [← tp, x5]
    simpa using hx
  · rw [x4 _ (by omega)]
    have := g.grow.holds (o.context.entry k (by omega))
    rwa [List.getElem_append_left (by omega)]

/-- What is true before each binder that `infer_lambda` opens. `b` is the rest of the term. -/
structure Lambdas {R : Setting} (T : Typing R) (z s : State) (i c : Int) (t : Term) (f : Frame)
    (u : State) (Ts : List Term) (b : Term) : Prop where
  checked : f "checked" = c
  base : f "base" = s.scalar "stackTop"
  first : f "first" = t.top
  count : f "count" = Ts.length
  opened : Opened R (s.scalar "stackTop") z t.top Ts u
  paid : cost u ≤ cost s + Ts.length
  few : Ts.length ≤ 65535
  body : Holds u (f "body") b
  low : b.top ≤ t.top
  bound : b.bound ≤ Ts.length
  closed : ∀ D ∈ Ts, Term.bound D = 0
  ready : T.ready c (b.fill (locals t.top Ts) 0)
  rule : ∀ B, T.typed c (b.fill (locals t.top Ts) 0) B →
    T.typed c t (telescope 6 t.top 0 Ts (B.abs t.top Ts.length))

def lambdaLoop : Stmt := match f_infer_lambda.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))) => l
  | _ => .skip

theorem lambda_loop {R : Setting} (T : Typing R) {n z s i t c f} (hs : ∀ m ≤ n, SortSpec T m)
    (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z)
    (high : t.top ≤ 65535) (l0 : Lambdas T z s i c t f s [] t) :
    Wp program n lambdaLoop f s fun r g u => r = .next ∧ ∃ Ts b, Lambdas T z s i c t g u Ts b := by
  refine wp_loop (fun g u => ∃ Ts b, Lambdas T z s i c t g u Ts b) ⟨_, _, l0⟩ ?_
  rintro k g u le ⟨Ts, b, a⟩
  simp [binary, truth, a.checked, a.base, a.count]
  have few := a.few
  have w1 : wrap ((Ts.length : Int) + 1) = (Ts.length : Int) + 1 := wrap_small (by omega) (by omega)
  intros
  refine ⟨fun _ => ⟨_, _, a⟩, fun z5 => ?_⟩
  intros
  obtain ⟨D, b', rfl, dD, db⟩ := a.body.lam_of z5
  have bd := a.bound
  have lw := a.low
  simp only [Term.bound, Term.top] at bd lw
  have w2 : wrap (g "first" + (Ts.length : Int)) = ((t.top + Ts.length : Nat) : Int) := by
    rw [a.first, wrap_small (by omega) (by omega)]; omega
  have gl := a.body.live
  have pd := a.paid
  have df := dz.went a.opened.went
  have cc := a.closed
  rw [w1, w2]
  have cD : Closes (D.fill (locals t.top Ts) 0) := Nat.le_zero.1
    (fill_bound locals_bound D 0 (by rw [locals_length]; omega))
  have next : ∀ (y : State) (q : Int), Opened R (s.scalar "stackTop") z t.top Ts y → Grow u y →
      cost y ≤ cost u + 1 → Holds y q (D.fill (locals t.top Ts) 0) →
      (c = 1 → ∃ l, T.typed 1 (D.fill (locals t.top Ts) 0) (.sort l)) →
      Runs program k "make_node" [11, ((t.top + Ts.length : Nat) : Int), q] y fun _ x =>
        Runs program k "push" [x.scalar "result"] x fun _ x => ∃ Ts' b, Lambdas T z s i c t
          (set (set (set g "type" q) "body" (x.array "nodeRight" (g "body"))) "count"
            ((Ts.length : Int) + 1)) x Ts' b := by
    intro y q oy gy cy hq ty
    refine open_local oy hq rfl fun x ox gx cx fx => ?_
    simp only [List.length_append, List.length_singleton] at fx
    refine ⟨Ts ++ [D.fill (locals t.top Ts) 0], b', by simp [a.checked], by simp [a.base],
      by simp [a.first], by simp, ox, by simp; omega, by simp; omega, ?_, by omega, by simp; omega,
      fun E hE => ?_, ?_, fun B hB => ?_⟩
    · have := (gy.trans gx).holds db
      simpa [(gy.trans gx).right gl] using this
    · simp only [List.mem_append, List.mem_singleton] at hE
      rcases hE with h | rfl
      · exact cc E h
      · exact cD
    · have tl := @locals_top t.top Ts
      rw [locals_snoc, fill_cons _ locals_bound]
      exact T.readyLamBody (fill_top tl (by omega)) (fill_top tl (by omega)) ty a.ready
    · rw [locals_snoc, fill_cons _ locals_bound] at hB
      have tl := @locals_top t.top Ts
      have := a.rule _ (T.lam (L := t.top + Ts.length)
        (fill_top tl (by omega)) (fill_top tl (by omega)) ty hB)
      rw [abs_pi] at this
      rw [telescope_snoc]
      simpa [binder] using this
  refine open_term a.opened (by omega) zn dD fun x ox gx cx hx => ?_
  refine ⟨fun c1 => ?_, fun c1 =>
    (next x _ ox gx cx hx fun q => absurd q c1).mono fun _ _ e => e.mono fun _ _ e => by
      intros; exact e⟩
  refine hs k le ox.went.inv (dz.went ox.went) hx cD (c1 ▸ T.readyLam a.ready) fun y l wy ty _ ry => ?_
  have := wy.cost
  exact (next y _ (ox.later wy (Int.le_refl _) ty) (gx.trans wy.grow) (by omega) (wy.grow.holds hx)
    fun _ => ⟨l, ry⟩).mono fun _ _ e => e.mono fun _ _ e => by intros; exact e

/-- The real function `infer_lambda`, when the functions that it calls are correct. -/
theorem infer_lambda_step {R : Setting} (T : Typing R) {n z s i t c}
    {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m) (hs : ∀ m < n, SortSpec T m)
    (wz : Went R (s.scalar "stackTop") z s) (paid : cost s + 2 ^ 32 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (hd : Holds s i t) (cl : Closes t) (rd : T.ready c t)
    (h : ∀ u A, Went R (s.scalar "stackTop") z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) :
    Runs program n "infer_lambda" [i, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_lambda) rfl rfl ?_
    have ft := wz.inv.core.of hd
    have high := ft.numbers
    have num := wz.inv.numbers
    have n4 := num.stack
    have cl' : t.bound = 0 := cl
    have loop := lambda_loop (n := n) (i := i) (c := c)
      (f := set (set (set (set (set (set (set (fun x => 0) "checked" c) "term" i) "base"
        (s.scalar "stackTop")) "first" (s.array "nodeFree" i)) "body" i) "count" 0) "type" 0)
      T (fun m hm => hs m (by omega)) paid zn dz high
      ⟨by simp, by simp, by simp [ft.top], by simp, ⟨wz, ⟨by simp, by simp; omega⟩, by simp⟩, by simp,
        by simp, by simpa using hd, Nat.le_refl _, by omega, by simp, by
          rw [show locals t.top [] = [] from rfl, fill_closed _ (by omega)]; exact rd, fun B hB => by
          rw [show locals t.top [] = [] from rfl, fill_closed _ (by omega)] at hB
          simpa [telescope, Term.abs] using hB⟩
    simp only [lambdaLoop, f_infer_lambda] at loop
    simp [f_infer_lambda, binary, truth]
    intros
    refine loop.mono fun r g u ⟨e, Ts, b, a⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    have few := a.few
    have pd := a.paid
    have tp := a.opened.top
    have bd := a.bound
    simp only [a.checked, a.base, a.count]
    refine open_term a.opened (by omega) zn a.body fun x ox gx cx hx => ?_
    have cb : Closes (b.fill (locals t.top Ts) 0) := Nat.le_zero.1
      (fill_bound locals_bound b 0 (by rw [locals_length]; omega))
    refine hi n (by omega) ox.went.inv (dz.went ox.went) hx cb a.ready fun y B wy ty hy ry cy => ?_
    have oy := ox.later wy (Int.le_refl _) ty
    have ny := oy.went.inv.numbers
    have y1 := ny.fuel
    have y2 := ny.epoch
    have y4 := ny.stack
    have y5 := wy.cost
    have ey : cost y = y.scalar "walkEpoch" + 2 ^ 32 * y.scalar "fuel" := rfl
    refine bind_telescope_spec oy.went.inv.core oy.went.inv.tables (.inr rfl) hy oy.context
      oy.went.inv.stamps (by omega) fun v kv hv => ?_
    have q1 := soft_kept kv
    have v1 : v.scalar "fuel" = y.scalar "fuel" := kv.outside.scalars _ (by decide)
    have v2 := kv.epoch
    have q2 := soft_near q1.core q1.tables (near_top v (s.scalar "stackTop"))
    have cz : cost v = v.scalar "walkEpoch" + 2 ^ 32 * v.scalar "fuel" := rfl
    have ct : cost { v with scalar := set v.scalar "stackTop" (s.scalar "stackTop") } = cost v := by
      simp [cost]
    intros
    refine h _ _ (oy.went.paid (q1.trans q2) ⟨by simp; omega, by simp; omega, by omega, by simp; omega⟩
      (fun j _ => ?_) (by omega)) (by simp) (by simpa using q2.grow.holds hv) (a.rule B ry)
      (Nat.le_zero.1 (telescope_bound a.closed ?_))
    · show v.array "stack" j = _
      rw [kv.outside.arrays _ (by decide)]
    · have cB : B.bound = 0 := cy
      exact abs_bound (by omega) cB

theorem Simplifies.refl (a b) : Simplifies (.imax a b) a b := ⟨fun _ => rfl, fun _ x y => ⟨x, y⟩⟩

/-- The real function `level_impredicative`, with the exact level that it makes. -/
theorem impredicative_exact {n s i j a b Q} (hs : Store s) (hi : Den s i a) (hj : Den s j b)
    (h : ∀ t r, Store t → Extends s t → t.scalar "fuel" = s.scalar "fuel" →
      Den t (t.scalar "result") r → Simplifies r a b → Q 0 t) :
    Runs program n "level_impredicative" [i, j] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_level_impredicative) rfl rfl ?_
    have zb : j = 1 → b = .zero := by rintro rfl; exact hj.unique (den_zero hs)
    have za : i = 1 → a = .zero := by rintro rfl; exact hi.unique (den_zero hs)
    have ab : i = j → a = b := by rintro rfl; exact hi.unique hj
    have left : ∀ {k r}, Den s k r → Simplifies r a b →
        Q 0 { s with scalar := set s.scalar "result" k } := fun {k r} dk sr =>
      h _ r (hs.scalar (by decide)) (extends_result s k) (by simp)
        (by simpa using (extends_result s k).keep _ _ dk) sr
    have r1 : j = 1 ∨ i = 1 ∨ i = j → Simplifies b a b := fun c => ⟨fun v => by
      rcases c with c | c | c
      · rw [zb c]; rfl
      · rw [za c]; simp only [Level.eval]; split
        · assumption
        · exact (Nat.zero_max _).symm
      · rw [ab c]; simp only [Level.eval]; split
        · assumption
        · exact (Nat.max_self _).symm, fun _ _ y => y⟩
    have upper : s.array "levelTag" j = 2 → (Level.max a b).Equiv (.imax a b) := by
      intro e v
      cases hj <;> first | omega | simp [Level.eval]
    have m := make_level_spec (n := n) (Q := fun _ => Q 0) hs (.imax hi hj) fun t x y z e =>
      h t _ x y z e (.refl a b)
    have u : s.array "levelTag" j = 2 → i ≠ j → j ≠ 1 → i ≠ 1 →
        Runs program n "level_maximum" [i, j] s fun _ => Q 0 := by
      intro c n1 n2 n3
      cases n with
      | zero => exact runs_zero
      | succ n =>
        refine runs_succ (k := f_level_maximum) rfl rfl ?_
        have m := make_level_spec (n := n) (Q := fun _ => Q 0) hs (.max hi hj) fun t x y z e =>
          h t _ x y z e ⟨upper c, fun _ x y => ⟨x, y⟩⟩
        simp [f_level_maximum, binary, truth, n1, n2, n3]
        exact m
    have l := fun c => left hj (r1 c)
    simp [f_level_impredicative, binary, truth]
    grind

/-- `P` is what is left of the function type `t` after the kernel opens the binders `Ts`. -/
inductive Opens (L : Nat) (t : Term) : List Term → Term → Prop
  | nil : Opens L t [] t
  | snoc {Ts D b} : Opens L t Ts (.pi D b) → D.top ≤ L + Ts.length → b.top ≤ L + Ts.length →
      Opens L t (Ts ++ [D]) (b.fill [.free (L + Ts.length) D] 0)

theorem Opens.last {L t Ts E P} (h : Opens L t (Ts ++ [E]) P) : ∃ b, Opens L t Ts (.pi E b) ∧
    E.top ≤ L + Ts.length ∧ b.top ≤ L + Ts.length ∧
    P = b.fill [.free (L + Ts.length) E] 0 := by
  have go : ∀ {l}, Opens L t l P → l = Ts ++ [E] → ∃ b, Opens L t Ts (.pi E b) ∧
      E.top ≤ L + Ts.length ∧ b.top ≤ L + Ts.length ∧
      P = b.fill [.free (L + Ts.length) E] 0 := by
    intro l h
    induction h with
    | nil => intro e; simp at e
    | snoc o x y _ =>
      intro e
      obtain ⟨q1, q2⟩ := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at q2
      subst q1 q2
      exact ⟨_, o, x, y, rfl⟩
  exact go h rfl

theorem Opens.get {L t Ts P} (h : Opens L t Ts P) : ∀ {k} (hk : k < Ts.length),
    ∃ b, Opens L t (Ts.take k) (.pi Ts[k] b) := by
  induction h with
  | nil => intro k hk; simp at hk
  | @snoc Ts D b o x y ih =>
    intro k hk
    by_cases e : k < Ts.length
    · obtain ⟨b', q⟩ := ih e
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left e]
      exact ⟨b', q⟩
    · obtain rfl : k = Ts.length := by simp at hk; omega
      exact ⟨b, by simpa using o⟩

theorem Opens.ready {R : Setting} (T : Typing R) {c L t Ts P} (h : Opens L t Ts P) (r : T.ready c t) :
    (c = 1 → ∀ D ∈ Ts, ∃ l, T.typed 1 D (.sort l)) → T.ready c P := by
  induction h with
  | nil => exact fun _ => r
  | snoc _ x y ih =>
    intro h
    exact T.readyPiBody x y (fun q => h q _ (by simp)) (ih fun q D m => h q D (by simp [m]))

/-- What is true before each binder that `infer_forall` opens. `b` is the rest of the term. -/
structure Foralls {R : Setting} (z s : State) (c : Int) (t : Term) (f : Frame)
    (u : State) (Ts : List Term) (b : Term) : Prop where
  checked : f "checked" = c
  base : f "base" = s.scalar "stackTop"
  first : f "first" = t.top
  count : f "count" = Ts.length
  opened : Opened R (s.scalar "stackTop") z t.top Ts u
  paid : cost u ≤ cost s + Ts.length
  few : Ts.length ≤ 65535
  body : Holds u (f "body") b
  low : b.top ≤ t.top
  bound : b.bound ≤ Ts.length
  closed : ∀ D ∈ Ts, Term.bound D = 0
  opens : Opens t.top t Ts (b.fill (locals t.top Ts) 0)

theorem Holds.pi_parts {s i t} (h : Holds s i t) (e : tagOf s i = 6) : ∃ D b, t = .pi D b ∧
    Holds s (s.array "nodeLeft" i) D ∧ Holds s (s.array "nodeRight" i) b := by
  cases h with
  | pi v e x y => exact ⟨_, _, rfl, x, y⟩
  | _ => simp_all

def forallLoop : Stmt := match f_infer_forall.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _)))))) => l
  | _ => .skip

theorem forall_loop {R : Setting} {n z s t c f}
    (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (high : t.top ≤ 65535) (l0 : Foralls (R := R) z s c t f s [] t) :
    Wp program n forallLoop f s fun r g u => r = .next ∧ ∃ Ts b, Foralls (R := R) z s c t g u Ts b := by
  refine wp_loop (fun g u => ∃ Ts b, Foralls (R := R) z s c t g u Ts b) ⟨_, _, l0⟩ ?_
  rintro k g u le ⟨Ts, b, a⟩
  simp [binary, truth, a.base, a.count]
  have few := a.few
  have w1 : wrap ((Ts.length : Int) + 1) = (Ts.length : Int) + 1 := wrap_small (by omega) (by omega)
  intros
  refine ⟨fun _ => ⟨_, _, a⟩, fun z5 => ?_⟩
  intros
  obtain ⟨D, b', rfl, dD, db⟩ := a.body.pi_parts z5
  have bd := a.bound
  have lw := a.low
  simp only [Term.bound, Term.top] at bd lw
  have w2 : wrap (g "first" + (Ts.length : Int)) = ((t.top + Ts.length : Nat) : Int) := by
    rw [a.first, wrap_small (by omega) (by omega)]; omega
  have gl := a.body.live
  have pd := a.paid
  have cc := a.closed
  rw [w1, w2]
  have cD : Closes (D.fill (locals t.top Ts) 0) := Nat.le_zero.1
    (fill_bound locals_bound D 0 (by rw [locals_length]; omega))
  refine open_term a.opened (by omega) zn dD fun y oy gy cy hq => ?_
  have go := open_local (n := k) (Q := fun _ x => ∃ Ts' b, Foralls (R := R) z s c t
      (set (set (set g "type" (y.scalar "result")) "body" (x.array "nodeRight" (g "body"))) "count"
        ((Ts.length : Int) + 1)) x Ts' b) oy hq rfl fun x ox gx cx fx => by
    simp only [List.length_append, List.length_singleton] at fx
    have tl := @locals_top t.top Ts
    refine ⟨Ts ++ [D.fill (locals t.top Ts) 0], b', by simp [a.checked], by simp [a.base],
      by simp [a.first], by simp, ox, by simp; omega, by simp; omega, ?_, by omega, by simp; omega,
      fun E hE => ?_, ?_⟩
    · have := (gy.trans gx).holds db
      simpa [(gy.trans gx).right gl] using this
    · simp only [List.mem_append, List.mem_singleton] at hE
      rcases hE with h | rfl
      · exact cc E h
      · exact cD
    · rw [locals_snoc, fill_cons _ locals_bound]
      exact .snoc a.opens (fill_top tl (by omega)) (fill_top tl (by omega))
  exact go.mono fun _ _ e => e.mono fun _ _ e => by intros; exact e

theorem soft_built {s t l} (b : Built s t l) (hs : Core s) (ht : Tables s) : Soft s t := by
  obtain ⟨x, y, m⟩ := b.kept hs ht
  exact ⟨x, y, m.grow, ⟨fun a m => b.outside.arrays a fun e => m (by simp [quietNames, e]),
    fun a m => b.outside.scalars a fun e => m (by
      simp only [quietCounts, List.cons_append, List.mem_cons, List.mem_append] at e ⊢; grind)⟩,
    fun q => by rw [b.outside.scalars _ (by decide), b.ext.arrays _ (by decide)]; exact q⟩

def checkLoop : Stmt := match f_infer_forall.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq (.ite _ (.seq _ l) _) _)))))))) => l
  | _ => .skip
def levelLoop : Stmt := match f_infer_forall.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _
      (.seq l _)))))))))))) => l
  | _ => .skip

/-- The state after more work with the same local variables. -/
structure Still (R : Setting) (base : Int) (z : State) (L : Nat) (Ts : List Term) (u v : State) :
    Prop where
  opened : Opened R base z L Ts v
  grow : Grow u v
  cost : cost v ≤ cost u

theorem Still.later {R : Setting} {base z L Ts u v w b} (o : Still R base z L Ts u v)
    (k : Went R b v w) (hb : v.scalar "stackTop" ≤ b)
    (e : w.scalar "stackTop" = v.scalar "stackTop") : Still R base z L Ts u w :=
  ⟨o.opened.later k hb e, o.grow.trans k.grow, Int.le_trans k.cost o.cost⟩

/-- The second loop of `infer_forall` checks that the type of each local variable is a type. -/
theorem check_loop {R : Setting} (T : Typing R) {n base z L Ts u f t P} (hs : ∀ m ≤ n, SortSpec T m)
    (dz : Defines R z) (o : Opened R base z L Ts u) (few : Ts.length ≤ 65535)
    (op : Opens L t Ts P) (rd : T.ready 1 t)
    (closed : ∀ D ∈ Ts, Term.bound D = 0) (fb : f "base" = base) (fi : f "index" = 0)
    (fc : f "count" = (Ts.length : Int)) :
    Wp program n checkLoop f u fun r g v => r = .next ∧ g "checked" = f "checked" ∧ g "base" = base ∧
      g "count" = (Ts.length : Int) ∧ g "body" = f "body" ∧ Still R base z L Ts u v ∧
      ∀ D ∈ Ts, ∃ l, T.typed 1 D (.sort l) := by
  refine wp_loop (fun g v => ∃ k : Nat, g "index" = (k : Int) ∧ k ≤ Ts.length ∧ g "checked" = f "checked" ∧
    g "base" = base ∧ g "count" = (Ts.length : Int) ∧ g "body" = f "body" ∧ Still R base z L Ts u v ∧
    ∀ i (h : i < Ts.length), i < k → ∃ l, T.typed 1 Ts[i] (.sort l))
    ⟨0, fi, by omega, rfl, fb, fc, rfl, ⟨o, .refl u, Int.le_refl _⟩, fun _ _ h => by omega⟩ ?_
  rintro m g v le ⟨k, g1, g2, g3, g4, g5, g6, st, ty⟩
  have pr := st.opened.context.range
  have tp := st.opened.top
  have n4 := st.opened.went.inv.numbers.stack
  have w1 : wrap (base + (k : Int)) = base + k := wrap_small (by omega) (by omega)
  have w2 : wrap ((k : Int) + 1) = (k : Int) + 1 := wrap_small (by omega) (by omega)
  simp [binary, truth, g1, g3, g4, g5, g6, w1, w2]
  refine ⟨fun q => ⟨st, fun D hD => ?_⟩, fun q => ?_⟩
  · obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hD
    exact ty i h (by omega)
  · intros
    have hk : k < Ts.length := by omega
    obtain ⟨b, ob⟩ := op.get hk
    have rk : T.ready 1 Ts[k] := T.readyPi (ob.ready T rd fun _ D hD => by
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hD
      simp only [List.length_take] at h
      rw [List.getElem_take]
      exact ty i (by omega) (by omega))
    refine hs m le st.opened.went.inv (dz.went st.opened.went) (st.opened.context.entry k hk).free_of.2
      (closed _ (List.getElem_mem hk)) rk fun x l wx tx _ rx => ?_
    refine ⟨k + 1, by omega, by omega, st.later wx (Int.le_refl _) tx, fun i h hi => ?_⟩
    by_cases e : i = k
    · subst e; exact ⟨l, rx⟩
    · exact ty i h (by omega)

/-- The last loop of `infer_forall` makes the level of the function type. -/
theorem level_loop {R : Setting} (T : Typing R) {n base z t Ts u f c P m} (hs : ∀ m ≤ n, SortSpec T m)
    (dz : Defines R z) (o : Opened R base z t.top Ts u) (few : Ts.length ≤ 65535)
    (closed : ∀ D ∈ Ts, Term.bound D = 0) (ck : c = 1 → ∀ D ∈ Ts, ∃ l, T.typed 1 D (.sort l))
    (rd : T.ready c t)
    (op : Opens t.top t Ts P) (tp : T.typed c P (.sort m)) (dm : Den u (f "level") m)
    (fb : f "base" = base) (fi : f "index" = (Ts.length : Int)) :
    Wp program n levelLoop f u fun r g v => r = .next ∧ g "base" = base ∧
      Still R base z t.top Ts u v ∧ ∃ l, Den v (g "level") l ∧ T.typed c t (.sort l) := by
  refine wp_loop (fun g v => ∃ (k : Nat) (P : Term) (m : Level), g "index" = (k : Int) ∧ k ≤ Ts.length ∧
    g "base" = base ∧ Still R base z t.top Ts u v ∧ Opens t.top t (Ts.take k) P ∧
    T.typed c P (.sort m) ∧ Den v (g "level") m)
    ⟨Ts.length, P, m, fi, Nat.le_refl _, fb, ⟨o, .refl u, Int.le_refl _⟩, by simpa using op, tp, dm⟩ ?_
  rintro j g v le ⟨k, P, m, g1, g2, g3, st, op, tp, dm⟩
  have pr := st.opened.context.range
  have tt := st.opened.top
  have n4 := st.opened.went.inv.numbers.stack
  simp [binary, truth, g1, g3]
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = 0 := by omega
    generalize e : Ts.take 0 = l at op
    cases op with
    | nil => exact ⟨st, m, dm, tp⟩
    | snoc _ _ _ => simp at e
  · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have w0 : wrap (((k + 1 : Nat) : Int) - 1) = k := by rw [wrap_small (by omega) (by omega)]; omega
    have w1 : wrap (base + (k : Int)) = base + k := wrap_small (by omega) (by omega)
    have hk : k < Ts.length := by omega
    have w2 : wrap (k : Int) = k := wrap_small (by omega) (by omega)
    simp only [Int.natCast_add, Int.natCast_one] at w0
    simp [w0, w1, w2]
    intros
    have rk : T.ready 0 Ts[k] := by
      have op' := op
      rw [List.take_succ_eq_append_getElem hk] at op'
      obtain ⟨b, ob, _⟩ := op'.last
      have r := T.readyPi (ob.ready T rd fun q D hD => ck q D (List.mem_of_mem_take hD))
      by_cases c1 : c = 1
      · subst c1
        obtain ⟨l, h⟩ := ck rfl _ (List.getElem_mem hk)
        exact T.readyTerm r h
      · exact T.readyPlain c1 r
    refine hs j le st.opened.went.inv (dz.went st.opened.went) (st.opened.context.entry k hk).free_of.2
      (closed _ (List.getElem_mem hk)) rk fun x l wx tx dx rx => ?_
    have sx := st.later wx (Int.le_refl _) tx
    refine impredicative_exact sx.opened.went.inv.core.levels dx (wx.grow.level _ _ dm)
      fun y r y1 y2 y3 y4 y5 => ?_
    have by' : Built x y r := ⟨y1, y2, y3, y4.means⟩
    have qy := soft_built by' sx.opened.went.inv.core sx.opened.went.inv.tables
    have num := sx.opened.went.inv.numbers
    have e1 : y.scalar "stackTop" = x.scalar "stackTop" := by'.outside.scalars _ (by decide)
    have e2 : y.scalar "walkEpoch" = x.scalar "walkEpoch" := by'.outside.scalars _ (by decide)
    have e3 : y.array "stack" = x.array "stack" := by'.outside.arrays _ (by decide)
    have ec : cost y = cost x := by simp only [cost, e2, y3]
    have wy : Went R (x.scalar "stackTop") x y := qy.went sx.opened.went.inv
      ⟨by rw [y3]; exact num.fuel, by rw [e2]; exact num.epoch, by rw [ec]; exact num.cost,
        by rw [e1]; exact num.stack⟩ (fun _ _ => by rw [e3]) (Int.le_of_eq ec)
    rw [List.take_succ_eq_append_getElem hk] at op
    obtain ⟨b, ob, tD, tb, rfl⟩ := op.last
    refine ⟨k, rfl, by omega, sx.later wy (Int.le_refl _) e1, _, ob, r, ?_, y4⟩
    exact T.pi tD tb (fun c1 => ck c1 _ (List.getElem_mem hk)) rx tp y5

/-- The real function `infer_forall`, when the functions that it calls are correct. -/
theorem infer_forall_step {R : Setting} (T : Typing R) {n z s i t c}
    {Q : Int → State → Prop} (hs : ∀ m < n, SortSpec T m)
    (wz : Went R (s.scalar "stackTop") z s) (paid : cost s + 2 ^ 32 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (hd : Holds s i t) (cl : Closes t) (rd : T.ready c t)
    (h : ∀ u A, Went R (s.scalar "stackTop") z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) :
    Runs program n "infer_forall" [i, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_forall) rfl rfl ?_
    have ft := wz.inv.core.of hd
    have high := ft.numbers
    have n4 := wz.inv.numbers.stack
    have cl' : t.bound = 0 := cl
    have loop := forall_loop (n := n) (c := c)
      (f := set (set (set (set (set (set (set (set (fun x => 0) "checked" c) "term" i) "base"
        (s.scalar "stackTop")) "first" (s.array "nodeFree" i)) "body" i) "count" 0) "type" 0) "level" 0)
      paid zn high
      ⟨by simp, by simp, by simp [ft.top], by simp, ⟨wz, ⟨by simp, by simp; omega⟩, by simp⟩, by simp,
        by simp, by simpa using hd, Nat.le_refl _, by omega, by simp, by
          rw [show locals t.top [] = [] from rfl, fill_closed _ (by omega)]; exact .nil⟩
    simp only [forallLoop, f_infer_forall] at loop
    simp [f_infer_forall, binary, truth]
    intros
    refine loop.mono fun r g u ⟨e, Ts, b, a⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    have few := a.few
    have pd := a.paid
    have cb : Closes (b.fill (locals t.top Ts) 0) := Nat.le_zero.1
      (fill_bound locals_bound b 0 (by rw [locals_length]; have := a.bound; omega))
    have rest : ∀ (g' : Frame) v, g' "checked" = c → g' "base" = s.scalar "stackTop" →
        g' "count" = (Ts.length : Int) → g' "body" = g "body" →
        Still R (s.scalar "stackTop") z t.top Ts u v →
        (c = 1 → ∀ D ∈ Ts, ∃ l, T.typed 1 D (.sort l)) →
        Runs program n "instantiate_telescope" [g "body", s.scalar "stackTop", Ts.length] v fun _ x =>
          Runs program n "infer_sort" [x.scalar "result", c] x fun _ y =>
            Wp program n levelLoop (set (set g' "level" (y.scalar "result")) "index" (Ts.length : Int)) y
              fun r f' x => r = .next ∧
                Runs program n "make_node" [2, f' "level", 0]
                  { scalar := set x.scalar "stackTop" (f' "base"), array := x.array } fun _ x => Q 0 x := by
      intro g' v g1 g2 g3 g4 sv ck
      have := sv.cost
      refine open_term sv.opened (by omega) zn (sv.grow.holds a.body) fun x ox gx cx hx => ?_
      refine hs n (by omega) ox.went.inv (dz.went ox.went) hx cb (a.opens.ready T rd ck) fun y l wy ty dy ry => ?_
      have oy := ox.later wy (Int.le_refl _) ty
      refine (level_loop T (fun m hm => hs m (by omega)) dz oy few a.closed ck rd a.opens ry
        (f := set (set g' "level" (y.scalar "result")) "index" (Ts.length : Int)) (by simpa using dy)
        (by simp [g2]) (by simp)).mono fun r f' x ⟨e, eb, sx, l', dl, tl⟩ => ⟨e, ?_⟩
      have eb' : f' "base" = s.scalar "stackTop" := by rw [eb]
      rw [eb']
      have num := sx.opened.went.inv.numbers
      have q2 := soft_near sx.opened.went.inv.core sx.opened.went.inv.tables
        (near_top x (s.scalar "stackTop"))
      have ec : cost { x with scalar := set x.scalar "stackTop" (s.scalar "stackTop") } = cost x := by
        simp [cost]
      have wx := sx.opened.went.paid q2 ⟨by simpa using num.fuel, by simpa using num.epoch,
        by rw [ec]; exact num.cost, by simpa using n4⟩ (fun _ _ => rfl)
        (by rw [ec]; exact sx.opened.went.cost)
      generalize ex : State.mk (set x.scalar "stackTop" (s.scalar "stackTop")) x.array = w at *
      have w1 : w.scalar "stackTop" = s.scalar "stackTop" := by rw [← ex]; simp
      refine make_node_spec wx.inv.core wx.inv.tables (.sort (q2.grow.level _ _ dl)) fun v mv => ?_
      have q3 := soft_made mv
      have nw := wx.inv.numbers
      have v1 : v.scalar "stackTop" = w.scalar "stackTop" := mv.outside.scalars _ (by decide)
      have v2 : v.scalar "walkEpoch" = w.scalar "walkEpoch" := mv.outside.scalars _ (by decide)
      have v3 : v.scalar "fuel" = w.scalar "fuel" := mv.outside.scalars _ (by decide)
      have v4 : v.array "stack" = w.array "stack" := mv.outside.arrays _ (by decide)
      have ev : cost v = cost w := by simp only [cost, v2, v3]
      exact h v _ (wx.paid q3 ⟨by rw [v3]; exact nw.fuel, by rw [v2]; exact nw.epoch,
        by rw [ev]; exact nw.cost, by rw [v1]; exact nw.stack⟩ (fun _ _ => by rw [v4])
        (by rw [ev]; exact wx.cost)) (by rw [v1, w1]) mv.holds tl rfl
    have still : Still R (s.scalar "stackTop") z t.top Ts u u := ⟨a.opened, .refl u, Int.le_refl _⟩
    refine ⟨fun c1 => ?_, fun c1 => ?_⟩
    · refine (check_loop T (f := set (set g "index" 0) "index" 0) (fun m hm => hs m (by omega)) dz
        a.opened few a.opens (show T.ready 1 t from (a.checked.symm.trans c1) ▸ rd) a.closed (by simp [a.base]) (by simp) (by simp [a.count])).mono
        fun r g' v ⟨e, g1, g2, g3, g4, sv, ck⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
      have g1' : g' "checked" = c := by rw [g1]; simp [a.checked]
      have g4' : g' "body" = g "body" := by rw [g4]; simp
      have go := rest g' v g1' g2 g3 g4' sv fun _ => ck
      rw [g1', g2, g3, g4']
      refine go.mono fun _ _ e => e.mono fun _ _ e => e.mono fun r _ _ ⟨e, k⟩ =>
        ⟨fun _ => k, fun q => absurd e q⟩
    · have go := rest (set g "index" 0) u (by simp [a.checked]) (by simp [a.base]) (by simp [a.count])
        (by simp) still fun q => absurd (a.checked.trans q) c1
      rw [a.checked, a.base, a.count]
      refine go.mono fun _ _ e => e.mono fun _ _ e => e.mono fun r _ _ ⟨e, k⟩ =>
        ⟨fun _ => k, fun q => absurd e q⟩

end Lanoda.Shell
