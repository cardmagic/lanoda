import Lanoda.Shell.Project
namespace Lanoda.Shell
open Kernel

/-- `r` is the level that the kernel makes for a function type from `a` to `b`. -/
def Simplifies (r a b : Level) : Prop :=
  r.Equiv (.imax a b) ∧ ∀ us, a.Scoped us → b.Scoped us → r.Scoped us

/-- The typing rules that `infer` needs. `typed c t T` says that `t` has the type `T`. When `c` is
not 1, the kernel does not check `t`, so the fact needs to hold only when `t` has a type.
`same` is the relation that `equal` decides. -/
structure Typing (R : Setting) where
  typed : Int → Term → Term → Prop
  same : Term → Term → Prop
  conv : ∀ {c t A B}, typed c t A → R A B → typed c t B
  letE : ∀ {D D' v b B l}, typed 1 D (.sort l) → typed 1 v D' → D' = D ∨ same D' D →
    typed 1 (b.fill [v] 0) B → typed 1 (.letE D v b) B
  app : ∀ {c f a D b}, typed c f (.pi D b) →
    (c = 1 → ∃ D', typed 1 a D' ∧ (D' = D ∨ same D' D)) → typed c (.app f a) (b.fill [a] 0)
  lam : ∀ {c L D b B}, Term.top D ≤ L → Term.top b ≤ L → (c = 1 → ∃ l, typed 1 D (.sort l)) →
    typed c (b.fill [.free L D] 0) B → typed c (.lam D b) (.pi D (B.bind L 1 0))
  pi : ∀ {c L D b l m}, Term.top D ≤ L → Term.top b ≤ L → (c = 1 → ∃ l, typed 1 D (.sort l)) →
    typed 0 D (.sort l) → typed c (b.fill [.free L D] 0) (.sort m) →
    ∀ {r}, Simplifies r l m → typed c (.pi D b) (.sort r)
  letPlain : ∀ {c D v b B}, c ≠ 1 → typed c (b.fill [v] 0) B → typed c (.letE D v b) B
  /-- `ready c t`: some context gives `t` a meaning. When `c` is not 1, it also gives `t` a type. -/
  ready : Int → Term → Prop
  readyFunction : ∀ {c f a}, ready c (.app f a) → ready c f
  readyArgument : ∀ {c f a}, ready c (.app f a) → ready c a
  readyLam : ∀ {c D b}, ready c (.lam D b) → ready c D
  readyPi : ∀ {c D b}, ready c (.pi D b) → ready c D
  readyLamBody : ∀ {c L D b}, Term.top D ≤ L → Term.top b ≤ L → (c = 1 → ∃ l, typed 1 D (.sort l)) →
    ready c (.lam D b) → ready c (b.fill [.free L D] 0)
  readyPiBody : ∀ {c L D b}, Term.top D ≤ L → Term.top b ≤ L → (c = 1 → ∃ l, typed 1 D (.sort l)) →
    ready c (.pi D b) → ready c (b.fill [.free L D] 0)
  readyLet : ∀ {D v b}, ready 1 (.letE D v b) → ready 1 D ∧ ready 1 v
  readyLetBody : ∀ {c D v b}, ready c (.letE D v b) → ready c (b.fill [v] 0)
  readyTerm : ∀ {c t A}, ready c t → typed c t A → ready 0 t
  readyType : ∀ {c t A}, ready c t → typed c t A → ready 0 A
  readyPlain : ∀ {c t}, c ≠ 1 → ready c t → ready 0 t
  /-- The kernel can reduce a term that has a type. -/
  able : ∀ {t}, ready 0 t → R.able t
  /-- `both a b`: one context gives a type to `a` and a type to `b`. -/
  both : Term → Term → Prop
  ableReady : ∀ {t}, R.able t → ready 0 t
  ableBoth : ∀ {a b}, both a b → R.able a ∧ R.able b
  bothLet : ∀ {D v b D' l}, ready 1 (.letE D v b) → typed 1 D (.sort l) → typed 1 v D' → both D' D
  bothApp : ∀ {f a D b D'}, ready 1 (.app f a) → typed 1 f (.pi D b) → typed 1 a D' → both D' D

/-- What `infer` must do. -/
def InferSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Closes t →
    T.ready c t → (∀ u A, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) →
    Runs program n "infer" [i, c] s Q

/-- What `infer_sort` must do. Its result is a universe level. -/
def SortSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i t c} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Closes t →
    T.ready c t → (∀ u l, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Den u (u.scalar "result") l → T.typed c t (.sort l) → Q 0 u) →
    Runs program n "infer_sort" [i, c] s Q

/-- What `equal` must do. Status 0 means that the terms are equal. -/
def EqualSpec {R : Setting} (T : Typing R) (n : Nat) : Prop :=
  ∀ {s i j t m} {Q : Int → State → Prop}, Inv R s → Defines R s → Holds s i t → Holds s j m →
    Closes t → Closes m → T.both t m →
    (∀ r u, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      (r = 0 → T.same t m) → Q r u) →
    Runs program n "equal" [i, j] s Q

theorem Holds.pi_of {s i t} (h : Holds s i t) (e : tagOf s i = 6) : ∃ D b, t = .pi D b := by
  cases h with
  | pi => exact ⟨_, _, rfl⟩
  | _ => simp_all

theorem Holds.sort_of {s i t} (h : Holds s i t) (e : tagOf s i = 2) : ∃ l, t = .sort l ∧
    Den s (s.array "nodeLeft" i) l := by
  cases h with
  | sort v e d => exact ⟨_, rfl, d⟩
  | _ => simp_all

/-- The real function `expect_forall`: a run that goes on found a function type. -/
theorem expect_forall_step {R : Setting} (rr : Reduces R.rel) {n s i t}
    {Q : Int → State → Prop} (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (w : Inv R s) (df : Defines R s) (hd : Holds s i t) (cl : Closes t) (ab : R.able t)
    (h : ∀ u D b, Went R (s.scalar "stackTop") s u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") (.pi D b) → R t (.pi D b) → Closes (.pi D b) → Q 0 u) :
    Runs program n "expect_forall" [i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_expect_forall) rfl rfl ?_
    have fin : ∀ {u j m}, Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u j m → R t m → Closes m →
        tagOf u j = 6 → Q 0 { u with scalar := set u.scalar "result" j } := by
      intro u j m wu tu hu ru cu z
      obtain ⟨D, b, rfl⟩ := hu.pi_of z
      have wj := wu.inv.result (base := s.scalar "stackTop") j
      exact h _ D b (wu.trans wj (Int.le_refl _)) (by simpa using tu)
        (by simpa using wj.grow.holds hu) ru cu
    simp [f_expect_forall, binary, truth]
    intros
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · refine hf n (by omega) w df hd cl ab fun u m wu tu hu ru cu => ?_
      intros
      exact fin wu tu hu ru cu (by simpa [tagOf])
    · intros
      exact fin (.refl w) rfl hd (rr.refl t) cl (by simpa [tagOf] using z)

/-- The real function `infer_sort`, when `infer` and `reduce_full` are correct. -/
theorem infer_sort_step {R : Setting} (T : Typing R) {n}
    (hi : ∀ m < n, InferSpec T m) (hf : ∀ m < n, TotalSpec R "reduce_full" [] m) :
    SortSpec T n := by
  intro s i t c Q w df hd cl rd h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_sort) rfl rfl ?_
    have fin : ∀ {u m}, Went R (s.scalar "stackTop") s u →
        u.scalar "stackTop" = s.scalar "stackTop" → Holds u (u.scalar "result") m →
        T.typed c t m → tagOf u (u.scalar "result") = 2 →
        Q 0 { u with scalar := set u.scalar "result" (u.array "nodeLeft" (u.scalar "result")) } := by
      intro u m wu tu hu ru z
      obtain ⟨l, rfl, dl⟩ := hu.sort_of z
      have wj := wu.inv.result (base := s.scalar "stackTop") (u.array "nodeLeft" (u.scalar "result"))
      exact h _ l (wu.trans wj (Int.le_refl _)) (by simpa using tu)
        (by simpa using wj.grow.level _ _ dl) ru
    simp [f_infer_sort, binary, truth]
    refine hi n (by omega) w df hd cl rd fun u A wu tu hu ru cu => ?_
    intros
    refine ⟨fun _ => ?_, fun z => ?_⟩
    · refine hf n (by omega) wu.inv (df.went wu) hu cu (T.able (T.readyType rd ru)) fun x m wx tx hx rx cx => ?_
      rw [tu] at wx tx
      intros
      exact fin (wu.trans wx (Int.le_refl _)) tx hx (T.conv ru rx) (by simpa [tagOf])
    · intros
      exact fin wu tu hu ru (by simpa [tagOf] using z)

/-- A step can cost more than nothing when earlier fuel pays for it. -/
theorem Went.paid {R : Setting} {base z s t} (w : Went R base z s) (q : Soft s t) (n : Numbers t)
    (low : ∀ j < base, t.array "stack" j = s.array "stack" j) (k : Shell.cost t ≤ Shell.cost z) :
    Went R base z t := by
  refine ⟨w.inv.next q.grow q.core q.tables (fun a ha => q.outside.arrays a ?_)
    (q.outside.scalars _ (by decide)) (q.stamps w.inv.stamps) n
    ⟨fun a ha => q.outside.arrays a fun e => ha (by simp [workNames, e]), q.outside.scalars⟩,
    w.grow.trans q.grow, fun j hj => (low j hj).trans (w.low j hj),
    fun a ha => (q.outside.arrays a ?_).trans (w.arrays a ha),
    fun x hx => (q.outside.scalars x ?_).trans (w.scalars x hx), k⟩
  · revert a; decide
  · revert a; decide
  · revert x; decide

/-- One value goes onto the stack, into a body, and off the stack. Earlier fuel pays for it. -/
theorem fill_one {R : Setting} {n z s p q a b base} {Q : Int → State → Prop}
    (wz : Went R base z s) (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (bs : base ≤ s.scalar "stackTop") (da : Holds s p a) (db : Holds s q b) (ca : Closes a)
    (h : ∀ x, wrap (x.scalar "stackTop" - 1) = s.scalar "stackTop" →
      Went R base z { x with scalar := set x.scalar "stackTop" (s.scalar "stackTop") } →
      Holds { x with scalar := set x.scalar "stackTop" (s.scalar "stackTop") } (x.scalar "result")
        (b.fill [a] 0) → Q 0 x) :
    Runs program n "push" [p] s fun _ y =>
      Runs program n "instantiate" [q, wrap (y.scalar "stackTop" - 1), 1] y Q := by
  have num := wz.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  have ac : ∀ y ∈ [a], Term.bound y = 0 := fun y hy => by simp at hy; subst hy; exact ca
  refine push_at ⟨by omega, by omega⟩ ?_
  have nq := near_pushed s p
  have q3 := soft_near wz.inv.core wz.inv.tables nq
  generalize ey : pushed s p = y at *
  have y1 : y.scalar "stackTop" = s.scalar "stackTop" + 1 := by rw [← ey]; simp [pushed]
  have y2 : y.scalar "walkEpoch" = s.scalar "walkEpoch" := nq.scalars _ (by decide) (by decide)
  have y3 : y.scalar "fuel" = s.scalar "fuel" := nq.scalars _ (by decide) (by decide)
  have y4 : ∀ j, j ≠ s.scalar "stackTop" → y.array "stack" j = s.array "stack" j :=
    fun j hj => by rw [← ey]; simp [pushed, setAt, hj]
  have y5 : y.array "stack" (s.scalar "stackTop") = p := by rw [← ey]; simp [pushed, setAt]
  have w1 : wrap (y.scalar "stackTop" - 1) = s.scalar "stackTop" := by
    rw [y1, wrap_small (by omega) (by omega)]; omega
  have rd : Ready y (s.scalar "stackTop") false [a] := by
    refine ⟨q3.core, q3.tables, by simp only [List.length_singleton]; omega, fun j hj => ?_,
      q3.stamps wz.inv.stamps, by omega⟩
    obtain rfl : j = 0 := by simpa using hj
    simpa [y5] using q3.grow.holds da
  rw [w1]
  refine instantiate_spec rd (q3.grow.holds db) fun x sx => ?_
  have x1 : x.scalar "stackTop" = s.scalar "stackTop" + 1 := by
    rw [sx.outside.scalars _ (by decide), y1]
  have x2 : x.scalar "fuel" = s.scalar "fuel" := by rw [sx.outside.scalars _ (by decide), y3]
  have x3 := sx.epoch
  have q4 := soft_substituted sx
  have q5 := soft_near q4.core q4.tables (near_top x (s.scalar "stackTop"))
  refine h x (by rw [x1, wrap_small (by omega) (by omega)]; omega) ?_ (q5.grow.holds sx.holds)
  refine wz.paid ((q3.trans q4).trans q5) ⟨by simp; omega, by simp; omega, by simp [cost]; omega,
    by simp; omega⟩ (fun j hj => ?_) (Int.le_trans (Int.le_of_eq (show _ =
      x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" by simp [cost])) (by omega))
  show x.array "stack" j = _
  rw [sx.outside.arrays _ (by decide)]; exact y4 j (by omega)

/-- The real function `infer_let`, when the functions that it calls are correct. -/
theorem infer_let_step {R : Setting} (T : Typing R) {n z s i D v b c base}
    {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m) (hs : ∀ m < n, SortSpec T m)
    (he : ∀ m < n, EqualSpec T m) (wz : Went R base z s) (paid : cost s + 2 ^ 32 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (bs : base ≤ s.scalar "stackTop") (dz : Defines R z)
    (hd : Holds s i (.letE D v b)) (cl : Closes (.letE D v b)) (rd : T.ready c (.letE D v b))
    (h : ∀ u A, Went R base z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c (.letE D v b) A → Closes A → Q 0 u) :
    Runs program n "infer_let" [i, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_let) rfl rfl ?_
    have df := dz.went wz
    simp [f_infer_let, binary, truth]
    obtain ⟨D', v', b', e, pq, d0, dv, db⟩ : ∃ D' v' b', Term.letE D v b = .letE D' v' b' ∧
        Paired s (s.array "nodeRight" i) ∧ Holds s (s.array "nodeLeft" i) D' ∧
        Holds s (s.array "pairFirst" (s.array "nodeRight" i)) v' ∧
        Holds s (s.array "pairSecond" (s.array "nodeRight" i)) b' := by
      cases hd with
      | letE v e p x y z => exact ⟨_, _, _, rfl, p, x, y, z⟩
    cases e
    simp only [Closes, Term.bound] at cl
    have cv : Closes v := by simp only [Closes]; omega
    have cD : Closes D := by simp only [Closes]; omega
    have cb : Closes (b.fill [v] 0) := Nat.le_zero.1 (fill_bound
      (fun y hy => by simp at hy; subst hy; exact cv) b 0 (by simp; omega))
    have body : ∀ y, Went R (s.scalar "stackTop") s y → y.scalar "stackTop" = s.scalar "stackTop" →
        (∀ A, T.typed c (b.fill [v] 0) A → T.typed c (.letE D v b) A) →
        Runs program n "push" [s.array "pairFirst" (s.array "nodeRight" i)] y fun _ x =>
          Runs program n "instantiate" [s.array "pairSecond" (s.array "nodeRight" i),
            wrap (x.scalar "stackTop" - 1), 1] x fun _ x =>
            Runs program n "infer" [x.scalar "result", c]
              { scalar := set x.scalar "stackTop" (wrap (x.scalar "stackTop" - 1)),
                array := x.array } fun _ x => Q 0 x := fun y wy ty rule => by
      have cy := wy.cost
      refine fill_one (wz.trans wy bs) (by omega) zn (by omega) (wy.grow.holds dv)
        (wy.grow.holds db) cv fun x e wx hx => ?_
      rw [e]
      refine hi n (by omega) wx.inv (dz.went wx) hx cb (T.readyLetBody rd) fun u A wu tu hu ru cu => ?_
      simp only [set_same] at wu tu
      exact h u A (wx.trans wu (by omega)) (tu.trans ty) hu (rule A ru) cu
    intros
    refine ⟨fun z => ?_, fun z => ?_⟩
    · subst z
      obtain ⟨rD, rv⟩ := T.readyLet rd
      intros
      refine hs n (by omega) wz.inv df d0 cD rD fun u l wu tu _ ru => ?_
      intros
      refine hi n (by omega) wu.inv (df.went wu) (wu.grow.holds dv) cv rv fun x D' wx tx hx rx cx => ?_
      rw [tu] at wx tx
      have wsx := wu.trans wx (Int.le_refl _)
      have hD := wsx.grow.holds d0
      have eL : x.array "nodeLeft" i = s.array "nodeLeft" i := wsx.grow.left hd.live
      intros
      refine ⟨fun _ => ?_, fun z => ?_⟩
      · intros
        rw [eL]
        refine he n (by omega) wsx.inv (df.went wsx) hx hD cx cD (T.bothLet rd ru rx) fun r y wy ty e => ?_
        rw [tx] at wy ty
        intro z
        exact body y (wsx.trans wy (Int.le_refl _)) ty fun A => T.letE ru rx (.inr (e z))
      · rw [z, eL] at hx
        exact body x wsx tx fun A => T.letE ru rx (.inl (hx.unique hD))
    · exact body s (.refl wz.inv) rfl fun A => T.letPlain z

/-- `instantiate` with values that are already on the stack. Earlier fuel pays for the walk. -/
theorem fill_many {R : Setting} {n z s j B p q base A vs} {Q : Int → State → Prop}
    (wz : Went R base z s) (paid : cost s + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (pl : Pile s B vs) (hq : p + q ≤ vs.length) (hd : Holds s j A)
    (h : ∀ x, Went R base z x → Grow s x → x.scalar "stackTop" = s.scalar "stackTop" →
      cost x ≤ cost s + 1 → Pile x B vs → Holds x (x.scalar "result")
        (A.fill ((vs.drop p).take q) 0) → Q 0 x) :
    Runs program n "instantiate" [j, B + p, q] s Q := by
  have num := wz.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
  have len : ((vs.drop p).take q).length = q := by simp; omega
  have pr := pl.range
  have rd : Ready s (B + p) false ((vs.drop p).take q) := by
    refine ⟨wz.inv.core, wz.inv.tables, by rw [len]; omega, fun k hk => ?_, wz.inv.stamps, by omega⟩
    rw [len] at hk
    have := pl.value (p + k) (by omega)
    simp only [List.getElem_take, List.getElem_drop]
    simpa [Int.add_assoc] using this
  have go := instantiate_spec (n := n) (Q := Q) rd hd fun x sx => by
    have q4 := soft_substituted sx
    have x1 : x.scalar "stackTop" = s.scalar "stackTop" := sx.outside.scalars _ (by decide)
    have x2 : x.scalar "fuel" = s.scalar "fuel" := sx.outside.scalars _ (by decide)
    have x3 := sx.epoch
    have xs : x.array "stack" = s.array "stack" := sx.outside.arrays _ (by decide)
    have cx : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
    exact h x (wz.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs]) (by omega))
      sx.grow x1 (by omega)
      ⟨by rw [x1]; exact pl.top, fun k hk => by rw [xs]; exact sx.grow.holds (pl.value k hk), pr⟩
      sx.holds
  rwa [len] at go

def collectLoop : Stmt := match f_infer_apply.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))))) => l
  | _ => .skip
def argumentLoop : Stmt := match f_infer_apply.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _)))))))))) => l
  | _ => .skip

/-- The state while `infer_apply` moves arguments. `j` holds the head of what is left. -/
def Collected (s : State) (t : Term) (u : State) (j : Int) : Prop := ∃ m vs, Near s u ∧
  (∀ j < s.scalar "stackTop", u.array "stack" j = s.array "stack" j) ∧
  Pile u (s.scalar "stackTop") vs ∧ s.scalar "stackTop" + vs.length ≤ 2 ^ 28 ∧
  Holds u j m ∧ applied m vs = t

/-- The first loop of `infer_apply` moves arguments to the stack. -/
theorem collect_loop {n s i t f} (hs : Core s) (ht : Tables s) (hd : Holds s i t)
    (hi : f "head" = i) (st : 0 ≤ s.scalar "stackTop" ∧ s.scalar "stackTop" ≤ 2 ^ 28) :
    Wp program n collectLoop f s fun r g u => r = .next ∧ g "checked" = f "checked" ∧
      g "base" = f "base" ∧ g "pending" = f "pending" ∧ Collected s t u (g "head") := by
  refine wp_loop (fun g u => g "checked" = f "checked" ∧ g "base" = f "base" ∧
    g "pending" = f "pending" ∧ Collected s t u (g "head"))
    ⟨rfl, rfl, rfl, t, [], .refl s, fun _ _ => rfl, ⟨by simp, fun _ h => by simp at h, by simp; omega⟩,
      by simpa using st.2, by rw [hi]; exact hd, rfl⟩ ?_
  rintro k g u _ ⟨g1, g2, g3, stop⟩
  have ⟨m, vs, nr, lo, pu, ru, du, eu⟩ := stop
  obtain ⟨cu, tu⟩ := nr.keep hs ht
  have step : tagOf u (g "head") = 4 → u.scalar "stackTop" < (program.width "stack").capacity →
      Collected s t (pushed u (u.array "nodeRight" (g "head"))) (u.array "nodeLeft" (g "head")) :=
    fun z tc => by
    obtain ⟨h, a, rfl, dh, da⟩ := du.app_of z
    have cap : (program.width "stack").capacity = 268435456 := by decide
    have tp := pu.top
    rw [cap, tp] at tc
    have np := near_pushed u (u.array "nodeRight" (g "head"))
    refine ⟨h, vs ++ [a], nr.trans np, fun j hj => ?_, pu.push cu.levels da (by omega), ?_,
      (np.grow cu.levels).holds dh, by simpa [applied] using eu⟩
    · simp only [pushed, set_same, setAt, tp]
      rw [if_neg (by omega)]
      exact lo j hj
    · simp only [List.length_append, List.length_singleton]; omega
  have w : wrap (u.scalar "stackTop" + 1) = u.scalar "stackTop" + 1 := by
    have := pu.top; exact wrap_small (by omega) (by omega)
  simp [binary, truth, g1, g2, g3, w]
  repeat' first
    | exact stop
    | exact step (by assumption) (by assumption)
    | refine And.intro ?_ ?_
    | intro _

/-- What is true before each argument that `infer_apply` checks. `p` arguments are left. The type
of the application so far is `A`, with the last `q` arguments in place of its open variables. -/
structure Args {R : Setting} (T : Typing R) (z : State) (B : Int) (c : Int) (m : Term)
    (vs : List Term) (f : Frame) (u : State) (p q : Nat) (A : Term) : Prop where
  checked : f "checked" = c
  base : f "base" = B
  position : f "position" = B + p
  pending : f "pending" = q
  few : p + q ≤ vs.length
  went : Went R B z u
  pile : Pile u B vs
  paid : cost u + 2 * p + 2 ≤ cost z
  holds : Holds u (f "type") A
  bound : A.bound ≤ q
  typed : T.typed c (applied m (vs.drop p)) (A.fill ((vs.drop p).take q) 0)

theorem fill_cons {a : Term} (xs : List Term) (hx : ∀ x ∈ xs, Term.bound x = 0) :
    ∀ (b : Term) (k), b.fill (a :: xs) k = (b.fill xs (k + 1)).fill [a] k := by
  intro b
  induction b with
  | var n =>
    intro k
    simp only [Term.fill]
    by_cases h1 : n < k
    · simp [h1, show n < k + 1 by omega, Term.fill]
    · by_cases h2 : n = k
      · subst h2; simp [Term.fill]
      · have e : n - k = (n - (k + 1)) + 1 := by omega
        rw [if_neg h1, if_neg (show ¬n < k + 1 by omega), e, List.getElem?_cons_succ]
        cases q : xs[n - (k + 1)]? with
        | some v =>
          simp only [Option.getD_some]
          exact (fill_closed _ (by rw [hx v (List.mem_of_getElem? q)]; omega)).symm
        | none =>
          have := List.getElem?_eq_none_iff.1 q
          simp only [Option.getD_none, Term.fill, List.length_cons, List.length_singleton]
          rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]
          simp only [Option.getD_none]
          congr 1
  | app f a x y => intro k; simp only [Term.fill, x, y]
  | lam f a x y => intro k; simp only [Term.fill, x, y]
  | pi f a x y => intro k; simp only [Term.fill, x, y]
  | letE t v b x y z => intro k; simp only [Term.fill, x, y, z]
  | proj f i e x => intro k; simp only [Term.fill, x]
  | _ => intro k; simp [Term.fill]

set_option maxHeartbeats 1000000 in
/-- The second loop of `infer_apply` checks the arguments. -/
theorem argument_loop {R : Setting} (rr : Reduces R.rel) (T : Typing R) {n z s c m vs f A} {B : Int}
    (hi : ∀ m ≤ n, InferSpec T m) (hf : ∀ m ≤ n, TotalSpec R "reduce_full" [] m)
    (he : ∀ m ≤ n, EqualSpec T m) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z)
    (cv : ∀ v ∈ vs, Closes v) (rd : ∀ p, T.ready c (applied m (vs.drop p))) (st : B + vs.length ≤ 2 ^ 28)
    (a0 : Args T z B c m vs f s vs.length 0 A) :
    Wp program n argumentLoop f s fun r g u => r = .next ∧ ∃ q A, Args T z B c m vs g u 0 q A := by
  refine wp_loop (fun g u => ∃ p q A, Args T z B c m vs g u p q A) ⟨_, _, _, a0⟩ ?_
  rintro k g u le ⟨p, q, A, a⟩
  have pr := a.pile.range
  simp [binary, truth, a.position, a.base]
  refine ⟨fun z0 => ?_, fun p0 => ?_⟩
  · obtain rfl : p = 0 := by omega
    exact ⟨q, A, a⟩
  · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have few := a.few
    have w1 : wrap (B + ((p + 1 : Nat) : Int) - 1) = B + p := by
      rw [wrap_small (by omega) (by omega)]; omega
    have w2 : wrap (B + (p : Int) + 1) = B + ((p + 1 : Nat) : Int) := by
      rw [wrap_small (by omega) (by omega)]; omega
    simp only [Int.natCast_add, Int.natCast_one] at w1 w2
    obtain ⟨v, hv⟩ : ∃ v, vs[p]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have mv : v ∈ vs := List.mem_of_getElem? hv
    have inner : ∀ {x : State} {j : Int} {q : Nat} {D b : Term}, Went R B z x → Pile x B vs →
        cost x + 2 * p + 3 ≤ cost z → Holds x j (.pi D b) → (Term.pi D b).bound ≤ q →
        p + 1 + q ≤ vs.length → T.typed c (applied m (vs.drop (p + 1)))
          ((Term.pi D b).fill ((vs.drop (p + 1)).take q) 0) →
        (∀ {y : State}, Went R B z y → Grow x y → Pile y B vs → cost y + 2 * p + 2 ≤ cost z →
          (c = 1 → ∃ D', T.typed 1 v D' ∧ (D' = D.fill ((vs.drop (p + 1)).take q) 0 ∨
            T.same D' (D.fill ((vs.drop (p + 1)).take q) 0))) →
          ∀ f : Frame, f "checked" = c → f "base" = B → f "position" = B + p →
            f "type" = y.array "nodeRight" j → f "pending" = (q : Int) + 1 →
            ∃ p q A, Args T z B c m vs f y p q A) := by
      intro x j q D b wx px pd hx bx fw tx y wy g py pc ch f f1 f2 f3 f4 f5
      have closed : ∀ v ∈ (vs.drop (p + 1)).take q, Term.bound v = 0 := fun v h =>
        cv v (List.mem_of_mem_drop (List.mem_of_mem_take h))
      simp only [Term.bound] at bx
      have e1 : (vs.drop p).take (q + 1) = v :: (vs.drop (p + 1)).take q := by
        rw [← List.getElem_cons_drop (show p < vs.length by omega), List.take_succ_cons]
        congr 1
        exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hv)
      refine ⟨p, q + 1, b, f1, f2, f3, by rw [f5]; simp, by omega, wy, py, pc, ?_, by omega, ?_⟩
      · rw [f4, g.right hx.live]
        cases hx with
        | pi _ _ _ y => exact g.holds y
      · rw [e1, fill_cons _ closed, applied_get hv]
        exact T.app tx ch
    have check : ∀ {x : State} {j : Int} {q : Nat} {D b : Term}, Went R B z x → Pile x B vs →
        cost x + 2 * p + 3 ≤ cost z → Holds x j (.pi D b) → (Term.pi D b).bound ≤ q →
        p + 1 + q ≤ vs.length → T.typed c (applied m (vs.drop (p + 1)))
          ((Term.pi D b).fill ((vs.drop (p + 1)).take q) 0) → c = 1 →
        Runs program k "infer" [x.array "stack" (B + p), 1] x fun _ y =>
          Runs program k "instantiate" [y.array "nodeLeft" j, B + ((p : Int) + 1), q] y fun _ w =>
            (y.scalar "result" ≠ w.scalar "result" →
              Runs program k "equal" [y.scalar "result", w.scalar "result"] w fun r w => r = 0 →
                ∀ f : Frame, f "checked" = c → f "base" = B → f "position" = B + p →
                f "type" = w.array "nodeRight" j → f "pending" = (q : Int) + 1 →
                ∃ p q A, Args T z B c m vs f w p q A) ∧
            (y.scalar "result" = w.scalar "result" →
                ∀ f : Frame, f "checked" = c → f "base" = B → f "position" = B + p →
                f "type" = w.array "nodeRight" j → f "pending" = (q : Int) + 1 →
                ∃ p q A, Args T z B c m vs f w p q A) := by
      intro x j q D b wx px pd hx bx fw tx hc
      have hv' : Holds x (x.array "stack" (B + p)) v := by
        have := px.value p (by omega)
        rwa [show vs[p] = v from Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hv)] at this
      have tpx := px.top
      have rv : T.ready 1 v := by
        have := rd p
        rw [applied_get hv, hc] at this
        exact T.readyArgument this
      have rD : ∀ {D'}, T.typed 1 v D' → T.both D' (D.fill ((vs.drop (p + 1)).take q) 0) := by
        intro D' h
        have r := rd p
        rw [applied_get hv] at r
        subst hc
        exact T.bothApp r tx h
      refine hi k le wx.inv (dz.went wx) hv' (cv v mv) rv fun y D' wy ty hy ry cy => ?_
      rw [tpx] at wy ty
      have wzy := wx.trans wy (by omega)
      have py : Pile y B vs := px.went wy (ty.trans tpx.symm)
      have hj := wy.grow.holds hx
      have hD : Holds y (y.array "nodeLeft" j) D := by cases hj with | pi _ _ a _ => exact a
      have cy' := wy.cost
      have e : B + ((p : Int) + 1) = B + ((p + 1 : Nat) : Int) := by simp
      rw [e]
      refine fill_many wzy (by omega) zn py fw hD fun w ww gw tw cw pw hw => ?_
      have gxw := wy.grow.trans gw
      have cD : Closes (D.fill ((vs.drop (p + 1)).take q) 0) := by
        exact Nat.le_zero.1 (fill_bound (fun v h =>
          cv v (List.mem_of_mem_drop (List.mem_of_mem_take h))) D 0 (by
            simp only [Term.bound] at bx; simp; omega))
      refine ⟨fun _ => ?_, fun same => ?_⟩
      · refine he k le ww.inv (dz.went ww) (gw.holds hy) hw cy cD (rD ry) fun r t wt tt e => ?_
        rw [tw, ty] at wt tt
        intro z0
        have ct := wt.cost
        exact inner wx px pd hx bx fw tx (ww.trans wt (by omega)) (gxw.trans wt.grow)
          (pw.went wt (tt.trans (tw.trans ty).symm)) (by omega) fun _ => ⟨D', ry, .inr (e z0)⟩
      · rw [← same] at hw
        exact inner wx px pd hx bx fw tx ww gxw pw (by omega) fun _ =>
          ⟨D', ry, .inl ((gw.holds hy).unique hw)⟩
    have pay := a.paid
    have wq : wrap ((q : Int) + 1) = q + 1 := wrap_small (by omega) (by omega)
    have w3 : wrap 1 = 1 := by decide
    simp [w1, w2, a.checked, a.pending, wq, w3]
    intros
    refine ⟨fun _ => ?_, fun tag => ?_⟩
    · have e : B + ((p : Int) + 1) = B + ((p + 1 : Nat) : Int) := by simp
      have run := fill_many (n := k) (Q := fun _ s' => Runs program k "expect_forall"
          [s'.scalar "result"] s' fun _ y => ∃ D b, Went R B z y ∧ Pile y B vs ∧
            cost y + 2 * p + 3 ≤ cost z ∧ Holds y (y.scalar "result") (.pi D b) ∧
            (Term.pi D b).bound ≤ 0 ∧ T.typed c (applied m (vs.drop (p + 1))) (.pi D b))
        a.went (by omega) zn a.pile few a.holds fun x wx _ tx cx px hx => by
          have cA : Closes (A.fill ((vs.drop (p + 1)).take q) 0) :=
            Nat.le_zero.1 (fill_bound (fun v h =>
              cv v (List.mem_of_mem_drop (List.mem_of_mem_take h))) A 0 (by
                have := a.bound; simp; omega))
          refine expect_forall_step rr (fun m q => hf m (by omega)) wx.inv (dz.went wx) hx cA (T.able (T.readyType (rd (p + 1)) a.typed))
            fun y D b wy ty hy ry cy => ?_
          rw [px.top] at wy ty
          have := wy.cost
          exact ⟨D, b, wx.trans wy (by omega), px.went wy (ty.trans px.top.symm), by omega, hy,
            Nat.le_of_eq cy, T.conv a.typed ry⟩
      rw [e]
      refine run.mono fun _ x run => ?_
      refine run.mono fun _ x hx => ?_
      obtain ⟨D, b, wx, px, pd, hx, bx, tx⟩ := hx
      have tx : T.typed c (applied m (vs.drop (p + 1)))
          ((Term.pi D b).fill ((vs.drop (p + 1)).take 0) 0) := by
        rw [List.take_zero, fill_nil]; exact tx
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · intros
        refine Runs.mono (check wx px pd hx bx (by omega) tx hc) fun _ y q => ?_
        intros
        refine q.mono fun _ w q => ?_
        intros
        refine ⟨fun z => ?_, fun z => ?_⟩
        · refine (q.1 z).mono fun r w q => ?_
          intro z
          intros
          exact q z _ (by simp [a.checked, hc]) (by simp [a.base]) (by simp) (by simp) (by simp)
        · intros
          exact q.2 z _ (by simp [a.checked, hc]) (by simp [a.base]) (by simp) (by simp) (by simp)
      · intros
        exact inner wx px pd hx bx (by omega) tx wx (.refl x) px (by omega)
          (fun q => absurd q hc) _ (by simp [a.checked]) (by simp [a.base]) (by simp) (by simp) (by simp)
    · obtain ⟨D, b, rfl⟩ := a.holds.pi_of (by simpa [tagOf] using tag)
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · intros
        refine Runs.mono (check a.went a.pile (by omega) a.holds a.bound few a.typed hc) fun _ y q => ?_
        intros
        refine q.mono fun _ w q => ?_
        intros
        refine ⟨fun z => ?_, fun z => ?_⟩
        · refine (q.1 z).mono fun r w q => ?_
          intro z
          intros
          exact q z _ (by simp [a.checked, hc]) (by simp [a.base]) (by simp) (by simp) (by simp)
        · intros
          exact q.2 z _ (by simp [a.checked, hc]) (by simp [a.base]) (by simp) (by simp) (by simp)
      · intros
        exact inner a.went a.pile (by omega) a.holds a.bound few a.typed a.went (.refl u) a.pile
          (by omega) (fun q => absurd q hc) _ (by simp [a.checked]) (by simp [a.base]) (by simp)
          (by simp) (by simp)

/-- The real function `infer_apply`, when the functions that it calls are correct. -/
theorem infer_apply_step {R : Setting} (rr : Reduces R.rel) (T : Typing R) {n z s i t c}
    {Q : Int → State → Prop} (hi : ∀ m < n, InferSpec T m)
    (hf : ∀ m < n, TotalSpec R "reduce_full" [] m)
    (he : ∀ m < n, EqualSpec T m) (wz : Went R (s.scalar "stackTop") z s)
    (paid : cost s + 2 ^ 32 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (hd : Holds s i t) (cl : Closes t) (rd : T.ready c t)
    (h : ∀ u A, Went R (s.scalar "stackTop") z u → u.scalar "stackTop" = s.scalar "stackTop" →
      Holds u (u.scalar "result") A → T.typed c t A → Closes A → Q 0 u) :
    Runs program n "infer_apply" [i, c] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_infer_apply) rfl rfl ?_
    have st := wz.inv.numbers.stack
    have collect := fun f hi => collect_loop (n := n) (f := f) wz.inv.core wz.inv.tables hd hi st
    have second : ∀ {u : State} {g : Frame}, g "checked" = c → g "base" = s.scalar "stackTop" →
        g "pending" = 0 → Collected s t u (g "head") →
        Runs program n "infer" [g "head", c] u fun _ x =>
          Wp program n argumentLoop
            (set (set g "type" (x.scalar "result")) "position" (x.scalar "stackTop")) x
            fun r f y => r = .next ∧ Runs program n "instantiate" [f "type", f "base", f "pending"] y
              fun _ y => Q 0 { y with scalar := set y.scalar "stackTop" (f "base") } := by
      intro u g g1 g2 g3 ⟨m, vs, nr, lo, pu, ru, du, eu⟩
      have num := wz.inv.numbers
      have n1 := num.fuel
      have n2 := num.epoch
      have so := soft_near wz.inv.core wz.inv.tables nr
      have e1 : u.scalar "walkEpoch" = s.scalar "walkEpoch" := nr.scalars _ (by decide) (by decide)
      have e2 : u.scalar "fuel" = s.scalar "fuel" := nr.scalars _ (by decide) (by decide)
      have cu : cost u = cost s := by simp only [cost, e1, e2]
      have cs : cost s = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuel" := rfl
      have tu := pu.top
      have wu : Went R (s.scalar "stackTop") z u :=
        wz.paid so ⟨by omega, by omega, by omega, by omega⟩ lo (by omega)
      rw [← eu] at cl rd
      have ra : ∀ p, T.ready c (applied m (vs.drop p)) := by
        intro p
        induction p with
        | zero => simpa using rd
        | succ p ih =>
          cases q : vs[p]? with
          | some v => rw [applied_get q] at ih; exact T.readyFunction ih
          | none =>
            have := List.getElem?_eq_none_iff.1 q
            rw [List.drop_eq_nil_of_le (by omega)] at ih ⊢; exact ih
      have rm : T.ready c m := by simpa [applied] using ra vs.length
      obtain ⟨cm, cv⟩ := closes_applied.1 cl
      refine hi n (by omega) wu.inv (dz.went wu) du cm rm fun x A wx tx hx rx cx => ?_
      rw [tu] at wx tx
      have cwx := wx.cost
      refine (argument_loop rr T (c := c) (B := s.scalar "stackTop") (m := m) (vs := vs) (A := A)
        (fun m q => hi m (by omega)) (fun m q => hf m (by omega)) (fun m q => he m (by omega)) zn dz
        cv ra ru ⟨by simp [g1], by simp [g2], by simp [tx], by simp [g3], by omega,
          wu.trans wx (by omega), pu.went wx (tx.trans tu.symm), by omega, by simpa using hx,
          Nat.le_of_eq cx, by simpa [fill_nil, applied] using rx⟩).mono fun r f y q => ?_
      obtain ⟨rfl, q, B, a⟩ := q
      have pay := a.paid
      have few := a.few
      refine ⟨rfl, ?_⟩
      rw [a.base, a.pending]
      have go := fill_many (n := n) (Q := fun _ y => Q 0
          { y with scalar := set y.scalar "stackTop" (s.scalar "stackTop") })
        a.went (by omega) zn a.pile few a.holds fun w ww _ tw cw _ hw => by
          have q5 := soft_near ww.inv.core ww.inv.tables (near_top w (s.scalar "stackTop"))
          have nw := ww.inv.numbers
          have w1 := nw.fuel
          have w2 := nw.epoch
          have c5 : cost { w with scalar := set w.scalar "stackTop" (s.scalar "stackTop") } =
            cost w := by simp [cost]
          refine h _ _ (ww.paid q5 ⟨by simpa using w1, by simpa using w2, by omega,
            by simpa using st⟩ (fun _ _ => rfl) (by omega)) (by simp)
            (by simpa using q5.grow.holds hw) (by simpa [eu] using a.typed)
            (Nat.le_zero.1 (fill_bound (fun v h => cv v (by simpa using List.mem_of_mem_take h)) B 0
              (by have := a.bound; simp; omega)))
      simpa using go
    simp [f_infer_apply, binary, truth]
    refine (collect _ (by simp)).mono fun r g u q => ?_
    obtain ⟨rfl, g1, g2, g3, q⟩ := q
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    have g1 : g "checked" = c := by simpa using g1
    rw [g1]
    refine (second g1 (by simpa using g2) (by simpa using g3) q).mono fun _ x q => ?_
    refine q.mono fun r f y q => ?_
    obtain ⟨rfl, q⟩ := q
    exact ⟨fun _ => q, fun q => absurd rfl q⟩

end Lanoda.Shell
