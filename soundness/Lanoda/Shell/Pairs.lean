import Lanoda.Shell.Quick
/-! `equal_binders`, when its calls of `equal` are correct. -/
namespace Lanoda.Shell
open Kernel

/-- The rules for `equal` on functions and on function types. The kernel opens the two bodies with
one variable, which has the type from the left side. -/
structure Abstracts {R : Setting} (T : Typing R) : Prop where
  domain : ∀ {j D b D' b'}, j = 5 ∨ j = 6 → T.both (binder j D b) (binder j D' b') → T.both D D'
  body : ∀ {j L D b D' b'}, j = 5 ∨ j = 6 → T.both (binder j D b) (binder j D' b') → T.same D D' →
    D.top ≤ L → b.top ≤ L → b'.top ≤ L →
    T.both (b.fill [.free L D] 0) (b'.fill [.free L D] 0)
  bind : ∀ {j L D b D' b'}, j = 5 ∨ j = 6 → T.both (binder j D b) (binder j D' b') → T.same D D' →
    D.top ≤ L → b.top ≤ L → b'.top ≤ L →
    T.same (b.fill [.free L D] 0) (b'.fill [.free L D] 0) →
    T.same (binder j D b) (binder j D' b')

theorem binder_fill (j D b xs k) :
    (binder j D b).fill xs k = binder j (D.fill xs k) (b.fill xs (k + 1)) := by
  unfold binder; split <;> rfl

theorem binder_bound (j D b) : (binder j D b).bound = max D.bound (b.bound - 1) := by
  unfold binder; split <;> rfl

theorem binder_top (j D b) : (binder j D b).top = max D.top b.top := by
  unfold binder; split <;> rfl

theorem Holds.binder_of {s i t j} (h : Holds s i t) (hj : j = 5 ∨ j = 6) (e : tagOf s i = j) :
    ∃ D b, t = binder j D b ∧ Holds s (s.array "nodeLeft" i) D ∧ Holds s (s.array "nodeRight" i) b := by
  rcases hj with rfl | rfl
  · obtain ⟨D, b, rfl, x, y⟩ := h.lam_of e
    exact ⟨D, b, rfl, x, y⟩
  · cases h with
    | pi v q x y => exact ⟨_, _, rfl, x, y⟩
    | _ => simp_all

/-- The kernel opens one binder on each side. `x` is the new entry on the stack. -/
theorem open_pair {R : Setting} {T : Typing R} (A : Abstracts T) {j D b D' b' L x} {xs : List Term}
    (hj : j = 5 ∨ j = 6) (cl : ∀ y ∈ xs, Term.bound y = 0) (low : ∀ y ∈ xs, Term.top y ≤ L)
    (l1 : D.top ≤ L) (l2 : b.top ≤ L) (l3 : b'.top ≤ L)
    (bb : b.bound ≤ xs.length + 1) (bb' : b'.bound ≤ xs.length + 1)
    (ft : Fit T ((binder j D b).fill xs 0) ((binder j D' b').fill xs 0))
    (e : T.same (D.fill xs 0) (D'.fill xs 0)) (cx : x.bound = 0)
    (hx : x = .free L (D.fill xs 0) ∨ b.bound = 0 ∧ b'.bound = 0) :
    Fit T (b.fill (x :: xs) 0) (b'.fill (x :: xs) 0) ∧
      (T.same (b.fill (x :: xs) 0) (b'.fill (x :: xs) 0) →
        T.same ((binder j D b).fill xs 0) ((binder j D' b').fill xs 0)) := by
  have cl' : ∀ y ∈ x :: xs, Term.bound y = 0 := by
    intro y hy; rcases List.mem_cons.1 hy with rfl | h
    · exact cx
    · exact cl y h
  have c1 : Closes (b.fill (x :: xs) 0) := Nat.le_zero.1 (fill_bound cl' b 0 (by simp; omega))
  have c2 : Closes (b'.fill (x :: xs) 0) := Nat.le_zero.1 (fill_bound cl' b' 0 (by simp; omega))
  have same : ∀ c : Term, (x = .free L (D.fill xs 0) ∨ c.bound = 0) →
      c.fill (x :: xs) 0 = (c.fill xs 1).fill [.free L (D.fill xs 0)] 0 := by
    intro c h
    rcases h with rfl | h
    · exact fill_cons _ cl _ _
    · rw [fill_closed (x :: xs) (t := c) (k := 0) (by omega), fill_closed xs (t := c) (k := 1) (by omega),
        fill_closed _ (t := c) (k := 0) (by omega)]
  have f := ft.2.2
  rw [binder_fill, binder_fill] at f ⊢
  rw [same b (hx.imp id (·.1))] at c1 ⊢
  rw [same b' (hx.imp id (·.2))] at c2 ⊢
  have t1 := fill_top low (k := 0) l1
  have t2 := fill_top low (k := 1) l2
  have t3 := fill_top low (k := 1) l3
  exact ⟨⟨c1, c2, A.body hj f e t1 t2 t3⟩, A.bind hj f e t1 t2 t3⟩

/-- The stack from `B` holds the terms `xs`. The newest term is the first one. -/
structure Stacks (R : Setting) (base B : Int) (z : State) (xs : List Term) (u : State) : Prop where
  went : Went R base z u
  entry : ∀ i (h : i < xs.length), Holds u (u.array "stack" (B + xs.length - 1 - (i : Int))) xs[i]
  top : u.scalar "stackTop" = B + xs.length
  low : base ≤ B ∧ 0 ≤ B

theorem Stacks.later {R : Setting} {base B z xs u v} (o : Stacks R base B z xs u)
    (w : Went R (u.scalar "stackTop") u v) (e : v.scalar "stackTop" = u.scalar "stackTop") :
    Stacks R base B z xs v := by
  have t := o.top
  have l := o.low
  exact ⟨o.went.trans w (by omega),
    fun i h => by rw [w.low _ (by omega)]; exact w.grow.holds (o.entry i h), by rw [e]; exact t, l⟩

/-- `instantiate_telescope` puts the terms of the stack into a term. -/
theorem fill_term {R : Setting} {n base B z xs u j b k} {Q : Int → State → Prop}
    (o : Stacks R base B z xs u) (paid : cost u + 1 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (hd : Holds u j b) (hk : k = (xs.length : Int))
    (h : ∀ x, Stacks R base B z xs x → Grow u x → cost x ≤ cost u + 1 →
      Holds x (x.scalar "result") (b.fill xs 0) → Q 0 x) :
    Runs program n "instantiate_telescope" [j, B, k] u Q := by
  subst hk
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n4 := num.stack
  have cs : cost u = u.scalar "walkEpoch" + 2 ^ 32 * u.scalar "fuel" := rfl
  have tp := o.top
  have lw := o.low
  have rd : Ready u B true xs :=
    ⟨o.went.inv.core, o.went.inv.tables, by omega, fun k hk => by simpa using o.entry k hk,
      o.went.inv.stamps, by omega⟩
  refine instantiate_telescope_spec (n := n) (Q := Q) rd hd fun x sx => ?_
  have q4 := soft_substituted sx
  have x1 : x.scalar "stackTop" = u.scalar "stackTop" := sx.outside.scalars _ (by decide)
  have x2 : x.scalar "fuel" = u.scalar "fuel" := sx.outside.scalars _ (by decide)
  have x3 := sx.epoch
  have xs' : x.array "stack" = u.array "stack" := sx.outside.arrays _ (by decide)
  have cx : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
  exact h x ⟨o.went.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs'])
    (by omega), fun i hi => by rw [xs']; exact sx.grow.holds (o.entry i hi),
    by rw [x1]; exact o.top, lw⟩ sx.grow (by omega) sx.holds

/-- `push` puts one more term on the stack. -/
theorem push_term {R : Setting} {n base B z xs u i x} {Q : Int → State → Prop}
    (o : Stacks R base B z xs u) (hd : Holds u i x)
    (h : ∀ y, Stacks R base B z (x :: xs) y → Grow u y → cost y = cost u →
      B + (xs.length + 1) ≤ 2 ^ 28 → Q 0 y) :
    Runs program n "push" [i] u Q := by
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n3 := num.cost
  have n4 := num.stack
  have tp := o.top
  have lw := o.low
  have cz := o.went.cost
  refine push_room n4 fun room => ?_
  have q := soft_near o.went.inv.core o.went.inv.tables (near_pushed u i)
  have x1 : (pushed u i).scalar "stackTop" = u.scalar "stackTop" + 1 := by simp [pushed]
  have x2 : (pushed u i).scalar "walkEpoch" = u.scalar "walkEpoch" := by simp [pushed]
  have x3 : (pushed u i).scalar "fuel" = u.scalar "fuel" := by simp [pushed]
  have cx : cost (pushed u i) = cost u := by simp only [cost, x2, x3]
  have x4 : ∀ j, j ≠ u.scalar "stackTop" → (pushed u i).array "stack" j = u.array "stack" j :=
    fun j hj => by simp [pushed, setAt, hj]
  have x5 : (pushed u i).array "stack" (u.scalar "stackTop") = i := by simp [pushed, setAt]
  refine h _ ⟨o.went.paid q ⟨by omega, by omega, by omega, by omega⟩ (fun j hj => x4 j (by omega))
    (by omega), fun k hk => ?_, by rw [x1, tp]; simp; omega, lw⟩ q.grow cx (by omega)
  cases k with
  | zero =>
    rw [show B + ((x :: xs).length : Int) - 1 - ((0 : Nat) : Int) = u.scalar "stackTop" by
      simp; omega, x5]
    simpa using q.grow.holds hd
  | succ k =>
    simp only [List.length_cons] at hk
    rw [show B + ((x :: xs).length : Int) - 1 - ((k + 1 : Nat) : Int) = B + xs.length - 1 - k by
      simp; omega, x4 _ (by omega)]
    simpa using q.grow.holds (o.entry k (by omega))

/-- `make_node` makes a local variable. -/
theorem local_node {R : Setting} {n base B z xs u i D a} {L : Nat} {Q : Int → State → Prop}
    (o : Stacks R base B z xs u) (hd : Holds u i D) (ha : a = (L : Int))
    (h : ∀ y, Stacks R base B z xs y → Grow u y → cost y = cost u →
      Holds y (y.scalar "result") (.free L D) → Q 0 y) :
    Runs program n "make_node" [11, a, i] u Q := by
  subst ha
  refine make_node_spec o.went.inv.core o.went.inv.tables (.free hd) fun y my => ?_
  have q := soft_made my
  have num := o.went.inv.numbers
  have n1 := num.fuel
  have n2 := num.epoch
  have n3 := num.cost
  have n4 := num.stack
  have cz := o.went.cost
  have y1 : y.scalar "stackTop" = u.scalar "stackTop" := my.outside.scalars _ (by decide)
  have y2 : y.scalar "walkEpoch" = u.scalar "walkEpoch" := my.outside.scalars _ (by decide)
  have y3 : y.scalar "fuel" = u.scalar "fuel" := my.outside.scalars _ (by decide)
  have ys : y.array "stack" = u.array "stack" := my.outside.arrays _ (by decide)
  have cy : cost y = cost u := by simp only [cost, y2, y3]
  exact h y ⟨o.went.paid q ⟨by omega, by omega, by omega, by omega⟩ (fun j _ => by rw [ys])
    (by omega), fun k hk => by rw [ys]; exact q.grow.holds (o.entry k hk), by rw [y1]; exact o.top,
    o.low⟩ q.grow cy my.holds

/-- What is true before each pair of binders. `a` and `b` are the rests of the two terms. -/
structure Paired2 {R : Setting} (T : Typing R) (base B : Int) (z s : State) (j : Int) (L : Nat)
    (t m : Term) (f : Frame) (u : State) (xs : List Term) (a b : Term) : Prop where
  start : f "base" = B
  tag : f "tag" = j
  first : f "first" = L
  count : f "count" = xs.length
  stacks : Stacks R base B z xs u
  paid : cost u ≤ cost s + 3 * xs.length
  grown : Grow s u
  few : (xs.length : Int) ≤ 2 ^ 28
  left : Holds u (f "left") a
  right : Holds u (f "right") b
  low : a.top ≤ L ∧ b.top ≤ L
  bound : a.bound ≤ xs.length ∧ b.bound ≤ xs.length
  closed : ∀ x ∈ xs, Term.bound x = 0
  tops : ∀ x ∈ xs, Term.top x ≤ L + xs.length
  fit : Fit T (a.fill xs 0) (b.fill xs 0)
  rule : T.same (a.fill xs 0) (b.fill xs 0) → T.same t m

def binderLoop : Stmt := match f_equal_binders.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))) => l
  | _ => .skip

def binderBody : Stmt := match binderLoop with
  | .loop _ b _ => b
  | _ => .skip

/-- The part of the loop that compares the two domains. -/
def domainPart : Stmt := match binderBody with
  | .seq _ (.seq c _) => c
  | _ => .skip

/-- The part of the loop that puts a new entry on the stack and goes to the two bodies. -/
def entryPart : Stmt := match binderBody with
  | .seq _ (.seq _ r) => r
  | _ => .skip

/-- The state after the comparison of the two domains `D` and `E`. -/
structure Domains {R : Setting} (T : Typing R) (base B : Int) (z u : State) (xs : List Term)
    (D E : Term) (v : Int) (y : State) : Prop where
  stacks : Stacks R base B z xs y
  grow : Grow u y
  cost : cost y ≤ cost u + 2
  value : v ≠ 0 → Holds y v (D.fill xs 0)
  same : T.same (D.fill xs 0) (E.fill xs 0)

theorem domain_part {R : Setting} {T : Typing R} (C : Congruent T) {n base B z u D E} {g : Frame}
    {xs : List Term} (he : ∀ k ≤ n, EqualSpec T k) (o : Stacks R base B z xs u)
    (paid : cost u + 2 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z)
    (g0 : g "base" = B) (g1 : g "count" = xs.length) (g2 : g "domain" = 0)
    (li : Live u (g "right"))
    (hD : Holds u (u.array "nodeLeft" (g "left")) D) (hE : Holds u (u.array "nodeLeft" (g "right")) E)
    (ft : Fit T (D.fill xs 0) (E.fill xs 0)) :
    Wp program n domainPart g u fun r f y =>
      (r = .next ∧ ∃ v, f = set g "domain" v ∧ Domains T base B z u xs D E v y) ∨
      (r = .ret 1 ∧ Went R base z y ∧ y.scalar "stackTop" = B ∧ cost y ≤ cost u + 2 ∧ Grow u y) := by
  have lw := o.low
  have g3 : set g "domain" 0 = g := by funext x; by_cases e : x = "domain" <;> simp [set, e, g2]
  simp [domainPart, binderBody, binderLoop, f_equal_binders, binary, truth, g0, g1]
  intros
  refine ⟨fun _ => ?_, fun e => ?_⟩
  · intros
    suffices run : Runs program n "instantiate_telescope" [u.array "nodeLeft" (g "left"), B, xs.length]
        u fun _ x => Runs program n "instantiate_telescope"
          [x.array "nodeLeft" (g "right"), B, xs.length] x fun _ y =>
            Runs program n "equal" [x.scalar "result", y.scalar "result"] y fun r v =>
              (r ≠ 0 → Went R base z { v with scalar := set v.scalar "stackTop" B } ∧
                cost { v with scalar := set v.scalar "stackTop" B } ≤ cost u + 2 ∧
                Grow u { v with scalar := set v.scalar "stackTop" B }) ∧
              (r = 0 → ∃ w, set g "domain" (x.scalar "result") = set g "domain" w ∧
                Domains T base B z u xs D E w v) by
      refine run.mono fun _ x e => ?_
      intros
      refine e.mono fun _ y e => ?_
      rw [tests_not]
      simpa using e
    refine fill_term o (by omega) zn hD rfl fun x ox gx cx hx => ?_
    rw [gx.left li]
    refine fill_term ox (by omega) zn (gx.holds hE) rfl fun y oy gy cy hy => ?_
    refine he n (Nat.le_refl _) oy.went.inv (dz.went oy.went) (gy.holds hx) hy ft.1 ft.2.1 ft.2.2
      fun r v wv tv sv => ?_
    have ov := oy.later wv tv
    have cv := wv.cost
    refine ⟨fun _ => ?_, fun z0 => ⟨x.scalar "result", rfl, ov, (gx.trans gy).trans wv.grow, by omega,
      fun _ => wv.grow.holds (gy.holds hx), sv z0⟩⟩
    have num := ov.went.inv.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have n3 := num.cost
    have n4 := num.stack
    have cz := ov.went.cost
    have tp := ov.top
    have q := soft_near ov.went.inv.core ov.went.inv.tables (near_top v B)
    have ct : cost { v with scalar := set v.scalar "stackTop" B } = cost v := by simp [cost]
    exact ⟨ov.went.paid q ⟨by simp; omega, by simp; omega, by omega, by simp; omega⟩ (fun _ _ => rfl)
      (by omega), by omega, ((gx.trans gy).trans wv.grow).trans q.grow⟩
  · refine ⟨0, g3.symm, o, .refl u, by omega, fun h => absurd rfl h, ?_⟩
    rw [e] at hD
    rw [hD.unique hE]
    exact C.refl _

theorem entry_part {R : Setting} {T : Typing R} (P : Comparing R) (A : Abstracts T)
    {n base B z s u y j t m v D b E b'} {g : Frame} {L : Nat} {xs : List Term} (hj : j = 5 ∨ j = 6)
    (paid : cost s + 2 ^ 30 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (high : L ≤ 65535)
    (q : Paired2 T base B z s j L t m g u xs (binder j D b) (binder j E b'))
    (l1 : Live u (g "left")) (l2 : Live u (g "right"))
    (hD : Holds u (u.array "nodeLeft" (g "left")) D)
    (hb : Holds u (u.array "nodeRight" (g "left")) b)
    (hb' : Holds u (u.array "nodeRight" (g "right")) b')
    (d : Domains T base B z u xs D E v y) :
    Wp program n entryPart (set g "domain" v) y fun r f x =>
      r = .next ∧ ∃ ys a b, Paired2 T base B z s j L t m f x ys a b := by
  have few := q.few
  have pd := q.paid
  have cy := d.cost
  have lo := q.low
  have bo := q.bound
  have lw := d.stacks.low
  simp only [binder_top, binder_bound] at lo bo
  have yb := d.grow.holds hb
  have yb' := d.grow.holds hb'
  have b1 := (d.stacks.went.inv.core.of yb).bound
  have b2 := (d.stacks.went.inv.core.of yb').bound
  have r1 := d.grow.right l1
  have r2 := d.grow.right l2
  have e1 := d.grow.left l1
  have w1 : wrap ((L : Int) + xs.length) = ((L + xs.length : Nat) : Int) := by
    rw [wrap_small (by omega) (by omega)]; omega
  have w2 : wrap ((xs.length : Int) + 1) = (xs.length : Int) + 1 := wrap_small (by omega) (by omega)
  have tD := fill_top (n := L + xs.length) q.tops (t := D) (k := 0) (by omega)
  have cD : (D.fill xs 0).bound = 0 := Nat.le_zero.1 (fill_bound q.closed D 0 (by omega))
  have next : ∀ (x : Term) (i v' : Int) (w : State), x.bound = 0 → x.top ≤ L + (xs.length + 1) →
      (x = .free (L + xs.length) (D.fill xs 0) ∨ b.bound = 0 ∧ b'.bound = 0) →
      Stacks R base B z xs w → Grow y w → cost w ≤ cost y + 1 → Holds w i x →
      Runs program n "push" [i] w fun _ w' => ∃ ys a b, Paired2 T base B z s j L t m
        (set (set (set (set g "domain" v') "left" (w'.array "nodeRight" (g "left"))) "right"
          (w'.array "nodeRight" (g "right"))) "count" ((xs.length : Int) + 1)) w' ys a b := by
    intro x i v' w cx tx hx ow gw cw hw
    refine push_term ow hw fun w' ow' gw' cw' room => ?_
    have gu := (d.grow.trans gw).trans gw'
    obtain ⟨o1, o2⟩ := open_pair A hj q.closed q.tops (x := x) (D := D) (b := b) (D' := E) (b' := b')
      (by omega) (by omega) (by omega) (by omega) (by omega) q.fit d.same cx hx
    refine ⟨x :: xs, b, b', ?_⟩
    refine ⟨by simp [q.start], by simp [q.tag], by simp [q.first], by simp, ow',
      by simp; omega, q.grown.trans gu, by simp; omega, by simpa [gu.right l1] using gu.holds hb,
      by simpa [gu.right l2] using gu.holds hb', by omega, by simp; omega, ?_, ?_, o1,
      fun e => q.rule (o2 e)⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | h
      · exact cx
      · exact q.closed y h
    · intro y hy
      simp only [List.length_cons]
      rcases List.mem_cons.1 hy with rfl | h
      · exact tx
      · have := q.tops y h; omega
  have make : ∀ (i v' : Int) (w : State), Stacks R base B z xs w → Grow y w → cost w ≤ cost y + 1 →
      Holds w i (D.fill xs 0) →
      Runs program n "make_node" [11, (L : Int) + xs.length, i] w fun _ x =>
        Runs program n "push" [x.scalar "result"] x fun _ w' => ∃ ys a b, Paired2 T base B z s j L t m
          (set (set (set (set g "domain" v') "left" (w'.array "nodeRight" (g "left"))) "right"
            (w'.array "nodeRight" (g "right"))) "count" ((xs.length : Int) + 1)) w' ys a b := by
    intro i v' w ow gw cw hw
    refine local_node (L := L + xs.length) ow hw (by omega) fun x ox gx cx hx => ?_
    exact next _ _ v' x rfl (by simp only [Term.top]; omega) (.inl rfl) ox (gw.trans gx) (by omega) hx
  have again : Runs program n "instantiate_telescope" [y.array "nodeLeft" (g "left"), B, xs.length] y
      fun _ s' => Runs program n "make_node" [11, (L : Int) + xs.length, s'.scalar "result"] s' fun _ x =>
        Runs program n "push" [x.scalar "result"] x fun _ w' => ∃ ys a b, Paired2 T base B z s j L t m
          (set (set (set (set g "domain" (s'.scalar "result")) "left" (w'.array "nodeRight" (g "left")))
            "right" (w'.array "nodeRight" (g "right"))) "count" ((xs.length : Int) + 1)) w' ys a b := by
    rw [e1]
    exact fill_term d.stacks (by omega) zn (d.grow.holds hD) rfl fun x ox gx cx hx =>
      make _ _ x ox gx cx hx
  have known := fun h : v ≠ 0 => make v v y d.stacks (.refl y) (by omega) (d.value h)
  have sorts : y.array "nodeBound" (y.array "nodeRight" (g "left")) = 0 →
      y.array "nodeBound" (y.array "nodeRight" (g "right")) = 0 →
      Runs program n "push" [y.scalar "propositionSort"] y fun _ w' => ∃ ys a b,
        Paired2 T base B z s j L t m
          (set (set (set (set g "domain" v) "left" (w'.array "nodeRight" (g "left"))) "right"
            (w'.array "nodeRight" (g "right"))) "count" ((xs.length : Int) + 1)) w' ys a b := by
    intro z1 z2
    rw [r1, b1] at z1
    rw [r2, b2] at z2
    exact next (.sort .zero) _ v y rfl (by simp [Term.top]) (.inr ⟨by omega, by omega⟩) d.stacks
      (.refl y) (by omega) (P.proposition d.stacks.went.inv.good)
  simp [entryPart, binderBody, binderLoop, f_equal_binders, binary, truth, q.start, q.tag, q.count, q.first, w1, w2, set_set]
  repeat' first
    | exact (sorts (by assumption) (by assumption)).mono fun _ _ e => by intros; exact e
    | exact again.mono fun _ _ e => e.mono fun _ _ e => e.mono fun _ _ e => by intros; exact e
    | exact (known (by assumption)).mono fun _ _ e => e.mono fun _ _ e => by intros; exact e
    | refine And.intro ?_ ?_
    | intro _

theorem binder_loop {R : Setting} {T : Typing R} (P : Comparing R) (C : Congruent T)
    (A : Abstracts T) {n base B z s j t m f} {L : Nat} (he : ∀ k ≤ n, EqualSpec T k)
    (hj : j = 5 ∨ j = 6) (paid : cost s + 2 ^ 30 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z)
    (high : L ≤ 65535) (l0 : Paired2 T base B z s j L t m f s [] t m) :
    Wp program n binderLoop f s fun r g u =>
      (r = .next ∧ ∃ ys a b, Paired2 T base B z s j L t m g u ys a b) ∨
      (r = .ret 1 ∧ Went R base z u ∧ u.scalar "stackTop" = B ∧ Short s u) := by
  refine wp_loop (body := binderBody) (step := .skip) (t := .arith
    (.bin "&&" (.bin "==" (.bin "&" (.load "nodeTag" (.loc "left")) (.lit 15)) (.loc "tag"))
      (.bin "==" (.bin "&" (.load "nodeTag" (.loc "right")) (.lit 15)) (.loc "tag"))))
    (fun g u => ∃ ys a b, Paired2 T base B z s j L t m g u ys a b) ⟨_, _, _, l0⟩ ?_
  rintro k g u le ⟨xs, a, b, q⟩
  have go : tagOf u (g "left") = j → tagOf u (g "right") = j →
      Wp program k binderBody g u fun r g u =>
        (r = .next ∧ ∃ ys a b, Paired2 T base B z s j L t m g u ys a b) ∨
        (r = .ret 1 ∧ Went R base z u ∧ u.scalar "stackTop" = B ∧ Short s u) := by
    intro ta tb
    obtain ⟨D, b1, rfl, hD, hb⟩ := q.left.binder_of hj ta
    obtain ⟨E, b2, rfl, hE, hb'⟩ := q.right.binder_of hj tb
    have few := q.few
    have pd := q.paid
    have bo := q.bound
    simp only [binder_bound] at bo
    have q0 : Paired2 T base B z s j L t m (set g "domain" 0) u xs (binder j D b1) (binder j E b2) :=
      ⟨by simp [q.start], by simp [q.tag], by simp [q.first], by simp [q.count], q.stacks, q.paid,
        q.grown, q.few, by simpa using q.left, by simpa using q.right, q.low, q.bound, q.closed, q.tops, q.fit,
        q.rule⟩
    have fd : Fit T (D.fill xs 0) (E.fill xs 0) := by
      have := q.fit.2.2
      rw [binder_fill, binder_fill] at this
      exact ⟨Nat.le_zero.1 (fill_bound q.closed D 0 (by omega)),
        Nat.le_zero.1 (fill_bound q.closed E 0 (by omega)), A.domain hj this⟩
    change Wp program k (.seq (.setLoc "domain" (.lit 0)) (.seq domainPart entryPart)) g u _
    rw [wp_seq, wp_setLoc, ev_lit]
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [wp_seq]
    refine (domain_part C (fun m h => he m (by omega)) q.stacks (by omega) zn dz q0.start q0.count
      (by simp) (by simpa using q.right.live) (by simpa using hD) (by simpa using hE) fd).mono ?_
    rintro r f' y (⟨rfl, v, rfl, dm⟩ | ⟨rfl, w1, w2, w3, w4⟩)
    · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      refine (entry_part P A hj paid zn high q0 (by simpa using q.left.live) (by simpa using q.right.live)
        (by simpa using hD) (by simpa using hb) (by simpa using hb') dm).mono ?_
      rintro r f' x ⟨rfl, i⟩
      exact .inl ⟨rfl, i⟩
    · exact ⟨fun h => (by cases h), fun _ => .inr ⟨rfl, w1, w2, by omega, q.grown.trans w4⟩⟩
  have stop : ∃ ys a b, Paired2 T base B z s j L t m g u ys a b := ⟨_, _, _, q⟩
  have go' := fun ta tb => (go ta tb).mono (R := fun r f' s'' => match r with
      | .brk => ∃ ys a b, Paired2 T base B z s j L t m f' s'' ys a b
      | .ret v => v = 1 ∧ Went R base z s'' ∧ s''.scalar "stackTop" = B ∧ Short s s''
      | _ => ∃ ys a b, Paired2 T base B z s j L t m f' s'' ys a b) (by
    rintro r f' x (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h
    · exact ⟨rfl, h⟩)
  simp only [tagOf] at go'
  simp [binary, truth, q.tag]
  repeat' first
    | exact stop
    | exact go' (by assumption) (by assumption)
    | refine And.intro ?_ ?_
    | intro _

/-- The real function `equal_binders`, when its calls of `equal` are correct. -/
theorem equal_binders_step {R : Setting} {T : Typing R} (P : Comparing R) (C : Congruent T)
    (A : Abstracts T) {n} (he : ∀ m < n, EqualSpec T m) : BindersSpec T n := by
  intro z s i j t m base Q wz paid zn bs dz ht hm ft _ tj h
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_equal_binders) rfl rfl ?_
    have hi1 := (wz.inv.core.of ht).numbers
    have hi2 := (wz.inv.core.of hm).numbers
    have t1 := (wz.inv.core.of ht).top
    have t2 := (wz.inv.core.of hm).top
    have num := wz.inv.numbers
    have n4 := num.stack
    have c1 := ft.1
    have c2 := ft.2.1
    simp only [Closes] at c1 c2
    have loop := fun (L : Nat) (f : Frame) (hl : t.top ≤ L ∧ m.top ≤ L ∧ L ≤ 65535)
        (f1 : f "base" = s.scalar "stackTop") (f2 : f "tag" = tagOf s i) (f3 : f "first" = L)
        (f4 : f "count" = 0) (f5 : f "left" = i) (f6 : f "right" = j) =>
      binder_loop (n := n) (B := s.scalar "stackTop") (z := z) (s := s) (j := tagOf s i) (t := t)
        (m := m) (f := f) (L := L) (base := base) P C A (fun k hk => he k (by omega)) tj paid zn dz hl.2.2
        ⟨f1, f2, f3, by simpa using f4, ⟨wz, by simp, by simp, bs, by omega⟩, by simp, .refl s, by simp,
          by rw [f5]; exact ht, by rw [f6]; exact hm, ⟨hl.1, hl.2.1⟩, by simp; omega, by simp, by simp,
          by rw [fill_closed _ (by omega), fill_closed _ (by omega)]; exact ft,
          by rw [fill_closed _ (by omega), fill_closed _ (by omega)]; exact id⟩
    have rest : ∀ f u ys a b, ∀ L : Nat, Paired2 T base (s.scalar "stackTop") z s (tagOf s i) L t m f u ys a b →
        Runs program n "instantiate_telescope" [f "left", s.scalar "stackTop", ys.length] u fun _ x =>
          Runs program n "instantiate_telescope" [f "right", s.scalar "stackTop", ys.length] x fun _ y =>
            Runs program n "equal" [x.scalar "result", y.scalar "result"]
              { y with scalar := set y.scalar "stackTop" (s.scalar "stackTop") } fun r v =>
                (r = 0 → Q 0 v) ∧ (r ≠ 0 → Q 1 v) := by
      intro f u ys a b L q
      have few := q.few
      have pd := q.paid
      refine fill_term q.stacks (by omega) zn q.left rfl fun x ox gx cx hx => ?_
      refine fill_term ox (by omega) zn (gx.holds q.right) rfl fun y oy gy cy hy => ?_
      have ny := oy.went.inv.numbers
      have y1 := ny.fuel
      have y2 := ny.epoch
      have y3 := ny.cost
      have y5 := oy.went.cost
      have cv0 := cy
      have g := soft_near oy.went.inv.core oy.went.inv.tables (near_top y (s.scalar "stackTop"))
      have ct : cost { y with scalar := set y.scalar "stackTop" (s.scalar "stackTop") } = cost y := by
        simp [cost]
      have wy := oy.went.paid g ⟨by simp; omega, by simp; omega, by omega, by simp; omega⟩
        (fun _ _ => rfl) (by omega)
      refine he n (by omega) wy.inv (dz.went wy) (g.grow.holds (gy.holds hx))
        (g.grow.holds hy) q.fit.1 q.fit.2.1 q.fit.2.2 fun r v wv tv sv => ?_
      have w := wy.trans wv (by simpa using bs)
      have tv : v.scalar "stackTop" = s.scalar "stackTop" := by simpa using tv
      have kv := wv.cost
      have gv := (((q.grown.trans gx).trans gy).trans g.grow).trans wv.grow
      exact ⟨fun e => h 0 v w tv ⟨by omega, gv⟩ fun _ => q.rule (sv e),
        fun _ => h 1 v w tv ⟨by omega, gv⟩ (by omega)⟩
    have stop := fun u (w : Went R base z u) (e : u.scalar "stackTop" = s.scalar "stackTop")
        (c : Short s u) => h 1 u w e c (by omega)
    have eb : f_equal_binders.body = .seq (.setLoc "base" (.glob "stackTop"))
      (.seq (.setLoc "tag" (.bin "&" (.load "nodeTag" (.loc "left")) (.lit 15)))
      (.seq (.setLoc "first" (.cond (.bin ">" (.load "nodeFree" (.loc "left"))
          (.load "nodeFree" (.loc "right"))) (.load "nodeFree" (.loc "left"))
          (.load "nodeFree" (.loc "right"))))
      (.seq (.setLoc "count" (.lit 0)) (.seq (.setLoc "domain" (.lit 0)) (.seq binderLoop
        (match f_equal_binders.body with
          | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ r))))) => r
          | _ => .skip)))))) := rfl
    rw [eb]
    simp [f_equal_binders, binary, truth]
    intros
    refine ⟨fun le => ?_, fun lt => ?_⟩
    · intros
      refine (loop m.top _ ⟨by omega, by omega, by omega⟩ (by simp) (by simp [tagOf])
        (by simp [t2]) (by simp) (by simp) (by simp)).mono ?_
      rintro r f u (⟨rfl, ys, a, b, q⟩ | ⟨rfl, w, e, c⟩)
      · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        rw [q.start, q.count]
        exact rest f u ys a b _ q
      · exact ⟨fun h => (by cases h), fun _ => stop u w e c⟩
    · intros
      refine (loop t.top _ ⟨by omega, by omega, by omega⟩ (by simp) (by simp [tagOf])
        (by simp [t1]) (by simp) (by simp) (by simp)).mono ?_
      rintro r f u (⟨rfl, ys, a, b, q⟩ | ⟨rfl, w, e, c⟩)
      · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        rw [q.start, q.count]
        exact rest f u ys a b _ q
      · exact ⟨fun h => (by cases h), fun _ => stop u w e c⟩

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- Two terms that are equal in a context of the kernel are alike. -/
theorem Standing.alike (sw : Sealed W) (lw : Lawful W us) {S G a b x y A} (ag : Standing W us S G)
    (sa : Sees S 0 a x) (sb : Sees S 0 b y) (e : Judge W us G (same x y A)) : Alike W us a b :=
  let ⟨_, _, Q, H, _, gr, mv, rn⟩ := ag
  let e' := e.ren sw rn
  let f := e'.regular sw lw gr.sound
  .inr ⟨Q, H, _, _, _, gr, sa.views.move_top mv, sb.views.move_top mv, f.1, f.2.1, e'⟩

/-- Both bodies have types after the kernel opens them with one variable. -/
theorem open_bodies (sw : Sealed W) (cons : Conservative W us) {S G L D b D' b' A A' y y' B B' l l'}
    (ag : Standing W us S G) (e : Alike W us D D') (lD : D.top ≤ L) (lb : b.top ≤ L)
    (lb' : b'.top ≤ L) (sD : Sees S 0 D A) (sD' : Sees S 0 D' A') (sb : Sees S 1 b y)
    (sb' : Sees S 1 b' y') (tA : Judge W us G (typed A (.sort l)))
    (tA' : Judge W us G (typed A' (.sort l'))) (ty : Judge W us (A :: G) (typed y B))
    (ty' : Judge W us (A' :: G) (typed y' B')) :
    Judge W us G (same A A' (.sort l)) ∧ Standing W us (S.push L D) (A :: G) ∧
      Sees (S.push L D) 0 (b.fill [.free L D] 0) y ∧ Sees (S.push L D) 0 (b'.fill [.free L D] 0) y' ∧
      Judge W us (A :: G) (typed y' B') := by
  have s := (e.at sw cons S G ag _ _ _ sD sD' tA ⟨_, tA'⟩)
  exact ⟨s.1, ag.push sw lD sD tA, sb.open lb rfl, sb'.open lb' rfl,
    Judge.exchange sw (.symm s.1) ty'⟩

/-- The typed theory satisfies the rules in `Abstracts`. -/
theorem typing_abstracts (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R) :
    Abstracts (typing sw inj uniq cons R e) where
  domain := by
    rintro j D b D' b' hj ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩
    rcases hj with rfl | rfl
    · obtain ⟨_, _, rfl, p, _⟩ := v.of_lam
      obtain ⟨_, _, rfl, p', _⟩ := v'.of_lam
      obtain ⟨_, _, x, _⟩ := lam_inv t
      obtain ⟨_, _, x', _⟩ := lam_inv t'
      exact ⟨S, G, ag, ⟨_, _, p, x⟩, ⟨_, _, p', x'⟩⟩
    · obtain ⟨_, _, rfl, p, _⟩ := v.of_pi
      obtain ⟨_, _, rfl, p', _⟩ := v'.of_pi
      obtain ⟨_, _, x, _⟩ := pi_inv t
      obtain ⟨_, _, x', _⟩ := pi_inv t'
      exact ⟨S, G, ag, ⟨_, _, p, x⟩, ⟨_, _, p', x'⟩⟩
  body := by
    rintro j L D b D' b' hj ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩ q l1 l2 l3
    rcases hj with rfl | rfl
    · obtain ⟨_, _, rfl, p, p2⟩ := v.of_lam
      obtain ⟨_, _, rfl, p', p2'⟩ := v'.of_lam
      obtain ⟨_, _, x, x2, _⟩ := lam_inv t
      obtain ⟨_, _, x', x2', _⟩ := lam_inv t'
      obtain ⟨_, a1, a2, a3, a4⟩ := open_bodies sw cons ag q l1 l2 l3 p p' p2 p2' x x' x2 x2'
      exact ⟨_, _, a1, ⟨_, _, a2, x2⟩, ⟨_, _, a3, a4⟩⟩
    · obtain ⟨_, _, rfl, p, p2⟩ := v.of_pi
      obtain ⟨_, _, rfl, p', p2'⟩ := v'.of_pi
      obtain ⟨_, _, x, x2⟩ := pi_inv t
      obtain ⟨_, _, x', x2'⟩ := pi_inv t'
      obtain ⟨_, a1, a2, a3, a4⟩ := open_bodies sw cons ag q l1 l2 l3 p p' p2 p2' x x' x2 x2'
      exact ⟨_, _, a1, ⟨_, _, a2, x2⟩, ⟨_, _, a3, a4⟩⟩
  bind := by
    rintro j L D b D' b' hj ⟨S, G, ag, ⟨_, _, v, t⟩, ⟨_, _, v', t'⟩⟩ q l1 l2 l3 k
    rcases hj with rfl | rfl
    · obtain ⟨_, _, rfl, p, p2⟩ := v.of_lam
      obtain ⟨_, _, rfl, p', p2'⟩ := v'.of_lam
      obtain ⟨_, _, x, x2, _⟩ := lam_inv t
      obtain ⟨_, _, x', x2', _⟩ := lam_inv t'
      obtain ⟨a0, a1, a2, a3, a4⟩ := open_bodies sw cons ag q l1 l2 l3 p p' p2 p2' x x' x2 x2'
      obtain ⟨b0, b1⟩ := k.at sw cons _ _ a1 _ _ _ a2 a3 x2 ⟨_, a4⟩
      exact ag.alike sw lw (.lam p p2) (.lam p' p2') (.sameLam a0 b0)
    · obtain ⟨_, _, rfl, p, p2⟩ := v.of_pi
      obtain ⟨_, _, rfl, p', p2'⟩ := v'.of_pi
      obtain ⟨_, _, x, x2⟩ := pi_inv t
      obtain ⟨_, _, x', x2'⟩ := pi_inv t'
      obtain ⟨a0, a1, a2, a3, a4⟩ := open_bodies sw cons ag q l1 l2 l3 p p' p2 p2' x x' x2 x2'
      obtain ⟨b0, b1⟩ := k.at sw cons _ _ a1 _ _ _ a2 a3 x2 ⟨_, a4⟩
      exact ag.alike sw lw (.pi p p2) (.pi p' p2') (.samePi a0 b0)

end Lanoda.Shell
