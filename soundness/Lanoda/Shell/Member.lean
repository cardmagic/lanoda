import Lanoda.Shell.Recursive
/-! `instantiate_family_member`: the type of a constructor for the levels and the parameters of a family of the table. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The first loop of `instantiate_family_member`. -/
def argumentsLoop : Stmt := match dropParts 4 f_instantiate_family_member.body with
  | .seq l _ => l
  | _ => .skip

/-- The first loop puts the parameters above the top of the stack. -/
theorem arguments_loop {n s c ls us vs} {f : Frame} (w : Inv R s) (fb : f "base" = s.scalar "stackTop") (fi : f "index" = us.length)
    (hp : Holds s (f "term") (applied (.const c ls) us)) (few : us.length ≤ 65535) (ev : vs = us.reverse) :
    Wp program n argumentsLoop f s fun r g x => r = .next ∧ Calmly R s x ∧ Holds x (g "term") (.const c ls) ∧ s.scalar "stackTop" + us.length ≤ 2 ^ 28 ∧
      (∀ k (h : k < vs.length), Holds x (x.array "stack" (s.scalar "stackTop" + k)) vs[k]) ∧
      (∀ y ∈ ["member", "base", "count", "family"], g y = f y) := by
  have n4 := w.numbers.stack
  have lv : vs.length = us.length := by simp [ev]
  simp only [argumentsLoop, dropParts, f_instantiate_family_member]
  refine wp_loop (fun g x => ∃ us1 us2, us = us2 ++ us1 ∧ g "index" = us1.length ∧ Holds x (g "term") (applied (.const c ls) us1) ∧
      Calmly R s x ∧ (us2 ≠ [] → s.scalar "stackTop" + us.length ≤ 2 ^ 28) ∧ (∀ k (h : k < vs.length), us1.length ≤ k → Holds x (x.array "stack" (s.scalar "stackTop" + k)) vs[k]) ∧
      (∀ y ∈ ["member", "base", "count", "family"], g y = f y))
    ⟨us, [], rfl, fi, hp, .refl w, fun q => absurd rfl q, fun k h l => by omega, fun _ _ => rfl⟩ ?_
  rintro m g x _ ⟨us1, us2, eu, gi, hx, cx, room, val, keep⟩
  have gb : g "base" = s.scalar "stackTop" := by rw [keep _ (by simp)]; exact fb
  have ll : us.length = us2.length + us1.length := by rw [eu]; simp
  simp [binary, truth, gi, gb]
  refine ⟨fun done => ?_, fun more => ?_⟩
  · have : us1 = [] := by cases us1 with
      | nil => rfl
      | cons a l => simp at done
    subst this
    refine ⟨cx, hx, ?_, fun k h => val k h (by simp), keep _ (by simp), by rw [fb], keep _ (by simp), keep _ (by simp)⟩
    by_cases e : us2 = []
    · subst e; simp at ll; simp [ll]; omega
    · exact room e
  · cases us1 with
    | nil => simp at more
    | cons a us1 =>
      have hx' : Holds x (g "term") (.app (applied (.const c ls) us1) a) := hx
      obtain ⟨hl, hr⟩ : Holds x (x.array "nodeLeft" (g "term")) (applied (.const c ls) us1) ∧
          Holds x (x.array "nodeRight" (g "term")) a := by
        cases hx' with
        | app v e q1 q2 => exact ⟨q1, q2⟩
      simp only [List.length_cons] at ll ⊢
      have cap : (program.width "stack").capacity = 268435456 := rfl
      rw [wrap_small (n := (us1.length + 1 : Nat) - 1) (by omega) (by omega)]
      rw [wrap_small (by omega) (by omega)]
      intros
      have ca := cx.above (j := s.scalar "stackTop" + ((us1.length + 1 : Nat) - 1)) (v := x.array "nodeRight" (g "term")) (by omega)
      have ne : Near x { x with array := set x.array "stack" (setAt (x.array "stack") (s.scalar "stackTop" + ((us1.length + 1 : Nat) - 1))
          (x.array "nodeRight" (g "term"))) } := ⟨fun _ m => set_other _ m, fun _ _ _ => rfl⟩
      have gr := (soft_near cx.1.inv.core cx.1.inv.tables ne).grow
      refine ⟨us1, us2 ++ [a], by simp [eu], by omega, gr.holds hl, ca, fun _ => ?_, fun k h l => ?_, ?_⟩
      · by_cases e : us2 = []
        · subst e; simp at ll; omega
        · exact room e
      · by_cases e : k = us1.length
        · subst e
          have : vs[us1.length] = a := by simp [ev, eu]
          rw [this]
          simp only [set_same, setAt]
          rw [if_pos (by omega)]
          exact gr.holds hr
        · simp only [set_same, setAt]
          rw [if_neg (by omega)]
          exact gr.holds (val k h (by simp; omega))
      · exact ⟨keep _ (by simp), by rw [fb], keep _ (by simp), keep _ (by simp)⟩

/-- `peel_parameters` removes the binders of the parameters and puts the values in their place. The stack holds the values. -/
theorem peel_parameters_step {n u i a z base} {b : Int} {us vs : List Term} {Q : Int → State → Prop} (w : Went R base z u) (paid : cost u + 1 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (hd : Holds u i a) (lo : 0 ≤ b) (hi : b + us.length ≤ 2 ^ 40) (few : us.length ≤ 65535) (ev : vs = us.reverse)
    (cl : ∀ x ∈ us, Term.bound x = 0) (val : ∀ (k : Nat) (h : k < vs.length), Holds u (u.array "stack" (b + k)) vs[k])
    (h : ∀ x m, Went R base z x → Grow u x → cost x ≤ cost u + 1 → x.array "stack" = u.array "stack" →
      x.scalar "stackTop" = u.scalar "stackTop" → Holds x (x.scalar "result") m → Strip a vs m → Q 0 x) :
    Runs program n "peel_parameters" [i, b, us.length] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_peel_parameters) rfl rfl ?_
    simp [f_peel_parameters]
    have lv : vs.length = us.length := by simp [ev]
    refine Wp.mono (wp_loop (fun g x => x = u ∧ ∃ (k : Nat) (m : Term), k ≤ us.length ∧ g "index" = k ∧ g "count" = us.length ∧ g "base" = b ∧
        Holds u (g "type") m ∧ Strip a (vs.take k) (m.fill (vs.take k).reverse 0))
      (Q := fun r g x => r = .next ∧ x = u ∧ g "count" = us.length ∧ g "base" = b ∧ ∃ m, Holds u (g "type") m ∧ Strip a vs (m.fill us 0))
      ⟨rfl, 0, a, by omega, by simp, by simp, by simp, by simpa using hd, by simpa [fill_nil] using Strip.nil⟩ ?_) ?_
    · rintro m g x _ ⟨rfl, k, t, le, gi, gc, gb, ht, st⟩
      simp [binary, truth, gi, gc]
      refine ⟨fun done => ?_, fun more => ?_⟩
      · obtain rfl : k = us.length := by omega
        rw [← lv, List.take_length] at st
        exact ⟨gb, t, ht, by simpa [ev] using st⟩
      · intro _ _ tag _ _
        obtain ⟨D, e, rfl, _, he⟩ := ht.pi_parts tag
        refine ⟨k + 1, by omega, by rw [wrap_small (by omega) (by omega)]; rfl, gb, e, he, ?_⟩
        rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append]
        exact Strip.next (fun x hx => cl x (by have := List.mem_of_mem_take (List.mem_reverse.1 hx); simpa [ev] using this)) st
    · rintro r g x ⟨er, rfl, gc, gb, m, hm, st⟩
      refine ⟨fun _ => ?_, fun q => absurd er q⟩
      rw [gb, gc]
      have num := w.inv.numbers
      have n1 := num.fuel
      have n2 := num.epoch
      have n4 := num.stack
      have cs : cost x = x.scalar "walkEpoch" + 2 ^ 32 * x.scalar "fuel" := rfl
      have rd : Ready x b true us := ⟨w.inv.core, w.inv.tables, by omega, fun k hk => by
        have := val (us.length - 1 - k) (by omega)
        simp only [ite_true]
        rw [show b + us.length - 1 - (k : Int) = b + ((us.length - 1 - k : Nat) : Int) by omega]
        subst ev
        rw [List.getElem_reverse] at this
        simpa [show us.length - 1 - (us.length - 1 - k) = k by omega] using this, w.inv.stamps, by omega⟩
      refine instantiate_telescope_spec rd hm fun y sx => ?_
      have q4 := soft_substituted sx
      have x1 : y.scalar "stackTop" = x.scalar "stackTop" := sx.outside.scalars _ (by decide)
      have x2 : y.scalar "fuel" = x.scalar "fuel" := sx.outside.scalars _ (by decide)
      have x3 := sx.epoch
      have xs : y.array "stack" = x.array "stack" := sx.outside.arrays _ (by decide)
      have cx : cost y = y.scalar "walkEpoch" + 2 ^ 32 * y.scalar "fuel" := rfl
      exact h y _ (w.paid q4 ⟨by omega, by omega, by omega, by omega⟩ (fun k _ => by rw [xs]) (by omega)) sx.grow (by omega) xs x1 sx.holds st

/-- The real function `instantiate_family_member`. `m` is the type of the constructor `k` for the levels `ls` and the parameters `us`. -/
theorem family_member_step {n base z Ts u Hs c ls us ns t k} {fam : Nat} {Q : Int → State → Prop} (o : Opened R base z 0 Ts u)
    (paid : cost u + 2 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (hh : Heads u Hs) (hk : Hs[fam]? = some (c, applied (.const c ls) us))
    (pc : u.array "inductiveParameters" c = us.length) (few : us.length ≤ 65535) (en : Entry u "constantType" k ns t)
    (h : ∀ x a m, Opened R base z 0 Ts x → Grow u x → cost x ≤ cost u + 2 → Like a (t.instLevels (assign ns ls)) →
      Strip a us.reverse m → Holds x (x.scalar "result") m → Q 0 x) :
    Runs program n "instantiate_family_member" [k, fam] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_instantiate_family_member) rfl rfl ?_
    obtain ⟨lk, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have e1 := hh.name fam lk
    have e2 := hh.head fam lk
    have cl := hh.closed _ (List.getElem_mem lk)
    rw [ek] at e1 e2 cl
    simp only at e1 e2 cl
    have cu := (closes_applied.1 cl).2
    have w := o.went.inv
    have n4 := w.numbers.stack
    have ot := o.top
    have or := o.context.range
    simp [f_instantiate_family_member, e1]
    intros
    have loop := arguments_loop (n := n) (c := c) (ls := ls) (us := us) (f := set (set (set (set (set (set (fun x => 0) "family" fam) "member" k) "base" (u.scalar "stackTop")) "count" (u.array "inductiveParameters" c)) "term" (u.array "familyHead" fam)) "index" (u.array "inductiveParameters" c)) w (by simp) (by simpa using pc) (by simpa using e2) few rfl
    simp only [argumentsLoop, dropParts, f_instantiate_family_member] at loop
    refine loop.mono fun r g x ⟨er, cx, hx, room, val, keep⟩ => ⟨fun _ => ?_, fun q => absurd er q⟩
    have kn : g "member" = k := by rw [keep _ (by simp)]; simp
    have kb : g "base" = u.scalar "stackTop" := by rw [keep _ (by simp)]; simp
    have kc : g "count" = us.length := by rw [keep _ (by simp)]; simp [pc]
    have hl : Lists x (x.array "nodeRight" (g "term")) ls := by cases hx with | const _ _ e y => exact y
    simp [binary]
    intros
    rw [kn, kb, kc, wrap_small (by omega) (by omega)]
    have wx := o.went.trans cx.1 (by omega)
    have w0 := cx.1.inv.lifted (c := u.scalar "stackTop") (b := u.scalar "stackTop" + us.length) (by omega)
    generalize ey : ({ scalar := set x.scalar "stackTop" (u.scalar "stackTop" + us.length), array := x.array } : State) = y at w0
    have ea : y.array = x.array := by subst ey; rfl
    have ty : y.scalar "stackTop" = u.scalar "stackTop" + us.length := by subst ey; simp
    have wy := wx.trans w0 (by omega)
    have gy := cx.1.grow.trans w0.grow
    have cy : cost y ≤ cost u := Int.le_trans w0.cost cx.1.cost
    have a1 : x.array "constantType" = u.array "constantType" := cx.1.arrays _ (by decide)
    have a2 : x.array "constantLevels" = u.array "constantLevels" := cx.1.arrays _ (by decide)
    have en' := en.grow gy (by rw [ea, a2]) (by rw [ea, a1])
    have num := wy.inv.numbers
    have n1 := num.fuel
    have n2 := num.epoch
    have cs : cost y = y.scalar "walkEpoch" + 2 ^ 32 * y.scalar "fuel" := rfl
    rw [← ea]
    refine instantiate_universes_spec wy.inv.core wy.inv.tables wy.inv.zeroed en'.holds en'.names (w0.grow.lists (ea ▸ hl)) en'.nodup
      wy.inv.stamps (by omega) fun v a kv _ hv lk => ?_
    have q1 : Soft y v := soft_kept (e := 1) ⟨kv.core, kv.tables, kv.grow, kv.outside, kv.stamps, kv.epoch⟩
    have u1 : v.scalar "fuel" = y.scalar "fuel" := kv.outside.scalars _ (by decide)
    have u2 := kv.epoch
    have u3 : v.scalar "stackTop" = y.scalar "stackTop" := kv.outside.scalars _ (by decide)
    have u4 : v.array "stack" = y.array "stack" := kv.outside.arrays _ (by decide)
    have cv : cost v = v.scalar "walkEpoch" + 2 ^ 32 * v.scalar "fuel" := rfl
    have wv := wy.paid q1 ⟨by omega, by omega, by omega, by rw [u3]; exact num.stack⟩ (fun _ _ => by rw [u4]) (by omega)
    have hi : u.scalar "stackTop" + (us.length : Int) ≤ 2 ^ 40 := by omega
    refine peel_parameters_step (us := us) wv (by omega) zn hv n4.1 hi few rfl cu (fun k hk => by
      rw [u4, ea]; exact (w0.grow.trans kv.grow).holds (val k hk)) fun p m wp gp cp sp tp hp st => ?_
    have wq := wp.inv.lifted (c := u.scalar "stackTop") (b := u.scalar "stackTop") n4
    have low : ∀ j < u.scalar "stackTop", p.array "stack" j = u.array "stack" j := fun j hj => by
      rw [sp, u4, ea]; exact cx.1.low j hj
    have gq := ((gy.trans kv.grow).trans gp).trans wq.grow
    exact h _ a m ⟨wp.trans wq (by omega), ⟨fun i hi => by
        have := low (base + i) (by omega)
        exact this ▸ gq.holds (o.context.entry i hi), or⟩, by simpa using ot⟩ gq (by have := wq.cost; omega) lk st
      (by simpa using wq.grow.holds hp)
end Lanoda.Shell
