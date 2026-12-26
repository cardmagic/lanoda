import Lanoda.Shell.Sharing
/-! `check_constructor_header`: the type of a constructor starts with the parameters of the group. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop} {framed : List Term → Prop} {shared : List Term → Term → Prop}

/-- The loop of `check_constructor_header`. -/
def headerLoop : Stmt := match dropParts 8 f_check_constructor_header.body with
  | .seq l _ => l
  | _ => .skip

/-- The state of the loop over the parameters of a constructor. -/
structure Headed (T : Typing R) (shared : List Term → Term → Prop) (z s : State) (base : Int) (Ps : List Term) (t : Term)
    (f : Frame) (u : State) (k : Nat) (b : Term) : Prop where
  index : f "parameter" = k
  opened : Opened R base z 0 Ps u
  paid : cost u ≤ cost s + k
  body : Holds u (f "type") b
  low : b.top ≤ 0
  bound : b.bound ≤ k
  shares : shared (Ps.take k).reverse (b.fill (locals 0 (Ps.take k)) 0)
  same : Matches T t (Ps.take k) (b.fill (locals 0 (Ps.take k)) 0)

/-- For a constructor, the loop ends only when each parameter has the type of the parameter of the first family. -/
theorem header_loop (H : Sharing T ok framed shared) (he : ∀ m, EqualSpec T m) {n z s base t f Ps}
    (paid : cost s + 2 ^ 31 ≤ cost z) (zn : cost z ≤ 2 ^ 61) (dz : Defines R z) (few : Ps.length ≤ 65535)
    (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse)
    (pc : z.scalar "parameterCount" = Ps.length) (pb : z.scalar "parameterBase" = base)
    (l0 : Headed T shared z s base Ps t f s 0 t) :
    Wp program n headerLoop f s fun r g u => r = .next ∧ ∃ b, Headed T shared z s base Ps t g u Ps.length b := by
  refine wp_loop (fun g u => ∃ k b, k ≤ Ps.length ∧ Headed T shared z s base Ps t g u k b)
    ⟨0, t, by omega, l0⟩ ?_
  rintro j g u _ ⟨k, b, le, a⟩
  have pd := a.paid
  have uc : u.scalar "parameterCount" = Ps.length := by rw [a.opened.went.scalars _ (by decide), pc]
  have ub : u.scalar "parameterBase" = base := by rw [a.opened.went.scalars _ (by decide), pb]
  simp [binary, truth, a.index, uc, ub]
  refine ⟨fun q => ?_, fun q => ?_⟩
  · obtain rfl : k = Ps.length := by omega
    exact ⟨b, a⟩
  intros
  rename_i tag _ _
  obtain ⟨D, b', rfl, dD, db⟩ := a.body.pi_parts tag
  have bd := a.bound
  have lw := a.low
  simp only [Term.bound, Term.top] at bd lw
  have gl := a.body.live
  have pr := a.opened.context.range
  have len : (Ps.take k).length = k := by simp; omega
  have cx : Context u base 0 (Ps.take k) := by
    refine ⟨fun i hi => ?_, by rw [len]; omega⟩
    have := a.opened.context.entry i (by omega)
    simpa using this
  have go := open_prefix (n := j) a.opened.went cx (by rw [len]; have := a.opened.top; have := a.opened.went.inv.numbers.stack; omega) (by omega) zn dD (Q := fun _ x => 0 ≤ wrap (x.scalar "parameterBase" + (k : Int)) →
      wrap (x.scalar "parameterBase" + (k : Int)) < (program.width "stack").capacity →
      0 ≤ x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))) →
      x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))) < (program.width "nodeRight").capacity →
      Runs program j "equal" [x.scalar "result", x.array "nodeRight" (x.array "stack" (wrap (x.scalar "parameterBase" + (k : Int))))] x
        fun r y => r = 0 → 0 ≤ g "type" → g "type" < (program.width "nodeRight").capacity →
        ∃ k', k' ≤ Ps.length ∧ ∃ b,
          Headed T shared z s base Ps t (set (set g "type" (y.array "nodeRight" (g "type"))) "parameter" (wrap ((k : Int) + 1))) y k' b)
    fun x wx gx cx' tx sx hx => ?_
  · rw [len] at go
    exact go.mono fun _ _ e => e
  · rw [show x.scalar "parameterBase" = base by rw [wx.scalars _ (by decide), pb], show wrap (base + (k : Int)) = base + k from wrap_small (by omega) (by omega)]
    intros
    have ox : Opened R base z 0 Ps x := ⟨wx, ⟨fun i hi => by rw [sx]; exact gx.holds (a.opened.context.entry i hi), pr⟩, by rw [tx]; exact a.opened.top⟩
    have hE := (ox.context.entry k q).free_of.2
    have rv : (Ps.take (k + 1)).reverse = Ps[k] :: (Ps.take k).reverse := by rw [List.take_succ_eq_append_getElem q]; simp
    have fk : framed (Ps[k] :: (Ps.take k).reverse) := rv ▸ H.take fr (k + 1)
    have lr : (Ps.take k).reverse.length = k := by simp; omega
    have sh := a.shares
    have mt := a.same
    simp only [Term.fill] at sh mt
    have cD : Closes (D.fill (locals 0 (Ps.take k)) 0) := Nat.le_zero.1 (fill_bound locals_bound D 0 (by rw [locals_length, len]; omega))
    refine he j wx.inv (dz.went wx) hx hE cD (closed _ (List.getElem_mem q)) (H.both sh fk) fun r y wy ty eq => ?_
    intro r0 _ _
    have := wy.cost
    refine ⟨k + 1, by omega, b', by rw [wrap_small (by omega) (by omega)]; simp, ox.later wy (Int.le_refl _) ty, by omega, ?_,
      by omega, by omega, ?_, ?_⟩
    · have := (gx.trans wy.grow).holds db
      simpa [(gx.trans wy.grow).right gl] using this
    · have := H.swap sh fk (eq r0)
      rw [rv, List.take_succ_eq_append_getElem q, locals_snoc, fill_cons _ locals_bound]
      simpa [lr, len] using this
    · have := mt.snoc (eq r0)
      rw [List.take_succ_eq_append_getElem q, locals_snoc, fill_cons _ locals_bound]
      simpa [len] using this

/-- What the kernel knows after `check_constructor_header`. `P` is the type after the parameters. -/
structure Headline (T : Typing R) (z : State) (base : Int) (c f i : Int) (t : Term) (v : State) (Ps : List Term) (P : Term) : Prop where
  kind : z.array "constantKind" c = 7
  job : z.array "constantJob" c = z.scalar "currentDeclaration"
  owner : z.array "constructorInductive" c = f
  place : z.array "constructorIndex" c = i
  parameters : z.array "constructorParameters" c = Ps.length
  universes : z.array "constantLevels" c = z.scalar "familyUniverses"
  known : z.array "nameKnown" c = 0 ∨ z.array "nameParent" c = f
  opened : Opened R base z 0 Ps v
  paid : cost v + 2 ^ 31 ≤ cost z
  typed : ∃ l, T.typed 1 t (.sort l)
  starts : Matches T t Ps P

/-- The real function `check_constructor_header`. -/
theorem check_header (K : Limits R ok) (H : Sharing T ok framed shared) {n s c t base Ps} {j i : Int} {Q : Int → State → Prop}
    (hs : ∀ m, SortSpec T m) (he : ∀ m, EqualSpec T m) (o : Opened R base s 0 Ps s) (df : Defines R s)
    (hd : Holds s (s.array "constantType" c) t) (cl : Closes t) (rd : T.ready 1 t)
    (sh : ∀ l, T.typed 1 t (.sort l) → shared [] t) (few : Ps.length ≤ 65535) (closed : ∀ D ∈ Ps, Term.bound D = 0) (fr : framed Ps.reverse)
    (pc : s.scalar "parameterCount" = Ps.length) (pb : s.scalar "parameterBase" = base) (room : cost s + 2 ^ 32 ≤ 2 ^ 61)
    (h : ∀ v P, Headline T (rich s) base c (s.array "groupNames" j) i t v Ps P → shared Ps.reverse P → Q 0 v) :
    Runs program n "check_constructor_header" [c, j, i] s Q := by
  have w := o.went.inv
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_constructor_header) rfl rfl ?_
    have n4 := w.numbers.stack
    have rc := rich_cost s
    have pr := o.context.range
    have ot := o.top
    simp [f_check_constructor_header, binary, truth]
    intro _ _ _ _ _ _ a1 _ _ a2 _ _ a3 _ _
    refine ⟨fun a4 => ?_, fun _ _ _ a4 => ?_⟩
    all_goals
      have b4 : s.array "nameKnown" c = 0 ∨ s.array "nameParent" c = s.array "groupNames" j := by
        first | exact .inl a4 | exact .inr a4
      intro _ _ a5 _ _ a6 _ _ a7
      refine hs n w df hd cl rd fun u l wu tu dl ty => ?_
      have wz : Went R base (rich s) u := (rich_went (base := base) w).trans wu (by omega)
      have uc := wu.cost
      have b0 : t.bound = 0 := cl
      have t0 : t.top ≤ 0 := by simpa using K.top (H.limited (sh l ty))
      have z0 : t.fill (locals 0 (Ps.take 0)) 0 = t := fill_closed _ (by omega)
      have ou : Opened R base (rich s) 0 Ps u := ⟨wz, ⟨fun i hi => by
        rw [wu.low _ (by omega)]; exact wu.grow.holds (o.context.entry i hi), pr⟩, by rw [tu]; exact ot⟩
      have loop := header_loop H he (n := n) (z := rich s) (s := u) (base := base) (t := t) (Ps := Ps)
        (f := set (set (set (set (set (set (set (fun x => 0) "index" i) "position" j) "name" c) "type" (s.array "constantType" c)) "parameter" 0) "family"
            (s.array "groupNames" j)) "parameter" 0) (by omega) (by omega) df.rich few closed fr (by simpa [rich] using pc)
        (by simpa [rich] using pb)
        ⟨by simp, ou, by simp, by simpa using wu.grow.holds hd, t0, by omega, by rw [z0]; simpa using sh l ty, by rw [z0]; simpa using .nil⟩
      simp only [headerLoop, dropParts, f_check_constructor_header] at loop
      refine loop.mono fun r g v ⟨e, b, a⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
      have pd := a.paid
      have ash := a.shares
      have ams := a.same
      rw [List.take_length] at ash ams
      exact h v _ ⟨by simpa [rich] using a1, by simpa [rich] using a2, by simpa [rich] using a3, by simpa [rich] using a5,
        by simpa [rich, pc] using a6, by simpa [rich] using a7, by simpa [rich] using b4, a.opened, by omega, ⟨l, ty⟩, ams⟩ ash

end Lanoda.Shell
