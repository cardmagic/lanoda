import Lanoda.Shell.Turn
import Lanoda.Shell.Operate
/-! The two sides of each equation of `certify_operation` have a type in the theory. -/
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

theorem Sees.widen {S : Scope} {k t e} (h : Sees (fun _ => none) k t e) : Sees S k t e := by
  induction h with
  | var l => exact .var l
  | free l => cases l
  | sort l => exact .sort l
  | const c ls => exact .const c ls
  | app _ _ x y => exact .app x y
  | lam _ _ x y => exact .lam x y
  | pi _ _ x y => exact .pi x y
  | letE _ _ _ x y z => exact .letE x y z
  | proj c i _ x => exact .proj c i x
  | natural n l r => exact .natural n l r

/-- A term without variables keeps its type in each context. -/
theorem Has.widen (sw : Sealed W) {S : Scope} {G t T} (h : Has W us (fun _ => none) [] t T) : Has W us S G t T := by
  obtain ⟨x, A, a, b, j⟩ := h
  have := j.weaken sw (D := G) (k := 0) (G' := G) (by simpa using Insert.zero (D := G) (G := []))
  refine ⟨x, A, a.widen, b.widen, ?_⟩
  simpa [Form.lift, a.shut _ (Nat.le_refl 0), b.shut _ (Nat.le_refl 0)] using this

/-- The type of an operation with two arguments of type `A` and a result of type `B`. -/
def arity (N : Int → Int) (B : Term) : Term := .pi (naturals N) (.pi (naturals N) B)

/-- The constants that the equations of the operation `known` use have their usual types in the theory. -/
structure Furnished (W : World) (us : List Nat) (N : Int → Int) (known : Int) : Prop where
  nat : ∃ l, Has W us (fun _ => none) [] (naturals N) (.sort l)
  zero : Has W us (fun _ => none) [] (zero' N) (naturals N)
  successor : Has W us (fun _ => none) [] (self (N 3)) (.pi (naturals N) (naturals N))
  boolean : known = 10 ∨ known = 11 → ∀ b, Has W us (fun _ => none) [] (boolean N b) (.const (N 20) [])
  add : known = 6 → Has W us (fun _ => none) [] (self (N 4)) (arity N (naturals N))
  multiply : known = 15 ∨ known = 17 → Has W us (fun _ => none) [] (self (N 6)) (arity N (naturals N))
  divide : known = 16 → Has W us (fun _ => none) [] (self (N 7)) (arity N (naturals N))
  predecessor : known = 5 → Has W us (fun _ => none) [] (self (N 45)) (.pi (naturals N) (naturals N))

theorem Has.typable {S G t T} (h : Has W us S G t T) : Typable W us S G t :=
  let ⟨x, A, a, _, j⟩ := h; ⟨x, A, a, j⟩

/-- Both sides of each equation have a type, in the context of the two variables. -/
theorem equations_typed (sw : Sealed W) {N : Int → Int} {f known t} (F : Furnished W us N known)
    (e : operationType N known = some t) (hf : Has W us (fun _ => none) [] f t) :
    ∃ S G, Standing W us S G ∧ ∀ p ∈ equations N f known, Typable W us S G p.1 ∧ Typable W us S G p.2 := by
  obtain ⟨l, x, B, a, b, j⟩ := F.nat
  cases b
  have s1 : Standing W us (Scope.push (fun _ => none) 0 (naturals N)) [x] := empty_standing.push sw (Nat.zero_le _) a j
  obtain ⟨x', B', a', b', j'⟩ := Has.widen sw (S := Scope.push (fun _ => none) 0 (naturals N)) (G := [x]) ⟨x, _, a, .sort l, j⟩
  cases b'
  have s2 : Standing W us (Scope.push (Scope.push (fun _ => none) 0 (naturals N)) 1 (naturals N)) [x', x] :=
    s1.push sw (Nat.zero_le _) a' j'
  refine ⟨_, _, s2, ?_⟩
  generalize hS : Scope.push (Scope.push (fun _ => none) 0 (naturals N)) 1 (naturals N) = S at s2 ⊢
  generalize [x', x] = G at s2 ⊢
  have l0 : Has W us S G (firstVariable N) (naturals N) := Has.free s2.1 (i := 1) (by subst hS; rfl)
  have r0 : Has W us S G (secondVariable N) (naturals N) := Has.free s2.1 (i := 0) (by subst hS; rfl)
  have z0 : Has W us S G (zero' N) (naturals N) := F.zero.widen sw
  have next : ∀ {v}, Has W us S G v (naturals N) → Has W us S G (successor N v) (naturals N) :=
    fun h => (F.successor.widen sw).app h
  have two : ∀ {g B u v}, Has W us (fun _ => none) [] g (arity N (.const B [])) → Has W us S G u (naturals N) →
      Has W us S G v (naturals N) → Has W us S G (binary' g u v) (.const B []) :=
    fun h p q => Has.app (Has.app (h.widen sw) p) q
  have pr : known = 5 → ∀ {v}, Has W us S G v (naturals N) → Has W us S G (.app (self (N 45)) v) (naturals N) :=
    fun q _ h => ((F.predecessor q).widen sw).app h
  have cases8 : known = 4 ∨ known = 5 ∨ known = 6 ∨ known = 17 ∨ known = 10 ∨ known = 11 ∨ known = 15 ∨ known = 16 := by
    simp only [operationType] at e
    split at e
    · omega
    · split at e
      · omega
      · cases e
  rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e
  · exact pair_of ⟨(two hf l0 z0).typable, l0.typable⟩ ⟨(two hf l0 (next r0)).typable, (next (two hf l0 r0)).typable⟩
  · exact four_of ⟨(two hf l0 z0).typable, l0.typable⟩ ⟨(pr rfl z0).typable, z0.typable⟩ ⟨(pr rfl (next r0)).typable, r0.typable⟩
      ⟨(two hf l0 (next r0)).typable, (pr rfl (two hf l0 r0)).typable⟩
  · exact pair_of ⟨(two hf l0 z0).typable, z0.typable⟩
      ⟨(two hf l0 (next r0)).typable, (two (F.add rfl) (two hf l0 r0) l0).typable⟩
  · exact pair_of ⟨(two hf l0 z0).typable, (next z0).typable⟩
      ⟨(two hf l0 (next r0)).typable, (two (F.multiply (.inr rfl)) (two hf l0 r0) l0).typable⟩
  · have b := fun b => (F.boolean (.inl rfl) b).widen sw (S := S) (G := G)
    exact four_of ⟨(two hf z0 z0).typable, (b true).typable⟩ ⟨(two hf z0 (next r0)).typable, (b _).typable⟩
      ⟨(two hf (next l0) z0).typable, (b false).typable⟩ ⟨(two hf (next l0) (next r0)).typable, (two hf l0 r0).typable⟩
  · have b := fun b => (F.boolean (.inr rfl) b).widen sw (S := S) (G := G)
    exact four_of ⟨(two hf z0 z0).typable, (b true).typable⟩ ⟨(two hf z0 (next r0)).typable, (b _).typable⟩
      ⟨(two hf (next l0) z0).typable, (b false).typable⟩ ⟨(two hf (next l0) (next r0)).typable, (two hf l0 r0).typable⟩
  · exact pair_of ⟨(two hf l0 z0).typable, l0.typable⟩
      ⟨(two hf l0 (next r0)).typable, (two hf (two (F.multiply (.inl rfl)) (next (next z0)) l0) r0).typable⟩
  · exact pair_of ⟨(two hf l0 z0).typable, l0.typable⟩
      ⟨(two hf l0 (next r0)).typable, (two (F.divide rfl) (two hf l0 r0) (next (next z0))).typable⟩

theorem Sees.const_inst {S : Scope} {k a e} (h : Sees S k (.const a []) e) (g) : e.inst g = e := by
  generalize q : Term.const a [] = t at h
  cases h <;> cases q
  simp [Expr.inst]

/-- The type of an operation has no universe parameters. -/
theorem operation_plain {N : Int → Int} {known t x} (e : operationType N known = some t) (h : Sees (fun _ => none) 0 t x) (g) :
    x.inst g = x := by
  have go : ∀ {B}, Sees (fun _ => none) 0 (arity N (.const B [])) x → x.inst g = x := fun h => by
    obtain ⟨a, b, rfl, p, q⟩ := h.of_pi
    obtain ⟨c, d, rfl, p', q'⟩ := q.of_pi
    simp [Expr.inst, p.const_inst, p'.const_inst, q'.const_inst]
  simp only [operationType] at e
  split at e
  · cases e; exact go h
  · split at e
    · cases e; exact go h
    · cases e

/-- All conditions of `checker_correct`, for one theory and one relation of reductions. -/
structure Trusted (W : World) (us : List Nat) (R : Setting) (nat : Nat) : Prop where
  sealedWorld : Sealed W
  lawful : Lawful W us
  injective : Injective W us
  unique : Unique W us
  conservative : Conservative W us
  meant : Meant W us R
  tidy : Tidy (typing sealedWorld injective unique conservative R meant) us
  maintains : Maintains W us R
  units : HasUnits W us R
  records : HasRecords W us R
  hidden : HasHidden W us R
  computes : Computes R
  singles : HasSingles W us R
  quotients : Quotients R
  numbering : Numbering W R nat
  calculates : Calculates W us R nat
  opened : Open (typing sealedWorld injective unique conservative R meant) (AllFields W)

/-- The equations of the operation `known` hold in the theory for the constant `c`, in the context of two variables. -/
def Satisfied (W : World) (us : List Nat) (N : Int → Int) (c known : Int) : Prop :=
  ∃ S G, Standing W us S G ∧ ∀ p ∈ equations N (self c) known, ∃ x y A,
    Sees S 0 p.1 x ∧ Sees S 0 p.2 y ∧ Judge W us G (same x y A)

/-- When the real function `certify_operation` ends, the state is correct, and the constant satisfies the equations. -/
theorem operation_sound {R : Setting} {nat : Nat} (A : Trusted W us R nat) {N : Int → Int} {m s} {c known : Int} {t : Term}
    (w : Naming R N s) (df : Defines R s) (en : s.array "nameKnown" c = known) (ht : Holds s (s.array "constantType" c) t)
    (hp : known = 5 → ∃ tp, Holds s (s.array "constantType" (N 45)) tp)
    (F : operationType N known ≠ none → Furnished W us N known)
    (hf : s.array "constantLevels" c = 0 → operationType N known = some t → Has W us (fun _ => none) [] (self c) t) :
    Runs Kernel.program m "certify_operation" [c] s fun _ z => Inv R z ∧
      (∀ B, operationType N known = some B → B = t) ∧ Satisfied W us N c known := by
  obtain ⟨tp, hp⟩ : ∃ tp, known = 5 → Holds s (s.array "constantType" (N 45)) tp := by
    by_cases q : known = 5
    · obtain ⟨tp, h⟩ := hp q; exact ⟨tp, fun _ => h⟩
    · exact ⟨.var 0, fun e => absurd e q⟩
  have both : s.array "constantLevels" c = 0 → operationType N known = some t →
      ∃ S G, Standing W us S G ∧ ∀ p ∈ equations N (self c) known, Typable W us S G p.1 ∧ Typable W us S G p.2 :=
    fun lv e => equations_typed A.sealedWorld (F (by simp [e])) e (hf lv e)
  refine certify_operation_step (T := typing A.sealedWorld A.injective A.unique A.conservative R A.meant)
    (fun n => (checker_correct A.sealedWorld A.lawful A.injective A.unique A.conservative R A.meant A.tidy A.maintains A.units
      A.records A.hidden A.computes A.singles A.quotients A.numbering A.calculates A.opened n).others.equal)
    w df en ht hp (fun lv e _ p m => ?_) (fun lv q e => ?_) fun v a lv e al => ⟨a.1.inv, e, ?_⟩
  · obtain ⟨S, G, st, h⟩ := both lv e
    exact ⟨S, G, st, h p m⟩
  · subst q
    obtain ⟨S, G, st, h⟩ := both lv e
    exact ⟨S, G, st, h _ (.head _)⟩
  · cases o : operationType N known with
    | none =>
      refine ⟨_, _, empty_standing, fun p m => ?_⟩
      simp only [operationType] at o
      split at o
      · cases o
      · split at o
        · cases o
        · rename_i a b
          simp only [not_or] at a b
          simp [equations, a, b] at m
    | some B =>
      obtain rfl := e B o
      obtain ⟨S, G, st, h⟩ := both (lv (by simp [o])) o
      refine ⟨S, G, st, fun p m => ?_⟩
      obtain ⟨⟨x, X, a, j⟩, ⟨y, Y, b, j'⟩⟩ := h p m
      exact ⟨x, y, X, a, b, (Alike.at A.sealedWorld A.conservative (al p m) S G st x y X a b j ⟨Y, j'⟩).1⟩

/-- `check_declaration` and then `release`, for each definition. `R` is the relation for the theory before the
definition, and `R'` is the relation for the theory with the definition. `enter` says that the state agrees with
the larger theory when the kernel starts `certify_operation`. -/
theorem definition_turn {R R' : Setting} {nat nat' : Nat} (A : Trusted W us R nat) {N : Int → Int} (pos : ∀ k, 0 ≤ N k)
    {n m s} {c : Int} {t v : Term} {x y : Expr} (c0 : 0 ≤ c) (A' : Trusted (W.define c.toNat us x y) us R' nat')
    (hr : Rested s) (en : s.array "declName" (s.scalar "currentDeclaration") = c)
    (ek : s.array "declarationKind" (s.scalar "currentDeclaration") = 2)
    (nm : Names s (s.array "constantLevels" c) us)
    (fresh : ∀ m : Nat, s.array "activeLevel" m ≠ s.scalar "currentDeclaration")
    (start : ∀ u, Begun us s u → Naming R N u ∧ Defines R u ∧ Holds u (u.array "constantType" c) t ∧
      Holds u (u.array "constantValue" c) v)
    (enter : ∀ u z, Begun us s u → Accepted W us 2 x y → Calmly R u z →
      Inv R' { z with scalar := set z.scalar "currentStage" 1 } ∧ Defines R' { z with scalar := set z.scalar "currentStage" 1 })
    (hp : ∀ u, Begun us s u → s.array "nameKnown" c = 5 → ∃ tp, Holds u (u.array "constantType" (N 45)) tp)
    (F : operationType N (s.array "nameKnown" c) ≠ none → Furnished (W.define c.toNat us x y) us N (s.array "nameKnown" c))
    (ct : Closes t) (cv : Closes v) (st : Sees (fun _ => none) 0 t x) (sv : Sees (fun _ => none) 0 v y) :
    Runs Kernel.program n "check_declaration" [] s fun _ u => Accepted W us 2 x y ∧
      (∀ B, operationType N (s.array "nameKnown" c) = some B → B = t) ∧
      Satisfied (W.define c.toNat us x y) us N c (s.array "nameKnown" c) ∧
      Runs Kernel.program m "release" [] u fun _ r => Rested r ∧ ∀ i t, Holds s i t → Holds r i t := by
  have hop : ∀ m u z, Begun us s u → Accepted W us 2 x y → Calmly R u z →
      Runs Kernel.program m "certify_operation" [c] { z with scalar := set z.scalar "currentStage" 1 } fun _ z => Inv R' z ∧
        (∀ B, operationType N (s.array "nameKnown" c) = some B → B = t) ∧
        Satisfied (W.define c.toNat us x y) us N c (s.array "nameKnown" c) := by
    intro m u z bg ac w
    obtain ⟨wn, _, ht, _⟩ := start u bg
    obtain ⟨i, df⟩ := enter u z bg ac w
    have wz := wn.calm w
    have arr : ∀ a, a ≠ "activeLevel" → a ∈ fixedNames → z.array a = s.array a := fun a p q => (w.1.arrays a q).trans (bg.arrays a p)
    obtain ⟨_, _, g⟩ := stores_grow (t := { z with scalar := set z.scalar "currentStage" 1 }) w.1.inv.core w.1.inv.tables
      (fun _ _ => rfl) (fun x q => set_other _ (by revert x; decide)) fun h => ⟨i.numerals, ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
    have gz := w.1.grow.trans g
    refine operation_sound A' ⟨i, wz.names, ?_⟩ df ?_ ?_ (fun q => ?_) F fun lv e => ?_
    · have := g.level _ _ wz.one
      rwa [show ({ z with scalar := set z.scalar "currentStage" 1 } : State).scalar "oneLevel" = z.scalar "oneLevel" from
        set_other _ (show "oneLevel" ≠ "currentStage" by decide)]
    · exact congrFun (arr "nameKnown" (by decide) (by decide)) c
    · show Holds _ (z.array "constantType" c) t
      rw [w.1.arrays _ (by decide)]
      exact gz.holds ht
    · obtain ⟨tp, h⟩ := hp u bg q
      refine ⟨tp, ?_⟩
      show Holds _ (z.array "constantType" (N 45)) tp
      rw [w.1.arrays _ (by decide)]
      exact gz.holds h
    · have lv : s.array "constantLevels" c = 0 := (congrFun (arr "constantLevels" (by decide) (by decide)) c).symm.trans lv
      obtain rfl := nm.none lv
      have j := (defined (W := W) (c := c.toNat) (T := x) (V := y) (G := []) (ms := []) (ls := []) .nil rfl (by simp)).1
      rw [operation_plain e st] at j
      refine ⟨_, _, ?_, st, j⟩
      have := Sees.const (S := fun _ => none) (k := 0) c.toNat []
      rwa [Int.toNat_of_nonneg c0] at this
  intro r u run
  obtain ⟨a, b, _⟩ := declaration_sound A.sealedWorld A.lawful A.injective A.unique A.conservative R A.meant A.tidy A.maintains A.units
    A.records A.hidden A.computes A.singles A.quotients A.numbering A.calculates A.opened pos en ek (.inl rfl) nm fresh start ct cv st sv
    (fun _ => hop) r u run
  obtain ⟨i, e, f⟩ := b.operation rfl
  exact ⟨a, e, f, turn_sound hr r u run i.core.levels⟩

end Lanoda.Shell
