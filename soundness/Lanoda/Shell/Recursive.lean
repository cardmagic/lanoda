import Lanoda.Shell.Register
/-! `open_recursive_field` together with `match_family` and `register_group`. -/
namespace Lanoda.Shell
open Kernel
variable {R : Setting} {T : Typing R} {ok : Nat → Term → Prop}

/-- The state after steps that can add families to the table. The stack holds a variable for each type in `Ts`. -/
structure Reached (R : Setting) (base : Int) (z : State) (Ts : List Term) (x : State) : Prop where
  inv : Inv R x
  grow : Grow z x
  low : ∀ j < base, x.array "stack" j = z.array "stack" j
  arrays : ∀ a ∈ fixedNames, a ≠ "familyHead" → a ≠ "familyName" → x.array a = z.array a
  scalars : ∀ a ∈ fixedCounts, a ≠ "familyCount" → x.scalar a = z.scalar a
  cost : cost x ≤ cost z
  context : Context x base 0 Ts
  top : x.scalar "stackTop" = base + Ts.length

theorem Opened.reached {base z Ts u} (o : Opened R base z 0 Ts u) : Reached R base z Ts u :=
  ⟨o.went.inv, o.went.grow, o.went.low, fun a m _ _ => o.went.arrays a m, fun a m _ => o.went.scalars a m, o.went.cost, o.context, o.top⟩

theorem Reached.widened {base z Ts u x} (o : Reached R base z Ts u) (w : Widened R (u.scalar "stackTop") u x) : Reached R base z Ts x := by
  have t := o.top
  exact ⟨w.inv, o.grow.trans w.grow, fun j q => (w.low j (by omega)).trans (o.low j q),
    fun a m p q => (w.arrays a m p q).trans (o.arrays a m p q), fun a m p => (w.scalars a m p).trans (o.scalars a m p),
    Int.le_trans w.cost o.cost, ⟨fun i h => by rw [w.low _ (by omega)]; exact w.grow.holds (o.context.entry i h), o.context.range⟩,
    w.top.trans t⟩

/-- The next steps start from the new table. One unit of fuel pays for their walks. -/
theorem Reached.again {base z Ts x} (o : Reached R base z Ts x) : Opened R base (rich x) 0 Ts x :=
  ⟨rich_went o.inv, o.context, o.top⟩

/-- The families that a nested type can add. Each one belongs to an earlier declaration, and no free variable of its head is a field. -/
structure Nested (z : State) (Hs' : List (Int × Term)) (c : Int) (ls : List Level) (us : List Term) : Prop where
  earlier : z.array "constantJob" c < z.scalar "currentDeclaration"
  low : ((applied (.const c ls) us).top : Int) ≤ z.scalar "parameterCount"
  added : Hs' = (members z (z.array "constantJob" c)).map fun m => (m, applied (.const m ls) us)

/-- `G` has the families that the type `m` adds to the table. When it is not empty, `m` is one of these families, applied to indices. -/
def Widens (z : State) (m : Term) (G : List (Int × Term)) : Prop := G = [] ∨ ∃ c ls us ws p, Instance z m c ls us ws p ∧ Nested z G c ls us

/-- The conditions for the types that `match_family` reads. -/
structure Sound (T : Typing R) (z : State) (m : Term) (Hs : List (Int × Term)) : Prop where
  narrow : ∀ c ls vs, applied (.const c ls) vs = m → z.array "constantKind" c = 6 →
      0 ≤ z.array "inductiveIndices" c ∧ z.array "inductiveIndices" c ≤ 65535 ∧ z.array "inductiveParameters" c ≤ 65535 ∧
        c ∈ members z (z.array "constantJob" c)
  pair : ∀ c ls us ws p, Instance z m c ls us ws p → ∀ h, (c, h) ∈ Hs → T.both p h

/-- The type `m` belongs to the family `k` of the table. -/
def Belongs (T : Typing R) (z : State) (m : Term) (Hs : List (Int × Term)) (k : Nat) : Prop :=
  ∃ c ls us ws p h, Instance z m c ls us ws p ∧ Hs[k]? = some h ∧ (p = h.2 ∨ (h.1 = c ∧ T.same p h.2))

/-- `match_family` with the real `register_group`. -/
theorem match_family_full {n base z Ts s i m Hs} {Q : Int → State → Prop} (he : ∀ m, EqualSpec T m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (hh : Heads z Hs) (paid : cost s + 2 ^ 17 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (hm : Holds s i m) (cm : Closes m) (so : Sound T z m Hs) (no : ∀ v, Q 1 v)
    (yes : ∀ x G k, Reached R base z Ts x → cost x ≤ cost s + 2 ^ 17 → Grow s x → Heads x (Hs ++ G) → Widens z m G →
      Belongs T z m (Hs ++ G) k → x.scalar "matchedFamily" = k → Q 0 x) :
    Runs program n "match_family" [i] s Q := by
  have same : ∀ {x}, Opened R base z 0 Ts x → Heads x Hs := fun a => hh.went a.went
  refine match_family_step he o dz hh (by omega) zn hm cm (fun c ls vs a b => have q := so.narrow c ls vs a b; ⟨q.1, q.2.1⟩)
    so.pair (fun _ _ _ => no _)
    (fun x c ls us ws p i h ox cx gx ins eh eq mt => ?_) fun k' x c ls us ws p jp ox cx gx ins hp early low => ?_
  · exact yes _ [] i ox.reached cx gx (by simpa using same ox) (.inl rfl) ⟨c, ls, us, ws, p, h, ins, by simpa using eh, eq⟩ mt
  · obtain ⟨_, _, n3, n4⟩ := so.narrow c ls (ws ++ us) (by rw [applied_append, ins.head, ins.whole]) ins.kind
    have e1 : x.array "constantJob" = z.array "constantJob" := ox.went.arrays _ (by decide)
    have em : ∀ i, members x i = members z i := fun i => by
      simp only [members, ox.went.arrays "declarationTypes" (by decide), ox.went.arrays "declarationStart" (by decide),
        ox.went.arrays "constructorList" (by decide)]
    have cp : Closes p := by have := cm; rw [← ins.whole] at this; exact (closes_applied.1 this).1
    have hp' := hp
    rw [← ins.head] at hp' cp
    refine register_group_step ox.went.inv (same ox) hp' cp (by have := ins.parameters; omega)
      (by rw [ox.went.arrays _ (by decide), ins.parameters]) (by rw [em, e1]; exact n4) fun y i wd hy mt si => ?_
    rw [em, e1] at hy si
    exact yes _ _ i (ox.reached.widened wd) (by have := wd.cost; omega) (gx.trans wd.grow) hy
      (.inr ⟨c, ls, us, ws, p, ins, early, by rw [ins.head]; exact low, rfl⟩) ⟨c, ls, us, ws, p, _, ins, si, .inl ins.head.symm⟩ mt

/-- `open_recursive_field` with the real `match_family` and `register_group`. -/
theorem open_recursive_field_full (K : Limits R ok) {n base z Ts s i t Hs} {Q : Int → State → Prop}
    (hf : ∀ m, TotalSpec R "reduce_full" [] m) (he : ∀ m, EqualSpec T m)
    (o : Opened R base z 0 Ts s) (dz : Defines R z) (hh : Heads z Hs) (pb : z.scalar "parameterBase" = base) (paid : cost s + 2 ^ 31 ≤ cost z)
    (zn : cost z ≤ 2 ^ 61) (few : Ts.length ≤ 65535) (hd : Holds s i t) (cl : Closes t) (lt : ok Ts.length t)
    (so : ∀ Is m, Positive R (Current z) Ts.length t Is m → Sound T z m Hs)
    (no : ∀ v, Absent R (Current z) Ts.length t → Opened R base z 0 Ts v → cost v ≤ cost s + 2 ^ 18 → Q 1 v)
    (yes : ∀ x Is m G k, Reached R base z (Ts ++ Is) x → cost x ≤ cost s + 2 ^ 19 → (Ts ++ Is).length ≤ 65535 →
      Heads x (Hs ++ G) → Widens z m G → Positive R (Current z) Ts.length t Is m → Belongs T z m (Hs ++ G) k →
      x.scalar "matchedFamily" = k → Holds x (x.scalar "result") m → Closes m → ok (Ts ++ Is).length m → Q 0 x) :
    Runs program n "open_recursive_field" [i] s Q := by
  refine open_recursive_field_step K hf o dz pb paid zn few hd cl lt (fun v a b _ c => no v a b c) fun k v Is m j ov _ cv fw po cm lm hm => ?_
  refine match_family_full he ov dz hh (by omega) zn hm cm (so Is m po) (fun _ q => absurd q (by decide)) fun x G k rx cx gx hx jo be mt _ => ?_
  have cr := (Calmly.refl rx.inv).result j
  exact yes _ Is m G k (rx.widened (.of cr)) (by rw [show cost { x with scalar := set x.scalar "result" j } = cost x by simp [cost]]; omega) fw
    (hx.calm cr) jo po be (by simpa using mt) (by simpa using cr.1.grow.holds (gx.holds hm)) cm lm
end Lanoda.Shell
