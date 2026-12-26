import Lanoda.Shell.Fresh
/-! `check_family_type` for the first family of a group. -/
namespace Lanoda.Shell
open Kernel

/-- What the kernel knows after `check_family_type 0`. The state `v` differs from the last state only in `familyLevel`. -/
structure Familiar {R : Setting} (T : Typing R) (z : State) (base : Int) (p : Nat) (c : Int) (t : Term) (v : State) (Ps : List Term)
    (k : Int) : Prop where
  universes : z.array "constantLevels" c = z.scalar "familyUniverses"
  parameters : z.array "inductiveParameters" c = p
  count : Ps.length = p
  closed : ∀ D ∈ Ps, Term.bound D = 0
  opened : Opened R base z 0 Ps v
  paid : cost v + 2 ^ 31 ≤ cost z
  typed : ∃ l, T.typed 1 t (.sort l)
  shape : ∃ P Is m l, Opens 0 t Ps P ∧ Unrolls R p P Is m ∧ R m (.sort l) ∧ z.array "inductiveIndices" c = Is.length ∧ Den v k l

theorem grow_rich (s : State) : Grow s (rich s) := by
  refine ⟨fun _ _ d => den_of_arrays (s := s) (t := rich s) rfl d, by simp [rich], by simp [rich], fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ => ?_⟩
  exact Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [rich, m]) ‹_›

theorem Defines.rich {R : Setting} {s} (d : Defines R s) : Defines R (rich s) := by
  intro c v k
  obtain ⟨us, x, y, z⟩ := d c (by simpa [Visible, Shell.rich] using v) k
  exact ⟨us, x, y.grow (grow_rich s) rfl rfl, z⟩

theorem check_family_first {R : Setting} {T : Typing R} {ok} (K : Limits R ok) {n s c t} {p : Nat} {Q : Int → State → Prop}
    (hs : ∀ m, SortSpec T m) (hf : ∀ m, TotalSpec R "reduce_full" [] m) (w : Inv R s) (df : Defines R s)
    (gn : s.array "groupNames" 0 = c) (hd : Holds s (s.array "constantType" c) t) (cl : Closes t) (rd : T.ready 1 t)
    (lt : ∀ l, T.typed 1 t (.sort l) → ok 0 t)
    (pc : s.scalar "parameterCount" = p) (pb : s.scalar "parameterBase" = s.scalar "stackTop")
    (room : cost s + 2 ^ 32 ≤ 2 ^ 61)
    (h : ∀ v Ps k, Familiar T (rich s) (s.scalar "stackTop") p c t v Ps k →
      Q 0 { v with scalar := set v.scalar "familyLevel" k }) :
    Runs program n "check_family_type" [0] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_check_family_type) rfl rfl ?_
    have n4 := w.numbers.stack
    have rc := rich_cost s
    simp [f_check_family_type, binary, truth, gn]
    intros
    rename_i e1 e2
    refine hs n w df hd cl rd fun u l wu tu dl ty => ?_
    have lt := lt l ty
    have wz := (rich_went (base := s.scalar "stackTop") w).trans wu (Int.le_refl _)
    have dz : Defines R (rich s) := df.rich
    have uc := wu.cost
    have ht := wu.grow.holds hd
    have loop := family_parameter_loop (R := R) (n := n) (z := rich s) (s := u) (base := s.scalar "stackTop") (t := t) (p := p)
      (f := set (set (set (set (set (set (fun x => 0) "position" 0) "name" c) "type" (s.array "constantType" c)) "base"
          (s.scalar "stackTop")) "index" 0) "index" 0) (by omega) (by omega) (by simpa [rich] using pc) (by simpa [rich] using pb)
      ⟨by simp, by simp, ⟨wz, ⟨by simp, by simp; omega⟩, by simp [tu]⟩, by simp, by simp, by simpa using ht,
        by have := K.top lt; omega, by have : t.bound = 0 := cl; omega, by simp, by
          rw [show locals 0 [] = [] from rfl, fill_closed _ (by have : t.bound = 0 := cl; omega)]; exact .nil⟩
    simp only [familyLoop, f_check_family_type] at loop
    refine loop.mono fun r g v ⟨e, gn1, Ps, b, len, a⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    simp only [set_same, set_other _ (show "name" ≠ "index" by decide), set_other _ (show "name" ≠ "base" by decide),
      set_other _ (show "name" ≠ "type" by decide)] at gn1
    have few := a.few
    have pd := a.paid
    have vb : v.scalar "parameterBase" = s.scalar "stackTop" := by
      rw [a.opened.went.scalars _ (by decide)]; simpa [rich] using pb
    have vc : v.scalar "parameterCount" = Ps.length := by
      rw [a.opened.went.scalars _ (by decide), len]; simpa [rich] using pc
    rw [vb, vc]
    refine open_term a.opened (by omega) (by omega) a.body fun x ox gx cx hx => ?_
    have cb : Closes (b.fill (locals 0 Ps) 0) := Nat.le_zero.1
      (fill_bound locals_bound b 0 (by rw [locals_length]; have := a.bound; omega))
    have loop2 := family_index_loop K (n := n) (z := rich s) (s := x) (base := s.scalar "stackTop") (Ps := Ps)
      (t := b.fill (locals 0 Ps) 0) (f := set (set (set g "type" (x.scalar "result")) "base" (x.scalar "stackTop")) "index" 0)
      hf (by omega) (by omega) dz (by simpa [rich] using pb)
      ⟨by simp, by simpa using ox, by simp, by simpa using few, by simpa using hx, cb, by simpa using K.opens a.opens lt, .nil⟩
    simp only [indexLoop, f_check_family_type] at loop2
    refine loop2.mono fun r g' y ⟨e, keep, Is, m, i⟩ => ⟨fun _ => ?_, fun q => absurd e q⟩
    have k1 : g' "name" = c := by rw [keep _ (by simp)]; simp [gn1]
    have k2 : g' "base" = x.scalar "stackTop" := by rw [keep _ (by simp)]; simp
    have k3 : g' "position" = 0 := by rw [keep _ (by simp)]; simp [a.first]
    rw [k1, k2, k3, i.index]
    intro _ _ ei
    have few2 := i.few
    have pd2 := i.paid
    simp only [List.length_append] at few2
    have ny := i.opened.went.inv.numbers
    have q2 := soft_near i.opened.went.inv.core i.opened.went.inv.tables (near_top y (x.scalar "stackTop"))
    have ec : cost { y with scalar := set y.scalar "stackTop" (x.scalar "stackTop") } = cost y := by simp [cost]
    have xt := ox.top
    have oy : Opened R (s.scalar "stackTop") (rich s) 0 Ps { y with scalar := set y.scalar "stackTop" (x.scalar "stackTop") } := by
      refine ⟨i.opened.went.paid q2 ⟨by simpa using ny.fuel, by simpa using ny.epoch, by rw [ec]; exact ny.cost,
        by simpa using ox.went.inv.numbers.stack⟩ (fun _ _ => rfl) (by rw [ec]; exact i.opened.went.cost),
        ⟨fun j hj => ?_, ox.context.range⟩, by simpa using xt⟩
      have := q2.grow.holds (i.opened.context.entry j (by simp; omega))
      rwa [List.getElem_append_left hj] at this
    refine hf n oy.went.inv (dz.went oy.went) (q2.grow.holds i.body) i.closed (K.able i.limited) fun o r wo to ho ro co => ?_
    intro _ _ tag
    obtain ⟨l', rfl, dl'⟩ := ho.sort_of tag
    have oc := wo.cost
    refine ⟨fun _ _ _ => h o Ps _ ⟨by simpa [rich] using ‹s.array "constantLevels" c = _›, by simpa [rich, pc] using e2, len, a.closed,
      oy.later wo (Int.le_refl _) to, by omega, ⟨l, ty⟩, _, Is, m, l', a.opens, len ▸ i.unrolls, ro, ?_, dl'⟩, fun q => absurd rfl q⟩
    rw [ei, i.opened.went.arrays _ (by decide)]

end Lanoda.Shell
