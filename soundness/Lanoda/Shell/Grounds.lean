import Lanoda.Shell.Contexts
/-! The rule that the kernel builds is a correct rule, and the facts for the reduction of the recursor are true. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us : List Nat} {R : Setting}

/-- The rule that the kernel builds is a correct rule: the two sides are closed terms with the same type. -/
theorem rule_evenly (sep : Separate W us) (pre : Present W us) {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us} {cons : Conservative W us} {me : Meant W us R}
    (lw : Lawful W us) {z z' : State} (cz : Current z' = Current z) (iz : z'.array "inductiveIndices" = z.array "inductiveIndices") {types pc : Nat} {c : Nat → Nat} {y f r : Nat → Expr} (hh : Household W us (Current z) types pc c y)
    {Hs Ts T0 Rest Fs Fs' cs ls P P0 l' S G Hy m0 m0' x0 x0' w0 p ws p' ws' vs M Mo fam hd g} {k : Nat} {ks : List Level} (ht : Hs.length = types) (split : Ts = T0 ++ Rest)
    (laid : Laid W us Ts.reverse S G)
    (motives : ∀ (k : Nat) h, Hs[k]? = some h → ∃ (n : Nat) (M : Term), z.array "inductiveIndices" h.1 = (n : Int) ∧ T0[P0 + k]? = some M ∧ h.2.top ≤ T0.length ∧
      Resumes W us l' S G n h.2 (.free (P0 + k) M) (applied (.const (z.array "recursorName" k) ls) (locals 0 Ts)) (y k) (f k) (r k))
    (v0 : Sees S 0 m0 x0) (v' : Sees S 0 m0' x0') (low : m0'.top ≤ T0.length) (a : Alikened x0 w0) (a' : Alikened x0' w0) (kw : ∃ B, Judge W us G (typed w0 B))
    (bi : Binders Ts.length m0 Fs (applied p ws)) (bi' : Binders T0.length m0' Fs' (applied p' ws')) (len : Fs'.length = Fs.length)
    (prem : Premises (typing sw inj uniq cons R me) z' Hs P0 T0 Fs' Fs'.length Hy) (calls : Calls (typing sw inj uniq cons R me) z Hs ls Ts Fs Fs.length cs)
    (place : Ts[P]? = some M) (shape : M = minorType T0.length Fs' Hy ws' vs (.free (P0 + fam) Mo) k ks)
    (qh : Hs[fam]? = some hd) (qM : T0[P0 + fam]? = some Mo) (count : z.array "inductiveIndices" hd.1 = ws.length) (count' : z.array "inductiveIndices" hd.1 = ws'.length)
    (vg : Sees S 0 (made k ks vs vs.length) g) (lg : (made k ks vs vs.length).top ≤ T0.length) (kg : Judge W us G (typed g x0))
    (head : ∀ {As S1 G1 hx B}, Lays W us S G Ts.length Fs As S1 G1 → Sees S1 0 p hx → Judge W us G1 (typed hx B) →
      ∃ A, Judge W us G1 (same hx ((y fam).lift Fs.length 0) A)) :
    ∃ x v t, Sees (fun _ => none) 0 (ruleHead Ts Fs ws vs (z.array "recursorName" fam) k ls ks) x ∧ Sees (fun _ => none) 0 (ruleValue Ts Fs cs P M) v ∧
      Evenly W ⟨us, x, v, t⟩ ∧ ∀ {q cn : Nat} {Ps Xs : List Term}, z.array "recursorName" fam = q → vs = locals 0 Ps → hd.2 = applied (.const cn ks) (locals 0 Ps) →
        Ts.reverse = Xs ++ Ps.reverse → Inert W cn → (∀ D b, applied p ws ≠ .pi D b) →
        (∃ Y U, Judge W us [] (typed (.const q ls) (pis G.reverse U)) ∧ Tracks ws.length (y fam) (f fam) Y U) →
        (∀ Cs x, Sees S 0 m0 (pis Cs x) → (∀ A B, x ≠ .pi A B) → ∃ (Ps' Cs' ws' : List Expr), Ps'.length = Ps.length ∧ Cs'.length = Cs.length ∧
          Judge W us [] (typed (.const k ks) (pis (Ps' ++ Cs') (apps (.const cn ks) ((slots (Ps.length + Cs.length)).take Ps.length ++ ws'))))) →
        ∃ As Is Cs es, Grounded W us q k cn Ps.length ls ks As Is Cs es x ∧ As.length = Ts.length ∧ Is.length = ws.length ∧ Cs.length = Fs.length ∧
          Recurses (fun q n => ∃ k, k < types ∧ z.array "recursorName" k = q ∧ Indexed z Hs k n) ls As.length Cs.length (As ++ Cs) v ∧
          ∃ S1 B, Laid W us (Ts ++ Fs).reverse S1 (As ++ Cs).reverse ∧ SeesAll S1 ws.reverse es ∧ Judge W us [] (typed x (pis (As ++ Cs) B)) ∧
            Judge W us (As ++ Cs).reverse (typed B (.sort l')) := by
  have ln : Ts.reverse.length = Ts.length := by simp
  have st := laid.standing sw
  have no : ∀ n, Ts.length ≤ n → S n = none := by rw [← ln]; exact laid.none
  have found : ∃ i, S P = some (i, M) := by
    obtain ⟨S', G', x, f', v'⟩ := seen_free (W := W) (us := us) (Rs := Ts.reverse) ⟨S, G, laid⟩ (i := P) (D := M) (by rw [List.reverse_reverse]; exact place)
    obtain ⟨rfl, rfl⟩ := laid.unique f'
    cases v' with
    | free q => exact ⟨_, q⟩
  obtain ⟨n, M1, _, qM1, _, rs⟩ := motives fam hd qh
  obtain rfl := Option.some.inj (qM.symm.trans qM1)
  obtain ⟨As, S1, G1, es, u, bd, ves, vu, k1, k2, ⟨xm, vm, em⟩, top, mi, calls1, eu, recalls⟩ :=
    rule_even sep pre lw cz iz hh ht split st no motives v0 v' low a a' kw bi bi' len prem calls found shape qh qM count count' vg lg kg head
  have full := Lays.laid laid (by rw [ln]; exact bd)
  rw [← List.reverse_append] at full
  obtain ⟨_, _, _, _, vy, _, vf, _, _, vr, _⟩ := rs
  have major := (bd.spread_sees vg (vg.top st.1 no)).1
  have s1 := Sees.app (ves.apply (bd.keeps vr (vr.top st.1 no))) major
  have s2 := Sees.app (ves.apply (bd.keeps vf (vf.top st.1 no))) major
  rw [List.reverse_reverse, ← apps_snoc] at s1 s2
  obtain ⟨_, kt⟩ := k1.regular sw lw (full.standing sw).2.1
  obtain ⟨x, v, t, e1, e2, _, ev⟩ := evenly_of (Ts := Ts ++ Fs) ⟨S1, G1, _, _, _, full, s2, kt, s1, k1⟩ ⟨S1, G1, _, _, _, full, s2, kt, vu, k2⟩
  refine ⟨x, v, t, e1, e2, ev, fun {q cn Ps Xs} hq hv hy hT inert notpi closed general => ?_⟩
  obtain ⟨Y, U, kq, tr⟩ := closed
  obtain ⟨Is, E, li, rfl⟩ := tr.chain
  subst hv
  have laid' := laid
  rw [hT] at laid'
  have few : Ps.length ≤ G.length := by rw [laid.length, hT]; simp
  rw [hy] at vy
  have eY := vy.unique (laid'.first sw cn ks)
  have made0 : made k ks (locals 0 Ps) (locals 0 Ps).length = applied (.const k ks) (locals 0 Ps) := by simp [made]
  rw [made0] at vg
  obtain rfl := vg.unique (laid'.first sw k ks)
  have laid0 : Laid W us ([] ++ Ts.reverse) S G := laid
  have eR := laid0.first sw q ls
  rw [hq] at vr
  have eR := vr.unique eR
  rw [← ln, ← laid.length, List.take_of_length_le (by rw [slots_length]; exact Nat.le_refl _)] at eR
  have ctx := bd.context
  have lA := bd.length
  subst ctx
  have nox : ∀ A B, xm ≠ .pi A B := by
    rintro A B rfl
    generalize applied p ws = m at vm notpi
    cases vm
    exact notpi _ _ rfl
  rw [em] at kg
  rw [eY, ← li] at kq
  rw [eR, ← lA] at k1
  obtain ⟨As', bd'⟩ := full.lays
  have c' := bd'.context
  rw [List.append_nil] at c'
  have s3 := bd'.functions s1
  rw [List.reverse_reverse] at s3
  have shape := Sees.unique (by simpa [ruleHead, applied] using e1) s3
  have rA : As' = G.reverse ++ As := by
    have := congrArg List.reverse c'
    simpa using this.symm
  rw [rA, eR, ← lA] at shape
  refine ⟨_, Is, As, es, grounded_of sw lw inj uniq laid full few inert kq kg k1 (by rw [← ves.length, List.length_reverse, li])
    (general As xm (em ▸ v0) nox) shape, by rw [List.length_reverse, laid.length, ln], li, lA, ?_, S1, _, by simpa using full, ves, ?_, by simpa using top⟩
  rotate_left
  · have k3 := full.functions k1
    rw [shape]
    simpa [lA] using k3
  have s4 := bd'.functions vu
  have value := Sees.unique (by simpa [ruleValue] using e2) s4
  refine ⟨mi, calls1, by rw [value, rA, eu, lA], fun e m => ?_⟩
  obtain ⟨k', n', i', Bs, ds, lk, ⟨h', qh', ix⟩, lt, ld, shape'⟩ := recalls e m
  obtain ⟨n1, M2, ic, _, _, rs'⟩ := motives k' h' qh'
  obtain ⟨_, _, _, _, _, _, _, _, _, vr', _⟩ := rs'
  obtain ⟨q', _, eq', _, _, _⟩ := Sees.of_applied vr'
  rw [eq'] at vr'
  have eR' := vr'.unique (laid0.first sw q' ls)
  rw [← ln, ← laid.length, List.take_of_length_le (by rw [slots_length]; exact Nat.le_refl _)] at eR'
  exact ⟨q', n', i', Bs, ds, ⟨k', lk, eq', h', qh', ix⟩, by rw [lA]; exact lt, ld, by rw [shape']; simp only [eR', lA, List.length_reverse]⟩
end Lanoda.Shell
