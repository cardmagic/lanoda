import Lanoda.Shell.Collected
import Lanoda.Shell.Contracts
/-! The rules of an accepted group in the tables of the kernel. Each entry that the kernel can use later is a rule of the new theory. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W V : World} {us vs : List Nat} {s : State}

/-- The new rules do not compute a constant that the theory did not compute, when it is not a new recursor. -/
theorem Eliminators.quiet {cs : List Case} (el : Eliminators V cs) {F : Nat} (i : Inert V F) (ne : ∀ x ∈ cs, x.recursor ≠ F) : Inert (V.computes (cs.map Case.rule)) F := by
  intro r hr
  rcases computes_only hr with h | m
  · exact i r h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    exact ⟨_, (el.good x hx).grounded.head, ne x hx⟩

/-- Each rule that the kernel can find for a recursor of the group is a rule of the theory. -/
theorem group_backed {c start types number name type maker form recursor params shape} (gt : GroupTheory V s c us types number name type maker form)
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) (alike : ∀ i, i < types → params i = params 0)
    (total : ∀ j, j < types → number j ≤ 65535) {case : Nat → Nat → Case}
    (all : ∀ j i, j < types → i < number j → CaseOf V us (params 0) s types number recursor maker name j i (case j i))
    (rows : ∀ i0, i0 < types → ∃ j, j < types ∧ s.array "recursorRuleCount" (recursor i0) = number j ∧ ∀ i, i < number j → (case j i).recursor = recursor i0)
    (el : Eliminators V ((List.range types).flatMap fun j => (List.range (number j)).map (case j))) {i0 : Nat} {k : Int} (hi0 : i0 < types)
    (k7 : s.array "constantKind" k = 7) (lt : s.array "constructorIndex" k < s.array "recursorRuleCount" (recursor i0))
    (hk : s.array "ruleConstructor" (rulePlace s (recursor i0) k) = k) :
    Backed (V.computes (((List.range types).flatMap fun j => (List.range (number j)).map (case j)).map Case.rule)) s (recursor i0) k := by
  obtain ⟨j, hj, count, own⟩ := rows i0 hi0
  have lo := rv.place k k7
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le lo
  have li : i < number j := by omega
  have x := all j i hj li
  have m : case j i ∈ (List.range types).flatMap fun j => (List.range (number j)).map (case j) :=
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 li, rfl⟩⟩
  have rc := own i li
  have sm := rv.low i0 hi0
  have tj := total j hj
  have pl : rulePlace s (recursor i0) k = s.array "recursorRuleStart" (recursor i0) + i := by
    unfold rulePlace
    rw [hi, wrap_small (by omega) (by omega)]
  obtain ⟨_, _, _, _, _, _, _, val, hv, _, sv, _, _⟩ := x.rule
  have mk := x.row.maker
  have sz := x.sized
  rw [rc] at hv mk sz
  have ek : k = (case j i).maker := by rw [← hk, pl]; exact mk
  obtain ⟨t, en, _⟩ := rk.entries i0 hi0
  have par := x.params
  obtain ⟨val', _, hv', cv, _⟩ := rv.value i0 i hi0 (by omega)
  obtain rfl := hv.unique hv'
  have gr := x.grounded
  rw [rc] at gr
  have qu : Inert (V.computes (((List.range types).flatMap fun j => (List.range (number j)).map (case j)).map Case.rule)) (case j i).family :=
    el.quiet x.grounded.inert fun y my => (el.apart y my _ m).2
  refine ⟨recursor i0, (case j i).maker, (case j i).family, (case j i).parameters, (case j i).rule.params, (case j i).levels, (case j i).shared, (case j i).indices,
    (case j i).fields, (case j i).places, (case j i).rule.left, (case j i).rule.right, (case j i).rule.type, val, rfl, ek,
    ⟨by rw [pl]; exact sz.fields, sz.few, by rw [par, ← alike i0 hi0]; exact en.names, by rw [par, ← alike i0 hi0]; exact en.nodup, by rw [pl]; exact hv, cv⟩, sv,
    sz.shared, sz.indices, by rw [x.levels]; exact gt.nodup, computes_rule (List.mem_map.2 ⟨_, m, rfl⟩), ?_, gr.larger smaller_computes qu⟩
  rw [x.family, smaller_computes.constants (gt.families j hj)]
  exact fun e => by cases e
end Lanoda.Shell
