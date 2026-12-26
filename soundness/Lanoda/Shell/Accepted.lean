import Lanoda.Shell.Ruling
/-! The whole call of `check_declaration` for a group. All conditions of `RecursorsReady` hold, so the types and the rules of the recursors agree with
the types and the rules that the kernel builds. -/
namespace Lanoda.Shell
open Kernel Lanoda.Full Lanoda.Full.Form
variable {W : World} {us vs : List Nat} {s : State}

/-- `pin_inductive` does nothing for a family without a known name. -/
theorem pin_unknown {n s} {f : Int} {P : State → Prop} (h : s.array "nameKnown" f = 0) (k : P s) : Runs program n "pin_inductive" [f] s fun _ y => P y := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_pin_inductive) rfl rfl ?_
    simp [f_pin_inductive, binary, truth, h]
    exact fun _ _ => k

/-- What the kernel proved when it accepted a group. The theory `V` has the families, the constructors, and the recursors with their types. -/
def GroupAccepted (V : World) (us vs : List Nat) (s u : State) (start : Int) (types : Nat) (number : Nat → Nat) : Prop :=
  ∃ (sw : Sealed V) (inj : Injective V vs) (uniq : Unique V vs) (cons : Conservative V vs), let T := typing sw inj uniq cons (plainSetting V vs) (plain_meant V vs)
    ∃ p y x v q r Ps l0 Hs d, ∃ large : Int, ∃ e, 0 < types ∧ Begun us s u ∧ Prepared u start types p ∧
      GroupRead T T (fun Rs => ∃ S G, Laid V vs Rs S G) (Shared V vs) p y x (u.scalar "stackTop") Ps l0 us types number ∧
      GroupChecked T x v q (u.scalar "stackTop") Ps l0 (headsOf (p.array "groupNames") (us.map .param) Ps types) Hs d start types ∧
      Opened (plainSetting V vs) (u.scalar "stackTop") (rich q) 0 Ps r ∧ (large = 0 ∨ large = 1 ∧ Large T q Ps.length l0 Hs) ∧
      RecursorsMade T T r (u.scalar "stackTop") Ps Hs l0 large (r.array "constantLevels" (r.array "recursorName" 0)) vs number e

/-- When the kernel accepts a group whose earlier families have no parameters, the types and the rules of its recursors agree with the types and the rules that the
kernel builds from the families and the constructors. -/
theorem group_accepted (as : Assembled W) (df : Definitional W) (reg : ∀ V, Assembled V → Regularity V)
    {c start types pcount number name type starts maker form recursor params shape} {F M : Nat}
    (f : Filed W s) (g : Grouped s c us start types pcount number name type) (b : GroupLoaded s types number name starts maker form)
    (room : s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" + 2 ^ 60 ≤ 2 ^ 61)
    (one : ∀ i j, i < j → j < types → name i ≠ name j) (fresh : ∀ j, j < types → W.constants (name j) = none)
    (apart : ((makerList types number maker form).map Prod.fst).Nodup)
    (new : ∀ j i, j < types → i < number j → (W.families us name type types).constants (maker j i) = none ∧ maker j i < 2 ^ 64)
    (lone : Lone s) (stocked : Stocked s) (current : ∀ j : Nat, j < types → Current s (name j))
    (counts : ∀ c, s.array "inductiveConstructorCount" c ≤ (M : Int)) (size : F * (M + 1) + M ≤ 65535)
    (recursors : s.array "declarationRecursors" (s.scalar "currentDeclaration") ≤ (F : Int)) (ml : MakersLoaded s types number name maker)
    (rl : RecursorsLoaded s start types (s.array "declarationRecursors" (s.scalar "currentDeclaration")))
    (rk : RecursorsKept s start types recursor params shape) (rv : RulesKept s types recursor) {n} :
    Runs program n "check_declaration" [] s fun _ w =>
      Assembled (W.group us types number name type maker form recursor params shape) ∧ Smaller W (W.group us types number name type maker form recursor params shape) ∧
      ∃ u, GroupAccepted (W.group us types number name type maker form recursor params shape) us (params 0) s u start types number ∧
        Finished (W.group us types number name type maker form recursor params shape) (params 0) w := by
  refine Runs.next ((recursors_theory as df reg f g b room one fresh apart new lone stocked current counts size recursors ml rl rk).mono fun _ _ h => h)
    fun ⟨av, big, gt, inc, alike, rst⟩ => ?_
  have rg := reg _ av
  have inj : Injective _ (params 0) := rg.injective (params 0)
  have uniq : Unique _ (params 0) := rg.unique (params 0)
  have cons : Conservative _ (params 0) := rg.conservative (params 0)
  have fire : Firing _ (params 0) := rg.firing (params 0)
  refine gate_run_at inc gt inj uniq cons fire g b (by omega) lone stocked current counts size recursors ml rl rfl
    fun u e p y x v q r Ps l0 Hs d large pos pr rd paid gc dq ov la m => ?_
  have ready := group_recursors_ready (large := large) inc gt inj uniq cons fire g b lone stocked current rk (fun _ h => h) alike rst e rfl pos pr rd gc ov
    (group_rules inc gt inj uniq cons fire g b lone stocked current rk rv (fun _ h => h) alike e rfl pos pr rd gc ov)
  have dv := gt.definitional
  have sw := dv.founded.tight
  have lw := dv.founded.lawful (params 0)
  have C : ∀ n, Correct _ (Checks (typing sw inj uniq cons _ (plain_meant _ (params 0)))) n := checker_correct (nat := 0) sw lw inj uniq cons _ (plain_meant _ _)
    (plain_tidy dv inj uniq cons) plain_maintains (plain_units dv) (plain_records dv) (plain_hidden dv) (plain_computes dv uniq fire) plain_singles plain_quotients
    (plain_numbering dv) plain_calculates (plain_open dv inj uniq cons)
  have valueless := (group_sites dv inj uniq cons gt.drafted g b gt.nodup gt.levels gt.families e inc).2.1
  have pb : x.scalar "parameterBase" = u.scalar "stackTop" := by
    rw [rd.beyond.scalars _ (by decide) (by simp), rd.before.scalars _ (by decide) (by decide), pr.base]
  have cu : cost u = s.scalar "walkEpoch" + 2 ^ 32 * s.scalar "fuelLimit" := by
    simp only [cost, e.fuel, e.scalars "walkEpoch" (by decide)]
  refine recursors_finish (limits sw _ (plain_meant _ _)) plain_families plain_maintains.comparing (fun n => (C n).full) (fun n => (C n).others.sort) (fun n => (C n).others.equal)
    (coupled_rules sw inj uniq cons (plain_meant _ _)) (fun n => (C n).others.equal) (fun n => (C n).others.infer)
    (((valueless.prepared pr).beyond rd.before (by decide) (by decide) (by decide)).beyond rd.beyond (by simp) (by simp) (by simp)) dq gc ov pb rd.few rd.level
    gc.steps (by omega) ready
    fun e' made m' => ?_
  obtain ⟨len, pl⟩ := recursor_places gt inj uniq cons g b lone current rk e inc rfl pr rd gc ov
  have made' := made
  obtain ⟨z1, z2, z3, Ms, Ns, singleton, _, tm, oe, _⟩ := made'.made
  have same : ∀ a ∈ fixedNames, a ∉ ["groupNames", "familyHead", "familyName", "recursorName"] → e'.array a = s.array a := fun a m q =>
    (oe.went.arrays a m).trans (pl.arrays z3 ((tm.motives.first.trans tm.motives.second).trans tm.third) a m q)
  have quiet : e'.array "nameKnown" (e'.array "constructorList" start) = 0 := by
    have h := (g.families 0 pos).1
    simp only [Int.natCast_zero, Int.add_zero] at h
    rw [same _ (by decide) (by decide), same _ (by decide) (by decide), h]
    exact (b.family 0 pos).2.1
  refine pin_unknown (by simpa using quiet) ⟨av, big, u, ⟨sw, inj, uniq, cons, p, y, x, v, q, r, Ps, l0, Hs, d, large, e', pos, e, pr, rd, gc, ov, la, made⟩,
    e', oe.went.inv, rfl, fun x _ q => set_other _ q⟩
end Lanoda.Shell
