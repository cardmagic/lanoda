import Lanoda.Shell.Groups
/-! The start of `check_family_type`: the kernel puts the parameters of the family on the stack. -/
namespace Lanoda.Shell
open Kernel

/-- The state with one more unit of fuel. The proof uses it as the start of a loop, so that this fuel pays for the walks. -/
def rich (s : State) : State := { s with scalar := set s.scalar "fuel" (s.scalar "fuel" + 1) }

theorem rich_went {R : Setting} {s base} (w : Inv R s) : Went R base (rich s) s := by
  refine ⟨w, ⟨fun _ _ d => den_of_arrays (s := rich s) (t := s) rfl d, by simp [rich], by simp [rich], fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, fun x h => ?_, ?_⟩
  · exact Unmoved.both (.apart (as := []) (cs := ["fuel"]) (fun _ _ => rfl) fun x m => by
      simp only [List.mem_singleton] at m; simp [rich, m]) ‹_›
  · have : x ≠ "fuel" := by rintro rfl; revert h; decide
    simp [rich, this]
  · simp only [cost, rich, set_same, set_other _ (show "walkEpoch" ≠ "fuel" by decide)]; omega

theorem rich_cost (s : State) : cost (rich s) = cost s + 2 ^ 32 := by
  simp only [cost, rich, set_same, set_other _ (show "walkEpoch" ≠ "fuel" by decide)]; omega

/-- `push_local` puts a new variable of the type `D` on the stack. -/
theorem push_local_step {R : Setting} {n base z Ts u i D} {Q : Int → State → Prop} (o : Opened R base z 0 Ts u)
    (pb : u.scalar "parameterBase" = base) (hd : Holds u i D)
    (h : ∀ x, Opened R base z 0 (Ts ++ [D]) x → Grow u x → cost x = cost u → (Ts ++ [D]).length ≤ 65535 → Q 0 x) :
    Runs program n "push_local" [i] u Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_push_local) rfl rfl ?_
    have r := o.context.range
    have t := o.top
    simp [f_push_local, binary]
    have e : wrap (u.scalar "stackTop" - u.scalar "parameterBase") = ((0 + Ts.length : Nat) : Int) := by
      rw [pb, t, wrap_small (by omega) (by omega)]; omega
    rw [e]
    refine open_local o hd rfl fun x ox gx cx fx => ?_
    exact h x ox gx cx (by omega)

/-- The state of the loop over the parameters. `b` is the rest of the type `t`. -/
structure Parameters (R : Setting) (z s : State) (base : Int) (t : Term) (f : Frame) (u : State) (Ps : List Term) (b : Term) :
    Prop where
  first : f "position" = 0
  index : f "index" = Ps.length
  opened : Opened R base z 0 Ps u
  paid : cost u ≤ cost s + Ps.length
  few : Ps.length ≤ 65535
  body : Holds u (f "type") b
  low : b.top ≤ 0
  bound : b.bound ≤ Ps.length
  closed : ∀ D ∈ Ps, Term.bound D = 0
  opens : Opens 0 t Ps (b.fill (locals 0 Ps) 0)

def familyLoop : Stmt := match f_check_family_type.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq l _))))))) => l
  | _ => .skip

/-- For the first family of a group, the loop opens exactly `parameterCount` binders of the type. Each value on the
stack is a new variable with the type of its binder. -/
theorem family_parameter_loop {R : Setting} {n z s base t f} {p : Nat} (paid : cost s + 2 ^ 32 ≤ cost z) (zn : cost z ≤ 2 ^ 61)
    (pc : z.scalar "parameterCount" = p) (pb : z.scalar "parameterBase" = base) (l0 : Parameters R z s base t f s [] t) :
    Wp program n familyLoop f s fun r g u => r = .next ∧ g "name" = f "name" ∧
      ∃ Ps b, Ps.length = p ∧ Parameters R z s base t g u Ps b := by
  refine wp_loop (fun g u => g "name" = f "name" ∧ ∃ Ps b, Ps.length ≤ p ∧ Parameters R z s base t g u Ps b)
    ⟨rfl, [], t, by simp, l0⟩ ?_
  rintro k g u _ ⟨gn, Ps, b, le, a⟩
  have few := a.few
  have pd := a.paid
  have uc : u.scalar "parameterCount" = p := by rw [a.opened.went.scalars _ (by decide), pc]
  have ub : u.scalar "parameterBase" = base := by rw [a.opened.went.scalars _ (by decide), pb]
  simp [binary, truth, a.index, uc, ub, a.first]
  refine ⟨fun q => ⟨gn, Ps, by omega, b, a⟩, fun q => ?_⟩
  intros
  rename_i tag _ _
  obtain ⟨D, b', rfl, dD, db⟩ := a.body.pi_parts tag
  have bd := a.bound
  have lw := a.low
  simp only [Term.bound, Term.top] at bd lw
  have gl := a.body.live
  refine open_term a.opened (by omega) zn dD fun x ox gx cx hx => ?_
  have xb : x.scalar "parameterBase" = base := by rw [ox.went.scalars _ (by decide), pb]
  refine push_local_step ox xb hx fun y oy gy cy fy => ?_
  intros
  have tl := @locals_top 0 Ps
  refine ⟨gn, Ps ++ [D.fill (locals 0 Ps) 0], by simp; omega, b', by simp [a.first],
    by rw [wrap_small (by omega) (by omega)]; simp, oy, by simp; omega, fy, ?_, by omega, by simp; omega, fun E hE => ?_, ?_⟩
  · have := (gx.trans gy).holds db
    simpa [(gx.trans gy).right gl] using this
  · simp only [List.mem_append, List.mem_singleton] at hE
    rcases hE with h | rfl
    · exact a.closed E h
    · exact Nat.le_zero.1 (fill_bound locals_bound D 0 (by rw [locals_length]; omega))
  · rw [locals_snoc, fill_cons _ locals_bound]
    exact .snoc a.opens (fill_top tl (by omega)) (fill_top tl (by omega))

end Lanoda.Shell
