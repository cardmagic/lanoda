import Lanoda.Shell.Memo
/-! A run changes only the arrays and the counters that its functions can write. -/
namespace Lanoda.Shell

def Test.within (gs : List String) : Test → Bool
  | .arith _ => true
  | .call g _ => gs.contains g
  | .not t => t.within gs
  | .and a b => a.within gs && b.within gs
  | .or a b => a.within gs && b.within gs

/-- The statement calls only `gs`, and it writes only the arrays `as` and the counters `cs`. -/
def Stmt.within (gs as cs : List String) : Stmt → Bool
  | .seq a b => a.within gs as cs && b.within gs as cs
  | .setGlob x _ => cs.contains x
  | .store a _ _ => as.contains a
  | .clear a => as.contains a
  | .run t => t.within gs
  | .ite t a b => t.within gs && a.within gs as cs && b.within gs as cs
  | .loop t a b => t.within gs && a.within gs as cs && b.within gs as cs
  | _ => true

/-- The functions `gs` are closed under calls, and they write only `as` and `cs`. -/
def closedUnder (P : Program) (gs as cs : List String) : Bool :=
  gs.all fun g => match P.function g with
    | some k => k.body.within gs as cs
    | none => true

theorem Outside.refl {as cs} (s : State) : Outside as cs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Outside.trans {as cs s t u} (h : Outside as cs s t) (k : Outside as cs t u) : Outside as cs s u :=
  ⟨fun a m => (k.arrays a m).trans (h.arrays a m), fun a m => (k.scalars a m).trans (h.scalars a m)⟩

variable {P : Program} {gs as cs : List String}

def Framed (P : Program) (gs as cs : List String) (n : Nat) : Prop :=
  ∀ g ∈ gs, ∀ vs s r s', call P n g vs s = some (r, s') → Outside as cs s s'

theorem test_writes {n} (h : Framed P gs as cs n) : ∀ (t : Test) {f s b s'}, t.within gs = true →
    test P n f s t = some (b, s') → Outside as cs s s'
  | .arith a, f, s, b, s', _, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, e⟩ := e
    cases e; exact .refl _
  | .call g xs, f, s, b, s', q, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨vs, _, e⟩ := e
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e⟩ := e
    cases e
    exact h g (by simpa [Test.within] using q) vs s _ _ e1
  | .not t, f, s, b, s', q, e => by
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e⟩ := e
    cases e
    exact test_writes h t (by simpa [Test.within] using q) e1
  | .and a b, f, s, c, s', q, e => by
    simp [Test.within] at q
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e2⟩ := e
    have o := test_writes h a q.1 e1
    simp only at e2
    split at e2
    · exact o.trans (test_writes h b q.2 e2)
    · cases e2; exact o
  | .or a b, f, s, c, s', q, e => by
    simp [Test.within] at q
    rw [test, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r, u⟩, e1, e2⟩ := e
    have o := test_writes h a q.1 e1
    simp only at e2
    split at e2
    · cases e2; exact o
    · exact o.trans (test_writes h b q.2 e2)

theorem exec_writes (n : Nat) (h : ∀ m ≤ n, Framed P gs as cs m) (c : Stmt) {f s r f' s'}
    (q : c.within gs as cs = true) (e : exec P n c f s = some (r, f', s')) : Outside as cs s s' := by
  match n, c with
  | 0, .loop t a b => simp [exec] at e
  | n + 1, .loop t a b =>
    simp [Stmt.within] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    have o := test_writes (h _ (Nat.le_refl _)) t q.1.1 e1
    simp only at e
    split at e
    · rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r1, f1, u1⟩, e2, e⟩ := e
      have o := o.trans (exec_writes (n + 1) h a q.1.2 e2)
      have go : ((exec P (n + 1) b f1 u1).bind fun
          | (.next, f'', s'') => exec P n (.loop t a b) f'' s''
          | r => some r) = some (r, f', s') → Outside as cs s s' := by
        intro e
        rw [Option.bind_eq_some_iff] at e
        obtain ⟨⟨r2, f2, u2⟩, e3, e⟩ := e
        have o := o.trans (exec_writes (n + 1) h b q.2 e3)
        cases r2 with
        | next => exact o.trans (exec_writes n (fun m hm => h m (by omega)) (.loop t a b) (by simp [Stmt.within, q]) e)
        | _ => cases e; exact o
      cases r1 with
      | brk => cases e; exact o
      | ret => cases e; exact o
      | next => exact go e
      | cont => exact go e
    · cases e; exact o
  | n, .seq a b =>
    simp [Stmt.within] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r1, f1, u1⟩, e1, e⟩ := e
    have o := exec_writes n h a q.1 e1
    cases r1 with
    | next => exact o.trans (exec_writes n h b q.2 e)
    | _ => cases e; exact o
  | n, .ite t a b =>
    simp [Stmt.within] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    have o := test_writes (h _ (Nat.le_refl _)) t q.1.1 e1
    simp only at e
    split at e
    · exact o.trans (exec_writes n h a q.1.2 e)
    · exact o.trans (exec_writes n h b q.2 e)
  | n, .run t =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨⟨c, u⟩, e1, e⟩ := e
    cases e
    exact test_writes (h _ (Nat.le_refl _)) t (by simpa [Stmt.within] using q) e1
  | n, .setGlob x e' =>
    simp [Stmt.within] at q
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, _, e⟩ := e
    cases e
    exact ⟨fun _ _ => rfl, fun y hy => set_other _ (by rintro rfl; exact hy q)⟩
  | n, .store a i e' =>
    simp [Stmt.within] at q
    simp only [exec, Option.bind_eq_some_iff, Program.storeAt] at e
    obtain ⟨j, _, v, _, u, e1, e⟩ := e
    split at e1
    · cases e1; cases e
      exact ⟨fun y hy => set_other _ (by rintro rfl; exact hy q), fun _ _ => rfl⟩
    · cases e1
  | n, .clear a =>
    simp [Stmt.within] at q
    rw [exec] at e; cases e
    exact ⟨fun y hy => set_other _ (by rintro rfl; exact hy q), fun _ _ => rfl⟩
  | n, .setLoc x e' =>
    rw [exec, Option.bind_eq_some_iff] at e
    obtain ⟨v, _, e⟩ := e
    cases e; exact .refl _
  | n, .skip | n, .brk | n, .cont | n, .ret _ => rw [exec] at e; cases e; exact .refl _
  | n, .reject | n, .host _ => rw [exec] at e; cases e
termination_by (n, sizeOf c)

/-- A run of a function in a closed group changes only what the group can write. -/
theorem runs_writes (c : closedUnder P gs as cs = true) : ∀ n, Framed P gs as cs n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro g hg vs s r s' e
    cases n with
    | zero => simp [call] at e
    | succ n =>
      have w := List.all_eq_true.1 c g hg
      rw [call, Option.bind_eq_some_iff] at e
      obtain ⟨k, hk, e⟩ := e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨f, _, e⟩ := e
      rw [Option.bind_eq_some_iff] at e
      obtain ⟨⟨r1, f1, u1⟩, e1, e⟩ := e
      simp only [hk] at w
      have o := exec_writes n (fun m hm => ih m (by omega)) k.body w e1
      cases r1 <;> cases e <;> exact o

end Lanoda.Shell
