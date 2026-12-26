import Lanoda.Shell.Semantics
/-! The semantics with a limit for the number of nested steps. The Lean kernel can compute it. Each result is a result of the semantics. -/
namespace Lanoda.Shell

mutual
def callBy (P : Program) : Nat → Nat → String → List Int → State → Option (Int × State)
  | 0, _, _, _, _ => none
  | k + 1, n, g, vs, s => match n with
    | 0 => none
    | n + 1 => (P.function g).bind fun q => (enter q.params vs).bind fun f => (execBy P k n q.body f s).bind fun
      | (.ret r, _, s') => some (r, s')
      | (.next, _, s') => some (1, s')
      | _ => none
def testBy (P : Program) : Nat → Nat → Frame → State → Test → Option (Bool × State)
  | 0, _, _, _, _ => none
  | k + 1, n, f, s, t => match t with
    | .arith a => (eval P f s a).bind fun x => some (x != 0, s)
    | .call g as => (evalAll P f s as).bind fun vs => (callBy P k n g vs s).bind fun r => some (r.1 == 0, r.2)
    | .not t => (testBy P k n f s t).bind fun r => some (!r.1, r.2)
    | .and a b => (testBy P k n f s a).bind fun r => if r.1 then testBy P k n f r.2 b else some r
    | .or a b => (testBy P k n f s a).bind fun r => if r.1 then some r else testBy P k n f r.2 b
def execBy (P : Program) : Nat → Nat → Stmt → Frame → State → Option (Flow × Frame × State)
  | 0, _, _, _, _ => none
  | k + 1, n, c, f, s => match c with
    | .skip => some (.next, f, s)
    | .seq a b => (execBy P k n a f s).bind fun
      | (.next, f', s') => execBy P k n b f' s'
      | r => some r
    | .setLoc x e => (eval P f s e).bind fun v => some (.next, set f x v, s)
    | .setGlob x e => (eval P f s e).bind fun v => some (.next, f, { s with scalar := set s.scalar x v })
    | .store a i e => (eval P f s i).bind fun j => (eval P f s e).bind fun v => (P.storeAt s a j v).bind fun s' => some (.next, f, s')
    | .clear a => some (.next, f, { s with array := set s.array a fun _ => 0 })
    | .run t => (testBy P k n f s t).bind fun r => some (.next, f, r.2)
    | .ite t a b => (testBy P k n f s t).bind fun r => if r.1 then execBy P k n a f r.2 else execBy P k n b f r.2
    | .loop t body step => match n with
      | 0 => none
      | n + 1 => (testBy P k (n + 1) f s t).bind fun r =>
        if r.1 then (execBy P k (n + 1) body f r.2).bind fun
          | (.brk, f', s') => some (.next, f', s')
          | (.ret v, f', s') => some (.ret v, f', s')
          | (_, f', s') => (execBy P k (n + 1) step f' s').bind fun
            | (.next, f'', s'') => execBy P k n (.loop t body step) f'' s''
            | r => some r
        else some (.next, f, r.2)
    | .brk => some (.brk, f, s)
    | .cont => some (.cont, f, s)
    | .ret n => some (.ret n, f, s)
    | .reject => none
    | .host _ => none
end

/-- Each result of `a` is a result of `b`. -/
def Within' {α} (a b : Option α) : Prop := ∀ r, a = some r → b = some r

theorem Within'.refl {α} (a : Option α) : Within' a a := fun _ h => h
theorem Within'.none {α} (b : Option α) : Within' none b := fun _ h => by cases h
theorem Within'.bind {α β} {a b : Option α} {f g : α → Option β} (h : Within' a b) (k : ∀ x, Within' (f x) (g x)) : Within' (a.bind f) (b.bind g) := by
  intro r e
  cases a with
  | none => cases e
  | some x => rw [h x rfl]; exact k x r e

theorem by_within (P : Program) : ∀ k, (∀ n g vs s, Within' (callBy P k n g vs s) (call P n g vs s)) ∧
    (∀ n f s t, Within' (testBy P k n f s t) (test P n f s t)) ∧ ∀ n c f s, Within' (execBy P k n c f s) (exec P n c f s) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ => .none _, fun _ _ _ _ => .none _, fun _ _ _ _ => .none _⟩
  | succ k ih =>
    obtain ⟨hc, ht, he⟩ := ih
    refine ⟨fun n g vs s => ?_, fun n f s t => ?_, fun n c f s => ?_⟩
    · cases n with
      | zero => exact .none _
      | succ n =>
        simp only [callBy, call]
        exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => .bind (he _ _ _ _) fun _ => .refl _
    · cases t <;> simp only [testBy, test]
      · exact .refl _
      · exact .bind (.refl _) fun _ => .bind (hc _ _ _ _) fun _ => .refl _
      · exact .bind (ht _ _ _ _) fun _ => .refl _
      · exact .bind (ht _ _ _ _) fun r => by split <;> first | exact ht _ _ _ _ | exact .refl _
      · exact .bind (ht _ _ _ _) fun r => by split <;> first | exact ht _ _ _ _ | exact .refl _
    · cases c with
      | seq a b => simp only [execBy, exec]; exact .bind (he _ _ _ _) fun ⟨r, _, _⟩ => by cases r <;> first | exact he _ _ _ _ | exact .refl _
      | run t => simp only [execBy, exec]; exact .bind (ht _ _ _ _) fun _ => .refl _
      | ite t a b => simp only [execBy, exec]; exact .bind (ht _ _ _ _) fun r => by split <;> exact he _ _ _ _
      | loop t body step =>
        cases n with
        | zero => exact .none _
        | succ n =>
          simp only [execBy, exec]
          refine .bind (ht _ _ _ _) fun r => ?_
          split
          · refine .bind (he _ _ _ _) fun ⟨r, _, _⟩ => ?_
            cases r <;> first
              | exact .refl _
              | exact .bind (he _ _ _ _) fun ⟨r, _, _⟩ => by cases r <;> first | exact he _ _ _ _ | exact .refl _
          · exact .refl _
      | _ => simp only [execBy, exec]; exact .refl _

/-- A computed result is a result of the semantics. -/
theorem call_of {P : Program} {k n g vs s r} (h : callBy P k n g vs s = some r) : call P n g vs s = some r := (by_within P k).1 n g vs s r h
end Lanoda.Shell
