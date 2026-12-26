import Lanoda.Shell.Semantics
namespace Lanoda.Shell

variable {P : Program}

def Ev (P : Program) (e : Arith) (f : Frame) (s : State) (Q : Int → Prop) : Prop :=
  ∀ v, eval P f s e = some v → Q v

def Evs (P : Program) (es : List Arith) (f : Frame) (s : State) (Q : List Int → Prop) : Prop :=
  ∀ v, evalAll P f s es = some v → Q v

def Runs (P : Program) (n : Nat) (g : String) (vs : List Int) (s : State)
    (Q : Int → State → Prop) : Prop :=
  ∀ r s', call P n g vs s = some (r, s') → Q r s'

def Tests (P : Program) (n : Nat) (t : Test) (f : Frame) (s : State)
    (Q : Bool → State → Prop) : Prop :=
  ∀ b s', test P n f s t = some (b, s') → Q b s'

def Wp (P : Program) (n : Nat) (c : Stmt) (f : Frame) (s : State)
    (Q : Flow → Frame → State → Prop) : Prop :=
  ∀ r f' s', exec P n c f s = some (r, f', s') → Q r f' s'

theorem Runs.mono {n g vs s Q R} (h : Runs P n g vs s Q) (k : ∀ r s', Q r s' → R r s') :
    Runs P n g vs s R := fun r s' e => k _ _ (h r s' e)

theorem Wp.mono {n c f s Q R} (h : Wp P n c f s Q) (k : ∀ r f' s', Q r f' s' → R r f' s') :
    Wp P n c f s R := fun r f' s' e => k _ _ _ (h r f' s' e)

@[simp] theorem ev_lit {n f s Q} : Ev P (.lit n) f s Q ↔ Q n := by simp [Ev, eval]
@[simp] theorem ev_loc {x f s Q} : Ev P (.loc x) f s Q ↔ Q (f x) := by simp [Ev, eval]
@[simp] theorem ev_glob {x f s Q} : Ev P (.glob x) f s Q ↔ Q (s.scalar x) := by simp [Ev, eval]

@[simp] theorem ev_load {a i f s Q} : Ev P (.load a i) f s Q ↔
    Ev P i f s fun j => 0 ≤ j → j < (P.width a).capacity → Q (s.array a j) := by
  simp only [Ev, eval, Program.loadAt, Option.bind_eq_some_iff]
  constructor
  · intro h j hj h0 h1; exact h _ ⟨j, hj, by simp [h0, h1]⟩
  · rintro h v ⟨j, hj, hv⟩
    split at hv
    · next hc => cases hv; exact h j hj hc.1 hc.2
    · cases hv

@[simp] theorem ev_un {op a f s Q} : Ev P (.un op a) f s Q ↔
    Ev P a f s fun x => ∀ v, unary op x = some v → Q v := by
  simp only [Ev, eval, Option.bind_eq_some_iff]
  exact ⟨fun h x hx v hv => h v ⟨x, hx, hv⟩, fun h v ⟨x, hx, hv⟩ => h x hx v hv⟩

theorem ev_bin {op a b f s Q} (h1 : op ≠ "&&") (h2 : op ≠ "||") : Ev P (.bin op a b) f s Q ↔
    Ev P a f s fun x => Ev P b f s fun y => ∀ v, binary op x y = some v → Q v := by
  have : eval P f s (.bin op a b) =
      (eval P f s a).bind fun x => (eval P f s b).bind fun y => binary op x y := by
    rw [eval] <;> assumption
  simp only [Ev, this, Option.bind_eq_some_iff]
  exact ⟨fun h x hx y hy v hv => h v ⟨x, hx, y, hy, hv⟩,
    fun h v ⟨x, hx, y, hy, hv⟩ => h x hx y hy v hv⟩

@[simp] theorem ev_and {a b f s Q} : Ev P (.bin "&&" a b) f s Q ↔
    Ev P a f s fun x => (x = 0 → Q 0) ∧ (x ≠ 0 → Ev P b f s fun y => Q (truth (y != 0))) := by
  simp only [Ev, eval, Option.bind_eq_some_iff]
  constructor
  · intro h x hx
    exact ⟨fun h0 => h 0 ⟨x, hx, by simp [h0]⟩, fun h0 y hy => h _ ⟨x, hx, by simp [h0, hy]⟩⟩
  · rintro h v ⟨x, hx, hv⟩
    split at hv
    · next h0 => cases hv; exact (h x hx).1 h0
    · next h0 =>
      obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.1 hv
      cases hv; exact (h x hx).2 h0 y hy

@[simp] theorem ev_or {a b f s Q} : Ev P (.bin "||" a b) f s Q ↔
    Ev P a f s fun x => (x ≠ 0 → Q 1) ∧ (x = 0 → Ev P b f s fun y => Q (truth (y != 0))) := by
  simp only [Ev, eval, Option.bind_eq_some_iff]
  constructor
  · intro h x hx
    exact ⟨fun h0 => h 1 ⟨x, hx, by simp [h0]⟩, fun h0 y hy => h _ ⟨x, hx, by simp [h0, hy]⟩⟩
  · rintro h v ⟨x, hx, hv⟩
    split at hv
    · next h0 =>
      obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.1 hv
      cases hv; exact (h x hx).2 h0 y hy
    · next h0 => cases hv; exact (h x hx).1 h0

@[simp] theorem ev_cond {c a b f s Q} : Ev P (.cond c a b) f s Q ↔
    Ev P c f s fun x => (x = 0 → Ev P b f s Q) ∧ (x ≠ 0 → Ev P a f s Q) := by
  simp only [Ev, eval, Option.bind_eq_some_iff]
  constructor
  · intro h x hx
    exact ⟨fun h0 v hv => h v ⟨x, hx, by simp [h0, hv]⟩, fun h0 v hv => h v ⟨x, hx, by simp [h0, hv]⟩⟩
  · rintro h v ⟨x, hx, hv⟩
    split at hv
    · next h0 => exact (h x hx).1 h0 v hv
    · next h0 => exact (h x hx).2 h0 v hv

@[simp] theorem evs_nil {f s Q} : Evs P [] f s Q ↔ Q [] := by simp [Evs, evalAll]
@[simp] theorem evs_cons {a as f s Q} : Evs P (a :: as) f s Q ↔
    Ev P a f s fun x => Evs P as f s fun xs => Q (x :: xs) := by
  simp only [Evs, Ev, evalAll, Option.bind_eq_some_iff, Option.some.injEq]
  exact ⟨fun h x hx xs hxs => h _ ⟨x, hx, xs, hxs, rfl⟩,
    fun h v ⟨x, hx, xs, hxs, hv⟩ => hv ▸ h x hx xs hxs⟩

@[simp] theorem tests_arith {n a f s Q} : Tests P n (.arith a) f s Q ↔
    Ev P a f s fun x => Q (x != 0) s := by
  simp only [Tests, Ev, test, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h x hx => h _ _ ⟨x, hx, rfl, rfl⟩, fun h b s' ⟨x, hx, hb, hs⟩ => hb ▸ hs ▸ h x hx⟩

@[simp] theorem tests_call {n g as f s Q} : Tests P n (.call g as) f s Q ↔
    Evs P as f s fun vs => Runs P n g vs s fun r s' => Q (r == 0) s' := by
  simp only [Tests, Evs, Runs, test, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h vs hv r s' hr => h _ _ ⟨vs, hv, (r, s'), hr, rfl, rfl⟩,
    fun h b s' ⟨vs, hv, (r, t), hr, hb, hs⟩ => hb ▸ hs ▸ h vs hv r t hr⟩

@[simp] theorem wp_skip {n f s Q} : Wp P n .skip f s Q ↔ Q .next f s := by simp [Wp, exec]
@[simp] theorem wp_brk {n f s Q} : Wp P n .brk f s Q ↔ Q .brk f s := by simp [Wp, exec]
@[simp] theorem wp_cont {n f s Q} : Wp P n .cont f s Q ↔ Q .cont f s := by simp [Wp, exec]
@[simp] theorem wp_ret {n k f s Q} : Wp P n (.ret k) f s Q ↔ Q (.ret k) f s := by simp [Wp, exec]
@[simp] theorem wp_reject {n f s Q} : Wp P n .reject f s Q := by simp [Wp, exec]
@[simp] theorem wp_host {n x f s Q} : Wp P n (.host x) f s Q := by simp [Wp, exec]

@[simp] theorem wp_setLoc {n x e f s Q} : Wp P n (.setLoc x e) f s Q ↔
    Ev P e f s fun v => Q .next (set f x v) s := by
  simp only [Wp, Ev, exec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h v hv => h _ _ _ ⟨v, hv, rfl, rfl, rfl⟩,
    fun h r f' s' ⟨v, hv, a, b, c⟩ => a ▸ b ▸ c ▸ h v hv⟩

@[simp] theorem wp_setGlob {n x e f s Q} : Wp P n (.setGlob x e) f s Q ↔
    Ev P e f s fun v => Q .next f { s with scalar := set s.scalar x v } := by
  simp only [Wp, Ev, exec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h v hv => h _ _ _ ⟨v, hv, rfl, rfl, rfl⟩,
    fun h r f' s' ⟨v, hv, a, b, c⟩ => a ▸ b ▸ c ▸ h v hv⟩

@[simp] theorem wp_store {n a i e f s Q} : Wp P n (.store a i e) f s Q ↔
    Ev P i f s fun j => Ev P e f s fun v =>
      0 ≤ j → j < (P.width a).capacity → (P.width a).low ≤ v → v ≤ (P.width a).high →
      Q .next f { s with array := set s.array a (setAt (s.array a) j v) } := by
  simp only [Wp, Ev, exec, Program.storeAt, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  constructor
  · intro h j hj v hv h1 h2 h3 h4
    exact h _ _ _ ⟨j, hj, v, hv, _, by simp [h1, h2, h3, h4], rfl, rfl, rfl⟩
  · rintro h r f' s' ⟨j, hj, v, hv, t, ht, rfl, rfl, rfl⟩
    split at ht
    · next hc => cases ht; exact h j hj v hv hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    · cases ht

@[simp] theorem wp_run {n t f s Q} : Wp P n (.run t) f s Q ↔
    Tests P n t f s fun _ s' => Q .next f s' := by
  simp only [Wp, Tests, exec, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h b s' hb => h _ _ _ ⟨(b, s'), hb, rfl, rfl, rfl⟩,
    fun h r f' s' ⟨(b, t), hb, a, c, d⟩ => a ▸ c ▸ d ▸ h b t hb⟩

@[simp] theorem wp_ite {n t a b f s Q} : Wp P n (.ite t a b) f s Q ↔
    Tests P n t f s fun c s' => (c = true → Wp P n a f s' Q) ∧ (c = false → Wp P n b f s' Q) := by
  simp only [Wp, Tests, exec, Option.bind_eq_some_iff]
  constructor
  · intro h c s' hc
    exact ⟨fun e r f' t ht => h r f' t ⟨(c, s'), hc, by simp [e, ht]⟩,
      fun e r f' t ht => h r f' t ⟨(c, s'), hc, by simp [e, ht]⟩⟩
  · rintro h r f' t ⟨⟨c, s'⟩, hc, ht⟩
    cases c
    · exact (h _ _ hc).2 rfl _ _ _ (by simpa using ht)
    · exact (h _ _ hc).1 rfl _ _ _ (by simpa using ht)

@[simp] theorem wp_seq {n a b f s Q} : Wp P n (.seq a b) f s Q ↔
    Wp P n a f s fun r f' s' => (r = .next → Wp P n b f' s' Q) ∧ (r ≠ .next → Q r f' s') := by
  simp only [Wp, exec, Option.bind_eq_some_iff]
  constructor
  · intro h r f' s' ha
    refine ⟨fun e r2 f2 s2 hb => h _ _ _ ⟨_, ha, by simp [e, hb]⟩, fun e => h _ _ _ ⟨_, ha, ?_⟩⟩
    cases r <;> simp_all
  · rintro h r f' s' ⟨⟨r1, f1, s1⟩, ha, hb⟩
    cases r1 with
    | next => exact (h _ _ _ ha).1 rfl _ _ _ (by simpa using hb)
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at hb
           obtain ⟨rfl, rfl, rfl⟩ := hb; exact (h _ _ _ ha).2 (by simp)

theorem wp_loop {n t body step f s Q} (I : Frame → State → Prop) (h0 : I f s)
    (h : ∀ m f s, m ≤ n → I f s → Tests P m t f s fun c s' =>
      (c = false → Q .next f s') ∧
      (c = true → Wp P m body f s' fun r f' s'' => match r with
        | .brk => Q .next f' s''
        | .ret v => Q (.ret v) f' s''
        | _ => Wp P m step f' s'' fun r f' s'' =>
            (r = .next → I f' s'') ∧ (r ≠ .next → Q r f' s''))) :
    Wp P n (.loop t body step) f s Q := by
  induction n generalizing f s with
  | zero => intro r f' s' e; simp [exec] at e
  | succ n ih =>
    intro r f' s' e
    rw [exec] at e
    obtain ⟨⟨c, s1⟩, hc, e⟩ := Option.bind_eq_some_iff.1 e
    have hh := h (n + 1) f s (Nat.le_refl _) h0 c s1 hc
    cases c with
    | false => simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hh.1 rfl
    | true =>
      simp only [ite_true] at e
      obtain ⟨⟨r2, f2, s2⟩, h2, e⟩ := Option.bind_eq_some_iff.1 e
      have hb := hh.2 rfl _ _ _ h2
      have go : ∀ r3 f3 s3, exec P (n + 1) step f2 s2 = some (r3, f3, s3) →
          ((r3 = .next → I f3 s3) ∧ (r3 ≠ .next → Q r3 f3 s3)) →
          (match (r3, f3, s3) with
            | (.next, f'', s'') => exec P n (.loop t body step) f'' s''
            | r => some r) = some (r, f', s') → Q r f' s' := by
        intro r3 f3 s3 _ hq e
        cases r3 with
        | next => exact ih (hq.1 rfl) (fun m f s hm => h m f s (Nat.le_succ_of_le hm)) _ _ _ e
        | _ => simp only [Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hq.2 (by simp)
      cases r2 with
      | brk => simp only [Option.some.injEq, Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e; exact hb
      | ret v => simp only [Option.some.injEq, Prod.mk.injEq] at e
                 obtain ⟨rfl, rfl, rfl⟩ := e; exact hb
      | next =>
        obtain ⟨⟨r3, f3, s3⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
        exact go _ _ _ h3 (hb _ _ _ h3) e
      | cont =>
        obtain ⟨⟨r3, f3, s3⟩, h3, e⟩ := Option.bind_eq_some_iff.1 e
        exact go _ _ _ h3 (hb _ _ _ h3) e

theorem runs_zero {g vs s Q} : Runs P 0 g vs s Q := by intro r s' h; simp [call] at h

theorem runs_succ {n g vs s Q k f} (hk : P.function g = some k) (hf : enter k.params vs = some f)
    (h : Wp P n k.body f s fun r _ s' => match r with
      | .ret v => Q v s'
      | .next => Q 1 s'
      | _ => True) : Runs P (n + 1) g vs s Q := by
  intro r s' e
  rw [call, hk, Option.bind_some, hf, Option.bind_some] at e
  obtain ⟨⟨r1, f1, s1⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
  have := h _ _ _ h1
  cases r1 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  all_goals obtain ⟨rfl, rfl⟩ := e; exact this

def dropParts : Nat → Stmt → Stmt
  | 0, a => a
  | n + 1, .seq _ b => dropParts n b
  | _, a => a

def firstPart : Stmt → Stmt
  | .seq a _ => a
  | a => a

end Lanoda.Shell
