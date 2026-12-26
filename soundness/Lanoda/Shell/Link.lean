import Lanoda.Shell.Judge
import Lanoda.Shell.Wide
namespace Lanoda.Shell
open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat} {S : Scope} {G : List Expr}

theorem pi_inv {A B T} (h : Judge W us G (typed (.pi A B) T)) : ∃ l m,
    Judge W us G (typed A (.sort l)) ∧ Judge W us (A :: G) (typed B (.sort m)) := by
  generalize e : typed (.pi A B) T = J at h
  induction h generalizing T with
  | pi x y => cases e; exact ⟨_, _, x, y⟩
  | conv _ s ih _ => cases e; exact ih rfl
  | _ => cases e

/-- `t` has the type `T`, and `T` is a type. -/
structure Good (W : World) (us : List Nat) (S : Scope) (G : List Expr) (t T : Term) : Prop where
  has : Has W us S G t T
  type : ∃ l, Has W us S G T (.sort l)

def Typable (W : World) (us : List Nat) (S : Scope) (G : List Expr) (t : Term) : Prop :=
  ∃ x A, Sees S 0 t x ∧ Judge W us G (typed x A)

/-- What the result of `infer` means, for a term that has a meaning in the scope. Without the check,
the term must have a type already. -/
def TypedAt (W : World) (us : List Nat) (c : Int) (t T : Term) : Prop := ∀ S G,
  Standing W us S G → (∃ x, Sees S 0 t x) → (c ≠ 1 → Typable W us S G t) → Good W us S G t T

theorem Good.move {t D' D l} (g : Good W us S G t D') (hD : Has W us S G D (.sort l))
    (ag : Standing W us S G) (e : D' = D ∨ SameAt W us D' D) : Has W us S G t D := by
  rcases e with rfl | e
  · exact g.has
  · obtain ⟨x, X, p, q, r⟩ := g.has
    obtain ⟨m, X', S', p', q', r'⟩ := g.type
    cases q'
    obtain rfl := q.unique p'
    obtain ⟨Y, S', i, j, k⟩ := hD
    exact ⟨x, Y, p, i, .conv r (e S G ag _ _ _ q i r' ⟨_, k⟩).1⟩

theorem Good.app {f a D b} (sw : Sealed W) (g : Good W us S G f (.pi D b))
    (ha : Has W us S G a D) : Good W us S G (.app f a) (b.fill [a] 0) := by
  refine ⟨.app g.has ha, ?_⟩
  obtain ⟨_, P, S', p, q, r⟩ := g.type
  cases p with
  | pi pd pb =>
    obtain ⟨l, m, _, k⟩ := pi_inv r
    obtain ⟨y, A, s, t, u⟩ := ha
    obtain rfl := t.unique pd
    exact ⟨m, _, _, s.fill pb rfl, .sort m, Judge.replace sw u k .zero⟩

theorem sort_inv {l T} (h : Judge W us G (typed (.sort l) T)) : l.Scoped us := by
  generalize e : typed (.sort l) T = J at h
  induction h generalizing T with
  | sort x => cases e; exact x
  | conv _ s ih _ => cases e; exact ih rfl
  | _ => cases e

theorem sort_scoped {l} (h : ∃ k, Has W us S G (.sort l) (.sort k)) : l.Scoped us := by
  obtain ⟨_, _, _, i, _, r⟩ := h
  cases i
  exact sort_inv r

/-- The typed theory satisfies the rules that `infer` needs. -/
def typing (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting)
    (e : Meant W us R) : Typing R where
  typed := TypedAt W us
  same := Alike W us
  conv := by
    intro c t A B h r S G ag st ht
    rw [e.rel] at r
    have g := h S G ag st ht
    obtain ⟨l, hA⟩ := g.type
    exact ⟨g.has.convert r ag hA, ⟨l, r.has ag hA⟩⟩
  app := by
    intro c f a D b hf ha S G ag st ht
    obtain ⟨_, st⟩ := st
    cases st with
    | app sf sa =>
      have g := hf S G ag ⟨_, sf⟩ fun q => by
        obtain ⟨_, A, p, r⟩ := ht q
        cases p with
        | app p1 p2 =>
          obtain ⟨_, _, x, _, _⟩ := app_inv r
          exact ⟨_, _, p1, x⟩
      by_cases q : c = 1
      · obtain ⟨D', ta, ed⟩ := ha q
        have ga := ta S G ag ⟨_, sa⟩ fun q => absurd rfl q
        obtain ⟨_, P, S', p, _, r⟩ := g.type
        cases p with
        | pi pd pb =>
          obtain ⟨l, m, hD, _⟩ := pi_inv r
          exact .app sw g (ga.move ⟨_, _, pd, .sort l, hD⟩ ag (ed.imp id (·.at sw cons)))
      · obtain ⟨_, A, p, r⟩ := ht q
        cases p with
        | app p1 p2 =>
          obtain ⟨A0, B0, x, y, _⟩ := app_inv r
          obtain ⟨x', P, i, j, k⟩ := g.has
          obtain rfl := i.unique p1
          cases j with
          | pi pd pb => exact .app sw g ⟨_, _, p2, pd, (inj ag.2.1 (uniq ag.2.1 x k)).1.typed y⟩
  letE := by
    intro D D' v b B l hD hv ed hb S G ag st _
    obtain ⟨_, st⟩ := st
    cases st with
    | letE sD sv sb =>
      have gD := hD S G ag ⟨_, sD⟩ fun q => absurd rfl q
      have gv := hv S G ag ⟨_, sv⟩ fun q => absurd rfl q
      have gb := hb S G ag ⟨_, sv.fill sb rfl⟩ fun q => absurd rfl q
      exact ⟨.letE gD.has (gv.move gD.has ag (ed.imp id (·.at sw cons))) ⟨_, sb⟩ gb.has, gb.type⟩
  lam := by
    intro c L D b B lD lb hD hb S G ag st ht
    obtain ⟨_, st⟩ := st
    cases st with
    | @lam _ _ _ A y sD sb =>
      have so := sb.open (D := D) lb rfl
      have ⟨l, tA, tb⟩ : ∃ l, Judge W us G (typed A (.sort l)) ∧
          (c ≠ 1 → ∃ B, Judge W us (A :: G) (typed y B)) := by
        by_cases q : c = 1
        · obtain ⟨l, h⟩ := hD q
          obtain ⟨_, _, i, j, k⟩ := (h S G ag ⟨_, sD⟩ fun q => absurd rfl q).has
          cases j
          obtain rfl := i.unique sD
          exact ⟨l, k, fun n => absurd q n⟩
        · obtain ⟨_, T, p, r⟩ := ht q
          obtain rfl := p.unique (.lam sD sb)
          obtain ⟨B, l, x, z, _⟩ := lam_inv r
          exact ⟨l, x, fun _ => ⟨B, z⟩⟩
      have g := hb _ _ (ag.push sw lD sD tA) ⟨_, so⟩ fun q => by
        obtain ⟨B, z⟩ := tb q; exact ⟨_, B, so, z⟩
      obtain ⟨_, C, i, j, k⟩ := g.has
      obtain rfl := i.unique so
      obtain ⟨m, _, _, i', j', k'⟩ := g.type
      cases j'
      obtain rfl := i'.unique j
      exact ⟨⟨_, _, .lam sD sb, .pi sD j.close, .lam tA k⟩,
        ⟨_, _, _, .pi sD j.close, .sort _, .pi tA k'⟩⟩
  pi := by
    intro c L D b l m lD lb hc hD hb r er S G ag st ht
    obtain ⟨_, st⟩ := st
    cases st with
    | @pi _ _ _ A y sD sb =>
      have so := sb.open (D := D) lb rfl
      have ⟨_, tA, tb⟩ : ∃ l, Judge W us G (typed A (.sort l)) ∧
          (c ≠ 1 → ∃ B, Judge W us (A :: G) (typed y B)) := by
        by_cases q : c = 1
        · obtain ⟨l, h⟩ := hc q
          obtain ⟨_, _, i, j, k⟩ := (h S G ag ⟨_, sD⟩ fun q => absurd rfl q).has
          cases j
          obtain rfl := i.unique sD
          exact ⟨l, k, fun n => absurd q n⟩
        · obtain ⟨_, T, p, r⟩ := ht q
          obtain rfl := p.unique (.pi sD sb)
          obtain ⟨l, m, x, z⟩ := pi_inv r
          exact ⟨l, x, fun _ => ⟨_, z⟩⟩
      have gD := hD S G ag ⟨_, sD⟩ fun _ => ⟨_, _, sD, tA⟩
      have g := hb _ _ (ag.push sw lD sD tA) ⟨_, so⟩ fun q => by
        obtain ⟨B, z⟩ := tb q; exact ⟨_, B, so, z⟩
      have h := Has.pi lb gD.has ⟨_, sb⟩ fun A' s' => by
        obtain rfl := s'.unique sD; exact g.has
      have s1 := sort_scoped gD.type
      have s2 := sort_scoped g.type
      have s3 := er.2 us s1 s2
      obtain ⟨_, _, p, q, k⟩ := h
      cases q
      exact ⟨⟨_, _, p, .sort _, .conv k (.sameSort (l := .imax l m) ⟨s1, s2⟩ s3 fun v => (er.1 v).symm)⟩,
        _, _, _, .sort _, .sort _, .sort s3⟩
  letPlain := by
    intro c D v b B hc hb S G ag st ht
    obtain ⟨_, A, p, r⟩ := ht hc
    cases p with
    | letE pD pv pb =>
      obtain ⟨l, x, y, z⟩ := let_inv r
      have s := pv.fill pb rfl
      have g := hb S G ag ⟨_, s⟩ fun _ => ⟨_, A, s, z⟩
      exact ⟨.letE ⟨_, _, pD, .sort l, x⟩ ⟨_, _, pv, pD, y⟩ ⟨_, pb⟩ g.has, g.type⟩

  ready c t := ∃ S G, Standing W us S G ∧ (∃ x, Sees S 0 t x) ∧ (c ≠ 1 → Typable W us S G t)
  readyFunction := by
    rintro c f a ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, sf, _⟩ := st.of_app
    refine ⟨S, G, ag, ⟨_, sf⟩, fun q => ?_⟩
    obtain ⟨_, _, p, r⟩ := h q
    obtain ⟨_, _, rfl, p, _⟩ := p.of_app
    obtain ⟨_, _, x, _, _⟩ := app_inv r
    exact ⟨_, _, p, x⟩
  readyArgument := by
    rintro c f a ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, _, sa⟩ := st.of_app
    refine ⟨S, G, ag, ⟨_, sa⟩, fun q => ?_⟩
    obtain ⟨_, _, p, r⟩ := h q
    obtain ⟨_, _, rfl, _, p⟩ := p.of_app
    obtain ⟨_, _, _, x, _⟩ := app_inv r
    exact ⟨_, _, p, x⟩
  readyLam := by
    rintro c D b ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, sD, _⟩ := st.of_lam
    refine ⟨S, G, ag, ⟨_, sD⟩, fun q => ?_⟩
    obtain ⟨_, _, p, r⟩ := h q
    obtain ⟨_, _, rfl, p, _⟩ := p.of_lam
    obtain ⟨_, _, x, _⟩ := lam_inv r
    exact ⟨_, _, p, x⟩
  readyPi := by
    rintro c D b ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, sD, _⟩ := st.of_pi
    refine ⟨S, G, ag, ⟨_, sD⟩, fun q => ?_⟩
    obtain ⟨_, _, p, r⟩ := h q
    obtain ⟨_, _, rfl, p, _⟩ := p.of_pi
    obtain ⟨_, _, x, _⟩ := pi_inv r
    exact ⟨_, _, p, x⟩
  readyLamBody := by
    rintro c L D b lD lb hD ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, sD, sb⟩ := st.of_lam
    have so := sb.open (D := D) lb rfl
    by_cases q : c = 1
    · obtain ⟨l, t⟩ := hD q
      obtain ⟨_, _, i, j, k⟩ := (t S G ag ⟨_, sD⟩ fun q => absurd rfl q).has
      cases j
      obtain rfl := i.unique sD
      exact ⟨_, _, ag.push sw lD sD k, ⟨_, so⟩, fun n => absurd q n⟩
    · obtain ⟨_, _, p, r⟩ := h q
      obtain rfl := p.unique (.lam sD sb)
      obtain ⟨_, _, x, z, _⟩ := lam_inv r
      exact ⟨_, _, ag.push sw lD sD x, ⟨_, so⟩, fun _ => ⟨_, _, so, z⟩⟩
  readyPiBody := by
    rintro c L D b lD lb hD ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, rfl, sD, sb⟩ := st.of_pi
    have so := sb.open (D := D) lb rfl
    by_cases q : c = 1
    · obtain ⟨l, t⟩ := hD q
      obtain ⟨_, _, i, j, k⟩ := (t S G ag ⟨_, sD⟩ fun q => absurd rfl q).has
      cases j
      obtain rfl := i.unique sD
      exact ⟨_, _, ag.push sw lD sD k, ⟨_, so⟩, fun n => absurd q n⟩
    · obtain ⟨_, _, p, r⟩ := h q
      obtain rfl := p.unique (.pi sD sb)
      obtain ⟨_, _, x, z⟩ := pi_inv r
      exact ⟨_, _, ag.push sw lD sD x, ⟨_, so⟩, fun _ => ⟨_, _, so, z⟩⟩
  readyLet := by
    rintro D v b ⟨S, G, ag, ⟨_, st⟩, _⟩
    obtain ⟨_, _, _, rfl, sD, sv, _⟩ := st.of_let
    exact ⟨⟨S, G, ag, ⟨_, sD⟩, fun q => absurd rfl q⟩, ⟨S, G, ag, ⟨_, sv⟩, fun q => absurd rfl q⟩⟩
  readyLetBody := by
    rintro c D v b ⟨S, G, ag, ⟨_, st⟩, h⟩
    obtain ⟨_, _, _, rfl, _, sv, sb⟩ := st.of_let
    refine ⟨S, G, ag, ⟨_, sv.fill sb rfl⟩, fun q => ?_⟩
    obtain ⟨_, _, p, r⟩ := h q
    obtain ⟨_, _, _, rfl, _, pv, pb⟩ := p.of_let
    obtain ⟨_, _, _, z⟩ := let_inv r
    exact ⟨_, _, pv.fill pb rfl, z⟩
  readyTerm := by
    rintro c t A ⟨S, G, ag, st, h⟩ ty
    obtain ⟨x, B, p, _, r⟩ := (ty S G ag st h).has
    exact ⟨S, G, ag, st, fun _ => ⟨x, B, p, r⟩⟩
  readyType := by
    rintro c t A ⟨S, G, ag, st, h⟩ ty
    obtain ⟨l, x, B, p, _, r⟩ := (ty S G ag st h).type
    exact ⟨S, G, ag, ⟨x, p⟩, fun _ => ⟨x, B, p, r⟩⟩
  readyPlain := by
    rintro c t q ⟨S, G, ag, st, h⟩
    exact ⟨S, G, ag, st, fun _ => h q⟩
  able := by
    rintro t ⟨S, G, ag, _, h⟩
    obtain ⟨x, A, v, k⟩ := h (by decide)
    exact e.able ▸ ⟨S, G, x, A, ag, v, k⟩
  ableReady := by
    intro t h
    rw [e.able] at h
    obtain ⟨S, G, x, A, ag, v, k⟩ := h
    exact ⟨S, G, ag, ⟨x, v⟩, fun _ => ⟨x, A, v, k⟩⟩
  ableBoth := by
    rintro a b ⟨S, G, ag, ⟨x, A, v, k⟩, ⟨y, B, w, q⟩⟩
    exact ⟨e.able ▸ ⟨S, G, x, A, ag, v, k⟩, e.able ▸ ⟨S, G, y, B, ag, w, q⟩⟩
  both a b := ∃ S G, Standing W us S G ∧ Typable W us S G a ∧ Typable W us S G b
  bothLet := by
    rintro D v b D' l ⟨S, G, ag, ⟨_, st⟩, _⟩ hD hv
    obtain ⟨_, _, _, rfl, sD, sv, _⟩ := st.of_let
    obtain ⟨x, X, p, _, r⟩ := (hD S G ag ⟨_, sD⟩ fun q => absurd rfl q).has
    obtain ⟨_, y, Y, p', _, r'⟩ := (hv S G ag ⟨_, sv⟩ fun q => absurd rfl q).type
    exact ⟨S, G, ag, ⟨_, _, p', r'⟩, ⟨_, _, p, r⟩⟩
  bothApp := by
    rintro f a D b D' ⟨S, G, ag, ⟨_, st⟩, _⟩ hf ha
    obtain ⟨_, _, rfl, sf, sa⟩ := st.of_app
    obtain ⟨_, x, X, p, _, r⟩ := (hf S G ag ⟨_, sf⟩ fun q => absurd rfl q).type
    obtain ⟨_, y, Y, p', _, r'⟩ := (ha S G ag ⟨_, sa⟩ fun q => absurd rfl q).type
    obtain ⟨_, _, rfl, sD, _⟩ := p.of_pi
    obtain ⟨_, _, k, _⟩ := pi_inv r
    exact ⟨S, G, ag, ⟨_, _, p', r'⟩, ⟨_, _, sD, k⟩⟩

theorem typed_free {c n A} : TypedAt W us c (.free n A) A := by
  intro S G ag st _
  obtain ⟨_, st⟩ := st
  cases st with
  | free q =>
    obtain ⟨_, B, l, x, y, z⟩ := ag.1 q
    exact ⟨.free ag.1 q, l, _, _, y, .sort l, z⟩

theorem typed_sort {c l} (h : l.Scoped us) : TypedAt W us c (.sort l) (.sort (.succ l)) :=
  fun _ _ _ _ _ => ⟨.sort h, _, _, _, .sort _, .sort _, .sort h⟩

/-- The facts about the state that `infer` needs. The loader and the checks of a declaration must
make them true. No proof of that is here. -/
structure Tidy {R : Setting} (T : Typing R) (us : List Nat) : Prop where
  declares : ∀ {s}, R.good s → Declares T us s
  active : ∀ {s}, R.good s → ∀ m : Nat, s.array "activeLevel" m = s.scalar "currentDeclaration" → m ∈ us
  cacheChecked : ∀ {s}, R.good s → TypeCache T "inferChecked" 1 s
  cachePlain : ∀ {s}, R.good s → TypeCache T "inferPlain" 0 s
  noteChecked : ∀ {s i}, R.good s → TypeCache T "inferChecked" 1 (noted s "inferChecked" i) →
    R.good (noted s "inferChecked" i)
  notePlain : ∀ {s i}, R.good s → TypeCache T "inferPlain" 0 (noted s "inferPlain" i) →
    R.good (noted s "inferPlain" i)

theorem judging (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting)
    (e : Meant W us R) (ty : Tidy (typing sw inj uniq cons R e) us) :
    Judging (typing sw inj uniq cons R e) us where
  free := typed_free
  sort := typed_sort
  checked := fun h S G ag st _ => h S G ag st fun q => absurd rfl q
  plain := fun c1 h S G ag st ht => h S G ag st fun _ => ht (by decide)
  declares := ty.declares
  active := ty.active
  cacheChecked := ty.cacheChecked
  cachePlain := ty.cachePlain
  noteChecked := ty.noteChecked
  notePlain := ty.notePlain

/-- When the real function `infer` accepts a closed term, the typed theory gives the term the type
in the result. The functions in `Unproven` must be correct, and the state must be `Tidy`. -/
theorem infer_sound (sw : Sealed W) (inj : Injective W us) (uniq : Unique W us)
    (cons : Conservative W us) (R : Setting)
    (e : Meant W us R) (ty : Tidy (typing sw inj uniq cons R e) us)
    (un : Unproven (typing sw inj uniq cons R e)) {n s i t x} (w : Inv R s) (df : Defines R s)
    (hd : Holds s i t) (cl : Closes t) (st : Sees (fun _ => none) 0 t x) :
    Runs Kernel.program n "infer" [i, 1] s fun _ u => ∃ T A, Holds u (u.scalar "result") T ∧
      Sees (fun _ => none) 0 T A ∧ Judge W us [] (typed x A) := by
  have all := checks (e.rel ▸ reduces_equal sw inj)
    (fun c i {_ _} h => by rw [e.rel] at h ⊢; exact h.proj sw cons c i) _ (judging sw inj uniq cons R e ty) un n
  refine all.others.infer (c := 1) (Q := fun _ u => ∃ T A, Holds u (u.scalar "result") T ∧
    Sees (fun _ => none) 0 T A ∧ Judge W us [] (typed x A)) w df hd cl
    ⟨_, _, empty_standing, ⟨_, st⟩, fun q => absurd rfl q⟩ fun u T _ _ hu ru _ => ?_
  obtain ⟨y, A, p, q, r⟩ := (ru _ _ empty_standing ⟨_, st⟩ fun q => absurd rfl q).has
  obtain rfl := p.unique st
  exact ⟨T, A, hu, q, r⟩

end Lanoda.Shell
