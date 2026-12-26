import Lanoda.Shell.Delta
import Lanoda.Shell.Units
import Lanoda.Shell.Records
import Lanoda.Shell.Fields
import Lanoda.Shell.Literals
import Lanoda.Shell.Numbering
/-! The main theorem about `infer`, with the conditions that remain. -/
namespace Lanoda.Shell
open Kernel

/-- The functions that `delta_step` calls are correct when all functions are correct with less fuel. -/
theorem stepping_of {R : Setting} {T : Typing R} (E : Equality T) {n}
    (ih : ∀ m < n, Correct R (Checks T) m) : ∀ k < n, Stepping T k := by
  have eq : ∀ m < n, EqualSpec T m := fun m q => (ih m q).others.equal
  have binders : ∀ k < n, BindersSpec T k := fun k hk =>
    equal_binders_step E.comparing E.congruent E.abstracts fun l hl => eq l (Nat.lt_trans hl hk)
  exact fun k hk =>
    ⟨fun l hl => (ih l (Nat.lt_of_le_of_lt hl hk)).core,
      quick_equal_step E.comparing E.congruent E.classified fun l hl => binders l (Nat.lt_trans hl hk),
      equal_arguments_step E.congruent fun l hl => eq l (Nat.lt_trans hl hk)⟩

/-- `delta_equal` is correct when the smaller calls are correct. -/
theorem delta_of {R : Setting} {T : Typing R} (rr : Reduces R.rel) (E : Equality T) (N : Naturals T)
    (hn : ∀ n, (∀ m < n, Correct R (Checks T) m) → StepSpec R "reduce_natural" [] n) (n)
    (ih : ∀ m < n, Correct R (Checks T) m) : DeltaSpec T n :=
  @delta_equal_step R T n rr E.comparing E.congruent E.follows E.classified N (stepping_of E ih)
    (fun m q => (ih m q).others.equal) fun k hk => hn k fun l hl => ih l (Nat.lt_trans hl hk)

/-- `same_projection` is correct when the smaller calls are correct. -/
theorem projection_of {R : Setting} {T : Typing R} (rr : Reduces R.rel) (E : Equality T) (A : RecordRule T)
    (pj : ∀ s, R.good s → Projects R s) (hx : ∀ n, TextSpec R n) (n)
    (ih : ∀ m < n, Correct R (Checks T) m) : TrySpec T "same_projection" n :=
  @same_projection_step R T n rr E.comparing E.congruent E.follows E.classified A pj
    (fun k hk => ⟨fun l hl => stepping_of E ih l (Nat.lt_trans hl hk),
      fun l hl => (ih l (Nat.lt_trans hl hk)).full, fun l _ => hx l,
      fun l hl => (ih l (Nat.lt_trans hl hk)).others.equal⟩) fun m q => (ih m q).others.equal

open Lanoda.Full Lanoda.Full.Form

variable {W : World} {us : List Nat}

/-- The functions that have no proof yet and that matter for terms without strings. Each
one can use the others with less fuel. `structures` is only about the constructors in
`Hidden`, and `prompt` is only about the families with a field that has no projection. -/
structure Open {R : Setting} (T : Typing R) (whole : Int → Prop) : Prop where
  projects : ∀ s, R.good s → Projects R s
  prompt : ∀ n, (∀ m < n, Correct R (Checks T) m) → PromptSpec T whole n
  structures : ∀ n, (∀ m < n, Correct R (Checks T) m) → HiddenSpec T whole n

theorem Open.unproven {sw : Sealed W} {inj : Injective W us} {uniq : Unique W us}
    {cons : Conservative W us} {R : Setting} {e : Meant W us R}
    (o : Open (typing sw inj uniq cons R e) (AllFields W)) (E : Equality (typing sw inj uniq cons R e))
    (N : Naturals (typing sw inj uniq cons R e)) (U : UnitRule (typing sw inj uniq cons R e))
    (A : RecordRule (typing sw inj uniq cons R e)) (X : EtaRule (typing sw inj uniq cons R e) (AllFields W))
    (Y : FieldRule (typing sw inj uniq cons R e) (AllFields W) us) (J : Judging (typing sw inj uniq cons R e) us)
    (C : RecursorRule R) (Z : SingleRule (typing sw inj uniq cons R e))
    (V : StructureRule (typing sw inj uniq cons R e) (AllFields W)) (K : Quotients R) (M : Counting R) (B : Reckoner R)
    (I : ∀ n, NumeralSpec (typing sw inj uniq cons R e) n) :
    Unproven (typing sw inj uniq cons R e) :=
  ⟨o.projects, string_constructor_step (typing_mute R e),
    fun n ih => reduce_recursor_step (e.rel ▸ reduces_equal sw inj) C (fun k hk => reduce_quotient_step (e.rel ▸ reduces_equal sw inj) C.argument K fun j hj => (ih j (by omega)).full)
      (fun k hk => singleton_major_step C.toFamilies Z (fun j hj => (ih j (by omega)).others.infer)
        (fun j hj => (ih j (by omega)).full) fun j hj => (ih j (by omega)).others.equal)
      (fun k hk => by
        intro s i t c Q _ w df hd cl ab k8 vi h
        by_cases q : Wholly (AllFields W) s c
        · exact structure_major_step C.toFamilies V (fun j hj => (ih j (by omega)).others.infer)
            (fun j hj => (ih j (by omega)).full) q w df hd cl ab k8 vi h
        · obtain ⟨F, q⟩ := Classical.not_forall.1 q
          exact structure_major_stop C.toFamilies (fun j hj => (ih j (by omega)).others.infer)
            (fun j hj => (ih j (by omega)).full) (fun j hj => o.prompt j fun l hl => ih l (by omega))
            ⟨F, Classical.not_imp.1 q⟩ w df hd cl ab k8 vi h)
      (fun k _ => natural_constructor_step M k)
      (fun k _ => string_constructor_step (typing_mute R e) k) (fun k hk => (ih k hk).full),
    fun n ih => reduce_natural_step B fun k hk => (ih k hk).full,
    equal_of E ⟨delta_of (e.rel ▸ reduces_equal sw inj) E N (fun n ih => reduce_natural_step B fun k hk => (ih k hk).full), projection_of (e.rel ▸ reduces_equal sw inj) E A o.projects (string_constructor_step (typing_mute R e)),
      fun n ih => structure_eta_step E.proofs X (o.structures n ih) (fun k hk => (ih k hk).others.infer)
        fun k hk => (ih k hk).others.equal,
      fun n _ => string_equal_step sw inj uniq cons R e n,
      fun n ih => unit_equal_step E.proofs U (fun k hk => (ih k hk).others.infer)
        (fun k hk => (ih k hk).full) fun k hk => (ih k hk).others.equal⟩,
    fun n ih => by
      intro z s i t c Q _ wz paid zn dz hd tag cl rd h
      exact infer_projection_step E.comparing J Y (fun k hk => (ih k hk).others.infer)
        (fun k hk => (ih k hk).full) (fun k hk => o.prompt k fun l hl => ih l (by omega))
        trivial wz paid zn dz hd tag cl rd h,
    fun n _ => string_type_step sw inj uniq cons R e n, fun n _ => I n⟩

/-- The functions `infer`, `infer_sort`, `equal`, and `reduce_full` are correct. -/
theorem checker_correct (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (ty : Tidy (typing sw inj uniq cons R e) us) (k : Maintains W us R)
    (un : HasUnits W us R) (rc : HasRecords W us R) (hh : HasHidden W us R) (cp : Computes R) (sg : HasSingles W us R)
    (qt : Quotients R)
    {nat : Nat} (nu : Numbering W R nat) (ca : Calculates W us R nat)
    (o : Open (typing sw inj uniq cons R e) (AllFields W)) (n : Nat) :
    Correct R (Checks (typing sw inj uniq cons R e)) n :=
  checks (e.rel ▸ reduces_equal sw inj)
    (fun c i {_ _} h => by rw [e.rel] at h ⊢; exact h.proj sw cons c i) _ (judging sw inj uniq cons R e ty)
    (o.unproven (typing_equality sw lw inj uniq cons R e k)
      (typing_naturals sw lw inj uniq cons R e k nu) (typing_units sw lw inj uniq cons R e un)
      (typing_records sw lw inj uniq cons R e) (typing_eta sw lw inj uniq cons R e rc)
      (typing_fields sw inj uniq cons R e rc hh) (judging sw inj uniq cons R e ty)
      (typing_recursors sw inj cons R e cp) (typing_single sw inj uniq cons R e sg)
      (typing_structure sw inj uniq cons R e rc) qt (typing_counting sw lw uniq R e nu)
      (typing_reckoner sw lw inj uniq R e nu ca)
      (numeral_step sw lw inj uniq cons R e nu)) n

/-- `infer_sound` without the condition that `equal` is correct. The functions in `Open` must be
correct, and the state must have the facts in `Tidy` and `Maintains`. -/
theorem checker_sound (sw : Sealed W) (lw : Lawful W us) (inj : Injective W us)
    (uniq : Unique W us) (cons : Conservative W us) (R : Setting) (e : Meant W us R)
    (ty : Tidy (typing sw inj uniq cons R e) us) (k : Maintains W us R)
    (un : HasUnits W us R) (rc : HasRecords W us R) (hh : HasHidden W us R) (cp : Computes R) (sg : HasSingles W us R)
    (qt : Quotients R)
    {nat : Nat} (nu : Numbering W R nat) (ca : Calculates W us R nat)
    (o : Open (typing sw inj uniq cons R e) (AllFields W)) {n s i t x} (w : Inv R s) (df : Defines R s)
    (hd : Holds s i t) (cl : Closes t) (st : Sees (fun _ => none) 0 t x) :
    Runs Kernel.program n "infer" [i, 1] s fun _ u => ∃ T A, Holds u (u.scalar "result") T ∧
      Sees (fun _ => none) 0 T A ∧ Judge W us [] (typed x A) :=
  infer_sound sw inj uniq cons R e ty
    (o.unproven (typing_equality sw lw inj uniq cons R e k)
      (typing_naturals sw lw inj uniq cons R e k nu) (typing_units sw lw inj uniq cons R e un)
      (typing_records sw lw inj uniq cons R e) (typing_eta sw lw inj uniq cons R e rc)
      (typing_fields sw inj uniq cons R e rc hh) (judging sw inj uniq cons R e ty)
      (typing_recursors sw inj cons R e cp) (typing_single sw inj uniq cons R e sg)
      (typing_structure sw inj uniq cons R e rc) qt (typing_counting sw lw uniq R e nu)
      (typing_reckoner sw lw inj uniq R e nu ca)
      (numeral_step sw lw inj uniq cons R e nu)) w df hd cl st

end Lanoda.Shell
