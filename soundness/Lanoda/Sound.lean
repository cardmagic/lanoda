import Lanoda.Model
namespace Lanoda

theorem Level.scoped_sound {us} : ∀ {l : Level}, l.scoped us = true → l.Scoped us
  | .zero, _ => trivial
  | .succ a, h => scoped_sound (l := a) h
  | .max a b, h => by
    simp only [Level.scoped, Bool.and_eq_true] at h; exact ⟨scoped_sound h.1, scoped_sound h.2⟩
  | .imax a b, h => by
    simp only [Level.scoped, Bool.and_eq_true] at h; exact ⟨scoped_sound h.1, scoped_sound h.2⟩
  | .param n, h => by simpa [Level.scoped, Level.Scoped] using h

theorem sameLevels_sound (t : LevelTest) :
    ∀ {as bs}, sameLevels t as bs = true → LevelsEquiv as bs
  | [], [], _ => .nil
  | a :: as, b :: bs, h => by
    simp only [sameLevels, Bool.and_eq_true] at h
    exact .cons (t.sound _ _ h.1) (sameLevels_sound t h.2)
  | [], _ :: _, h => by simp [sameLevels] at h
  | _ :: _, [], h => by simp [sameLevels] at h

theorem whnf_sound {E : Env} : ∀ {n e r}, whnf E n e = some r → Conv E e r := by
  intro n
  induction n with
  | zero => intro e r h; simp [whnf] at h
  | succ n ih =>
    intro e r h
    cases e with
    | letE t b v => rw [whnf] at h; exact .trans (.zeta ..) (ih h)
    | const c ls =>
      rw [whnf] at h
      split at h
      · next ps A v hc => exact .trans (.delta ls hc rfl) (ih h)
      · cases h; exact .refl _
    | app f a =>
      rw [whnf] at h
      split at h
      · cases h
      · next d b hf => exact .trans (.app (ih hf) (.refl _)) (.trans (.beta ..) (ih h))
      · next g _ hf => cases h; exact .app (ih hf) (.refl _)
    | _ => simp only [whnf, Option.some.injEq] at h; subst h; exact .refl _

theorem defeq_sound {t : LevelTest} {E : Env} :
    ∀ {n a b}, defeq t E n a b = some true → Conv E a b := by
  intro n
  induction n with
  | zero => intro a b h; simp [defeq] at h
  | succ n ih =>
    intro a b h
    rw [defeq] at h
    split at h
    · next hab => subst hab; exact .refl _
    split at h
    · next x y hx hy =>
      suffices hxy : Conv E x y from .trans (whnf_sound hx) (.trans hxy (.symm (whnf_sound hy)))
      split at h
      · next hxy => subst hxy; exact .refl _
      split at h
      · exact .sort (t.sound _ _ (by simpa using h))
      · simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        exact .const _ (sameLevels_sound t h)
      all_goals first
        | (split at h
           · next hf => first
              | exact .app (ih hf) (ih h)
              | exact .lam (ih hf) (ih h)
              | exact .pi (ih hf) (ih h)
           · next hn => exact absurd h hn)
        | cases h
    · cases h

theorem bind_whnf {t E us n G e r} (ih : ∀ {G e T}, infer t E us n G e = some T → HasType E us G e T)
    (h : (infer t E us n G e).bind (whnf E n) = some r) : HasType E us G e r := by
  obtain ⟨T, hT, hr⟩ := Option.bind_eq_some_iff.1 h
  exact .conv (ih hT) (whnf_sound hr)

theorem infer_sound {t : LevelTest} {E : Env} {us : List Nat} :
    ∀ {n G e T}, infer t E us n G e = some T → HasType E us G e T := by
  intro n
  induction n with
  | zero => intro G e T h; simp [infer] at h
  | succ n ih =>
    intro G e T h
    cases e with
    | proj c i e => simp [infer] at h
    | bvar i =>
      simp only [infer, Option.map_eq_some_iff] at h
      obtain ⟨A, hA, rfl⟩ := h
      exact .bvar hA
    | sort l =>
      simp only [infer] at h
      split at h
      · next hl => cases h; exact .sort (Level.scoped_sound hl)
      · cases h
    | const c ls =>
      simp only [infer] at h
      split at h
      · next k hk =>
        split at h
        · next hl =>
          cases h
          exact .const hk hl.1 fun l m => Level.scoped_sound (List.all_eq_true.1 hl.2 l m)
        · cases h
      · cases h
    | app f a =>
      simp only [infer] at h
      split at h
      · next A B hf =>
        split at h
        · next A' ha =>
          split at h
          · next hd => cases h; exact .app (bind_whnf ih hf) (.conv (ih ha) (defeq_sound hd))
          · cases h
        · cases h
      · cases h
    | lam A b =>
      simp only [infer] at h
      split at h
      · next l hA =>
        obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .lam (bind_whnf ih hA) (ih hB)
      · cases h
    | pi A B =>
      simp only [infer] at h
      split at h
      · next l hA =>
        split at h
        · next m hB => cases h; exact .pi (bind_whnf ih hA) (bind_whnf ih hB)
        · cases h
      · cases h
    | letE A b v =>
      simp only [infer] at h
      split at h
      · next l hA =>
        split at h
        · next A' hv =>
          split at h
          · next hd => exact .letE (bind_whnf ih hA) (.conv (ih hv) (defeq_sound hd)) (ih h)
          · cases h
        · cases h
      · cases h

theorem inferSort_sound {t E us n A l} (h : inferSort t E us n A = some l) :
    HasType E us [] A (.sort l) := by
  unfold inferSort at h
  split at h
  · next m hm => cases h; exact bind_whnf infer_sound hm
  · cases h

theorem checkValue_sound {t E us n v A} (h : checkValue t E us n v A = true) :
    HasType E us [] v A := by
  unfold checkValue at h
  split at h
  · next B hB => exact .conv (infer_sound hB) (defeq_sound (by simpa using h))
  · cases h

theorem checkDecl_sound {t : LevelTest} {allowed n E d E'}
    (hE : WfEnv (fun c us A => allowed c us A = true) E)
    (h : checkDecl t allowed n E d = some E') :
    WfEnv (fun c us A => allowed c us A = true) E' := by
  cases d <;> simp only [checkDecl] at h
  case ax c us A =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hc
      obtain ⟨⟨hn, ha⟩, l, hl⟩ := hc
      cases h; exact .ax hE hn ha (inferSort_sound hl)
    · cases h
  case thm c us A v =>
    split at h
    · next l hl =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        cases h
        exact .thm hE hc.1.1 (inferSort_sound hl) (t.sound _ _ hc.1.2) (checkValue_sound hc.2)
      · cases h
    · cases h
  all_goals
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hc
      obtain ⟨⟨hn, l, hl⟩, hv⟩ := hc
      cases h
      first
        | exact .opaque hE hn (inferSort_sound hl) (checkValue_sound hv)
        | exact .defn hE hn (inferSort_sound hl) (checkValue_sound hv)
    · cases h

theorem checkAll_sound {t : LevelTest} {allowed n} : ∀ {ds E E'},
    WfEnv (fun c us A => allowed c us A = true) E →
    checkAll t allowed n E ds = some E' →
    WfEnv (fun c us A => allowed c us A = true) E'
  | [], _, _, hE, h => by cases h; exact hE
  | _ :: _, _, _, hE, h => by
    simp only [checkAll] at h
    obtain ⟨_, hd, h⟩ := Option.bind_eq_some_iff.1 h
    exact checkAll_sound (checkDecl_sound hE hd) h

end Lanoda
