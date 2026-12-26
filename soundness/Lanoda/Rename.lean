import Lanoda.Meta
/-! A change of the numbers of the variables keeps each judgement of the typed theory. -/
namespace Lanoda

/-- The renaming `f` below `k` binders. -/
def under (k : Nat) (f : Nat → Nat) (i : Nat) : Nat := if i < k then i else f (i - k) + k

def Expr.ren : Expr → (Nat → Nat) → Expr
  | .bvar i, f => .bvar (f i)
  | .sort l, _ => .sort l
  | .const c ls, _ => .const c ls
  | .app g a, f => .app (g.ren f) (a.ren f)
  | .lam d b, f => .lam (d.ren f) (b.ren (under 1 f))
  | .pi d b, f => .pi (d.ren f) (b.ren (under 1 f))
  | .letE t b v, f => .letE (t.ren f) (b.ren (under 1 f)) (v.ren f)
  | .proj c i e, f => .proj c i (e.ren f)

theorem under_under (k f) : under 1 (under k f) = under (k + 1) f := by
  funext i
  simp only [under]
  by_cases h : i < 1
  · simp [h, show i < k + 1 by omega]
  · by_cases g : i - 1 < k
    · simp only [h, g, show i < k + 1 by omega, ite_true, ite_false]; omega
    · simp only [h, g, show ¬i < k + 1 by omega, ite_false, show i - 1 - k = i - (k + 1) by omega]
      omega

theorem under_zero (f) : under 0 f = f := by funext i; simp [under]

theorem under_comp (f g) : (fun i => under 1 g (under 1 f i)) = under 1 fun i => g (f i) := by
  funext i
  simp only [under]
  by_cases h : i < 1
  · simp [h]
  · simp [h]

theorem Expr.ren_ren (e : Expr) : ∀ f g, (e.ren f).ren g = e.ren fun i => g (f i) := by
  induction e with
  | bvar | sort | const => intros; rfl
  | app _ _ x y => intro f g; simp only [Expr.ren, x, y]
  | proj _ _ _ x => intro f g; simp only [Expr.ren, x]
  | lam _ _ x y | pi _ _ x y => intro f g; simp only [Expr.ren, x, y, under_comp]
  | letE _ _ _ x y z => intro f g; simp only [Expr.ren, x, y, z, under_comp]

theorem Expr.lift_ren (e : Expr) (n) : ∀ k, e.lift n k = e.ren (under k (· + n)) := by
  induction e with
  | bvar i =>
    intro k; simp only [Expr.lift, Expr.ren, under]
    split
    · rfl
    · congr 1; omega
  | sort | const => intros; rfl
  | app _ _ x y => intro k; simp only [Expr.lift, Expr.ren, x, y]
  | proj _ _ _ x => intro k; simp only [Expr.lift, Expr.ren, x]
  | lam _ _ x y | pi _ _ x y => intro k; simp only [Expr.lift, Expr.ren, x, y, under_under]
  | letE _ _ _ x y z => intro k; simp only [Expr.lift, Expr.ren, x, y, z, under_under]

/-- A lift at the bottom goes past a renaming. -/
theorem Expr.lift_under (e : Expr) (n f) : (e.lift n 0).ren (under n f) = (e.ren f).lift n 0 := by
  rw [Expr.lift_ren, Expr.lift_ren, Expr.ren_ren, Expr.ren_ren]
  congr 1; funext i
  simp [under]
  intro h; omega

theorem Expr.subst_ren (e a : Expr) (f) : ∀ k,
    (e.subst a k).ren (under k f) = (e.ren (under (k + 1) f)).subst (a.ren f) k := by
  induction e with
  | bvar i =>
    intro k
    by_cases h : i < k
    · simp [Expr.subst, Expr.ren, under, h, show i < k + 1 by omega]
    · by_cases g : i = k
      · subst g
        simp only [Expr.subst, Nat.lt_irrefl, ite_false, ite_true, Expr.lift_under]
        simp [Expr.ren, under, Expr.subst]
      · simp only [Expr.subst, h, g, ite_false, Expr.ren, under, show ¬i - 1 < k by omega,
          show ¬i < k + 1 by omega, show i - 1 - k = i - (k + 1) by omega]
        rw [if_neg (by omega), if_neg (by omega)]
        congr 1
  | sort | const => intros; rfl
  | app _ _ x y => intro k; simp only [Expr.subst, Expr.ren, x, y]
  | proj _ _ _ x => intro k; simp only [Expr.subst, Expr.ren, x]
  | lam _ _ x y | pi _ _ x y => intro k; simp only [Expr.subst, Expr.ren, x, y, under_under]
  | letE _ _ _ x y z => intro k; simp only [Expr.subst, Expr.ren, x, y, z, under_under]

theorem Expr.fixed (e : Expr) : ∀ {k f}, e.lift 1 k = e → (∀ i < k, f i = i) → e.ren f = e := by
  have deep : ∀ {k : Nat} {f : Nat → Nat}, (∀ i < k, f i = i) → ∀ i < k + 1, under 1 f i = i := by
    intro k f h i hi
    simp only [under]
    split
    · rfl
    · rw [h _ (by omega)]; omega
  induction e with
  | bvar i =>
    intro k f h g
    simp only [Expr.lift] at h
    split at h
    · simp only [Expr.ren]; rw [g i (by assumption)]
    · simp at h
  | sort | const => intros; rfl
  | app _ _ x y => intro k f h g; simp only [Expr.lift, Expr.app.injEq] at h; simp [Expr.ren, x h.1 g, y h.2 g]
  | proj _ _ _ x => intro k f h g; simp only [Expr.lift, Expr.proj.injEq, true_and] at h; simp [Expr.ren, x h g]
  | lam _ _ x y =>
    intro k f h g; simp only [Expr.lift, Expr.lam.injEq] at h; simp [Expr.ren, x h.1 g, y h.2 (deep g)]
  | pi _ _ x y =>
    intro k f h g; simp only [Expr.lift, Expr.pi.injEq] at h; simp [Expr.ren, x h.1 g, y h.2 (deep g)]
  | letE _ _ _ x y z =>
    intro k f h g; simp only [Expr.lift, Expr.letE.injEq] at h
    simp [Expr.ren, x h.1 g, y h.2.1 (deep g), z h.2.2 g]

namespace Full
open Form

theorem Shut.ren {e} (h : Shut e) (f) : e.ren f = e := e.fixed (h 1 0) fun _ q => by omega

def Form.ren (f : Nat → Nat) : Form → Form
  | typed e A => typed (e.ren f) (A.ren f)
  | same a b A => same (a.ren f) (b.ren f) (A.ren f)

/-- The renaming `f` sends each variable of `G` to a variable of `H` with the same type. -/
def Renames (f : Nat → Nat) (G H : List Expr) : Prop := ∀ {i A}, G[i]? = some A →
  ∃ B, H[f i]? = some B ∧ B.lift (f i + 1) 0 = (A.lift (i + 1) 0).ren f

theorem Renames.under {f G H} (r : Renames f G H) (A) : Renames (under 1 f) (A :: G) (A.ren f :: H) := by
  intro i B q
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at q
    subst q
    exact ⟨A.ren f, by simp [Lanoda.under], by simpa [Lanoda.under] using (Expr.lift_under A 1 f).symm⟩
  | succ i =>
    simp only [List.getElem?_cons_succ] at q
    obtain ⟨C, x, y⟩ := r q
    refine ⟨C, by simpa [Lanoda.under] using x, ?_⟩
    simp only [Lanoda.under, Nat.not_lt_zero, show ¬i + 1 < 1 by omega, ite_false, Nat.add_sub_cancel]
    rw [← Expr.lift_merge C (f i + 1) 1 0 0 (by omega) (by omega), y,
      ← Expr.lift_merge B (i + 1) 1 0 0 (by omega) (by omega)]
    exact (Expr.lift_under _ 1 f).symm

theorem Renames.comp {f g G H K} (r : Renames f G H) (q : Renames g H K) :
    Renames (fun i => g (f i)) G K := by
  intro i A h
  obtain ⟨B, x, y⟩ := r h
  obtain ⟨C, z, w⟩ := q x
  exact ⟨C, z, by rw [w, y, Expr.ren_ren]⟩

variable {W : World} {us : List Nat}

theorem top_ren (B a : Expr) (f) : (B.subst a 0).ren f = (B.ren (under 1 f)).subst (a.ren f) 0 := by
  have := Expr.subst_ren B a f 0
  rwa [under_zero] at this

/-- A renaming of the parts of an application. -/
theorem ren_apps (h : Expr) (as : List Expr) (f) : (apps h as).ren f = apps (h.ren f) (as.map (·.ren f)) := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => simp only [apps, ih, List.map_cons, Expr.ren]

theorem Peel.ren {T as B} (h : Peel T as B) (f) : Peel (T.ren f) (as.map (·.ren f)) (B.ren f) := by
  induction h with
  | nil => exact .nil
  | cons _ ih => rw [top_ren] at ih; exact .cons ih

/-- A renaming keeps each judgement. -/
theorem Judge.ren (sw : Sealed W) {G J} (h : Judge W us G J) : ∀ {f H}, Renames f G H →
    Judge W us H (J.ren f) := by
  induction h with
  | @bvar G i A q =>
    intro f H s
    obtain ⟨B, x, y⟩ := s q
    have := Judge.bvar (W := W) (us := us) x
    rwa [y] at this
  | sort x => intro f H s; exact .sort x
  | const x y z =>
    intro f H s
    simp only [Form.ren, Expr.ren, ((sw.constant x).inst _).ren]
    exact .const x y z
  | app _ _ x y => intro f H s; simp only [Form.ren, top_ren]; exact .app (x s) (y s)
  | lam _ _ x y => intro f H s; exact .lam (x s) (y (s.under _))
  | pi _ _ x y => intro f H s; exact .pi (x s) (y (s.under _))
  | letE _ _ _ x y z =>
    intro f H s
    have := z s
    simp only [Form.ren, top_ren] at this
    exact .letE (x s) (y s) this
  | conv _ _ x y => intro f H s; exact .conv (x s) (y s)
  | refl _ x => intro f H s; exact .refl (x s)
  | symm _ x => intro f H s; exact .symm (x s)
  | trans _ _ x y => intro f H s; exact .trans (x s) (y s)
  | sameSort x y z => intro f H s; exact .sameSort x y z
  | sameConst x y z a b =>
    intro f H s
    simp only [Form.ren, Expr.ren, ((sw.constant x).inst _).ren]
    exact .sameConst x y z a b
  | sameApp _ _ x y => intro f H s; simp only [Form.ren, top_ren]; exact .sameApp (x s) (y s)
  | sameLam _ _ x y => intro f H s; exact .sameLam (x s) (y (s.under _))
  | samePi _ _ x y => intro f H s; exact .samePi (x s) (y (s.under _))
  | sameConv _ _ x y => intro f H s; exact .sameConv (x s) (y s)
  | beta _ _ x y => intro f H s; simp only [Form.ren, top_ren]; exact .beta (x (s.under _)) (y s)
  | zeta _ _ _ x y z =>
    intro f H s
    have := z s
    simp only [Form.ren, top_ren] at this ⊢
    exact .zeta (x s) (y s) this
  | @eta G e A B _ x =>
    intro f H s
    have := Judge.eta (x s)
    rw [← Expr.lift_under e 1 f] at this
    simpa [Form.ren, Expr.ren, under] using this
  | irrelevant _ _ _ x y z => intro f H s; exact .irrelevant (x s) (y s) (z s)
  | @proj G c i S T ls ps e B h q0 l1 l2 l3 _ p ih =>
    intro f H s
    refine .proj (ps := ps.map (·.ren f)) h q0 l1 l2 (by simpa using l3) (by simpa [Form.ren, ren_apps, Expr.ren] using ih s) ?_
    have := p.ren f
    rwa [((sw.shape h q0).inst _).ren, List.map_append] at this
  | @sameProj G c i S T ls ps e e' B h q0 l1 l2 l3 _ p ih =>
    intro f H s
    refine .sameProj (ps := ps.map (·.ren f)) h q0 l1 l2 (by simpa using l3) (by simpa [Form.ren, ren_apps, Expr.ren] using ih s) ?_
    have := p.ren f
    rwa [((sw.shape h q0).inst _).ren, List.map_append] at this
  | @field G c i S T ls ps as x B h q0 l1 l2 l3 n q _ p ih =>
    intro f H s
    have := p.ren f
    rw [((sw.shape h q0).inst _).ren, List.map_append] at this
    simp only [Form.ren, Expr.ren, ren_apps, List.map_append] at this ih ⊢
    exact .field (a := x.ren f) (ps := ps.map (·.ren f)) (as := as.map (·.ren f)) h q0 l1 l2 (by simpa using l3) (by simpa using n) (by simp [q]) (ih s) (by simpa [ren_apps, Expr.ren] using this)
  | @record G c S ls ps e h q0 l1 l2 l3 _ ih =>
    intro f H s
    have := Judge.record (ps := ps.map (·.ren f)) h q0 l1 l2 (by simpa using l3) (by simpa [Form.ren, ren_apps, Expr.ren] using ih s)
    simpa [Form.ren, ren_apps, Expr.ren, List.map_append, Function.comp_def] using this
  | rule x y z =>
    intro f H s
    obtain ⟨a, b, c⟩ := sw.rule x
    simp only [Form.ren, (a.inst _).ren, (b.inst _).ren, (c.inst _).ren]
    exact .rule x y z

theorem Types.ren (sw : Sealed W) {G A B} (h : Types W us G A B) {f H} (r : Renames f G H) :
    Types W us H (A.ren f) (B.ren f) := by
  induction h with
  | refl => exact .refl _
  | step _ s ih => exact .step ih (s.ren sw r)

end Full
end Lanoda
