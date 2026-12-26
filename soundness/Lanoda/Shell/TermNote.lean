import Lanoda.Shell.TermStore
set_option linter.unnecessarySimpa false
namespace Lanoda.Shell
open Kernel

def noteHead : Stmt := match f_note_node.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq h _))))) => h
  | _ => .skip
def noteTail : Stmt := match f_note_node.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ t))))) => t
  | _ => .skip

structure Noting (s : State) (f g : Frame) (m : Term) : Prop where
  node : g "node" = f "node"
  tag : g "tag" = f "tag"
  left : g "left" = f "left"
  right : g "right" = f "right"
  bound : g "left" ≤ 4294967295 → g "bound" = m.bound
  free : g "left" ≤ 4294967295 → g "free" = m.top
  nested : m.Scoped
  plain : (g "open" = 0 ∧ m.Plain) ∨ g "open" = 16

theorem closed_flag {s i l} (hs : Store s) (d : Den s i l) :
    (s.array "levelOpen" i = 0 ∧ Closed l) ∨ s.array "levelOpen" i = 1 := by
  have := hs.opened i
  by_cases e : s.array "levelOpen" i = 0
  · exact .inl ⟨e, closed_of_open hs d e⟩
  · exact .inr (by omega)

theorem Facts.range {s i m} (h : Facts s i m) : 0 ≤ s.array "nodeTag" i ∧ s.array "nodeTag" i < 32 :=
  ⟨h.low, h.high⟩

theorem plain_two {a b : Int} {P R : Prop} (ha : 0 ≤ a ∧ a < 32) (hb : 0 ≤ b ∧ b < 32)
    (p : a < 16 → P) (r : b < 16 → R) :
    (bits (· &&& ·) (bits (· ||| ·) a b) 16 = 0 ∧ P ∧ R) ∨
      bits (· &&& ·) (bits (· ||| ·) a b) 16 = 16 := by
  have o := or_bit ha hb
  exact (and_bit o.1).imp (fun k => ⟨k.1, p (o.2 k.2).1, r (o.2 k.2).2⟩) id

theorem wrap_nat {n : Nat} (h : n ≤ 65535) : wrap ((n : Int) - 1) = n - 1 :=
  wrap_small (by omega) (by omega)

theorem set_set {α} (f : String → α) (x a b) : set (set f x a) x b = set f x b := by
  funext y; simp only [set]; split <;> rfl

theorem Noting.of {s f g m B T O} (keep : g "node" = f "node" ∧ g "tag" = f "tag" ∧
    g "left" = f "left" ∧ g "right" = f "right") (hb : B = (m.bound : Int)) (ht : T = (m.top : Int))
    (nested : m.Scoped) (plain : O = 0 ∧ m.Plain ∨ O = 16) :
    Noting s f (set (set (set g "bound" B) "free" T) "open" O) m :=
  ⟨by simpa using keep.1, by simpa using keep.2.1, by simpa using keep.2.2.1,
    by simpa using keep.2.2.2, fun _ => by simpa using hb, fun _ => by simpa using ht, nested,
    by simpa using plain⟩

macro "noting" p:term "," q:term : tactic => `(tactic|
  (repeat' first
    | refine And.intro ?_ ?_
    | intro _
   all_goals
    exact Noting.of (by simp) (by simp only [Term.bound] <;> omega) (by simp only [Term.top] <;> omega)
      $q $p))

set_option maxHeartbeats 3000000 in
theorem note_head {n s j l r m f} (hs : Core s) (c : Cell s j l r m) (hj : f "tag" = j)
    (hl : f "left" = l) (hr : f "right" = r) (h0 : f "bound" = 0) (h1 : f "free" = 0)
    (h2 : f "open" = 0) :
    Wp program n noteHead f s fun r g t => r = .next ∧ t = s ∧ Noting s f g m := by
  simp only [noteHead, f_note_node]
  cases c with
  | app x y =>
    have fx := hs.of x
    have fy := hs.of y
    have b1 := fx.bound; have b2 := fy.bound; have t1 := fx.top; have t2 := fy.top
    have s1 := fx.nested; have s2 := fy.nested
    have pl := plain_two fx.range fy.range fx.plain fy.plain
    simp [hj, hl, hr, binary, truth, b1, b2, t1, t2, set_set]
    noting pl, ⟨s1, s2⟩
  | lam x y =>
    have fx := hs.of x
    have fy := hs.of y
    have b1 := fx.bound; have b2 := fy.bound; have t1 := fx.top; have t2 := fy.top
    have s1 := fx.nested; have s2 := fy.nested
    have pl := plain_two fx.range fy.range fx.plain fy.plain
    simp [hj, hl, hr, binary, truth, b1, b2, t1, t2, set_set, wrap_nat fy.small]
    noting pl, ⟨s1, s2⟩
  | pi x y =>
    have fx := hs.of x
    have fy := hs.of y
    have b1 := fx.bound; have b2 := fy.bound; have t1 := fx.top; have t2 := fy.top
    have s1 := fx.nested; have s2 := fy.nested
    have pl := plain_two fx.range fy.range fx.plain fy.plain
    simp [hj, hl, hr, binary, truth, b1, b2, t1, t2, set_set, wrap_nat fy.small]
    noting pl, ⟨s1, s2⟩
  | letE x p y z =>
    have fx := hs.of x
    have fy := hs.of y
    have fz := hs.of z
    have b1 := fx.bound; have b2 := fy.bound; have t1 := fx.top; have t2 := fy.top
    have b3 := fz.bound; have t3 := fz.top
    have s1 := fx.nested; have s2 := fy.nested; have s3 := fz.nested
    have o := or_bit fx.range fy.range
    have pl := plain_two o.1 fz.range (fun k => And.intro (fx.plain (o.2 k).1) (fy.plain (o.2 k).2))
      fz.plain
    simp only [and_assoc] at pl
    simp [hj, hl, hr, binary, truth, b1, b2, t1, t2, set_set, b3, t3, wrap_nat fz.small]
    noting pl, ⟨s1, s2, s3⟩
  | proj x p _ =>
    have fx := hs.of x
    have b1 := fx.bound; have t1 := fx.top; have s1 := fx.nested
    have pl := (and_bit fx.range).imp (fun k => And.intro k.1 (fx.plain k.2)) id
    simp [hj, hl, hr, binary, truth, b1, t1, set_set]
    noting pl, s1
  | var => 
    simp [hj, hl, hr, binary, truth]
    refine ⟨by simp, by simp, by simp, by simp, fun k => ?_, fun _ => by simp [h1, Term.top],
      trivial, .inl ⟨by simp [h2], trivial⟩⟩
    have k' := k
    simp [hl] at k'
    simp [Term.bound]
    exact wrap_small (by omega) (by omega)
  | free x =>
    have fx := hs.of x
    have b1 := fx.bound; have t1 := fx.top; have s1 := fx.nested
    have pl := (and_bit fx.range).imp (fun k => And.intro k.1 (fx.plain k.2)) id
    simp [hj, hl, hr, binary, truth, b1, t1]
    intro _ _ tn _ _ bz _ _
    refine ⟨by simp, by simp, by simp, by simp, fun _ => by simp [h0, Term.bound], fun k => ?_,
      ⟨bz, tn, s1⟩, by simpa [Term.Plain] using pl⟩
    simp [hl] at k
    simp [Term.top]
    exact wrap_small (by omega) (by omega)
  | sort x =>
    have pl := closed_flag hs.levels x
    simp [hj, hl, hr, binary, truth]
    intro _ _
    refine ⟨by simp, by simp, by simp, by simp, fun _ => by simp [h0, Term.bound],
      fun _ => by simp [h1, Term.top], trivial, ?_⟩
    rcases pl with ⟨e, k⟩ | e
    · exact .inl ⟨by simp [e]; decide, k⟩
    · exact .inr (by simp [e]; decide)
  | const x =>
    simp [hj, hl, hr, binary, truth]
    refine list_open_spec x fun r k => ⟨fun _ => ⟨rfl, ?_⟩, fun z => ⟨rfl, ?_⟩⟩
    · exact ⟨by simp, by simp, by simp, by simp, fun _ => by simp [h0, Term.bound],
        fun _ => by simp [h1, Term.top], trivial, .inr (by simp)⟩
    · refine ⟨rfl, rfl, rfl, rfl, fun _ => h0, fun _ => h1, trivial, .inl ⟨h2, fun l hl => ?_⟩⟩
      obtain ⟨i, d, o⟩ := k.resolve_left z l hl
      exact closed_of_open hs.levels d o
  | natural =>
    simp [hj, binary, truth]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => h0, fun _ => h1, trivial, .inl ⟨h2, trivial⟩⟩
  | text =>
    simp [hj, binary, truth]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => h0, fun _ => h1, trivial, .inl ⟨h2, trivial⟩⟩

theorem setAt_self (f : Int → Int) (i : Int) : setAt f i (f i) = f := by
  funext x; simp only [setAt]; split
  · subst x; rfl
  · rfl

theorem set_self {α} (f : String → α) (x) : set f x (f x) = f := by
  funext y; simp only [set]; split
  · subst y; rfl
  · rfl

theorem note_tail {n s f g m} {Q : Flow → Frame → State → Prop} (hs : Core s)
    (hf : f "node" = s.scalar "nodeCount") (hj : 0 ≤ f "tag" ∧ f "tag" < 16) (k : Noting s f g m)
    (h : ∀ o, (o = 0 ∧ m.Plain ∨ o = 16) → m.bound ≤ 65535 → m.top ≤ 65535 → m.Scoped →
      s.scalar "nodeCount" < 536870912 →
      Q (.ret 0) g (written s (s.scalar "nodeCount") (f "tag" + o) (f "left") (f "right")
        m.bound m.top)) :
    Wp program n noteTail g s Q := by
  have nb : (program.width "nodeBound").high = 65535 := rfl
  have nc : (program.width "nodeBound").capacity = 536870912 := rfl
  have nl : (program.width "nodeLeft").high = 4294967295 := rfl
  have w : wrap (g "tag" + g "open") = f "tag" + g "open" := by
    rw [k.tag]; have := k.plain; exact wrap_small (by omega) (by omega)
  simp only [noteTail, f_note_node]
  simp [binary, truth, w, k.node, hf]
  intros
  have b := k.bound (by omega)
  have t := k.free (by omega)
  have nf : (program.width "nodeFree").high = 65535 := rfl
  have fin := fun q => h (g "open") k.plain (by omega) q k.nested (by omega)
  simp only [written, ← k.left, ← k.right, ← b, ← t] at fin
  refine ⟨fun _ _ _ _ _ => fin (by omega), fun z => ⟨fun _ _ _ _ _ => fin (by omega), fun _ => ?_⟩⟩
  replace fin := fin (by omega)
  rw [z] at fin
  have e : setAt (s.array "nodeFree") (s.scalar "nodeCount") 0 = s.array "nodeFree" := by
    have := setAt_self (s.array "nodeFree") (s.scalar "nodeCount")
    rwa [hs.clean _ (Int.le_refl _)] at this
  rw [e] at fin
  generalize hu : set (set (set (set s.array "nodeTag" _) "nodeLeft" _) "nodeRight" _) "nodeBound" _
    = u at fin ⊢
  have : u "nodeFree" = s.array "nodeFree" := by rw [← hu]; simp
  rw [← this, set_self] at fin
  exact fin

end Lanoda.Shell
