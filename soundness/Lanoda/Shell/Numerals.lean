import Lanoda.Shell.Writes
import Lanoda.Shell.Reduce
/-! The functions of the kernel that calculate with numerals. -/
namespace Lanoda.Shell
open Kernel

theorem trim_work_spec {n s} {Q : Int → State → Prop} (k0 : 0 ≤ s.scalar "workSize") (cap : s.scalar "workSize" < 2 ^ 62)
    (h : ∀ u : State, u.array = s.array → (∀ x, x ≠ "workSize" → u.scalar x = s.scalar x) → 0 ≤ u.scalar "workSize" →
      u.scalar "workSize" ≤ s.scalar "workSize" →
      worth (s.array "work") 0 (u.scalar "workSize").toNat = worth (s.array "work") 0 (s.scalar "workSize").toNat →
      (0 < u.scalar "workSize" → s.array "work" (u.scalar "workSize" - 1) ≠ 0) → Q 0 u) :
    Runs program n "trim_work" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_trim_work) rfl rfl ?_
    simp only [f_trim_work, wp_seq]
    refine wp_loop (fun _ u => u.array = s.array ∧ (∀ x, x ≠ "workSize" → u.scalar x = s.scalar x) ∧
      0 ≤ u.scalar "workSize" ∧ u.scalar "workSize" ≤ s.scalar "workSize" ∧
      worth (s.array "work") 0 (u.scalar "workSize").toNat = worth (s.array "work") 0 (s.scalar "workSize").toNat)
      ⟨rfl, fun _ _ => rfl, k0, Int.le_refl _, rfl⟩ ?_
    rintro m f u _ ⟨a, b, c, e, g⟩
    have w1 : wrap (u.scalar "workSize" - 1) = u.scalar "workSize" - 1 := wrap_small (by omega) (by omega)
    simp [binary, truth, w1, a]
    refine ⟨fun z => ?_, fun z => fun _ _ => ⟨fun q => ?_, fun q => ?_⟩⟩
    · exact h u a b c e g (by omega)
    · exact h u a b c e g fun _ => q
    · refine ⟨fun x hx => by simp [hx, b x hx], by omega, by omega, ?_⟩
      rw [← g]
      obtain ⟨k, hk⟩ : ∃ k : Nat, u.scalar "workSize" = (k : Int) + 1 := ⟨(u.scalar "workSize" - 1).toNat, by omega⟩
      rw [hk] at q ⊢
      rw [show ((k : Int) + 1).toNat = k + 1 by omega, show k + 1 - 1 = k by omega, worth,
        show (0 : Int) + (k : Int) = (k : Int) + 1 - 1 by omega, q]
      simp

/-- `hash_work` gives the place in `naturalHead` for the work limbs. -/
theorem hash_work_spec {n s} {Q : Int → State → Prop} (w0 : 0 ≤ s.scalar "workSize") (cap : s.scalar "workSize" < 2 ^ 62)
    (h : Q 0 { s with scalar := set s.scalar "result" (slotOf (s.array "work") 0 (s.scalar "workSize")) }) : Runs program n "hash_work" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_hash_work) rfl rfl ?_
    simp [f_hash_work, binary]
    refine wp_loop (fun f u => u = s ∧ 0 ≤ f "index" ∧ f "index" ≤ s.scalar "workSize" ∧
      f "hash" = blend (s.array "work") 0 (s.scalar "workSize") (f "index").toNat) ⟨rfl, by simp, by simpa using w0, by simp [blend]⟩ ?_
    rintro m f u _ ⟨rfl, x, y, z⟩
    simp [binary, truth]
    refine ⟨fun l => ?_, fun l _ _ => ?_⟩
    · have e : f "index" = u.scalar "workSize" := by omega
      rw [z, e]; exact h
    · have w1 : wrap (f "index" + 1) = f "index" + 1 := wrap_small (by omega) (by omega)
      rw [w1]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (f "index" + 1).toNat = (f "index").toNat + 1 by omega, blend, ← z,
        show (0 : Int) + ((f "index").toNat : Int) = f "index" by omega]

theorem low_limb (x : Int) : bits (· &&& ·) x 1073741823 = x % 1073741824 := by
  have h : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 1073741823).toNat = (x % 1073741824).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    rw [show ((1073741823 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 30 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [bits]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [h]; omega), h]
  omega

/-- The new entry keeps the tables correct. -/
theorem Numerals.push {s t : State} {w slot : Int} (k : Numerals s) (w0 : 0 ≤ w)
    (sl : slot = slotOf (s.array "work") 0 w)
    (fresh : ∀ j, 0 < j → j < s.scalar "naturalCount" → s.array "naturalSize" j = w →
      ¬∀ i : Nat, i < w.toNat → s.array "limbs" (s.array "naturalStart" j + i) = s.array "work" i)
    (m1 : s.scalar "naturalCount" < 16777216) (m2 : s.scalar "limbCount" + w ≤ 16777216)
    (dg : Digits (s.array "work") 0 w.toNat) (tp : 0 < w → s.array "work" (w - 1) ≠ 0)
    (c1 : t.scalar "naturalCount" = s.scalar "naturalCount" + 1)
    (c2 : t.scalar "limbCount" = s.scalar "limbCount" + w)
    (a1 : t.array "naturalStart" = setAt (s.array "naturalStart") (s.scalar "naturalCount") (s.scalar "limbCount"))
    (a2 : t.array "naturalSize" = setAt (s.array "naturalSize") (s.scalar "naturalCount") w)
    (a3 : t.array "naturalNext" = setAt (s.array "naturalNext") (s.scalar "naturalCount") (s.array "naturalHead" slot))
    (a4 : t.array "naturalHead" = setAt (s.array "naturalHead") slot (s.scalar "naturalCount"))
    (a5 : ∀ j, j < s.scalar "limbCount" → t.array "limbs" j = s.array "limbs" j)
    (a6 : ∀ i : Nat, i < w.toNat → t.array "limbs" (s.scalar "limbCount" + i) = s.array "work" i) :
    Numerals t ∧ Swells s t ∧ Numeral t (s.scalar "naturalCount") (worth (s.array "work") 0 w.toNat) := by
  have n1 := k.count
  have n2 := k.used
  have sw : Swells s t := ⟨by omega, by omega, fun j _ b => by rw [a1]; simp [setAt, show j ≠ s.scalar "naturalCount" by omega],
    fun j _ b => by rw [a2]; simp [setAt, show j ≠ s.scalar "naturalCount" by omega], fun j _ b => a5 j b⟩
  have s1 : t.array "naturalStart" (s.scalar "naturalCount") = s.scalar "limbCount" := by rw [a1]; simp [setAt]
  have s2 : t.array "naturalSize" (s.scalar "naturalCount") = w := by rw [a2]; simp [setAt]
  have limb : ∀ j, 0 < j → j < s.scalar "naturalCount" → ∀ i : Nat, i < (s.array "naturalSize" j).toNat →
      s.array "limbs" (s.array "naturalStart" j + i) = t.array "limbs" (t.array "naturalStart" j + i) := fun j a b i q =>
    (k.entry j (by omega) b).limb sw (by omega) b i q
  have new : ∀ i : Nat, i < w.toNat → t.array "limbs" (t.array "naturalStart" (s.scalar "naturalCount") + i) = s.array "work" i :=
    fun i q => by rw [s1]; exact a6 i q
  refine ⟨⟨by omega, by omega, fun j => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun i j a b c e f g => ?_⟩, sw, ?_⟩
  · rw [a4]; simp only [setAt]; split
    · omega
    · have := k.head j; omega
  · rw [a3]; simp only [setAt]; split
    · have := k.head slot; omega
    · have := k.next j a (by omega); omega
  · by_cases e : j = s.scalar "naturalCount"
    · subst e
      refine ⟨by omega, by omega, by omega, ?_, fun q => ?_⟩
      · rw [s1, s2]; exact dg.congr fun i q => by rw [a6 i q]; simp
      · have := a6 (w - 1).toNat (by omega)
        rw [s1, s2]; rw [show (((w - 1).toNat : Nat) : Int) = w - 1 by omega] at this
        rw [this]; exact tp (by omega)
    · exact (k.entry j a (by omega)).swells sw a (by omega)
  · have keep : ∀ j, 0 ≤ j → j < s.scalar "naturalCount" → t.array "naturalNext" j = s.array "naturalNext" j :=
      fun j _ b => by rw [a3]; simp [setAt, show j ≠ s.scalar "naturalCount" by omega]
    by_cases e : j = s.scalar "naturalCount"
    · subst e
      rw [s2, slot_congr (c := s.array "work") (e := 0) (fun i q => by rw [new i q]; simp), ← sl, a4]
      simp only [setAt, ite_true]
      exact .here (by omega)
    · have b : j < s.scalar "naturalCount" := by omega
      have old := k.linked j a b
      rw [sw.size j (by omega) b, ← slot_congr (limb j a b), a4]
      have hd := k.head (slotOf (s.array "limbs") (s.array "naturalStart" j) (s.array "naturalSize" j))
      have old := old.congr keep k.next hd.1 hd.2
      simp only [setAt]
      split
      · next q =>
        refine .there (by omega) ?_
        rw [a3]; simp only [setAt, ite_true]
        rw [← a3, ← q]; exact old
      · exact old
  · by_cases x : i = s.scalar "naturalCount" <;> by_cases y : j = s.scalar "naturalCount"
    · omega
    · subst x
      rw [s2] at f g
      rw [sw.size j (by omega) (by omega)] at f
      exact absurd (fun m q => by rw [limb j c (by omega) m (by omega), ← g m q, new m q]) (fresh j c (by omega) f.symm)
    · subst y
      rw [s2] at f
      rw [f] at g
      rw [sw.size i (by omega) (by omega)] at f
      exact absurd (fun m q => by rw [limb i a (by omega) m (by omega), g m q, new m q]) (fresh i a (by omega) f)
    · rw [sw.size i (by omega) (by omega), sw.size j (by omega) (by omega)] at f
      rw [sw.size i (by omega) (by omega)] at g
      exact k.single i j a (by omega) c (by omega) f fun m q => by
        rw [limb i a (by omega) m q, limb j c (by omega) m (by omega)]; exact g m q
  · refine ⟨by omega, by omega, ?_⟩
    rw [s1, s2]
    exact worth_congr fun i q => by rw [a6 i q]; simp

set_option maxHeartbeats 1000000 in
/-- `intern_work` gives a stored numeral with the value of the work limbs. -/
theorem intern_work_spec {n s} {Q : Int → State → Prop} (k : Numerals s) (k0 : 0 ≤ s.scalar "workSize")
    (cap : s.scalar "workSize" < 2 ^ 62) (dg : Digits (s.array "work") 0 (s.scalar "workSize").toNat)
    (h : ∀ u, Numerals u → Swells s u →
      Numeral u (u.scalar "result") (worth (s.array "work") 0 (s.scalar "workSize").toNat) → Q 0 u) :
    Runs program n "intern_work" [] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_intern_work) rfl rfl ?_
    simp only [f_intern_work, wp_seq, wp_setLoc, wp_run, tests_call, evs_nil, ev_lit]
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    refine trim_work_spec k0 cap fun u ua us u0 ul ue ut => ⟨fun _ => ?_, fun q => absurd rfl q⟩
    refine hash_work_spec u0 (by omega) ⟨fun _ => ?_, fun q => absurd rfl q⟩
    generalize eh : slotOf (u.array "work") 0 (u.scalar "workSize") = hash
    have su : Unmoved s { u with scalar := set u.scalar "result" hash } :=
      ⟨fun a _ => by rw [← ua], fun a m => by
        rw [show ({ u with scalar := set u.scalar "result" hash } : State).scalar a = u.scalar a from
          set_other _ (by revert a; decide), us a (by revert a; decide)]⟩
    rw [← ue] at h
    have dg' : Digits (s.array "work") 0 (u.scalar "workSize").toNat := dg.less (by omega)
    have wu : ({ u with scalar := set u.scalar "result" hash } : State).scalar "workSize" = u.scalar "workSize" := by simp
    have au : ({ u with scalar := set u.scalar "result" hash } : State).array "work" = s.array "work" := by rw [← ua]
    have hv : ({ u with scalar := set u.scalar "result" hash } : State).scalar "result" =
        slotOf (({ u with scalar := set u.scalar "result" hash } : State).array "work") 0
          (({ u with scalar := set u.scalar "result" hash } : State).scalar "workSize") := by simp [eh]
    clear eh
    generalize State.mk (set u.scalar "result" hash) u.array = v at su wu au hv
    rw [← wu] at ut u0 dg' h
    rw [← au] at dg' ut h
    clear ua us ul ue wu au dg cap k0
    have kv := su.numerals k
    replace h := fun (x : State) (a : Numerals x) (b : Swells v x) => h x a (su.swells.trans b)
    clear su k
    have kc := kv.count
    have kl := kv.used
    simp only [ev_glob, ev_load, ev_loc, set_same]
    refine ⟨fun _ hh _ => ⟨fun _ => ?_, fun q => absurd rfl q⟩, fun q => absurd rfl q⟩
    have finish : ∀ c, 0 < c → c < v.scalar "naturalCount" →
        v.array "naturalSize" c = v.scalar "workSize" →
        (∀ i : Nat, i < (v.scalar "workSize").toNat → v.array "limbs" (v.array "naturalStart" c + i) = v.array "work" i) →
        Q 0 { v with scalar := set v.scalar "result" c } := fun c c0 c1 e1 e2 => by
      have st : Unmoved v { v with scalar := set v.scalar "result" c } :=
        ⟨fun _ _ => rfl, fun a m => set_other _ (by revert a; decide)⟩
      refine h _ (st.numerals kv) st.swells ⟨by simpa using c0, by simpa using c1, ?_⟩
      simp only [set_same]
      rw [e1]
      exact worth_congr fun i q => by rw [e2 i q]; simp
    refine wp_loop (fun f x => x = v ∧ f "slot" = v.scalar "result" ∧ 0 ≤ f "candidate" ∧ f "candidate" < v.scalar "naturalCount" ∧
      ∀ j, 0 < j → j < v.scalar "naturalCount" → v.array "naturalSize" j = v.scalar "workSize" →
        (∀ i : Nat, i < (v.scalar "workSize").toNat → v.array "limbs" (v.array "naturalStart" j + i) = v.array "work" i) →
        Chained (v.array "naturalNext") (f "candidate") j)
      ⟨rfl, by simp, by simpa using (kv.head _).1, by simpa using (kv.head _).2, fun j a b c e => ?_⟩ ?_
    · have := kv.linked j a b
      rw [c, slot_congr (c := v.array "work") (e := 0) (fun i q => by rw [e i q]; simp), ← hv] at this
      simpa using this
    rintro m f x _ ⟨rfl, f1, f2, f3, fc⟩
    have onward : (x.array "naturalSize" (f "candidate") = x.scalar "workSize" →
        ¬∀ i : Nat, i < (x.scalar "workSize").toNat →
          x.array "limbs" (x.array "naturalStart" (f "candidate") + i) = x.array "work" i) →
        0 ≤ x.array "naturalNext" (f "candidate") ∧ x.array "naturalNext" (f "candidate") < x.scalar "naturalCount" ∧
        ∀ j, 0 < j → j < x.scalar "naturalCount" → x.array "naturalSize" j = x.scalar "workSize" →
          (∀ i : Nat, (i : Int) < x.scalar "workSize" → x.array "limbs" (x.array "naturalStart" j + i) = x.array "work" i) →
          Chained (x.array "naturalNext") (x.array "naturalNext" (f "candidate")) j := fun no => by
      refine ⟨(kv.next _ f2 f3).1, (kv.next _ f2 f3).2, fun j a b c e => ?_⟩
      have e : ∀ i : Nat, i < (x.scalar "workSize").toNat →
        x.array "limbs" (x.array "naturalStart" j + i) = x.array "work" i := fun i q => e i (by omega)
      exact (fc j a b c e).step fun q => no (q ▸ c) (q ▸ e)
    simp [binary, truth]
    refine ⟨fun z0 => ?_, fun nz _ _ => ⟨fun e1 => ?_, fun ne _ _ => ?_⟩⟩
    rotate_left
    · refine wp_loop (fun g y => y = x ∧ g "slot" = x.scalar "result" ∧ g "candidate" = f "candidate" ∧
        0 ≤ g "index" ∧ g "index" ≤ x.scalar "workSize" ∧
        ∀ i : Nat, (i : Int) < g "index" → x.array "limbs" (x.array "naturalStart" (f "candidate") + i) = x.array "work" i)
        ⟨rfl, by simp [f1], by simp, by simp, by simpa using u0, fun i q => by simp at q; omega⟩ ?_
      rintro m g y _ ⟨rfl, g1, g2, g3, g4, g5⟩
      have en := kv.entry _ f2 f3
      have := en.start; have := en.fits
      simp [binary, truth, g2]
      have hit : g "index" = y.scalar "workSize" → Q 0 { y with scalar := set y.scalar "result" (f "candidate") } :=
        fun q => finish _ (by omega) f3 e1 fun i l => g5 i (by omega)
      have w1 : wrap (y.array "naturalStart" (f "candidate") + g "index") =
        y.array "naturalStart" (f "candidate") + g "index" := wrap_small (by omega) (by omega)
      have w2 : wrap (g "index" + 1) = g "index" + 1 := wrap_small (by omega) (by omega)
      rw [w1, w2]
      refine ⟨fun _ => ⟨hit, fun _ _ _ => by omega⟩, fun lt _ _ _ _ _ _ => ⟨fun q => ⟨hit, fun _ _ _ => ⟨g1, onward fun _ all => q ?_⟩⟩,
        fun q => ⟨g1, by omega, by omega, fun i l => ?_⟩⟩⟩
      · have := all (g "index").toNat (by omega)
        rwa [show ((g "index").toNat : Int) = g "index" by omega] at this
      by_cases z : (i : Int) = g "index"
      · rw [z]; exact q
      · exact g5 i (by omega)
    · exact ⟨f1, onward fun q => absurd q ne⟩
    intro n0 n1 _ _ _ _ _ _
    have n1 : x.scalar "naturalCount" < 16777216 := n1
    refine wp_loop (fun g y => g "slot" = x.scalar "result" ∧ 0 ≤ g "index" ∧ g "index" ≤ x.scalar "workSize" ∧
      x.scalar "limbCount" + g "index" ≤ 16777216 ∧
      y.scalar "limbCount" = x.scalar "limbCount" + g "index" ∧
      (∀ a, a ≠ "limbCount" → y.scalar a = x.scalar a) ∧
      (∀ a, a ≠ "limbs" → y.array a = (set (set x.array "naturalStart" (setAt (x.array "naturalStart")
        (x.scalar "naturalCount") (x.scalar "limbCount"))) "naturalSize" (setAt (x.array "naturalSize")
        (x.scalar "naturalCount") (x.scalar "workSize"))) a) ∧
      (∀ j, j < x.scalar "limbCount" → y.array "limbs" j = x.array "limbs" j) ∧
      ∀ i : Nat, (i : Int) < g "index" → y.array "limbs" (x.scalar "limbCount" + i) = x.array "work" i)
      ?_ ?_
    · refine ⟨by simp [f1], by simp, by simpa using u0, by simp; omega, by simp, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => by simp, fun i q => by simp at q; omega⟩
    rintro m g y _ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    simp [binary, truth, g6 "workSize" (by decide), g6 "naturalCount" (by decide), g1, g5,
      g7 "work" (by decide), g7 "naturalHead" (by decide), g7 "naturalNext" (by decide)]
    refine ⟨fun le _ _ _ _ _ _ _ _ => ?_, fun lt _ _ a1 a2 _ _ => ?_⟩
    · have e : g "index" = x.scalar "workSize" := by omega
      have w1 : wrap (x.scalar "naturalCount" + 1) = x.scalar "naturalCount" + 1 := wrap_small (by omega) (by omega)
      obtain ⟨p1, p2, p3⟩ := Numerals.push (s := x) 
        (t := .mk (set (set y.scalar "result" (x.scalar "naturalCount")) "naturalCount" (wrap (x.scalar "naturalCount" + 1)))
          (set (set y.array "naturalNext" (setAt (x.array "naturalNext") (x.scalar "naturalCount")
            (x.array "naturalHead" (x.scalar "result")))) "naturalHead"
            (setAt (x.array "naturalHead") (x.scalar "result") (x.scalar "naturalCount"))))
        (w := x.scalar "workSize") (slot := x.scalar "result") kv u0 hv
        (fun j a b c e => (z0 ▸ fc j a b c e).zero) n1 (by omega) dg' ut (by simp [w1])
        (by simp [g5, e]) (by simp [g7]) (by simp [g7]) (by simp) (by simp) (by simpa using g8)
        (fun i q => by simpa using g9 i (by omega))
      intros; exact h _ p1 p2 (by simpa using p3)
    · have a2 : x.scalar "limbCount" + g "index" < 16777216 := a2
      have w1 : wrap (x.scalar "limbCount" + g "index" + 1) = x.scalar "limbCount" + (g "index" + 1) := by
        rw [wrap_small (by omega) (by omega)]; omega
      have w2 : wrap (g "index" + 1) = g "index" + 1 := wrap_small (by omega) (by omega)
      rw [w1, w2]
      refine ⟨by omega, by omega, by omega, by simp, fun a q => by rw [set_other _ q, g6 a q], fun a q => by rw [set_other _ q, g7 a q],
        fun j q => ?_, fun i q => ?_⟩
      · simp [setAt, show j ≠ x.scalar "limbCount" + g "index" by omega, g8 j q]
      · by_cases z : (i : Int) = g "index"
        · simp [setAt, z]
        · simp [setAt, z, g9 i (by omega)]

theorem intern_closed : closedUnder program ["intern_work", "trim_work", "hash_work"] numeralNames numeralCounts = true := by
  decide +kernel

/-- `intern_work_spec` with the parts of the state that do not change. -/
theorem intern_step {n s v} {Q : Int → State → Prop} (k : Numerals s) (k0 : 0 ≤ s.scalar "workSize")
    (cap : s.scalar "workSize" < 2 ^ 62) (dg : Digits (s.array "work") 0 (s.scalar "workSize").toNat)
    (e : worth (s.array "work") 0 (s.scalar "workSize").toNat = v)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") v → Outside numeralNames numeralCounts s u → Q 0 u) :
    Runs program n "intern_work" [] s Q := by
  intro r u c
  have o := runs_writes intern_closed n _ (by decide) _ _ _ _ c
  have x := intern_work_spec (n := n) (Q := fun r u => r = 0 ∧ Numerals u ∧ Swells s u ∧ Numeral u (u.scalar "result") v)
    k k0 cap dg (fun u a b c => ⟨rfl, a, b, e ▸ c⟩) r u c
  obtain ⟨rfl, a, b, c⟩ := x
  exact h u a b c o

/-- The limbs of the numeral `j`, with zeros after the last limb. -/
def row (s : State) (j i : Int) : Int :=
  if i < s.array "naturalSize" j then s.array "limbs" (s.array "naturalStart" j + i) else 0

theorem Written.row_digits {s j} (e : Written s j) (k) : Digits (row s j) 0 k := by
  intro i _
  simp only [row]
  split
  · have := e.digits i (by omega); simpa using this
  · omega

theorem worth_more {a : Int → Int} {b : Int} {k : Nat} : ∀ {m : Nat}, k ≤ m → (∀ i : Nat, k ≤ i → i < m → a (b + i) = 0) →
    worth a b m = worth a b k
  | 0, l, _ => by rw [show k = 0 by omega]
  | m + 1, l, z => by
    by_cases e : k = m + 1
    · rw [e]
    · rw [worth, worth_more (k := k) (m := m) (by omega) fun i x y => z i x (by omega), z m (by omega) (by omega)]; simp

theorem Numeral.row {s j n} (h : Numeral s j n) (k : Numerals s) {m : Nat} (l : s.array "naturalSize" j ≤ m) :
    worth (row s j) 0 m = n := by
  have e := (k.entry j h.low h.high).size
  rw [← h.value, worth_more (k := (s.array "naturalSize" j).toNat) (by omega) fun i x y => by
    simp only [Shell.row]; rw [ite_eq_right_iff]; omega]
  exact worth_congr fun i q => by simp only [Shell.row]; rw [ite_eq_left (by omega)]; simp

theorem Unmoved.row {s t} (h : Unmoved s t) (j) : Shell.row t j = Shell.row s j := by
  funext i
  simp only [Shell.row, h.arrays "naturalSize" (by decide), h.arrays "naturalStart" (by decide), h.arrays "limbs" (by decide)]

theorem Unmoved.numeral {s t j n} (h : Unmoved s t) (k : Numeral s j n) : Numeral t j n := by
  refine ⟨k.real, by rw [h.scalars _ (by decide)]; exact k.high, ?_⟩
  rw [h.arrays "naturalSize" (by decide), h.arrays "naturalStart" (by decide), h.arrays "limbs" (by decide)]; exact k.value

/-- `t` differs from `s` only in the work limbs, `workSize`, and `result`. -/
structure Drafts (s t : State) : Prop where
  arrays : ∀ a, a ≠ "work" → t.array a = s.array a
  scalars : ∀ a, a ≠ "workSize" → a ≠ "result" → t.scalar a = s.scalar a

theorem Drafts.refl (s) : Drafts s s := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem Drafts.trans {s t u} (h : Drafts s t) (k : Drafts t u) : Drafts s u :=
  ⟨fun a m => (k.arrays a m).trans (h.arrays a m), fun a m q => (k.scalars a m q).trans (h.scalars a m q)⟩
theorem Drafts.still {s t} (h : Drafts s t) : Unmoved s t :=
  ⟨fun a m => h.arrays a (by rintro rfl; simp at m), fun a m => h.scalars a (by rintro rfl; simp at m) (by rintro rfl; simp at m)⟩
theorem Drafts.outside {s t} (h : Drafts s t) : Outside numeralNames numeralCounts s t :=
  ⟨fun a m => h.arrays a (by rintro rfl; exact m (by decide)),
    fun a m => h.scalars a (by rintro rfl; exact m (by decide)) (by rintro rfl; exact m (by decide))⟩
theorem Drafts.result (s : State) (v) : Drafts s { s with scalar := set s.scalar "result" v } :=
  ⟨fun _ _ => rfl, fun a _ m => set_other _ m⟩
theorem Drafts.work {s t : State} (h : Drafts s t) (w) : Drafts s { t with array := set t.array "work" w } :=
  ⟨fun a m => (set_other _ m).trans (h.arrays a m), h.scalars⟩

theorem natural_limb_spec {n s j i m} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j m) (i0 : 0 ≤ i)
    (h : Q 0 { s with scalar := set s.scalar "result" (row s j i) }) : Runs program n "natural_limb" [j, i] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have e := k.entry j hj.low hj.high
    have := e.start; have := e.size; have := e.fits; have := k.used
    refine runs_succ (k := f_natural_limb) rfl rfl ?_
    simp [f_natural_limb, binary, truth]
    intro _ _
    simp only [row] at h
    refine ⟨fun le => ?_, fun lt _ _ => ?_⟩
    · rwa [ite_eq_right (by omega)] at h
    · rw [ite_eq_left lt] at h
      rw [wrap_small (by omega) (by omega)]
      intros; exact h

theorem Digits.snoc {a : Int → Int} {k : Nat} {v : Int} (h : Digits a 0 k) (v0 : 0 ≤ v) (v1 : v < 1073741824) :
    Digits (setAt a k v) 0 (k + 1) := by
  intro i q
  by_cases z : i = k
  · simp [setAt, z, v0, v1]
  · have := h i (by omega)
    simpa [setAt, show (i : Int) ≠ k by omega] using this

theorem worth_snoc {a : Int → Int} {k : Nat} {v : Int} : worth (setAt a k v) 0 (k + 1) = worth a 0 k + v * 1073741824 ^ k := by
  rw [worth, worth_congr (c := a) (e := 0) fun i q => by simp [setAt, show (i : Int) ≠ k by omega]]
  simp [setAt]

/-- `small_natural` gives the numeral for its value. A negative number gives the numeral for zero. -/
theorem small_natural_any {n s} {v : Int} {Q : Int → State → Prop} (k : Numerals s)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") (max v 0) → Outside numeralNames numeralCounts s u → Q 0 u) :
    Runs program n "small_natural" [v] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_small_natural) rfl rfl ?_
    simp only [f_small_natural, wp_seq, wp_setGlob, ev_lit]
    refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
    refine wp_loop (fun f u => Drafts s u ∧ ∃ i : Nat, u.scalar "workSize" = i ∧ (i : Int) ≤ 16777216 ∧
      Digits (u.array "work") 0 i ∧ worth (u.array "work") 0 i + max (f "value") 0 * 1073741824 ^ i = max v 0) ?_ ?_
    · refine ⟨⟨fun _ _ => rfl, fun a m _ => set_other _ m⟩, 0, by simp, by omega, fun i q => by omega, by simp [worth]⟩
    rintro m f u _ ⟨dr, i, e1, e2, dg, e3⟩
    simp [binary, truth, low_limb, e1]
    refine ⟨fun le => ?_, fun lt c1 _ _ => ?_⟩
    · have z : max (f "value") 0 = 0 := by omega
      refine intern_step (dr.still.numerals k) (by omega) (by omega) (by rw [e1]; exact dg)
        (v := max v 0) (by rw [e1]; simpa [z] using e3) fun x a b c o => ?_
      exact h x a (dr.still.swells.trans b) c (dr.outside.trans o)
    · have c1 : (i : Int) < 16777216 := c1
      rw [wrap_small (by omega) (by omega)]
      refine ⟨⟨fun a m => by simp [m, dr.arrays a m], fun a m q => by simp [m, dr.scalars a m q]⟩, i + 1, by simp, by omega,
        dg.snoc (by omega) (by omega), ?_⟩
      have m1 : max (f "value") 0 = f "value" := by omega
      have m2 : max (f "value" / 1073741824) 0 = f "value" / 1073741824 := by omega
      rw [worth_snoc, Int.pow_succ, ← e3, m1, m2]
      have q := Int.emod_add_mul_ediv (f "value") 1073741824
      generalize f "value" % 1073741824 = r at q
      generalize f "value" / 1073741824 = d at q
      rw [← q]; grind

theorem small_natural_spec {n s} {v : Int} {Q : Int → State → Prop} (k : Numerals s) (v0 : 0 ≤ v)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") v → Outside numeralNames numeralCounts s u → Q 0 u) :
    Runs program n "small_natural" [v] s Q :=
  small_natural_any k fun u a b c d => h u a b (by rwa [show max v 0 = v by omega] at c) d

/-- `natural_add` gives the numeral for the sum. -/
theorem natural_add_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") (x + y) → Outside numeralNames numeralCounts s u → Q 0 u) :
    Runs program n "natural_add" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have el := k.entry l hl.low hl.high
    have := ej.start; have := ej.size; have := ej.fits; have := k.used
    have := el.start; have := el.size; have := el.fits
    refine runs_succ (k := f_natural_add) rfl rfl ?_
    have main : ∀ (f : Frame) (z : Nat), f "size" = z → f "left" = j → f "right" = l → s.array "naturalSize" j ≤ z →
        s.array "naturalSize" l ≤ z → (z : Int) ≤ 16777216 →
        Wp program n (dropParts 1 f_natural_add.body) f s fun r _ u => match r with
          | .ret v => Q v u
          | .next => Q 1 u
          | _ => True := by
      intro f z f1 f2 f3 s1 s2 s3
      simp only [f_natural_add, dropParts, wp_seq, wp_setLoc, ev_lit]
      refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun q => absurd rfl q⟩, fun q => absurd rfl q⟩, fun q => absurd rfl q⟩
      refine wp_loop (fun f u => Drafts s u ∧ f "size" = z ∧ f "left" = j ∧ f "right" = l ∧ 0 ≤ f "carry" ∧ f "carry" ≤ 1 ∧
        ∃ i : Nat, f "index" = i ∧ i ≤ z ∧ Digits (u.array "work") 0 i ∧
          worth (u.array "work") 0 i + f "carry" * 1073741824 ^ i = worth (row s j) 0 i + worth (row s l) 0 i) ?_ ?_
      · refine ⟨.refl s, by simp [f1], by simp [f2], by simp [f3], by simp, by simp, 0, by simp, by omega, fun i q => by omega, by simp [worth]⟩
      rintro m g u _ ⟨dr, g1, g2, g3, g4, g5, i, g6, g7, dg, g8⟩
      simp [binary, truth, low_limb, g1, g2, g3, g6]
      refine ⟨fun le _ _ _ => ?_, fun lt => ?_⟩
      · obtain rfl : i = z := by omega
        rw [wrap_small (by omega) (by omega)]
        have d2 : Drafts s (.mk (set u.scalar "workSize" ((i : Int) + 1))
            (set u.array "work" (setAt (u.array "work") i (g "carry")))) :=
          ⟨fun a m => by simp [m, dr.arrays a m], fun a m q => by simp [m, dr.scalars a m q]⟩
        refine intern_step (d2.still.numerals k) (by simp; omega) (by simp; omega) ?_ (v := x + y) ?_ fun x a b c o => ?_
        · simpa using dg.snoc g4 (by omega)
        · simp only [set_same]
          rw [show ((i : Int) + 1).toNat = i + 1 by omega, worth_snoc, g8, hj.row k s1, hl.row k s2]
        · exact h x a (d2.still.swells.trans b) c (d2.outside.trans o)
      · refine natural_limb_spec (dr.still.numerals k) (dr.still.numeral hj) (by omega) ?_
        have d2 := dr.trans (.result u (row u j i))
        refine natural_limb_spec (d2.still.numerals k) (d2.still.numeral hl) (by omega) ?_
        have d3 := d2.trans (.result _ (row { u with scalar := set u.scalar "result" (row u j i) } l i))
        have b1 := ej.row_digits z i (by omega)
        have b2 := el.row_digits z i (by omega)
        rw [d2.still.row, dr.still.row] at d3 ⊢
        simp only [Int.zero_add] at b1 b2
        simp
        rw [wrap_small (n := g "carry" + row s j i) (by omega) (by omega), wrap_small (n := g "carry" + row s j i + row s l i) (by omega) (by omega),
          wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
        intros
        refine ⟨d3.work _, by omega, by omega, i + 1, by simp, by omega, dg.snoc (by omega) (by omega), ?_⟩
        have q := Int.emod_add_mul_ediv (g "carry" + row s j i + row s l i) 1073741824
        rw [worth_snoc, Int.pow_succ, worth, worth, Int.zero_add]
        generalize (g "carry" + row s j i + row s l i) % 1073741824 = r at q
        generalize (g "carry" + row s j i + row s l i) / 1073741824 = c at q
        grind
    simp only [dropParts, f_natural_add] at main
    rw [f_natural_add, wp_seq]
    generalize (Stmt.seq (.setLoc "index" (.lit 0)) _) = rest at main ⊢
    simp [binary, truth]
    refine fun _ _ _ _ => ⟨fun le _ _ => ?_, fun lt _ _ => ?_⟩
    · exact main _ (s.array "naturalSize" l).toNat (by simp; omega) (by simp) (by simp) (by omega) (by omega) (by omega)
    · exact main _ (s.array "naturalSize" j).toNat (by simp; omega) (by simp) (by simp) (by omega) (by omega) (by omega)

theorem lead {u v a b p : Int} (h : u < p) (k : 0 ≤ v) (l : a < b) (q : 0 < p) : u + a * p < v + b * p := by
  have := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) (Int.le_of_lt q)
  rw [Int.add_mul] at this; omega

/-- `natural_compare` gives the sign of the difference. -/
theorem natural_compare_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (h : ∀ v, (v = -1 ∧ x < y) ∨ (v = 0 ∧ x = y) ∨ (v = 1 ∧ y < x) → Q 0 { s with scalar := set s.scalar "result" v }) :
    Runs program n "natural_compare" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have el := k.entry l hl.low hl.high
    have := ej.start; have := ej.size; have := ej.fits; have := k.used
    have := el.start; have := el.size; have := el.fits
    have less : ∀ {a b p q}, Written s a → Written s b → Numeral s a p → Numeral s b q →
        s.array "naturalSize" a < s.array "naturalSize" b → p < q := by
      intro a b p q ea eb ha hb lt
      obtain ⟨m, hm⟩ : ∃ m : Nat, s.array "naturalSize" b = (m : Int) + 1 := ⟨(s.array "naturalSize" b - 1).toNat, by have := ea.size; omega⟩
      have a1 := (worth_bounds (ea.row_digits m)).2
      rw [ha.row k (by omega)] at a1
      have b0 := hb.row k (m := m + 1) (by omega)
      have b1 := worth_high (eb.row_digits (m + 1)) (by
        have := eb.top (by omega)
        rw [hm, show (m : Int) + 1 - 1 = m by omega] at this
        simp only [row, Int.zero_add]
        rw [ite_eq_left (by omega)]; exact this)
      omega
    refine runs_succ (k := f_natural_compare) rfl rfl ?_
    have neg : wrap (-1) = -1 := by decide
    simp [f_natural_compare, binary, unary, truth, neg]
    intro _ _ _ _
    intros
    refine ⟨fun ne _ _ _ _ => ⟨fun le => ?_, fun lt => ?_⟩, fun eq => ?_⟩
    · exact h 1 (.inr (.inr ⟨rfl, less el ej hl hj (by omega)⟩))
    · exact h (-1) (.inl ⟨rfl, less ej el hj hl lt⟩)
    refine wp_loop (fun f u => u = s ∧ f "left" = j ∧ f "right" = l ∧ ∃ i : Nat, f "index" = i ∧ (i : Int) ≤ s.array "naturalSize" j ∧
      x - y = worth (row s j) 0 i - worth (row s l) 0 i) ?_ ?_
    · exact ⟨rfl, by simp, by simp, (s.array "naturalSize" j).toNat, by simp; omega, by omega,
        by rw [hj.row k (by omega), hl.row k (by omega)]⟩
    rintro m f u _ ⟨rfl, f1, f2, i, f3, f4, f5⟩
    simp [binary, unary, truth, neg, f1, f2, f3]
    refine ⟨fun z => ?_, fun pos => ?_⟩
    · subst z
      exact h 0 (.inr (.inl ⟨rfl, by simp [worth] at f5; omega⟩))
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      have w0 : wrap (((p + 1 : Nat) : Int) - 1) = p := by rw [wrap_small (by omega) (by omega)]; omega
      rw [w0, wrap_small (n := u.array "naturalStart" j + p) (by omega) (by omega),
        wrap_small (n := u.array "naturalStart" l + p) (by omega) (by omega)]
      have r1 : row u j p = u.array "limbs" (u.array "naturalStart" j + p) := by simp only [row]; rw [ite_eq_left (by omega)]
      have r2 : row u l p = u.array "limbs" (u.array "naturalStart" l + p) := by simp only [row]; rw [ite_eq_left (by omega)]
      rw [← r1, ← r2]
      have b1 := worth_bounds (ej.row_digits p)
      have b2 := worth_bounds (el.row_digits p)
      simp only [worth, Int.zero_add] at f5
      intros
      have p0 := radix_pos p
      refine ⟨fun ne => ?_, fun eq => ?_⟩
      · intros
        refine ⟨fun le => ?_, fun lt => ?_⟩
        · refine h 1 (.inr (.inr ⟨rfl, ?_⟩))
          have := lead b2.2 b1.1 (show row u l p < row u j p by omega) p0
          omega
        · refine h (-1) (.inl ⟨rfl, ?_⟩)
          have := lead b1.2 b2.1 lt p0
          omega
      · exact ⟨p, rfl, by omega, by rw [eq] at f5; omega⟩

/-- `natural_subtract` gives the numeral for the difference, or zero. -/
theorem natural_subtract_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") (max (x - y) 0) →
      Outside numeralNames numeralCounts s u → Q 0 u) :
    Runs program n "natural_subtract" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have el := k.entry l hl.low hl.high
    have := ej.start; have := ej.size; have := ej.fits; have := k.used
    have := el.start; have := el.size; have := el.fits
    refine runs_succ (k := f_natural_subtract) rfl rfl ?_
    have main : ∀ (f : Frame) (v : State) (z : Nat), Drafts s v → s.array "naturalSize" j = z → f "size" = z → f "left" = j →
        f "right" = l → f "borrow" = 0 → y < x →
        Wp program n (dropParts 5 f_natural_subtract.body) f v fun r _ u => match r with
          | .ret v => Q v u
          | .next => Q 1 u
          | _ => True := by
      intro f v z dv sz f1 f2 f3 f4 lt
      have yb : y < 1073741824 ^ z := by
        have := (worth_bounds (ej.row_digits z)).2
        rw [hj.row k (by omega)] at this; omega
      have yr : worth (row s l) 0 z = y := by
        by_cases c : s.array "naturalSize" l ≤ z
        · exact hl.row k c
        obtain ⟨m, hm⟩ : ∃ m : Nat, s.array "naturalSize" l = (m : Int) + 1 := ⟨(s.array "naturalSize" l - 1).toNat, by omega⟩
        have b0 := hl.row k (m := m + 1) (by omega)
        have b1 := worth_high (el.row_digits (m + 1)) (by
          have := el.top (by omega)
          rw [hm, show (m : Int) + 1 - 1 = m by omega] at this
          simp only [row, Int.zero_add]
          rw [ite_eq_left (by omega)]; exact this)
        have b2 := radix_mono (show z ≤ m by omega)
        omega
      simp only [f_natural_subtract, dropParts, wp_seq, wp_setLoc, ev_lit]
      refine ⟨fun _ => ?_, fun q => absurd rfl q⟩
      refine wp_loop (fun f u => Drafts s u ∧ f "size" = z ∧ f "left" = j ∧ f "right" = l ∧ 0 ≤ f "borrow" ∧ f "borrow" ≤ 1 ∧
        ∃ i : Nat, f "index" = i ∧ i ≤ z ∧ Digits (u.array "work") 0 i ∧
          worth (u.array "work") 0 i - f "borrow" * 1073741824 ^ i = worth (row s j) 0 i - worth (row s l) 0 i) ?_ ?_
      · refine ⟨dv, by simp [f1], by simp [f2], by simp [f3], by simp [f4], by simp [f4], 0, by simp, by omega, fun i q => by omega, by simp [worth, f4]⟩
      rintro m g u _ ⟨dr, g1, g2, g3, g4, g5, i, g6, g7, dg, g8⟩
      simp [binary, truth, low_limb, g1, g2, g3, g6]
      refine ⟨fun le => ?_, fun lt => ?_⟩
      · obtain rfl : i = z := by omega
        have d2 : Drafts s (.mk (set u.scalar "workSize" (i : Int)) u.array) :=
          ⟨fun a m => dr.arrays a m, fun a m q => by simp [m, dr.scalars a m q]⟩
        refine intern_step (d2.still.numerals k) (by simp) (by simp; omega) (by simpa using dg) (v := max (x - y) 0) ?_ fun x a b c o => ?_
        · have wb := worth_bounds dg
          rw [yr, hj.row k (by omega)] at g8
          simp only [set_same, Int.toNat_natCast]
          have : g "borrow" = 0 ∨ g "borrow" = 1 := by omega
          rcases this with e | e <;> rw [e] at g8 <;> omega
        · exact h x a (d2.still.swells.trans b) c (d2.outside.trans o)
      · refine natural_limb_spec (dr.still.numerals k) (dr.still.numeral hl) (by omega) ?_
        have d2 := dr.trans (.result u (row u l i))
        have b1 := ej.row_digits z i (by omega)
        have b2 := el.row_digits z i (by omega)
        rw [dr.still.row] at d2 ⊢
        simp only [Int.zero_add] at b1 b2
        have r1 : row s j i = u.array "limbs" (u.array "naturalStart" j + i) := by
          simp only [row]; rw [ite_eq_left (by omega), dr.arrays _ (by decide), dr.arrays _ (by decide)]
        have e1 := dr.arrays "naturalStart" (by decide)
        simp
        rw [wrap_small (n := u.array "naturalStart" j + i) (by rw [e1]; omega) (by rw [e1]; omega), ← r1,
          wrap_small (n := row s j i - row s l i) (by omega) (by omega),
          wrap_small (n := row s j i - row s l i - g "borrow") (by omega) (by omega),
          wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
        have q := Int.emod_add_mul_ediv (row s j i - row s l i - g "borrow") 1073741824
        intros
        refine ⟨fun pos => ?_, fun neg => ?_⟩
        · refine ⟨d2.work _, i + 1, by simp, by omega, dg.snoc (by omega) (by omega), ?_⟩
          rw [worth_snoc, worth, worth, Int.zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
          grind
        · refine ⟨d2.work _, i + 1, by simp, by omega, dg.snoc (by omega) (by omega), ?_⟩
          have e : (row s j i - row s l i - g "borrow") % 1073741824 = row s j i - row s l i - g "borrow" + 1073741824 := by omega
          rw [worth_snoc, Int.pow_succ, worth, worth, Int.zero_add, e]
          grind
    simp only [dropParts, f_natural_subtract] at main
    rw [f_natural_subtract]
    generalize (Stmt.seq (.setLoc "index" (.lit 0)) (.seq (.loop _ _ _) _)) = rest at main ⊢
    simp [binary, truth]
    intro _ _
    refine natural_compare_spec k hj hl fun v hv => ?_
    simp only [set_same]
    refine ⟨fun le => ?_, fun lt => ?_⟩
    · have dr := Drafts.result s v
      refine small_natural_spec (dr.still.numerals k) (Int.le_refl 0) fun u a b c o => ?_
      exact h u a (dr.still.swells.trans b) (by rw [show max (x - y) 0 = 0 by omega]; exact c) (dr.outside.trans o)
    · exact main _ _ (s.array "naturalSize" j).toNat (.result s v) (by omega) (by simp; omega) (by simp) (by simp) (by simp) (by omega)

/-- One pass of the inner loop of the multiplication. `w` is the work array before the pass. -/
theorem carry_step {W P c a r d q m T : Int} (e : W + c * P = T) (h : r + 1073741824 * q = c + (a + d * m)) :
    W + r * P + q * (P * 1073741824) = T + a * P + d * m * P := by
  have : (r + 1073741824 * q) * P = (c + (a + d * m)) * P := by rw [h]
  grind

theorem worth_split {a : Int → Int} (b : Int) (k : Nat) : ∀ m, worth a b (k + m) = worth a b k + worth a (b + k) m * 1073741824 ^ k
  | 0 => by simp [worth]
  | m + 1 => by
    rw [← Nat.add_assoc, worth, worth_split b k m, worth, Int.pow_add,
      show b + ((k + m : Nat) : Int) = b + k + m by omega]
    grind

theorem digit_product {c a d m : Int} (c0 : 0 ≤ c) (c1 : c < 1073741824) (a0 : 0 ≤ a) (a1 : a < 1073741824)
    (d0 : 0 ≤ d) (d1 : d < 1073741824) (m0 : 0 ≤ m) (m1 : m < 1073741824) :
    0 ≤ d * m ∧ d * m ≤ 1152921502459363329 ∧ (c + (a + d * m)) / 1073741824 < 1073741824 := by
  have x := Int.mul_nonneg d0 m0
  have y := Int.mul_le_mul (show d ≤ 1073741823 by omega) (show m ≤ 1073741823 by omega) m0 (by decide)
  omega

set_option maxHeartbeats 1000000 in
/-- `natural_multiply` gives the numeral for the product. It can use fuel. -/
theorem natural_multiply_spec {n s j l x y} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x) (hl : Numeral s l y)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (h : ∀ u, Numerals u → Swells s u → Numeral u (u.scalar "result") (x * y) →
      Outside numeralNames ("fuel" :: numeralCounts) s u → 0 ≤ u.scalar "fuel" → u.scalar "fuel" ≤ s.scalar "fuel" → Q 0 u) :
    Runs program n "natural_multiply" [j, l] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    have ej := k.entry j hj.low hj.high
    have el := k.entry l hl.low hl.high
    have := ej.start; have := ej.size; have := ej.fits; have ku := k.used
    have := el.start; have := el.size; have := el.fits
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le ej.size
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le el.size
    refine runs_succ (k := f_natural_multiply) rfl rfl ?_
    simp only [f_natural_multiply, wp_seq, wp_setLoc, wp_setGlob, ev_lit, ev_load, ev_loc]
    refine fun _ _ => ⟨fun _ _ _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, by simp⟩, by simp⟩, by simp⟩, by simp⟩, by simp⟩, by simp⟩
    simp [binary]
    rw [wrap_small (by omega) (by omega)]
    have near : ∀ {u : State}, (∀ a, a ≠ "work" → u.array a = s.array a) → (∀ a, a ≠ "workSize" → a ≠ "result" → a ≠ "fuel" → u.scalar a = s.scalar a) →
        Unmoved s u ∧ Outside numeralNames ("fuel" :: numeralCounts) s u := fun a b =>
      ⟨⟨fun x m => a x (by rintro rfl; simp at m), fun x m => b x (by rintro rfl; simp at m) (by rintro rfl; simp at m) (by rintro rfl; simp at m)⟩,
        ⟨fun x m => a x (by rintro rfl; exact m (by decide)), fun x m => b x (by rintro rfl; exact m (by decide))
          (by rintro rfl; exact m (by decide)) (by rintro rfl; exact m (by decide))⟩⟩
    refine (wp_loop (Q := fun r f u => r = .next ∧ f "left" = j ∧ f "right" = l ∧ f "leftSize" = p ∧ f "rightSize" = q ∧
        (∀ a, a ≠ "work" → u.array a = s.array a) ∧ (∀ a, a ≠ "workSize" → a ≠ "result" → a ≠ "fuel" → u.scalar a = s.scalar a) ∧
        u.scalar "workSize" = p + q ∧ u.scalar "fuel" = s.scalar "fuel" ∧ ∀ i : Nat, i < p + q → u.array "work" i = 0)
      (fun f u => f "left" = j ∧ f "right" = l ∧ f "leftSize" = p ∧ f "rightSize" = q ∧
        (∀ a, a ≠ "work" → u.array a = s.array a) ∧ (∀ a, a ≠ "workSize" → a ≠ "result" → a ≠ "fuel" → u.scalar a = s.scalar a) ∧
        u.scalar "workSize" = p + q ∧ u.scalar "fuel" = s.scalar "fuel" ∧ ∃ o : Nat, f "outer" = o ∧ o ≤ p + q ∧ ∀ i : Nat, i < o → u.array "work" i = 0)
      ?_ ?_).mono ?_
    · refine ⟨by simp, by simp, by simp [hp], by simp [hq], fun _ _ => rfl, fun a m _ _ => by simp [m], by simp [hp, hq], by simp, 0, by simp, by omega, fun i z => by omega⟩
    · rintro m f u _ ⟨f1, f2, f3, f4, a1, a2, a3, a4, o, f5, f6, f7⟩
      simp [binary, truth, a3, f1, f2, f3, f4, f5, a4]
      refine ⟨fun le => ⟨a1, a2, fun i z => f7 i (by omega)⟩, fun lt => ?_⟩
      intros
      rw [wrap_small (by omega) (by omega)]
      refine ⟨fun a z => by simp [z, a1 a z], a2, o + 1, by simp, by omega, fun i z => ?_⟩
      by_cases w : i = o
      · simp [setAt, w]
      · simp [setAt, show (i : Int) ≠ o by omega, f7 i (by omega)]
    rintro _ f u ⟨rfl, f1, f2, f3, f4, a1, a2, a3, a4, a5⟩
    refine ⟨fun _ => ?_, by simp⟩
    refine wp_loop (fun f u => f "left" = j ∧ f "right" = l ∧ f "leftSize" = p ∧ f "rightSize" = q ∧
        (∀ a, a ≠ "work" → u.array a = s.array a) ∧ (∀ a, a ≠ "workSize" → a ≠ "result" → a ≠ "fuel" → u.scalar a = s.scalar a) ∧
        u.scalar "workSize" = p + q ∧ 0 ≤ u.scalar "fuel" ∧ u.scalar "fuel" ≤ s.scalar "fuel" ∧
        ∃ o : Nat, f "outer" = o ∧ o ≤ p ∧ Digits (u.array "work") 0 (o + q) ∧
          worth (u.array "work") 0 (o + q) = worth (row s j) 0 o * y) ?_ ?_
    · refine ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f4], a1, a2, a3, by omega, by omega, 0, by simp, by omega, fun i z => ?_, ?_⟩
      · simp [a5 i (by omega)]
      · rw [worth_more (k := 0) (by omega) fun i _ z => by simpa using a5 i (by omega)]; simp [worth]
    clear f1 f2 f3 f4 a1 a2 a3 a4 a5 f u
    rintro m f u _ ⟨f1, f2, f3, f4, a1, a2, a3, a4, a4', o, f5, f6, dg, f7⟩
    have nu := near a1 a2
    simp [binary, truth, f1, f2, f3, f4, f5]
    refine ⟨fun le => ?_, fun lt => ?_⟩
    · obtain rfl : o = p := by omega
      refine intern_step (nu.1.numerals k) (by omega) (by omega) (v := x * y) (by rw [a3]; exact dg)
        (by rw [a3, show ((o : Int) + q).toNat = o + q by omega, f7, hj.row k (by omega)]) fun x a b c w => ?_
      have fx := w.scalars "fuel" (by decide)
      exact h x a (nu.1.swells.trans b) c (nu.2.trans ⟨w.arrays, fun a m => w.scalars a fun z => m (.tail _ z)⟩) (by omega) (by omega)
    · intro _ _ _ _
      have e1 := a1 "naturalStart" (by decide)
      have e2 := a1 "limbs" (by decide)
      have r1 : row s j o = u.array "limbs" (u.array "naturalStart" j + o) := by
        simp only [row]; rw [ite_eq_left (by omega), e1, e2]
      have r2 : ∀ i : Nat, i < q → row s l i = u.array "limbs" (u.array "naturalStart" l + i) := fun i z => by
        simp only [row]; rw [ite_eq_left (by omega), e1, e2]
      have d1 := ej.row_digits p o (by omega)
      simp only [Int.zero_add] at d1
      rw [wrap_small (n := u.array "naturalStart" j + o) (by rw [e1]; omega) (by rw [e1]; omega), ← r1,
        wrap_small (n := 1 + (q : Int) / 64) (by omega) (by omega),
        wrap_small (n := u.scalar "fuel" - (1 + (q : Int) / 64)) (by omega) (by omega)]
      intro fu
      refine (wp_loop (Q := fun r g v => r = .next ∧ g "left" = j ∧ g "right" = l ∧ g "leftSize" = p ∧ g "rightSize" = q ∧
          g "outer" = o ∧ 0 ≤ g "carry" ∧ g "carry" < 1073741824 ∧
          (∀ a, a ≠ "work" → v.array a = u.array a) ∧
          v.scalar = set u.scalar "fuel" (u.scalar "fuel" - (1 + (q : Int) / 64)) ∧
          Digits (v.array "work") 0 (o + q) ∧
          worth (v.array "work") 0 (o + q) + g "carry" * 1073741824 ^ (o + q) = worth (row s j) 0 (o + 1) * y)
        (fun g v => g "left" = j ∧ g "right" = l ∧ g "leftSize" = p ∧ g "rightSize" = q ∧
          g "outer" = o ∧ g "digit" = row s j o ∧ 0 ≤ g "carry" ∧ g "carry" < 1073741824 ∧
          (∀ a, a ≠ "work" → v.array a = u.array a) ∧
          v.scalar = set u.scalar "fuel" (u.scalar "fuel" - (1 + (q : Int) / 64)) ∧
          Digits (v.array "work") 0 (o + q) ∧
          ∃ i : Nat, g "inner" = i ∧ i ≤ q ∧ (∀ a : Nat, o + i ≤ a → v.array "work" a = u.array "work" a) ∧
            worth (v.array "work") 0 (o + i) + g "carry" * 1073741824 ^ (o + i) =
              worth (u.array "work") 0 (o + i) + row s j o * worth (row s l) 0 i * 1073741824 ^ o) ?_ ?_).mono ?_
      · refine ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f4], by simp [f5], by simp, by simp, by simp, fun _ _ => rfl,
          rfl, dg, 0, by simp, by omega, fun _ _ => rfl, by simp [worth]⟩
      · rintro m g v _ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, h1, h2, i, h3, h4, h5, h6⟩
        simp [binary, truth, low_limb, g1, g2, g3, g4, g5, g6, h3]
        refine ⟨fun le => ?_, fun lt => ?_⟩
        · obtain rfl : i = q := by omega
          refine ⟨g7, g8, g9, h1, h2, ?_⟩
          rw [h6, f7, hl.row k (by omega), worth, Int.zero_add]; grind
        · intros
          have w1 : wrap ((o : Int) + i) = ((o + i : Nat) : Int) := by rw [wrap_small (by omega) (by omega)]; omega
          have b2 := el.row_digits q i (by omega)
          have b3 := h2 (o + i) (by omega)
          simp only [Int.zero_add] at b2 b3
          obtain ⟨x1, x2, x3⟩ := digit_product g7 g8 b3.1 b3.2 d1.1 d1.2 b2.1 b2.2
          have e3 : v.array "naturalStart" l = s.array "naturalStart" l := by rw [g9 _ (by decide), e1]
          rw [w1, wrap_small (n := v.array "naturalStart" l + i) (by omega) (by omega), g9 "naturalStart" (by decide),
            g9 "limbs" (by decide), ← r2 i lt, wrap_small (n := row s j o * row s l i) (by omega) (by omega),
            wrap_small (n := v.array "work" ((o + i : Nat) : Int) + row s j o * row s l i) (by omega) (by omega),
            wrap_small (n := g "carry" + (v.array "work" ((o + i : Nat) : Int) + row s j o * row s l i)) (by omega) (by omega),
            wrap_small (n := (i : Int) + 1) (by omega) (by omega)]
          refine ⟨by omega, x3, fun a z => by simp [z, g9 a z], h1, fun a z => ?_, i + 1, by simp, by omega, fun a z => ?_, ?_⟩
          · by_cases w : a = o + i
            · subst w; simp only [setAt, Int.zero_add, ite_true]; omega
            · have := h2 a z
              simpa only [setAt, Int.zero_add, show (a : Int) ≠ ((o + i : Nat) : Int) by omega, ite_false] using this
          · rw [setAt, ite_eq_right (by omega)]; exact h5 a (by omega)
          · rw [← Nat.add_assoc, worth_snoc, Int.pow_succ, worth, worth, Int.zero_add, Int.zero_add, ← h5 (o + i) (by omega)]
            have z := Int.emod_add_mul_ediv (g "carry" + (v.array "work" ((o + i : Nat) : Int) + row s j o * row s l i)) 1073741824
            have := carry_step h6 z
            rw [this, Int.pow_add]; grind
      · rintro _ g v ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, h1, h2, h3⟩
        simp [g1, g2, g3, g4, g5, binary]
        intros
        have w1 : wrap ((o : Int) + q) = ((o + q : Nat) : Int) := by rw [wrap_small (by omega) (by omega)]; omega
        rw [w1, wrap_small (n := (o : Int) + 1) (by omega) (by omega)]
        refine ⟨fun a z => by simp [z, g8 a z, a1 a z], fun a z1 z2 z3 => by simp [h1, z3, a2 a z1 z2 z3], by simp [h1, a3],
          by simp [h1]; omega, by simp [h1]; omega, o + 1, by simp, by omega, ?_, ?_⟩
        · rw [show o + 1 + q = o + q + 1 by omega]; exact h2.snoc g6 g7
        · rw [show o + 1 + q = o + q + 1 by omega, worth_snoc]; exact h3

theorem low_bit (x : Int) : bits (· &&& ·) x 1 = x % 2 := by
  have h : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 1).toNat = (x % 2).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    rw [show ((1 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [bits]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [h]; omega), h]
  omega

theorem square_power (b : Int) (e : Nat) : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
  have h : e = e % 2 + 2 * (e / 2) := by omega
  conv => lhs; rw [h, Int.pow_add, Int.pow_mul]
  rw [show b ^ 2 = b * b by grind]

/-- The parts of the state that an operation on numerals keeps, with less fuel. -/
structure Reckons (s u : State) : Prop where
  numerals : Numerals u
  swells : Swells s u
  outside : Outside numeralNames ("fuel" :: numeralCounts) s u
  low : 0 ≤ u.scalar "fuel"
  high : u.scalar "fuel" ≤ s.scalar "fuel"

theorem Reckons.trans {s t u} (h : Reckons s t) (k : Reckons t u) : Reckons s u :=
  ⟨k.numerals, h.swells.trans k.swells, h.outside.trans k.outside, k.low, Int.le_trans k.high h.high⟩

theorem Reckons.of {s u} (f : 0 ≤ s.scalar "fuel") (a : Numerals u) (b : Swells s u)
    (o : Outside numeralNames numeralCounts s u) : Reckons s u := by
  have e := o.scalars "fuel" (by decide)
  exact ⟨a, b, ⟨o.arrays, fun a m => o.scalars a fun z => m (.tail _ z)⟩, by omega, by omega⟩

/-- `natural_power` gives the numeral for the power. It can use fuel. -/
theorem natural_power_spec {n s j x} {e : Nat} {Q : Int → State → Prop} (k : Numerals s) (hj : Numeral s j x)
    (fl : 0 ≤ s.scalar "fuel" ∧ s.scalar "fuel" < 2 ^ 62)
    (h : ∀ u, Reckons s u → Numeral u (u.scalar "result") (x ^ e) → Q 0 u) :
    Runs program n "natural_power" [j, e] s Q := by
  cases n with
  | zero => exact runs_zero
  | succ n =>
    refine runs_succ (k := f_natural_power) rfl rfl ?_
    simp [f_natural_power]
    refine small_natural_spec k (by decide) fun u0 a0 b0 c0 o0 => ?_
    have r0 := Reckons.of fl.1 a0 b0 o0
    refine wp_loop (fun f u => Reckons s u ∧ ∃ (v b : Int) (p : Nat), Numeral u (f "value") v ∧ f "exponent" = p ∧
      (0 < p → Numeral u (f "square") b) ∧ v * b ^ p = x ^ e) ?_ ?_
    · exact ⟨r0, 1, x, e, by simpa using c0, by simp, fun _ => by simpa using hj.swells k b0, by simp⟩
    rintro m f u _ ⟨r, v, b, p, h1, h2, h3, h4⟩
    simp [binary, truth, low_bit, h2]
    refine ⟨fun z => ?_, fun pos => ?_⟩
    · subst z
      have d := Drafts.result u (f "value")
      refine h _ (r.trans (.of r.low (d.still.numerals r.numerals) d.still.swells d.outside)) ?_
      simpa using d.still.numeral (by rw [← h4]; simpa using h1)
    have hb := h3 pos
    have sq := square_power b p
    have next : ∀ (i : Int) (y : State) (w : Int), Reckons s y → Numeral y i w → Numeral y (f "square") b →
        w * (b * b) ^ (p / 2) = x ^ e →
        (0 < (p : Int) / 2 → Runs program m "natural_multiply" [f "square", f "square"] y fun _ t => Reckons s t ∧
          ∃ v, Numeral t i v ∧ ∃ (c : Int) (q : Nat), (p : Int) / 2 = q ∧ (0 < q → Numeral t (t.scalar "result") c) ∧ v * c ^ q = x ^ e) ∧
        ((p : Int) / 2 ≤ 0 → Reckons s y ∧ ∃ v, Numeral y i v ∧ ∃ (c : Int) (q : Nat), (p : Int) / 2 = q ∧
          (0 < q → Numeral y (f "square") c) ∧ v * c ^ q = x ^ e) := by
      intro i y w ry k1 k2 k4
      refine ⟨fun _ => ?_, fun z => ⟨ry, w, k1, b * b, p / 2, by omega, fun q => absurd q (by omega), k4⟩⟩
      refine natural_multiply_spec ry.numerals k2 k2 ⟨ry.low, by have := ry.high; omega⟩ fun t a b c o l1 l2 => ?_
      exact ⟨ry.trans ⟨a, b, o, l1, l2⟩, w, k1.swells ry.numerals b, _, p / 2, by omega, fun _ => c, k4⟩
    refine ⟨fun odd => ?_, fun even => next _ u v r h1 hb ?_⟩
    · refine natural_multiply_spec r.numerals h1 hb ⟨r.low, by have := r.high; omega⟩ fun t a w c o l1 l2 => ?_
      refine next _ t _ (r.trans ⟨a, w, o, l1, l2⟩) c (hb.swells r.numerals w) ?_
      rw [← h4, sq, show p % 2 = 1 by omega]; grind
    · rw [← h4, sq, show p % 2 = 0 by omega]; grind

end Lanoda.Shell
