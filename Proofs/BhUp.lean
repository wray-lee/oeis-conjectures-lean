import Proofs.BhStep
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The upper bound

For every `w ≠ 1` in type B there is a transposition `t` with `phi n (w * t) + dis n t ≤ phi n w`.
-/

namespace Bargain
open Finset

variable {n : ℕ} {w v t : Equiv.Perm ℤ}

/-- The conclusion of every case. -/
def Good (n : ℕ) (w : Equiv.Perm ℤ) : Prop :=
  ∃ t, (∃ x y, TB n t x y) ∧ phi n (w * t) + dis n t ≤ phi n w

theorem off1 {a b i : ℤ} (h : Tr n t a b) (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n)
    (hi : i ∈ Icc (1 : ℤ) n) (h1 : i ≠ a) (h2 : i ≠ b) : t i = i :=
  h.fix i (fun c => h1 (cl_unique hi ha c)) (fun c => h2 (cl_unique hi hb c))

theorem off2 {a b i : ℤ} (h : Tr n t a (-b)) (ha : a ∈ Icc (1 : ℤ) n) (hb : b ∈ Icc (1 : ℤ) n)
    (hi : i ∈ Icc (1 : ℤ) n) (h1 : i ≠ a) (h2 : i ≠ b) : t i = i :=
  h.fix i (fun c => h1 (cl_unique hi ha c))
    (fun c => h2 (cl_unique hi hb (c.trans (Or.inr ⟨0, by ring⟩))))

theorem off3 {a y i : ℤ} (h : Tr n t a y) (hc : Cl n y a) (ha : a ∈ Icc (1 : ℤ) n)
    (hi : i ∈ Icc (1 : ℤ) n) (h1 : i ≠ a) : t i = i :=
  h.fix i (fun c => h1 (cl_unique hi ha c)) (fun c => h1 (cl_unique hi ha (c.trans hc)))

theorem cc3 {a : ℤ} : Cl n (2 * n + 2 - a) a := Or.inr ⟨1, by ring⟩
theorem cc4 {a : ℤ} : Cl n (-(2 * n + 2) - a) a := Or.inr ⟨-1, by ring⟩

theorem nb1 {a b j : ℤ} (hw : InC n w) (h : TB n t a b) (ha : a ∈ Icc (1 : ℤ) n)
    (hb : b ∈ Icc (1 : ℤ) n) (hab : a < b) (hj : Bad n (w * t) j) :
    Bad n w j ∨ (a ≤ j ∧ j < b ∧ |w b| ≤ j) := by
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  have e : |b| = b := abs_of_pos (by omega)
  have e' : |a| = a := abs_of_pos (by omega)
  have := newbad hw h.toTr h.b ha 0 (fun _ => by simpa [e] using hb'.2) hj
  simp only [mul_zero, add_zero, e, e'] at this
  rcases this with c | c | c
  · exact Or.inl c
  · exact Or.inr c
  · omega

theorem nb2 {a b j : ℤ} (hw : InC n w) (h : TB n t a (-b)) (ha : a ∈ Icc (1 : ℤ) n)
    (hb : b ∈ Icc (1 : ℤ) n) (hab : a < b) (hj : Bad n (w * t) j) :
    Bad n w j ∨ (a ≤ j ∧ j < b ∧ |w b| ≤ j) := by
  have ha' := mem_Icc.1 ha
  have hb' := mem_Icc.1 hb
  have e : |b| = b := abs_of_pos (by omega)
  have e' : |a| = a := abs_of_pos (by omega)
  have := newbad hw h.toTr h.b ha 0 (fun _ => by simpa [e] using hb'.2) hj
  simp only [mul_zero, add_zero, hw.odd, abs_neg, e, e'] at this
  rcases this with c | c | c
  · exact Or.inl c
  · exact Or.inr c
  · omega

theorem nb3 {a y j : ℤ} (hw : InC n w) (h : TB n t a y) (hc : Cl n y a) (ha : a ∈ Icc (1 : ℤ) n)
    (hj : Bad n (w * t) j) : Bad n w j ∨ (a ≤ j ∧ |w y| ≤ j) := by
  rcases newbad hw h.toTr h.b ha 0 (fun c => absurd hc.symm c) hj with c | c | c
  · exact Or.inl c
  · exact Or.inr ⟨c.1, c.2.2⟩
  · exact absurd hc.symm c.1

theorem not_odd {j : ℤ} (h : Bad n v j) {k : ℤ} (hk : nc v j = k) (he : Even k) : False := by
  have := h.o; rw [hk] at this; exact (Int.not_odd_iff_even.2 he) this

theorem exists_other (hw : InB n w) {y : ℤ} (h0 : 0 < y) (h1 : w y < 0) :
    ∃ z, 0 < z ∧ w z < 0 ∧ z ≠ y := by
  by_contra hc
  push_neg at hc
  have : {i : ℤ | 0 < i ∧ w i < 0} = {y} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => hc i h.1 h.2, by rintro rfl; exact ⟨h0, h1⟩⟩
  have h2 := hw.2
  rw [this, Set.ncard_singleton] at h2
  exact absurd h2 (by decide)

/-- A negative value outside of the window comes from a large value in the window. -/
theorem rep_neg (hw : InC n w) {z : ℤ} (h0 : 0 < z) (h1 : w z < 0) (h2 : (n : ℤ) < z) :
    ∃ r ∈ Icc (1 : ℤ) n, ∃ k : ℤ, 1 ≤ k ∧ (2 * n + 2 : ℤ) ≤ (2 * n + 2) * k ∧
      ((z = r + (2 * n + 2) * k ∧ w r < -((2 * n + 2) * k)) ∨
        (z = -r + (2 * n + 2) * k ∧ (2 * n + 2) * k < w r)) := by
  obtain ⟨r, hr, k, e⟩ := exists_rep (hw.nonfix (x := z) (by omega))
  have hr' := mem_Icc.1 hr
  have hk : 1 ≤ k := by
    by_contra hk
    have : (2 * n + 2 : ℤ) * k ≤ 0 := by nlinarith
    omega
  refine ⟨r, hr, k, hk, by nlinarith, ?_⟩
  rcases e with e | e
  · left; refine ⟨e, ?_⟩
    rw [e, hw.shiftk] at h1; omega
  · right; refine ⟨e, ?_⟩
    rw [e, hw.shiftk, hw.odd] at h1; omega

/-- Case A: there is a bad place. -/
theorem caseA (hw : InB n w) {j0 : ℤ} (h0 : Bad n w j0) : Good n w := by
  have hC := hw.1
  have j1 := h0.l
  have j2 := h0.u
  have inside : ∀ i ∈ Icc (1 : ℤ) j0, |w i| ≤ j0 := fun i hi => by
    have := mem_Icc.1 hi
    exact (h0.p i).2 (by rw [abs_of_pos] <;> omega)
  -- a negative value after j0
  obtain ⟨z, hz, hz'⟩ : ∃ z, j0 < z ∧ w z < 0 := by
    by_contra hc
    push_neg at hc
    have e : {i : ℤ | 0 < i ∧ w i < 0} = ((Icc (1 : ℤ) j0).filter fun i => w i < 0 : Finset ℤ) := by
      ext i
      simp only [Set.mem_ofPred_eq, coe_filter, mem_Icc]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨⟨by omega, ?_⟩, b⟩
        by_contra hi; have := hc i (by omega); omega
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    have h2 := hw.2
    rw [e, Set.ncard_coe_finset] at h2
    have h3 := h0.o
    have : nc w j0 = #((Icc (1 : ℤ) j0).filter fun i => w i < 0) := by
      unfold nc
      rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [this] at h3
    exact (Int.not_odd_iff_even.2 (by exact_mod_cast h2)) h3
  by_cases hS : ∃ y, j0 < y ∧ y ≤ n ∧ w y < 0
  · -- the first such place
    obtain ⟨y, ⟨y0, yn, yneg⟩, ymin⟩ : ∃ y, (j0 < y ∧ y ≤ n ∧ w y < 0) ∧
        ∀ i, j0 < i → i < y → 0 ≤ w i := by
      have hne : ((Ioc j0 (n : ℤ)).filter fun i => w i < 0).Nonempty := by
        obtain ⟨y, a, b, c⟩ := hS
        exact ⟨y, mem_filter.2 ⟨mem_Ioc.2 ⟨a, b⟩, c⟩⟩
      have hm := min'_mem _ hne
      set y := ((Ioc j0 (n : ℤ)).filter fun i => w i < 0).min' hne with hy
      rw [mem_filter, mem_Ioc] at hm
      refine ⟨y, ⟨hm.1.1, hm.1.2, hm.2⟩, fun i a b => ?_⟩
      by_contra hc
      have := min'_le ((Ioc j0 (n : ℤ)).filter fun i => w i < 0) i
        (mem_filter.2 ⟨mem_Ioc.2 ⟨a, by omega⟩, by omega⟩)
      omega
    have yW : y ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨by omega, yn⟩
    have ncy : nc w (y - 1) = nc w j0 := nc_ext (by omega) fun i a b => ymin i a (by omega)
    by_cases hP : Pres w (y - 1)
    · -- y - 1 is bad
      have hb : Bad n w (y - 1) := ⟨by omega, by omega, hP, by rw [ncy]; exact h0.o⟩
      have wy : y ≤ -w y := by
        by_contra hc
        have := (hP y).1 (by rw [abs_of_neg yneg]; omega)
        rw [abs_of_pos (by omega)] at this; omega
      have wya : ¬ |w y| ≤ y - 1 := by rw [abs_of_neg yneg]; omega
      obtain ⟨a, aW, ay, ha⟩ : ∃ a ∈ Icc (1 : ℤ) n, a < y ∧ (w a = y - 1 ∨ w a = -(y - 1)) := by
        obtain ⟨i, hi⟩ := w.surjective (y - 1)
        have h1 := (hP i).1 (by rw [hi, abs_of_nonneg] <;> omega)
        have i0 : i ≠ 0 := by rintro rfl; rw [hC.zero] at hi; omega
        rcases lt_or_gt_of_ne i0 with c | c
        · rw [abs_of_neg c] at h1
          exact ⟨-i, mem_Icc.2 ⟨by omega, by omega⟩, by omega, Or.inr (by rw [hC.odd, hi])⟩
        · rw [abs_of_pos c] at h1
          exact ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, by omega, Or.inl hi⟩
      have aW' := mem_Icc.1 aW
      rcases ha with ha | ha
      · obtain ⟨t, h⟩ := ex1 aW yW (by omega)
        have hc : ¬ Cl n a y := fun c => by have := cl_unique aW yW c; omega
        refine ⟨t, ⟨_, _, h⟩, phi_step' (k := y - 1) ?_ ?_ hb ?_⟩
        · rw [dis_diff hC h.toTr hc, h.toTr.dis_diff hc, ha,
            abs_of_neg (show w y - a < 0 by omega), abs_of_nonneg (show 0 ≤ y - 1 - a by omega),
            abs_of_neg (show y - 1 - y < 0 by omega), abs_of_neg (show w y - y < 0 by omega),
            abs_of_pos (show 0 < y - a by omega)]
          omega
        · intro j hj
          rcases nb1 hC h aW yW ay hj with c | c
          · exact c
          · omega
        · intro hj
          have := (hj.p a).2 (by rw [abs_of_pos] <;> omega)
          rw [Equiv.Perm.mul_apply, h.tx] at this
          exact wya this
      · obtain ⟨t, h⟩ := ex2 aW yW (by omega)
        have hc : ¬ Cl n a (-y) := fun c => by
          have := cl_unique aW yW (c.trans (Or.inr ⟨0, by ring⟩)); omega
        refine ⟨t, ⟨_, _, h⟩, phi_step' (k := y - 1) ?_ ?_ hb ?_⟩
        · rw [dis_diff hC h.toTr hc, h.toTr.dis_diff hc, hC.odd, ha,
            abs_of_nonneg (show 0 ≤ -w y - a by omega),
            abs_of_neg (show -(y - 1) - a < 0 by omega),
            abs_of_pos (show 0 < -(y - 1) - -y by omega),
            abs_of_pos (show 0 < -w y - -y by omega), abs_of_neg (show -y - a < 0 by omega)]
          omega
        · intro j hj
          rcases nb2 hC h aW yW ay hj with c | c
          · exact c
          · omega
        · intro hj
          have := (hj.p a).2 (by rw [abs_of_pos] <;> omega)
          rw [Equiv.Perm.mul_apply, h.tx, hC.odd, abs_neg] at this
          exact wya this
    · -- y - 1 is not preserved
      obtain ⟨x, hx, hxy⟩ := exists_out hC hP
      have hx' := mem_Icc.1 hx
      have xj : j0 < x := by
        by_contra hc
        have := inside x (mem_Icc.2 ⟨hx'.1, by omega⟩); omega
      have wx := ymin x xj (by omega)
      rw [abs_of_nonneg wx] at hxy
      have xW : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hx'.1, by omega⟩
      obtain ⟨t, h⟩ := ex1 xW yW (by omega)
      refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) (by omega)) ?_⟩
      intro j hj
      rcases nb1 hC h xW yW (by omega) hj with c | c
      · exact c
      · exfalso
        have hju := hj.u
        refine not_odd hj (nc_ext1 (w := w) xj c.1 j1 (fun i hi => ?_) ?_ fun i a b c' => ?_)
          (h0.o.add_odd (by decide))
        · have := mem_Icc.1 hi
          rw [Equiv.Perm.mul_apply, off1 h.toTr xW yW (mem_Icc.2 ⟨this.1, by omega⟩) (by omega)
            (by omega)]
        · rw [Equiv.Perm.mul_apply, h.tx]; exact yneg
        · rw [Equiv.Perm.mul_apply, off1 h.toTr xW yW (mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
            (by omega)]
          exact ymin i a (by omega)
  · -- no negative value in the rest of the window
    push_neg at hS
    have zn : (n : ℤ) < z := by
      by_contra hc; have := hS z hz (by omega); omega
    obtain ⟨r, rW, k, _, hk, e⟩ := rep_neg hC (by omega) hz' zn
    have rW' := mem_Icc.1 rW
    have rj : j0 < r := by
      by_contra hc
      have := abs_le.1 (inside r (mem_Icc.2 ⟨rW'.1, by omega⟩))
      omega
    have wr := hS r rj rW'.2
    have wr' : (2 * n + 2 : ℤ) < w r := by omega
    obtain ⟨t, h⟩ := ex3 rW
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) ?_) ?_⟩
    · rw [hC.refl']; omega
    intro j hj
    rcases nb3 hC h cc3 rW hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      refine not_odd hj (nc_ext1 (w := w) rj c.1 j1 (fun i hi => ?_) ?_ fun i a b c' => ?_)
        (h0.o.add_odd (by decide))
      · have := mem_Icc.1 hi
        rw [Equiv.Perm.mul_apply, off3 h.toTr cc3 rW (mem_Icc.2 ⟨this.1, by omega⟩) (by omega)]
      · rw [Equiv.Perm.mul_apply, h.tx, hC.refl']; omega
      · rw [Equiv.Perm.mul_apply, off3 h.toTr cc3 rW (mem_Icc.2 ⟨by omega, by omega⟩) c']
        exact hS i a (by omega)

/-- Case B2: no bad place, at least two negative values in the window. -/
theorem caseB2 (hw : InB n w) (nb : ∀ j, ¬ Bad n w j) {a b : ℤ} (aW : a ∈ Icc (1 : ℤ) n)
    (bW : b ∈ Icc (1 : ℤ) n) (hab : a < b) (ha : w a < 0) (hb : w b < 0)
    (hpos : ∀ i ∈ Icc (1 : ℤ) n, i < b → i ≠ a → 0 ≤ w i) : Good n w := by
  have hC := hw.1
  have aW' := mem_Icc.1 aW
  have bW' := mem_Icc.1 bW
  have aa : |w a| = -w a := abs_of_neg ha
  have ab : |w b| = -w b := abs_of_neg hb
  by_cases h3 : -w b < a ∧ -w b < -w a
  · -- n3
    have hP : ¬ Pres w (a - 1) := fun hP => by
      have := (hP b).1 (by omega); rw [abs_of_pos (by omega)] at this; omega
    obtain ⟨x, hx, hxy⟩ := exists_out hC hP
    have hx' := mem_Icc.1 hx
    have xW : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hx'.1, by omega⟩
    have wx := hpos x xW (by omega) (by omega)
    rw [abs_of_nonneg wx] at hxy
    obtain ⟨t, h⟩ := ex1 xW aW (by omega)
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) (by omega)) ?_⟩
    intro j hj
    rcases nb1 hC h xW aW (by omega) hj with c | c
    · exact c
    · exfalso
      have := (hj.p b).1 (by
        rw [Equiv.Perm.mul_apply, off1 h.toTr xW aW bW (by omega) (by omega)]; omega)
      rw [abs_of_pos (by omega)] at this; omega
  by_cases h1 : b ≤ -w a
  · -- n1
    obtain ⟨t, h⟩ := ex2 aW bW (by omega)
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr.symm (by omega) ?_ (by omega)) ?_⟩
    · rw [hC.odd]; omega
    intro j hj
    rcases nb2 hC h aW bW hab hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      refine not_odd hj (nc_zero fun i hi => ?_) (by decide)
      have hi' := mem_Icc.1 hi
      have iW : i ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hi'.1, by omega⟩
      by_cases e : i = a
      · rw [e, Equiv.Perm.mul_apply, h.tx, hC.odd]; omega
      · rw [Equiv.Perm.mul_apply, off2 h.toTr aW bW iW e (by omega)]
        exact hpos i iW (by omega) e
  · -- n2
    have hP : ¬ Pres w (b - 1) := fun hP => nb (b - 1) ⟨by omega, by omega, hP, by
      rw [nc_one (a := a) (mem_Icc.2 ⟨aW'.1, by omega⟩) ha fun i hi e => ?_]
      · decide
      · have := mem_Icc.1 hi
        exact hpos i (mem_Icc.2 ⟨this.1, by omega⟩) (by omega) e⟩
    obtain ⟨x, hx, hxy⟩ := exists_out hC hP
    have hx' := mem_Icc.1 hx
    have xW : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hx'.1, by omega⟩
    have xa : x ≠ a := by rintro rfl; omega
    have wx := hpos x xW (by omega) xa
    rw [abs_of_nonneg wx] at hxy
    obtain ⟨t, h⟩ := ex1 xW bW (by omega)
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) (by omega)) ?_⟩
    intro j hj
    rcases nb1 hC h xW bW (by omega) hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      have ta : t a = a := off1 h.toTr xW bW aW xa.symm (by omega)
      by_cases aj : a ≤ j
      · refine not_odd hj (nc_two (a := x) (b := a) (mem_Icc.2 ⟨hx'.1, c.1⟩)
          (mem_Icc.2 ⟨aW'.1, aj⟩) xa ?_ ?_ fun i hi e1 e2 => ?_) (by decide)
        · rw [Equiv.Perm.mul_apply, h.tx]; exact hb
        · rw [Equiv.Perm.mul_apply, ta]; exact ha
        · have hi' := mem_Icc.1 hi
          have iW : i ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hi'.1, by omega⟩
          rw [Equiv.Perm.mul_apply, off1 h.toTr xW bW iW e1 (by omega)]
          exact hpos i iW (by omega) e2
      · have := (hj.p a).1 (by rw [Equiv.Perm.mul_apply, ta]; omega)
        rw [abs_of_pos (by omega)] at this; omega

/-- Case B1: no bad place, exactly one negative value in the window. -/
theorem caseB1 (hw : InB n w) {a : ℤ} (aW : a ∈ Icc (1 : ℤ) n) (ha : w a < 0)
    (hpos : ∀ i ∈ Icc (1 : ℤ) n, i ≠ a → 0 ≤ w i) : Good n w := by
  have hC := hw.1
  have aW' := mem_Icc.1 aW
  have aa : |w a| = -w a := abs_of_neg ha
  by_cases hbig : ∃ i ∈ Icc (1 : ℤ) n, (2 * n + 2 : ℤ) < w i
  · obtain ⟨i, iW, hi⟩ := hbig
    have iW' := mem_Icc.1 iW
    have ia : i ≠ a := by rintro rfl; omega
    have av : |2 * n + 2 - w i| = w i - (2 * n + 2) := by rw [abs_of_neg] <;> omega
    by_cases h1 : w i - (2 * n + 2) < a ∧ w i - (2 * n + 2) < -w a
    · -- o1
      have hP : ¬ Pres w (a - 1) := fun hP => by
        have := (hP (2 * n + 2 - i)).1 (by rw [hC.refl', av]; omega)
        rw [abs_of_pos (by omega)] at this; omega
      obtain ⟨x, hx, hxy⟩ := exists_out hC hP
      have hx' := mem_Icc.1 hx
      have xW : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hx'.1, by omega⟩
      have wx := hpos x xW (by omega)
      rw [abs_of_nonneg wx] at hxy
      obtain ⟨t, h⟩ := ex1 xW aW (by omega)
      refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) (by omega)) ?_⟩
      intro j hj
      rcases nb1 hC h xW aW (by omega) hj with c | c
      · exact c
      · exfalso
        have hju := hj.u
        obtain ⟨p, p1, p2, hp⟩ : ∃ p : ℤ, 1 ≤ p ∧ p ≤ n ∧ t p = i := by
          by_cases e : i = x
          · exact ⟨a, aW'.1, aW'.2, by rw [h.ty, e]⟩
          · exact ⟨i, iW'.1, iW'.2, off1 h.toTr xW aW iW e ia⟩
        have := (hj.p (2 * n + 2 - p)).1 (by
          rw [Equiv.Perm.mul_apply, h.c.refl', hp, hC.refl', av]; omega)
        rw [abs_of_pos (by omega)] at this; omega
    · -- o2
      obtain ⟨t, h⟩ := ex3 iW
      refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) ?_) ?_⟩
      · rw [hC.refl']; omega
      intro j hj
      rcases nb3 hC h cc3 iW hj with c | c
      · exact c
      · exfalso
        have hju := hj.u
        rw [hC.refl', av] at c
        have ta : t a = a := off3 h.toTr cc3 iW aW ia.symm
        by_cases aj : a ≤ j
        · refine not_odd hj (nc_two (a := i) (b := a) (mem_Icc.2 ⟨iW'.1, c.1⟩)
            (mem_Icc.2 ⟨aW'.1, aj⟩) ia ?_ ?_ fun k hk e1 e2 => ?_) (by decide)
          · rw [Equiv.Perm.mul_apply, h.tx, hC.refl']; omega
          · rw [Equiv.Perm.mul_apply, ta]; exact ha
          · have hk' := mem_Icc.1 hk
            have kW : k ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hk'.1, by omega⟩
            rw [Equiv.Perm.mul_apply, off3 h.toTr cc3 iW kW e1]
            exact hpos k kW e2
        · have := (hj.p a).1 (by rw [Equiv.Perm.mul_apply, ta]; omega)
          rw [abs_of_pos (by omega)] at this; omega
  · -- the value at a is small
    push_neg at hbig
    have hA : w a < -(2 * n + 2) := by
      obtain ⟨z, z0, z1, z2⟩ := exists_other hw (by omega : 0 < a) ha
      have zn : (n : ℤ) < z := by
        by_contra hc; have := hpos z (mem_Icc.2 ⟨by omega, by omega⟩) z2; omega
      obtain ⟨r, rW, k, _, hk, e | e⟩ := rep_neg hC z0 z1 zn
      · by_cases er : r = a
        · rw [er] at e; omega
        · have := hpos r rW er; omega
      · have := hbig r rW; omega
    by_cases hx : ∃ x, 1 ≤ x ∧ x < a ∧ a ≤ w x
    · -- o3
      obtain ⟨x, x1, xa, wx⟩ := hx
      have xW : x ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨x1, by omega⟩
      obtain ⟨t, h⟩ := ex1 xW aW (by omega)
      refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr xa wx (by omega)) ?_⟩
      intro j hj
      rcases nb1 hC h xW aW xa hj with c | c
      · exact c
      · have hju := hj.u; omega
    · -- o4
      push_neg at hx
      have hP : Pres w (a - 1) := pres_of hC fun i hi => by
        have hi' := mem_Icc.1 hi
        have h1 := hx i hi'.1 (by omega)
        have h2 := hpos i (mem_Icc.2 ⟨hi'.1, by omega⟩) (by omega)
        rw [abs_of_nonneg h2]; omega
      have hv : a ≤ -w a - (2 * n + 2) := by
        by_contra hc
        have := (hP (a + (2 * n + 2))).1 (by rw [hC.shift, abs_of_neg] <;> omega)
        rw [abs_of_pos (by omega)] at this; omega
      have e4 : w (-(2 * n + 2) - a) = -w a - (2 * n + 2) := by
        rw [show -(2 * n + 2 : ℤ) - a = -(a + (2 * n + 2)) by ring, hC.odd, hC.shift]; ring
      obtain ⟨t, h⟩ := ex4 aW
      refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr.symm (by omega) (by omega) (by omega)) ?_⟩
      intro j hj
      rcases nb3 hC h cc4 aW hj with c | c
      · exact c
      · exfalso
        have hju := hj.u
        refine not_odd hj (nc_zero fun i hi => ?_) (by decide)
        have hi' := mem_Icc.1 hi
        have iW : i ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hi'.1, by omega⟩
        by_cases e : i = a
        · rw [e, Equiv.Perm.mul_apply, h.tx, e4]; omega
        · rw [Equiv.Perm.mul_apply, off3 h.toTr cc4 aW iW e]
          exact hpos i iW e

/-- Case B0: no negative value in the window. -/
theorem caseB0 (hw : InB n w) (h1 : w ≠ 1) (hpos : ∀ i ∈ Icc (1 : ℤ) n, 0 ≤ w i) :
    Good n w := by
  have hC := hw.1
  by_cases hbig : ∃ i ∈ Icc (1 : ℤ) n, (2 * n + 2 : ℤ) < w i
  · obtain ⟨i0, i0W, hi0⟩ := hbig
    obtain ⟨i, iW, hmax⟩ := exists_max_image (Icc (1 : ℤ) n) w ⟨i0, i0W⟩
    have hi := lt_of_lt_of_le hi0 (hmax i0 i0W)
    have iW' := mem_Icc.1 iW
    obtain ⟨t, h⟩ := ex3 iW
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) (by omega) ?_) ?_⟩
    · rw [hC.refl']; omega
    intro j hj
    rcases nb3 hC h cc3 iW hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      rw [hC.refl', abs_of_neg (by omega)] at c
      obtain ⟨z, z0, z1, z2⟩ := exists_other hw (y := 2 * n + 2 - i) (by omega)
        (by rw [hC.refl']; omega)
      have zn : (n : ℤ) < z := by
        by_contra hc; have := hpos z (mem_Icc.2 ⟨by omega, by omega⟩); omega
      obtain ⟨r, rW, k, k1, hk, e | e⟩ := rep_neg hC z0 z1 zn
      · have := hpos r rW; omega
      · have rW' := mem_Icc.1 rW
        have ri : r ≠ i := by
          rintro rfl
          have : k ≠ 1 := by rintro rfl; omega
          have : (2 * n + 2 : ℤ) * 2 ≤ (2 * n + 2) * k :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        have hr := hmax r rW
        have hr' : w r ≠ w i := fun e => ri (w.injective e)
        have := (hj.p (2 * n + 2 - r)).1 (by
          rw [Equiv.Perm.mul_apply, h.c.refl', off3 h.toTr cc3 iW rW ri, hC.refl',
            abs_of_neg] <;> omega)
        rw [abs_of_pos (by omega)] at this; omega
  push_neg at hbig
  by_cases hp : ∃ a ∈ Icc (1 : ℤ) n, 2 * n + 2 - a ≤ w a
  · -- p1
    obtain ⟨a, aW, ha⟩ := hp
    have aW' := mem_Icc.1 aW
    obtain ⟨t, h⟩ := ex3 aW
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr (by omega) ha ?_) ?_⟩
    · rw [hC.refl']; omega
    intro j hj
    rcases nb3 hC h cc3 aW hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      refine not_odd hj (nc_zero fun i hi => ?_) (by decide)
      have hi' := mem_Icc.1 hi
      have iW : i ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hi'.1, by omega⟩
      by_cases e : i = a
      · rw [e, Equiv.Perm.mul_apply, h.tx, hC.refl']
        have := hbig a aW; omega
      · rw [Equiv.Perm.mul_apply, off3 h.toTr cc3 aW iW e]
        exact hpos i iW
  push_neg at hp
  -- an exchange of two places in the window
  suffices h : ∃ a ∈ Icc (1 : ℤ) n, ∃ b ∈ Icc (1 : ℤ) n, a < b ∧ b ≤ w a ∧ w b ≤ a by
    obtain ⟨a, aW, b, bW, hab, h2, h3⟩ := h
    obtain ⟨t, h⟩ := ex1 aW bW (by omega)
    refine ⟨t, ⟨_, _, h⟩, phi_step (full hC h.toTr hab h2 h3) ?_⟩
    intro j hj
    rcases nb1 hC h aW bW hab hj with c | c
    · exact c
    · exfalso
      have hju := hj.u
      refine not_odd hj (nc_zero fun i hi => ?_) (by decide)
      have hi' := mem_Icc.1 hi
      have iW : i ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨hi'.1, by omega⟩
      by_cases e : i = a
      · rw [e, Equiv.Perm.mul_apply, h.tx]; exact hpos b bW
      · rw [Equiv.Perm.mul_apply, off1 h.toTr aW bW iW e (by omega)]
        exact hpos i iW
  by_cases hL : ∃ a ∈ Icc (1 : ℤ) n, (n : ℤ) < w a
  · -- p2
    obtain ⟨a, aW, ha⟩ := hL
    have aW' := mem_Icc.1 aW
    by_contra hc
    push_neg at hc
    have key : ∀ b, a < b → b ≤ n → a < w b := fun b h2 h3 =>
      hc a aW b (mem_Icc.2 ⟨by omega, h3⟩) h2 (by omega)
    have hs : (Icc a (2 * n + 1 - a)).image w ⊆ Icc (a + 1) (2 * n + 1 - a) := by
      intro k hk
      obtain ⟨c, hc', rfl⟩ := mem_image.1 hk
      have hc' := mem_Icc.1 hc'
      rw [mem_Icc]
      rcases eq_or_lt_of_le hc'.1 with e | e
      · have := hp a aW; rw [← e]; omega
      by_cases c1 : c ≤ n
      · have := key c e c1
        have := hp c (mem_Icc.2 ⟨by omega, c1⟩); omega
      by_cases c2 : c = n + 1
      · rw [c2, hC.mid]; omega
      · have h2 := key (2 * n + 2 - c) (by omega) (by omega)
        have h3 := hp (2 * n + 2 - c) (mem_Icc.2 ⟨by omega, by omega⟩)
        rw [hC.refl'] at h2 h3; omega
    have := card_le_card hs
    rw [card_image_of_injective _ w.injective, Int.card_Icc, Int.card_Icc] at this
    omega
  · -- p3
    push_neg at hL
    have hP : Pres w n := pres_of hC fun i hi => by
      rw [abs_of_nonneg (hpos i hi)]; exact hL i hi
    have hne : ((Icc (1 : ℤ) n).filter fun i => w i ≠ i).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
      apply h1
      ext i
      rw [Equiv.Perm.one_apply]
      by_contra hi
      obtain ⟨r, rW, k, e⟩ := exists_rep (hC.nonfix hi)
      have hr := not_not.1 (hc rW)
      rcases e with e | e <;> apply hi <;> rw [e, hC.shiftk]
      · rw [hr]
      · rw [hC.odd, hr]
    have hm := min'_mem _ hne
    have hmin : ∀ i ∈ Icc (1 : ℤ) n, i < ((Icc (1 : ℤ) n).filter fun i => w i ≠ i).min' hne →
        w i = i := by
      intro i hi hlt
      by_contra hc
      have := min'_le ((Icc (1 : ℤ) n).filter fun i => w i ≠ i) i (mem_filter.2 ⟨hi, hc⟩)
      omega
    generalize ((Icc (1 : ℤ) n).filter fun i => w i ≠ i).min' hne = p at hm hmin
    rw [mem_filter, mem_Icc] at hm
    obtain ⟨q, hq⟩ := w.surjective p
    have qn := (hP q).1 (by rw [hq, abs_of_pos] <;> omega)
    have q0 : 0 < q := by
      by_contra hc
      have q1 : q ≠ 0 := by rintro rfl; rw [hC.zero] at hq; omega
      rw [abs_of_neg (by omega)] at qn
      have := hpos (-q) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hC.odd] at this; omega
    rw [abs_of_pos q0] at qn
    have pq : p < q := by
      by_contra hc
      have : q ≠ p := by rintro rfl; exact hm.2 hq
      have := hmin q (mem_Icc.2 ⟨by omega, qn⟩) (by omega)
      omega
    have hQ : ¬ Pres w (q - 1) := fun hQ => by
      have := (hQ q).1 (by rw [hq, abs_of_pos] <;> omega)
      rw [abs_of_pos q0] at this; omega
    obtain ⟨a, ha, haq⟩ := exists_out hC hQ
    have ha' := mem_Icc.1 ha
    have aW : a ∈ Icc (1 : ℤ) n := mem_Icc.2 ⟨ha'.1, by omega⟩
    rw [abs_of_nonneg (hpos a aW)] at haq
    refine ⟨a, aW, q, mem_Icc.2 ⟨by omega, qn⟩, by omega, by omega, ?_⟩
    rw [hq]
    by_contra hc
    have := hmin a aW (by omega); omega

/-- The upper bound for one step. -/
theorem step (hw : InB n w) (h1 : w ≠ 1) : Good n w := by
  by_cases hb : ∃ j, Bad n w j
  · obtain ⟨j, hj⟩ := hb; exact caseA hw hj
  push_neg at hb
  by_cases hS : ((Icc (1 : ℤ) n).filter fun i => w i < 0).Nonempty
  · obtain ⟨a, hm, hmin⟩ := exists_min_image _ id hS
    simp only [id] at hmin
    rw [mem_filter] at hm
    by_cases hS' : ((Icc (1 : ℤ) n).filter fun i => w i < 0 ∧ i ≠ a).Nonempty
    · obtain ⟨b, hm', hmin'⟩ := exists_min_image _ id hS'
      simp only [id] at hmin'
      rw [mem_filter] at hm'
      have hab := hmin b (mem_filter.2 ⟨hm'.1, hm'.2.1⟩)
      refine caseB2 hw hb hm.1 hm'.1 (lt_of_le_of_ne hab hm'.2.2.symm) hm.2 hm'.2.1 ?_
      intro i hi h2 h3
      by_contra hc
      have := hmin' i (mem_filter.2 ⟨hi, not_le.1 hc, h3⟩)
      omega
    · refine caseB1 hw hm.1 hm.2 fun i hi h2 => ?_
      by_contra hc
      exact hS' ⟨i, mem_filter.2 ⟨hi, not_le.1 hc, h2⟩⟩
  · refine caseB0 hw h1 fun i hi => ?_
    by_contra hc
    exact hS ⟨i, mem_filter.2 ⟨hi, not_le.1 hc⟩⟩

theorem dis_nonneg : 0 ≤ dis n w := sum_nonneg fun _ _ => abs_nonneg _

theorem phi_nonneg : 0 ≤ phi n w := by
  have := dis_nonneg (n := n) (w := w); unfold phi; omega

theorem TB.dis_pos {x y : ℤ} (h : TB n t x y) : 0 < dis n t := by
  have h0 : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 h.ne.symm)
  by_cases hc : Cl n x y
  · rw [h.toTr.dis_same hc]; exact h0
  · rw [h.toTr.dis_diff hc]; omega

/-- The upper bound: a factorization with total displacement at most `phi`. -/
theorem upper (hw : InB n w) : ∃ l : List (Equiv.Perm ℤ), (∀ t ∈ l, IsTransp n t) ∧ l.prod = w ∧
    (l.map (dis n)).sum ≤ phi n w := by
  generalize hm : (phi n w).toNat = m
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases h1 : w = 1
    · exact ⟨[], by simp, by simp [h1], by simpa using phi_nonneg⟩
    obtain ⟨t, ⟨x, y, ht⟩, hp⟩ := step hw h1
    have h2 := ht.dis_pos
    have h3 := phi_nonneg (n := n) (w := w * t)
    obtain ⟨l, hl, hl', hs⟩ := ih (phi n (w * t)).toNat (by omega) (hw.mul ht.b) rfl
    refine ⟨l ++ [t], ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact hl s h
      · rw [List.mem_singleton.1 h]; exact ht.isTransp
    · rw [List.prod_append, List.prod_singleton, hl', mul_assoc, ht.s, mul_one]
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton]
      omega

end Bargain
