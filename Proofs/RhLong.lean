import Proofs.RhLow

/-!
# Heights in affine types B, C, D: upper bound if no end is short
-/

namespace Bargain
open Finset

variable {n : ℕ} {u v w t : Equiv.Perm ℤ} {q : ℤ}

/-! ### Cuts next to a fixed point -/

theorem rg_center {k : ℤ} (hq : q - 1 = (n + 1) * k) : ∀ z, rg n q z =
    if (2 : ℤ) ∣ k then rg n 1 z else rg n (n + 1) z := by
  intro z
  rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
  · rw [if_pos (by omega), show q = 1 + (2 * n + 2) * c by linarith, rg_per]
  · rw [if_neg (by omega), show q = 1 - (n + 1) + (2 * n + 2) * (c + 1) by linarith, rg_per,
      rg_refl]

theorem dc_one (h : InC n w) {r : ℤ} (hr : r ∈ Icc (1 : ℤ) n) :
    dc n w 1 r = 2 * |w r / (2 * n + 2)| := by
  have hr' := mem_Icc.1 hr
  have := ediv_val (n := n) (z := r) (m := 0) (by linarith) (by linarith)
  unfold dc
  rw [rg_one (nd_win hr), rg_one (nd_map h (nd_win hr)), this]
  rcases abs_cases (w r / (2 * n + 2)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega

theorem dc_mid (h : InC n w) {r : ℤ} (hr : r ∈ Icc (1 : ℤ) n) :
    dc n w (n + 1) r = 2 * |(n + 1 - w r) / (2 * n + 2)| := by
  have hr' := mem_Icc.1 hr
  have := ediv_val (n := n) (z := n + 1 - r) (m := 0) (by linarith) (by linarith)
  unfold dc
  rw [rg_mid (nd_win hr), rg_mid (nd_map h (nd_win hr)), this]
  rcases abs_cases ((n + 1 - w r) / (2 * n + 2)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega

/-- At a fixed point all numbers of crossings are even. -/
theorem center2 (h : InC n w) {k : ℤ} (hq : q - 1 = (n + 1) * k) (i : ℤ) :
    (2 : ℤ) ∣ dc n w q i := by
  by_cases hi : (2 * n + 2 : ℤ) ∣ 2 * i
  · rw [dc_central h hi]; exact dvd_zero _
  obtain ⟨r, hr, hc⟩ := rep_cl hi
  rw [← dc_cf h r i hc]
  have e := rg_center hq
  by_cases hk : (2 : ℤ) ∣ k
  · simp only [if_pos hk] at e
    rw [dc_congr e, dc_one h hr]; exact ⟨_, rfl⟩
  · simp only [if_neg hk] at e
    rw [dc_congr e, dc_mid h hr]; exact ⟨_, rfl⟩

theorem four0 (h : InC n w) (he : Even {i : ℤ | 0 < i ∧ w i < 0}.ncard) {k : ℤ}
    (hk : (2 : ℤ) ∣ k) (hq : q - 1 = (n + 1) * k) : (4 : ℤ) ∣ fc n w q := by
  have e := rg_center hq
  simp only [if_pos hk] at e
  rw [← Int.even_natCast, ncard_S h] at he
  obtain ⟨m, hm⟩ := he
  rw [fc_congr e]
  exact ⟨m, by unfold fc; rw [sum_congr rfl fun r hr => dc_one h hr, ← mul_sum, hm]; ring⟩

theorem fourM (h : InC n w) (he : Even {i : ℤ | i < n + 1 ∧ (n + 1 : ℤ) < w i}.ncard) {k : ℤ}
    (hk : ¬ (2 : ℤ) ∣ k) (hq : q - 1 = (n + 1) * k) : (4 : ℤ) ∣ fc n w q := by
  have e := rg_center hq
  simp only [if_neg hk] at e
  rw [← Int.even_natCast, ncard_Z h] at he
  obtain ⟨m, hm⟩ := he
  rw [fc_congr e]
  exact ⟨m, by unfold fc; rw [sum_congr rfl fun r hr => dc_mid h hr, ← mul_sum, hm]; ring⟩

/-- A sign change of the class with more than half of the crossings next to a fixed point. -/
theorem cutF {y k : ℤ} (h : Fs n w v (y - 2) y k) (hy : w y < y) (hk : y - 1 = (n + 1) * k)
    (hs : fc n w y < 2 * dc n w y y) :
    phic n v y + 2 ≤ phic n w y := by
  have e0 := rg_mir (n := n) (q := y) (x := y - 1) (y := y - 1) (k := k) (by linarith)
  have e1 := rg_self (n := n) y
  have e2 := rg_mir (n := n) (q := y) (x := y) (y := y - 2) (k := k) (by linarith)
  have a1 : w (y - 1) = y - 1 := by_contra fun h0 => h.hu.nonfix h0 ⟨k, by linarith⟩
  have a2 : w y ≠ y - 1 := fun h0 => by have := w.injective (h0.trans a1.symm); omega
  have m3 := rg_mono (n := n) y (show w y ≤ y - 2 by omega)
  have b1 := h.fv (q := y)
  have b2 := h.dx (q := y)
  have b3 := rg_mir (n := n) (q := y) (x := w y) (y := w (y - 2)) (k := k)
    (by rw [mir h.hu (show y + (y - 2) = (2 * n + 2) * k by linarith)]; ring)
  have cy : Cl n (y - 2) y := Or.inr ⟨k, h.hk⟩
  have b4 := dc_cf (q := y) h.hu _ _ cy
  have b5 := dcE (n := n) (w := w) (q := y) y
  have c2 := center2 h.hu hk y
  have f1 := fc_even (q := y) h.hu
  have f2 := le_phic2 (q := y) h.hu y
  suffices phic n v y ≤ dc n w y y - 2 by omega
  refine phic_le h.hv ?_ fun i => ?_
  · rcases bc_cases (n := n) (w := v) (q := y) with ⟨c, _, c3⟩ | c
    · have := bc_le_one (n := n) (w := v) (q := y); omega
    · omega
  · by_cases c : Cl n i (y - 2)
    · rw [dc_cf h.hv i _ c]; omega
    rw [h.dv c]
    have yn := h.hu.nonfix hy.ne
    by_cases hi : (2 * n + 2 : ℤ) ∣ 2 * i
    · rw [dc_central h.hu hi]; omega
    · have := cf_le2 (dc_cf (q := y) h.hu) dc_nonneg yn hi fun c' => c (c'.symm.trans cy.symm)
      have : fc n w y = ∑ i ∈ Icc (1 : ℤ) n, dc n w y i := rfl
      omega

/-- A good step for every element that is not the identity, if no end is short.  Sign changes at the
fixed point `(n + 1) * k` are possible if `al k` holds; otherwise the elements of the group `E`
satisfy the corresponding evenness condition. -/
theorem stepL (hn : 2 ≤ n) (E : Equiv.Perm ℤ → Prop) (al : ℤ → Prop)
    (hal : ∀ k, al k ∨ ∀ v, E v → ∀ q : ℤ, q - 1 = (n + 1) * k → (4 : ℤ) ∣ fc n v q)
    (h : InC n w) (hw : E w) (hne : ∃ i, w i ≠ i) : ∃ x y, x < y ∧
    ¬ (2 * n + 2 : ℤ) ∣ 2 * x ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * y ∧
    ((¬ Cl n x y ∧ ∀ v, E v → Sw n w v x y →
      ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q) ∨
    (∃ k, x + y = (2 * n + 2) * k ∧ al k ∧ ∀ v, Fs n w v x y k →
      ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q)) := by
  have gp : ∀ x y, GP n w x y → ∃ x y, x < y ∧
      ¬ (2 * n + 2 : ℤ) ∣ 2 * x ∧ ¬ (2 * n + 2 : ℤ) ∣ 2 * y ∧
      ((¬ Cl n x y ∧ ∀ v, E v → Sw n w v x y →
        ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q) ∨
      (∃ k, x + y = (2 * n + 2) * k ∧ al k ∧ ∀ v, Fs n w v x y k →
        ∀ q, phic n v q + (rg n q y - rg n q x) ≤ phic n w q)) := by
    intro x y g
    have := g.xy; have := g.h1; have := g.h2
    exact ⟨x, y, g.xy, h.nonfix (by omega), h.nonfix (by omega), Or.inl ⟨g.hc, fun v _ hS q =>
      cutK hS g.xy g.h1 g.h2 g.G1 g.G2 (g.G3 q)⟩⟩
  by_cases hs : ∀ q i, 2 * dc n w q i ≤ fc n w q
  · obtain ⟨x, y, g⟩ := pairN h hs hne
    exact gp x y g
  push_neg at hs
  obtain ⟨p, i, hi⟩ := hs
  obtain ⟨y, hy, hp⟩ : ∃ y, w y < y ∧ fc n w p < 2 * dc n w p y := by
    have h0 : 0 ≤ fc n w p := sum_nonneg fun _ _ => dc_nonneg _
    have h1 : w i ≠ i := by
      intro h1; unfold dc at hi; rw [h1] at hi; simp at hi; omega
    rcases lt_or_gt_of_ne h1 with c | c
    · exact ⟨i, c, hi⟩
    · exact ⟨-i, by rw [h.odd]; omega, by rwa [dc_cf h _ _ (cl_neg i)]⟩
  by_cases hs : 2 * dc n w y y ≤ fc n w y
  · obtain ⟨x, g⟩ := pairS h hy hp hs
    exact gp x y g
  push_neg at hs
  have hyn := h.nonfix hy.ne
  by_cases hc : (2 * n + 2 : ℤ) ∣ 2 * (y - 1)
  swap
  · refine ⟨y - 1, y, by omega, hc, hyn, Or.inl ⟨?_, fun v _ hS q => ?_⟩⟩
    · rintro (c | c)
      · have := small c (by omega) (by omega); omega
      · have := (Dvd.intro (n + 1 : ℤ) (by ring) : (2 : ℤ) ∣ 2 * n + 2).trans c; omega
    · by_cases e : rg n q (y - 1) = rg n q y
      · exact cut0 hS e
      · have j := rg_jump e
        rw [phic_congr j, phic_congr j, j, j]
        exact cutE hS (rg_self y) (by omega) hs
  -- a fixed point below `y`
  obtain ⟨k, hk⟩ := hc
  have hk' : y - 1 = (n + 1) * k := by linarith
  have j1 : ∀ z, rg n (y - 1) z = rg n y z := by
    intro z
    rw [← rg_refl, show 1 - (y - 1) = y + (2 * n + 2) * (-k) by linarith, rg_per]
  have r1 := rg_self (n := n) y
  have r2 := rg_self (n := n) (y - 1)
  rw [j1, j1, show y - 1 - 1 = y - 2 by ring] at r2
  rcases hal k with ha | ha
  · have xk : y - 2 + y = (2 * n + 2) * k := by linarith
    refine ⟨y - 2, y, by omega, nd_cl (Or.inr ⟨k, xk⟩) hyn, hyn, Or.inr
      ⟨k, xk, ha, fun v hS q => ?_⟩⟩
    by_cases e : rg n q (y - 2) = rg n q y
    · have := low_flip (n := n) (q := q) hS.symm; omega
    have j : ∀ z, rg n q z = rg n y z := by
      by_cases e' : rg n q (y - 1) = rg n q y
      · intro z
        rw [← j1]
        exact rg_jump (by rw [show y - 1 - 1 = y - 2 by ring]; omega) z
      · exact rg_jump e'
    rw [phic_congr j, phic_congr j, j, j]
    have := cutF hS hy hk' hs
    omega
  have hc : (2 * n + 2 : ℤ) ∣ 2 * (y - 1) := ⟨k, hk⟩
  have c4 := ha w hw y hk'
  have c2 := center2 h hk'
  have r3 : rg n y (y - 3) = rg n y (y - 2) := by
    have a := rg_shift (n := n) y y (-1)
    have b := rg_mono (n := n) y (show y + (2 * n + 2) * (-1) ≤ y - 3 by omega)
    have c := rg_mono (n := n) y (show y - 3 ≤ y - 2 by omega)
    omega
  have hy3 : w y ≤ y - 3 := by
    have a1 : w (y - 1) = y - 1 := by_contra fun h0 => h.nonfix h0 hc
    have a2 : w y ≠ y - 1 := fun h0 => by have := w.injective (h0.trans a1.symm); omega
    have a3 : w y ≠ y - 2 := by
      intro h0
      have b1 := cf_le1 (dc_cf (q := y) h) dc_nonneg hyn
      have b2 : dc n w y y = 2 := by unfold dc; rw [h0]; omega
      have b3 : fc n w y = ∑ i ∈ Icc (1 : ℤ) n, dc n w y i := rfl
      omega
    omega
  refine ⟨y - 3, y, by omega, ?_, hyn, Or.inl ⟨?_, fun v hv hS q => ?_⟩⟩
  · intro c
    have := dvd_sub hc c
    rw [show 2 * (y - 1) - 2 * (y - 3) = 4 by ring] at this
    have := small this (by omega) (by omega); omega
  · rintro (c | c)
    · have := small c (by omega) (by omega); omega
    · have := (Dvd.intro (n + 1 : ℤ) (by ring) : (2 : ℤ) ∣ 2 * n + 2).trans c; omega
  · have hC : (∀ z, rg n q z = rg n y z) →
        phic n v q + (rg n q y - rg n q (y - 3)) ≤ phic n w q := by
      intro j
      rw [phic_congr j, phic_congr j, j, j]
      exact cutC hS (by omega) hy3 hs c4 (ha v hv y hk') (c2 y)
    by_cases e1 : rg n q (y - 1) = rg n q y
    swap
    · exact hC (rg_jump e1)
    by_cases e2 : rg n q (y - 2) = rg n q (y - 1)
    swap
    · refine hC fun z => ?_
      rw [← j1]; exact rg_jump (by rwa [show y - 1 - 1 = y - 2 by ring]) z
    by_cases e3 : rg n q (y - 3) = rg n q (y - 2)
    · exact cut0 hS (by omega)
    have j := rg_jump (n := n) (q := q) (z := y - 2) (by rwa [show y - 2 - 1 = y - 3 by ring])
    have r4 := rg_self (n := n) (y - 2)
    rw [show y - 2 - 1 = y - 3 by ring, ← j, ← j] at r4
    have hs2 := shift2 hn h hyn hc (by have := c2 y; omega)
    rw [← fc_congr j, ← dc_congr j] at hs2
    exact cutE hS (by omega) hy3 hs2

end Bargain
