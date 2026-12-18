import Proofs.Conj3UK_ArcsG10

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: G10 at cell level

Block forms of the `A` and `B` cell vertices and the G10 statements `karc_G10A`, `karc_G10B`.
-/

namespace Leaper

/-! ## Cell vertices and G10 -/

theorem kcellA_repr (k d r T J L : ℕ) :
    kcellA k d r T J L = T * ((2 * k - 1) * d + r) + (J * d + L) := by
  unfold kcellA; omega

/-- Block form of a `B` cell: `C0 - (T a + J' d + L) = (4k-1-T) a + ((2k-2-J') d + (m-1-L))`. -/
theorem kcellB_repr {k d r T J L : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r) :
    kcellB k d r T J L =
      (4 * k - 1 - T) * ((2 * k - 1) * d + r) + ((2 * k - 2 - J) * d + (d - r - 1 - L)) := by
  apply kcellB_of_sum
  · have := kcellA_lt_Qb hk hd hr hT1 hT2 hJ hL
    unfold kQb at this; omega
  · unfold kcellA
    have hb := k_b_def k d r hk
    have h1 : (4 * k - 1 - T) * ((2 * k - 1) * d + r) + T * ((2 * k - 1) * d + r) =
        (4 * k - 1) * ((2 * k - 1) * d + r) := by
      rw [← Nat.add_mul]; congr 1; omega
    have h2 : (2 * k - 2 - J) * d + J * d = (2 * k - 2) * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have h3 : (4 * k - 1) * ((2 * k - 1) * d + r) =
        (4 * k - 2) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
      rw [show 4 * k - 1 = (4 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have h4 : (4 * k - 2) * (2 * k * d + r) =
        (4 * k - 2) * ((2 * k - 1) * d + r) + (4 * k - 2) * d := by
      rw [hb, Nat.mul_add]
    have h5 : (4 * k - 2) * d = (2 * k - 2) * d + (2 * k - 1) * d + d := by
      rw [show 4 * k - 2 = (2 * k - 2) + (2 * k - 1) + 1 by omega, Nat.add_mul, Nat.add_mul,
        Nat.one_mul]
    omega

/-- (G10 (i), with the layer) A crossing `A` cell `(T, J', L)` of `Z_A(j,l)` other than the
bottom cell `(2k-1, j, l)` has `L = l` and `sigma = J' + (2k-1) - T > j`. -/
theorem karc_G10A {k d r j l T J L : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : let v := kcellA k d r T J L
      kZA k d r j l v ≠ kZA k d r j l (v + ((2 * k - 1) * d + r)) ∨
      kZA k d r j l (v + ((2 * k - 1) * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l (v + (2 * k * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l v ≠ kZA k d r j l (v + (2 * k * d + r)))
    (hne : ¬ (T = 2 * k - 1 ∧ J = j ∧ L = l)) :
    L = l ∧ j < J + (2 * k - 1) - T := by
  have hk1 : 1 ≤ k := by omega
  simp only at hcr
  rw [kcellA_repr] at hcr
  have hsd1 : (J + 1) * d + L < (2 * k - 1) * d + r := by
    have := Nat.mul_le_mul_right d (show J + 1 ≤ 2 * k - 1 by omega)
    omega
  have hP := kcross_of_vert (j := j) (l := l) hk1 hd hr hmr (by omega) hsd1 (by omega) hcr
  by_cases hjc : j ≤ k - 2
  · simp only [kinZA_cl_I hk1 hr hmr hl hjc hL] at hP
    obtain ⟨hLl, hP'⟩ := kCrossP_cl (P := kAI k j) (Q := L = l) hP
    exact ⟨hLl, kG10A_I hk hjc hT1 hT2 hJ hP' (fun h => hne ⟨h.1, h.2, hLl⟩)⟩
  · simp only [kinZA_cl_II hk1 hr hmr hl hjc hL] at hP
    obtain ⟨hLl, hP'⟩ := kCrossP_cl (P := kAII k j) (Q := L = l) hP
    exact ⟨hLl, kG10A_II hk (by omega) hj hT1 hT2 hJ hP' (fun h => hne ⟨h.1, h.2, hLl⟩)⟩

/-- (G10 (ii), with the layer) A crossing `B` cell `(T, J', L)` of `Z_A(j,l)` with
`sigma = J' + (2k-1) - T ≤ j` has `l + L = m - 1` and a bottom index `J'' ∈ [J', sigma]` with
`j + J'' ∈ {2k-3, 2k-2}` (only case II, `j ≥ k-1`, can occur). -/
theorem karc_G10B {k d r j l T J L : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * k - 1) (hJ : J < T) (hL : L < d - r)
    (hcr : let v := kcellB k d r T J L
      kZA k d r j l v ≠ kZA k d r j l (v + ((2 * k - 1) * d + r)) ∨
      kZA k d r j l (v + ((2 * k - 1) * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l (v + (2 * k * d + r)) ≠
        kZA k d r j l (v + ((2 * k - 1) * d + r) + (2 * k * d + r)) ∨
      kZA k d r j l v ≠ kZA k d r j l (v + (2 * k * d + r)))
    (hsig : J + (2 * k - 1) - T ≤ j) :
    l + L = d - r - 1 ∧
      ((J ≤ 2 * k - 3 - j ∧ 2 * k - 3 - j ≤ J + (2 * k - 1) - T) ∨
        (J ≤ 2 * k - 2 - j ∧ 2 * k - 2 - j ≤ J + (2 * k - 1) - T)) := by
  have hk1 : 1 ≤ k := by omega
  simp only at hcr
  rw [kcellB_repr hk1 hd hr hT1 hT2 hJ hL] at hcr
  have hsd1 : (2 * k - 2 - J + 1) * d + (d - r - 1 - L) < (2 * k - 1) * d + r := by
    have := Nat.mul_le_mul_right d (show 2 * k - 2 - J + 1 ≤ 2 * k - 1 by omega)
    omega
  have hP := kcross_of_vert (j := j) (l := l) hk1 hd hr hmr (by omega) hsd1 (by omega) hcr
  have hc : d - r - 1 - L < d - r := by omega
  by_cases hjc : j ≤ k - 2
  · simp only [kinZA_cl_I hk1 hr hmr hl hjc hc] at hP
    obtain ⟨-, hP'⟩ := kCrossP_cl (P := kAI k j) (Q := d - r - 1 - L = l) hP
    have := kG10B_I hk hjc hT1 hT2 hJ hP'
    omega
  · simp only [kinZA_cl_II hk1 hr hmr hl hjc hc] at hP
    obtain ⟨hcl, hP'⟩ := kCrossP_cl (P := kAII k j) (Q := d - r - 1 - L = l) hP
    exact ⟨by omega, kG10B_II hk (by omega) hj hT1 hT2 hJ hP' hsig⟩

end Leaper
