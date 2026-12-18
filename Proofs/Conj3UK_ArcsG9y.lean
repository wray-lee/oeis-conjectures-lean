import Proofs.Conj3UK_ArcsG9

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: G9y (Lemmas 5.2, 5.3 (ii))

`kyE` vanishes on every member of the crossing family list `kyFam` except the two states of
`w = kcellA (2k-1) j l` and `w + a`; with `kyFam_of_cross` and the wrap lemma this gives G9y.
-/

namespace Leaper

/-! ## Arithmetic helpers -/

theorem k_mul3_le {x y i K d : ℕ} (h : x + y + i ≤ K) : x * d + y * d + i * d ≤ K * d := by
  rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right d h

theorem k_mul3_ge {x y i K d : ℕ} (h : K ≤ x + y + i) : K * d ≤ x * d + y * d + i * d := by
  rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right d h

/-- `q ≥ 2k+2` puts `q a + u` in the `R` region. -/
theorem kE0_le_of_q {k d r q u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hq : 2 * k + 2 ≤ q) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * ((2 * k - 1) * d + r) + u := by
  have h1 := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
  have h2 := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk hr hmr
  have h3 : (2 * k + 2) * ((2 * k - 1) * d + r) ≤ q * ((2 * k - 1) * d + r) :=
    Nat.mul_le_mul_right _ hq
  have h4 : (2 * k + 2) * ((2 * k - 1) * d + r) =
      (2 * k + 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- `R` region, `q` even, `hDlt` side: `kyE = 0`. -/
theorem kyE_Rev0 {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hq : q % 2 = 0) (hq2 : 2 * k + 2 ≤ q) (hq4 : q < 4 * k)
    (hDlt : (2 * k - 1) * d + r < (4 * k - q) * d + (s * d + c + 2 * r + 1)) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 0 :=
  kyE_R_even hk hd hr hmr hu hz hvb (kE0_le_of_q hk hr hmr hq2) hq hq4 hDlt

/-- `R` region, `q` odd, `hDle` side: `kyE = 0`. -/
theorem kyE_Rodd0 {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hq : q % 2 = 1) (hq2 : 2 * k + 2 ≤ q) (hq4 : q ≤ 4 * k)
    (hDle : (4 * k - q) * d + (s * d + c + 2 * r + 1) ≤ (2 * k - 1) * d + r) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 0 :=
  kyE_R_odd_zero hk hd hr hmr hu hz hvb (kE0_le_of_q hk hr hmr hq2) hq hq4 hDle

/-! ## Case I families (`j ≤ k-2`) -/

/-- Family `Y0L` (case I, `e = 0`, `c = l`), `t ≠ k`. -/
theorem kyE_famI1 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : j ≤ k - 2)
    (hu : s * d + l < (2 * k - 1) * d + r)
    (hvb : (2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + l) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (h1 : k - 1 - j ≤ t) (h2 : t ≤ k + 1 + j) (hs : kG1 k j t = s) (htk : t ≠ k) :
    kyE k d r ((2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + l)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [kG1_def] at hs
  by_cases ht : t ≤ k - 1
  · rw [if_pos ht] at hs
    rw [kyE_J_state hk1 hd hr hmr (by omega) (by omega) hu (by omega)]
    rw [if_pos (by omega), if_neg (by omega)]
  · rw [if_neg ht] at hs
    have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 2) (K := 2 * k - 1) (by omega)
    have hD1 := k_mul3_ge (d := d) (x := s) (y := 4 * k - (2 * t + 0)) (i := 0) (K := 2 * k - 1)
      (by omega)
    exact kyE_Rev0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-- Family `Y1Hx` (case I, `e = 1`, `c = l`, `t = k+1+j`). -/
theorem kyE_famI3 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : j ≤ k - 2)
    (hu : s * d + l < (2 * k - 1) * d + r)
    (hvb : (2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + l) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (ht : t = k + 1 + j) (hs : s ≤ 2 * j + 1) :
    kyE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + l)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 2) (K := 2 * k - 1) (by omega)
  have hD1 := k_mul3_le (d := d) (x := s) (y := 4 * k - (2 * t + 1)) (i := 1) (K := 2 * k - 1)
    (by omega)
  exact kyE_Rodd0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-- Family `Y1Lh` (case I, `e = 1`, `c = l + r`, `t = k-3-j`): `J` region.  For `k = 2` the
truncated conditions of `kyFam` admit spurious members; those are not crossings
(`kI4_k2_not_cross`). -/
theorem kyE_famI4 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r)
    (hu : s * d + (l + r) < (2 * k - 1) * d + r)
    (hk3 : 3 ≤ k) (hj3 : j ≤ k - 3) (ht : t = k - 3 - j) (hs : 2 * (k - 2 - j) - 1 ≤ s) :
    kyE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + (l + r))) = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [kyE_J_state (t := t) (e := 1) (s := s) (c := l + r) hk1 hd hr hmr (by omega) (by omega) hu
    (by omega)]
  rw [if_neg (show ¬ (2 * t + 1) % 2 = 0 by omega), if_neg (show ¬ s < 2 * t + 1 by omega)]

/-- Family `Y0Hh` (case I, `e = 0`, `c = l + r`). -/
theorem kyE_famI5 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : j ≤ k - 2)
    (hu : s * d + (l + r) < (2 * k - 1) * d + r)
    (hvb : (2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + (l + r)) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (h1 : k - 2 - j ≤ t) (h2 : t ≤ k + j) (h3 : 1 ≤ t + (k - 2 - j))
    (hs : s = t + (k - 2 - j) - 1) :
    kyE k d r ((2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + (l + r))) = 0 := by
  have hk1 : 1 ≤ k := by omega
  by_cases ht : t ≤ k - 1
  · rw [kyE_J_state hk1 hd hr hmr (by omega) (by omega) hu (by omega)]
    rw [if_pos (by omega), if_neg (by omega)]
  · by_cases htk : t = k
    · subst htk
      rw [kyE_D2k_state hk1 hd hr hmr (by omega) hu]
      rw [if_neg (by omega)]
    · have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 2) (K := 2 * k - 1) (by omega)
      have hD1 := k_mul3_ge (d := d) (x := s) (y := 4 * k - (2 * t + 0)) (i := 0) (K := 2 * k - 1)
        (by omega)
      exact kyE_Rev0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-! ## Case II families (`k-1 ≤ j`) -/

/-- Family `Y0H` (case II, `e = 0`, `c = l`), `t ≠ k`. -/
theorem kyE_famII1 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hu : s * d + l < (2 * k - 1) * d + r)
    (hvb : (2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + l) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (h1 : j - (k - 1) + 1 ≤ t) (h2 : t ≤ 2 * k - 1 - (j - (k - 1)))
    (hs : s = kG3 k j t - 1) (htk : t ≠ k) :
    kyE k d r ((2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + l)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [kG3_def] at hs
  by_cases ht : t ≤ k - 1
  · rw [if_pos (show t < k by omega)] at hs
    rw [kyE_J_state (t := t) (e := 0) (s := s) (c := l) hk1 hd hr hmr (by omega) (by omega) hu
      (by omega)]
    rw [if_pos (show (2 * t + 0) % 2 = 0 by omega), if_neg (show ¬ 2 * t + 0 ≤ s by omega)]
  · rw [if_neg (show ¬ t < k by omega)] at hs
    have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 1) (K := 2 * k - 1) (by omega)
    have hD1 := k_mul3_ge (d := d) (x := s) (y := 4 * k - (2 * t + 0)) (i := 0) (K := 2 * k - 1)
      (by omega)
    exact kyE_Rev0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-- Family `Y1Hf` (case II, `e = 1`, `c = l`, `t = p`), off the state of `w`. -/
theorem kyE_famII2 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hu : s * d + l < (2 * k - 1) * d + r)
    (ht : t = j - (k - 1)) (h1 : kG3 k j (j - (k - 1) + 1) - 1 ≤ s) (h2 : s ≤ 2 * k - 2)
    (hW : ¬ (t = k - 1 ∧ s = j)) :
    kyE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + l)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [kG3_def] at h1
  by_cases hp : j - (k - 1) + 1 < k
  · rw [if_pos hp] at h1
    rw [kyE_J_state (t := t) (e := 1) (s := s) (c := l) hk1 hd hr hmr (by omega) (by omega) hu
      (by omega)]
    rw [if_neg (show ¬ (2 * t + 1) % 2 = 0 by omega), if_neg (show ¬ s < 2 * t + 1 by omega)]
  · rw [if_neg hp] at h1
    exact absurd ⟨by omega, by omega⟩ hW

/-- Family `Y0Lp` (case II, `e = 0`, `c = l + m`). -/
theorem kyE_famII4 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hu : s * d + (l + (d - r)) < (2 * k - 1) * d + r)
    (hvb : (2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + (l + (d - r))) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (h1 : j - (k - 1) + 2 ≤ t) (h2 : t ≤ 2 * k - (j - (k - 1)))
    (hs : s = t - (j - (k - 1)) - 2) :
    kyE k d r ((2 * t + 0) * ((2 * k - 1) * d + r) + (s * d + (l + (d - r)))) = 0 := by
  have hk1 : 1 ≤ k := by omega
  by_cases ht : t ≤ k - 1
  · rw [kyE_J_state (t := t) (e := 0) (s := s) (c := l + (d - r)) hk1 hd hr hmr (by omega)
      (by omega) hu (by omega)]
    rw [if_pos (show (2 * t + 0) % 2 = 0 by omega), if_neg (show ¬ 2 * t + 0 ≤ s by omega)]
  · by_cases htk : t = k
    · subst htk
      rw [kyE_D2k_state hk1 hd hr hmr (by omega) hu]
      rw [if_neg (by omega)]
    · by_cases ht2 : t = 2 * k
      · exfalso
        have hn := k_n_eq_4k1a (k := k) (d := d) (r := r) hk1 hr hmr
        have h4 : (4 * k + 1) * ((2 * k - 1) * d + r) =
            (2 * t + 0) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
          rw [show 4 * k + 1 = (2 * t + 0) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have hD1 := k_mul3_ge (d := d) (x := s) (y := 0) (i := 1) (K := 2 * k - 1) (by omega)
        have hg : 1 * d ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
        omega
      · have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 2) (K := 2 * k - 1) (by omega)
        have hD1 := k_mul3_ge (d := d) (x := s) (y := 4 * k - (2 * t + 0)) (i := 1)
          (K := 2 * k - 1) (by omega)
        exact kyE_Rev0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-- Family `Y1Lxp` (case II, `e = 1`, `c = l + m`, `t = 2k - p`). -/
theorem kyE_famII5 {k d r j l t s : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hjc : k - 1 ≤ j) (hj : j < 2 * k - 1)
    (hu : s * d + (l + (d - r)) < (2 * k - 1) * d + r)
    (hvb : (2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + (l + (d - r))) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (ht : t = 2 * k - (j - (k - 1))) (hs : s ≤ 2 * k - 2 * (j - (k - 1)) - 2) :
    kyE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + (l + (d - r)))) = 0 := by
  have hk1 : 1 ≤ k := by omega
  by_cases hp : j = k - 1
  · exfalso
    have hn := k_n_eq_4k1a (k := k) (d := d) (r := r) hk1 hr hmr
    have h4 : (2 * t + 1) * ((2 * k - 1) * d + r) = (4 * k + 1) * ((2 * k - 1) * d + r) := by
      rw [show 2 * t + 1 = 4 * k + 1 by omega]
    omega
  · have hz1 := k_mul3_le (d := d) (x := s) (y := 0) (i := 2) (K := 2 * k - 1) (by omega)
    have hD1 := k_mul3_le (d := d) (x := s) (y := 4 * k - (2 * t + 1)) (i := 2) (K := 2 * k - 1)
      (by omega)
    exact kyE_Rodd0 hk1 hd hr hmr hu (by omega) hvb (by omega) (by omega) (by omega) (by omega)

/-- The spurious `k = 2` members of family `Y1Lh` are not crossings: both states lie in `Z_A`. -/
theorem kI4_k2_not_cross {d r l s : ℕ} (hr : r < d) (hmr : d < 2 * r) (hl : l < d - r)
    (hs : s ≤ 1) :
    kinZA 2 d r 0 l 0 s (l + r) ∧ kinZA 2 d r 0 l (0 + 1) (s + 1) (l + r) := by
  have h1 := kinZA_iff_arms (k := 2) (d := d) (r := r) (j := 0) (l := l) (t := 0) (s := s)
    (c := l + r) (by norm_num) hr hmr hl
  have h2 := kinZA_iff_arms (k := 2) (d := d) (r := r) (j := 0) (l := l) (t := 0 + 1) (s := s + 1)
    (c := l + r) (by norm_num) hr hmr hl
  have a1 := kArms_iff_arms (k := 2) (d := d) (r := r) (j := 0) (l := l) (t := 0) (s := s)
    (c := l + r) (by norm_num) (by norm_num)
  have a2 := kArms_iff_arms (k := 2) (d := d) (r := r) (j := 0) (l := l) (t := 0 + 1) (s := s + 1)
    (c := l + r) (by norm_num) (by norm_num)
  rw [if_pos (by norm_num)] at a1 a2
  refine ⟨h1.mpr (a1.mpr (Or.inr ?_)), h2.mpr (a2.mpr (Or.inr ?_))⟩
  · rw [kArmIH_iff]; omega
  · rw [kArmIH_iff]; omega

/-! ## Lemma 5.2 on crossing states and G9y (Lemma 5.3 (ii)) -/

/-- A non-wrap crossing `y`-slot state other than the states of `w` and `w + a` has `kyE = 0`. -/
theorem kyE_cross_zero {k d r j l e t s c : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hl : l < d - r) (hj : j < 2 * k - 1) (he : e ≤ 1) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hu1 : (s + 1) * d + c < (2 * k - 1) * d + r)
    (hvb : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d)
    (hcross : kinZA k d r j l t s c ↔ ¬ kinZA k d r j l (t + e) (s + 1) c)
    (hW : ¬ ((e = 1 ∧ t = k - 1 ∧ s = j ∧ c = l) ∨ (e = 0 ∧ t = k ∧ s = j ∧ c = l))) :
    kyE k d r ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c)) = 0 := by
  have hf := kyFam_of_cross hk hr hmr hl hj he hc hu hu1 hcross
  unfold kyFam at hf
  by_cases hjc : j ≤ k - 2
  · rw [if_pos hjc] at hf
    rcases hf with ⟨he0, hcl, h1, h2, hs⟩ | ⟨he1, hcl, h1, h2⟩ | ⟨he1, hcl, h1, h2⟩ |
        ⟨he1, hcl, h0, h1, h2, h3⟩ | ⟨he0, hcl, h1, h2, h3, h4⟩
    · subst he0; subst hcl
      have htk : t ≠ k := by
        intro htk; apply hW; right
        refine ⟨rfl, htk, ?_, rfl⟩
        rw [kG1_def, if_neg (show ¬ t ≤ k - 1 by omega)] at hs; omega
      exact kyE_famI1 hk hd hr hmr hl hjc hu hvb h1 h2 hs htk
    · exact absurd (Or.inl ⟨he1, h1, h2, hcl⟩) hW
    · subst he1; subst hcl; exact kyE_famI3 hk hd hr hmr hl hjc hu hvb h1 h2
    · subst he1; subst hcl
      by_cases hk3 : 3 ≤ k
      · exact kyE_famI4 hk hd hr hmr hl hu hk3 h0 h1 h2
      · exfalso
        obtain rfl : k = 2 := by omega
        obtain rfl : j = 0 := by omega
        obtain rfl : t = 0 := by omega
        have hn := kI4_k2_not_cross (s := s) hr hmr hl (by omega)
        exact (hcross.mp hn.1) hn.2
    · subst he0; subst hcl; exact kyE_famI5 hk hd hr hmr hl hjc hu hvb h1 h2 h3 h4
  · have hjc' : k - 1 ≤ j := by omega
    rw [if_neg hjc] at hf
    rcases hf with ⟨he0, hcl, h1, h2, hs⟩ | ⟨he1, hcl, h1, h2, h3⟩ | ⟨he1, hcl, h0, h1, h2⟩ |
        ⟨he0, hcl, h1, h2, h3⟩ | ⟨he1, hcl, h1, h2⟩
    · subst he0; subst hcl
      have htk : t ≠ k := by
        intro htk; apply hW; right
        refine ⟨rfl, htk, ?_, rfl⟩
        rw [hs, htk, kG3_ge (le_refl k)]; omega
      exact kyE_famII1 hk hd hr hmr hl hjc' hj hu hvb h1 h2 hs htk
    · subst he1; subst hcl
      exact kyE_famII2 hk hd hr hmr hl hjc' hj hu h1 h2 h3
        (fun h => hW (Or.inl ⟨rfl, h.1, h.2, rfl⟩))
    · exact absurd (Or.inl ⟨he1, h1, by omega, hcl⟩) hW
    · subst he0; subst hcl; exact kyE_famII4 hk hd hr hmr hl hjc' hj hu hvb h1 h2 h3
    · subst he1; subst hcl; exact kyE_famII5 hk hd hr hmr hl hjc' hj hu hvb h1 h2

/-- (G9y) for `Z_A(j,l)`: a crossing `y`-slot `u` has `kyE u = 1` exactly at
`u = w = kcellA (2k-1) j l` and `u = w + a`. -/
theorem karc_G9y {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hvb : u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZA k d r j l u ≠ kZA k d r j l (u + (2 * k * d + r))) :
    kyE k d r u = 1 ↔
      (u = kcellA k d r (2 * k - 1) j l ∨
        u = kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro hy
    by_cases hwrap : (2 * k - 1) * d + r ≤ u % ((2 * k - 1) * d + r) + d
    · exact absurd (karc_G9y_wrap hk hd hr hmr hl hj hvb hwrap) hne
    · have ha0 : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk1 hd
      obtain ⟨q, w, hwlt, hdecomp, hwmod⟩ : ∃ q w, w < (2 * k - 1) * d + r ∧
          u = q * ((2 * k - 1) * d + r) + w ∧ w = u % ((2 * k - 1) * d + r) :=
        ⟨u / ((2 * k - 1) * d + r), u % ((2 * k - 1) * d + r), Nat.mod_lt _ ha0,
          by rw [Nat.mul_comm]; exact (Nat.div_add_mod u _).symm, rfl⟩
      rw [← hwmod] at hwrap
      obtain ⟨s, c, hclt, hwdec⟩ : ∃ s c, c < d ∧ w = s * d + c :=
        ⟨w / d, w % d, Nat.mod_lt _ hd, by rw [Nat.mul_comm]; exact (Nat.div_add_mod w d).symm⟩
      obtain ⟨t, e, he, hqe⟩ : ∃ t e, e ≤ 1 ∧ q = 2 * t + e := ⟨q / 2, q % 2, by omega, by omega⟩
      subst hqe; subst hwdec; subst hdecomp
      have hsd1 : (s + 1) * d + c < (2 * k - 1) * d + r := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hvn : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d := by
        omega
      have hst := kZA_yslot_step (j := j) (l := l) hk hd hr hmr he hclt hwlt hsd1 hvb hvn
      rw [hst.1, hst.2] at hne
      have hcross : kinZA k d r j l t s c ↔ ¬ kinZA k d r j l (t + e) (s + 1) c := by
        constructor
        · intro h1 h2; apply hne; rw [if_pos h1, if_pos h2]
        · intro h2; by_contra h1; apply hne; rw [if_neg h1, if_neg h2]
      by_cases hW : (e = 1 ∧ t = k - 1 ∧ s = j ∧ c = l) ∨ (e = 0 ∧ t = k ∧ s = j ∧ c = l)
      · rcases hW with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · left; exact (kZA_bot_repr hk1 hd hr hj hl).1.symm
        · right; exact (kZA_bot_repr hk1 hd hr hj hl).2.1.symm
      · have h0 := kyE_cross_zero hk hd hr hmr hl hj he hclt hwlt hsd1 hvb hcross hW
        omega
  · rintro (h | h)
    · rw [h]; exact kyE_bottom_w hk hd hr hmr hj hl
    · rw [h]; exact kyE_bottom_wa hk hd hr hmr hj hl

end Leaper
