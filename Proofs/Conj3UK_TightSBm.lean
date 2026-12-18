import Proofs.Conj3UK_TightDefs

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness of the `Bm` rows

Per-row tightness `kTightAt k d r w c KMove.Bm` for the `S` rows whose chosen move is
`Bm` (`S2a`, `S2b`, `S5`, `S6`).
-/

namespace Leaper

open SimpleGraph

/-! ## Generic helpers -/

/-- `want` vanishes when `q < Z` and `q ≤ s`. -/
theorem tsbm_want_zero_q_lt_Z {k d r v : ℕ} {c : ℤ}
    (hqZ : kbq k d r v < kbZ k) (hqs : kbq k d r v ≤ kbs k d r v) :
    kwantT k d r v c = 0 := by
  unfold kwantT
  rw [if_neg, if_neg]
  · intro h
    have := h.1
    omega
  · intro h
    have := h.2.2.1
    omega

/-- `w < Qb` is below the truncated tail `n - b = Qb + a`. -/
theorem tsbm_lt_nb {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    w < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  have hnb := k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha0 : 0 < kba k d r := kba_pos hk hd
  omega

/-- `kwtY (-1) = 0` when `kyE = 1` and `w < Qb`. -/
theorem tsbm_kwtY_zero_neg {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kyE k d r w = 1) : kwtY k d r (-1) w = 0 := by
  rw [kwtY_neg]
  have hnb := tsbm_lt_nb hk hd hwQ
  rw [if_neg (show ¬ (4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ w) from by omega), hE]
  norm_num

/-- `kwtY (1) = 0` when `kyE = 0` and `w < Qb`. -/
theorem tsbm_kwtY_zero_pos {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kyE k d r w = 0) : kwtY k d r 1 w = 0 := by
  rw [kwtY_one]
  have hnb := tsbm_lt_nb hk hd hwQ
  rw [if_neg (by omega), hE]
  norm_num

/-- The `Bm` successor is an exit (`< 0`) when `w < a`; `kstepVal` is `0`. -/
theorem tsbm_stepVal_exit {k d r w : ℕ} {c : ℤ} (hk : 1 ≤ k) (hlt : w < kba k d r) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Bm w) = 0 := by
  rw [kstepVal_of_neg (knext_Bm_neg hk hlt)]

/-- The `Bm` successor is `w - a` when `a ≤ w`; `kstepVal` is `want(w - a, -c)`. -/
theorem tsbm_stepVal_step {k d r w : ℕ} {c : ℤ} (hk : 1 ≤ k) (hd : 0 < d)
    (hge : kba k d r ≤ w) (hwQ : w < kQb k d r) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Bm w) = kwantT k d r (w - kba k d r) (-c) := by
  rw [knext_Bm_eq hk hge, kstepVal_natCast]
  have hlt : w - kba k d r < kQb k d r := by
    have ha0 : 0 < kba k d r := kba_pos hk hd
    omega
  rw [if_pos hlt]

/-- The `Bm` far state has vanishing `want` when `q ≤ Z - 1` and `Z - 2 ≤ s`. -/
theorem tsbm_far_want_zero {k d r w : ℕ} {c : ℤ}
    (hk : 1 ≤ k) (hd : 0 < d) (hq1 : 1 ≤ kbq k d r w)
    (hqle : kbq k d r w ≤ kbZ k - 1) (hs : kbZ k - 2 ≤ kbs k d r w) :
    kwantT k d r (w - kba k d r) (-c) = 0 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk hd hq1
  exact tsbm_want_zero_q_lt_Z (c := -c) (by rw [bq]; omega) (by rw [bq, bs]; omega)

/-- If `a ≤ s d + cc + d` then `Z - 2 ≤ s`. -/
theorem tsbm_s_ge_Zm2 {k d r s cc : ℕ} (hZ : 3 ≤ kbZ k) (hcc : cc < d)
    (hu : kba k d r ≤ s * d + cc + d) : kbZ k - 2 ≤ s := by
  by_contra hlt
  have hle : s ≤ kbZ k - 3 := by omega
  have hm : s * d ≤ (kbZ k - 3) * d := Nat.mul_le_mul_right d hle
  have h2 : (kbZ k - 1) * d = (kbZ k - 3) * d + 2 * d := by
    rw [← Nat.add_mul]; congr 1; omega
  have hZk : kbZ k = 2 * k := rfl
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  omega

/-- If `a ≤ s d + cc + r` then `Z - 1 ≤ s`. -/
theorem tsbm_s_ge_Zm1 {k d r s cc : ℕ} (hZ : 1 ≤ kbZ k) (hcc : cc < d)
    (hu : kba k d r ≤ s * d + cc + r) : kbZ k - 1 ≤ s := by
  by_contra hlt
  have hle : s ≤ kbZ k - 2 := by omega
  have hm : s * d ≤ (kbZ k - 2) * d := Nat.mul_le_mul_right d hle
  have h2 : (kbZ k - 2) * d + d = (kbZ k - 1) * d := by
    have h : kbZ k - 1 = (kbZ k - 2) + 1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul]
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  omega

/-- State block-form for the `w` expression used by the `y` criterion. -/
theorem tsbm_state_form (k d r w : ℕ) :
    w = kbq k d r w * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) := by
  have h := kblock_repr k d r w
  unfold kba at h
  exact h

/-! ## Row `S2a` -/

theorem tsbm_tight_S2a {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kS2aT k d r w c) :
    kTightAt k d r w c KMove.Bm := by
  have hk1 : 1 ≤ k := by omega
  unfold kS2aT at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk1 hd
  have hu' : kba k d r ≤ kbs k d r w * d + kbcc k d r w + d := by
    rw [kbu_eq_decomp] at hu; exact hu
  have hs : kbZ k - 2 ≤ kbs k d r w :=
    tsbm_s_ge_Zm2 (by unfold kbZ; omega) hcc hu'
  have hZ : kbZ k = 2 * k := rfl
  have hqZ : kbq k d r w < kbZ k := by omega
  have hqs : kbq k d r w ≤ kbs k d r w := by omega
  have hwantw : kwantT k d r w c = 0 := tsbm_want_zero_q_lt_Z hqZ hqs
  have hq2k : kbq k d r w ≤ 2 * k - 1 := by omega
  have hE : kyE k d r w = 1 := by
    rw [tsbm_state_form k d r w, kyE_crit_J hk1 hd hr hmr hcc hsd hq2k]
    rw [if_pos hpar, if_pos hqs]
  have hkwt : kwtY k d r c w = 0 := by
    rw [hc]; exact tsbm_kwtY_zero_neg hk1 hd hwQ hE
  unfold kTightAt
  have hstep0 : kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Bm w) = 0 := by
    by_cases hq0 : kbq k d r w = 0
    · exact tsbm_stepVal_exit hk1 (kw_lt_kba_of_q0 hk1 hd hq0)
    · have hq1 : 1 ≤ kbq k d r w := by omega
      have hqle : kbq k d r w ≤ kbZ k - 1 := by omega
      rw [tsbm_stepVal_step hk1 hd (by
        have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
        have hw := kblock_repr k d r w
        omega) hwQ]
      exact tsbm_far_want_zero hk1 hd hq1 hqle hs
  rw [hstep0, add_zero]
  change kwtY k d r c w ≤ kwantT k d r w c
  rw [hkwt, hwantw]


/-- The `Bm` far state has vanishing `want` when `1 ≤ q ≤ Z` and `q - 1 ≤ s`. -/
theorem tsbm_far_want_zero' {k d r w : ℕ} {c : ℤ}
    (hk : 1 ≤ k) (hd : 0 < d) (hq1 : 1 ≤ kbq k d r w)
    (hqle : kbq k d r w ≤ kbZ k) (hs : kbq k d r w - 1 ≤ kbs k d r w) :
    kwantT k d r (w - kba k d r) (-c) = 0 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Bm (k := k) (d := d) (r := r) (w := w) hk hd hq1
  exact tsbm_want_zero_q_lt_Z (c := -c) (by rw [bq]; omega) (by rw [bq, bs]; omega)

/-- `kstepVal` of the `Bm` successor vanishes when the far state is an exit or has `want = 0`
(hypotheses: `w < a` or `1 ≤ q ≤ Z` with `q - 1 ≤ s`). -/
theorem tsbm_stepVal_zero {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (c : ℤ)
    (h : w < kba k d r ∨ (1 ≤ kbq k d r w ∧ kbq k d r w ≤ kbZ k ∧
      kbq k d r w - 1 ≤ kbs k d r w)) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Bm w) = 0 := by
  rcases h with hlt | ⟨hq1, hqle, hs⟩
  · exact tsbm_stepVal_exit hk hlt
  · rw [tsbm_stepVal_step hk hd (by
      have h1 : kba k d r ≤ kbq k d r w * kba k d r := Nat.le_mul_of_pos_left _ hq1
      have hw := kblock_repr k d r w
      omega) hwQ]
    exact tsbm_far_want_zero' hk hd hq1 hqle hs

/-! ## Row `S2b` -/

theorem tsbm_tight_S2b {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kS2bT k d r w c) :
    kTightAt k d r w c KMove.Bm := by
  have hk1 : 1 ≤ k := by omega
  unfold kS2bT at h
  obtain ⟨hq, hc, hu⟩ := h
  have hq' : kbq k d r w + 2 = 2 * k := by unfold kbZ at hq; exact hq
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk1 hd
  have hu' : kba k d r ≤ kbs k d r w * d + kbcc k d r w + r := by
    rw [kbu_eq_decomp] at hu; exact hu
  have hs : kbZ k - 1 ≤ kbs k d r w := tsbm_s_ge_Zm1 (by unfold kbZ; omega) hcc hu'
  have hZ : kbZ k = 2 * k := rfl
  have hqZ : kbq k d r w < kbZ k := by omega
  have hqs : kbq k d r w ≤ kbs k d r w := by omega
  have hwantw : kwantT k d r w c = 0 := tsbm_want_zero_q_lt_Z hqZ hqs
  have hq2k : kbq k d r w ≤ 2 * k - 1 := by omega
  have hpar : kbq k d r w % 2 = 0 := by
    have h1 : (kbq k d r w + 2) % 2 = 0 := by
      rw [hq']; exact Nat.mul_mod_right 2 k
    omega
  have hE : kyE k d r w = 1 := by
    rw [tsbm_state_form k d r w, kyE_crit_J hk1 hd hr hmr hcc hsd hq2k]
    rw [if_pos hpar, if_pos hqs]
  have hkwt : kwtY k d r c w = 0 := by
    rw [hc]; exact tsbm_kwtY_zero_neg hk1 hd hwQ hE
  unfold kTightAt
  rw [tsbm_stepVal_zero hk1 hd hwQ c (Or.inr ⟨by omega, by omega, by omega⟩), add_zero]
  change kwtY k d r c w ≤ kwantT k d r w c
  rw [hkwt, hwantw]

/-! ## Row `S5` -/

theorem tsbm_tight_S5 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kS5T k d r w c) :
    kTightAt k d r w c KMove.Bm := by
  have hk1 : 1 ≤ k := by omega
  unfold kS5T at h
  obtain ⟨hq, hpar, hc, hu⟩ := h
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk1 hd
  have hu' : kba k d r ≤ kbs k d r w * d + kbcc k d r w + d := by
    rw [kbu_eq_decomp] at hu; exact hu
  have hs : kbZ k - 2 ≤ kbs k d r w :=
    tsbm_s_ge_Zm2 (by unfold kbZ; omega) hcc hu'
  have hqZ : kbq k d r w < kbZ k := by omega
  have hqs : kbq k d r w ≤ kbs k d r w := by omega
  have hwantw : kwantT k d r w c = 0 := tsbm_want_zero_q_lt_Z hqZ hqs
  have hq2k : kbq k d r w ≤ 2 * k - 1 := by unfold kbZ at hq; omega
  have hE : kyE k d r w = 0 := by
    rw [tsbm_state_form k d r w, kyE_crit_J hk1 hd hr hmr hcc hsd hq2k]
    rw [if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
    rw [if_neg (by omega : ¬ kbs k d r w < kbq k d r w)]
  have hkwt : kwtY k d r c w = 0 := by
    rw [hc]; exact tsbm_kwtY_zero_pos hk1 hd hwQ hE
  unfold kTightAt
  rw [tsbm_stepVal_zero hk1 hd hwQ c (Or.inr ⟨by omega, by omega, by omega⟩), add_zero]
  change kwtY k d r c w ≤ kwantT k d r w c
  rw [hkwt, hwantw]

/-! ## Row `S6` -/

theorem tsbm_tight_S6 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kS6T k d r w c) :
    kTightAt k d r w c KMove.Bm := by
  have hk1 : 1 ≤ k := by omega
  unfold kS6T at h
  obtain ⟨hq, hc, hu⟩ := h
  have hq' : kbq k d r w + 1 = 2 * k := by unfold kbZ at hq; exact hq
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk1 hd
  have hu' : kba k d r ≤ kbs k d r w * d + kbcc k d r w + r := by
    rw [kbu_eq_decomp] at hu; exact hu
  have hs : kbZ k - 1 ≤ kbs k d r w := tsbm_s_ge_Zm1 (by unfold kbZ; omega) hcc hu'
  have hZ : kbZ k = 2 * k := rfl
  have hqZ : kbq k d r w < kbZ k := by omega
  have hqs : kbq k d r w ≤ kbs k d r w := by omega
  have hwantw : kwantT k d r w c = 0 := tsbm_want_zero_q_lt_Z hqZ hqs
  have hq2k : kbq k d r w ≤ 2 * k - 1 := by omega
  have hE : kyE k d r w = 0 := by
    rw [tsbm_state_form k d r w, kyE_crit_J hk1 hd hr hmr hcc hsd hq2k]
    rw [if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
    rw [if_neg (by omega : ¬ kbs k d r w < kbq k d r w)]
  have hkwt : kwtY k d r c w = 0 := by
    rw [hc]; exact tsbm_kwtY_zero_pos hk1 hd hwQ hE
  unfold kTightAt
  rw [tsbm_stepVal_zero hk1 hd hwQ c (Or.inr ⟨by omega, by omega, by omega⟩), add_zero]
  change kwtY k d r c w ≤ kwantT k d r w c
  rw [hkwt, hwantw]

end Leaper

/-! ## Target theorem -/

namespace Leaper

theorem kTight_SBm {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) :
    ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      kSRowT k d r w c → kSBmT k d r w c → kTightAt k d r w c KMove.Bm := by
  intro w hwQ c hc _ hbm
  unfold kSBmT at hbm
  rcases hbm with h | h | h | h
  · exact tsbm_tight_S2a hk hd hr hmr hwQ h
  · exact tsbm_tight_S2b hk hd hr hmr hwQ h
  · exact tsbm_tight_S5 hk hd hr hmr hwQ h
  · exact tsbm_tight_S6 hk hd hr hmr hwQ h

end Leaper
