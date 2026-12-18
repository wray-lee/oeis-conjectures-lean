import Proofs.Conj3UK_TightDefs

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness on `Am` `S`-rows

Per-row tightness `kTightAt k d r w c KMove.Am` for the `S` rows whose chosen move is `Am`:
`S1`, `S3`, `S4`, `S7`, `S8`.
-/

namespace Leaper

/-! ## `want` conditions by block coordinates -/

/-- `A`-cell condition of `kwantT` in block coordinates. -/
def tsam_Acond (k d r w : ℕ) (c : ℤ) : Prop :=
  1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
    kbcc k d r w + r < d ∧ c = keps (kbq k d r w)

/-- `B`-cell condition of `kwantT` in block coordinates. -/
def tsam_Bcond (k d r w : ℕ) (c : ℤ) : Prop :=
  kbZ k ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
    kbq k d r w ≤ kbs k d r w + kbZ k ∧ kbs k d r w + 2 ≤ kbZ k ∧
    kbcc k d r w + r < d ∧
    ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1))

instance tsam_dec_A (k d r w : ℕ) (c : ℤ) : Decidable (tsam_Acond k d r w c) := by
  unfold tsam_Acond; infer_instance

instance tsam_dec_B (k d r w : ℕ) (c : ℤ) : Decidable (tsam_Bcond k d r w c) := by
  unfold tsam_Bcond; infer_instance

theorem tsam_kwantT_def (k d r w : ℕ) (c : ℤ) :
    kwantT k d r w c =
      if tsam_Acond k d r w c then 1 else if tsam_Bcond k d r w c then 1 else 0 := by
  unfold kwantT tsam_Acond tsam_Bcond
  rfl

theorem tsam_want_zero {k d r w : ℕ} {c : ℤ} (hA : ¬ tsam_Acond k d r w c)
    (hB : ¬ tsam_Bcond k d r w c) : kwantT k d r w c = 0 := by
  rw [tsam_kwantT_def, if_neg hA, if_neg hB]

theorem tsam_want_one_A {k d r w : ℕ} {c : ℤ} (h : tsam_Acond k d r w c) :
    kwantT k d r w c = 1 := by
  rw [tsam_kwantT_def, if_pos h]

theorem tsam_Bcond_not_A {k d r w : ℕ} {c : ℤ} (h : tsam_Bcond k d r w c) :
    ¬ tsam_Acond k d r w c := by
  intro hA
  unfold tsam_Acond at hA
  unfold tsam_Bcond at h
  omega

theorem tsam_want_one_B {k d r w : ℕ} {c : ℤ} (h : tsam_Bcond k d r w c) :
    kwantT k d r w c = 1 := by
  rw [tsam_kwantT_def, if_neg (tsam_Bcond_not_A h), if_pos h]

theorem tsam_want_nonneg (k d r w : ℕ) (c : ℤ) : 0 ≤ kwantT k d r w c := by
  rw [tsam_kwantT_def]; split_ifs <;> norm_num

theorem tsam_want_le_one (k d r w : ℕ) (c : ℤ) : kwantT k d r w c ≤ 1 := by
  rw [tsam_kwantT_def]; split_ifs <;> norm_num

theorem tsam_want_zero_of_blocks {k d r w q s cc : ℕ} {c : ℤ}
    (hq : kbq k d r w = q) (hs : kbs k d r w = s) (hcc : kbcc k d r w = cc)
    (hA : ¬ (1 ≤ q ∧ q + 1 ≤ kbZ k ∧ s < q ∧ cc + r < d ∧ c = keps q))
    (hB : ¬ (kbZ k ≤ q ∧ q + 2 ≤ 2 * kbZ k ∧ q ≤ s + kbZ k ∧ s + 2 ≤ kbZ k ∧
      cc + r < d ∧ ((q % 2 = 0 ∧ c = 1) ∨ (q % 2 = 1 ∧ c = -1)))) :
    kwantT k d r w c = 0 := by
  apply tsam_want_zero
  · intro h1
    unfold tsam_Acond at h1
    rw [hq] at h1
    rw [hs] at h1
    rw [hcc] at h1
    exact hA h1
  · intro h1
    unfold tsam_Bcond at h1
    rw [hq] at h1
    rw [hs] at h1
    rw [hcc] at h1
    exact hB h1

theorem tsam_want_one_A_of_blocks {k d r w q s cc : ℕ} {c : ℤ}
    (hq : kbq k d r w = q) (hs : kbs k d r w = s) (hcc : kbcc k d r w = cc)
    (h1 : 1 ≤ q) (h2 : q + 1 ≤ kbZ k) (h3 : s < q) (h4 : cc + r < d)
    (h5 : c = keps q) :
    kwantT k d r w c = 1 :=
  tsam_want_one_A (by unfold tsam_Acond; rw [hq, hs, hcc]; exact ⟨h1, h2, h3, h4, h5⟩)

theorem tsam_want_one_B_of_blocks {k d r w q s cc : ℕ} {c : ℤ}
    (hq : kbq k d r w = q) (hs : kbs k d r w = s) (hcc : kbcc k d r w = cc)
    (h1 : kbZ k ≤ q) (h2 : q + 2 ≤ 2 * kbZ k) (h3 : q ≤ s + kbZ k) (h4 : s + 2 ≤ kbZ k)
    (h5 : cc + r < d) (h6 : (q % 2 = 0 ∧ c = 1) ∨ (q % 2 = 1 ∧ c = -1)) :
    kwantT k d r w c = 1 :=
  tsam_want_one_B (by unfold tsam_Bcond; rw [hq, hs, hcc]; exact ⟨h1, h2, h3, h4, h5, h6⟩)

/-! ## Basic parameter and truncation facts -/

theorem tsam_Qb_lt_nsub {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kQb k d r < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb0 : 0 < 2 * k * d + r := kbb_pos hk hd
  omega

theorem tsam_kwtX_one {k d r w : ℕ}
    (hw : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r)) :
    kwtX k d r 1 w = 1 - (kxE k d r w : ℤ) := by
  rw [kwtX_one, if_neg (by omega)]

theorem tsam_kwtX_neg {k d r w : ℕ}
    (hw : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r)) :
    kwtX k d r (-1) w = (kxE k d r w : ℤ) := by
  rw [kwtX_neg, if_neg (by omega)]

/-- `u < (Z-2)d` gives `s + 2 ≤ Z`. -/
theorem tsam_s_le_Z2 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hu : kbu k d r w + 2 * d < kbZ k * d) :
    kbs k d r w + 2 ≤ kbZ k := by
  have h2 : (kbZ k - 2) * d = kbZ k * d - 2 * d := Nat.sub_mul _ _ _
  have hu' : kbu k d r w < (kbZ k - 2) * d := by rw [h2]; omega
  have hs : kbs k d r w < kbZ k - 2 := by
    unfold kbs
    rw [Nat.div_lt_iff_lt_mul hd]
    have h1 : kbs k d r w * d ≤ kbu k d r w := by
      have := kbu_eq_decomp k d r w; omega
    omega
  omega

/-! ## `knext Am` and `kstepVal` -/

theorem tsam_step_neg {k d r w : ℕ} {c : ℤ} (hlt : w < kbb k d r) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u c else 0) (knext k d r KMove.Am w) = 0 := by
  exact kstepVal_of_neg (knext_Am_neg (k := k) (d := d) (r := r) (w := w) hlt)

theorem tsam_step_nonneg {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hge : kbb k d r ≤ w)
    (hwQ : w < kQb k d r) (c : ℤ) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u c else 0) (knext k d r KMove.Am w) =
      kwantT k d r (w - kbb k d r) c := by
  rw [knext_Am_eq hge, kstepVal_of_nonneg (Int.natCast_nonneg _), Int.toNat_natCast]
  have hb0 : 0 < kbb k d r := kbb_pos hk hd
  have hlt : w - kbb k d r < kQb k d r := by omega
  rw [if_pos hlt]

/-- `w ≥ b` in the `Am` far-nonnegative cases, from `w = q a + (s d + cc)`. -/
theorem tsam_ge_b_of_q_s {k d r w q s cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hw : w = q * kba k d r + (s * d + cc)) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    kbb k d r ≤ w := by
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have h1 : kba k d r ≤ q * kba k d r := Nat.le_mul_of_pos_left _ hq
  have h2 : d ≤ s * d := by
    have := Nat.mul_le_mul_right d hs
    simpa using this
  omega

theorem tsam_ge_b_of_q2 {k d r w q cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hw : w = q * kba k d r + cc) (hq : 2 ≤ q) :
    kbb k d r ≤ w := by
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have hda : d ≤ kba k d r := kd_le_kba hk
  have h1 : 2 * kba k d r ≤ q * kba k d r := Nat.mul_le_mul_right _ hq
  omega

theorem tsam_ge_b_of_q3 {k d r w q cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hw : w = q * kba k d r + cc) (hq : 3 ≤ q) :
    kbb k d r ≤ w := by
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have hda : d ≤ kba k d r := kd_le_kba hk
  have h1 : 3 * kba k d r ≤ q * kba k d r := Nat.mul_le_mul_right _ hq
  have hba : 0 ≤ kba k d r := Nat.zero_le _
  omega

/-! ## A `want`-zero test for rows with `q < Z` -/

theorem tsam_want_zero_ltZ {k d r u : ℕ} {c' : ℤ}
    (hq : kbq k d r u < kbZ k)
    (hfail : kbq k d r u = 0 ∨ c' ≠ keps (kbq k d r u) ∨
      kbq k d r u ≤ kbs k d r u ∨ d ≤ kbcc k d r u + r) :
    kwantT k d r u c' = 0 := by
  apply tsam_want_zero
  · intro hA
    unfold tsam_Acond at hA
    rcases hfail with h0 | hne | hs | hcc
    · omega
    · exact hne hA.2.2.2.2
    · omega
    · omega
  · intro hB
    unfold tsam_Bcond at hB
    omega

theorem tsam_want_zero_par {k d r u : ℕ} {c' : ℤ}
    (hq : kbq k d r u < kbZ k) (hne : c' ≠ keps (kbq k d r u)) :
    kwantT k d r u c' = 0 :=
  tsam_want_zero_ltZ hq (Or.inr (Or.inl hne))

theorem tsam_want_zero_sge {k d r u : ℕ} {c' : ℤ}
    (hq : kbq k d r u < kbZ k) (hge : kbq k d r u ≤ kbs k d r u) :
    kwantT k d r u c' = 0 :=
  tsam_want_zero_ltZ hq (Or.inr (Or.inr (Or.inl hge)))

/-- Block representation with `kbu`. -/
theorem tsam_repr (k d r w : ℕ) :
    w = kbq k d r w * kba k d r + kbu k d r w := by
  rw [kbu_eq_decomp]; exact kblock_repr k d r w

/-- Rewrite `kxE` at `w` using the `J`-criterion. -/
theorem tsam_kxE_J {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hq : kbq k d r w ≤ kbZ k - 1) (hu : kbu k d r w < kba k d r) :
    kxE k d r w = if kbq k d r w % 2 = 0 then 1 else 0 := by
  have hkba : kba k d r = (2 * k - 1) * d + r := rfl
  have hZ : kbZ k = 2 * k := rfl
  have hrep := tsam_repr k d r w
  conv_lhs => rw [hrep]
  rw [hkba]
  exact kxE_crit_J (k := k) (d := d) (r := r) (q := kbq k d r w) (u := kbu k d r w)
    hk hd hu (by omega)


/-- `q = 0` and `s = 0` give `w < b`. -/
theorem tsam_lt_b_of_s0_q0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hs0 : kbs k d r w = 0) (hq : kbq k d r w = 0) : w < kbb k d r := by
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have hwlt : w < kba k d r := kw_lt_kba_of_q0 hk hd hq
  omega

/-- `q = 0` with `b ≤ w` forces `s ≥ 1`. -/
theorem tsam_s_ne_zero_of_q0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hq : kbq k d r w = 0) (hge : kbb k d r ≤ w) : kbs k d r w ≠ 0 := by
  intro hs0
  exact absurd hge (not_le.mpr (tsam_lt_b_of_s0_q0 hk hd hs0 hq))

/-- In the `s ≥ 1` case, `q = 0` is impossible when `b ≤ w`. -/
theorem tsam_q_ne_zero_ge {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hs1 : 1 ≤ kbs k d r w) (hge : kbb k d r ≤ w) : kbq k d r w ≠ 0 := by
  intro hq
  have hwrep := kblock_repr k d r w
  rw [hq, Nat.zero_mul, Nat.zero_add, ← kbu_eq_decomp] at hwrep
  have hlt : kbu k d r w < kba k d r := kbu_lt_kba hk hd
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  omega

/-- In the `s = 0` case with `b ≤ w`: `q ≠ 0`. -/
theorem tsam_q_ne_zero_s0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hs0 : kbs k d r w = 0) (hge : kbb k d r ≤ w) : kbq k d r w ≠ 0 := by
  intro hq
  exact absurd hge (not_le.mpr (tsam_lt_b_of_s0_q0 hk hd hs0 hq))

/-- In the `s = 0` case with `b ≤ w`: `2 ≤ q`. -/
theorem tsam_q_ge_two_s0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hs0 : kbs k d r w = 0) (hge : kbb k d r ≤ w) : 2 ≤ kbq k d r w := by
  have hqne : kbq k d r w ≠ 0 := tsam_q_ne_zero_s0 hk hd hs0 hge
  have hq1 : 1 ≤ kbq k d r w := by omega
  by_contra hlt
  have hq1' : kbq k d r w = 1 := by omega
  have hbu : kbu k d r w = kbcc k d r w := by
    rw [kbu_eq_decomp, hs0, Nat.zero_mul, Nat.zero_add]
  have hw2 : w = kbq k d r w * kba k d r + kbu k d r w := by
    rw [kbu_eq_decomp]; exact kblock_repr k d r w
  rw [hq1', hbu, Nat.one_mul] at hw2
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  omega

/-- `s_f = Z-2 + (cc+r)/d ≥ q_f` in the `s = 0` far case with `q ≤ Z-1`. -/
theorem tsam_sf_ge_qf {k d r w : ℕ} (hqle : kbq k d r w ≤ kbZ k - 1) :
    kbq k d r w - 2 ≤ kbZ k - 2 + (kbcc k d r w + r) / d := by
  have h1 : kbq k d r w - 2 ≤ kbZ k - 2 := by omega
  exact le_trans h1 (Nat.le_add_right _ _)

/-- Far `want` vanishes for an even-`q` row with `-c = -1` and `q ≤ Z-2`. -/
theorem tsam_far_zero_even {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hpar : kbq k d r w % 2 = 0) (hqle : kbq k d r w ≤ kbZ k - 2)
    (hge : kbb k d r ≤ w) :
    kwantT k d r (w - kbb k d r) (-1) = 0 := by
  by_cases hs0 : kbs k d r w = 0
  · have hq2 : 2 ≤ kbq k d r w := tsam_q_ge_two_s0 hk hd hs0 hge
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 hk hd hr hq2 hs0
    apply tsam_want_zero_sge (hq := by rw [bq]; omega)
    rw [bq, bs]
    exact tsam_sf_ge_qf (by omega)
  · have hs1 : 1 ≤ kbs k d r w := by omega
    have hqne : kbq k d r w ≠ 0 := tsam_q_ne_zero_ge hk hd hs1 hge
    have hq1 : 1 ≤ kbq k d r w := by omega
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge hk hd hq1 hs1
    apply tsam_want_zero_par (hq := by rw [bq]; omega)
    rw [bq]
    have hpar' : (kbq k d r w - 1) % 2 = 1 := by omega
    have := keps_odd hpar'
    omega

/-- Far `want` vanishes for an odd-`q` row with `c' = 1` and `q ≤ Z-1`. -/
theorem tsam_far_zero_odd {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hpar : kbq k d r w % 2 = 1) (hqle : kbq k d r w ≤ kbZ k - 1)
    (hge : kbb k d r ≤ w) :
    kwantT k d r (w - kbb k d r) 1 = 0 := by
  by_cases hs0 : kbs k d r w = 0
  · have hq2 : 2 ≤ kbq k d r w := tsam_q_ge_two_s0 hk hd hs0 hge
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 hk hd hr hq2 hs0
    apply tsam_want_zero_sge (hq := by rw [bq]; omega)
    rw [bq, bs]
    exact tsam_sf_ge_qf hqle
  · have hs1 : 1 ≤ kbs k d r w := by omega
    have hqne : kbq k d r w ≠ 0 := tsam_q_ne_zero_ge hk hd hs1 hge
    have hq1 : 1 ≤ kbq k d r w := by omega
    obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge hk hd hq1 hs1
    apply tsam_want_zero_par (hq := by rw [bq]; omega)
    rw [bq]
    have hpar' : (kbq k d r w - 1) % 2 = 0 := by omega
    have := keps_even hpar'
    omega

/-! ## Row `S1`: `c = 1`, `q` even `≤ Z-2`, `u < (q+1)d` -/

theorem tsam_S1 {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hwQ : w < kQb k d r) (h : kS1T k d r w c) : kTightAt k d r w c KMove.Am := by
  have hk1 : 1 ≤ k := by omega
  unfold kS1T at h
  obtain ⟨hqle, hpar, hc, hu⟩ := h
  unfold kTightAt
  change kwtX k d r c w +
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Am w) ≤ kwantT k d r w c
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk1 hd
  have hwlt : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) :=
    lt_of_lt_of_le hwQ (le_of_lt (tsam_Qb_lt_nsub hk1 hd))
  have hE : kxE k d r w = 1 := by
    rw [tsam_kxE_J hk1 hd (by omega) hu_a, if_pos hpar]
  have hkwt : kwtX k d r c w = 0 := by
    rcases hc with rfl
    rw [tsam_kwtX_one hwlt, hE]; norm_num
  have hwant : kwantT k d r w c = 0 := by
    apply tsam_want_zero_par (hq := by omega)
    rw [hc]
    have := keps_even hpar
    omega
  rw [hkwt, hwant, zero_add]
  rcases lt_or_ge w (kbb k d r) with hlt | hge
  · rw [tsam_step_neg hlt]
  · rw [tsam_step_nonneg hk1 hd hge hwQ (-c)]
    rw [show -c = -1 by rw [hc]]
    rw [tsam_far_zero_even hk1 hd hr hpar (by omega) hge]

/-! ## Row `S3`: `c = -1`, `q` odd `≤ Z-3`, `u < (q+1)d` -/

theorem tsam_S3 {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hwQ : w < kQb k d r) (h : kS3T k d r w c) : kTightAt k d r w c KMove.Am := by
  have hk1 : 1 ≤ k := by omega
  unfold kS3T at h
  obtain ⟨hqle, hpar, hc, hu⟩ := h
  unfold kTightAt
  change kwtX k d r c w +
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Am w) ≤ kwantT k d r w c
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk1 hd
  have hwlt : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) :=
    lt_of_lt_of_le hwQ (le_of_lt (tsam_Qb_lt_nsub hk1 hd))
  have hE : kxE k d r w = 0 := by
    rw [tsam_kxE_J hk1 hd (by omega) hu_a, if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
  have hkwt : kwtX k d r c w = 0 := by
    rw [hc, tsam_kwtX_neg hwlt, hE]; norm_num
  have hwant : kwantT k d r w c = 0 := by
    apply tsam_want_zero_par (hq := by omega)
    rw [hc]
    have := keps_odd hpar
    omega
  rw [hkwt, hwant, zero_add]
  rcases lt_or_ge w (kbb k d r) with hlt | hge
  · rw [tsam_step_neg hlt]
  · rw [tsam_step_nonneg hk1 hd hge hwQ (-c)]
    rw [show -c = 1 by rw [hc]; norm_num]
    rw [tsam_far_zero_odd hk1 hd hr hpar (by omega) hge]

/-! ## Row `S4`: `c = -1`, `q = Z-1`, `u < (Z-2)d` -/

theorem tsam_S4 {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hwQ : w < kQb k d r) (h : kS4T k d r w c) : kTightAt k d r w c KMove.Am := by
  have hk1 : 1 ≤ k := by omega
  unfold kS4T at h
  obtain ⟨hq, hc, hu⟩ := h
  unfold kTightAt
  change kwtX k d r c w +
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Am w) ≤ kwantT k d r w c
  have hq' : kbq k d r w + 1 = 2 * k := by unfold kbZ at hq; exact hq
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk1 hd
  have hwlt : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) :=
    lt_of_lt_of_le hwQ (le_of_lt (tsam_Qb_lt_nsub hk1 hd))
  have hpar : kbq k d r w % 2 = 1 := by omega
  have hE : kxE k d r w = 0 := by
    rw [tsam_kxE_J hk1 hd (by omega) hu_a, if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
  have hkwt : kwtX k d r c w = 0 := by
    rw [hc, tsam_kwtX_neg hwlt, hE]; norm_num
  have hwant : kwantT k d r w c = 0 := by
    apply tsam_want_zero_par (hq := by unfold kbZ; omega)
    rw [hc]
    have := keps_odd hpar
    omega
  rw [hkwt, hwant, zero_add]
  rcases lt_or_ge w (kbb k d r) with hlt | hge
  · rw [tsam_step_neg hlt]
  · rw [tsam_step_nonneg hk1 hd hge hwQ (-c)]
    rw [show -c = 1 by rw [hc]; norm_num]
    rw [tsam_far_zero_odd hk1 hd hr hpar (by omega) hge]

/-- `kxE` on a `q = Z` row (`D2k` criterion), with the `s`-test discharged. -/
theorem tsam_kxE_D2k_row {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hq : kbq k d r w = kbZ k) (hu : kbu k d r w < kba k d r)
    (hsle : kbs k d r w + 2 ≤ kbZ k) :
    kxE k d r w = if d - r ≤ kbcc k d r w then 1 else 0 := by
  have hZ : kbZ k = 2 * k := rfl
  have hrep : w = kbq k d r w * kba k d r + kbu k d r w := tsam_repr k d r w
  have hrep2 : w = 2 * k * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) := by
    calc w = kbq k d r w * kba k d r + kbu k d r w := hrep
      _ = kbZ k * kba k d r + (kbs k d r w * d + kbcc k d r w) := by
            rw [hq, kbu_eq_decomp]
      _ = 2 * k * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) := by
            rw [hZ]; rfl
  have hu' : kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d + r := by
    rw [← kbu_eq_decomp]; exact hu
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hstep : kxE k d r (2 * k * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w)) =
      if kbs k d r w ≤ 2 * k - 2 ∧ d - r ≤ kbcc k d r w then 1 else 0 :=
    kxE_crit_D2k (k := k) (d := d) (r := r) (s := kbs k d r w) (c := kbcc k d r w)
      hk hd hr hmr hcc hu'
  have hEw : kxE k d r w = kxE k d r (2 * k * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w)) := congrArg (fun z => kxE k d r z) hrep2
  rw [hEw, hstep]
  have hs : kbs k d r w ≤ 2 * k - 2 := by
    have hZk : kbZ k = 2 * k := rfl
    omega
  by_cases h : d - r ≤ kbcc k d r w
  · rw [if_pos ⟨hs, h⟩, if_pos h]
  · rw [if_neg (fun hh => h hh.2), if_neg h]

/-- `keps` at `Z-1` is `1`. -/
theorem tsam_keps_Zm1 {k : ℕ} (hk : 1 ≤ k) : keps (kbZ k - 1) = 1 := by
  apply keps_odd
  unfold kbZ
  omega

/-- `keps` at `Z-2` is `-1`. -/
theorem tsam_keps_Zm2 {k : ℕ} (hk : 1 ≤ k) : keps (kbZ k - 2) = -1 := by
  apply keps_even
  unfold kbZ
  omega

/-- Far `want` at a `(Z-1, s, cc)` block with `c' = -1` vanishes. -/
theorem tsam_far_zero_Zm1 {k d r u : ℕ} {cc s : ℕ} (hk : 1 ≤ k)
    (hq : kbq k d r u = kbZ k - 1) (hs : kbs k d r u = s) (hcc : kbcc k d r u = cc) :
    kwantT k d r u (-1) = 0 := by
  apply tsam_want_zero_of_blocks (q := kbZ k - 1) (s := s) (cc := cc) hq hs hcc
  · intro hA
    have hkp := tsam_keps_Zm1 (k := k) hk
    rw [hkp] at hA
    norm_num at hA
  · intro hB
    exact absurd hB.1 (by omega)

/-- Far `want` at a `(Z-2, Z-2+d', cc')` block with `c' = -1` vanishes. -/
theorem tsam_far_zero_Zm2 {k d r u : ℕ} {s cc : ℕ}
    (hq : kbq k d r u = kbZ k - 2) (hs : kbs k d r u = kbZ k - 2 + s) (hcc : kbcc k d r u = cc)
    (hk : 1 ≤ k) :
    kwantT k d r u (-1) = 0 := by
  apply tsam_want_zero_of_blocks (q := kbZ k - 2) (s := kbZ k - 2 + s) (cc := cc) hq hs hcc
  · intro hA
    have hZ : kbZ k = 2 * k := rfl
    omega
  · intro hB
    exact absurd hB.1 (by omega)

end Leaper

namespace Leaper

/-! ## Row `S7`: `c = 1`, `q = Z`, `m ≤ u < (Z-2)d` -/

theorem tsam_S7 {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hwQ : w < kQb k d r) (h : kS7T k d r w c) :
    kTightAt k d r w c KMove.Am := by
  have hk1 : 1 ≤ k := by omega
  unfold kS7T at h
  obtain ⟨hq, hc, hu1, hu2⟩ := h
  unfold kTightAt
  change kwtX k d r c w +
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Am w) ≤ kwantT k d r w c
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk1 hd
  have hwlt : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) :=
    lt_of_lt_of_le hwQ (le_of_lt (tsam_Qb_lt_nsub hk1 hd))
  have hsle : kbs k d r w + 2 ≤ kbZ k := tsam_s_le_Z2 hk1 hd hu2
  have hq2 : 2 ≤ kbq k d r w := by rw [hq]; unfold kbZ; omega
  have hE := tsam_kxE_D2k_row hk1 hd hr hmr hq hu_a hsle
  -- far want vanishes, split by `s = 0`
  have hfar : kwantT k d r (w - kbb k d r) (-c) = 0 := by
    rw [hc]
    by_cases hs0 : kbs k d r w = 0
    · obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
        hk1 hd hr hq2 hs0
      rw [hq] at bq
      exact tsam_far_zero_Zm2 (k := k) (d := d) (r := r) (u := w - kbb k d r)
        (s := (kbcc k d r w + r) / d) (cc := (kbcc k d r w + r) % d) bq bs bcc hk1
    · have hs1 : 1 ≤ kbs k d r w := by omega
      obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
        hk1 hd (by omega) hs1
      rw [hq] at bq
      exact tsam_far_zero_Zm1 (k := k) (d := d) (r := r) (u := w - kbb k d r)
        (s := kbs k d r w - 1) (cc := kbcc k d r w) hk1 bq bs bcc
  by_cases hcm : d - r ≤ kbcc k d r w
  · have hE1 : kxE k d r w = 1 := by rw [hE, if_pos hcm]
    have hkwt : kwtX k d r c w = 0 := by
      rw [hc, tsam_kwtX_one hwlt, hE1]; norm_num
    have hwant : kwantT k d r w c = 0 := by
      apply tsam_want_zero_of_blocks (q := kbZ k) (s := kbs k d r w) (cc := kbcc k d r w)
        hq rfl rfl
      · intro hA
        rw [show keps (kbZ k) = -1 from by
          unfold kbZ; exact keps_even (by omega)] at hA
        rw [hc] at hA
        norm_num at hA
      · intro hB
        exact absurd hB.2.2.2.2.1 (by omega)
    rw [hkwt, hwant, zero_add]
    rcases lt_or_ge w (kbb k d r) with hlt | hge
    · rw [tsam_step_neg hlt]
    · rw [tsam_step_nonneg hk1 hd hge hwQ (-c), hfar]
  · have hcm' : kbcc k d r w + r < d := by omega
    have hE0 : kxE k d r w = 0 := by rw [hE, if_neg hcm]
    have hkwt : kwtX k d r c w = 1 := by
      rw [hc, tsam_kwtX_one hwlt, hE0]; norm_num
    have hwant : kwantT k d r w c = 1 := by
      apply tsam_want_one_B_of_blocks (q := kbZ k) (s := kbs k d r w)
        (cc := kbcc k d r w) hq rfl rfl
      · unfold kbZ; omega
      · unfold kbZ; omega
      · omega
      · omega
      · exact hcm'
      · left
        exact ⟨by unfold kbZ; omega, hc⟩
    rw [hkwt, hwant]
    rcases lt_or_ge w (kbb k d r) with hlt | hge
    · rw [tsam_step_neg hlt]; norm_num
    · rw [tsam_step_nonneg hk1 hd hge hwQ (-c), hfar]; norm_num



/-! ## `kxE` on `S8` rows (`R` region with `u < U0`, and `q = Z+1`) -/

theorem tsam_kxE_R_blocks {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hu : kbu k d r w < kba k d r)
    (hv : w < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ w)
    (hU : ¬ 2 * k * d - r ≤ kbu k d r w) :
    kxE k d r w = if kbq k d r w % 2 = 0 then 1 else 0 := by
  have hw : kbq k d r w * ((2 * k - 1) * d + r) + kbu k d r w = w :=
    (tsam_repr k d r w).symm
  have hv' : kbq k d r w * ((2 * k - 1) * d + r) + kbu k d r w <
      4 * k * (2 * k * d + r) - d := by rw [hw]; exact hv
  have hE' : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      kbq k d r w * ((2 * k - 1) * d + r) + kbu k d r w := by rw [hw]; exact hE
  have h := kxE_crit_R (k := k) (d := d) (r := r) (q := kbq k d r w) (u := kbu k d r w)
    hk hd hr hmr hu hv' hE'
  rw [hw] at h
  rw [h, if_neg hU]
  simp [Nat.add_mod]

theorem tsam_kxE_D2k1_blocks {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hq : kbq k d r w = kbZ k + 1)
    (hu : kbu k d r w < 2 * k * d - r) :
    kxE k d r w = 0 := by
  have hZ : kbZ k = 2 * k := rfl
  have hbu : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have h := kxE_crit_D2k1 (k := k) (d := d) (r := r) (s := kbs k d r w) (c := kbcc k d r w)
    hk hd hr hmr (kbcc_lt_d k d r w hd) (by rw [← hbu]; exact hu)
  have hq' : kbq k d r w = 2 * k + 1 := by rw [hq, hZ]
  have heq : w = (2 * k + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) := by
    calc w = kbq k d r w * kba k d r + kbu k d r w := tsam_repr k d r w
      _ = (2 * k + 1) * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) := by
            rw [hq', hbu]; rfl
  rw [heq]
  exact h

theorem tsam_E0_le_of_q {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hq : kbZ k + 2 ≤ kbq k d r w) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ w := by
  have hZ : kbZ k = 2 * k := rfl
  have hw := tsam_repr k d r w
  have h1 : (2 * k + 2) * ((2 * k - 1) * d + r) ≤ kbq k d r w * kba k d r := by
    have hq' : kbZ k + 2 ≤ kbq k d r w := hq
    have := Nat.mul_le_mul_right (kba k d r) hq'
    rw [hZ] at this
    exact this
  have h2 : (2 * k + 2) * ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + 2 * ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul]
  have h3 : 2 * ((2 * k - 1) * d + r) = (4 * k - 2) * d + 2 * r := by
    rw [Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc]
    congr 1
    omega
  have h4 : (4 * k - 1) * d = (4 * k - 2) * d + d := by
    rw [show 4 * k - 1 = (4 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have ha0 : 0 ≤ kbu k d r w := Nat.zero_le _
  have hkba : kba k d r = (2 * k - 1) * d + r := rfl
  omega

/-! ## `want` on `S8` rows -/

/-- On an `S8` row, `want(w, c) = 1` iff `q + 2 ≤ 2Z`, `q ≤ s + Z` and `cc + r < d`. -/
theorem tsam_S8_want_one {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hc : c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1))
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (h1 : kbq k d r w + 2 ≤ 2 * kbZ k) (h2 : kbq k d r w ≤ kbs k d r w + kbZ k)
    (h3 : kbcc k d r w + r < d) :
    kwantT k d r w c = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hsle : kbs k d r w + 2 ≤ kbZ k := tsam_s_le_Z2 hk1 hd hu
  apply tsam_want_one_B_of_blocks (q := kbq k d r w) (s := kbs k d r w) (cc := kbcc k d r w)
    rfl rfl rfl
  · omega
  · exact h1
  · exact h2
  · exact hsle
  · exact h3
  · rw [hc]
    by_cases hp : kbq k d r w % 2 = 0
    · rw [if_pos hp]; exact Or.inl ⟨hp, rfl⟩
    · rw [if_neg hp]
      have hp1 : kbq k d r w % 2 = 1 := by omega
      exact Or.inr ⟨hp1, rfl⟩

theorem tsam_S8_want_zero_fail {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hc : c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1))
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hfail : ¬ (kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w ≤ kbs k d r w + kbZ k ∧
      kbcc k d r w + r < d)) :
    kwantT k d r w c = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hsle : kbs k d r w + 2 ≤ kbZ k := tsam_s_le_Z2 hk1 hd hu
  apply tsam_want_zero_of_blocks (q := kbq k d r w) (s := kbs k d r w) (cc := kbcc k d r w)
    rfl rfl rfl
  · intro hA
    omega
  · intro hB
    exact hfail ⟨hB.2.1, hB.2.2.1, hB.2.2.2.2.1⟩


/-- `(Z-2)d < U0 = 2kd - r`. -/
theorem tsam_Zm2_d_lt_U0 {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) :
    (kbZ k - 2) * d < 2 * k * d - r := by
  have hsplit : (2 * k - 2) * d + 2 * d = 2 * k * d := by
    rw [← Nat.add_mul]; congr 1; omega
  have hZ : kbZ k = 2 * k := rfl
  rw [hZ]
  omega

/-- From `u < (Z-2)d`: `s + 3 ≤ Z`. -/
theorem tsam_s_le_Z_sub3 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hu : kbu k d r w + 2 * d < kbZ k * d) :
    kbs k d r w + 3 ≤ kbZ k := by
  have hdec : kbu k d r w = kbs k d r w * d + kbcc k d r w := kbu_eq_decomp k d r w
  have h2 : (kbZ k - 2) * d = kbZ k * d - 2 * d := Nat.sub_mul _ _ _
  have hs : kbs k d r w * d < (kbZ k - 2) * d := by omega
  have hmul : d * kbs k d r w < d * (kbZ k - 2) := by
    rw [Nat.mul_comm d (kbZ k - 2), Nat.mul_comm d (kbs k d r w)]
    exact hs
  have hslt : kbs k d r w < kbZ k - 2 := Nat.lt_of_mul_lt_mul_left hmul
  omega

/-- On an `S8` row: `q ≤ 2Z - 2`. -/
theorem tsam_S8_q_le {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k) :
    kbq k d r w ≤ 2 * kbZ k - 2 := by
  have hs := tsam_s_le_Z_sub3 hk hd hu
  rcases hcond with ⟨_, h1⟩ | h2 <;> omega

/-- `kxE` on an `S8` row: `0` at `q = Z+1` (if `c = -1`), else `[q even]`. -/
theorem tsam_S8_kxE {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k) :
    kxE k d r w = if kbq k d r w % 2 = 0 then 1 else 0 := by
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk hd
  have huU : kbu k d r w < 2 * k * d - r := by
    have h1 := tsam_Zm2_d_lt_U0 hk hr
    unfold kbZ at hu
    omega
  by_cases hq1 : kbq k d r w = kbZ k + 1
  · rw [tsam_kxE_D2k1_blocks hk hd hr hmr hq1 huU]
    have hpar : ¬ (kbZ k + 1) % 2 = 0 := by
      have hZ : kbZ k = 2 * k := rfl
      omega
    rw [hq1, if_neg hpar]
  · have hqge : kbZ k + 2 ≤ kbq k d r w := by omega
    have hwlt : w < 4 * k * (2 * k * d + r) - d :=
      lt_of_lt_of_le hwQ (le_of_lt (kQb_lt_n hk hd))
    have hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ w :=
      tsam_E0_le_of_q hk hd hr hmr hqge
    have hU : ¬ 2 * k * d - r ≤ kbu k d r w := by omega
    exact tsam_kxE_R_blocks hk hd hr hmr hu_a hwlt hE hU

/-- On an `S8` row, `want(w, c) = 1` iff `cc + r < d`. -/
theorem tsam_S8_want_iff {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hc : c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1))
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k)
    (hcm : kbcc k d r w + r < d) :
    kwantT k d r w c = 1 := by
  have hqle : kbq k d r w ≤ 2 * kbZ k - 2 := tsam_S8_q_le (by omega : 1 ≤ k) hd hqlo hu hcond
  have hqge : kbq k d r w + 2 ≤ 2 * kbZ k := by omega
  have hs : kbq k d r w ≤ kbs k d r w + kbZ k := by
    rcases hcond with ⟨hge, h1⟩ | h2
    · omega
    · omega
  exact tsam_S8_want_one hk hd hqlo hqhi hc hu hqge hs hcm

theorem tsam_S8_want_zero {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w) (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hc : c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1))
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k)
    (hcm : ¬ kbcc k d r w + r < d) :
    kwantT k d r w c = 0 := by
  apply tsam_S8_want_zero_fail hk hd hqlo hqhi hc hu
  rintro ⟨-, -, h3⟩
  exact hcm h3



/-- On an `S8` row with `s = 0`: `q = Z+1` and `d ≤ cc + r`. -/
theorem tsam_S8_s0 {k d r w : ℕ} (hqlo : kbZ k + 1 ≤ kbq k d r w)
    (hs0 : kbs k d r w = 0)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k) :
    kbq k d r w = kbZ k + 1 ∧ d ≤ kbcc k d r w + r := by
  rcases hcond with ⟨hcc, hqle⟩ | hqle
  · rw [hs0] at hqle
    exact ⟨by omega, hcc⟩
  · rw [hs0] at hqle
    omega

/-- On an `S8` row: `q ≤ 2Z - 2`. -/
theorem tsam_S8_q_le_twoZ {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hqlo : kbZ k + 1 ≤ kbq k d r w)
    (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k) :
    kbq k d r w ≤ 2 * kbZ k - 2 := by
  have hs := tsam_s_le_Z_sub3 hk hd hu
  rcases hcond with ⟨hcc, h1⟩ | h2 <;> omega

/-- `S8` far (non-wrapped `s ≥ 1`) has `want = 1` when `cc + r < d`. -/
theorem tsam_S8_far_ge_one {k d r w : ℕ} {c : ℤ} (hk : 1 ≤ k) (hd : 0 < d)
    (hr : r < d) (hqlo : kbZ k + 1 ≤ kbq k d r w) (hu : kbu k d r w + 2 * d < kbZ k * d)
    (hge : kbb k d r ≤ w) (hs1 : 1 ≤ kbs k d r w)
    (hqhi : kbq k d r w + 1 ≤ 2 * kbZ k)
    (hc : c = (if kbq k d r w % 2 = 0 then (1 : ℤ) else -1))
    (hcm : kbcc k d r w + r < d)
    (hcond : (d ≤ kbcc k d r w + r ∧ kbq k d r w ≤ kbs k d r w + kbZ k + 1) ∨
      kbq k d r w + 1 ≤ kbs k d r w + kbZ k) :
    kwantT k d r (w - kbb k d r) (-c) = 1 := by
  obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
    hk hd (by omega) hs1
  have hqle2 : kbq k d r w + 1 ≤ kbs k d r w + kbZ k := by
    rcases hcond with ⟨hcc, _⟩ | h2
    · omega
    · exact h2
  apply tsam_want_one_B_of_blocks (q := kbq k d r w - 1) (s := kbs k d r w - 1)
    (cc := kbcc k d r w) bq bs bcc
  · omega
  · omega
  · omega
  · have hs2 := tsam_s_le_Z2 hk hd hu
    omega
  · exact hcm
  · rw [hc]
    by_cases hp : kbq k d r w % 2 = 0
    · rw [if_pos hp]
      have hp' : (kbq k d r w - 1) % 2 = 1 := by omega
      right
      exact ⟨hp', by norm_num⟩
    · rw [if_neg hp]
      have hp1 : kbq k d r w % 2 = 1 := by omega
      have hp' : (kbq k d r w - 1) % 2 = 0 := by omega
      left
      exact ⟨hp', by norm_num⟩



/-- Far `want` vanishes when `q_f ≥ Z` and `cc_f + r ≥ d`. -/
theorem tsam_far_zero_of_qf_ge {k d r u : ℕ} {c' : ℤ} {q s cc : ℕ}
    (hq : kbq k d r u = q) (hs : kbs k d r u = s) (hcc : kbcc k d r u = cc)
    (hqZ : kbZ k ≤ q) (hccd : ¬ cc + r < d) :
    kwantT k d r u c' = 0 := by
  apply tsam_want_zero_of_blocks (q := q) (s := s) (cc := cc) hq hs hcc
  · intro hA
    have hZ : kbZ k = 2 * k := rfl
    omega
  · intro hB
    exact absurd hB.2.2.2.2.1 hccd

/-- Far `want` vanishes at a `(Z-1, Z-2+s, cc)` block. -/
theorem tsam_far_zero_wrap {k d r u : ℕ} {c' : ℤ} {s cc : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hq : kbq k d r u = kbZ k - 1) (hs : kbs k d r u = kbZ k - 2 + s) (hcc : kbcc k d r u = cc) :
    kwantT k d r u c' = 0 := by
  apply tsam_want_zero_of_blocks (q := kbZ k - 1) (s := kbZ k - 2 + s) (cc := cc) hq hs hcc
  · intro hA
    have hZ : kbZ k = 2 * k := rfl
    omega
  · intro hB
    omega

/-! ## Row `S8` -/

theorem tsam_S8 {k d r w : ℕ} {c : ℤ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hwQ : w < kQb k d r) (h : kS8T k d r w c) :
    kTightAt k d r w c KMove.Am := by
  have hk1 : 1 ≤ k := by omega
  unfold kS8T at h
  obtain ⟨hqlo, hqhi, hc, hu, hcond⟩ := h
  unfold kTightAt
  change kwtX k d r c w +
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Am w) ≤ kwantT k d r w c
  have hu_a : kbu k d r w < kba k d r := kbu_lt_kba hk1 hd
  have hwlt : w < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) :=
    lt_of_lt_of_le hwQ (le_of_lt (tsam_Qb_lt_nsub hk1 hd))
  have hE : kxE k d r w = if kbq k d r w % 2 = 0 then 1 else 0 :=
    tsam_S8_kxE hk1 hd hr hmr hwQ hqlo hqhi hu hcond
  have hkwt : kwtX k d r c w = 0 := by
    by_cases hp : kbq k d r w % 2 = 0
    · rw [hc, if_pos hp, tsam_kwtX_one hwlt, hE, if_pos hp]; norm_num
    · rw [hc, if_neg hp, tsam_kwtX_neg hwlt, hE, if_neg hp]; norm_num
  rw [hkwt, zero_add]
  by_cases hcm : kbcc k d r w + r < d
  · have hwant : kwantT k d r w c = 1 := tsam_S8_want_iff hk hd hqlo hqhi hc hu hcond hcm
    rw [hwant]
    rcases lt_or_ge w (kbb k d r) with hlt | hge
    · rw [tsam_step_neg hlt]; omega
    · rw [tsam_step_nonneg hk1 hd hge hwQ (-c)]
      have hs1 : 1 ≤ kbs k d r w := by
        by_contra hlt0
        have hs0 : kbs k d r w = 0 := by omega
        rcases hcond with ⟨hccg, _⟩ | h2
        · omega
        · omega
      rw [tsam_S8_far_ge_one hk1 hd hr hqlo hu hge hs1 hqhi hc hcm hcond]
  · have hwant : kwantT k d r w c = 0 := tsam_S8_want_zero hk hd hqlo hqhi hc hu hcond hcm
    rw [hwant]
    rcases lt_or_ge w (kbb k d r) with hlt | hge
    · rw [tsam_step_neg hlt]
    · rw [tsam_step_nonneg hk1 hd hge hwQ (-c)]
      by_cases hs0 : kbs k d r w = 0
      · obtain ⟨hqZ1, hccm⟩ := tsam_S8_s0 hqlo hs0 hcond
        have hq2 : 2 ≤ kbq k d r w := by omega
        obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_s0 (k := k) (d := d) (r := r) (w := w)
          hk1 hd hr hq2 hs0
        have bq' : kbq k d r (w - kbb k d r) = kbZ k - 1 := by
          rw [bq, hqZ1]; omega
        have hs1d : 1 ≤ (kbcc k d r w + r) / d := by
          rw [Nat.le_div_iff_mul_le hd]
          omega
        rw [tsam_far_zero_wrap (k := k) (d := d) (r := r) (u := w - kbb k d r)
          (s := (kbcc k d r w + r) / d) (cc := (kbcc k d r w + r) % d) hk1 hs1d bq' bs bcc]
      · have hs1 : 1 ≤ kbs k d r w := by omega
        obtain ⟨bq, bs, bcc, bu⟩ := kblocks_Am_ge (k := k) (d := d) (r := r) (w := w)
          hk1 hd (by omega) hs1
        rw [tsam_far_zero_of_qf_ge (k := k) (d := d) (r := r) (u := w - kbb k d r)
          (c' := -c) (q := kbq k d r w - 1) (s := kbs k d r w - 1) (cc := kbcc k d r w)
          bq bs bcc (by omega) hcm]

/-! ## The target theorem -/

theorem kTight_SAm {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) :
    ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      kSRowT k d r w c → ¬ kSBmT k d r w c → kTightAt k d r w c KMove.Am := by
  intro w hw c hc hS hnot
  unfold kSRowT at hS
  rcases hS with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact tsam_S1 hk hd hr hw h1
  · exact absurd (Or.inl h2) hnot
  · exact absurd (Or.inr (Or.inl h3)) hnot
  · exact tsam_S3 hk hd hr hw h4
  · exact tsam_S4 hk hd hr hw h5
  · exact absurd (Or.inr (Or.inr (Or.inl h6))) hnot
  · exact absurd (Or.inr (Or.inr (Or.inr h7))) hnot
  · exact tsam_S7 hk hd hr hmr hw h8
  · exact tsam_S8 hk hd hr hmr hw h9


end Leaper
