import Proofs.Conj3UK_TightDefs

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness of the `Bp` rows

Per-row tightness `kTightAt k d r w c KMove.Bp` for the 13 `Bp` rows
`P1, P4, P8, P9, P12, P15, P17, P19, P20, P23, P24, P27, P29`.
-/

namespace Leaper

open SimpleGraph

/-! ## Generic helpers -/

theorem tpbp_nb_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - (2 * k * d + r) = kQb k d r + ((2 * k - 1) * d + r) :=
  k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk hd

theorem tpbp_lt_nb {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    w < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  have h := tpbp_nb_eq (k := k) (d := d) (r := r) hk hd
  have ha0 : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk hd
  omega

theorem tpbp_w_add_a_lt_nb {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    w + kba k d r < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  have h := tpbp_nb_eq (k := k) (d := d) (r := r) hk hd
  have ha0 : 0 < kba k d r := kba_pos hk hd
  unfold kba
  omega

/-- Block coordinates of the `Bp` successor `w + a = (q+1,s,cc)`. -/
theorem tpbp_blocks_Bp {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kbq k d r (w + kba k d r) = kbq k d r w + 1 ∧
      kbs k d r (w + kba k d r) = kbs k d r w ∧
      kbcc k d r (w + kba k d r) = kbcc k d r w ∧
      kbu k d r (w + kba k d r) = kbu k d r w := by
  have hcc : kbcc k d r w < d := kbcc_lt_d k d r w hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk hd
  have hform : w + kba k d r =
      (kbq k d r w + 1) * kba k d r + (kbs k d r w * d + kbcc k d r w) := by
    have hw := kblock_repr k d r w
    have h1 : (kbq k d r w + 1) * kba k d r =
        kbq k d r w * kba k d r + kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    omega
  obtain ⟨h1, h2, h3, h4⟩ :=
    kblocks_repr (k := k) (d := d) (r := r) (q' := kbq k d r w + 1)
      (s' := kbs k d r w) (cc' := kbcc k d r w) hcc hsd
  rw [← hform] at h1 h2 h3 h4
  rw [h4, kbu_eq_decomp]
  exact ⟨h1, h2, h3, rfl⟩

/-- `w + a` in block form `(q+1) a + u`. -/
theorem tpbp_form_Bp (k d r w : ℕ) :
    w + kba k d r =
      (kbq k d r w + 1) * ((2 * k - 1) * d + r) + kbu k d r w := by
  have hw := kblock_repr k d r w
  have hbu := kbu_eq_decomp k d r w
  have h1 : (kbq k d r w + 1) * ((2 * k - 1) * d + r) =
      kbq k d r w * kba k d r + kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]; rfl
  rw [h1]
  unfold kba at hw h1 ⊢
  rw [hbu]
  omega

theorem tpbp_stepVal_Bp {k d r w : ℕ} (hk : 1 ≤ k) (c : ℤ) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) =
      if w + kba k d r < kQb k d r then kwantT k d r (w + kba k d r) (-c) else 0 := by
  rw [knext_Bp_eq' hk, kstepVal_natCast]

/-- `kwtY` at the `Bp` row `w + a` in terms of `kyE`. -/
theorem tpbp_kwtY_at {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    {c : ℤ} (hc : c = 1 ∨ c = -1) :
    kwtY k d r c (w + kba k d r) =
      if c = 1 then (kyE k d r (w + kba k d r) : ℤ)
      else 1 - (kyE k d r (w + kba k d r) : ℤ) := by
  have hlt : w + kba k d r < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) :=
    tpbp_w_add_a_lt_nb hk hd hwQ
  rcases hc with rfl | rfl
  · rw [kwtY_one, if_neg (by omega), if_pos rfl]
  · rw [kwtY_neg, if_neg (by omega), if_neg (by norm_num)]

/-- `want = 1` from the `B`-cell condition. -/
theorem tpbp_wantB_one {k d r w : ℕ} {c : ℤ}
    (hqZ : kbZ k ≤ kbq k d r w)
    (h : kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w ≤ kbs k d r w + kbZ k ∧
      kbs k d r w + 2 ≤ kbZ k ∧ kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1))) :
    kwantT k d r w c = 1 := by
  unfold kwantT
  rw [if_neg, if_pos]
  · exact ⟨hqZ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro hA
    have := hA.2.1
    omega

/-- `want = 0` from failure of the `A` and `B` conditions. -/
theorem tpbp_want_zero {k d r w : ℕ} {c : ℤ}
    (hA : ¬ (1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w)))
    (hB : ¬ (kbZ k ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧
      kbq k d r w ≤ kbs k d r w + kbZ k ∧ kbs k d r w + 2 ≤ kbZ k ∧
      kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1)))) :
    kwantT k d r w c = 0 := by
  unfold kwantT
  rw [if_neg hA, if_neg hB]

/-- `q ≤ s` from `q d ≤ s d + cc` and `cc < d`. -/
theorem tpbp_s_ge {q s d cc : ℕ} (hcc : cc < d) (h : q * d ≤ s * d + cc) : q ≤ s := by
  by_contra hlt
  have hs : s + 1 ≤ q := by omega
  have hm := Nat.mul_le_mul_right d hs
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- `s ≤ q` from `s d + cc < (q+1) d` and `cc < d`. -/
theorem tpbp_s_le {q s d cc : ℕ} (hcc : cc < d) (h : s * d + cc < q * d + d) : s ≤ q := by
  by_contra hlt
  have hs : q + 1 ≤ s := by omega
  have hm := Nat.mul_le_mul_right d hs
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- `s < q` from `s d + cc < q d`. -/
theorem tpbp_s_lt {q s d cc : ℕ} (h : s * d + cc < q * d) : s < q := by
  by_contra hlt
  have hs : q ≤ s := by omega
  have hm := Nat.mul_le_mul_right d hs
  omega

/-- `s ≤ Z - 1` from `s d + cc < a`. -/
theorem tpbp_s_le_Z {k d r s cc : ℕ} (hk : 1 ≤ k) (hr : r < d) (hcc : cc < d)
    (hu : s * d + cc < (2 * k - 1) * d + r) : s ≤ 2 * k - 1 := by
  by_contra hlt
  have hs : 2 * k ≤ s := by omega
  have hm := Nat.mul_le_mul_right d hs
  have h2 : 2 * k * d = (2 * k - 1) * d + d :=
    n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  omega

/-- `s d + cc < a` from the block decomposition. -/
theorem tpbp_u_lt_a {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d + r := by
  rw [← kbu_eq_decomp]
  exact kbu_lt_kba hk hd

/-- `w + a + b < n`. -/
theorem tpbp_wab_lt_n {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    w + kba k d r + kbb k d r < 4 * k * (2 * k * d + r) - d := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha0 : 0 < kba k d r := kba_pos hk hd
  have hb0 : 0 < kbb k d r := kbb_pos hk hd
  unfold kba kbb
  omega

/-- `u + r < a` gives `u < (Z-1) d`. -/
theorem tpbp_u_lt_of_lt_a {k d r w : ℕ} (h : kbu k d r w + r < kba k d r) :
    kbu k d r w < (2 * k - 1) * d := by
  unfold kba at h
  omega

/-- `u + d < Z d` gives `u < (Z-1) d`. -/
theorem tpbp_u_lt_Zm1d {k d r w : ℕ} (hk : 1 ≤ k)
    (h : kbu k d r w + d < kbZ k * d) :
    kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d := by
  rw [kbu_eq_decomp] at h
  have hZ : kbZ k = 2 * k := rfl
  rw [hZ] at h
  have h2 : 2 * k * d = (2 * k - 1) * d + d :=
    n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  omega

/-! ## `y`-criterion helpers in the `R` region -/

/-- `R` region, carry `C = 1`: `kyE = [q odd]`. -/
theorem tpbp_kyE_R_C1 {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * ((2 * k - 1) * d + r) + u)
    (hq : 2 * k + 1 ≤ q) (hqle4 : q + 1 ≤ 4 * k)
    (hC : (2 * k - 1) * d + r < u + 2 * r + 1) :
    kyE k d r (q * ((2 * k - 1) * d + r) + u) = if q % 2 = 1 then 1 else 0 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := u) hk hd hr hmr hu hvb hE
  have hC1 : kMbC k d r u = 1 := by
    unfold kMbC
    rw [if_pos (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q u = 4 * k - q - 1 := by
    unfold kMbQ; rw [hC1]
  have hU : kMbU k d r u = 2 * ((2 * k - 1) * d + r) - (u + 2 * r + 1) := by
    unfold kMbU; rw [hC1]; show 2 * ((2 * k - 1) * d + r) - kMbZ r u = _
    unfold kMbZ; rfl
  have hUge : (2 * k - 2) * d < kMbU k d r u := by
    rw [hU]
    have hdm : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    have hz : u + 2 * r + 1 ≤ (2 * k - 1) * d + r + 2 * r := by omega
    omega
  have hmul : (4 * k - q - 1) * d ≤ (2 * k - 2) * d :=
    Nat.mul_le_mul_right d (by omega)
  have hflag : ¬ kMbU k d r u < kMbQ k d r q u * d := by
    rw [hQ]
    exact not_lt.mpr (le_trans hmul (le_of_lt hUge))
  have hflag' : ¬ kMbU k d r u < (4 * k - q - 1) * d := by
    rw [← hQ]; exact hflag
  rw [hcrit, hQ]
  simp only [hflag', if_false, Nat.sub_zero]
  have hpar : (4 * k - q - 1) % 2 = (q + 1) % 2 := by
    have hq1 : q + 1 ≤ 4 * k := by omega
    have h := k_par_sub_add (a := 4 * k) (b := q + 1) hq1
    have heq : 4 * k - (q + 1) = 4 * k - q - 1 := by omega
    rw [heq] at h
    have h2 : (4 * k + (q + 1)) % 2 = (q + 1) % 2 := by
      rw [Nat.add_mod]
      have h4 : (4 * k) % 2 = 0 := by
        rw [show 4 * k = 2 * (2 * k) by ring, Nat.mul_mod_right]
      rw [h4, Nat.zero_add, Nat.mod_mod]
    rw [h, h2]
  by_cases hq1 : q % 2 = 1
  · have h0 : (q + 1) % 2 = 0 := k_succ_par_zero hq1
    rw [if_pos hq1, if_pos (by rw [hpar]; exact h0)]
  · have hq0 : q % 2 = 0 := by omega
    have h1 : (q + 1) % 2 = 1 := k_succ_par_one hq0
    rw [if_neg hq1, if_neg (by rw [hpar]; exact by omega)]

/-- `R` region, carry `C = 0`, no borrow: `kyE = [q even]`. -/
theorem tpbp_kyE_R_C0_flag0 {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * ((2 * k - 1) * d + r) + u)
    (hC : u + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hflag : ¬ kMbU k d r u < kMbQ k d r q u * d) :
    kyE k d r (q * ((2 * k - 1) * d + r) + u) = if q % 2 = 0 then 1 else 0 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := u) hk hd hr hmr hu hvb hE
  have hC0 : kMbC k d r u = 0 := by
    unfold kMbC
    rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q u = 4 * k - q := by
    unfold kMbQ; rw [hC0, Nat.sub_zero]
  have hflag' : ¬ kMbU k d r u < (4 * k - q) * d := by
    rw [← hQ]; exact hflag
  rw [hcrit, hQ]
  simp only [hflag', if_false, Nat.sub_zero]
  have hqle : q ≤ 4 * k := by
    by_contra hgt
    have hle : 4 * k + 1 ≤ q := by omega
    have hm := Nat.mul_le_mul_right ((2 * k - 1) * d + r) hle
    have hn := k_n_eq_4k1a (k := k) (d := d) (r := r) hk hr hmr
    have hU0b : 2 * k * d - r < 2 * k * d + r := by omega
    omega
  have hpar : (4 * k - q) % 2 = q % 2 := by
    have h := k_par_sub_add (a := 4 * k) (b := q) hqle
    have h2 : (4 * k + q) % 2 = q % 2 := by
      rw [Nat.add_mod]
      have h4 : (4 * k) % 2 = 0 := by
        rw [show 4 * k = 2 * (2 * k) by ring, Nat.mul_mod_right]
      rw [h4, Nat.zero_add, Nat.mod_mod]
    rw [h, h2]
  by_cases hq0 : q % 2 = 0
  · rw [if_pos hq0, if_pos (by rw [hpar]; exact hq0)]
  · rw [if_neg hq0, if_neg (by rw [hpar]; exact hq0)]

/-- `R` region, carry `C = 0`, borrow: `kyE = [q odd]`. -/
theorem tpbp_kyE_R_C0_flag1 {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * ((2 * k - 1) * d + r) + u)
    (hC : u + 2 * r + 1 ≤ (2 * k - 1) * d + r) (hqle : q + 1 ≤ 4 * k)
    (hflag : kMbU k d r u < kMbQ k d r q u * d) :
    kyE k d r (q * ((2 * k - 1) * d + r) + u) = if q % 2 = 1 then 1 else 0 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := u) hk hd hr hmr hu hvb hE
  have hC0 : kMbC k d r u = 0 := by
    unfold kMbC
    rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q u = 4 * k - q := by
    unfold kMbQ; rw [hC0, Nat.sub_zero]
  have hflag' : kMbU k d r u < (4 * k - q) * d := by
    rw [← hQ]; exact hflag
  rw [hcrit, hQ]
  simp only [hflag', if_true]
  have hpar : (4 * k - q - 1) % 2 = (q + 1) % 2 := by
    have h := k_par_sub_add (a := 4 * k) (b := q + 1) hqle
    have heq : 4 * k - (q + 1) = 4 * k - q - 1 := by omega
    rw [heq] at h
    have h2 : (4 * k + (q + 1)) % 2 = (q + 1) % 2 := by
      rw [Nat.add_mod]
      have h4 : (4 * k) % 2 = 0 := by
        rw [show 4 * k = 2 * (2 * k) by ring, Nat.mul_mod_right]
      rw [h4, Nat.zero_add, Nat.mod_mod]
    rw [h, h2]
  by_cases hq1 : q % 2 = 1
  · have h0 : (q + 1) % 2 = 0 := k_succ_par_zero hq1
    rw [if_pos hq1, if_pos (by rw [hpar]; exact h0)]
  · have hq0 : q % 2 = 0 := by omega
    have h1 : (q + 1) % 2 = 1 := k_succ_par_one hq0
    rw [if_neg hq1, if_neg (by rw [hpar]; exact by omega)]

/-! ## `R`-flag determination -/

/-- If `q ≤ s + Z + 1`, then the `R`-borrow flag holds. -/
theorem tpbp_flag_true_ge {k d r q s cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hcc : cc < d) (hu : s * d + cc < (2 * k - 1) * d + r)
    (hC : s * d + cc + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hqle : q ≤ s + 2 * k + 1) (hqge : 2 * k + 1 ≤ q) :
    kMbU k d r (s * d + cc) < kMbQ k d r q (s * d + cc) * d := by
  have hsle : s ≤ 2 * k - 1 := tpbp_s_le_Z hk hr hcc hu
  have hC0 : kMbC k d r (s * d + cc) = 0 := by
    unfold kMbC; rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q (s * d + cc) = 4 * k - q := by
    unfold kMbQ; rw [hC0, Nat.sub_zero]
  have hU : kMbU k d r (s * d + cc) = (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) := by
    unfold kMbU; rw [hC0]; simp [kMbZ]
  rw [hQ, hU]
  have hprod : s * d + (2 * k - 1 - s) * d = (2 * k - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  have hprod2 : (2 * k - 1) * d = (2 * k - 1 - s) * d + s * d := by omega
  have hlt : (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) < (2 * k - 1 - s) * d := by
    omega
  have hmul : (2 * k - 1 - s) * d ≤ (4 * k - q) * d :=
    Nat.mul_le_mul_right d (by omega)
  exact lt_of_lt_of_le hlt hmul

/-- If `s + Z + 2 = q` and `cc < m`, then the `R`-borrow flag fails. -/
theorem tpbp_flag_false_eq {k d r q s cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hcc : cc < d) (hu : s * d + cc < (2 * k - 1) * d + r)
    (hC : s * d + cc + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hs : s + 2 * k + 2 = q) (hq4 : q ≤ 4 * k) (hccm : cc + r < d) :
    ¬ kMbU k d r (s * d + cc) < kMbQ k d r q (s * d + cc) * d := by
  have hC0 : kMbC k d r (s * d + cc) = 0 := by
    unfold kMbC; rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q (s * d + cc) = 4 * k - q := by
    unfold kMbQ; rw [hC0, Nat.sub_zero]
  have hU : kMbU k d r (s * d + cc) = (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) := by
    unfold kMbU; rw [hC0]; simp [kMbZ]
  have h4q : 4 * k - q = 2 * k - 2 - s := by omega
  rw [hQ, hU, h4q]
  have hle : (2 * k - 2 - s) * d ≤ (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) := by
    have h1 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hsplit : (2 * k - 2) * d = (2 * k - 2 - s) * d + s * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have hsum : (2 * k - 2 - s) * d + (s * d + cc + 2 * r + 1) ≤ (2 * k - 1) * d + r := by
      omega
    exact Nat.le_sub_of_add_le hsum
  exact not_lt.mpr hle

/-- If `s + Z + 3 ≤ q` (and `q ≤ 4k`), then the `R`-borrow flag fails. -/
theorem tpbp_flag_false_lt {k d r q s cc : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hcc : cc < d) (hu : s * d + cc < (2 * k - 1) * d + r)
    (hC : s * d + cc + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hq : s + 2 * k + 3 ≤ q) (hq4 : q ≤ 4 * k) :
    ¬ kMbU k d r (s * d + cc) < kMbQ k d r q (s * d + cc) * d := by
  have hC0 : kMbC k d r (s * d + cc) = 0 := by
    unfold kMbC; rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r q (s * d + cc) = 4 * k - q := by
    unfold kMbQ; rw [hC0, Nat.sub_zero]
  have hU : kMbU k d r (s * d + cc) = (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) := by
    unfold kMbU; rw [hC0]; simp [kMbZ]
  have hle : (4 * k - q) * d ≤ (2 * k - 1) * d + r - (s * d + cc + 2 * r + 1) := by
    have hd1 : 4 * k - q ≤ 2 * k - 3 - s := by omega
    have hmul : (4 * k - q) * d ≤ (2 * k - 3 - s) * d := Nat.mul_le_mul_right d hd1
    have h1 : (2 * k - 1) * d = (2 * k - 3) * d + 2 * d := by
      rw [show 2 * k - 1 = (2 * k - 3) + 2 by omega, Nat.add_mul]
    have hsplit : (2 * k - 3) * d = (2 * k - 3 - s) * d + s * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have hsum : (2 * k - 3 - s) * d + (s * d + cc + 2 * r + 1) ≤ (2 * k - 1) * d + r := by
      omega
    omega
  rw [hQ, hU]
  exact not_lt.mpr hle

/-! ## `want` helpers by block coordinate -/

/-- `want = 0` when `q < Z` and the `A`-condition fails. -/
theorem tpbp_want_ltZ {k d r v : ℕ} {c : ℤ} (hq : kbq k d r v < kbZ k)
    (hA : ¬ (1 ≤ kbq k d r v ∧ kbs k d r v < kbq k d r v ∧ kbcc k d r v + r < d ∧
      c = keps (kbq k d r v))) :
    kwantT k d r v c = 0 := by
  unfold kwantT
  rw [if_neg (fun h => hA ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
  rw [if_neg (fun h => by have := h.1; omega)]

/-- `want = 0` when `Z ≤ q` and the `B`-condition fails. -/
theorem tpbp_want_geZ {k d r v : ℕ} {c : ℤ} (hq : kbZ k ≤ kbq k d r v)
    (hB : ¬ (kbq k d r v + 2 ≤ 2 * kbZ k ∧ kbq k d r v ≤ kbs k d r v + kbZ k ∧
      kbs k d r v + 2 ≤ kbZ k ∧ kbcc k d r v + r < d ∧
      ((kbq k d r v % 2 = 0 ∧ c = 1) ∨ (kbq k d r v % 2 = 1 ∧ c = -1)))) :
    kwantT k d r v c = 0 := by
  unfold kwantT
  rw [if_neg (fun h => by have := h.2.1; omega)]
  rw [if_neg (fun h => hB ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]

/-- `want = 1` when `Z ≤ q` and the `B`-condition holds. -/
theorem tpbp_wantB_one_at {k d r v : ℕ} {c : ℤ} (hq : kbZ k ≤ kbq k d r v)
    (h : kbq k d r v + 2 ≤ 2 * kbZ k ∧ kbq k d r v ≤ kbs k d r v + kbZ k ∧
      kbs k d r v + 2 ≤ kbZ k ∧ kbcc k d r v + r < d ∧
      ((kbq k d r v % 2 = 0 ∧ c = 1) ∨ (kbq k d r v % 2 = 1 ∧ c = -1))) :
    kwantT k d r v c = 1 := by
  unfold kwantT
  rw [if_neg (fun hA => by have := hA.2.1; omega)]
  rw [if_pos ⟨hq, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩]

/-! ## `kyE` at the `Bp` row `w + a` by region -/

/-- Block form of `w + a` with `u = s d + cc`. -/
theorem tpbp_form_Bp_decomp (k d r w : ℕ) :
    w + kba k d r =
      (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
        (kbs k d r w * d + kbcc k d r w) := by
  rw [tpbp_form_Bp, kbu_eq_decomp]

/-- `J` region at the `Bp` row. -/
theorem tpbp_kyE_Bp_J {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : kbq k d r w + 1 ≤ 2 * k - 1) :
    kyE k d r (w + kba k d r) =
      if (kbq k d r w + 1) % 2 = 0 then
        (if kbq k d r w + 1 ≤ kbs k d r w then 1 else 0)
      else (if kbs k d r w < kbq k d r w + 1 then 1 else 0) := by
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk hd
  rw [tpbp_form_Bp_decomp]
  exact kyE_crit_J hk hd hr hmr hcc hu hq

/-- `D2k` region at the `Bp` row. -/
theorem tpbp_kyE_Bp_D2k {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : kbq k d r w + 1 = 2 * k) :
    kyE k d r (w + kba k d r) =
      if (kbs k d r w ≤ 2 * k - 2 ∧ kbcc k d r w < d - r) ∨
          kbs k d r w = 2 * k - 1 then 1 else 0 := by
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk hd
  have harg : w + kba k d r =
      2 * k * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) := by
    rw [tpbp_form_Bp_decomp, hq]
  rw [harg]
  exact kyE_crit_D2k hk hd hr hmr hcc hu

/-- `D2k1` region at the `Bp` row. -/
theorem tpbp_kyE_Bp_D2k1 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : kbq k d r w + 1 = 2 * k + 1) (hu : kbu k d r w < 2 * k * d - r) :
    kyE k d r (w + kba k d r) = 1 := by
  have hu' : kbs k d r w * d + kbcc k d r w < 2 * k * d - r := by
    rw [← kbu_eq_decomp]; exact hu
  have harg : w + kba k d r =
      (2 * k + 1) * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) := by
    rw [tpbp_form_Bp_decomp, hq]
  rw [harg]
  exact kyE_crit_D2k1 hk hd hr hmr hu' rfl

/-- `w + a < n` and `w + a + b < n` for `w < Qb`. -/
theorem tpbp_far_hyps {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    w + kba k d r < 4 * k * (2 * k * d + r) - d ∧
      w + kba k d r + kbb k d r < 4 * k * (2 * k * d + r) - d := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha0 : 0 < kba k d r := kba_pos hk hd
  have hb0 : 0 < kbb k d r := kbb_pos hk hd
  unfold kba kbb
  omega

/-! ## Row `P1` -/

theorem tpbp_tight_P1 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP1T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP1T at h
  obtain ⟨hq, hpar, hc, hlo, hhi⟩ := h
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hsd : kbs k d r w * d + kbcc k d r w < kba k d r := by
    rw [← kbu_eq_decomp]; exact kbu_lt_kba hk1 hd
  -- `s ≥ q + 1`
  have hsge : kbq k d r w + 1 ≤ kbs k d r w := by
    rw [kbu_eq_decomp] at hlo
    by_contra hlt
    have hle : kbs k d r w ≤ kbq k d r w := by omega
    have hm := Nat.mul_le_mul_right d hle
    omega
  -- `want(w,c) = 0`
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_ltZ (by omega)
    rintro ⟨_, hslt, _⟩; omega
  -- `kyE(w+a) = 0`
  have hE : kyE k d r (w + kba k d r) = 0 := by
    have hZ : kbZ k = 2 * k := rfl
    rw [tpbp_kyE_Bp_J hk1 hd hr hmr (by omega)]
    have hodd : (kbq k d r w + 1) % 2 = 1 := k_succ_par_one hpar
    rw [if_neg (by omega), if_neg (by omega)]
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
  -- far is in `P-PA` form with `want(far,-c)=0`
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_ltZ (v := w + kba k d r)
    · rw [bq]; omega
    · rw [bq, bs]
      rintro ⟨_, hslt, _⟩; omega
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW]
  split_ifs with hlt
  · rw [hfarW hlt]; norm_num
  · norm_num

/-! ## Row `P4` -/

theorem tpbp_tight_P4 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP4T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP4T at h
  obtain ⟨hq, hc, hlo, hhi⟩ := h
  have hZ : kbZ k = 2 * k := rfl
  have hq' : kbq k d r w = 2 * k - 2 := by omega
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  -- `u < (Z-1) d` forces `s ≤ Z-2`; with `u ≥ a-d` forces `s = Z-2` and `cc ≥ r`
  have hsle : kbs k d r w ≤ 2 * k - 2 := by
    have hhi' : kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d := by
      have h := tpbp_u_lt_of_lt_a hhi
      rw [kbu_eq_decomp] at h; exact h
    by_contra hlt
    have hm : (2 * k - 1) * d ≤ kbs k d r w * d :=
      Nat.mul_le_mul_right d (by omega)
    omega
  have hsge : 2 * k - 2 ≤ kbs k d r w := by
    have hlo' : (2 * k - 2) * d ≤ kbu k d r w := by
      unfold kba at hlo
      have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
        rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [kbu_eq_decomp] at hlo'
    by_contra hlt
    have hle : kbs k d r w ≤ 2 * k - 3 := by omega
    have hm : kbs k d r w * d ≤ (2 * k - 3) * d := Nat.mul_le_mul_right d hle
    have h2 : (2 * k - 2) * d = (2 * k - 3) * d + d := by
      rw [show 2 * k - 2 = (2 * k - 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hs : kbs k d r w = 2 * k - 2 := by omega
  have hccge : r ≤ kbcc k d r w := by
    rw [kbu_eq_decomp, hs] at hlo
    unfold kba at hlo
    have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  -- `want(w,c) = 0`
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_ltZ (k := k) (d := d) (r := r) (by omega)
    rintro ⟨_, hslt, _⟩; omega
  -- `kyE(w+a) = 1` (`J`, `q_v = Z-1` odd, `s = Z-2 < q_v`)
  have hE : kyE k d r (w + kba k d r) = 1 := by
    rw [tpbp_kyE_Bp_J hk1 hd hr hmr (by omega), hq']
    have hodd : (2 * k - 2 + 1) % 2 = 1 := by
      have h2 : 2 * k - 2 + 1 = 2 * (k - 1) + 1 := by omega
      rw [h2, Nat.add_mod]
      have : (2 * (k - 1)) % 2 = 0 := Nat.mul_mod_right 2 (k - 1)
      rw [this, Nat.zero_add]
    rw [if_neg (by omega), if_pos (by omega)]
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_ltZ (v := w + kba k d r)
    · rw [bq]; omega
    · rw [bq, bs, bcc]
      rintro ⟨_, hslt, hccd, _⟩
      omega
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW]
  split_ifs with hlt
  · rw [hfarW hlt]; norm_num
  · norm_num

/-! ## Row `P8` -/

theorem tpbp_tight_P8 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP8T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP8T at h
  obtain ⟨hq, hc, hlo, hhi⟩ := h
  have hZ : kbZ k = 2 * k := rfl
  have hq' : kbq k d r w = 2 * k - 1 := by omega
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  -- `s = Z-2` and `cc ≥ m`
  have hsle : kbs k d r w ≤ 2 * k - 2 := by
    have hhi' : kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d := by
      have h := tpbp_u_lt_of_lt_a hhi
      rw [kbu_eq_decomp] at h; exact h
    by_contra hlt
    have hm : (2 * k - 1) * d ≤ kbs k d r w * d :=
      Nat.mul_le_mul_right d (by omega)
    omega
  have hsge : 2 * k - 2 ≤ kbs k d r w := by
    have hlo' : (2 * k - 2) * d ≤ kbu k d r w := by
      unfold kba at hlo
      have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
        rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    rw [kbu_eq_decomp] at hlo'
    by_contra hlt
    have hle : kbs k d r w ≤ 2 * k - 3 := by omega
    have hm : kbs k d r w * d ≤ (2 * k - 3) * d := Nat.mul_le_mul_right d hle
    have h2 : (2 * k - 2) * d = (2 * k - 3) * d + d := by
      rw [show 2 * k - 2 = (2 * k - 3) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  have hs : kbs k d r w = 2 * k - 2 := by omega
  have hccge : d - r ≤ kbcc k d r w := by
    rw [kbu_eq_decomp, hs] at hlo
    unfold kba at hlo
    have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  -- `want(w,c) = 0`
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_ltZ (k := k) (d := d) (r := r) (by omega)
    rintro ⟨_, hslt, hccd, _⟩; omega
  -- `kyE(w+a) = 0` (`D2k`, `s = Z-2`, `cc ≥ m`)
  have hE : kyE k d r (w + kba k d r) = 0 := by
    rw [tpbp_kyE_Bp_D2k hk1 hd hr hmr (by omega)]
    rw [if_neg]
    rintro (⟨_, hlt⟩ | hlt)
    · omega
    · omega
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
  -- far: `q_v = Z`, `s = Z-2`, `cc ≥ m`, so `B`-condition fails
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r)
    · rw [bq]; omega
    · rw [bq, bs, bcc]
      rintro ⟨_, _, _, hccd, _⟩
      omega
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW]
  split_ifs with hlt
  · rw [hfarW hlt]; norm_num
  · norm_num

/-! ## Row `P9` -/

theorem tpbp_tight_P9 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP9T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP9T at h
  obtain ⟨hq, hpar, hc, hlo, hhi⟩ := h
  have hZ : kbZ k = 2 * k := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hsge : kbq k d r w + 1 ≤ kbs k d r w := by
    rw [kbu_eq_decomp] at hlo
    by_contra hlt
    have hle : kbs k d r w ≤ kbq k d r w := by omega
    have hm := Nat.mul_le_mul_right d hle
    omega
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_ltZ (k := k) (d := d) (r := r) (by omega)
    rintro ⟨_, _, _, hc'⟩
    have hqodd : kbq k d r w % 2 = 1 := hpar
    have : keps (kbq k d r w) = 1 := keps_odd hqodd
    rw [hc, this] at hc'; norm_num at hc'
  -- `kyE(w+a) = 1` (`J`, `q_v = q+1` even, `q_v ≤ s`)
  have hE : kyE k d r (w + kba k d r) = 1 := by
    rw [tpbp_kyE_Bp_J hk1 hd hr hmr (by omega)]
    have heven : (kbq k d r w + 1) % 2 = 0 := k_succ_par_zero hpar
    rw [if_pos heven, if_pos (by omega)]
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_ltZ (v := w + kba k d r)
    · rw [bq]; omega
    · rw [bq, bs]
      rintro ⟨_, hslt, _⟩; omega
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW]
  split_ifs with hlt
  · rw [hfarW hlt]; norm_num
  · norm_num

/-- Tightness finish when `kwt` and `want(w,c)` vanish and the far `want` vanishes where defined. -/
theorem tpbp_finish_zero {k d r w : ℕ} {c : ℤ} (hk : 1 ≤ k) (hd : 0 < d)
    (hwQ : w < kQb k d r) (hwt : kwtY k d r c (w + kba k d r) = 0)
    (hW : kwantT k d r w c = 0)
    (hfar : ∀ hlt : w + kba k d r < kQb k d r,
      kwantT k d r (w + kba k d r) (-c) = 0) :
    kTightAt k d r w c KMove.Bp := by
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk, hwt, hW]
  split_ifs with hlt
  · rw [hfar hlt]; norm_num
  · norm_num

/-! ## Row `P12` -/

theorem tpbp_tight_P12 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP12T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP12T at h
  obtain ⟨hq, hc, hu⟩ := h
  have hcc := kbcc_lt_d k d r w hd
  have hs0 : kbs k d r w = 0 := by
    rw [kbu_eq_decomp] at hu
    by_contra hne
    have hs1 : 1 ≤ kbs k d r w := by omega
    have hm : d ≤ kbs k d r w * d := Nat.le_mul_of_pos_left d hs1
    omega
  have hccr : kbcc k d r w + r < d := by
    rw [kbu_eq_decomp, hs0] at hu; simpa using hu
  have hq2k : kbq k d r w = 2 * k := by unfold kbZ at hq; omega
  have hpar : kbq k d r w % 2 = 0 := by rw [hq2k]; exact Nat.mul_mod_right 2 k
  have hu_lt : kbu k d r w < 2 * k * d - r := by
    have hU : 2 * k * d - r = (2 * k - 1) * d + (d - r) := k_U0_eq hk1 hr hmr
    have hbu : kbu k d r w = kbcc k d r w := by rw [kbu_eq_decomp, hs0]; simp
    rw [hU, hbu]
    have h1 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    omega
  -- `want(w,c) = 1`
  have hW : kwantT k d r w c = 1 := by
    apply tpbp_wantB_one_at (hq := by omega)
    refine ⟨by omega, by omega, by omega, hccr, Or.inl ⟨hpar, hc⟩⟩
  -- `kyE(w+a) = 1`
  have hE : kyE k d r (w + kba k d r) = 1 := by
    exact tpbp_kyE_Bp_D2k1 hk1 hd hr hmr (by omega) hu_lt
  have hkwt : kwtY k d r c (w + kba k d r) = 1 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq, bs]
    rintro ⟨_, hle, _⟩; omega
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW]
  split_ifs with hlt
  · rw [hfarW hlt]; norm_num
  · norm_num

/-! ## Row `P15` -/

theorem tpbp_tight_P15 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP15T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP15T at h
  obtain ⟨hq, hc, hu⟩ := h
  have hcc := kbcc_lt_d k d r w hd
  have hZk : kbZ k = 2 * k := rfl
  have hq2k : kbq k d r w = 2 * k := by unfold kbZ at hq; omega
  have hu' : kba k d r ≤ kbu k d r w + 2 * r := hu
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_geZ (v := w) (by omega)
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨_, hc1⟩ | ⟨hodd, _⟩
    · rw [hc] at hc1; norm_num at hc1
    · omega
  -- `kyE(w+a) = 1`
  have hE : kyE k d r (w + kba k d r) = 1 := by
    by_cases hU : 2 * k * d - r ≤ kbu k d r w
    · -- `R` region, carry `C = 1`
      have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
      have hform := tpbp_form_Bp_decomp k d r w
      have hwab := (tpbp_far_hyps hk1 hd hwQ).2
      have hUδ := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk1 hr hmr
      have hE0eq := k_E0_eq_U0 (k := k) (d := d) (r := r) hk1 hr hmr
      have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
          4 * k * (2 * k * d + r) - d := by
        rw [← hform]; exact hwab
      have hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
          (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
            (kbs k d r w * d + kbcc k d r w) := by
        rw [hE0eq, hq2k]
        have hkbu := kbu_eq_decomp k d r w
        omega
      have hC : (2 * k - 1) * d + r <
          (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 := by
        have hkbu := kbu_eq_decomp k d r w
        unfold kba at hUδ
        omega
      have hky := tpbp_kyE_R_C1 (k := k) (d := d) (r := r)
        (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
        hk1 hd hr hmr hu hvb hE0 (by omega) (by omega) hC
      rw [hform]
      rw [hky]
      have hpar : (kbq k d r w + 1) % 2 = 1 := by
        rw [hq2k, Nat.add_mod]
        have h2 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
        rw [h2, Nat.zero_add, Nat.mod_mod]
      rw [if_pos hpar]
    · -- `D2k1` region
      have hlt : kbu k d r w < 2 * k * d - r := by omega
      exact tpbp_kyE_Bp_D2k1 hk1 hd hr hmr (by omega) hlt
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq, bs, bcc]
    rintro ⟨_, hle, _⟩; omega
  exact tpbp_finish_zero hk1 hd hwQ hkwt hW hfarW

/-- `U0 ≤ a + u` for `d < 2r`. -/
theorem tpbp_U0_le_a_add {k d r u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r ≤ (2 * k - 1) * d + r + u := by
  have h : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  omega

/-- `kyE` at the `Bp` row for a state with `q_v = 2k+2`, carry `C = 1`: value `0`. -/
theorem tpbp_kyE_Zp2_C1 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq : kbq k d r w + 1 = 2 * k + 2)
    (hC : (2 * k - 1) * d + r < kbu k d r w + 2 * r + 1) :
    kyE k d r (w + kba k d r) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hform := tpbp_form_Bp_decomp k d r w
  have hwab := (tpbp_far_hyps hk1 hd hwQ).2
  have hUδ := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk1 hr hmr
  have hE0eq := k_E0_eq_U0 (k := k) (d := d) (r := r) hk1 hr hmr
  have hkbu := kbu_eq_decomp k d r w
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hwab
  have hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
        (kbs k d r w * d + kbcc k d r w) := by
    have hU : 2 * k * d - r ≤
        ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) :=
      tpbp_U0_le_a_add (k := k) (d := d) (r := r)
        (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
    have hq' : 2 * k + 2 = (kbq k d r w + 1) := by omega
    have hstep : (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) ≤
        (2 * k + 1) * ((2 * k - 1) * d + r) +
          (((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w)) :=
      Nat.add_le_add_left hU _
    have hfin : (2 * k + 1) * ((2 * k - 1) * d + r) +
        (((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w)) =
        (2 * k + 2) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      ring
    calc 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
        = (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) := hE0eq
      _ ≤ _ := hstep
      _ = (2 * k + 2) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := hfin
      _ = (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := by rw [hq']
  have hC' : (2 * k - 1) * d + r <
      (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 := by omega
  have hky := tpbp_kyE_R_C1 (k := k) (d := d) (r := r)
    (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
    hk1 hd hr hmr hu hvb hE0 (by omega) (by omega) hC'
  rw [hform, hky, hq]
  have h0 : ¬ (2 * k + 2) % 2 = 1 := by
    have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h2, Nat.mul_mod_right]; omega
  rw [if_neg h0]

/-- `kyE` at the `Bp` row for `q_v = 2k+2`, carry `C = 0`: `1` iff `u < m`, else `0`. -/
theorem tpbp_kyE_Zp2_C0 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq : kbq k d r w + 1 = 2 * k + 2)
    (hC : kbu k d r w + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hum : kbu k d r w < d - r) :
    kyE k d r (w + kba k d r) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hform := tpbp_form_Bp_decomp k d r w
  have hwab := (tpbp_far_hyps hk1 hd hwQ).2
  have hUδ := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk1 hr hmr
  have hE0eq := k_E0_eq_U0 (k := k) (d := d) (r := r) hk1 hr hmr
  have hkbu := kbu_eq_decomp k d r w
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hwab
  have hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
        (kbs k d r w * d + kbcc k d r w) := by
    have hU : 2 * k * d - r ≤
        ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) :=
      tpbp_U0_le_a_add (k := k) (d := d) (r := r)
        (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
    have hq' : 2 * k + 2 = (kbq k d r w + 1) := by omega
    have hstep : (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) ≤
        (2 * k + 1) * ((2 * k - 1) * d + r) +
          (((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w)) :=
      Nat.add_le_add_left hU _
    have hfin : (2 * k + 1) * ((2 * k - 1) * d + r) +
        (((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w)) =
        (2 * k + 2) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      ring
    calc 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
        = (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) := hE0eq
      _ ≤ _ := hstep
      _ = (2 * k + 2) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := hfin
      _ = (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
          (kbs k d r w * d + kbcc k d r w) := by rw [hq']
  have hC' : (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 ≤ (2 * k - 1) * d + r := by
    omega
  -- flag failure: `kMbU ≥ (4k - q_v) d`
  have hC0 : kMbC k d r (kbs k d r w * d + kbcc k d r w) = 0 := by
    unfold kMbC; rw [if_neg (by unfold kMbZ; omega)]
  have hQ : kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) = 2 * k - 2 := by
    unfold kMbQ; rw [hC0, hq]; omega
  have hU : kMbU k d r (kbs k d r w * d + kbcc k d r w) =
      (2 * k - 1) * d + r - ((kbs k d r w * d + kbcc k d r w) + 2 * r + 1) := by
    unfold kMbU; rw [hC0]; simp [kMbZ]
  have hflag : ¬ kMbU k d r (kbs k d r w * d + kbcc k d r w) <
      kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
    rw [hQ, hU]
    have h1 : (2 * k - 2) * d = (2 * k - 1) * d + r - (d + r) := by
      have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
        n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
      omega
    omega
  have hky := tpbp_kyE_R_C0_flag0 (k := k) (d := d) (r := r)
    (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
    hk1 hd hr hmr hu hvb hE0 hC' hflag
  rw [hform, hky, hq]
  have h0 : (2 * k + 2) % 2 = 0 := by
    have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h2, Nat.mul_mod_right]
  rw [if_pos h0]

/-! ## Row `P17` -/

theorem tpbp_tight_P17 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP17T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP17T at h
  obtain ⟨hq, hU0, hc, hu⟩ := h
  have hZk : kbZ k = 2 * k := rfl
  have hqodd : kbq k d r w % 2 = 1 := by
    rw [hq, hZk]; omega
  have hW : kwantT k d r w c = 0 := by
    apply tpbp_want_geZ (v := w) (by omega)
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨hpar, _⟩ | ⟨_, hc1⟩
    · omega
    · rw [hc] at hc1; norm_num at hc1
  -- `kyE(w+a) = 0`: `q_v = Z+2`, carry `C = 1`
  have hE : kyE k d r (w + kba k d r) = 0 := by
    apply tpbp_kyE_Zp2_C1 hk hd hr hmr hwQ (by omega)
    unfold kba at hu
    omega
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq, bs, bcc]
    rintro ⟨_, hle, _⟩; omega
  exact tpbp_finish_zero hk1 hd hwQ hkwt hW hfarW

/-- `q = 2Z-1` and `w < Qb` give `u + 2r < a`. -/
theorem tpbp_u_lt_a_2r {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq : kbq k d r w + 1 = 2 * kbZ k) :
    kbu k d r w + 2 * r < kba k d r := by
  have hq' : kbq k d r w = 4 * k - 1 := by unfold kbZ at hq; omega
  have hQb : kQb k d r = (4 * k - 2) * (kba k d r + d) := by
    unfold kQb
    have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
    rw [show (4 * k - 2) * (2 * k * d + r) = (4 * k - 2) * kbb k d r from rfl, hb]
  have hw := kblock_repr k d r w
  have hkbu := kbu_eq_decomp k d r w
  have hQb' : w < (4 * k - 2) * (kba k d r + d) := by rw [← hQb]; exact hwQ
  rw [hw, hq'] at hQb'
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  have hcalc : (4 * k - 1) * ((2 * k - 1) * d + r) =
      (4 * k - 2) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
    rw [show 4 * k - 1 = (4 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hcalc2 : (4 * k - 2) * ((2 * k - 1) * d + r + d) =
      (4 * k - 2) * ((2 * k - 1) * d + r) + (4 * k - 2) * d := Nat.mul_add _ _ _
  rw [ha, hcalc, hcalc2] at hQb'
  have h4d : (4 * k - 2) * d = 2 * ((2 * k - 1) * d) := by
    rw [show 4 * k - 2 = 2 * (2 * k - 1) by omega, Nat.mul_assoc]
  rw [h4d] at hQb'
  have hkey : kbs k d r w * d + kbcc k d r w + ((2 * k - 1) * d + r) <
      2 * ((2 * k - 1) * d) := by omega
  have hd0 : 0 < (2 * k - 1) * d := Nat.mul_pos (by omega) hd
  rw [ha]
  omega

/-- `E0 ≤ q a + u` when `2k+2 ≤ q` and `U0 ≤ a + u`. -/
theorem tpbp_E0_le {k d r q u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hq : 2 * k + 2 ≤ q) (hU : 2 * k * d - r ≤ (2 * k - 1) * d + r + u) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + u := by
  have hE0 := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
  have h1 : (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) ≤
      (2 * k + 1) * ((2 * k - 1) * d + r) +
        (((2 * k - 1) * d + r) + u) := Nat.add_le_add_left hU _
  have h2 : (2 * k + 1) * ((2 * k - 1) * d + r) +
        (((2 * k - 1) * d + r) + u) =
      (2 * k + 2) * ((2 * k - 1) * d + r) + u := by
    have h : (2 * k + 2) * ((2 * k - 1) * d + r) =
        (2 * k + 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    calc (2 * k + 1) * ((2 * k - 1) * d + r) + (((2 * k - 1) * d + r) + u)
        = ((2 * k + 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r)) + u :=
          (Nat.add_assoc _ _ _).symm
      _ = (2 * k + 2) * ((2 * k - 1) * d + r) + u := by rw [← h]
  have h3 : (2 * k + 2) * ((2 * k - 1) * d + r) + u ≤
      q * ((2 * k - 1) * d + r) + u :=
    Nat.add_le_add_right (Nat.mul_le_mul_right ((2 * k - 1) * d + r) hq) u
  omega

/-- Far hypotheses at the `Bp` row, in `u = s d + cc` form. -/
theorem tpbp_Bp_hyps {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    kbs k d r w * d + kbcc k d r w < (2 * k - 1) * d + r ∧
      w + kba k d r < 4 * k * (2 * k * d + r) - d ∧
      w + kba k d r + kbb k d r < 4 * k * (2 * k * d + r) - d := by
  have h1 := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk hd
  have h2 := tpbp_far_hyps hk hd hwQ
  exact ⟨h1, h2.1, h2.2⟩

/-! ## Row `P19` -/

theorem tpbp_tight_P19 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP19T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  have hZk : kbZ k = 2 * k := rfl
  unfold kP19T at h
  obtain ⟨hq, hU0, hc, hhi, hccm, hsle1⟩ := h
  have hq' : kbq k d r w = 2 * k + 1 := by omega
  have hcc := kbcc_lt_d k d r w hd
  have hccr : kbcc k d r w + r < d := by omega
  have hs01 : kbs k d r w = 0 ∨ kbs k d r w = 1 := by omega
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hfar.2
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hU := tpbp_U0_le_a_add (k := k) (d := d) (r := r) (u := kbs k d r w * d + kbcc k d r w)
    hk1 hr hmr
  have hE0 := tpbp_E0_le hk1 hr hmr (by omega : 2 * k + 2 ≤ kbq k d r w + 1) hU
  have hA : (2 * k - 1) * d = (2 * k - 2) * d + d :=
    n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
  have hA3 : (2 * k - 1) * d = (2 * k - 3) * d + 2 * d := by
    rw [show 2 * k - 1 = (2 * k - 3) + 2 by omega, Nat.add_mul]
  have hd3 : 2 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  have hC0 : (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 ≤ (2 * k - 1) * d + r := by
    rcases hs01 with hs | hs
    · rw [hs]; simp only [Nat.zero_mul, Nat.zero_add]
      have h1 : d ≤ (2 * k - 1) * d := k_pred_d_ge hk1
      omega
    · rw [hs]; omega
  have hC0m : kMbC k d r (kbs k d r w * d + kbcc k d r w) = 0 := by
    unfold kMbC; rw [if_neg (by unfold kMbZ; omega)]
  have hQm : kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) = 2 * k - 2 := by
    unfold kMbQ; rw [hC0m, hq']; omega
  have hUm : kMbU k d r (kbs k d r w * d + kbcc k d r w) =
      (2 * k - 1) * d + r - ((kbs k d r w * d + kbcc k d r w) + 2 * r + 1) := by
    unfold kMbU; rw [hC0m]; simp [kMbZ]
  have hvd : (2 * k - 2) * d + d = (2 * k - 1) * d := by
    rw [show (2 * k - 2) * d + d = ((2 * k - 2) + 1) * d by rw [Nat.add_mul, Nat.one_mul]]
    rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  by_cases hs0 : kbs k d r w = 0
  · -- sub-case `s = 0`
    have hW0 : kwantT k d r w c = 0 := by
      apply tpbp_want_geZ (v := w) (by omega)
      rintro ⟨_, hle, _⟩; omega
    have hflag : ¬ kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      rw [hQm, hUm, hs0]; simp only [Nat.zero_mul, Nat.zero_add]
      have h3 : kbcc k d r w + 2 * r + 1 ≤ d + r := by omega
      have h4 : (2 * k - 2) * d ≤ (2 * k - 1) * d + r - (kbcc k d r w + 2 * r + 1) := by
        omega
      exact not_lt.mpr h4
    have hky := tpbp_kyE_R_C0_flag0 (k := k) (d := d) (r := r)
      (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
      hk1 hd hr hmr hu hvb hE0 hC0 hflag
    have hE : kyE k d r (w + kba k d r) = 1 := by
      rw [hform, hky, hq']
      have h0 : (2 * k + 2) % 2 = 0 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, Nat.mul_mod_right]
      rw [if_pos h0]
    have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
    have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
      intro hlt
      obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
      apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
      rw [bq, bs]
      rintro ⟨_, hle, _, _, _⟩; omega
    exact tpbp_finish_zero hk1 hd hwQ hkwt hW0 hfarW
  · -- sub-case `s = 1`
    have hs1 : kbs k d r w = 1 := by omega
    have hW1 : kwantT k d r w c = 1 := by
      apply tpbp_wantB_one_at (v := w) (hq := by omega)
      refine ⟨by omega, by omega, by omega, hccr, Or.inr ⟨by omega, hc⟩⟩
    have hflag : kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      rw [hQm, hUm, hs1]
      have hsub : (2 * k - 1) * d + r - (d + kbcc k d r w + 2 * r + 1) =
          (2 * k - 2) * d - (kbcc k d r w + r + 1) := by omega
      simp only [one_mul]
      rw [hsub]
      have h3 : 0 < kbcc k d r w + r + 1 := by omega
      exact Nat.sub_lt (by omega) h3
    have hky := tpbp_kyE_R_C0_flag1 (k := k) (d := d) (r := r)
      (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
      hk1 hd hr hmr hu hvb hE0 hC0 (by omega) hflag
    have hE : kyE k d r (w + kba k d r) = 0 := by
      rw [hform, hky, hq']
      have h0 : ¬ (2 * k + 2) % 2 = 1 := by
        have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
        rw [h2, Nat.mul_mod_right]; omega
      rw [if_neg h0]
    have hkwt : kwtY k d r c (w + kba k d r) = 1 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
    have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
      intro hlt
      obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
      apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
      rw [bq, bs]
      rintro ⟨_, hle, _, _, _⟩; omega
    unfold kTightAt
    change kwtY k d r c (w + kba k d r) +
        kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
          (knext k d r KMove.Bp w) ≤ kwantT k d r w c
    rw [tpbp_stepVal_Bp hk1, hkwt, hW1]
    split_ifs with hlt
    · rw [hfarW hlt]; norm_num
    · norm_num

/-! ## Row `P23` -/

theorem tpbp_tight_P23 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP23T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  have hZk : kbZ k = 2 * k := rfl
  unfold kP23T at h
  obtain ⟨hqlo, hqhi, hpar, hc, hu⟩ := h
  have hq' : 2 * k + 2 ≤ kbq k d r w + 1 := by
    have h : 2 * k + 2 ≤ kbq k d r w := by omega
    omega
  have hqle4 : kbq k d r w + 1 + 1 ≤ 4 * k := by
    have h : kbq k d r w + 2 ≤ 4 * k := by omega
    omega
  have hW0 : kwantT k d r w c = 0 := by
    apply tpbp_want_geZ (v := w) (by omega)
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨_, hc1⟩ | ⟨hodd, _⟩
    · rw [hc] at hc1; norm_num at hc1
    · omega
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hfar.2
  have hU0le := tpbp_U0_le_a_add (k := k) (d := d) (r := r)
    (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
  have hE0 := tpbp_E0_le hk1 hr hmr hq' hU0le
  have hC : (2 * k - 1) * d + r <
      (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 := by
    rw [kbu_eq_decomp] at hu; unfold kba at hu; omega
  have hky := tpbp_kyE_R_C1 (k := k) (d := d) (r := r)
    (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
    hk1 hd hr hmr (tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd)
    hvb hE0 (by omega) hqle4 hC
  have hE : kyE k d r (w + kba k d r) = 1 := by
    rw [hform, hky]
    have hodd : (kbq k d r w + 1) % 2 = 1 := k_succ_par_one hpar
    rw [if_pos hodd]
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq]
    have hodd : (kbq k d r w + 1) % 2 = 1 := k_succ_par_one hpar
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨h0, _⟩ | ⟨_, hc1⟩
    · omega
    · rw [hc] at hc1; norm_num at hc1
  exact tpbp_finish_zero hk1 hd hwQ hkwt hW0 hfarW

/-! ## Row `P27` -/

theorem tpbp_tight_P27 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP27T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  have hZk : kbZ k = 2 * k := rfl
  unfold kP27T at h
  obtain ⟨hqlo, hqhi, hpar, hc, hu, hdisj⟩ := h
  have hq' : 2 * k + 2 ≤ kbq k d r w + 1 := by omega
  have hqle4 : kbq k d r w + 1 + 1 ≤ 4 * k := by
    have h : kbq k d r w + 3 ≤ 4 * k := by omega
    omega
  have hW0 : kwantT k d r w c = 0 := by
    apply tpbp_want_geZ (v := w) (by omega)
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨hpar0, _⟩ | ⟨_, hc1⟩
    · omega
    · rw [hc] at hc1; norm_num at hc1
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hfar.2
  have hU0le := tpbp_U0_le_a_add (k := k) (d := d) (r := r)
    (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
  have hE0 := tpbp_E0_le hk1 hr hmr hq' hU0le
  have hC : (2 * k - 1) * d + r <
      (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 := by
    rw [← kbu_eq_decomp]
    exact Nat.lt_succ_of_le hu
  have hky := tpbp_kyE_R_C1 (k := k) (d := d) (r := r)
    (q := kbq k d r w + 1) (u := kbs k d r w * d + kbcc k d r w)
    hk1 hd hr hmr (tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd)
    hvb hE0 (by omega) hqle4 hC
  have hE : kyE k d r (w + kba k d r) = 0 := by
    rw [hform, hky]
    have heven : (kbq k d r w + 1) % 2 = 0 := k_succ_par_zero hpar
    rw [if_neg (by omega : ¬ (kbq k d r w + 1) % 2 = 1)]
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq]
    have heven : (kbq k d r w + 1) % 2 = 0 := k_succ_par_zero hpar
    rintro ⟨_, _, _, _, hcase⟩
    rcases hcase with ⟨_, hc1⟩ | ⟨hodd, _⟩
    · rw [hc] at hc1; norm_num at hc1
    · omega
  exact tpbp_finish_zero hk1 hd hwQ hkwt hW0 hfarW

/-! ## Row `P20` -/

theorem tpbp_tight_P20 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP20T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  have hZk : kbZ k = 2 * k := rfl
  unfold kP20T at h
  obtain ⟨hqlo, hqhi, hpar, hc, hhi, hsle, hccm⟩ := h
  have hq' : 2 * k + 2 ≤ kbq k d r w + 1 := by unfold kbZ at hqlo; omega
  have hqle4 : kbq k d r w + 1 + 1 ≤ 4 * k := by
    have h : kbq k d r w + 2 ≤ 4 * k := by unfold kbZ at hqhi; omega
    omega
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hfar.2
  have hU0le := tpbp_U0_le_a_add (k := k) (d := d) (r := r)
    (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
  have hE0 := tpbp_E0_le hk1 hr hmr hq' hU0le
  have hsd_lt : kbs k d r w * d + kbcc k d r w < (2 * k - 2) * d := by
    have h1 : kbu k d r w + 2 * d < kbZ k * d := hhi
    rw [kbu_eq_decomp, hZk] at h1
    have he : 2 * k * d = (2 * k - 2) * d + 2 * d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hC : (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 ≤ (2 * k - 1) * d + r := by
    have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    omega
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq, bs, bcc, hZk] at *
    rintro ⟨_, hle, _, _, _⟩; omega
  by_cases hbig : kbq k d r w ≤ kbs k d r w + 2 * k
  · -- `s + Z ≥ q`: flag holds, `E = 1`, `wt = 1`, `want = 1`
    have hccr : kbcc k d r w + r < d := by
      rcases hccm with h | h
      · exact h
      · omega
    have hflag : kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      have hqle : kbq k d r w + 1 ≤ kbs k d r w + kbZ k + 1 := by rw [hZk]; omega
      exact tpbp_flag_true_ge hk1 hd hr hcc hu hC hqle (by omega)
    have hE : kyE k d r (w + kba k d r) = 1 := by
      rw [hform, tpbp_kyE_R_C0_flag1 hk1 hd hr hmr hu hvb hE0 hC hqle4 hflag]
      have hodd : (kbq k d r w + 1) % 2 = 1 := k_succ_par_one hpar
      rw [if_pos hodd]
    have hW1 : kwantT k d r w c = 1 := by
      apply tpbp_wantB_one_at (v := w) (hq := by unfold kbZ at hqlo; omega)
      refine ⟨by unfold kbZ at hqhi; omega, by rw [hZk]; omega, by
        unfold kbZ at hqhi; omega, hccr, Or.inl ⟨hpar, hc⟩⟩
    have hkwt : kwtY k d r c (w + kba k d r) = 1 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
    unfold kTightAt
    change kwtY k d r c (w + kba k d r) +
        kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
          (knext k d r KMove.Bp w) ≤ kwantT k d r w c
    rw [tpbp_stepVal_Bp hk1, hkwt, hW1]
    split_ifs with hlt
    · rw [hfarW hlt]; norm_num
    · norm_num
  · -- `s + Z < q`: flag fails, `E = 0`, `wt = 0`, `want = 0`
    have hflag : ¬ kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      by_cases heq : kbs k d r w + 2 * k + 2 = kbq k d r w + 1
      · have hccr : kbcc k d r w + r < d := by
          rcases hccm with h | h
          · exact h
          · omega
        exact tpbp_flag_false_eq hk1 hd hr hcc hu hC heq (by omega) hccr
      · exact tpbp_flag_false_lt hk1 hd hr hcc hu hC (by omega) (by omega)
    have hE : kyE k d r (w + kba k d r) = 0 := by
      rw [hform, tpbp_kyE_R_C0_flag0 hk1 hd hr hmr hu hvb hE0 hC hflag]
      have hodd : (kbq k d r w + 1) % 2 = 1 := k_succ_par_one hpar
      have h0 : ¬ (kbq k d r w + 1) % 2 = 0 := by omega
      rw [if_neg h0]
    have hW0 : kwantT k d r w c = 0 := by
      apply tpbp_want_geZ (v := w) (by unfold kbZ at hqlo; omega)
      rintro ⟨_, hle, _, _, _⟩; omega
    have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inl hc), hc, hE]; norm_num
    exact tpbp_finish_zero hk1 hd hwQ hkwt hW0 hfarW

/-! ## Row `P24` -/

theorem tpbp_tight_P24 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP24T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  have hZk : kbZ k = 2 * k := rfl
  unfold kP24T at h
  obtain ⟨hqlo, hqhi, hpar, hc, hhi, hsle, hccm⟩ := h
  have hq' : 2 * k + 2 ≤ kbq k d r w + 1 := by unfold kbZ at hqlo; omega
  have hqle4 : kbq k d r w + 1 + 1 ≤ 4 * k := by
    have h : kbq k d r w + 3 ≤ 4 * k := by unfold kbZ at hqhi; omega
    omega
  have hcc := kbcc_lt_d k d r w hd
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hvb : (kbq k d r w + 1) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) + (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d := by
    rw [← hform]; exact hfar.2
  have hU0le := tpbp_U0_le_a_add (k := k) (d := d) (r := r)
    (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
  have hE0 := tpbp_E0_le hk1 hr hmr hq' hU0le
  have hsd_lt : kbs k d r w * d + kbcc k d r w < (2 * k - 2) * d := by
    have h1 : kbu k d r w + 2 * d < kbZ k * d := hhi
    rw [kbu_eq_decomp, hZk] at h1
    have he : 2 * k * d = (2 * k - 2) * d + 2 * d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hC : (kbs k d r w * d + kbcc k d r w) + 2 * r + 1 ≤ (2 * k - 1) * d + r := by
    have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    omega
  have hsle' : kbs k d r w + kbZ k ≤ kbq k d r w := hsle
  have hfarW : w + kba k d r < kQb k d r → kwantT k d r (w + kba k d r) (-c) = 0 := by
    intro hlt
    obtain ⟨bq, bs, bcc, bu⟩ := tpbp_blocks_Bp (k := k) (d := d) (r := r) (w := w) hk1 hd
    apply tpbp_want_geZ (v := w + kba k d r) (by rw [bq]; omega)
    rw [bq, bs, bcc]
    rintro ⟨_, hle, _, _, _⟩
    omega
  by_cases hbig : kbq k d r w ≤ kbs k d r w + 2 * k
  · -- `s + Z ≥ q`: flag holds, `E = 0`, `wt = 1`, `want = 1`
    have hccr : kbcc k d r w + r < d := by
      rcases hccm with h | h
      · exact h
      · rw [hZk] at hsle' h; omega
    have hflag : kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      have hqle : kbq k d r w + 1 ≤ kbs k d r w + kbZ k + 1 := by rw [hZk]; omega
      exact tpbp_flag_true_ge hk1 hd hr hcc hu hC hqle (by omega)
    have hE : kyE k d r (w + kba k d r) = 0 := by
      rw [hform, tpbp_kyE_R_C0_flag1 hk1 hd hr hmr hu hvb hE0 hC hqle4 hflag]
      have heven : (kbq k d r w + 1) % 2 = 0 := k_succ_par_zero hpar
      rw [if_neg (by omega : ¬ (kbq k d r w + 1) % 2 = 1)]
    have hW1 : kwantT k d r w c = 1 := by
      apply tpbp_wantB_one_at (v := w) (hq := by unfold kbZ at hqlo; omega)
      refine ⟨by unfold kbZ at hqhi; omega, by rw [hZk]; omega, by
        unfold kbZ at hqhi; omega, hccr, Or.inr ⟨hpar, hc⟩⟩
    have hkwt : kwtY k d r c (w + kba k d r) = 1 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
    unfold kTightAt
    change kwtY k d r c (w + kba k d r) +
        kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
          (knext k d r KMove.Bp w) ≤ kwantT k d r w c
    rw [tpbp_stepVal_Bp hk1, hkwt, hW1]
    split_ifs with hlt
    · rw [hfarW hlt]; norm_num
    · norm_num
  · -- `s + Z < q`: flag fails, `E = 1`, `wt = 0`, `want = 0`
    have hflag : ¬ kMbU k d r (kbs k d r w * d + kbcc k d r w) <
        kMbQ k d r (kbq k d r w + 1) (kbs k d r w * d + kbcc k d r w) * d := by
      by_cases heq : kbs k d r w + 2 * k + 2 = kbq k d r w + 1
      · have hccr : kbcc k d r w + r < d := by
          rcases hccm with h | h
          · exact h
          · omega
        exact tpbp_flag_false_eq hk1 hd hr hcc hu hC heq (by omega) hccr
      · exact tpbp_flag_false_lt hk1 hd hr hcc hu hC (by omega) (by omega)
    have hE : kyE k d r (w + kba k d r) = 1 := by
      rw [hform, tpbp_kyE_R_C0_flag0 hk1 hd hr hmr hu hvb hE0 hC hflag]
      have heven : (kbq k d r w + 1) % 2 = 0 := k_succ_par_zero hpar
      rw [if_pos heven]
    have hW0 : kwantT k d r w c = 0 := by
      apply tpbp_want_geZ (v := w) (by unfold kbZ at hqlo; omega)
      rintro ⟨_, hle, _, _, _⟩; omega
    have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
      rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hE]; norm_num
    exact tpbp_finish_zero hk1 hd hwQ hkwt hW0 hfarW

/-! ## Row `P29` -/

/-- `R` criterion at the outermost quotient `q_v = 2Z = 4k`: value `1`. -/
theorem tpbp_kyE_R_q4k {k d r u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : (4 * k) * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      (4 * k) * ((2 * k - 1) * d + r) + u) :
    kyE k d r ((4 * k) * ((2 * k - 1) * d + r) + u) = 1 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := 4 * k) (u := u) hk hd hr hmr hu hvb hE
  have hC : kMbC k d r u ≤ 1 := by
    unfold kMbC; split_ifs <;> omega
  have hQ : kMbQ k d r (4 * k) u = 0 := by
    unfold kMbQ; omega
  have hflag : ¬ kMbU k d r u < kMbQ k d r (4 * k) u * d := by
    rw [hQ]; simp
  rw [hcrit, if_neg hflag, Nat.sub_zero, hQ]
  simp

theorem tpbp_tight_P29 {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {w : ℕ} (hwQ : w < kQb k d r) {c : ℤ} (h : kP29T k d r w c) :
    kTightAt k d r w c KMove.Bp := by
  have hk1 : 1 ≤ k := by omega
  unfold kP29T at h
  obtain ⟨hq, hc⟩ := h
  have hq' : kbq k d r w = 4 * k - 1 := by unfold kbZ at hq; omega
  have hu := tpbp_u_lt_a (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hform := tpbp_form_Bp_decomp k d r w
  have hfar := tpbp_far_hyps hk1 hd hwQ
  have hban : (kbq k d r w + 1) * ((2 * k - 1) * d + r) =
      (4 * k) * ((2 * k - 1) * d + r) := by
    rw [hq']; congr 1; omega
  have h1eq : w + kba k d r = (4 * k) * ((2 * k - 1) * d + r) +
      (kbs k d r w * d + kbcc k d r w) := by
    rw [hform, hban]
  have hvb : (4 * k) * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) +
      (2 * k * d + r) < 4 * k * (2 * k * d + r) - d := by
    rw [← h1eq]; exact hfar.2
  have hU0le := tpbp_U0_le_a_add (k := k) (d := d) (r := r)
    (u := kbs k d r w * d + kbcc k d r w) hk1 hr hmr
  have hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      (4 * k) * ((2 * k - 1) * d + r) + (kbs k d r w * d + kbcc k d r w) :=
    tpbp_E0_le hk1 hr hmr (by omega) hU0le
  have hEfar : kyE k d r (w + kba k d r) = 1 := by
    rw [h1eq]
    exact tpbp_kyE_R_q4k hk1 hd hr hmr hu hvb hE0
  -- far is always a tail exit `≥ Qb`
  have hwa : w + kba k d r = (4 * k) * kba k d r + kbu k d r w := by
    rw [tpbp_form_Bp, hq']
    exact congrArg (fun t => t * ((2 * k - 1) * d + r) + kbu k d r w)
      (show 4 * k - 1 + 1 = 4 * k by omega)
  have hgtQ : kQb k d r ≤ w + kba k d r := by
    have hQb : kQb k d r = (4 * k - 2) * kba k d r + (4 * k - 2) * d := by
      change (4 * k - 2) * kbb k d r = _
      rw [kbb_eq_kba_add hk1, Nat.mul_add]
    have h2k : 2 * kba k d r = (4 * k - 2) * d + 2 * r := by
      have ha : kba k d r = (2 * k - 1) * d + r := rfl
      rw [ha, show 4 * k - 2 = 2 * (2 * k - 1) by omega, Nat.mul_assoc]
      ring
    have hmul : (4 * k) * kba k d r = (4 * k - 2) * kba k d r + 2 * kba k d r := by
      exact congrArg (fun t => t * kba k d r) (show 4 * k = (4 * k - 2) + 2 by omega) |>.trans (Nat.add_mul _ _ _)
    rw [hwa, hQb]
    omega
  have hW0 : kwantT k d r w c = 0 := by
    apply tpbp_want_geZ (v := w) (by unfold kbZ at hq ⊢; omega)
    rintro ⟨h2, _⟩
    have hqZ : 4 * k + 2 ≤ 4 * k := by
      have := h2
      unfold kbZ at this hq
      omega
    omega
  have hkwt : kwtY k d r c (w + kba k d r) = 0 := by
    rw [tpbp_kwtY_at hk1 hd hwQ (Or.inr hc), hc, hEfar]; norm_num
  unfold kTightAt
  change kwtY k d r c (w + kba k d r) +
      kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Bp w) ≤ kwantT k d r w c
  rw [tpbp_stepVal_Bp hk1, hkwt, hW0]
  have hnotlt : ¬ w + kba k d r < kQb k d r := by omega
  rw [if_neg hnotlt]
  norm_num


/-! ## Target theorem -/

theorem kTight_PBp {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) :
    ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      ¬ kSRowT k d r w c → kPBpT k d r w c → kTightAt k d r w c KMove.Bp := by
  intro w hwQ c hc _ hp
  unfold kPBpT at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact tpbp_tight_P1 hk hd hr hmr hwQ h
  · exact tpbp_tight_P4 hk hd hr hmr hwQ h
  · exact tpbp_tight_P8 hk hd hr hmr hwQ h
  · exact tpbp_tight_P9 hk hd hr hmr hwQ h
  · exact tpbp_tight_P12 hk hd hr hmr hwQ h
  · exact tpbp_tight_P15 hk hd hr hmr hwQ h
  · exact tpbp_tight_P17 hk hd hr hmr hwQ h
  · exact tpbp_tight_P19 hk hd hr hmr hwQ h
  · exact tpbp_tight_P20 hk hd hr hmr hwQ h
  · exact tpbp_tight_P23 hk hd hr hmr hwQ h
  · exact tpbp_tight_P24 hk hd hr hmr hwQ h
  · exact tpbp_tight_P27 hk hd hr hmr hwQ h
  · exact tpbp_tight_P29 hk hd hr hmr hwQ h

end Leaper
