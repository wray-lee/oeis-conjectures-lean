import Proofs.Conj3UK_TightApLo

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness, default `Ap` branch,
# upper half `q = w / a >= Z = 2k` (`D2k`, `D2k1` and `R` regions).
-/

namespace Leaper

/-! ## Basic parameter facts -/

/-- `2r ≤ a` (admissible parameters). -/
theorem taphi_a_ge {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    2 * r ≤ kba k d r := by
  unfold kba
  have h1 : 1 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- `2d ≤ a` for `k ≥ 2`. -/
theorem taphi_a_ge_2d {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    2 * d ≤ kba k d r := by
  unfold kba
  have h1 : 2 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- `U0 = 2kd - r = a + d - 2r`. -/
theorem taphi_U0_eq_a {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r = kba k d r + d - 2 * r := by
  have h := k_U0_eq (k := k) (d := d) (r := r) hk hr hmr
  unfold kbm at h
  unfold kba
  omega

/-- `U0 ≤ a`. -/
theorem taphi_U0_le_a {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r ≤ kba k d r := by
  have h := k_U0_eq (k := k) (d := d) (r := r) hk hr hmr
  unfold kbm at h
  unfold kba
  omega

/-- `U0 ≤ u + d ↔ a ≤ u + 2r`. -/
theorem taphi_U0_le_ud {k d r u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r ≤ u + d ↔ kba k d r ≤ u + 2 * r := by
  have h := taphi_U0_eq_a (k := k) (d := d) (r := r) hk hr hmr
  omega

/-- `E0 ≤ (Z+2) a`. -/
theorem taphi_E0_le_Z2 {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ (kbZ k + 2) * kba k d r := by
  have hE := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
  have hU := taphi_U0_le_a (k := k) (d := d) (r := r) hk hr hmr
  have hZk : kbZ k = 2 * k := rfl
  have h2 : (2 * k + 2) * kba k d r = (2 * k + 1) * kba k d r + kba k d r := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [hE, hZk, h2]
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  rw [ha] at hU ⊢
  omega

/-- `Qb + 2r = 2 Z a`. -/
theorem taphi_Qb_add_2r {k d r : ℕ} (hk : 2 ≤ k) :
    kQb k d r + 2 * r = 2 * kbZ k * kba k d r := by
  have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  have hZ : kbZ k = 2 * k := rfl
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  set t := 2 * k - 1 with ht
  have h2k : 2 * k = t + 1 := by omega
  have h4 : 4 * k - 2 = 2 * t := by omega
  rw [hQ, hZ, ha, h4, h2k]
  ring

/-- `Z ≥ 4` for `k ≥ 2`. -/
theorem taphi_Z_ge {k : ℕ} (hk : 2 ≤ k) : 4 ≤ kbZ k := by unfold kbZ; omega

/-- `Qb = (2Z-1) a + (a - 2r)`. -/
theorem taphi_Qb_split {k d r : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    kQb k d r = (2 * kbZ k - 1) * kba k d r + (kba k d r - 2 * r) := by
  have hk1 : 1 ≤ k := by omega
  have h := taphi_Qb_add_2r (k := k) (d := d) (r := r) hk
  have ha2 := taphi_a_ge hk1 (by omega) hr
  have hZ : kbZ k = 2 * k := rfl
  have h1 : 2 * kbZ k = (2 * kbZ k - 1) + 1 := by omega
  have hm1 : (2 * kbZ k) * kba k d r = (2 * kbZ k - 1) * kba k d r + kba k d r := by
    conv_lhs => rw [h1]
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : (2 * kbZ k) * kba k d r = kba k d r * (2 * kbZ k) := Nat.mul_comm _ _
  have h3 : (2 * kbZ k - 1) * kba k d r = kba k d r * (2 * kbZ k - 1) := Nat.mul_comm _ _
  omega

/-- `q = w / a ≤ 2Z - 1` for `w < Qb`. -/
theorem taphi_q_le {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) : kbq k d r w ≤ 2 * kbZ k - 1 := by
  have ha0 : 0 < kba k d r := kba_pos hk hd
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk
  have hZk : kbZ k = 2 * k := rfl
  have hQb : kQb k d r = (2 * kbZ k - 2) * kbb k d r := by
    have hZ2 : 2 * kbZ k - 2 = 4 * k - 2 := by unfold kbZ; omega
    rw [hZ2]
    rfl
  have hQlt : kQb k d r < (2 * kbZ k) * kba k d r := by
    rw [hQb, hb, Nat.mul_add]
    have h1 : 2 * kbZ k = (2 * kbZ k - 2) + 2 := by omega
    have h2 : (2 * kbZ k) * kba k d r = (2 * kbZ k - 2) * kba k d r + 2 * kba k d r := by
      conv_lhs => rw [h1]
      rw [Nat.add_mul]
    rw [h2]
    have h3 : (2 * kbZ k - 2) * d < 2 * kba k d r := by
      have h5 : kba k d r = (kbZ k - 1) * d + r := rfl
      have h6 : 2 * ((kbZ k - 1) * d + r) = (2 * kbZ k - 2) * d + 2 * r := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
        rw [show 2 * (kbZ k - 1) = 2 * kbZ k - 2 by omega]
      rw [h5, h6]
      omega
    omega
  have hwlt : w < (2 * kbZ k) * kba k d r := by omega
  have hdiv : w / kba k d r < 2 * kbZ k := by
    rw [Nat.div_lt_iff_lt_mul ha0]
    exact hwlt
  unfold kbq
  omega

/-! ## Block facts for `q ≥ Z` -/

/-- `s ≤ Z - 1` always. -/
theorem taphi_s_lt_Z {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    kbs k d r w < kbZ k := by
  have hult : kbu k d r w < kba k d r := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk hd
  have hult2 : kba k d r < kbZ k * d := by
    have ha : kba k d r = (kbZ k - 1) * d + r := rfl
    have hZ1 : (kbZ k - 1) * d + d = kbZ k * d := by
      have h : kbZ k = (kbZ k - 1) + 1 := by unfold kbZ; omega
      conv_rhs => rw [h]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlt : kbu k d r w < kbZ k * d := lt_trans hult hult2
  have hlt' : kbu k d r w < d * kbZ k := by rw [Nat.mul_comm]; exact hlt
  have hdiv : kbu k d r w / d < kbZ k := Nat.div_lt_of_lt_mul hlt'
  unfold kbs
  exact hdiv

/-- `s = Z - 1` implies `a ≤ u + r`. -/
theorem taphi_s_Zm1_le {k d r w : ℕ} (hd : 0 < d) (hr : r < d)
    (hs : kbs k d r w = kbZ k - 1) :
    kba k d r ≤ kbu k d r w + r := by
  have hu := kbu_eq_decomp k d r w
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  rw [hu, hs]
  omega

/-- `u < a` and `s = Z - 1` imply `cc < r`. -/
theorem taphi_s_Zm1_cc {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hs : kbs k d r w = kbZ k - 1) :
    kbcc k d r w < r := by
  have hu : kbu k d r w < kba k d r := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk hd
  have hdec := kbu_eq_decomp k d r w
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  rw [hdec, hs] at hu
  omega

/-- Lower-side block facts in the upper half. -/
theorem taphi_blk {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hqZ : kbZ k ≤ kbq k d r w) :
    kbq k d r w ≤ 2 * kbZ k - 1 ∧ kbs k d r w ≤ kbZ k - 1 ∧ kbcc k d r w < d ∧
      kbu k d r w = kbs k d r w * d + kbcc k d r w ∧ kbu k d r w < kba k d r ∧
      (kbs k d r w = kbZ k - 1 → kba k d r ≤ kbu k d r w + r) ∧
      (kba k d r ≤ kbu k d r w + 2 * r → 2 * d ≤ kbu k d r w + 2 * r) := by
  have hk1 : 1 ≤ k := by omega
  have hqhi := taphi_q_le hk1 hd hr hmr hwQ
  have hsZ := taphi_s_lt_Z hk1 hd hr (w := w)
  have hbcc := kbcc_lt_d k d r w hd
  have hu := kbu_eq_decomp k d r w
  have hult := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have h1 := fun (hs : kbs k d r w = kbZ k - 1) => taphi_s_Zm1_le hd hr hs
  have h2 : kba k d r ≤ kbu k d r w + 2 * r → 2 * d ≤ kbu k d r w + 2 * r := by
    intro hh
    have ha2 := taphi_a_ge_2d hk hd hr
    omega
  exact ⟨hqhi, by omega, hbcc, hu, hult, h1, h2⟩

/-! ## Successor block coordinates for the `Ap` move (`w + b`) -/

/-- Non-wrap: `u + d < a`, successor blocks `(q+1, s+1, cc)`. -/
theorem taphi_ap_nonwrap {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hnd : kbu k d r w + d < kba k d r) :
    kbq k d r (w + kbb k d r) = kbq k d r w + 1 ∧
      kbs k d r (w + kbb k d r) = kbs k d r w + 1 ∧
      kbcc k d r (w + kbb k d r) = kbcc k d r w ∧
      kbu k d r (w + kbb k d r) = kbu k d r w + d := by
  have hk1 : 1 ≤ k := by omega
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hw := kblock_repr k d r w
  have hu := kbu_eq_decomp k d r w
  have hcc := kbcc_lt_d k d r w hd
  have hrepr' : w + kbb k d r =
      (kbq k d r w + 1) * kba k d r + ((kbs k d r w + 1) * d + kbcc k d r w) := by
    have e1 : (kbq k d r w + 1) * kba k d r = kbq k d r w * kba k d r + kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]
    have e2 : (kbs k d r w + 1) * d = kbs k d r w * d + d := by rw [Nat.add_mul, Nat.one_mul]
    rw [e1, e2]
    omega
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    have h1 : (kbs k d r w + 1) * d = kbs k d r w * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hrw : w + kbb k d r =
      (kbq k d r w + 1) * kba k d r + ((kbs k d r w + 1) * d + kbcc k d r w) := hrepr'
  rw [hrw]
  obtain ⟨a1, a2, a3, a4⟩ := kblocks_repr (k := k) (d := d) (r := r)
    (q' := kbq k d r w + 1) (s' := kbs k d r w + 1) (cc' := kbcc k d r w) hcc hsd
  refine ⟨a1, a2, a3, ?_⟩
  rw [a4]
  have h1 : (kbs k d r w + 1) * d = kbs k d r w * d + d := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Wrap with `s = Z - 2` and `r ≤ cc`: successor blocks `(q+2, 0, cc - r)`. -/
theorem taphi_ap_wrap2 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hs : kbs k d r w = kbZ k - 2) (hcc : r ≤ kbcc k d r w) :
    kbq k d r (w + kbb k d r) = kbq k d r w + 2 ∧
      kbs k d r (w + kbb k d r) = 0 ∧
      kbcc k d r (w + kbb k d r) = kbcc k d r w - r ∧
      kbu k d r (w + kbb k d r) = kbcc k d r w - r := by
  have hk1 : 1 ≤ k := by omega
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hw := kblock_repr k d r w
  have hu := kbu_eq_decomp k d r w
  have hccd := kbcc_lt_d k d r w hd
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  have hrepr' : w + kbb k d r =
      (kbq k d r w + 2) * kba k d r + (0 * d + (kbcc k d r w - r)) := by
    have e1 : (kbq k d r w + 2) * kba k d r =
        kbq k d r w * kba k d r + (kba k d r + kba k d r) := by
      rw [Nat.add_mul]; ring_nf
    rw [hb]
    conv_lhs => rw [hw]
    rw [e1, ha]
    have hmul : (kbZ k - 1) * d = (kbZ k - 2) * d + d := by
      rw [show kbZ k - 1 = (kbZ k - 2) + 1 by unfold kbZ; omega, Nat.add_mul, Nat.one_mul]
    rw [hmul, hs]
    omega
  have hcc' : kbcc k d r w - r < d := by omega
  have hsd : 0 * d + (kbcc k d r w - r) < kba k d r := by
    omega
  have hrw : w + kbb k d r =
      (kbq k d r w + 2) * kba k d r + (0 * d + (kbcc k d r w - r)) := hrepr'
  rw [hrw]
  obtain ⟨a1, a2, a3, a4⟩ := kblocks_repr (k := k) (d := d) (r := r) (q' := kbq k d r w + 2)
    (s' := 0) (cc' := kbcc k d r w - r) hcc' hsd
  refine ⟨a1, a2, a3, ?_⟩
  rw [a4]; simp

/-- Wrap with `s = Z - 1`, `cc < r`: successor blocks `(q+2, 0, m + cc)`. -/
theorem taphi_ap_wrap1 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hs : kbs k d r w = kbZ k - 1) (hcc : kbcc k d r w < r) :
    kbq k d r (w + kbb k d r) = kbq k d r w + 2 ∧
      kbs k d r (w + kbb k d r) = 0 ∧
      kbcc k d r (w + kbb k d r) = kbm d r + kbcc k d r w ∧
      kbu k d r (w + kbb k d r) = kbm d r + kbcc k d r w := by
  have hk1 : 1 ≤ k := by omega
  have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
  have hw := kblock_repr k d r w
  have hu := kbu_eq_decomp k d r w
  have hccd := kbcc_lt_d k d r w hd
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  have hrepr' : w + kbb k d r =
      (kbq k d r w + 2) * kba k d r + (0 * d + (kbm d r + kbcc k d r w)) := by
    have e1 : (kbq k d r w + 2) * kba k d r =
        kbq k d r w * kba k d r + (kba k d r + kba k d r) := by
      rw [Nat.add_mul]; ring_nf
    rw [hb]
    conv_lhs => rw [hw]
    rw [e1, ha]
    rw [hs]
    unfold kbm
    have hZ : kbZ k = 2 * k := rfl
    rw [hZ] at *
    omega
  have hcc' : kbm d r + kbcc k d r w < d := by unfold kbm; omega
  have hsd : 0 * d + (kbm d r + kbcc k d r w) < kba k d r := by
    have h1 : kbm d r + kbcc k d r w < d := by unfold kbm; omega
    have h2 : d ≤ kba k d r := kd_le_kba hk1
    omega
  have hrw : w + kbb k d r =
      (kbq k d r w + 2) * kba k d r + (0 * d + (kbm d r + kbcc k d r w)) := hrepr'
  rw [hrw]
  obtain ⟨a1, a2, a3, a4⟩ := kblocks_repr (k := k) (d := d) (r := r) (q' := kbq k d r w + 2)
    (s' := 0) (cc' := kbm d r + kbcc k d r w) hcc' hsd
  refine ⟨a1, a2, a3, ?_⟩
  rw [a4]; simp

/-- Wrap classification: `a ≤ u + d` forces `s = Z - 2` (with `r ≤ cc`) or `s = Z - 1`. -/
theorem taphi_wrap_cases {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hqZ : kbZ k ≤ kbq k d r w) (hwrap : kba k d r ≤ kbu k d r w + d) :
    (kbs k d r w = kbZ k - 2 ∧ r ≤ kbcc k d r w) ∨
      (kbs k d r w = kbZ k - 1 ∧ kbcc k d r w < r) := by
  have hk1 : 1 ≤ k := by omega
  have hsZ := taphi_s_lt_Z hk1 hd hr (w := w)
  have hu := kbu_eq_decomp k d r w
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  by_cases hs1 : kbs k d r w = kbZ k - 1
  · right
    exact ⟨hs1, taphi_s_Zm1_cc hk1 hd hr hs1⟩
  · left
    have hge : kbZ k - 2 ≤ kbs k d r w := by
      by_contra hlt
      have hlt' : kbs k d r w ≤ kbZ k - 3 := by omega
      have h2 : kbs k d r w * d ≤ (kbZ k - 3) * d := Nat.mul_le_mul_right d hlt'
      have hccd := kbcc_lt_d k d r w hd
      have h3 : (kbZ k - 3) * d + d = (kbZ k - 2) * d := by
        have h : kbZ k - 2 = (kbZ k - 3) + 1 := by omega
        rw [h, Nat.add_mul, Nat.one_mul]
      have h4 : (kbZ k - 2) * d + d = (kbZ k - 1) * d := by
        have h : kbZ k - 1 = (kbZ k - 2) + 1 := by omega
        rw [h, Nat.add_mul, Nat.one_mul]
      omega
    have hse : kbs k d r w = kbZ k - 2 := by omega
    refine ⟨hse, ?_⟩
    rw [hse] at hu
    rw [hu] at hwrap
    rw [ha] at hwrap
    have hmb : (kbZ k - 1) * d = (kbZ k - 2) * d + d := by
      rw [show kbZ k - 1 = (kbZ k - 2) + 1 by unfold kbZ; omega, Nat.add_mul, Nat.one_mul]
    omega

/-! ## `want`, `kwt` and `stepVal` combinators for the `Ap` move -/

/-- `kwantT` is nonnegative. -/
theorem taphi_want_nonneg (k d r w : ℕ) (c : ℤ) : 0 ≤ kwantT k d r w c := by
  unfold kwantT
  split_ifs <;> norm_num

/-- `kwantT = 0` in the upper half when the `B`-cell condition fails. -/
theorem taphi_want_zero_not {k d r w : ℕ} {c : ℤ}
    (hqZ : kbZ k ≤ kbq k d r w)
    (hnot : ¬ (kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w ≤ kbs k d r w + kbZ k ∧
      kbs k d r w + 2 ≤ kbZ k ∧ kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1)))) :
    kwantT k d r w c = 0 := by
  unfold kwantT
  have hA : ¬ (1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w)) := by
    intro h; omega
  rw [if_neg hA, if_neg (fun h => hnot ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]

/-- `kwantT = 1` in the upper half when the `B`-cell condition holds. -/
theorem taphi_want_one {k d r w : ℕ} {c : ℤ}
    (hqZ : kbZ k ≤ kbq k d r w)
    (h : kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w ≤ kbs k d r w + kbZ k ∧
      kbs k d r w + 2 ≤ kbZ k ∧ kbcc k d r w + r < d ∧
      ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1))) :
    kwantT k d r w c = 1 := by
  unfold kwantT
  have hA : ¬ (1 ≤ kbq k d r w ∧ kbq k d r w + 1 ≤ kbZ k ∧ kbs k d r w < kbq k d r w ∧
      kbcc k d r w + r < d ∧ c = keps (kbq k d r w)) := by
    intro hA; omega
  rw [if_neg hA, if_pos ⟨hqZ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩]

/-- `n - a = Qb + b`. -/
theorem taphi_n_sub_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) = kQb k d r + kbb k d r := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb : kbb k d r = 2 * k * d + r := rfl
  rw [hb]
  omega

/-- Weight of the `Ap` move at `w < Qb`: no tail truncation fires. -/
theorem taphi_ap_kwt {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) (c : ℤ) :
    kwt k d r c KMove.Ap w =
      if c = 1 then 1 - (kxE k d r (w + kbb k d r) : ℤ) else (kxE k d r (w + kbb k d r) : ℤ) := by
  have hna := taphi_n_sub_a (k := k) (d := d) (r := r) hk hd
  have hb0 : 0 < kbb k d r := kbb_pos hk hd
  have htr : ¬ (4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤
      w + (2 * k * d + r)) := by
    have h1 : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) = kQb k d r + kbb k d r := hna
    have h2 : kbb k d r = 2 * k * d + r := rfl
    omega
  show kwtX k d r c (w + (2 * k * d + r)) = _
  unfold kwtX
  rw [if_neg htr]
  rfl

/-- `kstepVal` of the `Ap` successor. -/
theorem taphi_kstep (k d r w : ℕ) (c : ℤ) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
      (knext k d r KMove.Ap w) =
      if w + kbb k d r < kQb k d r then kwantT k d r (w + kbb k d r) (-c) else 0 := by
  rw [kstepVal_knext_Ap]
  rfl

/-- Far `want = 0` gives vanishing step value. -/
theorem taphi_kstep_zero {k d r w : ℕ} {cf : ℤ}
    (h : kwantT k d r (w + kbb k d r) cf = 0) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u cf else 0)
      (knext k d r KMove.Ap w) = 0 := by
  rw [kstepVal_knext_Ap]
  show (if w + kbb k d r < kQb k d r then kwantT k d r (w + kbb k d r) cf else 0) = 0
  by_cases hlt : w + kbb k d r < kQb k d r
  · rw [if_pos hlt, h]
  · rw [if_neg hlt]

/-- Block-coordinate proof of far `want = 0`. -/
theorem taphi_want_zero_blocks {k d r v : ℕ} {cf : ℤ} {qf sf ccf : ℕ}
    (eqq : kbq k d r v = qf) (eqs : kbs k d r v = sf) (eqc : kbcc k d r v = ccf)
    (hqZ : kbZ k ≤ qf)
    (hnot : ¬ (qf + 2 ≤ 2 * kbZ k ∧ qf ≤ sf + kbZ k ∧ sf + 2 ≤ kbZ k ∧ ccf + r < d ∧
      ((qf % 2 = 0 ∧ cf = 1) ∨ (qf % 2 = 1 ∧ cf = -1)))) :
    kwantT k d r v cf = 0 := by
  unfold kwantT
  rw [if_neg (by intro h; rw [eqq] at h; omega),
    if_neg (by
      intro h
      rw [eqq, eqs, eqc] at h
      exact hnot ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]

/-- Tightness combinator: `c = 1`, `kxE = 0`, `want(w,1) = 1`. -/
theorem taphi_tight_c1_w1 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 0) (hW : kwantT k d r w 1 = 1)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-1) else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w 1 KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ 1, if_pos rfl, hE, hF]
  norm_num [hW]

/-- Tightness combinator: `c = 1`, `kxE = 1`. -/
theorem taphi_tight_c1_w0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 1)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-1) else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w 1 KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ 1, if_pos rfl, hE, hF]
  have := taphi_want_nonneg k d r w 1
  norm_num
  exact this

/-- Tightness combinator: `c = -1`, `kxE = 0`. -/
theorem taphi_tight_cn_w0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 0)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u 1 else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w (-1) KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ (-1), if_neg (by norm_num), hE]
  simp only [neg_neg]
  rw [hF]
  have := taphi_want_nonneg k d r w (-1)
  norm_num
  exact this

/-- Tightness combinator: `c = -1`, `kxE = 1`, `want(w,-1) = 1`. -/
theorem taphi_tight_cn_w1 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 1) (hW : kwantT k d r w (-1) = 1)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u 1 else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w (-1) KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ (-1), if_neg (by norm_num), hE]
  simp only [neg_neg]
  rw [hF]
  norm_num [hW]

/-- `u + 2r < a` forces `u + d < a`. -/
theorem taphi_nonwrap_of_u2r {k d r u : ℕ} (hmr : d < 2 * r) (h : u + 2 * r < kba k d r) :
    u + d < kba k d r := by omega

/-- Block form of a value from its block coordinates. -/
theorem taphi_form {k d r v qf sf ccf : ℕ}
    (eqq : kbq k d r v = qf) (eqs : kbs k d r v = sf) (eqc : kbcc k d r v = ccf) :
    v = qf * kba k d r + (sf * d + ccf) := by
  have h := kblock_repr k d r v
  rw [eqq, eqs, eqc] at h
  exact h

/-- The far remainder `sf*d + ccf` is `< a`. -/
theorem taphi_ublocks_lt {k d r v qf sf ccf : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (eqq : kbq k d r v = qf) (eqs : kbs k d r v = sf) (eqc : kbcc k d r v = ccf) :
    sf * d + ccf < kba k d r := by
  have hu := kbu_eq_decomp k d r v
  have hult := kbu_lt_kba (k := k) (d := d) (r := r) (w := v) hk hd
  rw [eqs, eqc] at hu
  omega

/-! ## Linear forms of the thresholds and `PBp` helpers -/

theorem taphi_Zd {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    kbZ k * d = kba k d r + d - r := by
  have h := kbZ_mul_d_eq (k := k) (d := d) (r := r) hk hd hr
  unfold kbm at h
  omega

theorem taphi_Zm2d {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    (kbZ k - 2) * d = kba k d r - d - r := by
  have h := taphi_Zd (k := k) (d := d) (r := r) (by omega) hd hr
  have hmul : (kbZ k - 2) * d + 2 * d = kbZ k * d := by
    have h1 : kbZ k = (kbZ k - 2) + 2 := by unfold kbZ; omega
    conv_rhs => rw [h1]
    rw [Nat.add_mul]
  have ha : kba k d r = (kbZ k - 1) * d + r := rfl
  have h2 : (kbZ k - 1) * d ≥ d := by
    have hZ1 : 1 ≤ kbZ k - 1 := by unfold kbZ; omega
    have := Nat.mul_le_mul_right d hZ1
    simpa using this
  omega

theorem taphi_U0_sub {k d r : ℕ} : 2 * k * d - r = kbZ k * d - r := rfl

theorem taphi_PBpT_of_P1 {k d r w : ℕ} {c : ℤ} (h : kP1T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P4 {k d r w : ℕ} {c : ℤ} (h : kP4T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P8 {k d r w : ℕ} {c : ℤ} (h : kP8T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P9 {k d r w : ℕ} {c : ℤ} (h : kP9T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P12 {k d r w : ℕ} {c : ℤ} (h : kP12T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P15 {k d r w : ℕ} {c : ℤ} (h : kP15T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P17 {k d r w : ℕ} {c : ℤ} (h : kP17T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P19 {k d r w : ℕ} {c : ℤ} (h : kP19T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P20 {k d r w : ℕ} {c : ℤ} (h : kP20T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P23 {k d r w : ℕ} {c : ℤ} (h : kP23T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P24 {k d r w : ℕ} {c : ℤ} (h : kP24T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P27 {k d r w : ℕ} {c : ℤ} (h : kP27T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]
theorem taphi_PBpT_of_P29 {k d r w : ℕ} {c : ℤ} (h : kP29T k d r w c) : kPBpT k d r w c := by
  unfold kPBpT; simp [h]

/-! ## Coverage conditions of the nine `Ap` rows in the upper half -/

/-- Row `P13` condition. -/
def taphi_C13 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k ∧ c = 1 ∧ (kbZ k - 2) * d ≤ kbu k d r w

/-- Row `P14` condition. -/
def taphi_C14 (k d r w : ℕ) (_c : ℤ) : Prop :=
  kbq k d r w = kbZ k ∧ kbu k d r w + 2 * r < kba k d r

/-- Row `P16` condition. -/
def taphi_C16 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k + 1 ∧ kbu k d r w + r < kbZ k * d ∧ c = 1 ∧
    kbu k d r w + 2 * r < kba k d r

/-- Row `P18` condition. -/
def taphi_C18 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w = kbZ k + 1 ∧ kbu k d r w + r < kbZ k * d ∧ c = -1 ∧
    (kbZ k - 2) * d ≤ kbu k d r w

/-- Row `P21` condition. -/
def taphi_C21 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 2 ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w % 2 = 0 ∧
    c = 1 ∧ kbZ k * d ≤ kbu k d r w + 2 * d

/-- Row `P22` condition. -/
def taphi_C22 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 2 ≤ kbq k d r w ∧ kbq k d r w + 2 ≤ 2 * kbZ k ∧ kbq k d r w % 2 = 0 ∧
    c = -1 ∧ kbu k d r w + 2 * r < kba k d r

/-- Row `P25` condition. -/
def taphi_C25 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 1 ≤ kbq k d r w ∧ kbq k d r w + 3 ≤ 2 * kbZ k ∧ kbq k d r w % 2 = 1 ∧
    c = -1 ∧ (kbZ k - 2) * d ≤ kbu k d r w ∧
    (kbZ k + 2 ≤ kbq k d r w ∨ kbZ k * d ≤ kbu k d r w + r)

/-- Row `P26` condition. -/
def taphi_C26 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbZ k + 3 ≤ kbq k d r w ∧ kbq k d r w + 3 ≤ 2 * kbZ k ∧ kbq k d r w % 2 = 1 ∧
    c = 1 ∧ kbu k d r w + 2 * r < kba k d r

/-- Row `P28` condition. -/
def taphi_C28 (k d r w : ℕ) (c : ℤ) : Prop :=
  kbq k d r w + 1 = 2 * kbZ k ∧ c = 1


/-- `U0 ≤ u ↔ Zd ≤ u + r`. -/
theorem taphi_U0_iff {k d r u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r ≤ u ↔ kbZ k * d ≤ u + r := by
  have h := k_U0_eq (k := k) (d := d) (r := r) hk hr hmr
  have hZ : kbZ k * d = 2 * k * d := rfl
  rw [hZ]
  have h1 : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  unfold kbm at h
  omega

theorem taphi_cov_qmax {k d r w : ℕ} {c : ℤ}
    (hq1 : kbq k d r w + 1 = 2 * kbZ k) (hc : c = 1 ∨ c = -1)
    (hBp : ¬ kPBpT k d r w c) :
    taphi_C28 k d r w c := by
  unfold taphi_C28
  simp only [kbZ, kba, kbm] at *
  refine ⟨hq1, ?_⟩
  rcases hc with rfl | rfl
  · rfl
  · exfalso
    apply hBp
    exact taphi_PBpT_of_P29 (by unfold kP29T; exact ⟨hq1, rfl⟩)

/-- `(Z-2)d + 2d = Zd`. -/
theorem taphi_Zm2d_add {k d : ℕ} (hk : 1 ≤ k) : (kbZ k - 2) * d + 2 * d = kbZ k * d := by
  have h : kbZ k = (kbZ k - 2) + 2 := by unfold kbZ; omega
  conv_rhs => rw [h]
  rw [Nat.add_mul]

/-- Odd `q` near `2M` is at most `2M - 3`. -/
theorem taphi_odd_le {q M : ℕ} (hpar : q % 2 = 1) (h : q + 2 ≤ 2 * M) : q + 3 ≤ 2 * M := by
  have hq : q = 2 * (q / 2) + 1 := by omega
  omega

theorem taphi_cov_qZ_c1 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hq : kbq k d r w = kbZ k) (hc : c = 1)
    (hS : ¬ kSRowT k d r w c) (hBp : ¬ kPBpT k d r w c) :
    taphi_C13 k d r w c := by
  have hk1 : 1 ≤ k := by omega
  have hZ2d := taphi_Zm2d hk hd hr
  have hZd := taphi_Zd hk1 hd hr
  have hZ2 := taphi_Zm2d_add (k := k) (d := d) hk1
  unfold taphi_C13
  simp only [kbZ, kba, kbm] at *
  refine ⟨hq, hc, ?_⟩
  by_contra hlt
  push_neg at hlt
  by_cases hm : kbu k d r w + r < d
  · exact hBp (taphi_PBpT_of_P12 (by unfold kP12T; exact ⟨hq, hc, hm⟩))
  · apply hS
    exact kSRowT_of_S7 (by unfold kS7T; simp only [kbZ, kba, kbm] at *; refine ⟨hq, hc, by omega, ?_⟩; omega)

theorem taphi_cov_qZ_cn {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hq : kbq k d r w = kbZ k) (hc : c = -1)
    (hBp : ¬ kPBpT k d r w c) :
    taphi_C14 k d r w c := by
  unfold taphi_C14
  simp only [kbZ, kba, kbm] at *
  refine ⟨hq, ?_⟩
  by_contra hge
  push_neg at hge
  exact hBp (taphi_PBpT_of_P15 (by unfold kP15T; exact ⟨hq, hc, hge⟩))

/-- `(Z-2)d ≤ u` is the same as `u + 2d ≥ Zd`. -/
theorem taphi_Zm2d_le_iff {k d u : ℕ} (hk : 1 ≤ k) :
    (kbZ k - 2) * d ≤ u ↔ kbZ k * d ≤ u + 2 * d := by
  have h := taphi_Zm2d_add (k := k) (d := d) hk
  omega

theorem taphi_cov_qZp1_c1 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hq : kbq k d r w = kbZ k + 1) (hc : c = 1)
    (hBp : ¬ kPBpT k d r w c) :
    taphi_C16 k d r w c := by
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  unfold taphi_C16
  simp only [kbZ, kba, kbm] at *
  refine ⟨hq, ?_, hc, ?_⟩
  · by_contra hge
    push_neg at hge
    exact hBp (taphi_PBpT_of_P27 (by
      unfold kP27T
      simp only [kbZ, kba, kbm] at *
      refine ⟨by omega, by omega, by omega, hc, by omega, Or.inr hge⟩))
  · by_contra hge
    push_neg at hge
    by_cases hU : kbZ k * d ≤ kbu k d r w + r
    · exact hBp (taphi_PBpT_of_P27 (by
        unfold kP27T
        simp only [kbZ, kba, kbm] at *
        refine ⟨by omega, by omega, by omega, hc, by omega, Or.inr hU⟩))
    · have hltU : kbu k d r w + r < kbZ k * d := by omega
      exact hBp (taphi_PBpT_of_P17 (by
        unfold kP17T
        simp only [kbZ, kba, kbm] at *
        exact ⟨hq, hltU, hc, hge⟩))

theorem taphi_cov_qZp1_cn {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hq : kbq k d r w = kbZ k + 1) (hc : c = -1)
    (hS : ¬ kSRowT k d r w c) (hBp : ¬ kPBpT k d r w c) :
    taphi_C18 k d r w c ∨ taphi_C25 k d r w c := by
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  have hZ4 : 4 ≤ 2 * k := by omega
  have hA : (2 * k - 1) * d = (2 * k - 2) * d + d := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hZ2 := taphi_Zm2d_add (k := k) (d := d) (by omega)
  by_cases hU : kbZ k * d ≤ kbu k d r w + r
  · right
    unfold taphi_C25
    simp only [kbZ, kba, kbm] at *
    refine ⟨by omega, by omega, by omega, hc, ?_, Or.inr hU⟩
    omega
  · have hltU : kbu k d r w + r < kbZ k * d := by omega
    left
    unfold taphi_C18
    simp only [kbZ, kba, kbm] at *
    have hlo : (kbZ k - 2) * d ≤ kbu k d r w := by
      by_contra hlt
      push_neg at hlt
      have hZ2' : (kbZ k - 2) * d + 2 * d = kbZ k * d := taphi_Zm2d_add (by omega : 1 ≤ k)
      have h1 : kbu k d r w + 2 * d < kbZ k * d := by omega
      by_cases hcase : kbs k d r w ≤ 1 ∧ kbcc k d r w + r < d
      · exact hBp (taphi_PBpT_of_P19 (by
          unfold kP19T
          simp only [kbZ, kba, kbm] at *
          exact ⟨hq, hltU, hc, h1, hcase.2, hcase.1⟩))
      · apply hS
        exact kSRowT_of_S8 (by
          unfold kS8T
          simp only [kbZ, kba, kbm] at *
          refine ⟨by omega, by omega, ?_, h1, ?_⟩
          · rw [hc]; rw [if_neg (by omega : ¬ kbq k d r w % 2 = 0)]
          · by_cases hcc : kbcc k d r w + r < d
            · have hs : ¬ kbs k d r w ≤ 1 := fun h => hcase ⟨h, hcc⟩
              right
              omega
            · left
              exact ⟨by omega, by omega⟩)
    exact ⟨hq, hltU, hc, hlo⟩

theorem taphi_cov_ge2_c1_even {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hqge : kbZ k + 2 ≤ kbq k d r w) (hqhi : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 0) (hc : c = 1)
    (hS : ¬ kSRowT k d r w c) (hBp : ¬ kPBpT k d r w c) :
    taphi_C21 k d r w c := by
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  have hZ4 : 4 ≤ 2 * k := by omega
  unfold taphi_C21
  simp only [kbZ, kba, kbm] at *
  have hlo : kbZ k * d ≤ kbu k d r w + 2 * d := by
    by_contra hlt
    push_neg at hlt
    have h1 : kbu k d r w + 2 * d < kbZ k * d := by omega
    by_cases hsz : kbs k d r w + kbZ k ≤ kbq k d r w
    · by_cases hcc : kbcc k d r w + r < d
      · exact hBp (taphi_PBpT_of_P20 (by
          unfold kP20T
          simp only [kbZ, kba, kbm] at *
          exact ⟨hqge, hqhi, hpar, hc, h1, hsz, Or.inl hcc⟩))
      · by_cases hs2 : kbs k d r w + kbZ k + 2 ≤ kbq k d r w
        · exact hBp (taphi_PBpT_of_P20 (by
            unfold kP20T
            simp only [kbZ, kba, kbm] at *
            exact ⟨hqge, hqhi, hpar, hc, h1, hsz, Or.inr hs2⟩))
        · apply hS
          exact kSRowT_of_S8 (by
            unfold kS8T
            simp only [kbZ, kba, kbm] at *
            refine ⟨by omega, by omega, ?_, h1, Or.inl ⟨by omega, by omega⟩⟩
            rw [hc, if_pos hpar])
    · apply hS
      exact kSRowT_of_S8 (by
        unfold kS8T
        simp only [kbZ, kba, kbm] at *
        refine ⟨by omega, by omega, ?_, h1, Or.inr (by omega)⟩
        rw [hc, if_pos hpar])
  exact ⟨hqge, hqhi, hpar, hc, hlo⟩

theorem taphi_cov_ge2_c1_odd {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hqge : kbZ k + 2 ≤ kbq k d r w) (hqhi : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 1) (hc : c = 1)
    (hBp : ¬ kPBpT k d r w c) :
    taphi_C26 k d r w c := by
  have hZk : kbZ k = 2 * k := rfl
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  have hZ4 : 4 ≤ 2 * k := by omega
  unfold taphi_C26
  simp only [kbZ, kba, kbm] at *
  refine ⟨by omega, by omega, hpar, hc, ?_⟩
  by_contra hge
  push_neg at hge
  exact hBp (taphi_PBpT_of_P27 (by
    unfold kP27T
    simp only [kbZ, kba, kbm] at *
    refine ⟨by omega, by omega, hpar, hc, hge, Or.inl (by omega)⟩))

theorem taphi_cov_ge2_cn_even {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hqge : kbZ k + 2 ≤ kbq k d r w) (hqhi : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 0) (hc : c = -1)
    (hBp : ¬ kPBpT k d r w c) :
    taphi_C22 k d r w c := by
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  unfold taphi_C22
  simp only [kbZ, kba, kbm] at *
  refine ⟨hqge, hqhi, hpar, hc, ?_⟩
  by_contra hge
  push_neg at hge
  exact hBp (taphi_PBpT_of_P23 (by unfold kP23T; exact ⟨hqge, hqhi, hpar, hc, hge⟩))

theorem taphi_cov_ge2_cn_odd {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {c : ℤ} (hqge : kbZ k + 2 ≤ kbq k d r w) (hqhi : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 1) (hc : c = -1)
    (hS : ¬ kSRowT k d r w c) (hBp : ¬ kPBpT k d r w c) :
    taphi_C25 k d r w c := by
  have hZk : kbZ k = 2 * k := rfl
  have hkd : 2 * k * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  have h4k : (4 * k) % 2 = 0 := by omega
  have hqbd : kbq k d r w + 3 ≤ 4 * k := by
    have h2 := taphi_odd_le (q := kbq k d r w) (M := 2 * k) hpar (by omega)
    omega
  have hZ4 : 4 ≤ 2 * k := by omega
  have hA : (2 * k - 1) * d = (2 * k - 2) * d + d := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hZ2 := taphi_Zm2d_add (k := k) (d := d) (by omega)
  unfold taphi_C25
  simp only [kbZ, kba, kbm] at *
  have hlo : (kbZ k - 2) * d ≤ kbu k d r w := by
    by_contra hlt
    push_neg at hlt
    have hZ2' : (kbZ k - 2) * d + 2 * d = kbZ k * d := taphi_Zm2d_add (by omega : 1 ≤ k)
    have h1 : kbu k d r w + 2 * d < kbZ k * d := by omega
    by_cases hsz : kbs k d r w + kbZ k ≤ kbq k d r w
    · by_cases hcc : kbcc k d r w + r < d
      · exact hBp (taphi_PBpT_of_P24 (by
          unfold kP24T
          simp only [kbZ, kba, kbm] at *
          refine ⟨by omega, by omega, hpar, hc, h1, hsz, Or.inl hcc⟩))
      · by_cases hs2 : kbs k d r w + kbZ k + 2 ≤ kbq k d r w
        · exact hBp (taphi_PBpT_of_P24 (by
            unfold kP24T
            simp only [kbZ, kba, kbm] at *
            refine ⟨by omega, by omega, hpar, hc, h1, hsz, Or.inr hs2⟩))
        · apply hS
          exact kSRowT_of_S8 (by
            unfold kS8T
            simp only [kbZ, kba, kbm] at *
            refine ⟨by omega, by omega, ?_, h1, Or.inl ⟨by omega, by omega⟩⟩
            rw [hc, if_neg (by omega : ¬ kbq k d r w % 2 = 0)])
    · apply hS
      exact kSRowT_of_S8 (by
        unfold kS8T
        simp only [kbZ, kba, kbm] at *
        refine ⟨by omega, by omega, ?_, h1, Or.inr (by omega)⟩
        rw [hc, if_neg (by omega : ¬ kbq k d r w % 2 = 0)])
  exact ⟨by omega, by omega, hpar, hc, hlo, Or.inl (by omega)⟩

/-- Boundary split of the `Ap` coverage for `q ≥ Z`. -/
theorem taphi_cov_split {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hS : ¬ kSRowT k d r w c) (hBp : ¬ kPBpT k d r w c)
    (hqZ : kbZ k ≤ kbq k d r w) :
    (kbq k d r w + 1 = 2 * kbZ k ∧ c = 1) ∨
      (taphi_C13 k d r w c ∨ taphi_C14 k d r w c ∨ taphi_C16 k d r w c ∨
       taphi_C18 k d r w c ∨ taphi_C21 k d r w c ∨ taphi_C22 k d r w c ∨
       taphi_C25 k d r w c ∨ taphi_C26 k d r w c) := by
  have hk1 : 1 ≤ k := by omega
  have hqhi := taphi_q_le hk1 hd hr hmr hwQ
  have hZ4 := taphi_Z_ge hk
  by_cases hq1 : kbq k d r w + 1 = 2 * kbZ k
  · left
    exact ⟨hq1, (taphi_cov_qmax hq1 hc hBp).2⟩
  · right
    have hqmid : kbq k d r w + 2 ≤ 2 * kbZ k := by omega
    by_cases hqZ' : kbq k d r w = kbZ k
    · rcases hc with rfl | rfl
      · exact Or.inl (taphi_cov_qZ_c1 hk hd hr hmr hqZ' rfl hS hBp)
      · exact Or.inr (Or.inl (taphi_cov_qZ_cn hk hd hr hmr hqZ' rfl hBp))
    · by_cases hqZ1 : kbq k d r w = kbZ k + 1
      · rcases hc with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (taphi_cov_qZp1_c1 hk hd hr hmr hqZ1 rfl hBp)))
        · rcases taphi_cov_qZp1_cn hk hd hr hmr hqZ1 rfl hS hBp with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · have hqge : kbZ k + 2 ≤ kbq k d r w := by omega
        rcases hc with rfl | rfl
        · by_cases hpar : kbq k d r w % 2 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (taphi_cov_ge2_c1_even hk hd hr hmr hqge hqmid hpar rfl hS hBp)))))
          · have hpar1 : kbq k d r w % 2 = 1 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (taphi_cov_ge2_c1_odd hk hd hr hmr hqge hqmid hpar1 rfl hBp)))))))
        · by_cases hpar : kbq k d r w % 2 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (taphi_cov_ge2_cn_even hk hd hr hmr hqge hqmid hpar rfl hBp))))))
          · have hpar1 : kbq k d r w % 2 = 1 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (taphi_cov_ge2_cn_odd hk hd hr hmr hqge hqmid hpar1 rfl hS hBp)))))))

/-! ## Criteria wrappers for the D2k, D2k1 and R regions -/


/-! ## `kxE` criteria in the shapes needed for the `Ap` weight -/

/-- `kxE` at `q = Z+1`, `u < U0`: value `0`. -/
theorem taphi_xE_D2k1 {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < 2 * k * d - r) :
    kxE k d r ((kbZ k + 1) * kba k d r + (s * d + c)) = 0 := by
  have hZ : kbZ k + 1 = 2 * k + 1 := rfl
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  rw [hZ, ha]
  exact kxE_crit_D2k1 hk hd hr hmr hc hu

/-- `kxE` on the `R` region in `(q + C)` parity form. -/
theorem taphi_xE_R {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < kba k d r)
    (hv : q * kba k d r + u < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * kba k d r + u) :
    kxE k d r (q * kba k d r + u) =
      if (q + (if 2 * k * d - r ≤ u then 1 else 0)) % 2 = 0 then 1 else 0 := by
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  rw [ha] at hu hv hE ⊢
  exact kxE_crit_R hk hd hr hmr hu hv hE

/-- The `E0 ≤ v` side condition for `q ≥ Z+2`. -/
theorem taphi_E0_le_v {k d r q u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < kba k d r) (hq : kbZ k + 2 ≤ q) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ q * kba k d r + u := by
  have hE := taphi_E0_le_Z2 (k := k) (d := d) (r := r) hk (by omega) hr hmr
  have h1 : (kbZ k + 2) * kba k d r ≤ q * kba k d r := Nat.mul_le_mul_right _ (by omega)
  have hb0 : 0 < kba k d r := kba_pos hk (by omega)
  have h2 := kba_pos (k := k) (d := d) (r := r) hk (by omega)
  have : q * kba k d r + u ≥ (kbZ k + 2) * kba k d r := by omega
  omega

/-- The `E0 ≤ v` side condition for `q = Z+1`, `U0 ≤ u`. -/
theorem taphi_E0_le_v_Zp1 {k d r u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < kba k d r) (hU : 2 * k * d - r ≤ u) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ (kbZ k + 1) * kba k d r + u := by
  have hE := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
  have hZ : kbZ k + 1 = 2 * k + 1 := rfl
  rw [hE, hZ]
  have h1 : (2 * k + 1) * kba k d r = (2 * k + 1) * ((2 * k - 1) * d + r) := rfl
  omega

/-- The `v < n` side condition (uses `q ≤ 2Z-1`). -/
theorem taphi_v_lt_n {k d r q u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hu : u < kba k d r) (hq : q ≤ 2 * kbZ k - 1) :
    q * kba k d r + u < 4 * k * (2 * k * d + r) - d := by
  have hk1 : 1 ≤ k := by omega
  have hZ4 := taphi_Z_ge hk
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk1 hd
  have hb : kbb k d r = 2 * k * d + r := rfl
  have hQ := taphi_Qb_add_2r (k := k) (d := d) (r := r) hk
  have ha2 := taphi_a_ge hk1 hd hr
  have h1 : q * kba k d r ≤ (2 * kbZ k - 1) * kba k d r := Nat.mul_le_mul_right _ hq
  have hmul : (2 * kbZ k - 1) * kba k d r + kba k d r = (2 * kbZ k) * kba k d r := by
    have hZ : 2 * kbZ k = (2 * kbZ k - 1) + 1 := by omega
    conv_rhs => rw [hZ]
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : q * kba k d r + u < kQb k d r + 2 * r := by
    have hle : q * kba k d r + u < (2 * kbZ k) * kba k d r := by
      have hlt2 : (2 * kbZ k - 1) * kba k d r + u < (2 * kbZ k - 1) * kba k d r + kba k d r := by omega
      rw [hmul] at hlt2
      have hle' : q * kba k d r + u ≤ (2 * kbZ k - 1) * kba k d r + u := by omega
      omega
    omega
  have hb0 : 0 < kbb k d r := kbb_pos hk1 hd
  rw [hn]
  omega

/-- `E0 ≤ 4k·a`. -/
theorem taphi_E0_le_4k {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ 4 * k * kba k d r := by
  have hk1 : 1 ≤ k := by omega
  have hE := k_E0_eq_U0 (k := k) (d := d) (r := r) hk1 hr hmr
  have h4 : 4 * k = (2 * k + 1) + (2 * k - 1) := by omega
  have hmul : 4 * k * kba k d r = (2 * k + 1) * kba k d r + (2 * k - 1) * kba k d r := by
    conv_lhs => rw [h4]
    rw [Nat.add_mul]
  have h1 : kba k d r = (2 * k - 1) * d + r := rfl
  have h2 : (2 * k - 1) * kba k d r ≥ kba k d r := by
    have h : 1 * kba k d r ≤ (2 * k - 1) * kba k d r := Nat.mul_le_mul_right _ (by omega)
    simpa using h
  have hU := taphi_U0_le_a hk1 hr hmr
  rw [hE, hmul]
  have h3 : (2 * k + 1) * kba k d r = (2 * k + 1) * ((2 * k - 1) * d + r) := by rw [h1]
  rw [h3]
  omega

/-- If `v = 4k·a + u_v` with `u_v < a`, then `v` lies in `n`. -/
theorem taphi_v4k_lt_n {k d r u : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < kba k d r) :
    4 * k * kba k d r + u < 4 * k * (2 * k * d + r) - d := by
  have hn' := k_n_eq_4k1a (k := k) (d := d) (r := r) hk hr hmr
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  have h1 : (4 * k + 1) * kba k d r =
      4 * k * kba k d r + kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : 4 * k * (2 * k * d + r) - d = (4 * k + 1) * kba k d r + (2 * k * d - r) := by
    rw [hn']
    have e : (4 * k + 1) * ((2 * k - 1) * d + r) = (4 * k + 1) * kba k d r := by rw [ha]
    rw [e]
  rw [h2]
  omega

/-! ## Row `P28`: `q = 2Z-1`, `c = 1`, `Ap` far is a tail exit -/

theorem taphi_rowP28 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq : kbq k d r w + 1 = 2 * kbZ k) :
    kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ4 := taphi_Z_ge hk
  have hZk : kbZ k = 2 * k := rfl
  have hQ := taphi_Qb_split hk hr hmr
  have hdec := kbu_eq_decomp k d r w
  have hrepr := kblock_repr k d r w
  have hqZ : kbZ k ≤ kbq k d r w := by omega
  have hq' : kbq k d r w = 2 * kbZ k - 1 := by omega
  have h2 : w = kbq k d r w * kba k d r + kbu k d r w := by
    conv_lhs => rw [hrepr, ← hdec]
  have hw' : w = (2 * kbZ k - 1) * kba k d r + kbu k d r w := by
    conv_lhs => rw [h2]
    rw [hq']
  have hu : kbu k d r w + 2 * r < kba k d r := by
    rw [hQ] at hwQ
    omega
  have hnd : kbu k d r w + d < kba k d r := by omega
  obtain ⟨bq, bs, bcc, bu⟩ := taphi_ap_nonwrap hk hd hr hmr hnd
  have hv : w + kbb k d r = (kbq k d r w + 1) * kba k d r + (kbu k d r w + d) := by
    have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
    calc w + kbb k d r = (kbq k d r w * kba k d r + kbu k d r w) + (kba k d r + d) := by
          rw [← h2, hb]
      _ = (kbq k d r w + 1) * kba k d r + (kbu k d r w + d) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
  have hv2 : w + kbb k d r = (2 * kbZ k) * kba k d r + (kbu k d r w + d) := by
    rw [hv, hq]
  have h4k : 2 * kbZ k = 4 * k := by rw [hZk]; ring
  have hvn : w + kbb k d r < 4 * k * (2 * k * d + r) - d := by
    rw [hv2, h4k]
    exact taphi_v4k_lt_n hk1 hr hmr (hu := by omega)
  have hE0' : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      (kbq k d r w + 1) * kba k d r + (kbu k d r w + d) := by
    have h := taphi_E0_le_4k hk hd hr hmr
    have h1 : 4 * k * kba k d r = (2 * kbZ k) * kba k d r := by rw [h4k]
    rw [h1] at h
    have e : (kbq k d r w + 1) * kba k d r = (2 * kbZ k) * kba k d r := by rw [← hq]
    rw [e]
    omega
  have hE0'' : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ w + kbb k d r := by
    rw [hv2]; rw [← hq]; exact hE0'
  have hC0 : ¬ (2 * k * d - r ≤ kbu k d r w + d) := by
    have hU := taphi_U0_eq_a hk1 hr hmr
    omega
  have hxE : kxE k d r (w + kbb k d r) = 1 := by
    have hcrit := taphi_xE_R (k := k) (d := d) (r := r) (q := 2 * kbZ k)
      (u := kbu k d r w + d) hk1 hd hr hmr (hu := by omega)
      (hv := by rw [← hv2]; exact hvn) (hE := by rw [← hv2]; exact hE0'')
    have harg : kxE k d r (w + kbb k d r) = kxE k d r ((2 * kbZ k) * kba k d r + (kbu k d r w + d)) := by
      rw [hv2]
    rw [harg, hcrit]
    rw [if_neg hC0]
    have hpar : (2 * kbZ k + 0) % 2 = 0 := by unfold kbZ; omega
    rw [if_pos hpar]
  have hW0 : kwantT k d r w 1 = 0 := by
    apply taphi_want_zero_not (c := 1) (hqZ := hqZ)
    intro h
    have h1 : kbq k d r w + 2 ≤ 2 * kbZ k := h.1
    omega
  have hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-1) else 0)
      (knext k d r KMove.Ap w) = 0 := by
    rw [kstepVal_knext_Ap]
    show (if w + kbb k d r < kQb k d r then kwantT k d r (w + kbb k d r) (-1) else 0) = 0
    have htail : kQb k d r ≤ w + kbb k d r := by
      rw [hQ, hw']
      have hb : kbb k d r = kba k d r + d := kbb_eq_kba_add hk1
      rw [hb]
      have hsub : 0 ≤ kba k d r - 2 * r := Nat.zero_le _
      omega
    rw [if_neg (by omega : ¬ w + kbb k d r < kQb k d r)]
  unfold kTightAt
  rw [taphi_ap_kwt hk1 hd hwQ 1, if_pos rfl, hxE, hF]
  norm_num [hW0]

/-! ## Shared helpers for the remaining `Ap` rows -/

/-- `kbs ≥ Z - 2` from `(Z-2)d ≤ u`. -/
theorem taphi_s_ge_of_u_ge {k d r w : ℕ} (hd : 0 < d) (hge : (kbZ k - 2) * d ≤ kbu k d r w) :
    kbZ k - 2 ≤ kbs k d r w := by
  simp only [kbZ] at hge ⊢
  have hdec := kbu_eq_decomp k d r w
  have hcc := kbcc_lt_d k d r w hd
  have hlt : (2 * k - 2) * d < (kbs k d r w + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- `u + 2r < a` and `u ≥ (Z-2)d` force `s = Z-2` and `cc + r < d`. -/
theorem taphi_scc_of_ge {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hge : (kbZ k - 2) * d ≤ kbu k d r w) (hu2 : kbu k d r w + 2 * r < kba k d r) :
    kbs k d r w = kbZ k - 2 ∧ kbcc k d r w + r < d := by
  simp only [kbZ] at hge ⊢
  have hdec := kbu_eq_decomp k d r w
  have ha : kba k d r = (2 * k - 1) * d + r := rfl
  rw [ha] at hu2
  have hs : 2 * k - 2 ≤ kbs k d r w := taphi_s_ge_of_u_ge hd (by simp only [kbZ]; exact hge)
  rw [hdec] at hu2
  have hsle2 : kbs k d r w ≤ 2 * k - 2 := by
    have hlt : kbs k d r w * d < (2 * k - 1) * d := by
      have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
        rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [h2]; omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hse : kbs k d r w = 2 * k - 2 := by omega
  refine ⟨hse, ?_⟩
  have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have h1 : kbs k d r w * d = (2 * k - 2) * d := by rw [hse]
  rw [h2, h1] at hu2
  omega

/-- `s = Z-2`, `cc < m`, `q ∈ [Z, 2Z-2]`, parity match `(q even ∧ c=1) ∨ (q odd ∧ c=-1)`
gives `want(w,c) = 1`. -/
theorem taphi_want_one_of_scc {k d r w : ℕ} {c : ℤ}
    (hqZ : kbZ k ≤ kbq k d r w) (hqhi : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hs : kbs k d r w = kbZ k - 2) (hcc : kbcc k d r w + r < d)
    (hpar : (kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1)) :
    kwantT k d r w c = 1 := by
  have hZ2 : 2 ≤ kbZ k := by omega
  apply taphi_want_one (c := c) hqZ
  refine ⟨hqhi, ?_, ?_, hcc, hpar⟩
  · rw [hs]; omega
  · rw [hs]; omega

/-- `want(w,c) = 0` when parity does not match in the upper half. -/
theorem taphi_want_zero_par {k d r w : ℕ} {c : ℤ}
    (hqZ : kbZ k ≤ kbq k d r w)
    (hpar : ¬ ((kbq k d r w % 2 = 0 ∧ c = 1) ∨ (kbq k d r w % 2 = 1 ∧ c = -1))) :
    kwantT k d r w c = 0 := by
  apply taphi_want_zero_not (c := c) hqZ
  intro h; exact hpar h.2.2.2.2

/-- `kwantT` is at most 1. -/
theorem taphi_want_le_one (k d r w : ℕ) (c : ℤ) : kwantT k d r w c ≤ 1 := by
  unfold kwantT
  split_ifs <;> norm_num

/-- Tightness combinator: `c = 1`, `kxE = 1`, far step value `0`. -/
theorem taphi_tight_c1_E1 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 1)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-1) else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w 1 KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ 1, if_pos rfl, hE, hF]
  have := taphi_want_nonneg k d r w 1
  norm_num; omega

/-- Tightness combinator: `c = -1`, `kxE = 0`. -/
theorem taphi_tight_cn_E0 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 0)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u 1 else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w (-1) KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ (-1), if_neg (by norm_num), hE]
  simp only [neg_neg]
  rw [hF]
  have := taphi_want_nonneg k d r w (-1)
  norm_num; omega

/-- Tightness combinator: `c = -1`, `kxE = 1`, `want(w,-1) = 1`, far step value 0. -/
theorem taphi_tight_cn_E1 {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r)
    (hE : kxE k d r (w + kbb k d r) = 1) (hW : kwantT k d r w (-1) = 1)
    (hF : kstepVal (fun u => if u < kQb k d r then kwantT k d r u 1 else 0)
      (knext k d r KMove.Ap w) = 0) :
    kTightAt k d r w (-1) KMove.Ap := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ (-1), if_neg (by norm_num), hE]
  simp only [neg_neg]
  rw [hF]
  norm_num [hW]

/-! ## Remaining rows: reductions -/

/-- Tightness at `(w, 1)` with the truncated far `want` written out. -/
theorem taphi_t1_iff {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    kTightAt k d r w 1 KMove.Ap ↔
      1 - (kxE k d r (w + kbb k d r) : ℤ) +
          (if w + kbb k d r < kQb k d r then kwantT k d r (w + kbb k d r) (-1) else 0) ≤
        kwantT k d r w 1 := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ 1, if_pos rfl, taphi_kstep]

/-- Tightness at `(w, -1)` with the truncated far `want` written out. -/
theorem taphi_tn_iff {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hwQ : w < kQb k d r) :
    kTightAt k d r w (-1) KMove.Ap ↔
      (kxE k d r (w + kbb k d r) : ℤ) +
          (if w + kbb k d r < kQb k d r then kwantT k d r (w + kbb k d r) 1 else 0) ≤
        kwantT k d r w (-1) := by
  unfold kTightAt
  rw [taphi_ap_kwt hk hd hwQ (-1), if_neg (by norm_num), taphi_kstep, neg_neg]

/-- `want` in block coordinates with `q ≥ Z`, `c = 1`: only the `B` condition, parity `q` even. -/
theorem taphi_wbB_one {k d r qv sv ccv : ℕ} (hZ : kbZ k ≤ qv) :
    taplo_wb k d r qv sv ccv 1 =
      if qv % 2 = 0 ∧ qv + 2 ≤ 2 * kbZ k ∧ qv ≤ sv + kbZ k ∧ sv + 2 ≤ kbZ k ∧ ccv + r < d
      then 1 else 0 := by
  have hA : ¬ taplo_Ac k d r qv sv ccv 1 := by unfold taplo_Ac; intro h; omega
  unfold taplo_wb
  rw [if_neg hA]
  by_cases h : qv % 2 = 0 ∧ qv + 2 ≤ 2 * kbZ k ∧ qv ≤ sv + kbZ k ∧ sv + 2 ≤ kbZ k ∧ ccv + r < d
  · have hB : taplo_Bc k d r qv sv ccv 1 :=
      ⟨hZ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Or.inl ⟨h.1, rfl⟩⟩
    rw [if_pos hB, if_pos h]
  · have hB : ¬ taplo_Bc k d r qv sv ccv 1 := by
      unfold taplo_Bc
      rintro ⟨-, h2, h3, h4, h5, ⟨h6, -⟩ | ⟨-, h6⟩⟩
      · exact h ⟨h6, h2, h3, h4, h5⟩
      · norm_num at h6
    rw [if_neg hB, if_neg h]

/-- `want` in block coordinates with `q ≥ Z`, `c = -1`: parity `q` odd. -/
theorem taphi_wbB_neg {k d r qv sv ccv : ℕ} (hZ : kbZ k ≤ qv) :
    taplo_wb k d r qv sv ccv (-1) =
      if qv % 2 = 1 ∧ qv + 2 ≤ 2 * kbZ k ∧ qv ≤ sv + kbZ k ∧ sv + 2 ≤ kbZ k ∧ ccv + r < d
      then 1 else 0 := by
  have hA : ¬ taplo_Ac k d r qv sv ccv (-1) := by unfold taplo_Ac; intro h; omega
  unfold taplo_wb
  rw [if_neg hA]
  by_cases h : qv % 2 = 1 ∧ qv + 2 ≤ 2 * kbZ k ∧ qv ≤ sv + kbZ k ∧ sv + 2 ≤ kbZ k ∧ ccv + r < d
  · have hB : taplo_Bc k d r qv sv ccv (-1) :=
      ⟨hZ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Or.inr ⟨h.1, rfl⟩⟩
    rw [if_pos hB, if_pos h]
  · have hB : ¬ taplo_Bc k d r qv sv ccv (-1) := by
      unfold taplo_Bc
      rintro ⟨-, h2, h3, h4, h5, ⟨-, h6⟩ | ⟨h6, -⟩⟩
      · norm_num at h6
      · exact h ⟨h6, h2, h3, h4, h5⟩
    rw [if_neg hB, if_neg h]

/-- `kxE` at the non-wrap far point `(q+1) a + (u + d)`, `Z ≤ q ≤ 2Z - 2`
(`D2k1` when `q = Z`, `u + d < U0`; `R` otherwise; one parity formula covers both). -/
theorem taphi_x_nw {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hnd : kbu k d r w + d < kba k d r) (hq1 : kbZ k ≤ kbq k d r w)
    (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k) :
    kxE k d r (w + kbb k d r) =
      if (kbq k d r w + 1 + (if 2 * k * d - r ≤ kbu k d r w + d then 1 else 0)) % 2 = 0
      then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  rw [taplo_ap_nowrap_eq hk1 hnd]
  by_cases hqZ : kbq k d r w = kbZ k
  · by_cases hU : 2 * k * d - r ≤ kbu k d r w + d
    · rw [hqZ]
      exact taphi_xE_R hk1 hd hr hmr hnd (taphi_v_lt_n hk hd hr hnd (by omega))
        (taphi_E0_le_v_Zp1 hk1 hr hmr hnd hU)
    · have hcc := kbcc_lt_d k d r w hd
      have hdec := kbu_eq_decomp k d r w
      have e : kbu k d r w + d = (kbs k d r w + 1) * d + kbcc k d r w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hqZ, e, taphi_xE_D2k1 hk1 hd hr hmr hcc (by omega)]
      split_ifs <;> omega
  · exact taphi_xE_R hk1 hd hr hmr hnd (taphi_v_lt_n hk hd hr hnd (by omega))
      (taphi_E0_le_v hk1 hr hmr hnd (by omega))

/-- `kxE` at the wrap far point `(q+2) a + (u + d - a)`, `Z ≤ q ≤ 2Z - 2`: value `[q even]`. -/
theorem taphi_x_wr {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwrap : kba k d r ≤ kbu k d r w + d) (hq1 : kbZ k ≤ kbq k d r w)
    (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k) :
    kxE k d r (w + kbb k d r) = if kbq k d r w % 2 = 0 then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hda := kd_le_kba (k := k) (d := d) (r := r) hk1
  have hu' : kbu k d r w + d - kba k d r < kba k d r := by omega
  rw [taplo_ap_wrap_eq hk1 hwrap]
  have hvn : (kbq k d r w + 2) * kba k d r + (kbu k d r w + d - kba k d r) <
      4 * k * (2 * k * d + r) - d := by
    by_cases h : kbq k d r w + 2 ≤ 2 * kbZ k - 1
    · exact taphi_v_lt_n hk hd hr hu' h
    · rw [show kbq k d r w + 2 = 4 * k by omega]
      exact taphi_v4k_lt_n hk1 hr hmr hu'
  rw [taphi_xE_R hk1 hd hr hmr hu' hvn (taphi_E0_le_v hk1 hr hmr hu' (by omega))]
  have h2d : 2 * d ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
  split_ifs <;> omega

/-! ## Remaining rows: four parity classes -/

/-- Rows `P13`, `P21`: `q` even, `c = 1`, `u ≥ (Z-2) d`. -/
theorem taphi_R1 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq1 : kbZ k ≤ kbq k d r w) (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 0) (hge : (kbZ k - 2) * d ≤ kbu k d r w) :
    kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hs := taphi_s_ge_of_u_ge hd hge
  have hsZ := taphi_s_lt_Z (w := w) hk1 hd hr
  rw [taphi_t1_iff hk1 hd hwQ]
  by_cases hnd : kbu k d r w + d < kba k d r
  · have hs2 : kbs k d r w = kbZ k - 2 := by
      by_contra hne
      have h1 := taphi_s_Zm1_le hd hr (show kbs k d r w = kbZ k - 1 by omega)
      omega
    have hu2 : kbu k d r w = (kbZ k - 2) * d + kbcc k d r w := by rw [hdec, hs2]
    have ha2 := kba_eq_Zm2 (k := k) (d := d) (r := r) hk1
    have hU := taphi_U0_eq_a (k := k) (d := d) (r := r) hk1 hr hmr
    have ha := taphi_a_ge (k := k) (d := d) (r := r) hk1 hd hr
    obtain ⟨hb, -⟩ := taplo_ap_nowrap hk1 hd hnd
    have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [taphi_x_nw hk hd hr hmr hnd hq1 hq2, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w,
      taphi_wbB_neg (show kbZ k ≤ kbq k d r w + 1 by omega), taphi_wbB_one hq1]
    split_ifs <;> omega
  · have hwrap : kba k d r ≤ kbu k d r w + d := by omega
    have hda := kd_le_kba (k := k) (d := d) (r := r) hk1
    have hcc' : kbu k d r w + d - kba k d r < d := by omega
    rw [taphi_x_wr hk hd hr hmr hwrap hq1 hq2, taplo_ap_wrap_eq hk1 hwrap,
      taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w,
      taphi_wbB_neg (show kbZ k ≤ kbq k d r w + 2 by omega), taphi_wbB_one hq1]
    split_ifs <;> omega

/-- Rows `P14`, `P22`: `q` even, `c = -1`, `u + 2r < a`. -/
theorem taphi_R2 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq1 : kbZ k ≤ kbq k d r w) (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 0) (hu2 : kbu k d r w + 2 * r < kba k d r) :
    kTightAt k d r w (-1) KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hU := taphi_U0_eq_a (k := k) (d := d) (r := r) hk1 hr hmr
  have ha := taphi_a_ge (k := k) (d := d) (r := r) hk1 hd hr
  have hnd : kbu k d r w + d < kba k d r := by omega
  obtain ⟨hb, -⟩ := taplo_ap_nowrap hk1 hd hnd
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [taphi_tn_iff hk1 hd hwQ, taphi_x_nw hk hd hr hmr hnd hq1 hq2, hb,
    taplo_want_blocks hcc hsd, taplo_kwantT_w,
    taphi_wbB_one (show kbZ k ≤ kbq k d r w + 1 by omega), taphi_wbB_neg hq1]
  split_ifs <;> omega

/-- Rows `P16`, `P26`: `q` odd, `c = 1`, `u + 2r < a`. -/
theorem taphi_R3 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq1 : kbZ k ≤ kbq k d r w) (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 1) (hu2 : kbu k d r w + 2 * r < kba k d r) :
    kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hU := taphi_U0_eq_a (k := k) (d := d) (r := r) hk1 hr hmr
  have ha := taphi_a_ge (k := k) (d := d) (r := r) hk1 hd hr
  have hnd : kbu k d r w + d < kba k d r := by omega
  obtain ⟨hb, -⟩ := taplo_ap_nowrap hk1 hd hnd
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [taphi_t1_iff hk1 hd hwQ, taphi_x_nw hk hd hr hmr hnd hq1 hq2, hb,
    taplo_want_blocks hcc hsd, taplo_kwantT_w,
    taphi_wbB_neg (show kbZ k ≤ kbq k d r w + 1 by omega), taphi_wbB_one hq1]
  split_ifs <;> omega

/-- Rows `P18`, `P25`: `q` odd, `c = -1`, `u ≥ (Z-2) d`. -/
theorem taphi_R4 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hwQ : w < kQb k d r) (hq1 : kbZ k ≤ kbq k d r w) (hq2 : kbq k d r w + 2 ≤ 2 * kbZ k)
    (hpar : kbq k d r w % 2 = 1) (hge : (kbZ k - 2) * d ≤ kbu k d r w) :
    kTightAt k d r w (-1) KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hs := taphi_s_ge_of_u_ge hd hge
  have hsZ := taphi_s_lt_Z (w := w) hk1 hd hr
  rw [taphi_tn_iff hk1 hd hwQ]
  by_cases hnd : kbu k d r w + d < kba k d r
  · have hs2 : kbs k d r w = kbZ k - 2 := by
      by_contra hne
      have h1 := taphi_s_Zm1_le hd hr (show kbs k d r w = kbZ k - 1 by omega)
      omega
    have hu2 : kbu k d r w = (kbZ k - 2) * d + kbcc k d r w := by rw [hdec, hs2]
    have ha2 := kba_eq_Zm2 (k := k) (d := d) (r := r) hk1
    have hU := taphi_U0_eq_a (k := k) (d := d) (r := r) hk1 hr hmr
    have ha := taphi_a_ge (k := k) (d := d) (r := r) hk1 hd hr
    obtain ⟨hb, -⟩ := taplo_ap_nowrap hk1 hd hnd
    have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [taphi_x_nw hk hd hr hmr hnd hq1 hq2, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w,
      taphi_wbB_one (show kbZ k ≤ kbq k d r w + 1 by omega), taphi_wbB_neg hq1]
    split_ifs <;> omega
  · have hwrap : kba k d r ≤ kbu k d r w + d := by omega
    have hda := kd_le_kba (k := k) (d := d) (r := r) hk1
    have hcc' : kbu k d r w + d - kba k d r < d := by omega
    rw [taphi_x_wr hk hd hr hmr hwrap hq1 hq2, taplo_ap_wrap_eq hk1 hwrap,
      taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w,
      taphi_wbB_one (show kbZ k ≤ kbq k d r w + 2 by omega), taphi_wbB_neg hq1]
    split_ifs <;> omega

/-! ## The branch theorem -/

theorem kTight_ApHi {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) :
    ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      ¬ kSRowT k d r w c → ¬ kPBpT k d r w c → kbZ k ≤ kbq k d r w →
        kTightAt k d r w c KMove.Ap := by
  intro w hw c hc hS hP hqZ
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hqhi := taphi_q_le hk1 hd hr hmr hw
  by_cases hq1 : kbq k d r w + 1 = 2 * kbZ k
  · rcases hc with rfl | rfl
    · exact taphi_rowP28 hk hd hr hmr hw hq1
    · have h := taphi_cov_qmax hq1 (Or.inr rfl) hP
      unfold taphi_C28 at h
      exact absurd h.2 (by norm_num)
  have hq2 : kbq k d r w + 2 ≤ 2 * kbZ k := by omega
  rcases hc with rfl | rfl
  · by_cases hpar : kbq k d r w % 2 = 0
    · have hge : (kbZ k - 2) * d ≤ kbu k d r w := by
        by_cases hqZ' : kbq k d r w = kbZ k
        · have h := taphi_cov_qZ_c1 hk hd hr hmr hqZ' rfl hS hP
          unfold taphi_C13 at h
          exact h.2.2
        · have h := taphi_cov_ge2_c1_even hk hd hr hmr (by omega) hq2 hpar rfl hS hP
          unfold taphi_C21 at h
          exact (taphi_Zm2d_le_iff hk1).mpr h.2.2.2.2
      exact taphi_R1 hk hd hr hmr hw hqZ hq2 hpar hge
    · have hpar1 : kbq k d r w % 2 = 1 := by omega
      have hu2 : kbu k d r w + 2 * r < kba k d r := by
        by_cases hqZ1 : kbq k d r w = kbZ k + 1
        · have h := taphi_cov_qZp1_c1 hk hd hr hmr hqZ1 rfl hP
          unfold taphi_C16 at h
          exact h.2.2.2
        · have h := taphi_cov_ge2_c1_odd hk hd hr hmr (by omega) hq2 hpar1 rfl hP
          unfold taphi_C26 at h
          exact h.2.2.2.2
      exact taphi_R3 hk hd hr hmr hw hqZ hq2 hpar1 hu2
  · by_cases hpar : kbq k d r w % 2 = 0
    · have hu2 : kbu k d r w + 2 * r < kba k d r := by
        by_cases hqZ' : kbq k d r w = kbZ k
        · have h := taphi_cov_qZ_cn hk hd hr hmr hqZ' rfl hP
          unfold taphi_C14 at h
          exact h.2
        · have h := taphi_cov_ge2_cn_even hk hd hr hmr (by omega) hq2 hpar rfl hP
          unfold taphi_C22 at h
          exact h.2.2.2.2
      exact taphi_R2 hk hd hr hmr hw hqZ hq2 hpar hu2
    · have hpar1 : kbq k d r w % 2 = 1 := by omega
      have hge : (kbZ k - 2) * d ≤ kbu k d r w := by
        by_cases hqZ1 : kbq k d r w = kbZ k + 1
        · rcases taphi_cov_qZp1_cn hk hd hr hmr hqZ1 rfl hS hP with h | h
          · unfold taphi_C18 at h
            exact h.2.2.2
          · unfold taphi_C25 at h
            exact h.2.2.2.2.1
        · have h := taphi_cov_ge2_cn_odd hk hd hr hmr (by omega) hq2 hpar1 rfl hS hP
          unfold taphi_C25 at h
          exact h.2.2.2.2.1
      exact taphi_R4 hk hd hr hmr hw hqZ hq2 hpar1 hge

end Leaper
