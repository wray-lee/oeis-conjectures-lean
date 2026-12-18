import Proofs.Conj3UK_TightDefs

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: tightness, default `Ap` branch, lower half

Branch `aplo`: states `w < Qb` with `q = w / a < Z = 2k` that lie neither in an `S` row nor in
a `Bp` row.  By the coverage partition of the table restricted to `q < Z`, such a state lies in one of the `Ap` rows `P2, P3, P5, P6, P7, P10, P11`; each is shown
tight for the move `Ap` (weight `kwtX` at row `w + b`, far point `w + b`).
-/

namespace Leaper

/-! ## Arithmetic helpers -/

theorem taplo_a_sub_d {k d r : ℕ} (hk : 1 ≤ k) :
    kba k d r - d = (kbZ k - 2) * d + r := by
  have h := kba_eq_Zm2 (k := k) (d := d) (r := r) hk
  omega

theorem taplo_a_sub_2r {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) :
    kba k d r - 2 * r = (kbZ k - 2) * d + kbm d r := by
  have h := kba_eq_Zm2 (k := k) (d := d) (r := r) hk
  unfold kbm
  omega

/-- `(Z - 1) d + d = Z d`. -/
theorem taplo_Z_sub_one_d {k d : ℕ} (hk : 1 ≤ k) : (kbZ k - 1) * d + d = kbZ k * d := by
  have h : kbZ k = (kbZ k - 1) + 1 := by unfold kbZ; omega
  conv_rhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]

/-- `(2k - 1) d + d = 2k d`. -/
theorem taplo_two_k_pred {k d : ℕ} (hk : 1 ≤ k) : (2 * k - 1) * d + d = 2 * k * d := by
  have h : 2 * k = (2 * k - 1) + 1 := by omega
  conv_rhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]

/-- `a + m = Z d`. -/
theorem taplo_kba_add_kbm {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) :
    kba k d r + kbm d r = kbZ k * d := by
  have ha : kba k d r = (kbZ k - 1) * d + r := kba_eq_Zm1 (k := k) (d := d) (r := r)
  unfold kbm
  rw [ha]
  have h := taplo_Z_sub_one_d (k := k) (d := d) hk
  omega

/-- `(Z - 2) d + (Z - 2) = (Z - 1) d`? no: `(Z - 2) d + d = (Z - 1) d`. -/
theorem taplo_Z_sub_two_d {k d : ℕ} (hk : 1 ≤ k) :
    (kbZ k - 2) * d + d = (kbZ k - 1) * d := by
  have h : kbZ k - 1 = (kbZ k - 2) + 1 := by unfold kbZ; omega
  rw [h, Nat.add_mul, Nat.one_mul]

/-- `n - a = Qb + b`. -/
theorem taplo_na_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) =
      kQb k d r + (2 * k * d + r) := by
  have h := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  omega

/-- `n - a = Qb + b` in the `kbb` spelling. -/
theorem taplo_na_eq_kbb {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) =
      kQb k d r + kbb k d r := taplo_na_eq hk hd

/-- `s = u / d ≤ Z - 1` for `u < a`. -/
theorem taplo_s_le {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (w : ℕ) :
    kbs k d r w ≤ kbZ k - 1 := by
  have hu : kbu k d r w < kba k d r := kbu_lt_kba hk hd
  have hdec := kbu_eq_decomp k d r w
  have hZ1 := taplo_Z_sub_one_d (k := k) (d := d) hk
  have h2 : kba k d r = (kbZ k - 1) * d + r := kba_eq_Zm1
  by_contra hgt
  have hge : kbZ k ≤ kbs k d r w := by omega
  have h1 : kbZ k * d ≤ kbs k d r w * d := Nat.mul_le_mul_right d hge
  omega

/-- Non-wrap `Ap` (`u + d < a`): `w + b` has blocks `(q+1, s+1, cc)`. -/
theorem taplo_ap_nowrap {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hud : kbu k d r w + d < kba k d r) :
    w + kbb k d r = (kbq k d r w + 1) * kba k d r +
        ((kbs k d r w + 1) * d + kbcc k d r w) ∧
      kbq k d r (w + kbb k d r) = kbq k d r w + 1 ∧
      kbs k d r (w + kbb k d r) = kbs k d r w + 1 ∧
      kbcc k d r (w + kbb k d r) = kbcc k d r w ∧
      kbu k d r (w + kbb k d r) = (kbs k d r w + 1) * d + kbcc k d r w := by
  have hw := kblock_repr k d r w
  have hdec := kbu_eq_decomp k d r w
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have heq : w + kbb k d r = (kbq k d r w + 1) * kba k d r +
      ((kbs k d r w + 1) * d + kbcc k d r w) := by
    conv_lhs => rw [hb, hw]
    ring
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    have h1 : (kbs k d r w + 1) * d + kbcc k d r w = kbu k d r w + d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hcc := kbcc_lt_d k d r w hd
  have hb' := kblocks_repr (k := k) (d := d) (r := r)
    (q' := kbq k d r w + 1) (s' := kbs k d r w + 1) (cc' := kbcc k d r w) hcc hsd
  rw [← heq] at hb'
  exact ⟨heq, hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2⟩

/-- Wrap `Ap` with `s = Z - 1` (`cc < r`): `w + b` has blocks `(q+2, 0, m + cc)`. -/
theorem taplo_ap_wrap_top {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hs : kbs k d r w = kbZ k - 1) (hcc : kbcc k d r w < r) :
    w + kbb k d r = (kbq k d r w + 2) * kba k d r + (kbm d r + kbcc k d r w) ∧
      kbq k d r (w + kbb k d r) = kbq k d r w + 2 ∧
      kbs k d r (w + kbb k d r) = 0 ∧
      kbcc k d r (w + kbb k d r) = kbm d r + kbcc k d r w ∧
      kbu k d r (w + kbb k d r) = kbm d r + kbcc k d r w := by
  have hw := kblock_repr k d r w
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have hZ1 := taplo_Z_sub_one_d (k := k) (d := d) hk
  have ham := taplo_kba_add_kbm (k := k) (d := d) (r := r) hk hr
  have hmc : kbm d r + kbcc k d r w < d := by unfold kbm; omega
  have heq : w + kbb k d r = (kbq k d r w + 2) * kba k d r + (kbm d r + kbcc k d r w) := by
    conv_lhs => rw [hb, hw, hs]
    calc kbq k d r w * kba k d r + ((kbZ k - 1) * d + kbcc k d r w) + (kba k d r + d)
        = kbq k d r w * kba k d r + ((kbZ k - 1) * d + d) + kbcc k d r w + kba k d r := by ring
      _ = kbq k d r w * kba k d r + kbZ k * d + kbcc k d r w + kba k d r := by rw [hZ1]
      _ = kbq k d r w * kba k d r + (kba k d r + kbm d r) + kbcc k d r w + kba k d r := by rw [← ham]
      _ = (kbq k d r w + 2) * kba k d r + (kbm d r + kbcc k d r w) := by ring
  have hZa : kba k d r = (kbZ k - 2) * d + d + r :=
    (kba_eq_Zm2 (k := k) (d := d) (r := r) hk).symm
  have hsd : (0 : ℕ) * d + (kbm d r + kbcc k d r w) < kba k d r := by
    rw [Nat.zero_mul, Nat.zero_add, hZa]
    unfold kbm
    omega
  have hsub : kbm d r + kbcc k d r w < d := hmc
  have hb' := kblocks_repr (k := k) (d := d) (r := r) (q' := kbq k d r w + 2) (s' := 0)
    (cc' := kbm d r + kbcc k d r w) hsub hsd
  have heq' : w + kbb k d r = (kbq k d r w + 2) * kba k d r +
      ((0 : ℕ) * d + (kbm d r + kbcc k d r w)) := by
    simp only [Nat.zero_mul, Nat.zero_add]; exact heq
  rw [← heq'] at hb'
  refine ⟨heq, hb'.1, hb'.2.1, hb'.2.2.1, ?_⟩
  rw [hb'.2.2.2]; simp only [Nat.zero_mul, Nat.zero_add]

/-- Wrap `Ap` with `s = Z - 2` (`r ≤ cc`): `w + b` has blocks `(q+2, 0, cc - r)`. -/
theorem taplo_ap_wrap_low {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hs : kbs k d r w = kbZ k - 2) (hcc : r ≤ kbcc k d r w) :
    w + kbb k d r = (kbq k d r w + 2) * kba k d r + (kbcc k d r w - r) ∧
      kbq k d r (w + kbb k d r) = kbq k d r w + 2 ∧
      kbs k d r (w + kbb k d r) = 0 ∧
      kbcc k d r (w + kbb k d r) = kbcc k d r w - r ∧
      kbu k d r (w + kbb k d r) = kbcc k d r w - r := by
  have hw := kblock_repr k d r w
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have hZ2 := taplo_Z_sub_two_d (k := k) (d := d) hk
  have hcc' : kbcc k d r w = (kbcc k d r w - r) + r := by omega
  have heq : w + kbb k d r = (kbq k d r w + 2) * kba k d r + (kbcc k d r w - r) := by
    conv_lhs => rw [hb, hw, hs]
    calc kbq k d r w * kba k d r + ((kbZ k - 2) * d + kbcc k d r w) + (kba k d r + d)
        = kbq k d r w * kba k d r + ((kbZ k - 2) * d + d) + kbcc k d r w + kba k d r := by ring
      _ = kbq k d r w * kba k d r + (kbZ k - 1) * d + ((kbcc k d r w - r) + r) + kba k d r := by
            rw [hZ2]; omega
      _ = (kbq k d r w + 2) * kba k d r + (kbcc k d r w - r) := by
            have h1 : (kbZ k - 1) * d + r = kba k d r := kba_eq_Zm1
            ring_nf
            omega
  have hsub : kbcc k d r w - r < d := by
    have := kbcc_lt_d k d r w hd; omega
  have hZa : kba k d r = (kbZ k - 2) * d + d + r :=
    (kba_eq_Zm2 (k := k) (d := d) (r := r) hk).symm
  have hsd : (0 : ℕ) * d + (kbcc k d r w - r) < kba k d r := by
    rw [Nat.zero_mul, Nat.zero_add, hZa]
    omega
  have hb' := kblocks_repr (k := k) (d := d) (r := r) (q' := kbq k d r w + 2) (s' := 0)
    (cc' := kbcc k d r w - r) hsub hsd
  have heq' : w + kbb k d r = (kbq k d r w + 2) * kba k d r +
      ((0 : ℕ) * d + (kbcc k d r w - r)) := by
    simp only [Nat.zero_mul, Nat.zero_add]; exact heq
  rw [← heq'] at hb'
  refine ⟨heq, hb'.1, hb'.2.1, hb'.2.2.1, ?_⟩
  rw [hb'.2.2.2]; simp only [Nat.zero_mul, Nat.zero_add]

/-- Wrap classification: if `a ≤ u + d` then either `s = Z - 2` and `r ≤ cc`, or `s = Z - 1` and `cc < r`. -/
theorem taplo_wrap_cases {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hwrap : kba k d r ≤ kbu k d r w + d) :
    (kbs k d r w = kbZ k - 2 ∧ r ≤ kbcc k d r w) ∨
      (kbs k d r w = kbZ k - 1 ∧ kbcc k d r w < r) := by
  have hu : kbu k d r w < kba k d r := kbu_lt_kba hk hd
  have hdec := kbu_eq_decomp k d r w
  have hcc := kbcc_lt_d k d r w hd
  have hsle := taplo_s_le (k := k) (d := d) (r := r) hk hd hr w
  have ha : kba k d r = (kbZ k - 1) * d + r := kba_eq_Zm1
  by_cases htop : kbs k d r w = kbZ k - 1
  · exact Or.inr ⟨htop, by rw [htop] at hdec; rw [ha] at hu; omega⟩
  · have hge : kbZ k - 2 ≤ kbs k d r w := by
      by_contra hlt
      have hlt' : kbs k d r w ≤ kbZ k - 3 := by omega
      have h1 : kbs k d r w * d ≤ (kbZ k - 3) * d := Nat.mul_le_mul_right d hlt'
      have hZ3 : 3 ≤ kbZ k := by omega
      have h2 : (kbZ k - 3) * d + d + d = (kbZ k - 1) * d := by
        have e : kbZ k - 3 + 2 = kbZ k - 1 := by omega
        calc (kbZ k - 3) * d + d + d = (kbZ k - 3) * d + (d + d) := by omega
          _ = (kbZ k - 3) * d + 2 * d := by rw [two_mul]
          _ = (kbZ k - 3 + 2) * d := by rw [Nat.add_mul]
          _ = (kbZ k - 1) * d := by rw [e]
      rw [ha] at hwrap
      omega
    left
    refine ⟨by omega, ?_⟩
    by_contra hnot
    have hle : kbs k d r w ≤ kbZ k - 2 := by omega
    have h2 : kbs k d r w * d ≤ (kbZ k - 2) * d := Nat.mul_le_mul_right d hle
    have h4 : (kbZ k - 2) * d + d = (kbZ k - 1) * d := taplo_Z_sub_two_d hk
    rw [ha] at hwrap
    omega


/-! ## Closed-form `want` in block coordinates -/

/-- `A`-cell condition in terms of block coordinates `(q, s, cc)` of a state. -/
def taplo_Ac (k d r q s cc : ℕ) (c : ℤ) : Prop :=
  1 ≤ q ∧ q + 1 ≤ kbZ k ∧ s < q ∧ cc + r < d ∧ c = keps q

/-- `B`-cell condition in terms of block coordinates `(q, s, cc)`. -/
def taplo_Bc (k d r q s cc : ℕ) (c : ℤ) : Prop :=
  kbZ k ≤ q ∧ q + 2 ≤ 2 * kbZ k ∧ q ≤ s + kbZ k ∧ s + 2 ≤ kbZ k ∧ cc + r < d ∧
    ((q % 2 = 0 ∧ c = 1) ∨ (q % 2 = 1 ∧ c = -1))

instance (k d r q s cc : ℕ) (c : ℤ) : Decidable (taplo_Ac k d r q s cc c) := by
  unfold taplo_Ac; infer_instance
instance (k d r q s cc : ℕ) (c : ℤ) : Decidable (taplo_Bc k d r q s cc c) := by
  unfold taplo_Bc; infer_instance

/-- `want` as a function of block coordinates. -/
def taplo_wb (k d r q s cc : ℕ) (c : ℤ) : ℤ :=
  if taplo_Ac k d r q s cc c then 1
  else if taplo_Bc k d r q s cc c then 1 else 0

theorem taplo_kwantT_w {k d r w : ℕ} (c : ℤ) :
    kwantT k d r w c =
      taplo_wb k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c := by
  have h1 := kblock_repr k d r w
  have h2 := kbu_eq_decomp k d r w
  have h3 : kbq k d r w * kba k d r + (kbs k d r w * d + kbcc k d r w) = w := h1.symm
  have _ := h2
  have h4 : kbq k d r w = kbq k d r (kbq k d r w * kba k d r +
      (kbs k d r w * d + kbcc k d r w)) := by rw [h3]
  have h5 : kbs k d r w = kbs k d r (kbq k d r w * kba k d r +
      (kbs k d r w * d + kbcc k d r w)) := by rw [h3]
  have h6 : kbcc k d r w = kbcc k d r (kbq k d r w * kba k d r +
      (kbs k d r w * d + kbcc k d r w)) := by rw [h3]
  unfold kwantT taplo_wb taplo_Ac taplo_Bc
  rw [h4, h5, h6]

/-- `want` at `w` in terms of `Ac`. -/
theorem taplo_want_w_of_Ac {k d r w : ℕ} {c : ℤ}
    (h : taplo_Ac k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c) :
    kwantT k d r w c = 1 := by
  rw [taplo_kwantT_w]; unfold taplo_wb; rw [if_pos h]

/-- `want` at `w` in terms of `Bc`. -/
theorem taplo_want_w_of_Bc {k d r w : ℕ} {c : ℤ}
    (hA : ¬ taplo_Ac k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c)
    (h : taplo_Bc k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c) :
    kwantT k d r w c = 1 := by
  rw [taplo_kwantT_w]; unfold taplo_wb; rw [if_neg hA, if_pos h]

/-- `want` at `w` vanishes when neither condition holds. -/
theorem taplo_want_w_zero {k d r w : ℕ} {c : ℤ}
    (hA : ¬ taplo_Ac k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c)
    (hB : ¬ taplo_Bc k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) c) :
    kwantT k d r w c = 0 := by
  rw [taplo_kwantT_w]; unfold taplo_wb; rw [if_neg hA, if_neg hB]

/-- `want` of a state in block form `q a + (s d + cc)`. -/
theorem taplo_want_blocks {k d r q s cc : ℕ} {c : ℤ} (hcc : cc < d)
    (hsd : s * d + cc < kba k d r) :
    kwantT k d r (q * kba k d r + (s * d + cc)) c = taplo_wb k d r q s cc c := by
  rw [taplo_kwantT_w, kbq_of_repr hsd, kbs_of_repr hcc hsd, kbcc_of_repr hcc hsd]

/-! ## `want` at the far point `w + b` from the block coordinates of `w + b` -/

/-- `kstepVal` of the truncated `want` at `w + b` when `w + b < Qb`. -/
theorem taplo_step_Ap {k d r w : ℕ} {c : ℤ} (hlt : w + kbb k d r < kQb k d r) :
    kstepVal (fun u => if u < kQb k d r then kwantT k d r u (-c) else 0)
        (knext k d r KMove.Ap w) = kwantT k d r (w + kbb k d r) (-c) := by
  rw [kstepVal_knext_Ap]
  exact if_pos hlt

/-! ## Weight of the `Ap` move at row `w + b` -/

/-- `w + b < n - a = Qb + b` for `w < Qb`. -/
theorem taplo_wb_lt_na {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hw : w < kQb k d r) :
    w + kbb k d r < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) := by
  have h := taplo_na_eq_kbb (k := k) (d := d) (r := r) hk hd
  omega

/-- `kwt` of `Ap` at `(w, 1)` in terms of `kxE` at `w + b` (no tail truncation). -/
theorem taplo_kwt_Ap_one {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hw : w < kQb k d r) :
    kwt k d r 1 KMove.Ap w = 1 - (kxE k d r (w + kbb k d r) : ℤ) := by
  change kwtX k d r 1 (w + kbb k d r) = _
  rw [kwtX_one]
  have h := taplo_wb_lt_na hk hd hw
  rw [if_neg (by omega)]

/-- `kwt` of `Ap` at `(w, -1)` in terms of `kxE` at `w + b` (no tail truncation). -/
theorem taplo_kwt_Ap_neg {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hw : w < kQb k d r) :
    kwt k d r (-1) KMove.Ap w = (kxE k d r (w + kbb k d r) : ℤ) := by
  change kwtX k d r (-1) (w + kbb k d r) = _
  rw [kwtX_neg]
  have h := taplo_wb_lt_na hk hd hw
  rw [if_neg (by omega)]

/-- Tightness at `Ap` with `c = 1`. -/
theorem taplo_tight_Ap_one {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hw : w < kQb k d r) (hwb : w + kbb k d r < kQb k d r) :
    kTightAt k d r w 1 KMove.Ap ↔
      1 - (kxE k d r (w + kbb k d r) : ℤ) + kwantT k d r (w + kbb k d r) (-1) ≤
        kwantT k d r w 1 := by
  unfold kTightAt
  rw [taplo_step_Ap hwb, taplo_kwt_Ap_one hk hd hw]

/-- Tightness at `Ap` with `c = -1`. -/
theorem taplo_tight_Ap_neg {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hw : w < kQb k d r) (hwb : w + kbb k d r < kQb k d r) :
    kTightAt k d r w (-1) KMove.Ap ↔
      (kxE k d r (w + kbb k d r) : ℤ) + kwantT k d r (w + kbb k d r) 1 ≤
        kwantT k d r w (-1) := by
  unfold kTightAt
  rw [taplo_step_Ap hwb, taplo_kwt_Ap_neg hk hd hw]
  norm_num

/-! ## `want` at a block-form state: zero and one helpers -/

theorem taplo_want_zero_blocks {k d r qv sv ccv : ℕ} {c : ℤ} (hcc : ccv < d)
    (hsd : sv * d + ccv < kba k d r)
    (hA : ¬ (1 ≤ qv ∧ qv + 1 ≤ kbZ k ∧ sv < qv ∧ ccv + r < d ∧ c = keps qv))
    (hB : ¬ (kbZ k ≤ qv ∧ qv + 2 ≤ 2 * kbZ k ∧ qv ≤ sv + kbZ k ∧ sv + 2 ≤ kbZ k ∧
      ccv + r < d ∧
      ((qv % 2 = 0 ∧ c = 1) ∨ (qv % 2 = 1 ∧ c = -1)))) :
    kwantT k d r (qv * kba k d r + (sv * d + ccv)) c = 0 := by
  rw [taplo_want_blocks hcc hsd]
  unfold taplo_wb taplo_Ac taplo_Bc
  rw [if_neg hA, if_neg hB]

theorem taplo_want_one_of_A {k d r qv sv ccv : ℕ} {c : ℤ} (hcc : ccv < d)
    (hsd : sv * d + ccv < kba k d r)
    (hA : 1 ≤ qv ∧ qv + 1 ≤ kbZ k ∧ sv < qv ∧ ccv + r < d ∧ c = keps qv) :
    kwantT k d r (qv * kba k d r + (sv * d + ccv)) c = 1 := by
  rw [taplo_want_blocks hcc hsd]
  unfold taplo_wb taplo_Ac taplo_Bc
  rw [if_pos hA]

/-- `w + b < Qb` when `q + 1 ≤ Z`. -/
theorem taplo_w_add_b_lt_Qb {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hq : kbq k d r w + 1 ≤ kbZ k) : w + kbb k d r < kQb k d r := by
  have hk1 : 1 ≤ k := by omega
  have hab : kba k d r ≤ kbb k d r := by
    rw [kbb_eq_kba_add (k := k) (d := d) (r := r) hk1]; omega
  have hw := kblock_repr k d r w
  have hu := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hdec := kbu_eq_decomp k d r w
  have hlt1 : w < (kbq k d r w + 1) * kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle1 : (kbq k d r w + 1) * kba k d r ≤ kbZ k * kba k d r :=
    Nat.mul_le_mul_right _ (by omega)
  have hle2 : kbZ k * kba k d r ≤ kbZ k * kbb k d r :=
    Nat.mul_le_mul_left _ hab
  have hA : w < kbZ k * kbb k d r := lt_of_lt_of_le hlt1 (le_trans hle1 hle2)
  have hB : w + kbb k d r < kbZ k * kbb k d r + kbb k d r := by omega
  have hC : kbZ k * kbb k d r + kbb k d r = (kbZ k + 1) * kbb k d r := by
    rw [Nat.add_mul, Nat.one_mul]
  have hD : (kbZ k + 1) * kbb k d r ≤ (2 * kbZ k - 2) * kbb k d r :=
    Nat.mul_le_mul_right _ (by unfold kbZ; omega)
  have hQ : kQb k d r = (2 * kbZ k - 2) * kbb k d r := by
    unfold kQb kbb kbZ
    ring
  omega

/-- `w + b = (q+1) a + (u + d)` when `u + d < a`. -/
theorem taplo_ap_nowrap_eq {k d r w : ℕ} (hk : 1 ≤ k)
    (hud : kbu k d r w + d < kba k d r) :
    w + kbb k d r = (kbq k d r w + 1) * kba k d r + (kbu k d r w + d) := by
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have h3 : w = kbq k d r w * kba k d r + kbu k d r w := by
    have h1 := kblock_repr k d r w
    have h2 := kbu_eq_decomp k d r w
    omega
  rw [hb]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `w + b = (q+2) a + (u + d - a)` when `a ≤ u + d`. -/
theorem taplo_ap_wrap_eq {k d r w : ℕ} (hk : 1 ≤ k)
    (hwrap : kba k d r ≤ kbu k d r w + d) :
    w + kbb k d r = (kbq k d r w + 2) * kba k d r + (kbu k d r w + d - kba k d r) := by
  have hb := kbb_eq_kba_add (k := k) (d := d) (r := r) hk
  have h3 : w = kbq k d r w * kba k d r + kbu k d r w := by
    have h1 := kblock_repr k d r w
    have h2 := kbu_eq_decomp k d r w
    omega
  rw [hb]
  rw [show kbq k d r w + 2 = (kbq k d r w + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## Row lemmas -/

theorem taplo_pred_mul (n d : ℕ) (hn : 1 ≤ n) : (n - 1) * d + d = n * d := by
  have h : n = (n - 1) + 1 := by omega
  conv_rhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]

/-- `want` of a state `q a + cc` with `cc < d` (block `s = 0`). -/
theorem taplo_want_blocks0 {k d r q cc : ℕ} {c : ℤ} (hcc : cc < d) (hsd : cc < kba k d r) :
    kwantT k d r (q * kba k d r + cc) c = taplo_wb k d r q 0 cc c := by
  have h := taplo_want_blocks (k := k) (d := d) (r := r) (q := q) (s := 0) (cc := cc) (c := c)
    hcc (by rw [Nat.zero_mul, Nat.zero_add]; exact hsd)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact h

/-- `Z d ≤ u + d` forces `s = Z - 1`. -/
theorem taplo_s_ge_top {k d r w : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h : kbZ k * d ≤ kbu k d r w + d) : kbZ k - 1 ≤ kbs k d r w := by
  by_contra hlt
  have hle : kbs k d r w ≤ kbZ k - 2 := by omega
  have h1 := Nat.mul_le_mul_right d hle
  have h2 := taplo_Z_sub_two_d (k := k) (d := d) hk
  have h3 := taplo_Z_sub_one_d (k := k) (d := d) hk
  have h4 := kbu_eq_decomp k d r w
  have h5 := kbcc_lt_d k d r w hd
  omega

/-- `Z d ≤ u + 2 d` forces `s ≥ Z - 2`. -/
theorem taplo_s_ge_low {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (h : kbZ k * d ≤ kbu k d r w + 2 * d) : kbZ k - 2 ≤ kbs k d r w := by
  have hk1 : 1 ≤ k := by omega
  by_contra hlt
  have hle : kbs k d r w ≤ kbZ k - 2 - 1 := by omega
  have h1 := Nat.mul_le_mul_right d hle
  have h0 := taplo_pred_mul (kbZ k - 2) d (by unfold kbZ; omega)
  have h2 := taplo_Z_sub_two_d (k := k) (d := d) hk1
  have h3 := taplo_Z_sub_one_d (k := k) (d := d) hk1
  have h4 := kbu_eq_decomp k d r w
  have h5 := kbcc_lt_d k d r w hd
  omega

/-- Rows `P3`, `P5`: `q + 2 ≤ Z`, `q` even, `c = -1`, `u + d < a`. -/
theorem taplo_P35 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hw : w < kQb k d r) (hq2 : kbq k d r w + 2 ≤ kbZ k) (hpar : kbq k d r w % 2 = 0)
    (hud : kbu k d r w + d < kba k d r) : kTightAt k d r w (-1) KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  obtain ⟨hb, -, -, -, -⟩ := taplo_ap_nowrap hk1 hd hud
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [taplo_tight_Ap_neg hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  have hx : kxE k d r (w + kbb k d r) = 0 := by
    have h := kxE_crit_J (k := k) (d := d) (r := r) (q := kbq k d r w + 1)
      (u := (kbs k d r w + 1) * d + kbcc k d r w) hk1 hd hsd (by omega)
    rw [if_neg (by omega)] at h
    rw [hb]; exact h
  rw [hx, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w]
  have e1 := keps_even hpar
  have e2 := keps_odd (show (kbq k d r w + 1) % 2 = 1 by omega)
  unfold taplo_wb taplo_Ac taplo_Bc
  split_ifs <;> omega

/-- Row `P6`: `q + 3 ≤ Z`, `q` odd, `c = 1`, `u + d < a`. -/
theorem taplo_P6 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hw : w < kQb k d r) (hq2 : kbq k d r w + 2 ≤ kbZ k) (hpar : kbq k d r w % 2 = 1)
    (hud : kbu k d r w + d < kba k d r) : kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  obtain ⟨hb, -, -, -, -⟩ := taplo_ap_nowrap hk1 hd hud
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [taplo_tight_Ap_one hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  have hx : kxE k d r (w + kbb k d r) = 1 := by
    have h := kxE_crit_J (k := k) (d := d) (r := r) (q := kbq k d r w + 1)
      (u := (kbs k d r w + 1) * d + kbcc k d r w) hk1 hd hsd (by omega)
    rw [if_pos (by omega)] at h
    rw [hb]; exact h
  rw [hx, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w]
  have e1 := keps_odd hpar
  have e2 := keps_even (show (kbq k d r w + 1) % 2 = 0 by omega)
  unfold taplo_wb taplo_Ac taplo_Bc
  split_ifs <;> omega

/-- Row `P2`: `q + 2 ≤ Z`, `q` even, `c = 1`, `u ≥ (Z-1) d`. -/
theorem taplo_P2 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hw : w < kQb k d r) (hq2 : kbq k d r w + 2 ≤ kbZ k) (hpar : kbq k d r w % 2 = 0)
    (hu : kbZ k * d ≤ kbu k d r w + d) : kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  have hm : kbm d r = d - r := rfl
  have ham := taplo_kba_add_kbm (k := k) (d := d) (r := r) hk1 hr
  have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hwrap : kba k d r ≤ kbu k d r w + d := by omega
  have hb := taplo_ap_wrap_eq hk1 hwrap
  have hs := taplo_s_ge_top hk1 hd hu
  have hda : d ≤ kba k d r := by
    have := Nat.le_mul_of_pos_left d (show 0 < 2 * k - 1 by omega)
    unfold kba; omega
  have hcc' : kbu k d r w + d - kba k d r < d := by omega
  rw [taplo_tight_Ap_one hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  have hx : kxE k d r (w + kbb k d r) = 1 := by
    rw [hb]
    by_cases hqZ : kbq k d r w + 2 = kbZ k
    · have h := kxE_crit_D2k (k := k) (d := d) (r := r) (s := 0)
        (c := kbu k d r w + d - kba k d r) hk1 hd hr hmr hcc' (by omega)
      rw [if_pos (by omega)] at h
      rw [Nat.zero_mul, Nat.zero_add] at h
      rw [hqZ]; exact h
    · have h := kxE_crit_J (k := k) (d := d) (r := r) (q := kbq k d r w + 2)
        (u := kbu k d r w + d - kba k d r) hk1 hd (by omega) (by omega)
      rw [if_pos (by omega)] at h
      exact h
  rw [hx, hb, taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w]
  have hcc := kbcc_lt_d k d r w hd
  unfold taplo_wb taplo_Ac taplo_Bc
  split_ifs <;> omega

/-- Row `P10`: `q + 3 ≤ Z`, `q` odd, `c = -1`, `u ≥ (Z-1) d`. -/
theorem taplo_P10 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hw : w < kQb k d r) (hq3 : kbq k d r w + 3 ≤ kbZ k) (hpar : kbq k d r w % 2 = 1)
    (hu : kbZ k * d ≤ kbu k d r w + d) : kTightAt k d r w (-1) KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  have hm : kbm d r = d - r := rfl
  have ham := taplo_kba_add_kbm (k := k) (d := d) (r := r) hk1 hr
  have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
  have hwrap : kba k d r ≤ kbu k d r w + d := by omega
  have hb := taplo_ap_wrap_eq hk1 hwrap
  have hs := taplo_s_ge_top hk1 hd hu
  have hda : d ≤ kba k d r := by
    have := Nat.le_mul_of_pos_left d (show 0 < 2 * k - 1 by omega)
    unfold kba; omega
  have hcc' : kbu k d r w + d - kba k d r < d := by omega
  rw [taplo_tight_Ap_neg hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  have hx : kxE k d r (w + kbb k d r) = 0 := by
    rw [hb]
    have h := kxE_crit_J (k := k) (d := d) (r := r) (q := kbq k d r w + 2)
      (u := kbu k d r w + d - kba k d r) hk1 hd (by omega) (by omega)
    rw [if_neg (by omega)] at h
    exact h
  rw [hx, hb, taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w]
  have hcc := kbcc_lt_d k d r w hd
  unfold taplo_wb taplo_Ac taplo_Bc
  split_ifs <;> omega

/-- Row `P7`: `q + 1 = Z`, `c = 1`, `u + 2 r < a`. -/
theorem taplo_P7 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hw : w < kQb k d r) (hq1 : kbq k d r w + 1 = kbZ k)
    (hu2 : kbu k d r w + 2 * r < kba k d r) : kTightAt k d r w 1 KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hsle := taplo_s_le (k := k) (d := d) (r := r) hk1 hd hr w
  have ha1 : (kbZ k - 1) * d + r = kba k d r := kba_eq_Zm1
  have ha2 := kba_eq_Zm2 (k := k) (d := d) (r := r) hk1
  have hs : kbs k d r w ≤ kbZ k - 2 := by
    by_contra hne
    have hs1 : kbs k d r w = kbZ k - 1 := by omega
    have hd2 := hdec
    rw [hs1] at hd2
    omega
  have F7 : kbs k d r w ≠ kbZ k - 2 ∨ kbcc k d r w + r < d := by
    by_cases hs2 : kbs k d r w = kbZ k - 2
    · right
      have hd2 := hdec
      rw [hs2] at hd2
      omega
    · exact Or.inl hs2
  have e1 := keps_odd (show kbq k d r w % 2 = 1 by omega)
  rw [taplo_tight_Ap_one hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  by_cases hud : kbu k d r w + d < kba k d r
  · obtain ⟨hb, -, -, -, -⟩ := taplo_ap_nowrap hk1 hd hud
    have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hx : kxE k d r (w + kbb k d r) =
        if kbs k d r w + 1 ≤ 2 * k - 2 ∧ d - r ≤ kbcc k d r w then 1 else 0 := by
      have h := kxE_crit_D2k (k := k) (d := d) (r := r) (s := kbs k d r w + 1)
        (c := kbcc k d r w) hk1 hd hr hmr hcc hsd
      rw [hb, hq1]; exact h
    rw [hx, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w]
    have hpz : (kbq k d r w + 1) % 2 = 0 := by omega
    have hfar : taplo_wb k d r (kbq k d r w + 1) (kbs k d r w + 1) (kbcc k d r w) (-1) = 0 := by
      have hA : ¬ taplo_Ac k d r (kbq k d r w + 1) (kbs k d r w + 1) (kbcc k d r w) (-1) := by
        unfold taplo_Ac; omega
      have hB : ¬ taplo_Bc k d r (kbq k d r w + 1) (kbs k d r w + 1) (kbcc k d r w) (-1) := by
        unfold taplo_Bc
        rintro ⟨-, -, -, -, -, h6 | h6⟩
        · exact absurd h6.2 (by norm_num)
        · omega
      unfold taplo_wb; rw [if_neg hA, if_neg hB]
    rw [hfar]
    by_cases hcr : kbcc k d r w + r < d
    · have hA : taplo_Ac k d r (kbq k d r w) (kbs k d r w) (kbcc k d r w) 1 :=
        ⟨by omega, by omega, by omega, hcr, e1.symm⟩
      unfold taplo_wb; rw [if_pos hA]
      split_ifs <;> omega
    · have hxc : kbs k d r w + 1 ≤ 2 * k - 2 ∧ d - r ≤ kbcc k d r w := ⟨by omega, by omega⟩
      rw [if_pos hxc]
      unfold taplo_wb
      split_ifs <;> omega
  · have hwrap : kba k d r ≤ kbu k d r w + d := by omega
    have hb := taplo_ap_wrap_eq hk1 hwrap
    have hcases := taplo_wrap_cases hk1 hd hr hwrap
    have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
    have hcc' : kbu k d r w + d - kba k d r < d := by omega
    have h2d : 2 * d ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
    have hx : kxE k d r (w + kbb k d r) = 0 := by
      have h := kxE_crit_D2k1 (k := k) (d := d) (r := r) (s := 0)
        (c := kbu k d r w + d - kba k d r) hk1 hd hr hmr hcc' (by omega)
      rw [Nat.zero_mul, Nat.zero_add] at h
      rw [hb, show kbq k d r w + 2 = 2 * k + 1 by omega]; exact h
    have hda : d ≤ kba k d r := by
      have := Nat.le_mul_of_pos_left d (show 0 < 2 * k - 1 by omega)
      unfold kba; omega
    rw [hx, hb, taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w]
    unfold taplo_wb taplo_Ac taplo_Bc
    split_ifs <;> omega

/-- Row `P11`: `q + 1 = Z`, `c = -1`, `u ≥ (Z-2) d`. -/
theorem taplo_P11 {k d r w : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hw : w < kQb k d r) (hq1 : kbq k d r w + 1 = kbZ k)
    (hu : kbZ k * d ≤ kbu k d r w + 2 * d) : kTightAt k d r w (-1) KMove.Ap := by
  have hk1 : 1 ≤ k := by omega
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  have hcc := kbcc_lt_d k d r w hd
  have hdec := kbu_eq_decomp k d r w
  have hs := taplo_s_ge_low hk hd hu
  have e1 := keps_odd (show kbq k d r w % 2 = 1 by omega)
  rw [taplo_tight_Ap_neg hk1 hd hw (taplo_w_add_b_lt_Qb hk hd hr (by omega))]
  by_cases hud : kbu k d r w + d < kba k d r
  · obtain ⟨hb, -, -, -, -⟩ := taplo_ap_nowrap hk1 hd hud
    have hsd : (kbs k d r w + 1) * d + kbcc k d r w < kba k d r := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hx : kxE k d r (w + kbb k d r) =
        if kbs k d r w + 1 ≤ 2 * k - 2 ∧ d - r ≤ kbcc k d r w then 1 else 0 := by
      have h := kxE_crit_D2k (k := k) (d := d) (r := r) (s := kbs k d r w + 1)
        (c := kbcc k d r w) hk1 hd hr hmr hcc hsd
      rw [hb, hq1]; exact h
    rw [hx, hb, taplo_want_blocks hcc hsd, taplo_kwantT_w]
    unfold taplo_wb taplo_Ac taplo_Bc
    split_ifs <;> omega
  · have hwrap : kba k d r ≤ kbu k d r w + d := by omega
    have hb := taplo_ap_wrap_eq hk1 hwrap
    have hua := kbu_lt_kba (k := k) (d := d) (r := r) (w := w) hk1 hd
    have hcc' : kbu k d r w + d - kba k d r < d := by omega
    have h2d : 2 * d ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
    have hx : kxE k d r (w + kbb k d r) = 0 := by
      have h := kxE_crit_D2k1 (k := k) (d := d) (r := r) (s := 0)
        (c := kbu k d r w + d - kba k d r) hk1 hd hr hmr hcc' (by omega)
      rw [Nat.zero_mul, Nat.zero_add] at h
      rw [hb, show kbq k d r w + 2 = 2 * k + 1 by omega]; exact h
    have hda : d ≤ kba k d r := by
      have := Nat.le_mul_of_pos_left d (show 0 < 2 * k - 1 by omega)
      unfold kba; omega
    rw [hx, hb, taplo_want_blocks0 (k := k) (r := r) hcc' (by omega), taplo_kwantT_w]
    unfold taplo_wb taplo_Ac taplo_Bc
    split_ifs <;> omega

/-! ## Coverage and the branch theorem -/

theorem kTight_ApLo {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d) :
    ∀ w, w < kQb k d r → ∀ c : ℤ, c = 1 ∨ c = -1 →
      ¬ kSRowT k d r w c → ¬ kPBpT k d r w c → kbq k d r w < kbZ k →
      kTightAt k d r w c KMove.Ap := by
  intro w hw c hc hS hP hq
  have hZ : kbZ k = 2 * k := rfl
  have hka : kba k d r = (2 * k - 1) * d + r := rfl
  rcases hc with rfl | rfl
  · have hS1 : ¬ kS1T k d r w 1 := fun h => hS (Or.inl h)
    have hS5 : ¬ kS5T k d r w 1 := fun h =>
      hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hS6 : ¬ kS6T k d r w 1 := fun h =>
      hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hP1 : ¬ kP1T k d r w 1 := fun h => hP (Or.inl h)
    have hP8 : ¬ kP8T k d r w 1 := fun h => hP (Or.inr (Or.inr (Or.inl h)))
    unfold kS1T at hS1
    unfold kS5T at hS5
    unfold kS6T at hS6
    unfold kP1T at hP1
    unfold kP8T at hP8
    by_cases hpar : kbq k d r w % 2 = 0
    · exact taplo_P2 hk hd hr hmr hw (by omega) hpar (by omega)
    · by_cases hq1 : kbq k d r w + 1 = kbZ k
      · exact taplo_P7 hk hd hr hmr hw hq1 (by omega)
      · exact taplo_P6 hk hd hr hw (by omega) (by omega) (by omega)
  · have hS2a : ¬ kS2aT k d r w (-1) := fun h => hS (Or.inr (Or.inl h))
    have hS2b : ¬ kS2bT k d r w (-1) := fun h => hS (Or.inr (Or.inr (Or.inl h)))
    have hS3 : ¬ kS3T k d r w (-1) := fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hS4 : ¬ kS4T k d r w (-1) := fun h =>
      hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hP4 : ¬ kP4T k d r w (-1) := fun h => hP (Or.inr (Or.inl h))
    have hP9 : ¬ kP9T k d r w (-1) := fun h => hP (Or.inr (Or.inr (Or.inr (Or.inl h))))
    unfold kS2aT at hS2a
    unfold kS2bT at hS2b
    unfold kS3T at hS3
    unfold kS4T at hS4
    unfold kP4T at hP4
    unfold kP9T at hP9
    by_cases hpar : kbq k d r w % 2 = 0
    · exact taplo_P35 hk hd hr hw (by omega) hpar (by omega)
    · by_cases hq1 : kbq k d r w + 1 = kbZ k
      · exact taplo_P11 hk hd hr hmr hw hq1 (by omega)
      · exact taplo_P10 hk hd hr hw (by omega) (by omega) (by omega)

end Leaper
