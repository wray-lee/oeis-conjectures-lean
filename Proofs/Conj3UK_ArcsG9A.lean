import Proofs.Conj3UK_Arcs
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: G9 (Lemmas 5.0-5.3)

Lemmas 5.0-5.3 for `Z_A(j,l)`:
* Lemma 5.0: coordinate criteria for `kxE` (J, D, R regions) and `kyE` (J, D, R regions, non-wrap);
* Lemma 5.1: `kxE = 0` on every x-boundary slot;
* Lemma 5.2: `kyE = 1` on y-boundary slots iff the source is `w` or `w + a`;
* Lemma 5.3 (G9): for `Z_A(j,l)`, `w = kcellA k d r (2k-1) j l`,
  `(G9x)` every crossing x-slot with `kxE u = 1` is impossible, and
  `(G9y)` a crossing y-slot has `kyE u = 1 ↔ (u = w ∨ u = w + a)`.
-/

namespace Leaper

/-! ## Basic parameter identities -/

theorem k_a_eq_U0_Delta {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    (2 * k * d - r) + (2 * r - d) = (2 * k - 1) * d + r := by
  have h1 : 2 * k * d = (2 * k - 1) * d + d :=
    n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  omega

theorem k_4k1_d_eq {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    (4 * k - 1) * d = ((2 * k - 1) * d + r) + (2 * k * d - r) := by
  have h := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk hr hmr
  have h4 : 4 * k - 1 = (2 * k - 1) + 2 * k := by omega
  rw [h4, Nat.add_mul]
  omega

theorem k_n_eq_4k1a {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    4 * k * (2 * k * d + r) - d =
      (4 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) := by
  have h4 := k_4k1_d_eq (k := k) (d := d) (r := r) hk hr hmr
  have hn := k_n_eq (k := k) (d := d) (r := r) hk
  rw [hn, h4]
  ring

theorem k_E0_eq_U0 {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d =
      (2 * k + 1) * ((2 * k - 1) * d + r) + (2 * k * d - r) := by
  have h4 := k_4k1_d_eq (k := k) (d := d) (r := r) hk hr hmr
  rw [h4]
  ring

/-! ## Parity of truncated subtraction -/

theorem k_par_sub_add {a b : ℕ} (hb : b ≤ a) : (a - b) % 2 = (a + b) % 2 := by
  have h : a - b + b = a := Nat.sub_add_cancel hb
  have h1 : a + b = (a - b) + 2 * b := by omega
  rw [h1, Nat.add_mul_mod_self_left]

theorem k_par_sub_even {a b : ℕ} (hb : b ≤ a) (ha : a % 2 = 0) :
    (a - b) % 2 = 1 ↔ (b + 1) % 2 = 0 := by
  rw [k_par_sub_add hb]
  have h2 : (a + b) % 2 = b % 2 := by
    have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
    rw [h, ha]
    omega
  rw [h2]
  omega


theorem k_par_sub_odd {a b : ℕ} (hb : b ≤ a) (ha : a % 2 = 1) :
    (a - b) % 2 = 1 ↔ b % 2 = 0 := by
  rw [k_par_sub_add hb]
  have h2 : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  rw [h2, ha]
  omega

/-! ## Lemma 5.0(a): `kxE` in the reflected region (quotient) -/

theorem k_x_repr_quot {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hv : q * ((2 * k - 1) * d + r) + u < 4 * k * (2 * k * d + r) - d) :
    (4 * k * (2 * k * d + r) - d - 1 - (q * ((2 * k - 1) * d + r) + u)) /
        ((2 * k - 1) * d + r) =
      if 2 * k * d - r ≤ u then 4 * k - q else 4 * k + 1 - q := by
  set a := (2 * k - 1) * d + r with ha
  set U0 := 2 * k * d - r with hU0
  have haU : a = U0 + (2 * r - d) := by
    rw [ha, hU0]; exact (k_a_eq_U0_Delta hk hr hmr).symm
  have hn' : 4 * k * (2 * k * d + r) - d = (4 * k + 1) * a + U0 := by
    rw [ha, hU0]; exact k_n_eq_4k1a hk hr hmr
  have ha0 : 0 < a := k_cell_a_pos hk hd
  have hU0lt : U0 < a := by
    have h1 : a = U0 + (2 * r - d) := by rw [ha, hU0]; exact (k_a_eq_U0_Delta hk hr hmr).symm
    omega
  have h4k1 : (4 * k + 1) * a = 4 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
  have h4k2 : (4 * k + 2) * a = (4 * k + 1) * a + a := by
    rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  by_cases hU : U0 ≤ u
  · rw [if_pos hU]
    have hqle : q ≤ 4 * k := by
      by_contra hgt
      have hle : 4 * k + 1 ≤ q := by omega
      have hm : (4 * k + 1) * a ≤ q * a := Nat.mul_le_mul_right a hle
      omega
    set dq := 4 * k - q with hdq
    have hR : a + U0 - 1 - u < a := by omega
    have hq1 : q * a + dq * a = 4 * k * a := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hsum : q * a + u + (dq * a + (a + U0 - 1 - u)) = (4 * k + 1) * a + U0 - 1 := by
      omega
    have hsub : 4 * k * (2 * k * d + r) - d - 1 - (q * a + u) =
        dq * a + (a + U0 - 1 - u) := by
      rw [hn']
      omega
    rw [hsub, div_mul_add dq a _ ha0 hR]
  · rw [if_neg hU]
    have huU0 : u < U0 := by omega
    have hqle : q ≤ 4 * k + 1 := by
      by_contra hgt
      have hle : 4 * k + 2 ≤ q := by omega
      have hm : (4 * k + 2) * a ≤ q * a := Nat.mul_le_mul_right a hle
      omega
    set dq := 4 * k + 1 - q with hdq
    have hR : U0 - 1 - u < a := by omega
    have hq1 : q * a + dq * a = (4 * k + 1) * a := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hsum : q * a + u + (dq * a + (U0 - 1 - u)) = (4 * k + 1) * a + U0 - 1 := by
      omega
    have hsub : 4 * k * (2 * k * d + r) - d - 1 - (q * a + u) = dq * a + (U0 - 1 - u) := by
      rw [hn']
      omega
    rw [hsub, div_mul_add dq a _ ha0 hR]

/-- Lemma 5.0(a), `J` region. -/
theorem kxE_crit_J {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hu : u < (2 * k - 1) * d + r) (hq : q ≤ 2 * k - 1) :
    kxE k d r (q * ((2 * k - 1) * d + r) + u) = if q % 2 = 0 then 1 else 0 :=
  kxE_L_blk (by omega) hu

/-- Lemma 5.0(a), `D` region, `q = 2k`. -/
theorem kxE_crit_D2k {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r) :
    kxE k d r (2 * k * ((2 * k - 1) * d + r) + (s * d + c)) =
      if s ≤ 2 * k - 2 ∧ d - r ≤ c then 1 else 0 := by
  have hlt1 : s * d < (2 * k - 1) * d + r := by omega
  have hlt2 : (2 * k - 1) * d + r ≤ (4 * k - 1) * d := by
    have h4 : 4 * k - 1 = (2 * k - 1) + 2 * k := by omega
    rw [h4, Nat.add_mul]
    have : r ≤ 2 * k * d := by
      have h : d ≤ 2 * k * d := by
        have h1 : 1 * d ≤ (2 * k) * d := Nat.mul_le_mul_right d (by omega)
        simpa using h1
      omega
    omega
  have hlt3 : s * d < (4 * k - 1) * d := lt_of_lt_of_le hlt1 hlt2
  have hlt4 : d * s < d * (4 * k - 1) := by
    rw [Nat.mul_comm d s, Nat.mul_comm d (4 * k - 1)]; exact hlt3
  have hslt : s < 4 * k - 1 := Nat.lt_of_mul_lt_mul_left hlt4
  have hform := kxE_D_form (k := k) (d := d) (r := r) (q := s) (i := c) hk hd hr hmr
    hslt hc
  have hass : 2 * k * ((2 * k - 1) * d + r) + (s * d + c) =
      2 * k * ((2 * k - 1) * d + r) + s * d + c := (Nat.add_assoc _ _ _).symm
  rw [hass, hform]
  by_cases h : s ≤ 2 * k - 2 ∧ d - r ≤ c
  · rw [if_pos h, if_pos (by omega : s + 1 ≤ 2 * k - 1 ∧ d - r ≤ c)]
  · rw [if_neg h, if_neg (by omega : ¬ (s + 1 ≤ 2 * k - 1 ∧ d - r ≤ c))]

/-- Lemma 5.0(a), `D` region, `q = 2k+1` (`u < U0`): value `0`. -/
theorem kxE_crit_D2k1 {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < 2 * k * d - r) :
    kxE k d r ((2 * k + 1) * ((2 * k - 1) * d + r) + (s * d + c)) = 0 := by
  set a := (2 * k - 1) * d + r with ha
  set U0 := 2 * k * d - r with hU0
  set J := 2 * k * a with hJ
  set E0 := J + (4 * k - 1) * d with hE0
  have h4 := k_4k1_d_eq (k := k) (d := d) (r := r) hk hr hmr
  have h2 : (2 * k + 1) * a + (s * d + c) < E0 := by
    have h1 : (2 * k + 1) * a = 2 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h1 : J ≤ (2 * k + 1) * a + (s * d + c) := by
    have h1' : (2 * k + 1) * a = 2 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hxj := kxE_of_D (k := k) (d := d) (r := r) (v := (2 * k + 1) * a + (s * d + c)) h1 h2
  have hvJ : (2 * k + 1) * a + (s * d + c) - J = a + (s * d + c) := by
    have h1' : (2 * k + 1) * a = 2 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hxj, hvJ]
  have hdiv : 2 * k - 1 ≤ (a + (s * d + c)) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have ha' : a = (2 * k - 1) * d + r := rfl
    have hd' : d * (2 * k - 1) = (2 * k - 1) * d := Nat.mul_comm _ _
    omega
  rw [if_neg (by omega : ¬ ((a + (s * d + c)) / d + 1 ≤ 2 * k - 1 ∧
    d - r ≤ (a + (s * d + c)) % d))]

/-- Lemma 5.0(a), `R` region: `kxE v = [q + C even]`, `C = [u ≥ U0]`. -/
theorem kxE_crit_R {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hv : q * ((2 * k - 1) * d + r) + u < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + u) :
    kxE k d r (q * ((2 * k - 1) * d + r) + u) =
      if (q + (if 2 * k * d - r ≤ u then 1 else 0)) % 2 = 0 then 1 else 0 := by
  rw [kxE_of_R hk hd hE hv, k_x_repr_quot hk hd hr hmr hu hv]
  set a := (2 * k - 1) * d + r with ha
  set U0 := 2 * k * d - r with hU0
  have hv' : q * a + u < 4 * k * (2 * k * d + r) - d := hv
  have hn' : 4 * k * (2 * k * d + r) - d = (4 * k + 1) * a + U0 := by
    rw [ha, hU0]; exact k_n_eq_4k1a hk hr hmr
  rw [hn'] at hv'
  have hU0lt : U0 < a := by
    have h1 : a = U0 + (2 * r - d) := by rw [ha, hU0]; exact (k_a_eq_U0_Delta hk hr hmr).symm
    omega
  have h4k1 : (4 * k + 1) * a = 4 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
  have h4k2 : (4 * k + 2) * a = (4 * k + 1) * a + a := by
    rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  by_cases hU : U0 ≤ u
  · rw [if_pos hU, if_pos hU]
    have hqle : q ≤ 4 * k := by
      by_contra hgt
      have hle : 4 * k + 1 ≤ q := by omega
      have hm : (4 * k + 1) * a ≤ q * a := Nat.mul_le_mul_right a hle
      omega
    have hpar := k_par_sub_even (a := 4 * k) (b := q) hqle (by omega : (4 * k) % 2 = 0)
    by_cases h : (4 * k - q) % 2 = 1
    · rw [if_pos h, if_pos (hpar.mp h)]
    · rw [if_neg h, if_neg (fun hc => h (hpar.mpr hc))]
  · rw [if_neg hU, if_neg hU]
    have hqle : q ≤ 4 * k + 1 := by
      by_contra hgt
      have hle : 4 * k + 2 ≤ q := by omega
      have hm : (4 * k + 2) * a ≤ q * a := Nat.mul_le_mul_right a hle
      omega
    have hpar := k_par_sub_odd (a := 4 * k + 1) (b := q) hqle (by omega : (4 * k + 1) % 2 = 1)
    simp only [Nat.add_zero]
    by_cases h : (4 * k + 1 - q) % 2 = 1
    · rw [if_pos h, if_pos (hpar.mp h)]
    · rw [if_neg h, if_neg (fun hc => h (hpar.mpr hc))]


/-! ## Lemma 5.0(b): `kyE` in the `J`, `D`, `R` regions -/

/-- Quotient of `q a + u` by `b` for `q ≤ 2k-1`: `q - [u < q d]`. -/
theorem k_div_b_le {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q ≤ 2 * k - 1) (hu : u < (2 * k - 1) * d + r) :
    (q * ((2 * k - 1) * d + r) + u) / (2 * k * d + r) =
      q - (if u < q * d then 1 else 0) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk
  have hb0 : 0 < b := k_cell_b_pos hk hd
  have hu' : u < a := hu
  by_cases hlt : u < q * d
  · rw [if_pos hlt]
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0] at hlt; simp at hlt
    have hq' : q = (q - 1) + 1 := by omega
    have hmul : q * a = (q - 1) * a + a := by
      conv_lhs => rw [hq']
      rw [Nat.add_mul, Nat.one_mul]
    have hbmul : q * b = (q - 1) * b + b := by
      conv_lhs => rw [hq']
      rw [Nat.add_mul, Nat.one_mul]
    have hdesc : (q - 1) * b = (q - 1) * a + (q - 1) * d := by rw [hbd, Nat.mul_add]
    have hqd_le_a : (q - 1) * d ≤ a := by
      have hle : q - 1 ≤ 2 * k - 2 := by omega
      have h1 : (q - 1) * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d hle
      have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [ha]; omega
    have hb_eq : q * b = q * a + q * d := by rw [hbd, Nat.mul_add]
    have hlo : (q - 1) * b ≤ q * a + u := by rw [hdesc, hmul]; omega
    have hhi : q * a + u < q * b := by
      rw [hb_eq]; omega
    have hq'' : q - 1 + 1 = q := by omega
    have hdiv : (q * a + u) / b = q - 1 := Nat.div_eq_of_lt_le hlo (by rw [hq'']; exact hhi)
    rw [hdiv]
  · rw [if_neg hlt]
    have hge : q * d ≤ u := by omega
    have hval : q * a + u = q * b + (u - q * d) := by
      have h1 : q * b = q * a + q * d := by rw [hbd, Nat.mul_add]
      omega
    have hwlt : u - q * d < b := by
      have h1 : a ≤ b := by omega
      omega
    rw [hval, div_mul_add q b (u - q * d) hb0 hwlt, Nat.sub_zero]

/-- Lemma 5.0(b), `J` region. -/
theorem kyE_crit_J {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r) (hq : q ≤ 2 * k - 1) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) =
      if q % 2 = 0 then (if q ≤ s then 1 else 0) else (if s < q then 1 else 0) := by
  set a := (2 * k - 1) * d + r with ha
  have ha0 : 0 < a := k_cell_a_pos hk hd
  have hltJ : q * a + (s * d + c) < 2 * k * a := by
    have hm : (q + 1) * a ≤ 2 * k * a := Nat.mul_le_mul_right a (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hstmt : q * ((2 * k - 1) * d + r) + (s * d + c) = q * a + (s * d + c) := by rw [ha]
  rw [hstmt, kyE_of_lt_J hltJ, k_div_b_le (k := k) (d := d) (r := r) (q := q) (u := s * d + c)
    hk hd hr hmr hq (by rw [← ha]; exact hu)]
  have cmp : s * d + c < q * d ↔ s < q := by
    constructor
    · intro h; by_contra hge; have : q ≤ s := by omega
      have h1 := Nat.mul_le_mul_right d this
      omega
    · intro h; have h1 : s + 1 ≤ q := by omega
      have h2 := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  by_cases hflag : s * d + c < q * d
  · rw [if_pos hflag]
    have hslt : s < q := cmp.mp hflag
    by_cases hpar : q % 2 = 0
    · rw [if_pos hpar]
      have h1 : ¬ q ≤ s := by omega
      rw [if_neg h1, if_neg (by omega : ¬ (q - 1) % 2 = 0)]
    · rw [if_neg hpar]
      have hev : (q - 1) % 2 = 0 := by omega
      rw [if_pos hslt, if_pos hev]
  · rw [if_neg hflag]
    have hge : q ≤ s := by
      by_contra hlt
      exact hflag (cmp.mpr (by omega))
    by_cases hpar : q % 2 = 0
    · rw [if_pos hpar]
      rw [if_pos hge, Nat.sub_zero, if_pos hpar]
    · rw [if_neg hpar]
      have hns : ¬ s < q := by omega
      rw [if_neg hns, Nat.sub_zero, if_neg hpar]

/-- `s ≤ 2k-1` from `s d + c < a = (2k-1)d + r`. -/
theorem k_s_le_of_u_lt_a {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r) : s ≤ 2 * k - 1 := by
  by_contra hgt
  have hle : 2 * k ≤ s := by omega
  have h1 : (2 * k) * d ≤ s * d := Nat.mul_le_mul_right d hle
  have h2 : (2 * k) * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  omega

/-- Lemma 5.0(b), `D` region, `q = 2k`. -/
theorem kyE_crit_D2k {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + (s * d + c)) =
      if (s ≤ 2 * k - 2 ∧ c < d - r) ∨ s = 2 * k - 1 then 1 else 0 := by
  have hsle := k_s_le_of_u_lt_a hk hd hr hc hu
  have hlt1 : s * d < (2 * k - 1) * d + r := by omega
  have hlt2 : (2 * k - 1) * d + r ≤ (4 * k - 1) * d := by
    have h4 : 4 * k - 1 = (2 * k - 1) + 2 * k := by omega
    rw [h4, Nat.add_mul]
    have : r ≤ 2 * k * d := by
      have h : d ≤ 2 * k * d := by
        have h1 : 1 * d ≤ (2 * k) * d := Nat.mul_le_mul_right d (by omega)
        simpa using h1
      have h1 : 1 * d ≤ (2 * k) * d := Nat.mul_le_mul_right d (by omega)
      omega
    omega
  have hlt3 : s * d < (4 * k - 1) * d := lt_of_lt_of_le hlt1 hlt2
  have hlt4 : d * s < d * (4 * k - 1) := by
    rw [Nat.mul_comm d s, Nat.mul_comm d (4 * k - 1)]; exact hlt3
  have hslt : s < 4 * k - 1 := Nat.lt_of_mul_lt_mul_left hlt4
  have hform := kyE_D_form (k := k) (d := d) (r := r) (q := s) (i := c) hk hd hr hmr hslt hc
  have hass : 2 * k * ((2 * k - 1) * d + r) + (s * d + c) =
      2 * k * ((2 * k - 1) * d + r) + s * d + c := (Nat.add_assoc _ _ _).symm
  rw [hass, hform]
  by_cases h : (s ≤ 2 * k - 2 ∧ c < d - r) ∨ s = 2 * k - 1
  · rw [if_pos h]
    rcases h with ⟨hs, hc'⟩ | hs
    · rw [if_pos (by omega : s + 1 ≤ 2 * k - 1), if_pos hc']
    · rw [if_neg (by omega : ¬ s + 1 ≤ 2 * k - 1)]
  · rw [if_neg h]
    by_cases h1 : s + 1 ≤ 2 * k - 1
    · rw [if_pos h1]
      have hnc : ¬ c < d - r := by omega
      rw [if_neg hnc]
    · exfalso
      apply h
      omega

/-- Lemma 5.0(b), `D` region, `q = 2k+1` (`u < U0`): value `1`. -/
theorem kyE_crit_D2k1 {k d r u q : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < 2 * k * d - r) (hq : q = 2 * k + 1) :
    kyE k d r (q * ((2 * k - 1) * d + r) + u) = 1 := by
  set a := (2 * k - 1) * d + r with ha
  set J := 2 * k * a with hJ
  set E0 := J + (4 * k - 1) * d with hE0
  have hE0' : E0 = (2 * k + 1) * a + (2 * k * d - r) := by
    rw [hE0, hJ, ha]; exact k_E0_eq_U0 hk hr hmr
  have h1 : J ≤ q * a + u := by
    have h11 : q * a = 2 * k * a + a := by rw [hq, Nat.add_mul, Nat.one_mul]
    omega
  have h2 : q * a + u < E0 := by rw [hE0', hq]; omega
  have hstmt : q * ((2 * k - 1) * d + r) + u = q * a + u := by rw [ha]
  rw [hstmt]
  have hof := kyE_of_D (k := k) (d := d) (r := r) (v := q * a + u) h1 h2
  rw [hof]
  have hvJ : q * a + u - 2 * k * a = a + u := by
    have h11 : q * a = 2 * k * a + a := by rw [hq, Nat.add_mul, Nat.one_mul]
    omega
  rw [hvJ]
  have hdiv : 2 * k - 1 ≤ (a + u) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have hd' : d * (2 * k - 1) = (2 * k - 1) * d := Nat.mul_comm _ _
    have ha' : a = (2 * k - 1) * d + r := rfl
    omega
  rw [if_neg (by omega : ¬ (a + u) / d + 1 ≤ 2 * k - 1)]

/-! ### Reflection `y`-coordinates and the `R` region -/

/-- `z = u + 2r + 1` in `(I4)` for the `y`-reflection. -/
def kMbZ (r u : ℕ) : ℕ := u + 2 * r + 1
/-- Carry `C = [a < z]` in `(I4)` for the `y`-reflection. -/
def kMbC (k d r u : ℕ) : ℕ := if (2 * k - 1) * d + r < kMbZ r u then 1 else 0
/-- Quotient `qb = 4k - q - C` of the reflected vertex. -/
def kMbQ (k d r q u : ℕ) : ℕ := 4 * k - q - kMbC k d r u
/-- Remainder `ub = (1+C) a - z` of the reflected vertex. -/
def kMbU (k d r u : ℕ) : ℕ := (1 + kMbC k d r u) * ((2 * k - 1) * d + r) - kMbZ r u

/-- Reflection formula `(I4)` for the `y`-reflection: `n - 1 - v - b = qb a + ub`. -/
theorem k_Mb_form {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d) :
    kMbQ k d r q u ≤ 4 * k ∧ kMbU k d r u < (2 * k - 1) * d + r ∧
      4 * k * (2 * k * d + r) - d - 1 - (q * ((2 * k - 1) * d + r) + u) - (2 * k * d + r) =
        kMbQ k d r q u * ((2 * k - 1) * d + r) + kMbU k d r u := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [hb, ha]; exact k_b_def k d r hk
  have hn' : 4 * k * b - d = (4 * k + 1) * a + (2 * k * d - r) := by
    rw [hb, ha]; exact k_n_eq_4k1a hk hr hmr
  have hvb' : q * a + u + b < (4 * k + 1) * a + (2 * k * d - r) := by
    rw [hn'] at hvb; exact hvb
  have hq_le : q ≤ 4 * k := by
    by_contra hgt
    have hle : 4 * k + 1 ≤ q := by omega
    have hm : (4 * k + 1) * a ≤ q * a := Nat.mul_le_mul_right a hle
    omega
  have hq1 : q ≤ 4 * k + 1 := by omega
  have hdist : (4 * k + 1 - q) * a + q * a = (4 * k + 1) * a := by
    rw [← Nat.add_mul]; congr 1; omega
  have hWdef : 4 * k * b - d - 1 - (q * a + u) - b =
      (4 * k + 1) * a + (2 * k * d - r) - 1 - (q * a + u) - b := by rw [hn']
  have hzval : kMbZ r u = u + 2 * r + 1 := rfl
  have hkey : (4 * k + 1 - q) * a =
      kMbZ r u + (4 * k * b - d - 1 - (q * a + u) - b) := by
    rw [hzval, hWdef]; omega
  have hz2a : kMbZ r u ≤ 2 * a := by
    have hp := k_pred_d_ge (k := k) (d := d) hk
    rw [hzval, ha]; omega
  by_cases hC : a < kMbZ r u
  · have hC1 : kMbC k d r u = 1 := by
      unfold kMbC; rw [ha] at hC; exact if_pos hC
    have hqb_eq : kMbQ k d r q u = 4 * k - q - 1 := by unfold kMbQ; rw [hC1]
    have hub_eq : kMbU k d r u = 2 * a - kMbZ r u := by
      unfold kMbU; rw [hC1, ← ha, show 1 + 1 = 2 by omega]
    have hq_lt : q ≤ 4 * k - 1 := by
      by_contra hge
      have hqe : q = 4 * k := by omega
      have hk1 : (4 * k + 1 - q) * a = a := by
        have h1 : 4 * k + 1 - q = 1 := by omega
        rw [h1, Nat.one_mul]
      rw [hk1] at hkey
      omega
    have hprod0 : (4 * k - q - 1) * a + 2 * a = (4 * k + 1 - q) * a := by
      have h3 : 4 * k - q - 1 + 2 = 4 * k + 1 - q := by omega
      rw [← Nat.add_mul, h3]
    have hprod : (4 * k - q - 1) * a + (2 * a - kMbZ r u) = (4 * k + 1 - q) * a - kMbZ r u := by
      omega
    have hW_eq : 4 * k * b - d - 1 - (q * a + u) - b = (4 * k + 1 - q) * a - kMbZ r u := by
      omega
    have hub_lt : kMbU k d r u < a := by rw [hub_eq]; omega
    have hval : 4 * k * b - d - 1 - (q * a + u) - b = kMbQ k d r q u * a + kMbU k d r u := by
      rw [hqb_eq, hub_eq, hW_eq]; exact hprod.symm
    exact ⟨by omega, by rw [ha]; exact hub_lt, by rw [hb, ha]; exact hval⟩
  · have hC0 : kMbC k d r u = 0 := by
      unfold kMbC; rw [ha] at hC; exact if_neg hC
    have hqb_eq : kMbQ k d r q u = 4 * k - q := by unfold kMbQ; rw [hC0, Nat.sub_zero]
    have hub_eq : kMbU k d r u = a - kMbZ r u := by
      unfold kMbU; rw [hC0, ← ha]; simp
    have hzle : kMbZ r u ≤ a := by omega
    have hprod0 : (4 * k - q) * a + a = (4 * k + 1 - q) * a := by
      have h2 : 4 * k - q + 1 = 4 * k + 1 - q := by omega
      rw [← h2, Nat.add_mul, Nat.one_mul]
    have hprod : (4 * k - q) * a + (a - kMbZ r u) = (4 * k + 1 - q) * a - kMbZ r u := by omega
    have hW_eq : 4 * k * b - d - 1 - (q * a + u) - b = (4 * k + 1 - q) * a - kMbZ r u := by
      omega
    have hub_lt : kMbU k d r u < a := by rw [hub_eq]; omega
    have hval : 4 * k * b - d - 1 - (q * a + u) - b = kMbQ k d r q u * a + kMbU k d r u := by
      rw [hqb_eq, hub_eq, hW_eq]; exact hprod.symm
    exact ⟨by omega, by rw [ha]; exact hub_lt, by rw [hb, ha]; exact hval⟩

/-- Lemma 5.0(b), `R` region: `kyE v = [(qb - flag) even]`. -/
theorem kyE_crit_R {k d r q u : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : u < (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + u) :
    kyE k d r (q * ((2 * k - 1) * d + r) + u) =
      if (kMbQ k d r q u - (if kMbU k d r u < kMbQ k d r q u * d then 1 else 0)) % 2 = 0
        then 1 else 0 := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [hb, ha]; exact k_b_def k d r hk
  have hb0 : 0 < b := k_cell_b_pos hk hd
  have hMb := k_Mb_form (k := k) (d := d) (r := r) (q := q) (u := u) hk hd hr hmr hu hvb
  obtain ⟨hqb4, hub_lt, hMbval⟩ := hMb
  have hv : q * a + u < 4 * k * b - d := by
    have : q * a + u ≤ q * a + u + b := Nat.le_add_right _ _
    omega
  have hE' : 2 * k * a + (4 * k - 1) * d ≤ q * a + u := hE
  have hqge : 2 * k + 1 ≤ q := by
    by_contra hlt
    have hqle : q ≤ 2 * k := by omega
    have hmul := Nat.mul_le_mul_right a hqle
    have hm2 : (2 * k + 1) * a = 2 * k * a + a := by rw [Nat.add_mul, Nat.one_mul]
    have hE0 := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
    have h1 : (2 * k + 1) * a ≤ q * a + u := by
      have hE0' : 2 * k * a + (4 * k - 1) * d = (2 * k + 1) * a + (2 * k * d - r) := by
        rw [ha]; exact hE0
      omega
    omega
  have hqle : q ≤ 4 * k := by
    by_contra hgt
    have hle : 4 * k + 1 ≤ q := by omega
    have hm := Nat.mul_le_mul_right a hle
    have hbU : 2 * k * d - r < b := by rw [hb]; omega
    have hn' : 4 * k * b - d = (4 * k + 1) * a + (2 * k * d - r) := by
      rw [hb, ha]; exact k_n_eq_4k1a hk hr hmr
    omega
  have hqb_le : kMbQ k d r q u ≤ 2 * k - 1 := by
    unfold kMbQ kMbC; split_ifs <;> omega
  have hwbdiv : (kMbQ k d r q u * a + kMbU k d r u) / b =
      kMbQ k d r q u - (if kMbU k d r u < kMbQ k d r q u * d then 1 else 0) :=
    k_div_b_le (k := k) (d := d) (r := r) (q := kMbQ k d r q u) (u := kMbU k d r u)
      hk hd hr hmr hqb_le hub_lt
  have hMbval' : 4 * k * b - d - 1 - (q * a + u) - b = kMbQ k d r q u * a + kMbU k d r u := by
    rw [hb, ha]; exact hMbval
  have h1 : 4 * k * b - d - 1 - (q * a + u) = (kMbQ k d r q u * a + kMbU k d r u) + b := by
    rw [← hMbval']; omega
  have hky := kyE_of_R (k := k) (d := d) (r := r) hk hd hE (by
    have : 4 * k * (2 * k * d + r) - d = 4 * k * b - d := by rw [hb]
    omega)
  have hstmt : q * ((2 * k - 1) * d + r) + u = q * a + u := by rw [ha]
  have hky' : kyE k d r (q * a + u) = if (4 * k * b - d - 1 - (q * a + u)) / b % 2 = 1 then 1 else 0 := hky
  have hadd : ((kMbQ k d r q u * a + kMbU k d r u) + b) / b =
      (kMbQ k d r q u * a + kMbU k d r u) / b + 1 := Nat.add_div_right _ hb0
  rw [hstmt, hky', h1, hadd, hwbdiv]
  by_cases h : (kMbQ k d r q u - (if kMbU k d r u < kMbQ k d r q u * d then 1 else 0)) % 2 = 0
  · have hp : (kMbQ k d r q u - (if kMbU k d r u < kMbQ k d r q u * d then 1 else 0) + 1) % 2 = 1 := by
      omega
    rw [if_pos hp, if_pos h]
  · have hp : ¬ (kMbQ k d r q u - (if kMbU k d r u < kMbQ k d r q u * d then 1 else 0) + 1) % 2 = 1 := by
      omega
    rw [if_neg hp, if_neg h]


/-! ## `U0`, wrap slots and x-slots (G9x) -/

theorem k_U0_eq {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d - r = (2 * k - 1) * d + (d - r) := by
  have h : (2 * k - 1) * d + d = 2 * k * d := (n_mul_pred_add (n := 2 * k) (m := d) (by omega)).symm
  omega

theorem k_U0_le_iff {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hs : s ≤ 2 * k - 1) (hc : c < d) :
    2 * k * d - r ≤ s * d + c ↔ s = 2 * k - 1 ∧ d - r ≤ c := by
  have hU : 2 * k * d - r = (2 * k - 1) * d + (d - r) := k_U0_eq hk hr hmr
  rw [hU]
  constructor
  · intro h
    by_contra hnc
    have hnc' : ¬ (s = 2 * k - 1 ∧ d - r ≤ c) := hnc
    have h1 : s ≤ 2 * k - 2 := by
      by_contra hge
      have hs' : s = 2 * k - 1 := by omega
      rw [hs'] at h
      have hc' : d - r ≤ c := by omega
      exact hnc' ⟨hs', hc'⟩
    have h2 : s * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d h1
    have h3 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
      rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hs', hc'⟩
    have h1 : s * d = (2 * k - 1) * d := by rw [hs']
    omega

/-- If `s = 2k-1` and `c ≥ m = d - r`, the predicate is false for every `t`. -/
theorem k_kinZA_false_top {k d r j l t s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hl : l < d - r) (hj : j < 2 * k - 1)
    (hc : c < d) (hs : s ≤ 2 * k - 1) (hcl : s = 2 * k - 1) (hcm : d - r ≤ c)
    (ha : s * d + c < (2 * k - 1) * d + r) :
    ¬ kinZA k d r j l t s c := by
  have hcr : c < r := by
    rw [hcl] at ha
    have h1 : (2 * k - 1) * d + r = s * d + r := by rw [hcl]
    omega
  have hmr' : d - r < r := by omega
  have hl' : l < d := by omega
  intro h
  obtain ⟨-, -, harms⟩ := h
  unfold kArms at harms
  by_cases hjc : j ≤ k - 2
  · rw [if_pos hjc] at harms
    rcases harms with ⟨hcl', h1, h2, h3, h4⟩ | ⟨hcl', h1, h2, h3, hs2⟩
    · rw [hcl'] at hcm; omega
    · rw [hcl'] at hcr; omega
  · rw [if_neg hjc] at harms
    rcases harms with ⟨hcl', h1, h2, h3, h4, hs2⟩ | ⟨hcl', h1, h2, h3⟩
    · rw [hcl'] at hcm; omega
    · rw [hcl'] at hcr; omega

/-- `kxE` at an `x`-slot `(2t+1) a + (s d + c)` equals `1` only if `t ≥ k` and `u ≥ U0`. -/
theorem kxE_xslot {k d r t s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r)
    (hv : (2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d)
    (hE : kxE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + c)) = 1) :
    k ≤ t ∧ 2 * k * d - r ≤ s * d + c := by
  set a := (2 * k - 1) * d + r with ha
  set w := s * d + c with hw
  have hw' : w < a := hu
  by_cases ht1 : t ≤ k - 1
  · -- J region
    have hJ : (2 * t + 1) * a + w < 2 * k * a := by
      have h : (2 * t + 2) * a ≤ 2 * k * a := Nat.mul_le_mul_right a (by omega)
      have hstep : (2 * t + 2) * a = (2 * t + 1) * a + a := by
        rw [show 2 * t + 2 = (2 * t + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hx := kxE_crit_J (k := k) (d := d) (r := r) (q := 2 * t + 1) (u := w) hk hd
      (by rw [← ha]; exact hw') (by omega)
    have h0 : kxE k d r ((2 * t + 1) * a + w) = 0 := by
      rw [hx, if_neg (by omega : ¬ (2 * t + 1) % 2 = 0)]
    have : (2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + c) = (2 * t + 1) * a + w := by
      rw [ha, hw]
    rw [this, h0] at hE
    omega
  · by_cases htk : t = k
    · by_cases hU : 2 * k * d - r ≤ w
      · exact ⟨by omega, hU⟩
      · -- D region q=2k+1, u<E0: kxE=0
        have h0 := kxE_crit_D2k1 (k := k) (d := d) (r := r) (s := s) (c := c) hk hd hr hmr hc
          (by omega : s * d + c < 2 * k * d - r)
        have hy : (2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + c) =
            (2 * k + 1) * ((2 * k - 1) * d + r) + (s * d + c) := by rw [htk]
        rw [hy] at hE
        rw [hE] at h0
        omega
    · -- t ≥ k+1: R region
      have htk' : k + 1 ≤ t := by omega
      have hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
          (2 * t + 1) * ((2 * k - 1) * d + r) + w := by
        have hE0u := k_E0_eq_U0 (k := k) (d := d) (r := r) hk hr hmr
        have hle : (2 * k + 1) * a + (2 * k * d - r) ≤ (2 * t + 1) * a + w := by
          have hU0a : 2 * k * d - r < a := by
            have hh := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk hr hmr
            omega
          have h1 : (2 * k + 1) * a ≤ (2 * t + 1) * a := Nat.mul_le_mul_right a (by omega)
          have h2 : (2 * t + 1) * a = (2 * k + 1) * a + (2 * t - 2 * k) * a := by
            rw [← Nat.add_mul]; congr 1; omega
          have h3 : 1 ≤ 2 * t - 2 * k := by omega
          have h4 : a ≤ (2 * t - 2 * k) * a := by
            have := Nat.mul_le_mul_right a h3
            simpa using this
          omega
        have hE0' : 2 * k * a + (4 * k - 1) * d = (2 * k + 1) * a + (2 * k * d - r) := hE0u
        calc 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
            = 2 * k * a + (4 * k - 1) * d := by rw [ha]
          _ = (2 * k + 1) * a + (2 * k * d - r) := hE0'
          _ ≤ (2 * t + 1) * a + w := hle
          _ = (2 * t + 1) * ((2 * k - 1) * d + r) + w := by rw [ha]
      have hx := kxE_crit_R (k := k) (d := d) (r := r) (q := 2 * t + 1) (u := w) hk hd hr hmr
        (by rw [← ha]; exact hw') (by rw [← ha]; exact hv) hE0
      have hval : kxE k d r ((2 * t + 1) * ((2 * k - 1) * d + r) + (s * d + c)) =
          if ((2 * t + 1) + (if 2 * k * d - r ≤ w then 1 else 0)) % 2 = 0 then 1 else 0 := by
        rw [hw]; exact hx
      rw [hval] at hE
      by_cases hU : 2 * k * d - r ≤ w
      · rw [if_pos hU] at hE
        have hpar : ((2 * t + 1) + 1) % 2 = 0 := by omega
        rw [if_pos hpar] at hE
        exact ⟨by omega, hU⟩
      · rw [if_neg hU] at hE
        have hpar : ¬ ((2 * t + 1) + 0) % 2 = 0 := by omega
        rw [if_neg hpar] at hE
        omega

/-- `kZA` depends only on `(t,s,c)` and the parity of `q`; same state gives same value. -/
theorem kZA_eq_state {k d r j l q q' s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h2 : q / 2 = q' / 2) (hs : s * d + c < (2 * k - 1) * d + r)
    (hv : q * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d)
    (hv' : q' * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d) :
    kZA k d r j l (q * ((2 * k - 1) * d + r) + (s * d + c)) =
      kZA k d r j l (q' * ((2 * k - 1) * d + r) + (s * d + c)) := by
  have hsc1 : (s * d + c) / d = (s * d + c) / d := rfl
  have hsc2 : (s * d + c) % d = (s * d + c) % d := rfl
  exact kZA_par hk hd h2 hs hs hv hv' hsc1 hsc2

/-- `Z_A` value at `(t, s, c)` via block representation. -/
theorem kZA_state {k d r j l t e s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (he : e ≤ 1)
    (hc : c < d) (hsd : s * d + c < (2 * k - 1) * d + r)
    (hv : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) < 4 * k * (2 * k * d + r) - d) :
    kZA k d r j l ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c)) =
      if kinZA k d r j l t s c then 1 else 0 :=
  kZA_eq_of_repr hk hd he hc hsd hv

/-- Part of G9x: an `x`-slot with `kxE u = 1` does not cross `Z_A`. -/
theorem karc_G9x_slot {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r)
    (hva : u + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d)
    (hne : kZA k d r j l u ≠ kZA k d r j l (u + ((2 * k - 1) * d + r))) :
    kxE k d r u = 0 := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  have ha0 : 0 < a := k_cell_a_pos hk1 hd
  have hvn : u < 4 * k * (2 * k * d + r) - d := by omega
  set q := u / a with hq
  set w := u % a with hw
  have hwlt : w < a := Nat.mod_lt _ ha0
  have hdecomp : u = q * a + w := by
    have h := Nat.div_add_mod u a
    rw [← hq, ← hw] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  set s := w / d with hs
  set c := w % d with hc
  have hclt : c < d := Nat.mod_lt _ hd
  have hwdecomp : w = s * d + c := by
    have h := Nat.div_add_mod w d
    rw [← hs, ← hc] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  have hsd : s * d + c < a := by rw [← hwdecomp]; exact hwlt
  have hu' : u = q * a + (s * d + c) := by rw [hdecomp, hwdecomp]
  by_contra hx1
  have hxval : kxE k d r u = 1 := by have := kxE_le_one k d r u; omega
  -- parity of q: if q even, same t, so same state -> equal
  by_cases hpar : q % 2 = 0
  · -- impossible: same t
    have hqeq : q = 2 * (q / 2) + 0 := by omega
    have hqaeq : q + 1 = 2 * (q / 2) + 1 := by omega
    have hva' : u + a = (q + 1) * a + (s * d + c) := by
      have h1 : (q + 1) * a = q * a + a := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2div : q / 2 = (q + 1) / 2 := by
      have hh : (q + 1) = 2 * (q / 2) + 1 := by omega
      rw [hh, Nat.mul_add_div (by omega : 0 < 2)]
      simp
    have h1 := kZA_eq_state (k := k) (d := d) (r := r) (j := j) (l := l) (q := q) (q' := q + 1)
      hk1 hd h2div hsd (by rw [← hu']; exact hvn) (by rw [← hva']; exact hva)
    rw [← hu', ← hva'] at h1
    exact hne h1
  · -- q odd
    have hqeq : q = 2 * (q / 2) + 1 := by omega
    set t := q / 2 with ht
    have huq : u = (2 * t + 1) * a + (s * d + c) := by
      rw [hu']
      congr 1
      rw [hqeq]
    have hva' : u + a = (2 * (t + 1) + 0) * a + (s * d + c) := by
      have h1 : (2 * (t + 1) + 0) * a = (2 * t + 1) * a + a := by
        have h2 : 2 * (t + 1) + 0 = (2 * t + 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul]
      omega
    have hxinfo := kxE_xslot (k := k) (d := d) (r := r) (t := t) (s := s) (c := c)
      hk1 hd hr hmr hclt hsd (by rw [← huq]; exact hvn) (by rw [← huq]; exact hxval)
    obtain ⟨htk, hU⟩ := hxinfo
    obtain ⟨hs_top, hcm⟩ := (k_U0_le_iff hk1 hd hr hmr (by
      by_contra hgt; have hle : 2 * k ≤ s := by omega
      have h1 : (2 * k) * d ≤ s * d := Nat.mul_le_mul_right d hle
      have h2 : (2 * k) * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
      omega) hclt).mp hU
    have hnot1 : ¬ kinZA k d r j l t s c :=
      k_kinZA_false_top hk1 hd hr hmr hl hj hclt (by
        by_contra hgt; have hle : 2 * k ≤ s := by omega
        have h1 : (2 * k) * d ≤ s * d := Nat.mul_le_mul_right d hle
        have h2 : (2 * k) * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
        omega) hs_top hcm hsd
    have hnot2 : ¬ kinZA k d r j l (t + 1) s c :=
      k_kinZA_false_top hk1 hd hr hmr hl hj hclt (by
        by_contra hgt; have hle : 2 * k ≤ s := by omega
        have h1 : (2 * k) * d ≤ s * d := Nat.mul_le_mul_right d hle
        have h2 : (2 * k) * d = (2 * k - 1) * d + d := n_mul_pred_add (n := 2 * k) (m := d) (by omega)
        omega) hs_top hcm hsd
    have hv1 := kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (e := 1)
      (s := s) (c := c) hk1 hd (by omega) hclt hsd (by rw [← huq]; exact hvn)
    have hv2 := kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t + 1) (e := 0)
      (s := s) (c := c) hk1 hd (by omega) hclt hsd (by rw [← hva']; exact hva)
    rw [← ha] at hv1
    rw [← huq] at hv1
    rw [← ha] at hv2
    rw [← hva'] at hv2
    rw [hv1, hv2, if_neg hnot1, if_neg hnot2] at hne
    exact hne rfl


/-! ## Wrap `y`-slots (Lemma 3) -/

theorem k_wrap_class {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hc : c < d)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hw : (2 * k - 1) * d + r ≤ s * d + c + d) :
    (s = 2 * k - 1 ∧ c + (d - r) < d) ∨
      (s = 2 * k - 2 ∧ r ≤ c ∧ c - r < d) := by
  have hsm : 2 * k - 2 ≤ s := by
    by_contra hlt
    have hle : s ≤ 2 * k - 3 := by omega
    have h1 : s * d ≤ (2 * k - 3) * d := Nat.mul_le_mul_right d hle
    have h3 : 2 * k - 3 + 2 = 2 * k - 1 := by omega
    have h2 : (2 * k - 3) * d + 2 * d = (2 * k - 1) * d := by rw [← h3, Nat.add_mul]
    have hlt1 : (2 * k - 1) * d + r < (2 * k - 1) * d := by omega
    omega
  by_cases h1 : s = 2 * k - 1
  · left
    refine ⟨h1, ?_⟩
    rw [h1] at hu
    have hm : d - r < d := by omega
    omega
  · right
    have hsle : s ≤ 2 * k - 1 := k_s_le_of_u_lt_a hk hd hr hc hu
    have hs_eq : s = 2 * k - 2 := by omega
    refine ⟨hs_eq, ?_, ?_⟩
    · by_contra hlt
      have hle : c ≤ r - 1 := by omega
      have h1 : s * d = (2 * k - 2) * d := by rw [hs_eq]
      have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hs_eq] at hu; omega

/-- Wrap case A: `kinZA t (2k-1) c ↔ kinZA (t+1) 0 (c+m)`. -/
theorem k_wrap_A_equiv {k d r j l t c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hcr : c < r)
    (hcm : c + (d - r) < d) :
    kinZA k d r j l t (2 * k - 1) c ↔ kinZA k d r j l (t + 1) 0 (c + (d - r)) := by
  have hl' : l < d := by omega
  have hmr' : d - r < r := by omega
  constructor
  · rintro ⟨-, -, hk⟩
    refine ⟨hcm, by omega, ?_⟩
    unfold kArms at hk ⊢
    by_cases hjc : j ≤ k - 2
    · rw [if_pos hjc] at hk; rw [if_pos hjc]
      rcases hk with ⟨hcl, h1, h2, h3, h4⟩ | ⟨hcl, h1, h2, h3, hs2⟩
      · omega
      · omega
    · rw [if_neg hjc] at hk; rw [if_neg hjc]
      have hp : j - (k - 1) ≤ k - 1 := by omega
      rcases hk with ⟨hcl, h1, h2, h3, h4, h5⟩ | ⟨hcl, h1, h2, h3⟩
      · right
        refine ⟨by omega, by omega, by omega, by omega⟩
      · omega
  · rintro ⟨-, -, hk⟩
    refine ⟨by omega, by omega, ?_⟩
    unfold kArms at hk ⊢
    by_cases hjc : j ≤ k - 2
    · rw [if_pos hjc] at hk; rw [if_pos hjc]
      rcases hk with ⟨hcl, h1, h2, h3, h4⟩ | ⟨hcl, h1, h2, h3, h4⟩
      · omega
      · omega
    · rw [if_neg hjc] at hk; rw [if_neg hjc]
      have hp : j - (k - 1) ≤ k - 1 := by omega
      rcases hk with ⟨hcl, h1, h2, h3, h4, h5⟩ | ⟨hcl, h1, h2, h3⟩
      · omega
      · left
        refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
        · intro hkt; omega
        · intro htk; omega

/-- Wrap case B: `kinZA t (2k-2) c ↔ kinZA (t+1) 0 (c-r)` for `t ≤ 2k-1`. -/
theorem k_wrap_B_equiv {k d r j l t c : ℕ} (hk : 2 ≤ k) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1) (hc : c < d) (hcr : r ≤ c)
    (ht : t ≤ 2 * k - 1) :
    kinZA k d r j l t (2 * k - 2) c ↔ kinZA k d r j l (t + 1) 0 (c - r) := by
  have hl' : l < d := by omega
  have hmr' : d - r < r := by omega
  have hcrd : c - r < d := by omega
  constructor
  · rintro ⟨-, -, hk⟩
    refine ⟨hcrd, by omega, ?_⟩
    unfold kArms at hk ⊢
    by_cases hjc : j ≤ k - 2
    · rw [if_pos hjc] at hk; rw [if_pos hjc]
      rcases hk with ⟨hcl, h1, h2, h3, h4⟩ | ⟨hcl, h1, h2, h3, h4⟩
      · omega
      · left
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg hjc] at hk; rw [if_neg hjc]
      have hp : j - (k - 1) ≤ k - 1 := by omega
      rcases hk with ⟨hcl, h1, h2, h3, h4, h5⟩ | ⟨hcl, h1, h2, h3⟩
      · omega
      · omega
  · rintro ⟨-, -, hk⟩
    refine ⟨hc, by omega, ?_⟩
    unfold kArms at hk ⊢
    by_cases hjc : j ≤ k - 2
    · rw [if_pos hjc] at hk; rw [if_pos hjc]
      rcases hk with ⟨hcl, h1, h2, h3, h4⟩ | ⟨hcl, h1, h2, h3, h4⟩
      · omega
      · right
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [if_neg hjc] at hk; rw [if_neg hjc]
      have hp : j - (k - 1) ≤ k - 1 := by omega
      rcases hk with ⟨hcl, h1, h2, h3, h4, h5⟩ | ⟨hcl, h1, h2, h3⟩
      · omega
      · omega

/-- Wrap `y`-slot: `kZA v = kZA (v + b)` when `v` wraps and `v + b < n`. -/
theorem karc_wrap {k d r j l u : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hl : l < d - r) (hj : j < 2 * k - 1)
    (hvb : u + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hwrap : (2 * k - 1) * d + r ≤ u % ((2 * k - 1) * d + r) + d) :
    kZA k d r j l u = kZA k d r j l (u + (2 * k * d + r)) := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have ha0 : 0 < a := k_cell_a_pos hk1 hd
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk1
  have hvn : u < 4 * k * (2 * k * d + r) - d := by rw [← hb]; omega
  set q := u / a with hq
  set w := u % a with hw
  have hwlt : w < a := Nat.mod_lt _ ha0
  have hdecomp : u = q * a + w := by
    have h := Nat.div_add_mod u a
    rw [← hq, ← hw] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  set s := w / d with hs
  set c := w % d with hc
  have hclt : c < d := Nat.mod_lt _ hd
  have hwdecomp : w = s * d + c := by
    have h := Nat.div_add_mod w d
    rw [← hs, ← hc] at h
    rw [Nat.mul_comm] at h
    exact h.symm
  have hsd : s * d + c < (2 * k - 1) * d + r := by rw [← ha, ← hwdecomp]; exact hwlt
  have hw' : (2 * k - 1) * d + r ≤ s * d + c + d := by rw [← ha, ← hwdecomp]; exact hwrap
  have hcls := k_wrap_class hk1 hd hr hclt hsd hw'
  have hwdlt : w + d - a < a := by
    have h1 : w + d < a + d := by omega
    have h3 : d ≤ a := by rw [ha]; have := k_pred_d_ge (k := k) (d := d) hk1; omega
    omega
  set t := q / 2 with ht
  set e := q % 2 with he
  have hqeq : q = 2 * t + e := by omega
  have he1 : e ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt q (by omega))
  have hn' : 4 * k * b - d = (4 * k + 1) * a + (2 * k * d - r) := by
    rw [hb, ha]; exact k_n_eq_4k1a hk1 hr hmr
  have hU0a : 2 * k * d - r < a := by
    have hh := k_a_eq_U0_Delta (k := k) (d := d) (r := r) hk1 hr hmr
    omega
  have hva_eq : u + b = (q + 2) * a + (w + d - a) := by
    have h1 : (q + 2) * a = q * a + 2 * a := by rw [Nat.add_mul]
    have h2 : a ≤ w + d := by omega
    rw [hdecomp, hbd, h1]
    omega
  have hq_le : q ≤ 4 * k := by
    by_contra hgt
    have hle : 4 * k + 1 ≤ q := by omega
    have hle2 : 4 * k + 3 ≤ q + 2 := by omega
    have hm : (4 * k + 3) * a ≤ (q + 2) * a := Nat.mul_le_mul_right a hle2
    have hm2 : (4 * k + 3) * a = (4 * k + 1) * a + 2 * a := by
      rw [show 4 * k + 3 = (4 * k + 1) + 2 by omega, Nat.add_mul]
    rw [hva_eq] at hvb
    omega
  have hsrc : kZA k d r j l u = if kinZA k d r j l t s c then 1 else 0 := by
    have h := kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (e := e)
      (s := s) (c := c) hk1 hd he1 hclt hsd
      (by rw [← hqeq, ← ha, ← hwdecomp, ← hdecomp]; exact hvn)
    rw [← hqeq, ← ha, ← hwdecomp, ← hdecomp] at h
    exact h
  have hq2 : q + 2 = 2 * (t + 1) + e := by omega
  rcases hcls with ⟨hs_top, hcm⟩ | ⟨hs_2, hcr, hcrd⟩
  · have hwd : w + d - a = c + (d - r) := by rw [hwdecomp, hs_top, ha]; omega
    have hva' : u + b = (2 * (t + 1) + e) * a + (0 * d + (c + (d - r))) := by
      rw [hva_eq, hwd, hq2, Nat.zero_mul, Nat.zero_add]
    have hvc : 0 * d + (c + (d - r)) < a := by
      rw [Nat.zero_mul, Nat.zero_add]
      have hda : d ≤ a := by rw [ha]; have := k_pred_d_ge (k := k) (d := d) hk1; omega
      omega
    have hdst : kZA k d r j l (u + b) =
        if kinZA k d r j l (t + 1) 0 (c + (d - r)) then 1 else 0 := by
      have h := kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t + 1) (e := e)
        (s := 0) (c := c + (d - r)) hk1 hd he1 (by omega) hvc
        (by rw [← hva', hb]; exact hvb)
      rw [← ha] at h
      rw [← hva'] at h
      exact h
    have hcr' : c < r := by have h2 := hsd; rw [hs_top] at h2; omega
    have heq := k_wrap_A_equiv (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (c := c)
      hk hr hmr hl hj hcr' hcm
    have hsrc2 := hsrc
    rw [hs_top] at hsrc2
    have hif : (if kinZA k d r j l t (2 * k - 1) c then (1 : ℕ) else 0) =
        (if kinZA k d r j l (t + 1) 0 (c + (d - r)) then (1 : ℕ) else 0) := by
      by_cases h : kinZA k d r j l t (2 * k - 1) c
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (fun h2 => h (heq.mpr h2))]
    rw [hsrc2, hdst, hif]
  · have hwd : w + d - a = c - r := by
      have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        rw [← show 2 * k - 2 + 1 = 2 * k - 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [hwdecomp, hs_2, ha]; omega
    have hva' : u + b = (2 * (t + 1) + e) * a + (0 * d + (c - r)) := by
      rw [hva_eq, hwd, hq2, Nat.zero_mul, Nat.zero_add]
    have hvc : 0 * d + (c - r) < a := by
      rw [Nat.zero_mul, Nat.zero_add]
      have hda : d ≤ a := by rw [ha]; have := k_pred_d_ge (k := k) (d := d) hk1; omega
      omega
    have hdst : kZA k d r j l (u + b) =
        if kinZA k d r j l (t + 1) 0 (c - r) then 1 else 0 := by
      have h := kZA_state (k := k) (d := d) (r := r) (j := j) (l := l) (t := t + 1) (e := e)
        (s := 0) (c := c - r) hk1 hd he1 (by omega) hvc
        (by rw [← hva', hb]; exact hvb)
      rw [← ha] at h
      rw [← hva'] at h
      exact h
    have ht' : t ≤ 2 * k - 1 := by
      by_contra hgt
      have htk : 2 * k ≤ t := by omega
      have hqge : 4 * k ≤ q := by omega
      have hm : (4 * k + 2) * a ≤ (q + 2) * a := Nat.mul_le_mul_right a (by omega)
      have hm2 : (4 * k + 2) * a = (4 * k + 1) * a + a := by
        rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [hva_eq] at hvb
      omega
    have heq := k_wrap_B_equiv (k := k) (d := d) (r := r) (j := j) (l := l) (t := t) (c := c)
      hk hr hmr hl hj hclt hcr ht'
    have hsrc2 := hsrc
    rw [hs_2] at hsrc2
    -- rewrite heq on RHS via if_congr
    have hif : (if kinZA k d r j l t (2 * k - 2) c then (1 : ℕ) else 0) =
        (if kinZA k d r j l (t + 1) 0 (c - r) then (1 : ℕ) else 0) := by
      by_cases h : kinZA k d r j l t (2 * k - 2) c
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (fun h2 => h (heq.mpr h2))]
    rw [hsrc2, hdst, hif]


/-! ## `kyE` in the `R` region for families (`e = 0` and `e = 1`) -/

theorem kyE_R_zero_e0 {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hq : q % 2 = 0) (hq4 : q < 4 * k)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + (s * d + c))
    (hDlt : (2 * k - 1) * d + r < (4 * k - q) * d + (s * d + c + 2 * r + 1)) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 0 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := s * d + c) hk hd hr hmr
    hu hvb hE0
  have hC : kMbC k d r (s * d + c) = 0 := by
    unfold kMbC kMbZ
    rw [if_neg (by omega : ¬ ((2 * k - 1) * d + r < s * d + c + 2 * r + 1))]
  have hQ : kMbQ k d r q (s * d + c) = 4 * k - q := by unfold kMbQ; rw [hC]; omega
  have hU : kMbU k d r (s * d + c) = (2 * k - 1) * d + r - (s * d + c + 2 * r + 1) := by
    unfold kMbU; rw [hC]; simp [kMbZ]
  have hlt : kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d := by
    rw [hU, hQ]; omega
  have hval : kMbQ k d r q (s * d + c) -
      (if kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d then (1 : ℕ) else 0) = 4 * k - q - 1 := by
    rw [if_pos hlt, hQ]
  rw [hcrit, hval]
  exact if_neg (by omega : ¬ (4 * k - q - 1) % 2 = 0)


/-! ## State-level `kyE` criteria for non-wrap slots -/

theorem kyE_J_state {k d r t e s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (he : e ≤ 1) (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r)
    (hq : 2 * t + e ≤ 2 * k - 1) :
    kyE k d r ((2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c)) =
      if (2 * t + e) % 2 = 0 then (if 2 * t + e ≤ s then 1 else 0)
        else (if s < 2 * t + e then 1 else 0) := by
  have h1 : (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) =
      (2 * t + e) * ((2 * k - 1) * d + r) + (s * d + c) := rfl
  exact kyE_crit_J hk hd hr hmr hc hu hq

theorem kyE_D2k_state {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hc : c < d) (hu : s * d + c < (2 * k - 1) * d + r) :
    kyE k d r ((2 * k + 0) * ((2 * k - 1) * d + r) + (s * d + c)) =
      if (s ≤ 2 * k - 2 ∧ c < d - r) ∨ s = 2 * k - 1 then 1 else 0 := by
  have h := kyE_crit_D2k hk hd hr hmr hc hu
  simpa using h

theorem kyE_D2k1_state {k d r s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < 2 * k * d - r) :
    kyE k d r ((2 * k + 1) * ((2 * k - 1) * d + r) + (s * d + c)) = 1 :=
  kyE_crit_D2k1 hk hd hr hmr hu rfl


theorem kyE_R_even {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + (s * d + c))
    (hq : q % 2 = 0) (hq4 : q < 4 * k)
    (hDlt : (2 * k - 1) * d + r < (4 * k - q) * d + (s * d + c + 2 * r + 1)) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 0 :=
  kyE_R_zero_e0 hk hd hr hmr hu hz hq hq4 hvb hE0 hDlt

theorem kyE_R_odd {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + (s * d + c))
    (hq : q % 2 = 1) (hq4 : q ≤ 4 * k)
    (hDlt : (2 * k - 1) * d + r < (4 * k - q) * d + (s * d + c + 2 * r + 1)) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 1 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := s * d + c) hk hd hr hmr hu hvb hE0
  have hC : kMbC k d r (s * d + c) = 0 := by
    unfold kMbC kMbZ
    rw [if_neg (by omega : ¬ ((2 * k - 1) * d + r < s * d + c + 2 * r + 1))]
  have hQ : kMbQ k d r q (s * d + c) = 4 * k - q := by unfold kMbQ; rw [hC]; omega
  have hU : kMbU k d r (s * d + c) = (2 * k - 1) * d + r - (s * d + c + 2 * r + 1) := by
    unfold kMbU; rw [hC]; simp [kMbZ]
  have hlt : kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d := by
    rw [hU, hQ]; omega
  have hval : kMbQ k d r q (s * d + c) -
      (if kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d then (1 : ℕ) else 0) = 4 * k - q - 1 := by
    rw [if_pos hlt, hQ]
  rw [hcrit, hval]
  -- parity: 4k - q - 1 is even
  have hpar : (4 * k - q - 1) % 2 = 0 := by
    have h1 : 4 * k - q - 1 = (4 * k - q) - 1 := by omega
    rw [h1]
    -- use 4k-q = 4k - q - 1 + 1; alternatively check directly: write 4k-q = 2*m + 1
    have hq' : q = 2 * (q / 2) + 1 := by omega
    have hq2 : 2 * (q / 2) + 1 ≤ 4 * k := by omega
    have h4k : 4 * k = 2 * (2 * k) := by ring
    have hex : 4 * k - q = 2 * (2 * k - q / 2) - 1 := by omega
    have hex2 : 4 * k - q - 1 = 2 * (2 * k - q / 2 - 1) := by omega
    rw [hex2]
    omega
  exact if_pos hpar



theorem k_succ_par_zero {q : ℕ} (h : q % 2 = 1) : (q + 1) % 2 = 0 := by
  have hq1 : q + 1 = 2 * (q / 2 + 1) := by omega
  rw [hq1, Nat.mul_mod]
  have h2 : 2 % 2 = 0 := rfl
  rw [h2, Nat.zero_mul, Nat.zero_mod]

theorem k_succ_par_one {q : ℕ} (h : q % 2 = 0) : (q + 1) % 2 = 1 := by
  have hq1 : q + 1 = 2 * (q / 2) + 1 := by omega
  rw [hq1, Nat.add_mod, Nat.mul_mod]
  have h2 : (2 % 2) * (q / 2 % 2) % 2 = 0 := by rw [show 2 % 2 = 0 from rfl]; simp
  rw [h2, Nat.zero_add]

theorem kyE_R_even_one {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + (s * d + c))
    (hq : q % 2 = 0) (hq4 : q < 4 * k)
    (hDlt : (4 * k - q) * d + (s * d + c + 2 * r + 1) ≤ (2 * k - 1) * d + r) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 1 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := s * d + c) hk hd hr hmr hu hvb hE0
  have hC : kMbC k d r (s * d + c) = 0 := by
    unfold kMbC kMbZ
    rw [if_neg (by omega : ¬ ((2 * k - 1) * d + r < s * d + c + 2 * r + 1))]
  have hQ : kMbQ k d r q (s * d + c) = 4 * k - q := by unfold kMbQ; rw [hC]; omega
  have hU : kMbU k d r (s * d + c) = (2 * k - 1) * d + r - (s * d + c + 2 * r + 1) := by
    unfold kMbU; rw [hC]; simp [kMbZ]
  have hge : ¬ kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d := by
    rw [hU, hQ]; omega
  have hval : kMbQ k d r q (s * d + c) -
      (if kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d then (1 : ℕ) else 0) = 4 * k - q := by
    rw [if_neg hge, hQ, Nat.sub_zero]
  rw [hcrit, hval]
  have hq4 : q ≤ 4 * k := by omega
  have hp : (4 * k - q) % 2 = (4 * k + q) % 2 := k_par_sub_add hq4
  have h4 : (4 * k) % 2 = 0 := by omega
  have hsum : (4 * k + q) % 2 = 0 := by rw [Nat.add_mod, h4, hq]
  exact if_pos (hp.trans hsum)

theorem kyE_R_odd_zero {k d r q s c : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hu : s * d + c < (2 * k - 1) * d + r)
    (hz : s * d + c + 2 * r + 1 ≤ (2 * k - 1) * d + r)
    (hvb : q * ((2 * k - 1) * d + r) + (s * d + c) + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d)
    (hE0 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      q * ((2 * k - 1) * d + r) + (s * d + c))
    (hq : q % 2 = 1) (hq4 : q ≤ 4 * k)
    (hDlt : (4 * k - q) * d + (s * d + c + 2 * r + 1) ≤ (2 * k - 1) * d + r) :
    kyE k d r (q * ((2 * k - 1) * d + r) + (s * d + c)) = 0 := by
  have hcrit := kyE_crit_R (k := k) (d := d) (r := r) (q := q) (u := s * d + c) hk hd hr hmr hu hvb hE0
  have hC : kMbC k d r (s * d + c) = 0 := by
    unfold kMbC kMbZ
    rw [if_neg (by omega : ¬ ((2 * k - 1) * d + r < s * d + c + 2 * r + 1))]
  have hQ : kMbQ k d r q (s * d + c) = 4 * k - q := by unfold kMbQ; rw [hC]; omega
  have hU : kMbU k d r (s * d + c) = (2 * k - 1) * d + r - (s * d + c + 2 * r + 1) := by
    unfold kMbU; rw [hC]; simp [kMbZ]
  have hge : ¬ kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d := by
    rw [hU, hQ]; omega
  have hval : kMbQ k d r q (s * d + c) -
      (if kMbU k d r (s * d + c) < kMbQ k d r q (s * d + c) * d then (1 : ℕ) else 0) = 4 * k - q := by
    rw [if_neg hge, hQ, Nat.sub_zero]
  rw [hcrit, hval]
  have hp : (4 * k - q) % 2 = (4 * k + q) % 2 := k_par_sub_add hq4
  have h4 : (4 * k) % 2 = 0 := by omega
  have hsum : (4 * k + q) % 2 = 1 := by rw [Nat.add_mod, h4, hq]
  exact if_neg (fun h0 => by rw [hp, hsum] at h0; exact absurd h0 (by decide))

end Leaper
