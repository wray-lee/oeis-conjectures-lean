import Proofs.Leaper_Bridge
import Mathlib.Tactic.Ring

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k >= 4`: definitions and table facts

General-`k` counterpart of `Proofs.Conj3U_Defs`:
* the parameter conversion `k_param_eq` (generalizing `k1_param_eq`);
* the `x`/`y` indicator tables `kxE`, `kyE` of the explicit tour `E` in
  block/offset form;
* the table degree equation `kEtab_deg` for every `v < n = 4kb - d`.

Parameters: `k >= 1`, `a = (2k-1)d + r`, `b = 2kd + r`, `n = 4kb - d`, `m = d - r`,
with `0 < d`, `r < d`, `d < 2r`.  Note `J = 2ka`, `E0 = n - 2ka = J + (4k-1)d`.

Proof strategy for `kEtab_deg` (see `nonlinear_strategy` note): all block bases
`2ka`, `2kb`, `qb` etc. are kept as opaque natural numbers, every division is
eliminated by `Nat.div_add_mod` plus quotient/remainder bounds, and each region
is closed by `omega` over those bases and fixed coefficients `k`.
-/

namespace Leaper

open SimpleGraph

/-! ## Parameters: `(a, b) <-> (d, r)` at even `alpha = 2k` -/

/-- Parameter conversion: if `alpha = b / (b - a) = 2k` (even, `k >= 1`) with
`a < b < 2a`, then `d = b - a`, `r = a % d` recover `a = (2k-1)d + r`,
`b = 2kd + r`, and `n = 4kb - d = 4ka + (4k-1)d`. -/
theorem k_param_eq {a b : ℕ} (k : ℕ) (hab : a < b) (hb2 : b < 2 * a)
    (hk : b / (b - a) = 2 * k) :
    a = (2 * k - 1) * (b - a) + a % (b - a) ∧
      b = 2 * k * (b - a) + a % (b - a) ∧
      4 * k * b - (b - a) = 4 * k * a + (4 * k - 1) * (b - a) := by
  generalize hd : b - a = d at hk ⊢
  have hbd : b = a + d := by omega
  have hda : 0 < d := by omega
  have hak : 1 ≤ k := by
    by_contra hcon
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    simp at hk
    have : 1 ≤ b / d := by
      rw [Nat.le_div_iff_mul_le hda]
      omega
    omega
  have hmod : a % d < d := Nat.mod_lt _ hda
  have hmod2 : b % d = a % d := by
    have h := congrArg (fun x => x % d) hbd
    rw [Nat.add_mod_right] at h
    exact h
  have h1 : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
  have h1' : b = d * (2 * k) + a % d := by rw [hk, hmod2] at h1; exact h1
  have ha_dm : d * (a / d) + a % d = a := Nat.div_add_mod a d
  have hdiv : a / d = 2 * k - 1 := by
    apply Nat.le_antisymm
    · have hlt : a / d < 2 * k := by
        rw [Nat.div_lt_iff_lt_mul hda]
        have hmul : d * (2 * k) = 2 * k * d := Nat.mul_comm _ _
        omega
      omega
    · by_contra hcon
      have hle : a / d ≤ 2 * k - 2 := by omega
      have hdm : d * (a / d) ≤ d * (2 * k - 2) := Nat.mul_le_mul_left d hle
      have hdm2 : d * (2 * k - 2) = d * (2 * k) - 2 * d := by
        rw [Nat.mul_sub_left_distrib]
        rw [show 2 * d = d * 2 from Nat.mul_comm _ _]
      omega
  have h2 : a = (2 * k - 1) * d + a % d := by
    have h := ha_dm
    rw [hdiv, Nat.mul_comm] at h
    omega
  refine ⟨h2, ?_, ?_⟩
  · have hmul : 2 * k * d = d * (2 * k) := Nat.mul_comm _ _
    rw [hmul]
    exact h1'
  · have h4k : 4 * k * b = 4 * k * a + 4 * k * d := by
      rw [hbd, Nat.mul_add]
    have hlast : (4 * k - 1) * d + d = 4 * k * d := by
      have h4 : 4 * k - 1 + 1 = 4 * k := by omega
      have : (4 * k - 1 + 1) * d = (4 * k - 1) * d + d := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h4] at this
      exact this.symm
    omega

/-! ## Block arithmetic identities -/

theorem k_b_split (k d r : ℕ) (hk : 1 ≤ k) :
    2 * k * d + r = ((2 * k - 1) * d + r) + d := by
  have h4 : 2 * k - 1 + 1 = 2 * k := by omega
  calc 2 * k * d + r = ((2 * k - 1) + 1) * d + r := by rw [h4]
    _ = ((2 * k - 1) * d + d) + r := by rw [Nat.add_mul, Nat.one_mul]
    _ = ((2 * k - 1) * d + r) + d := by omega

theorem k_4k_split (k d : ℕ) (hk : 1 ≤ k) :
    (4 * k - 1) * d + d = 4 * k * d := by
  have h4 : 4 * k - 1 + 1 = 4 * k := by omega
  calc (4 * k - 1) * d + d = ((4 * k - 1) + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    _ = 4 * k * d := by rw [h4]

theorem k_b_def (k d r : ℕ) (hk : 1 ≤ k) :
    2 * k * d + r = ((2 * k - 1) * d + r) + d := k_b_split k d r hk

theorem k_a_def (k d r : ℕ) (hk : 1 ≤ k) :
    (2 * k - 1) * d + r = 2 * k * d + r - d := by
  have h := k_b_def k d r hk
  omega

theorem k_n_eq {k d r : ℕ} (hk : 1 ≤ k) :
    4 * k * (2 * k * d + r) - d =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + 2 * k * ((2 * k - 1) * d + r) := by
  have ha : 2 * k * d + r = ((2 * k - 1) * d + r) + d := k_b_split k d r hk
  have h4a : (4 * k - 1) * d + d = 4 * k * d := k_4k_split k d hk
  have h4b : 4 * k * (2 * k * d + r) = 4 * k * ((2 * k - 1) * d + r) + 4 * k * d := by
    rw [ha, Nat.mul_add]
  have h4a' : 4 * k * ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + 2 * k * ((2 * k - 1) * d + r) := by
    have h : 4 * k = 2 * k + 2 * k := by omega
    rw [h, Nat.add_mul]
  rw [h4b, h4a']
  omega

theorem k_J_lt_E0 {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * k * ((2 * k - 1) * d + r) <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
  have h1 : 0 < 4 * k - 1 := by omega
  have : 0 < (4 * k - 1) * d := Nat.mul_pos h1 hd
  omega

theorem k_E0_le_n {k d r : ℕ} (hk : 1 ≤ k) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ 4 * k * (2 * k * d + r) - d := by
  have h := k_n_eq (k := k) (d := d) (r := r) hk
  omega

/-! ## The general-`k` indicator tables -/

/-- `x`-indicator of the explicit tour `E` at `v` (edge `(v, v+a)`), block/offset form.
`J = 2ka` is the end of the low block family, `E0 = n - 2ka = J + (4k-1)d` the start
of the reflected family.  On `[0, J)`: `1` iff `v / a` is even (for `y`: `v / b`).
On the `d`-rows `J + (j-1)d + i` (`1 <= j <= 4k-1`, `0 <= i < d`), `m = d - r`:
`x = 1` iff `j <= 2k-1` and `i >= m`; `y = 1` iff `j <= 2k-1` and `i < m`, or `j > 2k-1`.
On `[E0, n)`: reflected, `1` iff `(n-1-v)/a` (resp. `/b`) is odd.  `0` for `v >= n`. -/
def kxE (k d r v : ℕ) : ℕ :=
  let a := (2 * k - 1) * d + r
  let n := 4 * k * (2 * k * d + r) - d
  let J := 2 * k * a
  let E0 := J + (4 * k - 1) * d
  if v < J then (if (v / a) % 2 = 0 then 1 else 0)
  else if v < E0 then
    (if (v - J) / d + 1 ≤ 2 * k - 1 ∧ d - r ≤ (v - J) % d then 1 else 0)
  else if v < n then (if ((n - 1 - v) / a) % 2 = 1 then 1 else 0)
  else 0

/-- `y`-indicator of the explicit tour `E` at `v` (edge `(v, v+b)`), block/offset form. -/
def kyE (k d r v : ℕ) : ℕ :=
  let a := (2 * k - 1) * d + r
  let b := 2 * k * d + r
  let n := 4 * k * b - d
  let J := 2 * k * a
  let E0 := J + (4 * k - 1) * d
  if v < J then (if (v / b) % 2 = 0 then 1 else 0)
  else if v < E0 then
    (if (v - J) / d + 1 ≤ 2 * k - 1 then
      (if (v - J) % d < d - r then 1 else 0) else 1)
  else if v < n then (if ((n - 1 - v) / b) % 2 = 1 then 1 else 0)
  else 0

/-! ## Indicator bounds -/

theorem kxE_le_one (k d r v : ℕ) : kxE k d r v ≤ 1 := by
  unfold kxE
  dsimp only
  split_ifs <;> omega

theorem kyE_le_one (k d r v : ℕ) : kyE k d r v ≤ 1 := by
  unfold kyE
  dsimp only
  split_ifs <;> omega

/-! ## Piecewise value lemmas -/

theorem kxE_of_lt_J {k d r v : ℕ} (h : v < 2 * k * ((2 * k - 1) * d + r)) :
    kxE k d r v = if (v / ((2 * k - 1) * d + r)) % 2 = 0 then 1 else 0 := by
  unfold kxE
  dsimp only
  rw [if_pos h]

theorem kyE_of_lt_J {k d r v : ℕ} (h : v < 2 * k * ((2 * k - 1) * d + r)) :
    kyE k d r v = if (v / (2 * k * d + r)) % 2 = 0 then 1 else 0 := by
  unfold kyE
  dsimp only
  rw [if_pos h]

theorem kxE_of_D {k d r v : ℕ} (h1 : 2 * k * ((2 * k - 1) * d + r) ≤ v)
    (h2 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d) :
    kxE k d r v = if (v - 2 * k * ((2 * k - 1) * d + r)) / d + 1 ≤ 2 * k - 1 ∧
      d - r ≤ (v - 2 * k * ((2 * k - 1) * d + r)) % d then 1 else 0 := by
  unfold kxE
  dsimp only
  rw [if_neg (by omega), if_pos h2]

theorem kyE_of_D {k d r v : ℕ} (h1 : 2 * k * ((2 * k - 1) * d + r) ≤ v)
    (h2 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d) :
    kyE k d r v = if (v - 2 * k * ((2 * k - 1) * d + r)) / d + 1 ≤ 2 * k - 1 then
      (if (v - 2 * k * ((2 * k - 1) * d + r)) % d < d - r then 1 else 0) else 1 := by
  unfold kyE
  dsimp only
  rw [if_neg (by omega), if_pos h2]

theorem kxE_of_R {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d) :
    kxE k d r v = if ((4 * k * (2 * k * d + r) - d - 1 - v) / ((2 * k - 1) * d + r)) % 2 = 1
      then 1 else 0 := by
  have hJ := k_J_lt_E0 (k := k) (d := d) (r := r) hk hd
  unfold kxE
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem kyE_of_R {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d) :
    kyE k d r v = if ((4 * k * (2 * k * d + r) - d - 1 - v) / (2 * k * d + r)) % 2 = 1
      then 1 else 0 := by
  have hJ := k_J_lt_E0 (k := k) (d := d) (r := r) hk hd
  unfold kyE
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem kxE_of_ge {k d r v : ℕ} (hk : 1 ≤ k)
    (h : 4 * k * (2 * k * d + r) - d ≤ v) :
    kxE k d r v = 0 := by
  have hE := k_E0_le_n (k := k) (d := d) (r := r) hk
  unfold kxE
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem kyE_of_ge {k d r v : ℕ} (hk : 1 ≤ k)
    (h : 4 * k * (2 * k * d + r) - d ≤ v) :
    kyE k d r v = 0 := by
  have hE := k_E0_le_n (k := k) (d := d) (r := r) hk
  unfold kyE
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]



/-! ## Division helpers -/

theorem mul_succ_add (n m : ℕ) : (n + 1) * m = n * m + m := by
  rw [Nat.add_mul, Nat.one_mul]

theorem k_mul_succ_nat (k : ℕ) (hk : 1 ≤ k) : 2 * k = (2 * k - 1) + 1 := by omega

theorem div_mul_add (c a u : ℕ) (ha : 0 < a) (hu : u < a) : (c * a + u) / a = c := by
  rw [Nat.add_comm, Nat.mul_comm c a, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hu]
  simp

theorem mod_mul_add (c a u : ℕ) (hu : u < a) : (c * a + u) % a = u := by
  rw [Nat.mul_add_mod_of_lt hu]

theorem kxE_L_blk {k d r q u : ℕ}
    (hq : q < 2 * k) (hu : u < (2 * k - 1) * d + r) :
    kxE k d r (q * ((2 * k - 1) * d + r) + u) =
      if q % 2 = 0 then 1 else 0 := by
  have ha0 : 0 < (2 * k - 1) * d + r := by omega
  have hlt : q * ((2 * k - 1) * d + r) + u <
      2 * k * ((2 * k - 1) * d + r) := by
    have hm : (q + 1) * ((2 * k - 1) * d + r) ≤
        2 * k * ((2 * k - 1) * d + r) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  rw [kxE_of_lt_J hlt, div_mul_add q _ u ha0 hu]

theorem kyE_L_blk {k d r q u : ℕ}
    (hlt : q * (2 * k * d + r) + u < 2 * k * ((2 * k - 1) * d + r))
    (hu : u < 2 * k * d + r) :
    kyE k d r (q * (2 * k * d + r) + u) =
      if q % 2 = 0 then 1 else 0 := by
  have hb0 : 0 < 2 * k * d + r := by
    have : 2 * k * d ≥ 0 := Nat.zero_le _
    omega
  rw [kyE_of_lt_J hlt, div_mul_add q (2 * k * d + r) u hb0 hu]

theorem kdeg_left_x {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (hv : v < 2 * k * ((2 * k - 1) * d + r)) :
    (if (2 * k - 1) * d + r ≤ v then kxE k d r (v - ((2 * k - 1) * d + r)) else 0) +
      kxE k d r v = 1 := by
  have ha0 : 0 < (2 * k - 1) * d + r := by omega
  obtain ⟨q, u, hvq, hu, hq⟩ : ∃ q u, v = q * ((2 * k - 1) * d + r) + u ∧
      u < (2 * k - 1) * d + r ∧ q < 2 * k := by
    refine ⟨v / ((2 * k - 1) * d + r), v % ((2 * k - 1) * d + r), ?_, ?_, ?_⟩
    · have h := Nat.div_add_mod v ((2 * k - 1) * d + r)
      rw [Nat.mul_comm] at h
      omega
    · exact Nat.mod_lt _ ha0
    · rw [Nat.div_lt_iff_lt_mul ha0]
      exact hv
  have hx : kxE k d r v = if q % 2 = 0 then 1 else 0 := by
    rw [hvq]
    exact kxE_L_blk hq hu
  rcases hq' : q with _ | q'
  · have h1 : ¬ (2 * k - 1) * d + r ≤ v := by
      rw [hq'] at hvq
      simp at hvq
      omega
    rw [if_neg h1, hx, hq']
    simp
  · have hq1 : q = q' + 1 := hq'
    have hmul : (q' + 1) * ((2 * k - 1) * d + r) =
        q' * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hv' : v = q' * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) + u := by
      rw [hvq, hq1, hmul]
    have hsub : v - ((2 * k - 1) * d + r) =
        q' * ((2 * k - 1) * d + r) + u := by omega
    have hxa : kxE k d r (v - ((2 * k - 1) * d + r)) =
        if q' % 2 = 0 then 1 else 0 := by
      rw [hsub]
      exact kxE_L_blk (by omega) hu
    rw [if_pos (by omega : (2 * k - 1) * d + r ≤ v), hxa, hx, hq1]
    have hpar : (q' + 1) % 2 = 0 ↔ q' % 2 ≠ 0 := by omega
    simp only [hpar]
    split_ifs <;> omega

theorem kdeg_left_y {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (hv : v < 2 * k * ((2 * k - 1) * d + r)) :
    (if 2 * k * d + r ≤ v then kyE k d r (v - (2 * k * d + r)) else 0) +
      kyE k d r v = 1 := by
  have hb0 : 0 < 2 * k * d + r := by omega
  have hltab : (2 * k - 1) * d + r < 2 * k * d + r := by
    have hb := k_b_def k d r hk
    omega
  have h2ab : 2 * k * ((2 * k - 1) * d + r) < 2 * k * (2 * k * d + r) :=
    Nat.mul_lt_mul_of_pos_left hltab (by omega)
  obtain ⟨q, u, hvq, hu, hq⟩ : ∃ q u, v = q * (2 * k * d + r) + u ∧
      u < 2 * k * d + r ∧ q < 2 * k := by
    refine ⟨v / (2 * k * d + r), v % (2 * k * d + r), ?_, ?_, ?_⟩
    · have h := Nat.div_add_mod v (2 * k * d + r)
      rw [Nat.mul_comm] at h
      omega
    · exact Nat.mod_lt _ hb0
    · rw [Nat.div_lt_iff_lt_mul hb0]
      omega
  have hy : kyE k d r v = if q % 2 = 0 then 1 else 0 := by
    rw [hvq]
    exact kyE_L_blk (by omega) hu
  rcases hq' : q with _ | q'
  · have h1 : ¬ 2 * k * d + r ≤ v := by
      rw [hq'] at hvq
      simp at hvq
      omega
    rw [if_neg h1, hy, hq']
    simp
  · have hq1 : q = q' + 1 := hq'
    have hmul : (q' + 1) * (2 * k * d + r) =
        q' * (2 * k * d + r) + (2 * k * d + r) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hv' : v = q' * (2 * k * d + r) + (2 * k * d + r) + u := by
      rw [hvq, hq1, hmul]
    have hsub : v - (2 * k * d + r) = q' * (2 * k * d + r) + u := by omega
    have hyb : kyE k d r (v - (2 * k * d + r)) =
        if q' % 2 = 0 then 1 else 0 := by
      rw [hsub]
      exact kyE_L_blk (by omega) hu
    rw [if_pos (by omega : 2 * k * d + r ≤ v), hyb, hy, hq1]
    have hpar : (q' + 1) % 2 = 0 ↔ q' % 2 ≠ 0 := by omega
    simp only [hpar]
    split_ifs <;> omega


/-! ## Row evaluation lemmas -/

theorem k_D_lt_E0 {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hq : q < 4 * k - 1) (hi : i < d) :
    2 * k * ((2 * k - 1) * d + r) + q * d + i <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
  have h1 : q * d ≤ (4 * k - 2) * d := Nat.mul_le_mul_right d (by omega)
  have h2 : (4 * k - 2) * d + i < (4 * k - 1) * d := by
    have h3 : (4 * k - 2) * d + d = (4 * k - 1) * d := by
      rw [← mul_succ_add (4 * k - 2) d]
      congr 1
      omega
    omega
  omega

theorem k_D_ge_J {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    2 * k * ((2 * k - 1) * d + r) ≤ 2 * k * ((2 * k - 1) * d + r) + q * d + i := by omega

theorem kxE_D_form {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q < 4 * k - 1) (hi : i < d) :
    kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) =
      if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0 := by
  have hlt := k_D_lt_E0 hk hd hr hq hi
  have h0 : 2 * k * ((2 * k - 1) * d + r) + q * d + i -
      2 * k * ((2 * k - 1) * d + r) = q * d + i := by omega
  rw [kxE_of_D (k := k) (d := d) (r := r) (v := 2 * k * ((2 * k - 1) * d + r) + q * d + i)
    (by omega) hlt, h0, div_mul_add q d i hd hi, mod_mul_add q d i hi]

theorem kyE_D_form {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q < 4 * k - 1) (hi : i < d) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) =
      if q + 1 ≤ 2 * k - 1 then (if i < d - r then 1 else 0) else 1 := by
  have hlt := k_D_lt_E0 hk hd hr hq hi
  have h0 : 2 * k * ((2 * k - 1) * d + r) + q * d + i -
      2 * k * ((2 * k - 1) * d + r) = q * d + i := by omega
  rw [kyE_of_D (k := k) (d := d) (r := r) (v := 2 * k * ((2 * k - 1) * d + r) + q * d + i)
    (by omega) hlt, h0, div_mul_add q d i hd hi, mod_mul_add q d i hi]

/-! ## D-row neighbour values -/

theorem kxE_D_xa_lo {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q ≤ 2 * k - 2) (hi : i < d) :
    kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - ((2 * k - 1) * d + r)) = 0 := by
  set a := (2 * k - 1) * d + r
  have ha0 : 0 < a := by omega
  have hJa : 2 * k * a = (2 * k - 1) * a + a := by
    have h := mul_succ_add (2 * k - 1) a
    have h2 : (2 * k - 1) + 1 = 2 * k := by omega
    rw [h2] at h
    exact h
  have hsub : 2 * k * a + q * d + i - a = (2 * k - 1) * a + (q * d + i) := by omega
  have hoff : q * d + i < a := by
    have h1 : q * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d hq
    have h2 : (2 * k - 2) * d + i < (2 * k - 1) * d := by
      have h3 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        rw [← mul_succ_add (2 * k - 2) d]
        congr 1
        omega
      omega
    omega
  have hlt : (2 * k - 1) * a + (q * d + i) < 2 * k * a := by omega
  rw [hsub, kxE_of_lt_J hlt, div_mul_add (2 * k - 1) a (q * d + i) ha0 hoff]
  have hodd : (2 * k - 1) % 2 = 1 := by omega
  simp [hodd]

theorem kyE_L_blk_of_lt {k d r q u : ℕ} (hd : 0 < d)
    (hlt : q * (2 * k * d + r) + u < 2 * k * ((2 * k - 1) * d + r))
    (hu : u < 2 * k * d + r) :
    kyE k d r (q * (2 * k * d + r) + u) =
      if q % 2 = 0 then 1 else 0 := by
  have hb0 : 0 < 2 * k * d + r := by omega
  rw [kyE_of_lt_J hlt, div_mul_add q (2 * k * d + r) u hb0 hu]


/-! ## D-row past-neighbour values -/

theorem n_mul_pred_add {n m : ℕ} (hn : 1 ≤ n) : n * m = (n - 1) * m + m := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [Nat.add_mul, Nat.one_mul]

theorem k_J_minus_b {k d r : ℕ} (hk : 1 ≤ k) :
    2 * k * ((2 * k - 1) * d + r) =
      (2 * k - 2) * (2 * k * d + r) + (2 * k * d + r) + r := by
  set t := 2 * k - 1 with ht
  set u := 2 * k - 2 with hu
  have hq : 2 * k = t + 1 := by omega
  have htu : t = u + 1 := by omega
  rw [hq, htu]
  ring

theorem k_L_lt_a {k d r q i : ℕ} (hk : 1 ≤ k) (hq : q ≤ 2 * k - 2) (hi : i < d) :
    q * d + i < (2 * k - 1) * d + r := by
  have h1 : q * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d hq
  have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
    have h := n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    have h2k : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [h2k] at h
    exact h.symm
  have h3 : q * d + i < (2 * k - 2) * d + d := by omega
  omega

theorem k_L_mid_lt_b {k d r i : ℕ} (hk : 1 ≤ k) (hi : i < d) :
    (2 * k - 1) * d + r + i < 2 * k * d + r := by
  have h2 : (2 * k - 1) * d + d = 2 * k * d :=
    (n_mul_pred_add (n := 2 * k) (m := d) (by omega)).symm
  have : (2 * k - 1) * d + i < 2 * k * d := by omega
  omega

theorem kyE_D_yb_lo {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hi : i < d)
    (hq : q ≤ 2 * k - 2) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - (2 * k * d + r)) = 1 := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set J := 2 * k * a with hJdef
  have hb0 : 0 < b := by
    rw [hbdef]
    have h1 : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
    omega
  have hJb : J = (2 * k - 2) * b + b + r := by
    rw [hJdef, hadef, hbdef]
    exact k_J_minus_b hk
  have hbd : b = (2 * k - 1) * d + r + d := by
    rw [hbdef]; exact k_b_def k d r hk
  have hrem : q * d + r + i < b := by
    have h1 : q * d + i < (2 * k - 1) * d + r := k_L_lt_a (r := r) hk hq hi
    omega
  have hval : J + q * d + i - b = (2 * k - 2) * b + (q * d + r + i) := by
    have hb2 : b = (2 * k - 1) * d + r + d := hbd
    rw [hJb]; omega
  have hltJ : J + q * d + i - b < J := by
    have hlt : q * d + i < b := by
      have h1 := k_L_lt_a (r := r) hk hq hi
      omega
    omega
  have hdiv : (J + q * d + i - b) / b = 2 * k - 2 := by
    rw [hval]
    exact div_mul_add (2 * k - 2) b (q * d + r + i) hb0 hrem
  have hlt' : 2 * k * ((2 * k - 1) * d + r) + q * d + i - (2 * k * d + r) <
      2 * k * ((2 * k - 1) * d + r) := by
    rw [← hadef, ← hbdef, ← hJdef]; exact hltJ
  rw [kyE_of_lt_J hlt', hdiv]
  have heven : (2 * k - 2) % 2 = 0 := by omega
  simp [heven]

theorem kyE_D_yb_mid {k d r i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hi : i < d) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + (2 * k - 1) * d + i - (2 * k * d + r)) = 1 := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set J := 2 * k * a with hJdef
  have hb0 : 0 < b := by
    rw [hbdef]
    have h1 : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
    omega
  have hJb : J = (2 * k - 2) * b + b + r := by
    rw [hJdef, hadef, hbdef]
    exact k_J_minus_b hk
  have haeq : a + i = (2 * k - 1) * d + r + i := rfl
  have hrem : a + i < b := by
    rw [haeq, hbdef]
    exact k_L_mid_lt_b (r := r) hk hi
  have hval : J + (2 * k - 1) * d + i - b = (2 * k - 2) * b + (a + i) := by
    rw [hJb, haeq]; omega
  have hltJ : J + (2 * k - 1) * d + i - b < J := by
    have hlt : (2 * k - 1) * d + i < b := by
      rw [hbdef]
      have h1 := k_L_mid_lt_b (r := r) hk hi
      omega
    omega
  have hdiv : (J + (2 * k - 1) * d + i - b) / b = 2 * k - 2 := by
    rw [hval]
    exact div_mul_add (2 * k - 2) b (a + i) hb0 hrem
  have hlt' : 2 * k * ((2 * k - 1) * d + r) + (2 * k - 1) * d + i - (2 * k * d + r) <
      2 * k * ((2 * k - 1) * d + r) := by
    rw [← hadef, ← hbdef, ← hJdef]; exact hltJ
  rw [kyE_of_lt_J hlt', hdiv]
  have heven : (2 * k - 2) % 2 = 0 := by omega
  simp [heven]


/-! ## More D-row neighbour values -/

theorem k_J_eq_b {k d r : ℕ} (hk : 1 ≤ k) :
    2 * k * ((2 * k - 1) * d + r) = (2 * k - 1) * (2 * k * d + r) + r := by
  have h := k_J_minus_b (k := k) (d := d) (r := r) hk
  have hm : (2 * k - 1) * (2 * k * d + r) =
      (2 * k - 2) * (2 * k * d + r) + (2 * k * d + r) :=
    n_mul_pred_add (n := 2 * k - 1) (m := 2 * k * d + r) (by omega)
  omega

theorem k_J_eq_pa {k d r : ℕ} (hk : 1 ≤ k) :
    2 * k * ((2 * k - 1) * d + r) = (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) :=
  n_mul_pred_add (n := 2 * k) (m := (2 * k - 1) * d + r) (by omega)

theorem kxE_of_L_odd {k d r c u : ℕ} (hk : 1 ≤ k) (hc : c = 2 * k - 1)
    (hu : u < (2 * k - 1) * d + r) :
    kxE k d r (c * ((2 * k - 1) * d + r) + u) = 0 := by
  have hq : c % 2 = 1 := by rw [hc]; omega
  have hcq : c < 2 * k := by omega
  have h := kxE_L_blk (k := k) (d := d) (r := r) (q := c) (u := u) hcq hu
  rw [h, if_neg (by omega : ¬ c % 2 = 0)]

theorem kyE_of_L_odd {k d r u : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (hlt : (2 * k - 1) * (2 * k * d + r) + u < 2 * k * ((2 * k - 1) * d + r))
    (hu : u < 2 * k * d + r) :
    kyE k d r ((2 * k - 1) * (2 * k * d + r) + u) = 0 := by
  have h := kyE_L_blk_of_lt (k := k) (d := d) (r := r) (q := 2 * k - 1) (u := u) hd hlt hu
  rw [h, if_neg (by omega : ¬ (2 * k - 1) % 2 = 0)]

theorem kxE_D_xa_mid {k d r i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hi : i < d) :
    kxE k d r (2 * k * ((2 * k - 1) * d + r) + (2 * k - 1) * d + i - ((2 * k - 1) * d + r)) = 0 := by
  set a := (2 * k - 1) * d + r with hadef
  set J := 2 * k * a with hJdef
  have ha0 : 0 < a := by rw [hadef]; omega
  have hJ := k_J_eq_pa (d := d) (r := r) hk
  rw [← hJdef, ← hadef] at hJ
  have hsub : J + (2 * k - 1) * d + i - a = J + i - r := by omega
  rw [hsub]
  by_cases hir : i < r
  · have hJr : J - r + i = (2 * k - 1) * a + (a - r + i) := by omega
    have hval : J + i - r = J - r + i := by omega
    rw [hval, hJr]
    exact kxE_of_L_odd hk (c := 2 * k - 1) rfl (by omega)
  · have hge : r ≤ i := by omega
    have hval : J + i - r = J + 0 * d + (i - r) := by omega
    have hoff : i - r < d := by omega
    have hcond : ¬ (0 + 1 ≤ 2 * k - 1 ∧ d - r ≤ i - r) := by omega
    have h := kxE_D_form hk hd hr hmr (q := 0) (i := i - r) (by omega) hoff
    have hEq : J + 0 * d + (i - r) = 2 * k * ((2 * k - 1) * d + r) + 0 * d + (i - r) := rfl
    rw [hval, hEq, h, if_neg hcond]

theorem kxE_D_xa_hi {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : 2 * k ≤ q) (hq' : q < 4 * k - 1) (hi : i < d) :
    kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - ((2 * k - 1) * d + r)) =
      if i < r then 1 else 0 := by
  set a := (2 * k - 1) * d + r with hadef
  set J := 2 * k * a with hJdef
  set t := q - (2 * k - 1) with htdef
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 2 * k - 1 := by omega
  have hqeq : q = (t - 1) + 2 * k := by omega
  have hsub0 : J + q * d + i - a = J + (t - 1) * d + (d + i - r) := by
    have h2kd : 2 * k * d = (2 * k - 1) * d + d :=
      n_mul_pred_add (n := 2 * k) (m := d) (by omega)
    rw [hqeq]
    have h1 : ((t - 1) + 2 * k) * d = (t - 1) * d + 2 * k * d := by ring
    have h2 : a = (2 * k - 1) * d + r := rfl
    omega
  rw [hsub0]
  by_cases hir : i < r
  · have hoff : d + i - r < d := by omega
    have hq1 : t - 1 < 4 * k - 1 := by omega
    have hcond : (t - 1) + 1 ≤ 2 * k - 1 ∧ d - r ≤ d + i - r := by omega
    have h := kxE_D_form hk hd hr hmr (q := t - 1) (i := d + i - r) hq1 hoff
    rw [h, if_pos hcond, if_pos hir]
  · have hge : r ≤ i := by omega
    have hoff : i - r < d := by omega
    have hq1 : t < 4 * k - 1 := by omega
    have hcond : ¬ (t + 1 ≤ 2 * k - 1 ∧ d - r ≤ i - r) := by omega
    have h := kxE_D_form hk hd hr hmr (q := t) (i := i - r) hq1 hoff
    have htd : t * d = (t - 1) * d + d := n_mul_pred_add (m := d) ht1
    have heq : J + (t - 1) * d + (d + i - r) =
        2 * k * ((2 * k - 1) * d + r) + t * d + (i - r) := by
      calc J + (t - 1) * d + (d + i - r) = J + ((t - 1) * d + d) + (i - r) := by omega
        _ = J + t * d + (i - r) := by rw [htd]
        _ = 2 * k * ((2 * k - 1) * d + r) + t * d + (i - r) := by rw [hJdef, hadef]
    rw [heq, h, if_neg hcond, if_neg hir]

theorem kyE_D_yb_hi {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : 2 * k ≤ q) (hq' : q < 4 * k - 1) (hi : i < d) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - (2 * k * d + r)) =
      if r ≤ i then 1 else 0 := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set J := 2 * k * a with hJdef
  set t := q - (2 * k - 1) with htdef
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 2 * k - 1 := by omega
  have hqeq : q = (t - 1) + 2 * k := by omega
  have hsub0 : J + q * d + i - b = J + (t - 1) * d + i - r := by
    rw [hqeq]
    have h1 : ((t - 1) + 2 * k) * d = (t - 1) * d + 2 * k * d := by ring
    have h2 : b = 2 * k * d + r := rfl
    omega
  have hJ := k_J_eq_b (d := d) (r := r) hk
  rw [← hJdef, ← hbdef] at hJ
  rw [hsub0]
  by_cases hir : i < r
  · have hcond : ¬ r ≤ i := by omega
    rw [if_neg hcond]
    by_cases ht : t = 1
    · have ht0 : t - 1 = 0 := by omega
      have hval : J + (t - 1) * d + i - r = (2 * k - 1) * b + i := by
        rw [ht0]; simp only [zero_mul, zero_add]
        have hJr : J = (2 * k - 1) * b + r := hJ
        calc J + i - r = ((2 * k - 1) * b + r) + i - r := by rw [hJr]
          _ = (2 * k - 1) * b + (r + i) - r := by rw [Nat.add_assoc]
          _ = (2 * k - 1) * b + (r + i - r) := by
              rw [Nat.add_sub_assoc (by omega : r ≤ r + i)]
          _ = (2 * k - 1) * b + i := by
              congr 1; omega
      rw [hval]
      have hlt : (2 * k - 1) * (2 * k * d + r) + i < 2 * k * ((2 * k - 1) * d + r) := by
        have hJ2 : J = (2 * k - 1) * (2 * k * d + r) + r := by rw [← hbdef]; exact hJ
        rw [hJdef, hadef] at hJ2
        omega
      exact kyE_of_L_odd hk hd hlt (by omega)
    · have ht2' : 2 ≤ t := by omega
      have hq1 : t - 2 < 4 * k - 1 := by omega
      have hoff : d + i - r < d := by omega
      have hcond1 : (t - 2) + 1 ≤ 2 * k - 1 := by omega
      have hcond2 : ¬ d + i - r < d - r := by omega
      have hre : J + (t - 1) * d + i - r = J + (t - 2) * d + (d + i - r) := by
        have htd : (t - 1) * d = (t - 2) * d + d := by
          rw [show t - 1 = (t - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      have h := kyE_D_form hk hd hr hmr (q := t - 2) (i := d + i - r) hq1 hoff
      rw [← hadef] at h
      rw [hre, h, if_pos hcond1, if_neg hcond2]
  · have hge : r ≤ i := by omega
    have hoff : i - r < d := by omega
    have hq1 : t - 1 < 4 * k - 1 := by omega
    have hcond1 : (t - 1) + 1 ≤ 2 * k - 1 := by omega
    have hcond2 : i - r < d - r := by omega
    have heq : J + (t - 1) * d + i - r = 2 * k * ((2 * k - 1) * d + r) + (t - 1) * d + (i - r) := by
      rw [hJdef, hadef]; omega
    have h := kyE_D_form hk hd hr hmr (q := t - 1) (i := i - r) hq1 hoff
    rw [heq, h, if_pos hcond1, if_pos hcond2, if_pos hge]

/-! ## D-row degree lemma -/

theorem kdeg_D {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q < 4 * k - 1) (hi : i < d) :
    (if (2 * k - 1) * d + r ≤
        2 * k * ((2 * k - 1) * d + r) + q * d + i then
        kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - ((2 * k - 1) * d + r))
      else 0) +
      (if 2 * k * d + r ≤ 2 * k * ((2 * k - 1) * d + r) + q * d + i then
        kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i - (2 * k * d + r))
      else 0) +
      kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) +
      kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) = 2 := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set J := 2 * k * a with hJdef
  have hJa : J = (2 * k - 1) * a + a := n_mul_pred_add (n := 2 * k) (m := a) (by omega)
  have hJb : J = (2 * k - 1) * b + r := by
    have h := k_J_eq_b (d := d) (r := r) hk
    rw [hJdef, hadef, hbdef]; exact h
  have hb0 : 0 < b := by rw [hbdef]; omega
  have hav : a ≤ J + q * d + i := by omega
  have hbv : b ≤ J + q * d + i := by
    have h := n_mul_pred_add (n := 2 * k - 1) (m := b) (by omega)
    have h2 : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [h2] at h
    have h3 : (2 * k - 1) * b ≤ J := by omega
    omega
  have hx : kxE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) =
      if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0 :=
    kxE_D_form hk hd hr hmr hq hi
  have hy : kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) =
      if q + 1 ≤ 2 * k - 1 then (if i < d - r then 1 else 0) else 1 :=
    kyE_D_form hk hd hr hmr hq hi
  have h1' : (2 * k - 1) * d + r ≤
      2 * k * ((2 * k - 1) * d + r) + q * d + i := hav
  have h2' : 2 * k * d + r ≤
      2 * k * ((2 * k - 1) * d + r) + q * d + i := hbv
  rw [if_pos h1', if_pos h2', hx, hy]
  rcases (by omega : q ≤ 2 * k - 2 ∨ q = 2 * k - 1 ∨ 2 * k ≤ q) with hlo | hmid | hhi
  · rw [kxE_D_xa_lo hk hd hr hmr hlo hi, kyE_D_yb_lo hk hd hr hi hlo]
    have hq1 : q + 1 ≤ 2 * k - 1 := by omega
    by_cases hm : d - r ≤ i
    · have hxi : (if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0) = 1 := if_pos (by omega)
      have hyi : (if i < d - r then 1 else 0) = 0 := if_neg (by omega)
      rw [hxi, if_pos hq1, hyi]
    · have hxi : (if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0) = 0 := if_neg (by omega)
      have hyi : (if i < d - r then 1 else 0) = 1 := if_pos (by omega)
      rw [hxi, if_pos hq1, hyi]
  · subst hmid
    rw [kxE_D_xa_mid hk hd hr hmr hi, kyE_D_yb_mid hk hd hr hi]
    have hq1 : ¬ (2 * k - 1) + 1 ≤ 2 * k - 1 := by omega
    have hxi : (if (2 * k - 1) + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0) = 0 := if_neg (by omega)
    rw [hxi]
    rw [if_neg hq1]
  · rw [kxE_D_xa_hi hk hd hr hmr hhi hq hi, kyE_D_yb_hi hk hd hr hmr hhi hq hi]
    have hq1 : ¬ q + 1 ≤ 2 * k - 1 := by omega
    have hxi : (if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0) = 0 := if_neg (by omega)
    rw [hxi, if_neg hq1]
    by_cases hir : i < r
    · have hri : ¬ r ≤ i := by omega
      rw [if_neg hri]
      rw [if_pos hir]
    · have hri : r ≤ i := by omega
      rw [if_pos hri]
      rw [if_neg hir]


/-! ## Right (reflected) region: `[E0, n)` -/

theorem k_a_le_b {k d r : ℕ} (hk : 1 ≤ k) : (2 * k - 1) * d + r ≤ 2 * k * d + r := by
  have h := k_b_def k d r hk
  omega

theorem k_a_le_J {k d r : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * d + r ≤ 2 * k * ((2 * k - 1) * d + r) := by
  set a := (2 * k - 1) * d + r
  have h := n_mul_pred_add (n := 2 * k) (m := a) (by omega)
  have hpos : 0 ≤ (2 * k - 1) * a := Nat.zero_le _
  omega

theorem k_a_lt_E0 {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    (2 * k - 1) * d + r < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
  have h1 : (2 * k - 1) * d + r ≤ 2 * k * ((2 * k - 1) * d + r) :=
    k_a_le_J (d := d) (r := r) hk
  have h2 : 0 < (4 * k - 1) * d := Nat.mul_pos (by omega) hd
  omega

theorem k_b_le_J {k d r : ℕ} (hk : 1 ≤ k) :
    2 * k * d + r ≤ 2 * k * ((2 * k - 1) * d + r) := by
  set a := (2 * k - 1) * d + r
  have hda : d ≤ a := by
    have hmul : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    have hzero : 0 ≤ (2 * k - 2) * d := Nat.zero_le _
    omega
  have h2ka : (2 * k) * a = (2 * k - 1) * a + a :=
    n_mul_pred_add (n := 2 * k) (m := a) (by omega)
  have hda2 : d ≤ (2 * k - 1) * a := by
    have h1 : a ≤ (2 * k - 1) * a := by
      have hmul : (2 * k - 1) * a = (2 * k - 2) * a + a :=
        n_mul_pred_add (n := 2 * k - 1) (m := a) (by omega)
      have hzero : 0 ≤ (2 * k - 2) * a := Nat.zero_le _
      omega
    omega
  have hb : 2 * k * d + r = a + d := k_b_def k d r hk
  show 2 * k * d + r ≤ 2 * k * a
  omega

theorem k_E0_minus_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d - ((2 * k - 1) * d + r) - 2 * k * ((2 * k - 1) * d + r)
      = (2 * k - 1) * d + (d - r) := by
  have hsum : (4 * k - 1) * d =
      ((2 * k - 1) * d + r) + ((2 * k - 1) * d + (d - r)) := by
    have h4 : 4 * k - 1 = (2 * k - 1) + (2 * k - 1) + 1 := by omega
    rw [h4, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hkey : (4 * k - 1) * d - ((2 * k - 1) * d + r) = (2 * k - 1) * d + (d - r) := by
    rw [hsum]
    exact Nat.add_sub_cancel_left _ _
  set X := 2 * k * ((2 * k - 1) * d + r)
  have ha_le : (2 * k - 1) * d + r ≤ (4 * k - 1) * d := by
    have h4 : 4 * k - 1 = (2 * k - 1) + 2 * k := by omega
    have hmul : (4 * k - 1) * d = (2 * k - 1) * d + 2 * k * d := by rw [h4, Nat.add_mul]
    have hr2 : r ≤ 2 * k * d := by
      have h2 : 0 ≤ 2 * k * d := Nat.zero_le _
      omega
    omega
  have h1 : X + (4 * k - 1) * d - ((2 * k - 1) * d + r) = X + ((4 * k - 1) * d - ((2 * k - 1) * d + r)) := by
    rw [Nat.add_sub_assoc ha_le]
  have h2 : X + (4 * k - 1) * d - ((2 * k - 1) * d + r) - X = (4 * k - 1) * d - ((2 * k - 1) * d + r) := by
    omega
  show X + (4 * k - 1) * d - ((2 * k - 1) * d + r) - X = _
  rw [h2, hkey]

theorem kxE_of_R_parity {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d)
    (h1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d) :
    kxE k d r v = if ((4 * k * (2 * k * d + r) - d - 1 - v) / ((2 * k - 1) * d + r)) % 2 = 1
      then 1 else 0 := kxE_of_R hk hd h1 h2

theorem kxE_right_alt {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d)
    (hva : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v - ((2 * k - 1) * d + r)) :
    (if (2 * k - 1) * d + r ≤ v then
        kxE k d r (v - ((2 * k - 1) * d + r)) else 0) + kxE k d r v = 1 := by
  have ha : 0 < (2 * k - 1) * d + r := by omega
  have hva_lt : v - ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d := by omega
  have hvnil : (2 * k - 1) * d + r ≤ v := by
    have hlt := k_a_lt_E0 (k := k) (d := d) (r := r) hk hd
    omega
  rw [if_pos hvnil]
  have h1 := kxE_of_R hk hd hva hva_lt
  have h2 := kxE_of_R hk hd hv1 hv2
  have hw : 4 * k * (2 * k * d + r) - d - 1 - (v - ((2 * k - 1) * d + r)) =
      (4 * k * (2 * k * d + r) - d - 1 - v) + ((2 * k - 1) * d + r) := by omega
  rw [h1, h2, hw, Nat.add_div_right _ ha]
  generalize (4 * k * (2 * k * d + r) - d - 1 - v) / ((2 * k - 1) * d + r) = q
  by_cases hp : q % 2 = 1
  · have hp1 : (q + 1) % 2 = 0 := by omega
    simp [hp, hp1]
  · have hp0 : q % 2 = 0 := by omega
    have hp1 : (q + 1) % 2 = 1 := by omega
    simp [hp0, hp1]

theorem kxE_right_first {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d)
    (hv3 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d +
        ((2 * k - 1) * d + r)) :
    (if (2 * k - 1) * d + r ≤ v then
        kxE k d r (v - ((2 * k - 1) * d + r)) else 0) + kxE k d r v = 1 := by
  set a := (2 * k - 1) * d + r with hadef
  set J := 2 * k * a with hJdef
  set E0 := J + (4 * k - 1) * d with hE0def
  have hsep : E0 - a - J = (2 * k - 1) * d + (d - r) := by
    rw [hE0def, hJdef, hadef]
    exact k_E0_minus_a hk hd hr
  have hJle : J ≤ E0 - a := by have hB : 0 ≤ (2 * k - 1) * d + (d - r) := Nat.zero_le _; omega
  have hav : a ≤ v := by
    have hlt' : a < E0 := by
      rw [hadef, hE0def, hJdef]
      exact k_a_lt_E0 (k := k) (d := d) (r := r) hk hd
    omega
  rw [if_pos hav]
  have hxv : kxE k d r v = 1 := by
    rw [kxE_of_R hk hd hv1 hv2]
    have hn : 4 * k * (2 * k * d + r) - d = E0 + J := by
      rw [hE0def, hJdef]; exact k_n_eq hk
    have hwge : (2 * k - 1) * a ≤ 4 * k * (2 * k * d + r) - d - 1 - v := by
      have h1 : (2 * k - 1) * a = J - a := by
        have h := k_J_eq_pa (k := k) (d := d) (r := r) hk
        have hJ' : J = (2 * k - 1) * a + a := hJdef.trans h
        omega
      omega
    have hwlt : 4 * k * (2 * k * d + r) - d - 1 - v < 2 * k * a := by
      have hasub : a ≤ v := hav
      omega
    have hq : (4 * k * (2 * k * d + r) - d - 1 - v) / a = 2 * k - 1 := by
      apply Nat.div_eq_of_lt_le hwge
      rw [show 2 * k - 1 + 1 = 2 * k by omega]
      exact hwlt
    rw [hq]
    have hodd : (2 * k - 1) % 2 = 1 := by omega
    simp [hodd]
  have hxprev : kxE k d r (v - a) = 0 := by
    have hlow : J ≤ v - a := by omega
    have hE0eq : E0 = a + J + ((2 * k - 1) * d + (d - r)) := by omega
    set q := (v - a - J) / d with hqdef
    set i := (v - a - J) % d with hidef
    have hi : i < d := Nat.mod_lt _ hd
    have hdm := Nat.div_add_mod (v - a - J) d
    have e1 : v - a - J = d * q + i := by
      have h := hdm
      rw [← hidef, ← hqdef] at h
      exact h.symm
    have hsplit : v - a = 2 * k * a + q * d + i := by
      have hq' : q * d = d * q := Nat.mul_comm q d
      calc v - a = J + (v - a - J) := (Nat.add_sub_of_le hlow).symm
        _ = J + (d * q + i) := by rw [e1]
        _ = J + (q * d + i) := by rw [hq']
        _ = 2 * k * a + (q * d + i) := by rw [hJdef]
        _ = 2 * k * a + q * d + i := by rw [Nat.add_assoc]
    have hdivq : (v - a - J) / d = q := hqdef.symm
    have hlowB : (2 * k - 1) * d + (d - r) ≤ v - a - J := by omega
    have hE0ge : E0 = a + J + ((2 * k - 1) * d + (d - r)) := hE0eq
    have hle1 : (2 * k - 1) * d ≤ v - a - J := by have hB := hlowB; omega
    have hq_ge : 2 * k - 1 ≤ q := by
      rw [← hdivq, Nat.le_div_iff_mul_le hd]
      exact hle1
    have hltB : v - a - J < (4 * k - 1) * d := by
      have hE0J : E0 - J = (4 * k - 1) * d := by rw [hE0def]; omega
      have hvE : v - a < E0 := by omega
      have hsub : v - a - J < E0 - J := by omega
      omega
    have hq_lt : q < 4 * k - 1 := by
      rw [← hdivq, Nat.div_lt_iff_lt_mul hd]
      exact hltB
    have hx := kxE_D_form hk hd hr hmr (q := q) (i := i) hq_lt hi
    have hx' : kxE k d r (v - a) = if q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i then 1 else 0 := by
      rw [← hadef] at hx
      rw [hsplit]
      exact hx
    rw [hx']
    have hcond : ¬ (q + 1 ≤ 2 * k - 1 ∧ d - r ≤ i) := by omega
    rw [if_neg hcond]
  rw [hxprev, hxv]

theorem kyE_right_alt {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d)
    (hvb : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v - (2 * k * d + r)) :
    (if 2 * k * d + r ≤ v then
        kyE k d r (v - (2 * k * d + r)) else 0) + kyE k d r v = 1 := by
  have hB0 : 0 < 2 * k * d + r := by omega
  have hbJ : 2 * k * d + r ≤ 2 * k * ((2 * k - 1) * d + r) := k_b_le_J (d := d) (r := r) hk
  have hJE : 2 * k * ((2 * k - 1) * d + r) <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d :=
    k_J_lt_E0 (k := k) (d := d) (r := r) hk hd
  have hbv : 2 * k * d + r ≤ v := by omega
  have hn : 4 * k * (2 * k * d + r) - d =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + 2 * k * ((2 * k - 1) * d + r) :=
    k_n_eq hk
  have hvb_lt : v - (2 * k * d + r) < 4 * k * (2 * k * d + r) - d := by
    rw [hn]; omega
  rw [if_pos hbv]
  have h1 := kyE_of_R hk hd hvb hvb_lt
  have h2 := kyE_of_R hk hd hv1 hv2
  have hw : 4 * k * (2 * k * d + r) - d - 1 - (v - (2 * k * d + r)) =
      (4 * k * (2 * k * d + r) - d - 1 - v) + (2 * k * d + r) := by
    rw [hn]; omega
  rw [h1, h2, hw, Nat.add_div_right _ hB0]
  generalize (4 * k * (2 * k * d + r) - d - 1 - v) / (2 * k * d + r) = q
  by_cases hp : q % 2 = 1
  · have hp1 : (q + 1) % 2 = 0 := by omega
    simp [hp, hp1]
  · have hp0 : q % 2 = 0 := by omega
    have hp1 : (q + 1) % 2 = 1 := by omega
    simp [hp0, hp1]


theorem kyE_D_form_sym {k d r q i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hq : q < 4 * k - 1) (hi : i < d) :
    kyE k d r (2 * k * ((2 * k - 1) * d + r) + q * d + i) =
      if q + 1 ≤ 2 * k - 1 then (if i < d - r then 1 else 0) else 1 :=
  kyE_D_form hk hd hr hmr hq hi

theorem k_E0_ge_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    (2 * k - 1) * d + r < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d :=
  k_a_lt_E0 hk hd


theorem kyE_right_first {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d)
    (hv3 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d +
        (2 * k * d + r)) :
    (if 2 * k * d + r ≤ v then
        kyE k d r (v - (2 * k * d + r)) else 0) + kyE k d r v = 1 := by
  set a := (2 * k - 1) * d + r with hadef
  set b := 2 * k * d + r with hbdef
  set J := 2 * k * a with hJdef
  set E0 := J + (4 * k - 1) * d with hE0def
  have hb0 : 0 < b := by rw [hbdef]; omega
  have hn : 4 * k * (2 * k * d + r) - d = E0 + J := by
    rw [hE0def, hJdef]; exact k_n_eq hk
  have hJb : J = (2 * k - 1) * b + r := by
    have h := k_J_eq_b (d := d) (r := r) hk
    rw [hJdef, hadef, hbdef]; exact h
  have h2b : (2 * k - 1) * b = (2 * k - 2) * b + b :=
    n_mul_pred_add (n := 2 * k - 1) (m := b) (by omega)
  have hbv : b ≤ v := by
    have hbJ : b ≤ J := by
      have h := k_b_le_J (d := d) (r := r) hk
      have hb' : b = 2 * k * d + r := hbdef
      have hJ' : J = 2 * k * ((2 * k - 1) * d + r) := hJdef
      rw [hb', hJ']; exact h
    have hJE : J < E0 := by rw [hE0def]; exact k_J_lt_E0 hk hd
    have hEv : E0 ≤ v := hv1
    omega
  rw [if_pos hbv]
  set s := v - E0 with hsdef
  have hs : v = E0 + s := by omega
  have hsltb : s < b := by omega
  have hw : 4 * k * (2 * k * d + r) - d - 1 - v = J - 1 - s := by omega
  have hyv : kyE k d r v = if s < r then 1 else 0 := by
    rw [kyE_of_R hk hd hv1 hv2, hw]
    by_cases hs_r : s < r
    · have hq : (J - 1 - s) / b = 2 * k - 1 := by
        have e : J - 1 - s = (2 * k - 1) * b + (r - 1 - s) := by omega
        rw [e, div_mul_add (2 * k - 1) b (r - 1 - s) hb0 (by omega)]
      rw [hq, if_pos hs_r]
      have hodd : (2 * k - 1) % 2 = 1 := by omega
      simp [hodd]
    · have hsge : r ≤ s := by omega
      have hq : (J - 1 - s) / b = 2 * k - 2 := by
        have hRlt : b + r - 1 - s < b := by omega
        have e : J - 1 - s = (2 * k - 2) * b + (b + r - 1 - s) := by omega
        rw [e, div_mul_add (2 * k - 2) b (b + r - 1 - s) hb0 hRlt]
      rw [hq, if_neg hs_r]
      have heven : (2 * k - 2) % 2 = 0 := by omega
      simp [heven]
  have hpast : kyE k d r (v - b) = if s < r then 0 else 1 := by
    have hvbs : v - b = E0 + s - b := by omega
    by_cases hs_r : s < r
    · have hbval : E0 + s - b =
          2 * k * ((2 * k - 1) * d + r) + (2 * k - 2) * d + ((d - r) + s) := by
        have h1 : (4 * k - 1) * d = 2 * k * d + (2 * k - 1) * d := by
          have h4 : 4 * k - 1 = 2 * k + (2 * k - 1) := by omega
          rw [h4, Nat.add_mul]
        have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
          n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
        rw [hE0def, hJdef, hadef, hbdef]
        omega
      have hoff : (d - r) + s < d := by omega
      have hq1 : (2 * k - 2) + 1 ≤ 2 * k - 1 := by omega
      have hx := kyE_D_form hk hd hr hmr (q := 2 * k - 2) (i := (d - r) + s) (by omega) (by omega)
      have hx' : kyE k d r (E0 + s - b) = 0 := by
        rw [hbval]
        rw [hx, if_pos hq1, if_neg (by omega : ¬ (d - r) + s < d - r)]
      rw [hvbs, hx', if_pos hs_r]
    · have hsge : r ≤ s := by omega
      have hbval : E0 + s - b =
          2 * k * ((2 * k - 1) * d + r) + (2 * k - 1) * d + (s - r) := by
        have h1 : (4 * k - 1) * d = 2 * k * d + (2 * k - 1) * d := by
          have h4 : 4 * k - 1 = 2 * k + (2 * k - 1) := by omega
          rw [h4, Nat.add_mul]
        have h2 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
          n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
        rw [hE0def, hJdef, hadef, hbdef]
        omega
      have hslt2 : s - r < 2 * k * d := by
        have hb' : 2 * k * d = b - r := by rw [hbdef]; omega
        omega
      set q := (s - r) / d with hqdef
      set i := (s - r) % d with hidef
      have hi : i < d := Nat.mod_lt _ hd
      have hdm := Nat.div_add_mod (s - r) d
      have hsr : s - r = q * d + i := by
        have h := hdm
        rw [← hidef, ← hqdef] at h
        have hsw : d * q = q * d := Nat.mul_comm d q
        omega
      have hq_lt1 : q < 2 * k := by
        have hqq : q = (s - r) / d := hqdef.symm
        rw [hqq, Nat.div_lt_iff_lt_mul hd]
        have hmul : d * (2 * k) = 2 * k * d := Nat.mul_comm _ _
        omega
      by_cases hqs : q ≤ 2 * k - 2
      · -- s < a
        have hval3 : E0 + s - b =
            2 * k * ((2 * k - 1) * d + r) + ((2 * k - 1) + q) * d + i := by
          have e : ((2 * k - 1) + q) * d = (2 * k - 1) * d + q * d := Nat.add_mul _ _ _
          have hsreq : (2 * k - 1) * d + q * d + i = (2 * k - 1) * d + (s - r) := by
            have h' : q * d + i = s - r := hsr.symm
            calc (2 * k - 1) * d + q * d + i = (2 * k - 1) * d + (q * d + i) := by omega
              _ = (2 * k - 1) * d + (s - r) := by rw [h']
          have hcomb : 2 * k * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + q * d) + i =
              2 * k * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + q * d + i) := by omega
          rw [hbval, e, hcomb, hsreq]
          omega
        have hq_lt : (2 * k - 1) + q < 4 * k - 1 := by omega
        have hnt : ¬ ((2 * k - 1) + q + 1 ≤ 2 * k - 1) := by
          have hlt : 2 * k - 1 < (2 * k - 1) + q + 1 := by
            rw [Nat.add_assoc]
            exact Nat.lt_add_of_pos_right (Nat.succ_pos q)
          exact not_le.mpr hlt
        have hx := kyE_D_form hk hd hr hmr (q := (2 * k - 1) + q) (i := i) hq_lt hi
        have hx' : kyE k d r (E0 + s - b) = 1 := by
          rw [hval3, hx, if_neg hnt]
        rw [hvbs, hx', if_neg hs_r]
      · -- q = 2k - 1, row 4k-2
        have hqeq : q = 2 * k - 1 := by omega
        have hval3 : E0 + s - b =
            2 * k * ((2 * k - 1) * d + r) + (4 * k - 2) * d + i := by
          have h4 : (4 * k - 2) * d = (2 * k - 1) * d + (2 * k - 1) * d := by
            rw [← Nat.add_mul, show 4 * k - 2 = (2 * k - 1) + (2 * k - 1) by omega]
          have hsr' : s - r = (2 * k - 1) * d + i := by rw [← hqeq, hsr]
          rw [hbval, h4]
          rw [show 2 * k * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + (2 * k - 1) * d) + i =
              2 * k * ((2 * k - 1) * d + r) + (2 * k - 1) * d + ((2 * k - 1) * d + i) by omega]
          rw [← hsr']
        have hq_lt : 4 * k - 2 < 4 * k - 1 := by omega
        have hnt : ¬ (4 * k - 2 + 1 ≤ 2 * k - 1) := by omega
        have hx := kyE_D_form hk hd hr hmr (q := 4 * k - 2) (i := i) hq_lt hi
        have hx' : kyE k d r (E0 + s - b) = 1 := by
          rw [hval3, hx, if_neg hnt]
        rw [hvbs, hx', if_neg hs_r]
  rw [hyv, hpast]
  by_cases hs_r : s < r
  · simp [hs_r]
  · simp [hs_r]

theorem kyE_right_general {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d) :
    (if 2 * k * d + r ≤ v then
        kyE k d r (v - (2 * k * d + r)) else 0) + kyE k d r v = 1 := by
  have hB0 : 0 < 2 * k * d + r := by omega
  have hJE : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + (2 * k * d + r) := by omega
  have hJ := k_J_lt_E0 (k := k) (d := d) (r := r) hk hd
  have hn : 4 * k * (2 * k * d + r) - d =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + 2 * k * ((2 * k - 1) * d + r) :=
    k_n_eq hk
  by_cases hlt : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v - (2 * k * d + r)
  · exact kyE_right_alt hk hd hr hmr hv1 hv2 hlt
  · have hv3 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + (2 * k * d + r) := by
      omega
    exact kyE_right_first hk hd hr hmr hv1 hv2 hv3

theorem kxE_right_general {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d) :
    (if (2 * k - 1) * d + r ≤ v then
        kxE k d r (v - ((2 * k - 1) * d + r)) else 0) + kxE k d r v = 1 := by
  by_cases hlt : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v - ((2 * k - 1) * d + r)
  · exact kxE_right_alt hk hd hr hmr hv1 hv2 hlt
  · have hv3 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + ((2 * k - 1) * d + r) := by
      omega
    exact kxE_right_first hk hd hr hmr hv1 hv2 hv3

theorem k_D_lt_E0_of {k d r q i : ℕ} (hk : 1 ≤ k) (hq : q < 4 * k - 1) (hi : i < d) :
    2 * k * ((2 * k - 1) * d + r) + q * d + i <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
  have h1 : q * d ≤ (4 * k - 2) * d := Nat.mul_le_mul_right d (by omega)
  have h2 : (4 * k - 2) * d + d = (4 * k - 1) * d := by
    rw [n_mul_pred_add (n := 4 * k - 1) (m := d) (by omega)]
    congr 1 <;> omega
  have h3 : q * d + i < (4 * k - 1) * d := by omega
  omega

theorem kEtab_deg {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (hv : v < 4 * k * (2 * k * d + r) - d) :
    (if (2 * k - 1) * d + r ≤ v then
        kxE k d r (v - ((2 * k - 1) * d + r)) else 0) +
      (if 2 * k * d + r ≤ v then kyE k d r (v - (2 * k * d + r)) else 0) +
      kxE k d r v + kyE k d r v = 2 := by
  have hJE : 2 * k * ((2 * k - 1) * d + r) <
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := k_J_lt_E0 hk hd
  have hE0n : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      4 * k * (2 * k * d + r) - d := k_E0_le_n hk
  by_cases h1 : v < 2 * k * ((2 * k - 1) * d + r)
  · have hx := kdeg_left_x hk hd hr hmr (v := v) h1
    have hy := kdeg_left_y hk hd hr hmr (v := v) h1
    omega
  · by_cases h2 : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
    · -- D region
      set J := 2 * k * ((2 * k - 1) * d + r) with hJdef
      set q := (v - J) / d with hqdef
      set i := (v - J) % d with hidef
      have hi : i < d := Nat.mod_lt _ hd
      have hsplit : J + q * d + i = v := by
        have h := Nat.div_add_mod (v - J) d
        have hqd : d * q = q * d := Nat.mul_comm d q
        rw [← hidef, ← hqdef] at h
        omega
      have hqlt : q < 4 * k - 1 := by
        have hltJ : v - J < (4 * k - 1) * d := by
          have h' := h2  -- v < J + (4k-1)d
          rw [hJdef] at h'; omega
        have hdvd : d * q ≤ v - J := by
          have h := Nat.div_add_mod (v - J) d
          rw [← hidef, ← hqdef] at h
          omega
        have hdmul : d * q < d * (4 * k - 1) := by
          have hc : d * (4 * k - 1) = (4 * k - 1) * d := Nat.mul_comm d (4 * k - 1)
          omega
        exact Nat.lt_of_mul_lt_mul_left hdmul
      have hd3 := kdeg_D hk hd hr hmr hqlt hi
      rw [← hsplit]
      exact hd3
    · -- right region
      have hv1 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v := by omega
      have hv2 : v < 4 * k * (2 * k * d + r) - d := hv
      have hx := kxE_right_general hk hd hr hmr hv1 hv2
      have hy := kyE_right_general hk hd hr hmr hv1 hv2
      omega

end Leaper
