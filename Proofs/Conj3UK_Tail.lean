import Proofs.Conj3UK_Cells
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: unconditional tail vanishing

For every defect sequence `kk` satisfying the `bits` equations `IsKBits k d r F kk`
(`k >= 2`, `0 < r < d < 2r`, `gcd r d = 1`), the defect vanishes on the tail
`[Qb, n)`, where `Qb = (4k-2)b` and `n = 4kb - d`; and `n - Qb = a + b`.

Outline:
* the explicit table gives `kyE = 0` on `[n-b, n)`, `kxE = 0` on `[n-a, n)` and
  `kxE = 1` on `[n-b, n-a)`;
* hence on the tail `z_w = kk (Qb + w)` (`0 <= w < a+b`) the bits telescope to
  `z_{(w+b) mod (a+b)} = - z_w`;
* `d` odd: `a + b` is odd, `L` iterations return to `w` with sign `(-1)^L = -1`;
* `d` even: the alternating pattern is the unique homogeneous solution, and the
  `4k`-row telescoping chain gives `kk (nb + delta) <= 0` for
  `delta = 0, 1`, forcing the constant to vanish.

Arithmetic note: `(2k-1)d = d + (2k-2)d` and powers `(2k)^m` are kept as atoms when
applying `omega`; product identities between different bases are proved separately
(`ring` after casting to `ℤ`, or explicit induction).
-/

namespace Leaper

open SimpleGraph

/-! ## Parameter arithmetic -/

theorem ktail_r_ge_two {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) : 2 ≤ r := by
  by_contra h
  have h0 : r = 0 ∨ r = 1 := by omega
  rcases h0 with h0 | h1 <;> omega

theorem ktail_a_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < (2 * k - 1) * d + r := k_cell_a_pos hk hd

theorem ktail_b_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < 2 * k * d + r := k_cell_b_pos hk hd

theorem ktail_a_lt_b {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    (2 * k - 1) * d + r < 2 * k * d + r := by
  have h := k_b_def k d r hk
  have h2 : (2 * k - 1) * d + d = 2 * k * d := by omega
  have h3 : (2 * k - 1) * d ≤ (2 * k - 1) * d + d := Nat.le_add_right _ _
  omega

theorem ktail_d_lt_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) :
    d < (2 * k - 1) * d + r := by
  have h1 : d ≤ (2 * k - 1) * d := k_pred_d_ge (k := k) (d := d) hk
  omega

theorem ktail_b_lt_two_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) :
    2 * k * d + r < 2 * ((2 * k - 1) * d + r) := by
  have h1 : 2 * k * d = (2 * k - 1) * d + d := by
    have h4 : (2 * k - 1) + 1 = 2 * k := by omega
    calc 2 * k * d = ((2 * k - 1) + 1) * d := by rw [h4]
      _ = (2 * k - 1) * d + 1 * d := Nat.add_mul _ _ _
      _ = (2 * k - 1) * d + d := by rw [Nat.one_mul]
  have h2 : ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) =
      2 * ((2 * k - 1) * d + r) := by ring
  have h3 : d < (2 * k - 1) * d + r := ktail_d_lt_a hk hd hr hmr
  omega

theorem ktail_n_eq_full {k d r : ℕ} (hk : 1 ≤ k) :
    4 * k * (2 * k * d + r) - d =
      4 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
  have h := k_n_eq (k := k) (d := d) (r := r) hk
  have h2 : 2 * k * ((2 * k - 1) * d + r) + 2 * k * ((2 * k - 1) * d + r) =
      4 * k * ((2 * k - 1) * d + r) := by
    have h4 : 4 * k = 2 * k + 2 * k := by omega
    rw [h4, Nat.add_mul]
  have h3 : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d +
      2 * k * ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by omega
  omega

theorem ktail_n_eq_Qb_add {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d =
      kQb k d r + (2 * k * d + r) + ((2 * k - 1) * d + r) :=
  k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd

theorem ktail_na_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) =
      kQb k d r + (2 * k * d + r) := by
  have h := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  set a := (2 * k - 1) * d + r
  set b := 2 * k * d + r
  have : kQb k d r + b + a - a = kQb k d r + b := by omega
  omega

theorem ktail_nb_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - (2 * k * d + r) =
      kQb k d r + ((2 * k - 1) * d + r) :=
  k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk hd

theorem ktail_na_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) <
      4 * k * (2 * k * d + r) - d := by
  have ha := ktail_a_pos (k := k) (d := d) (r := r) hk hd
  have hn := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb := ktail_b_pos (k := k) (d := d) (r := r) hk hd
  omega

theorem ktail_nb_lt_na {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - (2 * k * d + r) <
      4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) := by
  have h := ktail_a_lt_b (k := k) (d := d) (r := r) hk hd
  have hn := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha := ktail_a_pos (k := k) (d := d) (r := r) hk hd
  have hb := ktail_b_pos (k := k) (d := d) (r := r) hk hd
  omega

theorem ktail_b_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * k * d + r < 4 * k * (2 * k * d + r) - d :=
  k_b_lt_n (k := k) (d := d) (r := r) hk hd

theorem ktail_Qb_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    kQb k d r < 4 * k * (2 * k * d + r) - d := by
  have h := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha := ktail_a_pos (k := k) (d := d) (r := r) hk hd
  have hb := ktail_b_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- `4k b = 4k a + 4k d` in `ℕ` (via `b = a + d`). -/
theorem ktail_4k_b_add {k d r : ℕ} (hk : 1 ≤ k) :
    4 * k * ((2 * k - 1) * d + r) + 4 * k * d = 4 * k * (2 * k * d + r) := by
  rw [← Nat.mul_add]
  congr 1
  exact (k_b_def k d r hk).symm

/-- `(4k-1) b + b = 4k b`. -/
theorem ktail_4k1_b_add {k d r : ℕ} (hk : 1 ≤ k) :
    (4 * k - 1) * (2 * k * d + r) + (2 * k * d + r) = 4 * k * (2 * k * d + r) := by
  have h4 : 4 * k - 1 + 1 = 4 * k := by omega
  calc (4 * k - 1) * (2 * k * d + r) + (2 * k * d + r)
      = ((4 * k - 1) + 1) * (2 * k * d + r) := by rw [Nat.add_mul, Nat.one_mul]
    _ = 4 * k * (2 * k * d + r) := by rw [h4]

/-- `(4k-1) a + a = 4k a`. -/
theorem ktail_4k1_a_add {k d r : ℕ} (hk : 1 ≤ k) :
    (4 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) =
      4 * k * ((2 * k - 1) * d + r) := by
  have h4 : 4 * k - 1 + 1 = 4 * k := by omega
  calc (4 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r)
      = ((4 * k - 1) + 1) * ((2 * k - 1) * d + r) := by rw [Nat.add_mul, Nat.one_mul]
    _ = 4 * k * ((2 * k - 1) * d + r) := by rw [h4]

/-- `n - a = (4k-1) b`. -/
theorem ktail_na_eq_4k1b {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) = (4 * k - 1) * (2 * k * d + r) := by
  have h4 := ktail_4k1_b_add (k := k) (d := d) (r := r) hk
  have hb := ktail_b_pos (k := k) (d := d) (r := r) hk hd
  have h := k_b_def k d r hk
  -- 4kb - d - a = 4kb - b
  omega

/-- `n - b = (4k-2) b + a`. -/
theorem ktail_nb_eq_Qb_a {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - (2 * k * d + r) = (4 * k - 2) * (2 * k * d + r) + ((2 * k - 1) * d + r) :=
  k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk hd

/-- `E0 <= n - a`: `2ka + (4k-1)d <= (4k-1)b`. -/
theorem ktail_E0_le_na {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) := by
  have hna := ktail_na_eq_4k1b (k := k) (d := d) (r := r) hk hd
  -- (4k-1) a + (4k-1) d = (4k-1) b
  have hsplit : (4 * k - 1) * (2 * k * d + r) =
      (4 * k - 1) * ((2 * k - 1) * d + r) + (4 * k - 1) * d := by
    rw [k_b_def k d r hk, Nat.mul_add]
  have hle : 2 * k * ((2 * k - 1) * d + r) ≤ (4 * k - 1) * ((2 * k - 1) * d + r) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hna, hsplit]
  omega

/-- `E0 <= n - b` for `k >= 2`: `2ka + (4k-1)d <= (4k-2)b + a`. -/
theorem ktail_E0_le_nb {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hnb := ktail_nb_eq (k := k) (d := d) (r := r) hk1 hd
  have hQ : kQb k d r = (4 * k - 2) * b := rfl
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk1
  -- RHS (with n-b = Qb + a) equals (4k-1) a + (4k-2) d
  have hEq : (4 * k - 2) * b + a = (4 * k - 1) * a + (4 * k - 2) * d := by
    have h4 : 4 * k - 1 = (4 * k - 2) + 1 := by omega
    rw [hbd, h4, Nat.add_mul, Nat.one_mul]
    ring
  have hle1 : d ≤ (2 * k - 1) * a := by
    have hda : d ≤ a := by
      have h := k_pred_d_ge (k := k) (d := d) hk1
      omega
    have hm : 1 ≤ 2 * k - 1 := by omega
    have := Nat.mul_le_mul_right a hm
    rw [Nat.one_mul] at this
    omega
  have hsplit : (4 * k - 1) * a = 2 * k * a + (2 * k - 1) * a := by
    rw [show 4 * k - 1 = 2 * k + (2 * k - 1) by omega, Nat.add_mul]
  have hdsp : (4 * k - 1) * d = (4 * k - 2) * d + d := by
    rw [show 4 * k - 1 = (4 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [hnb, hQ, hEq, hsplit]
  omega

/-! ## Tail E-table facts -/

/-- On `[n - b, n)`: `kyE = 0`. -/
theorem ktail_kyE_zero {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (h1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d) :
    kyE k d r v = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hE0 := ktail_E0_le_nb (k := k) (d := d) (r := r) hk hd
  have hnb := ktail_nb_eq (k := k) (d := d) (r := r) hk1 hd
  set n := 4 * k * (2 * k * d + r) - d with hn
  set b := 2 * k * d + r with hb
  have hve : 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤ v := by omega
  have hqb : n - 1 - v < b := by omega
  rw [kyE_of_R hk1 hd hve h2]
  have hq : (n - 1 - v) / b = 0 := Nat.div_eq_of_lt hqb
  show (if ((n - 1 - v) / b) % 2 = 1 then (1 : ℕ) else 0) = 0
  simp [hq]

/-- On `[n - a, n)`: `kxE = 0`. -/
theorem ktail_kxE_zero {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (h1 : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d) :
    kxE k d r v = 0 := by
  have hE0 := ktail_E0_le_na (k := k) (d := d) (r := r) hk hd
  have hna := ktail_na_eq (k := k) (d := d) (r := r) hk hd
  set n := 4 * k * (2 * k * d + r) - d with hn
  set a := (2 * k - 1) * d + r with ha
  have hve : 2 * k * a + (4 * k - 1) * d ≤ v := by omega
  have hqb : n - 1 - v < a := by omega
  rw [kxE_of_R hk hd (by omega) h2]
  have hq : (n - 1 - v) / a = 0 := Nat.div_eq_of_lt hqb
  show (if ((n - 1 - v) / a) % 2 = 1 then (1 : ℕ) else 0) = 0
  simp [hq]

/-- On `[n - b, n - a)`: `kxE = 1`. -/
theorem ktail_kxE_one {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {v : ℕ} (h1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ v)
    (h2 : v < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r)) :
    kxE k d r v = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hE0 := ktail_E0_le_nb (k := k) (d := d) (r := r) hk hd
  have hnb := ktail_nb_eq (k := k) (d := d) (r := r) hk1 hd
  have hna := ktail_na_eq (k := k) (d := d) (r := r) hk1 hd
  have hvn : v < 4 * k * (2 * k * d + r) - d := by omega
  set n := 4 * k * (2 * k * d + r) - d with hn
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hve : 2 * k * a + (4 * k - 1) * d ≤ v := by omega
  have hlo : a ≤ n - 1 - v := by omega
  have hhi : n - 1 - v < 2 * a := by
    have hba := ktail_b_lt_two_a (k := k) (d := d) (r := r) hk1 hd hr
    omega
  have hq : (n - 1 - v) / a = 1 := by
    apply Nat.div_eq_of_lt_le
    · show 1 * a ≤ n - 1 - v
      omega
    · show n - 1 - v < (1 + 1) * a
      omega
  rw [kxE_of_R hk1 hd hve hvn, hq]
  show (if (1 : ℕ) % 2 = 1 then (1 : ℕ) else 0) = 1
  simp

/-! ## Tail relations from the bits equations -/

theorem ktail_rel_y {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {v : ℕ}
    (hv1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d) :
    kk v = -lagZK kk ((2 * k - 1) * d + r) v := by
  obtain ⟨-, hy⟩ := hbits v hv2
  have hB : indB F (2 * k * d + r) v = 0 := kindB_zero_of_ge (by omega)
  have hyE : kyE k d r v = 0 := ktail_kyE_zero hk hd hr hmr hv1 hv2
  rw [hB, hyE] at hy
  omega

theorem ktail_rel_x_zero {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {v : ℕ}
    (hv1 : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d) :
    kk v = -lagZK kk (2 * k * d + r) v := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hx, -⟩ := hbits v hv2
  have hA : indA F ((2 * k - 1) * d + r) v = 0 := kindA_zero_of_ge (by omega)
  have hxE : kxE k d r v = 0 := ktail_kxE_zero hk1 hd hr hmr hv1 hv2
  rw [hA, hxE] at hx
  omega

theorem ktail_rel_x_one {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {v : ℕ}
    (hv1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ v)
    (hv2 : v < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r)) :
    kk v + lagZK kk (2 * k * d + r) v = -1 ∨
      kk v + lagZK kk (2 * k * d + r) v = 0 := by
  have hvn : v < 4 * k * (2 * k * d + r) - d := by omega
  obtain ⟨hx, -⟩ := hbits v hvn
  have hxE : kxE k d r v = 1 := ktail_kxE_one hk hd hr hmr hv1 hv2
  rw [hxE] at hx
  have hle := indA_le_one (E := F) ((2 * k - 1) * d + r) v
  omega

/-! ## The flip relation on the tail -/

/-- `z_w = kk (Qb + w)`. -/
def ktailZ (k d r : ℕ) (kk : ℕ → ℤ) (w : ℕ) : ℤ :=
  kk (kQb k d r + w)

theorem ktail_L_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < (2 * k * d + r) + ((2 * k - 1) * d + r) := by
  have ha := ktail_a_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- The homogeneous tail relation: `z_{(w+b) mod L} = - z_w` for `w < L = a + b`. -/
theorem ktail_flip {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ}
    (hw : w < (2 * k * d + r) + ((2 * k - 1) * d + r)) :
    ktailZ k d r kk ((w + (2 * k * d + r)) %
        ((2 * k * d + r) + ((2 * k - 1) * d + r))) =
      - ktailZ k d r kk w := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set L := b + a with hL
  set n := 4 * k * b - d with hn
  have ha0 : 0 < a := by rw [ha]; exact ktail_a_pos hk1 hd
  have hL' : (2 * k * d + r) + ((2 * k - 1) * d + r) = L := by rw [hL, ha, hb]
  have hQba : kQb k d r + a = n - b := by
    have h := ktail_nb_eq (k := k) (d := d) (r := r) hk1 hd
    rw [← ha, ← hb, ← hn] at h
    exact h.symm
  have hQbb : kQb k d r + b = n - a := by
    have h := ktail_na_eq (k := k) (d := d) (r := r) hk1 hd
    rw [← ha, ← hb, ← hn] at h
    exact h.symm
  have hQbL : kQb k d r + L = n := by
    have h := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk1 hd
    have h2 : L = (2 * k * d + r) + ((2 * k - 1) * d + r) := by rw [hL, ha, hb]
    rw [h2, hn]
    omega
  by_cases hlt : w + b < L
  · have hmod : (w + b) % L = w + b := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hv1 : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) ≤
        kQb k d r + (w + b) := by
      rw [ktail_na_eq hk1 hd]
      omega
    have hv2 : kQb k d r + (w + b) < n := by omega
    have hrel := ktail_rel_x_zero hk hd hr hmr hbits hv1 hv2
    have hlag : lagZK kk b (kQb k d r + (w + b)) = kk (kQb k d r + w) := by
      simp only [lagZK, if_pos (by omega : b ≤ kQb k d r + (w + b))]
      congr 1
      omega
    rw [hlag] at hrel
    simp only [ktailZ]
    rw [hrel]
  · have hge : a ≤ w := by omega
    have hmod : (w + b) % L = w - a := by
      have h1 : w + b = L + (w - a) := by omega
      rw [h1, show L + (w - a) = (w - a) + L * 1 by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hv1 : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ kQb k d r + w := by
      rw [ktail_nb_eq hk1 hd]
      omega
    have hv2 : kQb k d r + w < n := by omega
    have hrel := ktail_rel_y hk hd hr hmr hbits hv1 hv2
    have hlag : lagZK kk a (kQb k d r + w) = kk (kQb k d r + (w - a)) := by
      simp only [lagZK, if_pos (by omega : a ≤ kQb k d r + w)]
      congr 1
      omega
    rw [hlag] at hrel
    simp only [ktailZ]
    rw [hrel, neg_neg]

/-! ## Iterating the flip -/

theorem ktail_flip_iter {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {w : ℕ}
    (hw : w < (2 * k * d + r) + ((2 * k - 1) * d + r)) :
    ∀ i : ℕ, ktailZ k d r kk
        ((w + i * (2 * k * d + r)) % ((2 * k * d + r) + ((2 * k - 1) * d + r))) =
      (-1 : ℤ) ^ i * ktailZ k d r kk w := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set L := b + a with hL
  have ha0 : 0 < a := by rw [ha]; exact ktail_a_pos hk1 hd
  have hL' : (2 * k * d + r) + ((2 * k - 1) * d + r) = L := by rw [hL, ha, hb]
  have hwL : w < L := by rw [← hL'] at hw; exact hw
  have hbL : b < L := by rw [hL]; omega
  have hL0 : 0 < L := by omega
  intro i
  induction i with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, one_mul]
    rw [Nat.mod_eq_of_lt hwL]
  | succ i ih =>
    have h1 : w + (i + 1) * b = (w + i * b) + b := by ring
    have hstep : (w + (i + 1) * b) % L = ((w + i * b) % L + b) % L := by
      rw [h1, Nat.add_mod (w + i * b) b L, Nat.mod_eq_of_lt hbL]
    rw [hstep]
    have hlt : (w + i * b) % L < L := Nat.mod_lt _ hL0
    have hfl := ktail_flip hk hd hr hmr hbits (w := (w + i * b) % L) (by
      rw [← hL']; exact hlt)
    rw [← hL'] at hfl
    rw [hfl, ih]
    rw [pow_succ]
    ring

/-! ## Odd `d`: the tail vanishes -/

theorem ktail_L_odd {k d r : ℕ} (hk : 1 ≤ k) (hdO : Odd d) :
    Odd ((2 * k * d + r) + ((2 * k - 1) * d + r)) := by
  obtain ⟨m, hm⟩ := hdO
  set u := 2 * k - 1 with hu
  have hL : (2 * k * d + r) + ((2 * k - 1) * d + r) = 2 * (u * d + m + r) + 1 := by
    have hk2 : 2 * k = u + 1 := by omega
    have e1 : 2 * k * d = u * d + d := by rw [hk2, Nat.add_mul, Nat.one_mul]
    have e2 : (2 * k - 1) * d = u * d := by rw [← hu]
    rw [e1, e2, hm]
    have h3 : u * (2 * m + 1) = 2 * (u * m) + u := by ring
    omega
  rw [hL]
  exact ⟨u * d + m + r, rfl⟩

theorem ktail_zero_odd {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) (hdO : Odd d)
    {w : ℕ} (hw : w < (2 * k * d + r) + ((2 * k - 1) * d + r)) :
    ktailZ k d r kk w = 0 := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set L := b + a with hL
  have hL' : (2 * k * d + r) + ((2 * k - 1) * d + r) = L := by rw [hL, ha, hb]
  have hwL : w < L := by rw [← hL'] at hw; exact hw
  have hiter := ktail_flip_iter hk hd hr hmr hbits (w := w) hw L
  rw [hL'] at hiter
  have hmod : (w + L * b) % L = w := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwL]
  rw [hmod] at hiter
  have hLodd : Odd L := by
    rw [← hL']
    exact ktail_L_odd hk1 hdO
  have hneg : (-1 : ℤ) ^ L = -1 := hLodd.neg_one_pow
  rw [hneg] at hiter
  omega


/-! ## Even `d`: parity of `a`, `b`, `L` and the coprimality `gcd(b, L) = 1` -/

theorem ktail_r_odd {d r : ℕ} (hdE : Even d) (hcop : Nat.Coprime r d) : Odd r := by
  by_contra hc
  have hrE : Even r := Nat.not_odd_iff_even.mp hc
  obtain ⟨k₁, hk₁⟩ := hdE
  obtain ⟨k₂, hk₂⟩ := hrE
  have hcop2 : Nat.Coprime (2 * k₂) (2 * k₁) := by
    have e1 : 2 * k₂ = r := by omega
    have e2 : 2 * k₁ = d := by omega
    rw [e1, e2]; exact hcop
  have h2dvd : 2 ∣ Nat.gcd (2 * k₂) (2 * k₁) :=
    Nat.dvd_gcd (dvd_mul_right 2 k₂) (dvd_mul_right 2 k₁)
  rw [hcop2] at h2dvd
  omega

theorem ktail_a_odd {k d r : ℕ} (hk : 1 ≤ k) (hdE : Even d) (hrO : Odd r) :
    Odd ((2 * k - 1) * d + r) := by
  obtain ⟨m, hm⟩ := hdE
  obtain ⟨j, hj⟩ := hrO
  refine ⟨(2 * k - 1) * m + j, ?_⟩
  rw [hm, hj]
  ring

theorem ktail_b_odd {k d r : ℕ} (hdE : Even d) (hrO : Odd r) :
    Odd (2 * k * d + r) := by
  obtain ⟨m, hm⟩ := hdE
  obtain ⟨j, hj⟩ := hrO
  refine ⟨k * (2 * m) + j, ?_⟩
  rw [hm, hj]
  ring

theorem ktail_gcd_a_d {k d r : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime r d) :
    Nat.gcd ((2 * k - 1) * d + r) d = 1 := by
  have h : (2 * k - 1) * d + r = r + d * (2 * k - 1) := by ring
  have h2 : Nat.gcd ((2 * k - 1) * d + r) d = Nat.gcd r d := by
    rw [h, Nat.gcd_add_mul_left_left]
  rw [h2]
  exact hcop

theorem ktail_gcd_b_L {k d r : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime r d) :
    Nat.Coprime (2 * k * d + r) ((2 * k * d + r) + ((2 * k - 1) * d + r)) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk
  have h1 : Nat.gcd b (b + a) = Nat.gcd a b := by
    rw [Nat.add_comm b a, Nat.gcd_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
  have h2 : Nat.gcd a b = Nat.gcd a d := by
    rw [hbd, Nat.add_comm a d, Nat.gcd_add_self_right]
  have h3 : Nat.gcd a d = 1 := by
    rw [ha]
    exact ktail_gcd_a_d hk hcop
  change Nat.gcd b (b + a) = 1
  rw [h1, h2, h3]

/-! ## Even `d`: the alternating solution `z_w = c (-1)^w` -/

/-- `(-1)^w` as an integer sign. -/
def ktailAlt (w : ℕ) : ℤ := (-1 : ℤ) ^ w

theorem ktailAlt_add_one (w : ℕ) : ktailAlt (w + 1) = - ktailAlt w := by
  unfold ktailAlt
  rw [pow_succ]
  ring

theorem ktailAlt_sub (w t : ℕ) (ht : t ≤ w) :
    ktailAlt (w - t) = (-1 : ℤ) ^ t * ktailAlt w := by
  unfold ktailAlt
  have h : w = (w - t) + t := by omega
  have ht2 : ((-1 : ℤ) ^ t) * ((-1 : ℤ) ^ t) = 1 := by
    rw [← pow_add, show t + t = 2 * t by omega, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ (w - t) = (-1 : ℤ) ^ (w - t) * 1 := (mul_one _).symm
    _ = (-1 : ℤ) ^ (w - t) * (((-1 : ℤ) ^ t) * ((-1 : ℤ) ^ t)) := by rw [ht2]
    _ = (-1 : ℤ) ^ t * ((-1 : ℤ) ^ (w - t) * (-1 : ℤ) ^ t) := by ring
    _ = (-1 : ℤ) ^ t * (-1 : ℤ) ^ w := by rw [← pow_add, ← h]

/-- `(-1)^(2m) = 1` and `(-1)^(2m+1) = -1`. -/
theorem ktail_neg_one_pow_even (m : ℕ) : (-1 : ℤ) ^ (m * 2) = 1 := by
  rw [show m * 2 = 2 * m by omega, pow_mul]
  norm_num

theorem ktail_neg_one_pow_odd (m : ℕ) : (-1 : ℤ) ^ (m * 2 + 1) = -1 := by
  rw [pow_succ, ktail_neg_one_pow_even, one_mul]

/-- Even `d`: `z_w = (-1)^w * z_0` (from `b` invertible mod `L` and parity). -/
theorem ktail_z_alt {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) (hdE : Even d)
    {w : ℕ} (hw : w < (2 * k * d + r) + ((2 * k - 1) * d + r)) :
    ktailZ k d r kk w = (-1 : ℤ) ^ w * ktailZ k d r kk 0 := by
  have hk1 : 1 ≤ k := by omega
  have hrO := ktail_r_odd hdE hcop
  have haO := ktail_a_odd hk1 hdE hrO
  have hbO := ktail_b_odd (k := k) hdE hrO
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set L := b + a with hL
  have hL' : (2 * k * d + r) + ((2 * k - 1) * d + r) = L := by rw [hL, ha, hb]
  have hwL : w < L := by rw [← hL'] at hw; exact hw
  have hL0 : 0 < L := by rw [hL]; omega
  have hcopL : Nat.Coprime b L := by
    rw [hL, ha, hb]
    exact ktail_gcd_b_L hk1 hcop
  have hLgt : 1 < L := by rw [hL]; omega
  obtain ⟨m0, hm0lt, hm0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopL hLgt
  -- m = m0 * w: `b * m ≡ w (mod L)` and `m ≡ w (mod 2)`
  set m := m0 * w with hm
  have hbm : b * m % L = w := by
    have h1 : b * m = (b * m0) * w := by rw [hm]; ring
    rw [h1, Nat.mul_mod (b * m0) w L, hm0, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hwL]
  -- m odd iff w odd
  have hmpar : m % 2 = w % 2 := by
    -- b * m0 % L = 1, L even -> b * m0 odd -> m0 odd
    have hevenL : Even L := by
      obtain ⟨x, hx⟩ := haO
      obtain ⟨y, hy⟩ := hbO
      refine ⟨x + y + 1, ?_⟩
      rw [hL, hx, hy]
      ring
    obtain ⟨q, hq⟩ := hevenL
    have h1 : b * m0 = L * (b * m0 / L) + 1 := by
      have := Nat.div_add_mod (b * m0) L
      rw [hm0] at this
      omega
    have h1odd : (b * m0) % 2 = 1 := by
      have e : L * (b * m0 / L) = 2 * (q * (b * m0 / L)) := by rw [hq]; ring
      have h1' : b * m0 = 2 * (q * (b * m0 / L)) + 1 := by omega
      rw [h1']
      omega
    have hbodd : b % 2 = 1 := by obtain ⟨x, hx⟩ := hbO; omega
    have h2 : (b % 2) * (m0 % 2) % 2 = 1 := by rw [← Nat.mul_mod, h1odd]
    have h3 : m0 % 2 = 1 := by
      rw [hbodd, Nat.one_mul] at h2
      have := Nat.mod_lt m0 (by decide : 0 < 2)
      omega
    have h4 : m % 2 = (m0 % 2) * (w % 2) % 2 := Nat.mul_mod _ _ _
    rw [h4, h3, Nat.one_mul]
    have := Nat.mod_lt w (by decide : 0 < 2)
    omega
  -- iterate the flip from 0
  have hL0' : 0 < (2 * k * d + r) + ((2 * k - 1) * d + r) := by rw [hL']; exact hL0
  have hiter := ktail_flip_iter hk hd hr hmr hbits (w := 0) hL0' m
  -- (0 + m * b) % L = w
  have hmod : (0 + m * b) % L = w := by
    rw [Nat.zero_add, Nat.mul_comm m b, hbm]
  rw [hL'] at hiter
  rw [hmod] at hiter
  -- (-1)^m = (-1)^w
  have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ w := by
    have hm2 : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hmpar] at hm2
    by_cases h : w % 2 = 0
    · have hm0 : m % 2 = 0 := by omega
      have em : ∃ t, m = t * 2 := ⟨m / 2, by omega⟩
      have ew : ∃ t, w = t * 2 := ⟨w / 2, by omega⟩
      obtain ⟨t, ht⟩ := em
      obtain ⟨u, hu⟩ := ew
      rw [ht, hu, ktail_neg_one_pow_even, ktail_neg_one_pow_even]
    · have h1 : w % 2 = 1 := by omega
      have hm1 : m % 2 = 1 := by omega
      have em : ∃ t, m = t * 2 + 1 := ⟨m / 2, by omega⟩
      have ew : ∃ t, w = t * 2 + 1 := ⟨w / 2, by omega⟩
      obtain ⟨t, ht⟩ := em
      obtain ⟨u, hu⟩ := ew
      rw [ht, hu, ktail_neg_one_pow_odd, ktail_neg_one_pow_odd]
  rw [hiter, hpow]


/-- **Odd `d` tail vanishing**: if `d` is odd, every `bits` sequence vanishes on `[Qb, n)`. -/
theorem kk_tail_zero_odd {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) (hdO : Odd d)
    {v : ℕ} (hQb : kQb k d r ≤ v) (hv : v < 4 * k * (2 * k * d + r) - d) :
    kk v = 0 := by
  have hk1 : 1 ≤ k := by omega
  set w := v - kQb k d r with hw
  have hwl : w < (2 * k * d + r) + ((2 * k - 1) * d + r) := by
    have h := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk1 hd
    omega
  have hz := ktail_zero_odd hk hd hr hmr hbits hdO hwl
  have hvq : v = kQb k d r + w := by omega
  rw [hvq]
  exact hz


/-! ## Even `d`: the `4k`-row telescoping chain -/

/-- Row `i` of the chain: `0` is `p0 = (2k-1)d + delta`; the increments are `b` while
`1 <= i <= 2k-2`, then `a` while `2k-1 <= i <= 4k-2`, then `b` for `i = 4k-1`. -/
def kchainR (k d r delta : ℕ) : ℕ → ℕ
  | 0 => (2 * k - 1) * d + delta
  | i + 1 => kchainR k d r delta i +
      (if i + 1 ≤ 2 * k - 2 ∨ i + 1 = 4 * k - 1 then 2 * k * d + r else (2 * k - 1) * d + r)

theorem kchainR_succ (k d r delta i : ℕ) :
    kchainR k d r delta (i + 1) = kchainR k d r delta i +
      (if i + 1 ≤ 2 * k - 2 ∨ i + 1 = 4 * k - 1 then 2 * k * d + r else (2 * k - 1) * d + r) := rfl

/-- First `b`-run: `kchainR i = p0 + i b` for `1 <= i <= 2k-2`. -/
theorem kchainR_b_range {k d r delta : ℕ} (hk : 2 ≤ k) :
    ∀ i, 1 ≤ i → i ≤ 2 * k - 2 →
      kchainR k d r delta i = ((2 * k - 1) * d + delta) + i * (2 * k * d + r) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro h1 h2
    cases i with
    | zero =>
      rw [kchainR_succ]
      have hcond : 0 + 1 ≤ 2 * k - 2 ∨ 0 + 1 = 4 * k - 1 := by omega
      rw [if_pos hcond]
      show kchainR k d r delta 0 + (2 * k * d + r) = ((2 * k - 1) * d + delta) + (0 + 1) * (2 * k * d + r)
      rw [kchainR]
      ring
    | succ i =>
      rw [kchainR_succ]
      have hcond : i + 1 + 1 ≤ 2 * k - 2 ∨ i + 1 + 1 = 4 * k - 1 := by omega
      rw [if_pos hcond, ih (by omega) (by omega)]
      ring

/-- `a`-run: `kchainR i = p0 + (2k-2) b + (i - (2k-2)) a` for `2k-2 <= i <= 4k-2`. -/
theorem kchainR_a_range {k d r delta : ℕ} (hk : 2 ≤ k) :
    ∀ t, t ≤ 2 * k →
      kchainR k d r delta ((2 * k - 2) + t) =
        ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
          t * ((2 * k - 1) * d + r) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hbase := kchainR_b_range (k := k) (d := d) (r := r) (delta := delta) hk
      (2 * k - 2) (by omega) (le_refl _)
    rw [Nat.add_zero, hbase]
    ring
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    rw [show (2 * k - 2) + (t + 1) = ((2 * k - 2) + t) + 1 by omega, kchainR_succ]
    have hcond : ¬ ((2 * k - 2) + t + 1 ≤ 2 * k - 2 ∨ (2 * k - 2) + t + 1 = 4 * k - 1) := by omega
    rw [if_neg hcond, hprev]
    ring

/-- End of the chain: `kchainR (4k-1) = Qb + a + delta`. -/
theorem kchainR_end {k d r delta : ℕ} (hk : 2 ≤ k) :
    kchainR k d r delta (4 * k - 1) = kQb k d r + ((2 * k - 1) * d + r) + delta := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set p0 := (2 * k - 1) * d + delta with hp0
  have h40 : 4 * k - 1 = (2 * k - 2) + 2 * k + 1 := by omega
  rw [h40, kchainR_succ]
  have hcond : (2 * k - 2) + 2 * k + 1 ≤ 2 * k - 2 ∨ (2 * k - 2) + 2 * k + 1 = 4 * k - 1 := by omega
  rw [if_pos hcond]
  have hprev := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk (2 * k) (le_refl _)
  rw [hprev]
  -- now goal: p0 + (2k-2)*b + (2k)*a + b = kQb + a + delta
  have hQb : kQb k d r = (4 * k - 2) * b := rfl
  have hZ : ((p0 + (2 * k - 2) * b + 2 * k * a + b : ℕ) : ℤ) =
      ((kQb k d r + a + delta : ℕ) : ℤ) := by
    rw [hQb, hp0, ha, hb]
    push_cast
    rw [k_cast_n2a hk1, k_cast_4k2 hk1]
    have h4 : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
    rw [h4]
    ring
  exact_mod_cast hZ



/-- Step monotonicity of the chain rows (even `d` chain). -/
theorem kchainR_step {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ i < 4 * k - 1,
      kchainR k d r delta i < kchainR k d r delta (i + 1) := by
  intro i hi
  rw [kchainR_succ]
  have ha0 : 0 < (2 * k - 1) * d + r := ktail_a_pos (by omega) hd
  have hb0 : 0 < 2 * k * d + r := ktail_b_pos (by omega) hd
  split_ifs <;> omega

/-- Strict monotonicity of the chain. -/
theorem kchainR_mono {k d r delta j i : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hji : j < i)
    (hi : i ≤ 4 * k - 1) :
    kchainR k d r delta j < kchainR k d r delta i := by
  induction i with
  | zero => omega
  | succ m ih =>
    by_cases hjeq : j = m
    · rw [hjeq]
      exact kchainR_step hk hd m (by omega)
    · have h1 : j < m := by omega
      have h2 := ih h1 (by omega)
      exact lt_trans h2 (kchainR_step hk hd m (by omega))

/-- `d >= 2` for admissible parameters. -/
theorem ktail_d_ge_two {d r : ℕ} (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r) : 2 ≤ d := by
  have h := ktail_r_ge_two hd hr hmr
  omega

/-- Key inequality: `(2k-1)d + delta < 2k d` for `delta ≤ 1`. -/
theorem ktail_p0_lt_2kd {k d delta : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hdelta : delta ≤ 1)
    (hd2 : 2 ≤ d) :
    (2 * k - 1) * d + delta < 2 * k * d := by
  have h1 : 2 * k * d = (2 * k - 1) * d + d :=
    n_mul_pred_add (n := 2 * k) (m := d) (by omega)
  rw [h1]
  omega

/-- Prefix bound: rows up to `4k-2` stay below `p0 + (4k-2) b + 2k(a - b) + ...`: in fact
below `(2k-1)d + delta + (2k-2)b + 2k a`. -/
theorem kchainR_le_lin {k d r delta : ℕ} (hk : 2 ≤ k)
    {i : ℕ} (hi : i ≤ 4 * k - 2) :
    kchainR k d r delta i ≤
      ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) + 2 * k * ((2 * k - 1) * d + r) := by
  by_cases hle : i ≤ 2 * k - 2
  · cases i with
    | zero =>
      rw [kchainR]
      exact le_trans (Nat.le_add_right ((2 * k - 1) * d + delta) ((2 * k - 2) * (2 * k * d + r)))
        (Nat.le_add_right _ _)
    | succ i =>
      rw [kchainR_b_range (k := k) (d := d) (r := r) (delta := delta) hk (i + 1) (by omega) hle]
      have hmul : (i + 1) * (2 * k * d + r) ≤ (2 * k - 2) * (2 * k * d + r) :=
        Nat.mul_le_mul_right _ hle
      omega
  · obtain ⟨j, hjdef⟩ : ∃ j, i = (2 * k - 2) + j := ⟨i - (2 * k - 2), by omega⟩
    have hj2 : j ≤ 2 * k := by omega
    rw [hjdef]
    have har := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk j (by omega)
    rw [har]
    have haj : j * ((2 * k - 1) * d + r) ≤ 2 * k * ((2 * k - 1) * d + r) :=
      Nat.mul_le_mul_right _ hj2
    omega

/-- `p0 + (4k-2) b < kQb + a`. -/
theorem kchain_p0_add_lt_Qba {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    ((2 * k - 1) * d + delta) + (4 * k - 2) * (2 * k * d + r) <
      kQb k d r + ((2 * k - 1) * d + r) := by
  have hQb : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  have hp0lt : (2 * k - 1) * d + delta < (2 * k - 1) * d + r := by
    have hr2 : 2 ≤ r := ktail_r_ge_two hd hr hmr
    omega
  rw [hQb]
  calc ((2 * k - 1) * d + delta) + (4 * k - 2) * (2 * k * d + r)
      < ((2 * k - 1) * d + r) + (4 * k - 2) * (2 * k * d + r) :=
        Nat.add_lt_add_right hp0lt _
    _ = (4 * k - 2) * (2 * k * d + r) + ((2 * k - 1) * d + r) := Nat.add_comm _ _

/-- `p0 + (2k-2) b + 2k a < kQb + b`. -/
theorem kchain_lin_lt_na {k d r delta : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) + 2 * k * ((2 * k - 1) * d + r) <
      kQb k d r + (2 * k * d + r) := by
  have hbd : 2 * k * d + r = ((2 * k - 1) * d + r) + d := k_b_def k d r hk
  have hlt : ((2 * k - 1) * d + delta) + 2 * k * ((2 * k - 1) * d + r) <
      2 * k * (2 * k * d + r) := by
    have h1 : 2 * k * (2 * k * d + r) = 2 * k * ((2 * k - 1) * d + r) + 2 * k * d := by
      rw [← Nat.mul_add]
      congr 1
    have h2 := ktail_p0_lt_2kd (k := k) (d := d) (delta := delta) hk hd hdelta
      (ktail_d_ge_two hd hr hmr)
    have h3 : ((2 * k - 1) * d + delta) + 2 * k * ((2 * k - 1) * d + r) <
        2 * k * d + 2 * k * ((2 * k - 1) * d + r) :=
      Nat.add_lt_add_right h2 _
    omega
  have h1 : ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
      2 * k * ((2 * k - 1) * d + r) =
      (2 * k - 2) * (2 * k * d + r) +
        (((2 * k - 1) * d + delta) + 2 * k * ((2 * k - 1) * d + r)) := by omega
  have h2 : (2 * k - 2) * (2 * k * d + r) + 2 * k * (2 * k * d + r) =
      (4 * k - 2) * (2 * k * d + r) := by
    rw [← Nat.add_mul, show 2 * k - 2 + 2 * k = 4 * k - 2 by omega]
  have h3 := Nat.add_lt_add_left hlt ((2 * k - 2) * (2 * k * d + r))
  have hQb : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  rw [hQb]
  omega

/-- All non-final rows lie below `nb`. -/
theorem kchainR_lt_nb {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    ∀ i ≤ 4 * k - 2,
      kchainR k d r delta i < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  intro i hi
  have hk1 : 1 ≤ k := by omega
  have hle := kchainR_le_lin (k := k) (d := d) (r := r) (delta := delta) hk hi
  have hbd : 2 * k * d + r = ((2 * k - 1) * d + r) + d := k_b_def k d r hk1
  have h1 : ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
      2 * k * ((2 * k - 1) * d + r) ≤ ((2 * k - 1) * d + delta) + (4 * k - 2) * (2 * k * d + r) := by
    have h2 : (4 * k - 2) * (2 * k * d + r) =
        (2 * k - 2) * (2 * k * d + r) + 2 * k * (2 * k * d + r) := by
      rw [← Nat.add_mul, show 2 * k - 2 + 2 * k = 4 * k - 2 by omega]
    have h3 : 2 * k * (2 * k * d + r) = 2 * k * ((2 * k - 1) * d + r) + 2 * k * d := by
      rw [← Nat.mul_add]; congr 1
    omega
  have h4 := kchain_p0_add_lt_Qba (k := k) (d := d) (r := r) (delta := delta) hk hd hr hmr hdelta
  have hnb : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) = kQb k d r + ((2 * k - 1) * d + r) :=
    k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk1 hd
  rw [hnb]
  omega

/-- All rows lie below `na`. -/
theorem kchainR_lt_na {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    ∀ i ≤ 4 * k - 1,
      kchainR k d r delta i < 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) := by
  intro i hi
  have hk1 : 1 ≤ k := by omega
  have hna : 4 * k * (2 * k * d + r) - d - ((2 * k - 1) * d + r) = kQb k d r + (2 * k * d + r) :=
    ktail_na_eq hk1 hd
  rw [hna]
  by_cases hlast : i = 4 * k - 1
  · subst hlast
    rw [kchainR_end hk]
    have hab : (2 * k - 1) * d + r < 2 * k * d + r := ktail_a_lt_b hk1 hd
    have hcomm : kQb k d r + ((2 * k - 1) * d + r) + delta =
        kQb k d r + (((2 * k - 1) * d + r) + delta) := by omega
    rw [hcomm]
    have hdlt : delta < d := by have := ktail_d_ge_two hd hr hmr; omega
    have hbd : 2 * k * d = (2 * k - 1) * d + d :=
      n_mul_pred_add (n := 2 * k) (m := d) (by omega)
    have hlt : ((2 * k - 1) * d + r) + delta < 2 * k * d + r := by rw [hbd]; omega
    exact Nat.add_lt_add_left hlt _
  · have hi' : i ≤ 4 * k - 2 := by omega
    have hle := kchainR_le_lin (k := k) (d := d) (r := r) (delta := delta) hk hi'
    have hlt := kchain_lin_lt_na (k := k) (d := d) (r := r) (delta := delta) hk1 hd hr hmr hdelta
    exact lt_of_le_of_lt hle hlt


/-! ## Row table values along the chain (even `d`) -/

/-- Row 0 (`Y`, at `p0 = (2k-1)d + delta`): `kyE p0 = 1`. -/
theorem kchain_row_Y0 {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    kyE k d r (kchainR k d r delta 0) = 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [kchainR]
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hr2 : 2 ≤ r := ktail_r_ge_two hd hr hmr
  have hp0a : (2 * k - 1) * d + delta < a := by rw [ha]; omega
  have hp0b : (2 * k - 1) * d + delta < b := by
    have hab : a < b := ktail_a_lt_b hk1 hd
    omega
  have hleJ : a ≤ 2 * k * a := k_a_le_J (k := k) (d := d) (r := r) hk1
  have hltJ : (2 * k - 1) * d + delta < 2 * k * a := by omega
  rw [kyE_of_lt_J hltJ]
  have hdiv : ((2 * k - 1) * d + delta) / b = 0 := Nat.div_eq_of_lt hp0b
  show (if ((2 * k - 1) * d + delta) / b % 2 = 0 then (1 : ℕ) else 0) = 1
  rw [hdiv]
  simp

/-- `p0 + i b = (i+1) a + (i d + delta - r)` for `1 ≤ i`: proved by casting to `ℤ`. -/
theorem kchain_b_split {k d r delta i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) (hr : r < d) :
    (2 * k - 1) * d + delta + i * (2 * k * d + r) =
      (i + 1) * ((2 * k - 1) * d + r) + (i * d + delta - r) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have h1 : r ≤ i * d := by
    have h2 : d ≤ i * d := by
      have h4 := Nat.mul_le_mul_right d hi
      rw [Nat.one_mul] at h4
      exact h4
    omega
  have hsub : (i * d + delta - r) + r = i * d + delta := by omega
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk
  have hZ : (((2 * k - 1) * d + delta + i * b : ℕ) : ℤ) =
      (((i + 1) * a + (i * d + delta - r) : ℕ) : ℤ) := by
    have e1 : (((2 * k - 1) * d : ℕ) : ℤ) + (delta : ℤ) = ((2 * k - 1 : ℕ) : ℤ) * (d : ℤ) + (delta : ℤ) := by
      push_cast; ring
    have e2 : ((i * b : ℕ) : ℤ) = (i : ℤ) * ((b : ℕ) : ℤ) := by push_cast; ring
    have e5 : (((i + 1) * a : ℕ) : ℤ) = ((i : ℤ) + 1) * ((a : ℕ) : ℤ) := by push_cast; ring
    have e6 : ((a : ℕ) : ℤ) = ((2 * k - 1 : ℕ) : ℤ) * (d : ℤ) + (r : ℤ) := by rw [ha]; push_cast; ring
    have e7 : ((b : ℕ) : ℤ) = ((a : ℕ) : ℤ) + (d : ℤ) := by rw [hbd]; push_cast; ring
    have e8 : (((i * d + delta - r : ℕ) : ℤ)) = (i : ℤ) * (d : ℤ) + (delta : ℤ) - (r : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hsub
      push_cast at this
      omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, e1, e2, e5, e7, e8]
    simp only [e6]
    ring
  exact_mod_cast hZ

/-- Rows `1..2k-2` (`X`, at `p0 + i b`): `kxE = i % 2`. -/
theorem kchain_row_X {k d r delta i : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k - 2) :
    kxE k d r (kchainR k d r delta i) = if i % 2 = 1 then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbr := kchainR_b_range (k := k) (d := d) (r := r) (delta := delta) hk i hi1 hi2
  rw [hbr]
  have hsplit := kchain_b_split (k := k) (d := d) (r := r) (delta := delta) (i := i) hk1 hi1 hr
  rw [hsplit]
  set rem := i * d + delta - r with hrem
  have ha0 : 0 < a := ktail_a_pos hk1 hd
  have hrem_lt : rem < a := by
    have h1 : i * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d hi2
    have h3 : (2 * k - 1) * d = (2 * k - 2) * d + d :=
      n_mul_pred_add (n := 2 * k - 1) (m := d) (by omega)
    have h4 : rem ≤ i * d := by rw [hrem]; omega
    rw [ha]
    omega
  have hJ : 2 * k * a = (2 * k - 1) * a + a := n_mul_pred_add (n := 2 * k) (m := a) (by omega)
  have hpos_lt : (i + 1) * a + rem < 2 * k * a := by
    have h1 : (i + 1) * a + rem < (i + 1) * a + a := Nat.add_lt_add_left hrem_lt _
    have h2 : (i + 1) * a + a = (i + 1 + 1) * a := by ring
    have h3 : (i + 1 + 1) * a ≤ (2 * k) * a := Nat.mul_le_mul_right a (by omega)
    have h4 : (2 * k) * a = 2 * k * a := rfl
    omega
  rw [kxE_of_lt_J hpos_lt]
  have hdiv : ((i + 1) * a + rem) / a = i + 1 :=
    div_mul_add (i + 1) a rem ha0 hrem_lt
  show (if ((i + 1) * a + rem) / a % 2 = 0 then (1 : ℕ) else 0) = if i % 2 = 1 then 1 else 0
  rw [hdiv]
  by_cases hp : i % 2 = 1
  · have h2 : (i + 1) % 2 = 0 := by omega
    rw [if_pos h2, if_pos hp]
  · have h2 : ¬ (i + 1) % 2 = 0 := by omega
    rw [if_neg h2, if_neg hp]


/-! ## `Y`-rows: `j = 1`, `j = 2`, `j ≥ 3` -/

theorem kchain_pos_Y {k d r delta j : ℕ} (hk : 2 ≤ k) (hj : j ≤ 2 * k) :
    kchainR k d r delta (2 * k - 2 + j) =
      ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        j * ((2 * k - 1) * d + r) :=
  kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk j hj

theorem kchain_cast_dr {d r : ℕ} (hr : r < d) : ((d - r : ℕ) : ℤ) = (d : ℤ) - (r : ℤ) := by
  rw [Nat.cast_sub (by omega : r ≤ d)]

theorem kchain_cast_sub3 {k : ℕ} (hk : 2 ≤ k) : ((2 * k - 3 : ℕ) : ℤ) = 2 * (k : ℤ) - 3 := by
  rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]; push_cast; ring

theorem kchain_cast_sub2 {k : ℕ} (hk : 1 ≤ k) : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring

theorem kchain_cast_sub1 {k : ℕ} (hk : 1 ≤ k) : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring

theorem kchain_cast_4k3 {k : ℕ} (hk : 2 ≤ k) : ((4 * k - 3 : ℕ) : ℤ) = 4 * (k : ℤ) - 3 := by
  rw [Nat.cast_sub (by omega : 3 ≤ 4 * k)]; push_cast; ring

theorem kchain_cast_4k2 {k : ℕ} (hk : 1 ≤ k) : ((4 * k - 2 : ℕ) : ℤ) = 4 * (k : ℤ) - 2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast; ring

/-- `j = 1`: `R = J + (2k-3) d + (d - r + delta)`. -/
theorem kchain_pos_Y1 {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) :
    ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        1 * ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + (2 * k - 3) * d + (d - r + delta) := by
  have hZ : ((((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        1 * ((2 * k - 1) * d + r) : ℕ) : ℤ) =
      ((2 * k * ((2 * k - 1) * d + r) + (2 * k - 3) * d + (d - r + delta) : ℕ) : ℤ) := by
    push_cast
    rw [kchain_cast_sub1 (by omega), kchain_cast_sub2 (by omega), kchain_cast_sub3 hk,
      kchain_cast_dr hr]
    ring
  exact_mod_cast hZ

/-- `j = 2`: `R = J + (4k-3) d + delta`. -/
theorem kchain_pos_Y2 {k d r delta : ℕ} (hk : 2 ≤ k) :
    ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        2 * ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 3) * d + delta := by
  have hZ : ((((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        2 * ((2 * k - 1) * d + r) : ℕ) : ℤ) =
      ((2 * k * ((2 * k - 1) * d + r) + (4 * k - 3) * d + delta : ℕ) : ℤ) := by
    push_cast
    rw [kchain_cast_sub1 (by omega), kchain_cast_sub2 (by omega), kchain_cast_4k3 hk]
    ring
  exact_mod_cast hZ


/-- `j ≥ 3`: the reflected quotient `(n - 1 - R_j) / b = 2k - j + 1`. -/
theorem kchain_Yj_div {k d r delta j : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) (hj3 : 3 ≤ j) (hj2 : j ≤ 2 * k) :
    (4 * k * (2 * k * d + r) - d - 1 - kchainR k d r delta (2 * k - 2 + j)) / (2 * k * d + r) =
      2 * k - j + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hd2 : 2 ≤ d := ktail_d_ge_two hd hr hmr
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set p0 := (2 * k - 1) * d + delta with hp0
  set n := 4 * k * b - d with hn
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk1
  have hR := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk j hj2
  have hb0 : 0 < b := ktail_b_pos hk1 hd
  have hR_lt_nb := kchainR_lt_nb (k := k) (d := d) (r := r) (delta := delta) hk hd hr hmr hdelta
    (2 * k - 2 + j) (by omega)
  have hR_lt_n : kchainR k d r delta (2 * k - 2 + j) < 4 * k * (2 * k * d + r) - d := by
    have hbn := k_b_lt_n (k := k) (d := d) (r := r) hk1 hd
    omega
  set X := p0 + (2 * k - 2) * b + j * a with hX
  have hXeq : kchainR k d r delta (2 * k - 2 + j) = X := hR
  have hX_lt : X < n := by rw [← hXeq]; exact hR_lt_n
  set w := n - 1 - X with hw
  set q := 2 * k - j + 1 with hq
  have hqj : q + j = 2 * k + 1 := by omega
  have hqj1 : q + 1 + j = 2 * k + 2 := by omega
  have hjb : j * b = j * a + j * d := by rw [hbd, Nat.mul_add]
  have hp0le : p0 + 1 ≤ a + j * d := by
    have : 3 * d ≤ j * d := by
      have h4 := Nat.mul_le_mul_right d hj3
      omega
    rw [hp0, ha]
    omega
  -- low: q * b ≤ w
  have hlow : q * b ≤ w := by
    have hsum : q * b + X + 1 + j * b = (4 * k - 1) * b + p0 + j * a + 1 := by
      have h1 : q * b + j * b = (2 * k + 1) * b := by
        rw [← Nat.add_mul, hqj]
      have h2 : (2 * k + 1) * b + (2 * k - 2) * b = (4 * k - 1) * b := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [hX]
      have h3 : q * b + (p0 + (2 * k - 2) * b + j * a) + 1 + j * b =
          (q * b + j * b) + (2 * k - 2) * b + p0 + j * a + 1 := by omega
      rw [h3, h1]
      omega
    have hsum2 : n + j * b = (4 * k - 1) * b + a + j * b := by
      have h1 : 4 * k * b = (4 * k - 1) * b + b := by
        conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
        rw [Nat.add_mul, Nat.one_mul]
      have hb1 : b = a + d := hbd
      rw [hn]
      omega
    have hle : (4 * k - 1) * b + p0 + j * a + 1 ≤ (4 * k - 1) * b + a + j * b := by
      have hh : p0 + j * a + 1 ≤ a + j * b := by
        have h1 : a + j * b = a + j * a + j * d := by rw [hjb]; omega
        rw [h1]
        have h2 : p0 + j * a + 1 ≤ a + j * d + j * a := by
          have := Nat.add_le_add_right hp0le (j * a)
          omega
        omega
      omega
    have hfin : q * b + X + 1 ≤ n := by
      have := hsum.symm ▸ hsum
      omega
    omega
  -- high: w < (q + 1) * b
  have hhigh : w < (q + 1) * b := by
    have hsum : X + (q + 1) * b + j * b = 4 * k * b + p0 + j * a := by
      have h1 : (q + 1) * b + j * b = (2 * k + 2) * b := by
        rw [← Nat.add_mul, hqj1]
      have h2 : (2 * k + 2) * b + (2 * k - 2) * b = 4 * k * b := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [hX]
      have h3 : p0 + (2 * k - 2) * b + j * a + (q + 1) * b + j * b =
          (2 * k - 2) * b + ((q + 1) * b + j * b) + p0 + j * a := by omega
      rw [h3, h1]
      omega
    have hjd : j * d ≤ p0 + d := by
      have : j * d ≤ 2 * k * d := Nat.mul_le_mul_right d hj2
      rw [hp0]
      have h4 : 2 * k * d = (2 * k - 1) * d + d :=
        n_mul_pred_add (n := 2 * k) (m := d) (by omega)
      omega
    have hle : n + j * b + d ≤ 4 * k * b + p0 + j * a + d := by
      have h1 : n + j * b + d = 4 * k * b + (j * a + j * d) := by
        rw [hjb]
        omega
      have h2 : 4 * k * b + p0 + j * a + d = 4 * k * b + p0 + d + j * a := by omega
      rw [h1, h2]
      have := Nat.add_le_add_left hjd (4 * k * b + j * a)
      omega
    have hle' : n + j * b ≤ 4 * k * b + p0 + j * a := Nat.le_of_add_le_add_right hle
    have hle'' : n + j * b ≤ X + (q + 1) * b + j * b := by omega
    have : n ≤ X + (q + 1) * b := Nat.le_of_add_le_add_right hle''
    omega
  have hdiv : w / b = q := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.div_lt_iff_lt_mul hb0 |>.mpr hhigh)
    · exact (Nat.le_div_iff_mul_le hb0).mpr hlow
  have hw0 : 4 * k * (2 * k * d + r) - d - 1 - kchainR k d r delta (2 * k - 2 + j) = w := by
    rw [hw, hn, hXeq]
  rw [hw0, hdiv]


/-- `j = 1` Y-row: `kyE = 0`. -/
theorem kchain_row_Y1 {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    kyE k d r (kchainR k d r delta (2 * k - 1)) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hRpos := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk 1 (by omega)
  have hpos := kchain_pos_Y1 (k := k) (d := d) (r := r) (delta := delta) hk hd hr
  have hv : kchainR k d r delta (2 * k - 1) =
      2 * k * ((2 * k - 1) * d + r) + (2 * k - 3) * d + (d - r + delta) := by
    have hR := hRpos
    conv_lhs at hR => rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]
    exact hR.trans hpos
  have hq : 2 * k - 3 < 4 * k - 1 := by omega
  have hoff : d - r + delta < d := by omega
  have h := kyE_D_form (k := k) (d := d) (r := r) hk1 hd hr hmr (q := 2 * k - 3)
    (i := d - r + delta) hq hoff
  have hv' : kchainR k d r delta (2 * k - 1) =
      2 * k * ((2 * k - 1) * d + r) + (2 * k - 3) * d + (d - r + delta) := hv
  rw [hv', h, if_pos (by omega : 2 * k - 3 + 1 ≤ 2 * k - 1),
    if_neg (by omega : ¬ d - r + delta < d - r)]

/-- `j = 2` Y-row: `kyE = 1`. -/
theorem kchain_row_Y2 {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) :
    kyE k d r (kchainR k d r delta (2 * k)) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hRpos := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk 2 (by omega)
  have hpos := kchain_pos_Y2 (k := k) (d := d) (r := r) (delta := delta) hk
  have hv : kchainR k d r delta (2 * k) =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 3) * d + delta := by
    have hR := hRpos
    conv_lhs at hR => rw [show 2 * k - 2 + 2 = 2 * k by omega]
    exact hR.trans hpos
  have hq : 4 * k - 3 < 4 * k - 1 := by omega
  have hoff : delta < d := by
    have := ktail_d_ge_two hd hr hmr
    omega
  have h := kyE_D_form (k := k) (d := d) (r := r) hk1 hd hr hmr (q := 4 * k - 3)
    (i := delta) hq hoff
  rw [hv, h, if_neg (by omega : ¬ 4 * k - 3 + 1 ≤ 2 * k - 1)]

/-- `j ≥ 3` Y-row: `R` lies in the reflected block (`E0 ≤ R`). -/
theorem kchain_Yj_ge_E0 {k d r delta j : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) (hj3 : 3 ≤ j) :
    2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d ≤
      ((2 * k - 1) * d + delta) + (2 * k - 2) * (2 * k * d + r) +
        j * ((2 * k - 1) * d + r) := by
  have hk1 : 1 ≤ k := by omega
  set a := (2 * k - 1) * d + r with ha
  set d0 := (2 * k - 1) * d + delta with hd0
  have hbd : 2 * k * d + r = a + d := by rw [ha]; exact k_b_def k d r hk1
  -- rewrite RHS step by step
  have e1 : (2 * k - 2) * (2 * k * d + r) = (2 * k - 2) * a + (2 * k - 2) * d := by
    rw [hbd, Nat.mul_add]
  have e2 : d0 = a + delta - r := by rw [hd0, ha]; omega
  have hra : r ≤ a + delta := by omega
  have e3 : d0 = (a + delta) - r := e2
  -- Substituting and rearranging into the claim: it suffices to prove
  -- (2k+1) d ≤ d0 + (j - 2) a.
  have key : (2 * k + 1) * d ≤ d0 + (j - 2) * a := by
    have h1 : a ≤ (j - 2) * a := by
      have h2 : 1 ≤ j - 2 := by omega
      have h3 := Nat.mul_le_mul_right a h2
      rw [Nat.one_mul] at h3
      exact h3
    have hsmall : (2 * k + 1) * d ≤ d0 + a := by
      rw [hd0, ha]
      have h6 : d0 + a = ((2 * k - 1) * d + delta) + ((2 * k - 1) * d + r) := rfl
      have h5 : (2 * k - 1) * d ≥ 2 * d := by
        have : 2 ≤ 2 * k - 1 := by omega
        have := Nat.mul_le_mul_right d this
        simpa using this
      have h7 : (2 * k + 1) * d = (2 * k - 1) * d + 2 * d := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.add_mul]
      omega
    exact le_trans hsmall (Nat.add_le_add_left h1 d0)
  -- from key to the goal
  have hR1 : d0 + (2 * k - 2) * (2 * k * d + r) + j * a =
      (2 * k - 2) * a + (d0 + (j - 2) * a) + 2 * a + (2 * k - 2) * d := by
    rw [e1]
    have hj : j * a = (j - 2) * a + 2 * a := by
      rw [← Nat.add_mul, show j - 2 + 2 = j by omega]
    rw [hj]
    omega
  have hL1 : 2 * k * a + (4 * k - 1) * d =
      (2 * k - 2) * a + 2 * a + ((2 * k + 1) * d + (2 * k - 2) * d) := by
    have hA : 2 * k * a = (2 * k - 2) * a + 2 * a := by
      rw [← Nat.add_mul, show 2 * k - 2 + 2 = 2 * k by omega]
    have hD : (4 * k - 1) * d = (2 * k + 1) * d + (2 * k - 2) * d := by
      rw [← Nat.add_mul, show 2 * k + 1 + (2 * k - 2) = 4 * k - 1 by omega]
    rw [hA, hD]
  show 2 * k * a + (4 * k - 1) * d ≤ _
  rw [hL1, hR1]
  have hk2 := Nat.add_le_add_left key ((2 * k - 2) * a + 2 * a)
  -- (2k-2)a + 2a + (2k+1)d ≤ (2k-2)a + 2a + (d0 + (j-2)a)
  omega

/-- `j ≥ 3` Y-row: `kyE = (if j even then 1 else 0)`. -/
theorem kchain_row_Yj {k d r delta j : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1) (hj3 : 3 ≤ j) (hj2 : j ≤ 2 * k) :
    kyE k d r (kchainR k d r delta (2 * k - 2 + j)) = if j % 2 = 0 then 1 else 0 := by
  have hk1 : 1 ≤ k := by omega
  have hRn := kchainR_a_range (k := k) (d := d) (r := r) (delta := delta) hk j hj2
  have hge := kchain_Yj_ge_E0 (k := k) (d := d) (r := r) (delta := delta) (j := j) hk hd hr hmr hdelta hj3
  have hnb := kchainR_lt_nb (k := k) (d := d) (r := r) (delta := delta) hk hd hr hmr hdelta
    (2 * k - 2 + j) (by omega)
  have hbn := k_b_lt_n (k := k) (d := d) (r := r) hk1 hd
  have hltn : kchainR k d r delta (2 * k - 2 + j) < 4 * k * (2 * k * d + r) - d := by
    omega
  rw [kyE_of_R hk1 hd (by rw [hRn]; exact hge) hltn]
  have hdiv := kchain_Yj_div (k := k) (d := d) (r := r) (delta := delta) (j := j) hk hd hr hmr hdelta hj3 hj2
  show (if ((4 * k * (2 * k * d + r) - d - 1 - kchainR k d r delta (2 * k - 2 + j)) /
      (2 * k * d + r)) % 2 = 1 then (1 : ℕ) else 0) = if j % 2 = 0 then 1 else 0
  rw [hdiv]
  by_cases hp : j % 2 = 0
  · have hodd : (2 * k - j + 1) % 2 = 1 := by omega
    rw [if_pos hodd, if_pos hp]
  · have heven : ¬ (2 * k - j + 1) % 2 = 1 := by omega
    rw [if_neg heven, if_neg hp]


/-! ## Chain lags, telescope, and sign -/

/-- Whether row `i` is a `Y`-row (reads the `a`-lag): `i = 0` or `2k-1 ≤ i ≤ 4k-2`. -/
def kchainYb (k i : ℕ) : Bool := decide (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2))

theorem kchainYb_true_iff {k i : ℕ} :
    kchainYb k i = true ↔ i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2) := by
  unfold kchainYb
  by_cases h : i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2) <;> simp [h]

/-- The lag used at chain row `i`: `a` for `Y`-rows, `b` for `X`-rows. -/
def kchainLag (k d r i : ℕ) : ℕ :=
  if kchainYb k i then (2 * k - 1) * d + r else 2 * k * d + r

theorem kchainLag_Y {k d r i : ℕ} (h : kchainYb k i = true) :
    kchainLag k d r i = (2 * k - 1) * d + r := by
  simp [kchainLag, h]

theorem kchainLag_X {k d r i : ℕ} (h : kchainYb k i = false) :
    kchainLag k d r i = 2 * k * d + r := by
  simp [kchainLag, h]

/-- The step relation for rows `1 .. 4k-1`: the lag is subtracted to land on the previous row. -/
theorem kchainR_lag_step {k d r delta i : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hi1 : 1 ≤ i)
    (hi2 : i ≤ 4 * k - 1) :
    kchainLag k d r i ≤ kchainR k d r delta i ∧
      kchainR k d r delta i - kchainLag k d r i = kchainR k d r delta (i - 1) := by
  have hk1 : 1 ≤ k := by omega
  have ha0 : 0 < (2 * k - 1) * d + r := ktail_a_pos hk1 hd
  have hb0 : 0 < 2 * k * d + r := ktail_b_pos hk1 hd
  have hstep := kchainR_succ k d r delta (i - 1)
  have hi : i - 1 + 1 = i := by omega
  rw [hi] at hstep
  unfold kchainLag kchainYb
  by_cases hY : (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2))
  · have hdec : decide (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2)) = true := decide_eq_true hY
    rw [hdec]
    simp only [ite_true]
    rcases hY with h0 | ⟨h1, h2⟩
    · omega
    · have hcond : ¬ (i ≤ 2 * k - 2 ∨ i = 4 * k - 1) := by omega
      rw [if_neg hcond] at hstep
      constructor <;> omega
  · have hdec : decide (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2)) = false := decide_eq_false hY
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (i ≤ 2 * k - 2 ∨ i = 4 * k - 1) := by omega
    rw [if_pos hcond] at hstep
    constructor <;> omega

/-- Telescope identity: alternating sum of `kk (pos i) + lag` over `0..m` equals the
initial lag term plus `(-1)^m` times the final `kk`. -/
theorem kchain_telescope {kk : ℕ → ℤ} {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (m : ℕ)
    (hstep : ∀ i, 1 ≤ i → i ≤ m →
      kchainLag k d r i ≤ kchainR k d r delta i ∧
        kchainR k d r delta i - kchainLag k d r i = kchainR k d r delta (i - 1)) :
    (∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (kk (kchainR k d r delta i) + lagZK kk (kchainLag k d r i) (kchainR k d r delta i)))
      = lagZK kk (kchainLag k d r 0) (kchainR k d r delta 0)
          + (-1 : ℤ) ^ m * kk (kchainR k d r delta m) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul]
    ring
  | succ m ih =>
    have hih := ih (fun i h1 h2 => hstep i h1 (by omega))
    rw [Finset.sum_range_succ, hih]
    obtain ⟨hle, heq⟩ := hstep (m + 1) (by omega) (by omega)
    have heq' : kchainR k d r delta (m + 1) - kchainLag k d r (m + 1) =
        kchainR k d r delta m := by
      rw [heq]; rfl
    have hlag : lagZK kk (kchainLag k d r (m + 1)) (kchainR k d r delta (m + 1)) =
        kk (kchainR k d r delta m) := by
      simp only [lagZK, if_pos hle, heq']
    rw [hlag, pow_succ]
    ring


/-! ## Sign of the chain terms -/

/-- The chain term at row `i`: `kk R_i` plus the `kk` value at its lag. -/
def kchainTerm (k d r delta : ℕ) (kk : ℕ → ℤ) (i : ℕ) : ℤ :=
  kk (kchainR k d r delta i) + lagZK kk (kchainLag k d r i) (kchainR k d r delta i)

/-- Local Y-bit fact: the term lies in `{kyE - 1, kyE}`, since `indB` is `0` or `1`. -/
theorem kchain_y_fact {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {v : ℕ} (hvn : v < 4 * k * (2 * k * d + r) - d) :
    (kk v + lagZK kk ((2 * k - 1) * d + r) v = (kyE k d r v : ℤ) - 1) ∨
      (kk v + lagZK kk ((2 * k - 1) * d + r) v = (kyE k d r v : ℤ)) := by
  obtain ⟨-, hy⟩ := hbits v hvn
  have hle : (indB F (2 * k * d + r) v : ℤ) ≤ 1 := by
    exact_mod_cast indB_le_one (E := F) (2 * k * d + r) v
  have hge : (0 : ℤ) ≤ (indB F (2 * k * d + r) v : ℤ) := by
    exact_mod_cast Nat.zero_le (indB F (2 * k * d + r) v)
  have h01 : (indB F (2 * k * d + r) v : ℤ) = 0 ∨ (indB F (2 * k * d + r) v : ℤ) = 1 := by omega
  rcases h01 with h0 | h1
  · right; omega
  · left; omega

/-- Local X-bit fact: the term lies in `{-kxE, 1 - kxE}`, since `indA` is `0` or `1`. -/
theorem kchain_x_fact {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) {v : ℕ} (hvn : v < 4 * k * (2 * k * d + r) - d) :
    (kk v + lagZK kk (2 * k * d + r) v = -(kxE k d r v : ℤ)) ∨
      (kk v + lagZK kk (2 * k * d + r) v = 1 - (kxE k d r v : ℤ)) := by
  obtain ⟨hx, -⟩ := hbits v hvn
  have hle : (indA F ((2 * k - 1) * d + r) v : ℤ) ≤ 1 := by
    exact_mod_cast indA_le_one (E := F) ((2 * k - 1) * d + r) v
  have hge : (0 : ℤ) ≤ (indA F ((2 * k - 1) * d + r) v : ℤ) := by
    exact_mod_cast Nat.zero_le (indA F ((2 * k - 1) * d + r) v)
  have h01 : (indA F ((2 * k - 1) * d + r) v : ℤ) = 0 ∨
      (indA F ((2 * k - 1) * d + r) v : ℤ) = 1 := by omega
  rcases h01 with h0 | h1
  · left; omega
  · right; omega

/-- Every signed chain term is nonnegative. -/
theorem kchain_term_nonneg {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk)
    (i : ℕ) (hi : i ≤ 4 * k - 1) :
    0 ≤ (-1 : ℤ) ^ i * kchainTerm k d r delta kk i := by
  have hk1 : 1 ≤ k := by omega
  -- Range of every row sits in `[0, n)`.
  have hltn : ∀ j ≤ 4 * k - 1, kchainR k d r delta j < 4 * k * (2 * k * d + r) - d := by
    intro j hj
    have h := kchainR_lt_na hk hd hr hmr hdelta j hj
    have ha0 := k_cell_a_pos (r := r) hk1 hd
    have h1 : j < 4 * k - 1 + 1 := by omega
    -- `h : R j < n - a`, and `a > 0`, so `R j < n`.
    omega
  by_cases h0 : i = 0
  · subst h0
    have hYb : kchainYb k 0 = true := (kchainYb_true_iff).2 (Or.inl rfl)
    have hlag : kchainLag k d r 0 = (2 * k - 1) * d + r := kchainLag_Y hYb
    have hlagz : lagZK kk ((2 * k - 1) * d + r) (kchainR k d r delta 0) = 0 := by
      apply lagZK_eq_zero_of_lt
      have hr2 : 2 ≤ r := ktail_r_ge_two hd hr hmr
      show (2 * k - 1) * d + delta < (2 * k - 1) * d + r
      omega
    have hfac := kchain_y_fact hk hd hbits (hltn 0 (by omega))
    have hky : kyE k d r (kchainR k d r delta 0) = 1 := kchain_row_Y0 hk hd hr hmr hdelta
    rw [hky] at hfac
    show 0 ≤ (-1 : ℤ) ^ 0 * kchainTerm k d r delta kk 0
    unfold kchainTerm
    rw [hlag, hlagz, add_zero, pow_zero, one_mul]
    rw [hlagz] at hfac
    simp only [add_zero] at hfac
    rcases hfac with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  · have hi1 : 1 ≤ i := by omega
    by_cases hbr : i ≤ 2 * k - 2
    · -- X row: `kxE = i % 2`, lag `b`.
      have hXb : kchainYb k i = false := by
        show decide (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2)) = false
        rw [decide_eq_false_iff_not]
        rintro (h | ⟨h1, h2⟩) <;> omega
      have hlag : kchainLag k d r i = 2 * k * d + r := kchainLag_X hXb
      have hkx := kchain_row_X hk hd hr hmr hdelta hi1 hbr
      have hfac := kchain_x_fact hk hd hbits (hltn i (by omega))
      have hfac' : kchainTerm k d r delta kk i =
            -(kxE k d r (kchainR k d r delta i) : ℤ) ∨
          kchainTerm k d r delta kk i = 1 - (kxE k d r (kchainR k d r delta i) : ℤ) := by
        unfold kchainTerm
        rw [hlag]
        exact hfac
      by_cases hp : i % 2 = 1
      · have hodd : Odd i := Nat.odd_iff.mpr hp
        have hneg : (-1 : ℤ) ^ i = -1 := hodd.neg_one_pow
        rw [hkx, if_pos hp] at hfac'
        rw [hneg]
        rcases hfac' with h | h <;> rw [h] <;> norm_num
      · have heven : Even i := Nat.even_iff.mpr (by omega)
        have hpos : (-1 : ℤ) ^ i = 1 := heven.neg_one_pow
        rw [hkx, if_neg hp] at hfac'
        rw [hpos]
        rcases hfac' with h | h <;> rw [h] <;> norm_num
    · by_cases hlast : i = 4 * k - 1
      · -- Final X row at `nb + delta`: `kxE = 1`, lag `b`, `i` odd.
        have hXb : kchainYb k i = false := by
          show decide (i = 0 ∨ (2 * k - 1 ≤ i ∧ i ≤ 4 * k - 2)) = false
          rw [decide_eq_false_iff_not]
          rintro (h | ⟨h1, h2⟩) <;> omega
        have hlag : kchainLag k d r i = 2 * k * d + r := kchainLag_X hXb
        have hfac := kchain_x_fact hk hd hbits (hltn i hi)
        have hfac' : kchainTerm k d r delta kk i =
              -(kxE k d r (kchainR k d r delta i) : ℤ) ∨
            kchainTerm k d r delta kk i = 1 - (kxE k d r (kchainR k d r delta i) : ℤ) := by
          unfold kchainTerm
          rw [hlag]
          exact hfac
        have hRend := kchainR_end (k := k) (d := d) (r := r) (delta := delta) hk
        have hnb : 4 * k * (2 * k * d + r) - d - (2 * k * d + r) ≤ kchainR k d r delta i := by
          have hnr := ktail_nb_eq (k := k) (d := d) (r := r) hk1 hd
          rw [hlast, hRend, ← hnr]
          omega
        have hx1 : kxE k d r (kchainR k d r delta i) = 1 := by
          apply ktail_kxE_one hk hd hr hmr hnb
          have hlt := kchainR_lt_na hk hd hr hmr hdelta (4 * k - 1) (by omega)
          rwa [← hlast] at hlt
        rw [hx1] at hfac'
        have hodd : Odd i := by rw [hlast]; exact ⟨2 * k - 1, by omega⟩
        rw [hodd.neg_one_pow]
        rcases hfac' with h | h <;> rw [h] <;> norm_num
      · -- Y row with `2k - 1 ≤ i ≤ 4k - 2`: `kyE = 0` odd, `1` even.
        have hi2 : 2 * k - 1 ≤ i := by omega
        have hie4 : i ≤ 4 * k - 2 := by omega
        have hYb : kchainYb k i = true := (kchainYb_true_iff).2 (Or.inr ⟨hi2, hie4⟩)
        have hlag : kchainLag k d r i = (2 * k - 1) * d + r := kchainLag_Y hYb
        have hfac := kchain_y_fact hk hd hbits (hltn i hi)
        have hfac' : kchainTerm k d r delta kk i =
              (kyE k d r (kchainR k d r delta i) : ℤ) - 1 ∨
            kchainTerm k d r delta kk i = (kyE k d r (kchainR k d r delta i) : ℤ) := by
          unfold kchainTerm
          rw [hlag]
          exact hfac
        -- `kyE` is `1` on even rows and `0` on odd rows.
        have hpar : (i % 2 = 0 ∧ kyE k d r (kchainR k d r delta i) = 1) ∨
            (i % 2 = 1 ∧ kyE k d r (kchainR k d r delta i) = 0) := by
          by_cases hj1 : i = 2 * k - 1
          · subst hj1
            right
            refine ⟨?_, kchain_row_Y1 hk hd hr hmr hdelta⟩
            omega
          · by_cases hj2 : i = 2 * k
            · subst hj2
              left
              refine ⟨?_, kchain_row_Y2 hk hd hr hmr hdelta⟩
              omega
            · have hj3 : 3 ≤ i - (2 * k - 2) := by omega
              have hjle : i - (2 * k - 2) ≤ 2 * k := by omega
              have hie : i = 2 * k - 2 + (i - (2 * k - 2)) := by omega
              have hky := kchain_row_Yj hk hd hr hmr hdelta hj3 hjle
              rw [← hie] at hky
              have hmod : (i - (2 * k - 2)) % 2 = i % 2 := by omega
              rw [hky, hmod]
              by_cases hp : i % 2 = 0
              · left; exact ⟨hp, by simp [hp]⟩
              · right; exact ⟨by omega, by simp [hp]⟩
        rcases hpar with ⟨hp, hky⟩ | ⟨hp, hky⟩
        · have heven : Even i := Nat.even_iff.mpr hp
          have hpos : (-1 : ℤ) ^ i = 1 := heven.neg_one_pow
          rw [hky] at hfac'
          rw [hpos]
          rcases hfac' with h | h <;> rw [h] <;> norm_num
        · have hodd : Odd i := Nat.odd_iff.mpr hp
          have hneg : (-1 : ℤ) ^ i = -1 := hodd.neg_one_pow
          rw [hky] at hfac'
          rw [hneg]
          rcases hfac' with h | h <;> rw [h] <;> norm_num


/-- The final chain position `R (4k-1) = Qb + a + delta = nb + delta`. -/
def kChainEnd (k d r delta : ℕ) : ℕ :=
  kQb k d r + ((2 * k - 1) * d + r) + delta

theorem kchainR_end_eq {k d r delta : ℕ} (hk : 2 ≤ k) :
    kchainR k d r delta (4 * k - 1) = kChainEnd k d r delta :=
  kchainR_end hk

/-- Even `d`: `kk (R (4k-1)) <= 0`, where `R (4k-1) = Qb + a + delta`. -/
theorem kchain_final_nonpos {k d r delta : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hdelta : delta ≤ 1)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) :
    kk (kChainEnd k d r delta) ≤ 0 := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range (4 * k),
      (-1 : ℤ) ^ i * kchainTerm k d r delta kk i := by
    apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_range] at hi
    exact kchain_term_nonneg hk hd hr hmr hdelta hbits i (by omega)
  have htel := kchain_telescope (kk := kk) (k := k) (d := d) (r := r) (delta := delta)
    hk hd (4 * k - 1) (fun i hi1 hi2 => kchainR_lag_step hk hd hi1 hi2)
  have hrange : 4 * k - 1 + 1 = 4 * k := by omega
  rw [hrange] at htel
  have hlag0 : lagZK kk (kchainLag k d r 0) (kchainR k d r delta 0) = 0 := by
    have hYb : kchainYb k 0 = true := (kchainYb_true_iff).2 (Or.inl rfl)
    rw [kchainLag_Y hYb]
    apply lagZK_eq_zero_of_lt
    have hr2 : 2 ≤ r := ktail_r_ge_two hd hr hmr
    show (2 * k - 1) * d + delta < (2 * k - 1) * d + r
    omega
  have hpow : (-1 : ℤ) ^ (4 * k - 1) = -1 := by
    have hodd : Odd (4 * k - 1) := ⟨2 * k - 1, by omega⟩
    exact hodd.neg_one_pow
  have hterm_eq : (fun i => (-1 : ℤ) ^ i *
        (kk (kchainR k d r delta i) + lagZK kk (kchainLag k d r i) (kchainR k d r delta i)))
      = (fun i => (-1 : ℤ) ^ i * kchainTerm k d r delta kk i) := rfl
  rw [hterm_eq, hlag0, hpow, kchainR_end_eq hk, zero_add] at htel
  omega


/-- Even `d`: the alternating constant vanishes: `kk (Qb + w) = 0` for `0 <= w < a + b`. -/
theorem kk_tail_zero_even {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) (hdE : Even d) :
    ∀ v, kQb k d r ≤ v → v < 4 * k * (2 * k * d + r) - d → kk v = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hrO := ktail_r_odd hdE hcop
  have haO := ktail_a_odd hk1 hdE hrO
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set c := ktailZ k d r kk 0 with hc
  -- `kk (nb + delta) = -(-1)^delta * c`, and `<= 0` for both `delta`.
  have hval : ∀ delta ≤ 1, ktailZ k d r kk (a + delta) = (-1 : ℤ) ^ (a + delta) * c := by
    intro delta hdelta
    have hw : a + delta < b + a := by
      have hb0 := k_cell_b_pos (r := r) hk1 hd
      omega
    have h := ktail_z_alt hk hd hr hmr hcop hbits hdE hw
    rw [hc]
    exact h
  have hc0 : c = 0 := by
    -- delta = 0 gives `-c <= 0`; delta = 1 gives `c <= 0`.
    have h0 := kchain_final_nonpos hk hd hr hmr (delta := 0) (by omega) hbits
    have h1 := kchain_final_nonpos hk hd hr hmr (delta := 1) (by omega) hbits
    have he0 : kChainEnd k d r 0 = kQb k d r + a := by
      simp [kChainEnd, ha]
    have he1 : kChainEnd k d r 1 = kQb k d r + (a + 1) := by
      simp [kChainEnd, ha]; omega
    rw [he0] at h0
    rw [he1] at h1
    have hz0 : kk (kQb k d r + a) = ktailZ k d r kk a := rfl
    have hz1 : kk (kQb k d r + (a + 1)) = ktailZ k d r kk (a + 1) := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    have hv0 : ktailZ k d r kk a = (-1 : ℤ) ^ a * c := by
      simpa using hval 0 (by omega)
    have hv1 := hval 1 (by omega)
    have hp0 : (-1 : ℤ) ^ a = -1 := haO.neg_one_pow
    have hp1 : (-1 : ℤ) ^ (a + 1) = 1 := by
      have hev : Even (a + 1) := by
        obtain ⟨m, hm⟩ := haO
        exact ⟨m + 1, by omega⟩
      exact hev.neg_one_pow
    rw [hv0, hp0] at h0
    rw [hv1, hp1] at h1
    omega
  intro v hv1 hv2
  have hvL : v - kQb k d r < b + a := by
    have hn := ktail_n_eq_Qb_add (k := k) (d := d) (r := r) hk1 hd
    rw [← hb, ← ha] at hn
    omega
  have h := ktail_z_alt hk hd hr hmr hcop hbits hdE hvL
  have hvq : kQb k d r + (v - kQb k d r) = v := by omega
  rw [← hvq]
  change ktailZ k d r kk (v - kQb k d r) = 0
  rw [h]
  show (-1 : ℤ) ^ (v - kQb k d r) * c = 0
  rw [hc0, mul_zero]

/-- Unconditional tail vanishing for every `d`: `kk v = 0` on `[Qb, n)`. -/
theorem kk_tail_zero {k d r : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hcop : Nat.Coprime r d)
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hbits : IsKBits k d r F kk) :
    ∀ v, kQb k d r ≤ v → v < 4 * k * (2 * k * d + r) - d → kk v = 0 := by
  rcases Nat.mod_two_eq_zero_or_one d with hpar | hpar
  · exact fun v hv1 hv2 => kk_tail_zero_even hk hd hr hmr hcop hbits
      (Nat.even_iff.mpr hpar) v hv1 hv2
  · exact fun v hv1 hv2 => kk_tail_zero_odd hk hd hr hmr hbits
      (Nat.odd_iff.mpr hpar) hv1 hv2

/-! ## B-side cells: row pattern and G6 -/

/-- For `1 ≤ t ≤ 2k-3`, `n - 1 - B(t,j,l) = (t+3) a + ((j+1) d + l - d)` in `ℕ`:
`n - 1 - B = (t+2) a + (j+1) d + l`. -/
theorem kcellB_R_eq {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 3) (hj : j < t) (hl : l < d - r) :
    (4 * k * (2 * k * d + r) - d) - 1 - kcellB k d r t j l =
      (t + 2) * ((2 * k - 1) * d + r) + ((j + 1) * d + l) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  set Q := (4 * k - 2) * b with hQdef
  set A := kcellA k d r t j l with hAdef
  set n := 4 * k * b - d with hn
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk
  have hltA : A < Q := by
    have h := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk hd hr ht (by omega) hj hl
    have hQ : kQb k d r = Q := rfl
    rwa [hQ] at h
  have hQsum : kcellB k d r t j l + A + 1 = Q := by
    unfold kcellB; rw [← hQdef, ← hAdef]; omega
  have hnQ : n = Q + a + b := by
    have h := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
    have hQ : kQb k d r = Q := rfl
    rw [← hn, ← ha, ← hb, hQ] at h
    omega
  have hBlt : kcellB k d r t j l < n := by
    have h := kcellB_lt_n (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
      hk hd hr ht
    rwa [← hn] at h
  have hA : A = t * a + j * d + l := rfl
  have hZ : (((n - 1 - kcellB k d r t j l : ℕ)) : ℤ) =
      (((t + 2) * a + ((j + 1) * d + l) : ℕ) : ℤ) := by
    have hsubeq : n - 1 - kcellB k d r t j l = n - (kcellB k d r t j l + 1) := by omega
    rw [hsubeq, Nat.cast_sub (by omega : kcellB k d r t j l + 1 ≤ n)]
    have hnZ : (n : ℤ) = (Q : ℤ) + (a : ℤ) + (b : ℤ) := by rw [hnQ]; push_cast; ring
    have hQZ : (Q : ℤ) = ((kcellB k d r t j l : ℕ) : ℤ) + (A : ℤ) + 1 := by
      rw [← hQsum]; push_cast; ring
    rw [hnZ, hQZ, hA]
    push_cast
    have hbZ : (b : ℤ) = (a : ℤ) + (d : ℤ) := by rw [hbd]; push_cast; ring
    rw [hbZ]
    ring
  exact_mod_cast hZ

/-- Quotient formula for B cells with `1 ≤ t ≤ 2k-3`: `(n-1-B)/a = t + 2`. -/
theorem kcellB_R_div {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 3) (hj : j < t) (hl : l < d - r) :
    ((4 * k * (2 * k * d + r) - d) - 1 - kcellB k d r t j l) / ((2 * k - 1) * d + r) = t + 2 := by
  rw [kcellB_R_eq hk hd hr ht ht2 hj hl]
  set a := (2 * k - 1) * d + r with ha
  set u := (j + 1) * d + l with hu
  have ha0 : 0 < a := by rw [ha]; exact k_cell_a_pos hk hd
  have hu_lt : u < a := by
    have hjd : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
    have htd : t * d + d = (t + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    have h1 : u < (t + 1) * d := by omega
    have h2 : (t + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have h3 : (2 * k - 1) * d ≤ a := by rw [ha]; omega
    omega
  apply Nat.div_eq_of_lt_le
  · show (t + 2) * a ≤ (t + 2) * a + u
    omega
  · show (t + 2) * a + u < (t + 2 + 1) * a
    have hstep : (t + 2 + 1) * a = (t + 2) * a + a := by ring
    rw [hstep]
    omega

/-- Quotient formula for B cells with `1 ≤ t ≤ 2k-3` by `b`: `(n-1-B)/b = t + 1`. -/
theorem kcellB_R_div_b {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 3) (hj : j < t) (hl : l < d - r) :
    ((4 * k * (2 * k * d + r) - d) - 1 - kcellB k d r t j l) / (2 * k * d + r) = t + 1 := by
  rw [kcellB_R_eq hk hd hr ht ht2 hj hl]
  set a := (2 * k - 1) * d + r with ha
  set u := (j + 1) * d + l with hu
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := by rw [ha, hb]; exact k_b_def k d r hk
  have hu_lt : u < a := by
    have hjd : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
    have htd : t * d + d = (t + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    have h1 : u < (t + 1) * d := by omega
    have h2 : (t + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have h3 : (2 * k - 1) * d ≤ a := by rw [ha]; omega
    omega
  have hlow : (t + 1) * b ≤ (t + 2) * a + u := by
    have hb1 : (t + 1) * b = (t + 1) * a + (t + 1) * d := by rw [hbd, Nat.mul_add]
    have ha2 : (t + 2) * a = (t + 1) * a + a := by ring
    have h3 : (t + 1) * d ≤ a := by
      have h4 : (t + 1) * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d (by omega)
      have h5 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        have : (2 * k - 2) * d + d = ((2 * k - 2) + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
        rw [this]; congr 1; omega
      rw [ha]; omega
    omega
  have hhigh : (t + 2) * a + u < (t + 2) * b := by
    have hb1 : (t + 2) * b = (t + 2) * a + (t + 2) * d := by rw [hbd, Nat.mul_add]
    have hu2 : u < (t + 2) * d := by
      have hu1 : u < (j + 2) * d := by
        have h1 : u = (j + 1) * d + l := hu
        have h2 : (j + 2) * d = (j + 1) * d + d := by ring
        omega
      have h3 : j + 2 ≤ t + 2 := by omega
      have h4 := Nat.mul_le_mul_right d h3
      omega
    omega
  apply Nat.div_eq_of_lt_le hlow
  show (t + 2) * a + u < (t + 1 + 1) * b
  have heq : t + 1 + 1 = t + 2 := by omega
  rw [heq]
  exact hhigh

/-- For `t = 2k-2`, B cells lie in the middle `D`-region with quotient `4k-3-j`. -/
theorem kcellB_M_eq {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 2) (hl : l < d - r) :
    kcellB k d r (2 * k - 2) j l =
      2 * k * ((2 * k - 1) * d + r) + (4 * k - 3 - j) * d + (d - 1 - l) := by
  have hA2 : kcellA k d r (2 * k - 2) j l + ((2 * k - 1) * d + r) =
      kcellA k d r (2 * k - 1) j l := by
    unfold kcellA
    have h1 : (2 * k - 1) * ((2 * k - 1) * d + r) =
        (2 * k - 2) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
      have h2 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      rw [h2, Nat.add_mul, Nat.one_mul]
    rw [h1]
    omega
  -- both sids < Qb, so rewrite Qb - 1 - A
  have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  have hlt := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := 2 * k - 2) (j := j) (l := l)
    hk hd hr (by omega) (by omega) (by omega) hl
  have hlt2 := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := 2 * k - 1) (j := j) (l := l)
    hk hd hr (by omega) (by omega) (by omega) hl
  rw [hQ] at hlt hlt2
  have hsubeq : kcellB k d r (2 * k - 2) j l =
      kcellB k d r (2 * k - 1) j l + ((2 * k - 1) * d + r) := by
    unfold kcellB
    rw [← hA2]
    omega
  rw [hsubeq, kcellB_bot_add_a hk hd hr (by omega) hl]
  have h2 : 2 * (2 * k - 1) - j - 1 = 4 * k - 3 - j := by omega
  rw [h2]

/-- Row pattern for B cells with `1 ≤ t ≤ 2k-3` (reflected region):
`(kxE, kyE) = (1,0)` for odd `t`, `(0,1)` for even `t`. -/
theorem kcellB_E_R {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 3) (hj : j < t) (hl : l < d - r) :
    (kxE k d r (kcellB k d r t j l) = if t % 2 = 1 then 1 else 0) ∧
      (kyE k d r (kcellB k d r t j l) = if t % 2 = 1 then 0 else 1) := by
  have hk1 : 1 ≤ k := hk
  have hltB := kcellB_lt_n (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
    hk hd hr ht
  set a := (2 * k - 1) * d + r with ha
  set u := (j + 1) * d + l with hu
  have ha0 : 0 < a := by rw [ha]; exact k_cell_a_pos hk hd
  have hu_lt : u < a := by
    have hjd : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
    have htd : t * d + d = (t + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    have h1 : u < (t + 1) * d := by omega
    have h2 : (t + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
    have h3 : (2 * k - 1) * d ≤ a := by rw [ha]; omega
    omega
  have ht2' : t + 2 ≤ 2 * k - 1 := by omega
  have hnq := k_n_eq (k := k) (d := d) (r := r) hk
  set n := 4 * k * (2 * k * d + r) - d with hn
  rw [← ha] at hnq
  -- `n - 1 - E0 = 2ka - 1`
  have h2ka : 1 ≤ 2 * k * a := by
    have ha1 : 1 ≤ a := k_cell_a_pos hk hd
    have h1 : 1 ≤ 2 * k := by omega
    have := Nat.mul_le_mul h1 ha1
    simpa using this
  have hE0eq : 2 * k * a + (4 * k - 1) * d = n - 2 * k * a := by omega
  have hLle : (t + 2) * a + u ≤ 2 * k * a - 1 := by
    have h1 : (t + 2) * a ≤ (2 * k - 1) * a := Nat.mul_le_mul_right a ht2'
    have h2 : (2 * k - 1) * a + a = 2 * k * a := by
      have hh : (2 * k - 1) * a + a = ((2 * k - 1) + 1) * a := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hh]
      congr 1
      omega
    omega
  have hE0le : 2 * k * a + (4 * k - 1) * d ≤ kcellB k d r t j l := by
    have hRe := kcellB_R_eq hk hd hr ht ht2 hj hl
    rw [← hu, ← ha, ← hn] at hRe
    omega
  constructor
  · rw [kxE_of_R hk hd hE0le hltB, kcellB_R_div hk hd hr ht ht2 hj hl]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h2 : (t + 2) % 2 = 0 := by omega
      simp [h, h2]
    · have h2 : (t + 2) % 2 = 1 := by omega
      simp [h, h2]
  · rw [kyE_of_R hk hd hE0le hltB, kcellB_R_div_b hk hd hr ht ht2 hj hl]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h2 : (t + 1) % 2 = 1 := by omega
      simp [h, h2]
    · have h2 : (t + 1) % 2 = 0 := by omega
      simp [h, h2]

/-- Row pattern for the second-to-bottom B row `t = 2k-2` (middle `D`-region):
`(kxE, kyE) = (0,1)`. -/
theorem kcellB_E_M {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r) (hj : j < 2 * k - 2) (hl : l < d - r) :
    (kxE k d r (kcellB k d r (2 * k - 2) j l) = 0) ∧
      (kyE k d r (kcellB k d r (2 * k - 2) j l) = 1) := by
  have hq : 4 * k - 3 - j < 4 * k - 1 := by omega
  have hi : d - 1 - l < d := by omega
  have hq2 : 2 * k + 1 ≤ 4 * k - 3 - j + 1 := by omega
  have h := kcellB_M_eq hk hd hr hj hl
  constructor
  · rw [h, kxE_D_form hk hd hr hmr hq hi]
    rw [if_neg (by omega : ¬ (4 * k - 3 - j + 1 ≤ 2 * k - 1 ∧ d - r ≤ d - 1 - l))]
  · rw [h, kyE_D_form hk hd hr hmr hq hi]
    rw [if_neg (by omega : ¬ (4 * k - 3 - j + 1 ≤ 2 * k - 1))]

/-- The row pattern at every `1 ≤ t ≤ 2k-2`: `(1,0)` odd, `(0,1)` even. -/
theorem kcellB_row {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hmr : d < 2 * r)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 2) (hj : j < t) (hl : l < d - r) :
    (kxE k d r (kcellB k d r t j l) = if t % 2 = 1 then 1 else 0) ∧
      (kyE k d r (kcellB k d r t j l) = if t % 2 = 1 then 0 else 1) := by
  by_cases hb : t ≤ 2 * k - 3
  · exact kcellB_E_R hk hd hr ht hb hj hl
  · have ht' : t = 2 * k - 2 := by omega
    subst ht'
    obtain ⟨hx, hy⟩ := kcellB_E_M hk hd hr hmr hj hl
    have hpar : (2 * k - 2) % 2 = 0 := by omega
    simp [hx, hy, hpar]

/-- B-cell parent identity: `B(t,j,l) = B(t+1,j,l) + a` for `1 ≤ t < 2k-1`. -/
theorem kcellB_add_a {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 2) (hj : j < t) (hl : l < d - r) :
    kcellB k d r t j l = kcellB k d r (t + 1) j l + ((2 * k - 1) * d + r) := by
  have hA := kcellA_add_a k d r t j l
  have hlt := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
    hk hd hr ht (by omega) hj hl
  have hlt1 := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t + 1) (j := j) (l := l)
    hk hd hr (by omega) (by omega) (by omega) hl
  have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  rw [hQ] at hlt hlt1
  unfold kcellB
  omega

/-- B-cell parent identity: `B(t,j,l) = B(t+1,j+1,l) + b` for `1 ≤ t < 2k-1`. -/
theorem kcellB_add_b {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 2) (hj : j < t) (hl : l < d - r) :
    kcellB k d r t j l = kcellB k d r (t + 1) (j + 1) l + (2 * k * d + r) := by
  have hA := kcellA_add_b (k := k) (d := d) (r := r) (t := t) (j := j) (l := l) hk
  have hA2 : kcellA k d r (t + 1) (j + 1) l = kcellA k d r (t + 1) j l + j * 0 + d := by
    unfold kcellA; ring
  have hAsum : kcellA k d r t j l + (2 * k * d + r) =
      kcellA k d r (t + 1) (j + 1) l := by omega
  have hlt := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l)
    hk hd hr ht (by omega) hj hl
  have hlt1 := kcellA_lt_Qb (k := k) (d := d) (r := r) (t := t + 1) (j := j + 1) (l := l)
    hk hd hr (by omega) (by omega) (by omega) hl
  have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  rw [hQ] at hlt hlt1
  unfold kcellB
  omega

/-- G6 on the B side, conditional on the cell sign rule (G5 at B cells):
if `kk (B(t,j,l)) = eps(t)` for `1 ≤ t < n2 = 2k-1`, then both parents
`B(t+1,j,l)` and `B(t+1,j+1,l)` carry `eps(t+1)`. -/
theorem kG6_B {k d r t j l : ℕ}
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk)
    (hG5 : ∀ t' j' l', 1 ≤ t' → t' ≤ 2 * k - 1 → j' < t' → l' < d - r →
      kk (kcellB k d r t' j' l') = 0 ∨ kk (kcellB k d r t' j' l') = keps t')
    (ht : 1 ≤ t) (ht2 : t < 2 * k - 1) (hj : j < t) (hl : l < d - r)
    (h0 : kk (kcellB k d r t j l) = keps t) :
    kk (kcellB k d r (t + 1) j l) = keps (t + 1) ∧
      kk (kcellB k d r (t + 1) (j + 1) l) = keps (t + 1) := by
  set v := kcellB k d r t j l with hv
  set w1 := kcellB k d r (t + 1) j l with hw1
  set w2 := kcellB k d r (t + 1) (j + 1) l with hw2
  have hvn : v < 4 * k * (2 * k * d + r) - d :=
    kcellB_lt_n (k := k) (d := d) (r := r) (t := t) (j := j) (l := l) hk hd hr ht
  have hadd1 : v = w1 + ((2 * k - 1) * d + r) := kcellB_add_a hk hd hr ht (by omega) hj hl
  have hadd2 : v = w2 + (2 * k * d + r) := kcellB_add_b hk hd hr ht (by omega) hj hl
  have hlag1 : lagZK kk ((2 * k - 1) * d + r) v = kk w1 := by
    have hle : (2 * k - 1) * d + r ≤ v := by omega
    have hsub : v - ((2 * k - 1) * d + r) = w1 := by omega
    simp only [lagZK, if_pos hle, hsub]
  have hlag2 : lagZK kk (2 * k * d + r) v = kk w2 := by
    have hle : 2 * k * d + r ≤ v := by omega
    have hsub : v - (2 * k * d + r) = w2 := by omega
    simp only [lagZK, if_pos hle, hsub]
  obtain ⟨hx, hy⟩ := hbits v hvn
  have hrow0 := kcellB_row hk hd hr hmr ht (by omega) hj hl
  have hrow1 : kxE k d r v = if t % 2 = 1 then 1 else 0 := by rw [hv]; exact hrow0.1
  have hrow2 : kyE k d r v = if t % 2 = 1 then 0 else 1 := by rw [hv]; exact hrow0.2
  rw [hrow2, hlag1, h0] at hy
  rw [hrow1, hlag2, h0] at hx
  have hG1 := hG5 (t + 1) j l (by omega) (by omega) (by omega) hl
  have hG2 := hG5 (t + 1) (j + 1) l (by omega) (by omega) (by omega) hl
  rw [← hw1] at hG1
  rw [← hw2] at hG2
  have hleB : (indB F (2 * k * d + r) v : ℤ) ≤ 1 := by
    exact_mod_cast indB_le_one (E := F) (2 * k * d + r) v
  have hgeB : (0 : ℤ) ≤ (indB F (2 * k * d + r) v : ℤ) := by
    exact_mod_cast Nat.zero_le (indB F (2 * k * d + r) v)
  have hleA : (indA F ((2 * k - 1) * d + r) v : ℤ) ≤ 1 := by
    exact_mod_cast indA_le_one (E := F) ((2 * k - 1) * d + r) v
  have hgeA : (0 : ℤ) ≤ (indA F ((2 * k - 1) * d + r) v : ℤ) := by
    exact_mod_cast Nat.zero_le (indA F ((2 * k - 1) * d + r) v)
  by_cases hp : t % 2 = 1
  · have het : keps t = 1 := keps_odd hp
    have het1 : keps (t + 1) = -1 := by
      rw [keps_succ_odd hp, het]
    rw [if_pos hp] at hy
    rw [if_pos hp] at hx
    rw [het] at hy hx
    constructor
    · rw [het1]; rcases hG1 with hz | hz <;> omega
    · rw [het1]; rcases hG2 with hz | hz <;> omega
  · have h1 : t % 2 = 0 := by omega
    have het : keps t = -1 := keps_even h1
    have het1 : keps (t + 1) = 1 := by
      rw [keps_succ_even h1, het]; norm_num
    rw [if_neg hp] at hy
    rw [if_neg hp] at hx
    rw [het] at hy hx
    constructor
    · rw [het1]; rcases hG1 with hz | hz <;> omega
    · rw [het1]; rcases hG2 with hz | hz <;> omega

end Leaper

