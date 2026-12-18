import Proofs.Conj3UK_Bits

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: cell positions

* `kcellA`, `kcellB`: the cell positions `A(t,j,l) = t a + j d + l` and
  `B(t,j,l) = C0 - A(t,j,l)` with `C0 = (4k-2)b - 1`, `Qb = C0 + 1`;
* range lemmas: `A < Qb`, `B < n - b`, both `< n`;
* bottom-cell table P1 (`kP1_A_*`, `kP1_B_*`): for a bottom cell (`t = n2 = 2k-1`)
  `kxE v = 0`, `kyE v = 1`, `kxE (v+b) = 0`, `kyE (v+a) = 1`;
* G7 position identities (`kG7_pos_a`, `kG7_pos_b`) and the bottom conflict lemma
  `kG7` from `IsKBits`;
* G6 from G5 on the A side (`kG6_A`): `eps(t)` at a cell of row `t < n2` forces
  `eps(t+1)` at its two children (the B side, `kG6_B`, is in `Conj3UK_Tail`).
-/

namespace Leaper

open SimpleGraph

/-! ## Basic arithmetic helpers -/

theorem k_cell_a_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < (2 * k - 1) * d + r := by
  have h1 : 0 < (2 * k - 1) * d := Nat.mul_pos (by omega) hd
  omega

theorem k_cell_b_pos {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    0 < 2 * k * d + r := by
  have h1 : 0 < 2 * k * d := Nat.mul_pos (by omega) hd
  omega

/-- `C0 = (4k-2) b - 1 = n - 1 - a - b`. -/
theorem k_cell_C0_eq {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    (4 * k - 2) * (2 * k * d + r) - 1 =
      4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - (2 * k * d + r) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hbd : b = a + d := k_b_def k d r hk
  have hb0 : 0 < b := by rw [hb]; exact k_cell_b_pos hk hd
  have h2 : 4 * k * b = 2 * (2 * k - 1) * b + 2 * b := by
    have : 4 * k = 2 * (2 * k - 1) + 2 := by omega
    rw [this, Nat.add_mul]
  have h4 : 2 * (2 * k - 1) = 4 * k - 2 := by omega
  rw [h4] at h2
  rw [h2, hbd]
  omega

/-- `A(t,j,l) = t a + j d + l`. -/
def kcellA (k d r t j l : ℕ) : ℕ :=
  t * ((2 * k - 1) * d + r) + j * d + l

/-- `B(t,j,l) = C0 - A(t,j,l)`, `C0 = (4k-2) b - 1`. -/
def kcellB (k d r t j l : ℕ) : ℕ :=
  (4 * k - 2) * (2 * k * d + r) - 1 - kcellA k d r t j l

/-- `Qb = C0 + 1 = (4k-2) b`. -/
def kQb (k d r : ℕ) : ℕ :=
  (4 * k - 2) * (2 * k * d + r)

/-! ## Cell position ranges -/

/-- `(2k-1)d ≥ d` for `k ≥ 1`. -/
theorem k_pred_d_ge {k d : ℕ} (hk : 1 ≤ k) : d ≤ (2 * k - 1) * d := by
  have h : 1 ≤ 2 * k - 1 := by omega
  have := Nat.mul_le_mul_right d h
  simpa using this

/-- `2b - d = b + a`. -/
theorem k_two_b_minus_d {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * (2 * k * d + r) - d = (2 * k * d + r) + ((2 * k - 1) * d + r) := by
  have hbd := k_b_def k d r hk
  have hb0 := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- `n = Qb + b + a`. -/
theorem k_n_eq_Qb_add {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d =
      kQb k d r + (2 * k * d + r) + ((2 * k - 1) * d + r) := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hb0 : 0 < b := by rw [hb]; exact k_cell_b_pos hk hd
  have hbd : b = a + d := k_b_def k d r hk
  have h3 : d ≤ 2 * b := by omega
  have h1 : 4 * k * b = (4 * k - 2) * b + 2 * b := by
    have h4 : 4 * k = (4 * k - 2) + 2 := by omega
    calc 4 * k * b = ((4 * k - 2) + 2) * b := by rw [← h4]
      _ = (4 * k - 2) * b + 2 * b := Nat.add_mul _ _ _
  have h4 : (4 * k - 2) * b + 2 * b - d = (4 * k - 2) * b + (2 * b - d) :=
    Nat.add_sub_assoc h3 ((4 * k - 2) * b)
  have h5 : 2 * b - d = b + a := k_two_b_minus_d hk hd
  change 4 * k * b - d = (4 * k - 2) * b + b + a
  rw [h1, h4, h5]
  omega

/-- A cell `A(t,j,l)` with `1 ≤ t ≤ 2k-1`, `j < t`, `l < d-r` lies below `Qb`. -/
theorem kcellA_lt_Qb {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kcellA k d r t j l < kQb k d r := by
  set a := (2 * k - 1) * d + r with ha
  set b := 2 * k * d + r with hb
  have hb0 : 0 < b := by rw [hb]; exact k_cell_b_pos hk hd
  have hab : a < b := by rw [ha, hb]; have := k_b_def k d r hk; omega
  have hjd : j * d + l < t * d := by
    have h1 : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have htd : t * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d ht2
  have hpa : (2 * k - 1) * d ≤ a := by rw [ha]; omega
  have hla : j * d + l < a := lt_of_lt_of_le hjd (le_trans htd hpa)
  have h5 : (t + 1) * a = t * a + a := by rw [Nat.add_mul, Nat.one_mul]
  have hlt : kcellA k d r t j l < (t + 1) * a := by
    have hA : kcellA k d r t j l = t * a + (j * d + l) := by
      unfold kcellA; rw [ha]; omega
    rw [hA, h5]
    exact Nat.add_lt_add_left hla (t * a)
  have hle1 : (t + 1) * a ≤ 2 * k * a := Nat.mul_le_mul_right a (by omega)
  have hlt2 : 2 * k * a < 2 * k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hle2 : 2 * k * b ≤ kQb k d r := by
    change 2 * k * b ≤ (4 * k - 2) * b
    exact Nat.mul_le_mul_right b (by omega)
  exact lt_of_lt_of_le hlt (le_trans hle1 (le_trans (le_of_lt hlt2) hle2))

/-- `n - b = Qb + a`. -/
theorem k_nb_eq_Qb_add {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    4 * k * (2 * k * d + r) - d - (2 * k * d + r) =
      kQb k d r + ((2 * k - 1) * d + r) := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  omega

/-- A `B` cell lies below `n - b`. -/
theorem kcellB_lt_nb {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) :
    kcellB k d r t j l < 4 * k * (2 * k * d + r) - d - (2 * k * d + r) := by
  have hnb := k_nb_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have ha0 := k_cell_a_pos (k := k) (d := d) (r := r) hk hd
  have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
  unfold kcellB
  omega

/-- `b < n`. -/
theorem k_b_lt_n {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * k * d + r < 4 * k * (2 * k * d + r) - d := by
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb0 := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  have ha0 := k_cell_a_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- A cell `A(t,j,l)` lies below `n`. -/
theorem kcellA_lt_n {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kcellA k d r t j l < 4 * k * (2 * k * d + r) - d := by
  have h1 := kcellA_lt_Qb (k := k) (d := d) (r := r) hk hd hr ht ht2 hj hl
  have hn := k_n_eq_Qb_add (k := k) (d := d) (r := r) hk hd
  have hb0 := k_cell_b_pos (k := k) (d := d) (r := r) hk hd
  omega

/-- A `B` cell lies below `n`. -/
theorem kcellB_lt_n {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) :
    kcellB k d r t j l < 4 * k * (2 * k * d + r) - d := by
  have h := kcellB_lt_nb (k := k) (d := d) (r := r) (t := t) (j := j) (l := l) hk hd hr ht
  have hbn := k_b_lt_n (k := k) (d := d) (r := r) hk hd
  omega

/-! ## Bottom-cell E-table P1 -/

/-- `n2 = 2k - 1` is odd for `k ≥ 1`. -/
theorem k_bot_odd {k : ℕ} (hk : 1 ≤ k) : (2 * k - 1) % 2 = 1 := by omega

/-- `(j+1) * d = j * d + d`. -/
theorem k_succ_mul (j d : ℕ) : (j + 1) * d = j * d + d := by
  rw [Nat.add_mul, Nat.one_mul]

/-- `A(n2,j,l) = (2k-1) a + (j d + l)`. -/
theorem kcellA_bot_eq (k d r j l : ℕ) :
    kcellA k d r (2 * k - 1) j l =
      (2 * k - 1) * ((2 * k - 1) * d + r) + (j * d + l) := by
  unfold kcellA; ring

/-- `(2k-2) b + (d + r) = (2k-1) a`. -/
theorem k_bot_u_eq {k d r : ℕ} (hk : 1 ≤ k) :
    (2 * k - 2) * (2 * k * d + r) + (d + r) =
      (2 * k - 1) * ((2 * k - 1) * d + r) := by
  set u := 2 * k - 2 with hu
  have hu1 : 2 * k - 1 = u + 1 := by omega
  have hk2 : 2 * k = u + 2 := by omega
  rw [hu1, hk2]
  ring

/-- `(2k-1) a + b = 2k a + d`. -/
theorem k_bot_b_eq {k d r : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * ((2 * k - 1) * d + r) + (2 * k * d + r) =
      2 * k * ((2 * k - 1) * d + r) + d := by
  set u := 2 * k - 2 with hu
  have hu1 : 2 * k - 1 = u + 1 := by omega
  have hk2 : 2 * k = u + 2 := by omega
  rw [hu1, hk2]
  ring

/-- `(2k-1) a + a = 2k a`. -/
theorem k_bot_a_eq {k d r : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) := by
  rw [n_mul_pred_add (n := 2 * k) (m := (2 * k - 1) * d + r) (by omega)]

/-- For a bottom A cell `w = A(n2,j,l)` with `j < n2`, `l < m`: `w < J`. -/
theorem kcellA_bot_lt_J {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kcellA k d r (2 * k - 1) j l < 2 * k * ((2 * k - 1) * d + r) := by
  have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hp := k_pred_d_ge (k := k) (d := d) hk
  have hq : j * d + l < (2 * k - 1) * d + r := by omega
  have hA := kcellA_bot_eq k d r j l
  have hJ : 2 * k * ((2 * k - 1) * d + r) =
      (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) :=
    n_mul_pred_add (n := 2 * k) (m := (2 * k - 1) * d + r) (by omega)
  rw [hA, hJ]; omega

/-- For a bottom A cell `w = A(n2,j,l)`: `kxE w = 0`. -/
theorem kP1_A_x {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kxE k d r (kcellA k d r (2 * k - 1) j l) = 0 := by
  have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hp := k_pred_d_ge (k := k) (d := d) hk
  have hq : j * d + l < (2 * k - 1) * d + r := by omega
  have h := kxE_L_blk (k := k) (d := d) (r := r) (q := 2 * k - 1) (u := j * d + l)
    (by omega) (hq)
  rw [kcellA_bot_eq, h]
  rw [if_neg (by have := k_bot_odd hk; omega : ¬ (2 * k - 1) % 2 = 0)]

/-- For a bottom A cell `w = A(n2,j,l)`: `kyE w = 1`. -/
theorem kP1_A_y {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellA k d r (2 * k - 1) j l) = 1 := by
  have h1 : (j + 1) * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hq : j * d + l < (2 * k - 1) * d := by omega
  have hw2 : kcellA k d r (2 * k - 1) j l =
      (2 * k - 2) * (2 * k * d + r) + (d + r + (j * d + l)) := by
    have e1 : (2 * k - 2) * (2 * k * d + r) + (d + r + (j * d + l)) =
        ((2 * k - 2) * (2 * k * d + r) + (d + r)) + (j * d + l) := by omega
    rw [e1, k_bot_u_eq hk, kcellA_bot_eq]
  have hu_lt : d + r + (j * d + l) < 2 * k * d + r := by
    have hbdef := k_b_def k d r hk
    omega
  have hltJ : kcellA k d r (2 * k - 1) j l < 2 * k * ((2 * k - 1) * d + r) :=
    kcellA_bot_lt_J hk hd hr hj hl
  have hblk := kyE_L_blk (k := k) (d := d) (r := r) (q := 2 * k - 2)
    (u := d + r + (j * d + l)) (by rw [← hw2]; exact hltJ) hu_lt
  rw [hw2, hblk]
  exact if_pos (by omega : (2 * k - 2) % 2 = 0)

/-- For a bottom A cell `w = A(n2,j,l)`: `kxE (w + b) = 0`. -/
theorem kP1_A_xb {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kxE k d r (kcellA k d r (2 * k - 1) j l + (2 * k * d + r)) = 0 := by
  have hq : j + 1 < 4 * k - 1 := by omega
  have hl' : l < d := by omega
  have hval : kcellA k d r (2 * k - 1) j l + (2 * k * d + r) =
      2 * k * ((2 * k - 1) * d + r) + (j + 1) * d + l := by
    have e1 : kcellA k d r (2 * k - 1) j l + (2 * k * d + r) =
        ((2 * k - 1) * ((2 * k - 1) * d + r) + (2 * k * d + r)) + (j * d + l) := by
      rw [kcellA_bot_eq]; omega
    rw [e1, k_bot_b_eq hk, k_succ_mul]
    ring
  have h := kxE_D_form (k := k) (d := d) (r := r) hk hd hr hmr (q := j + 1) (i := l) hq hl'
  rw [hval, h]
  rw [if_neg (by omega : ¬ (j + 1 + 1 ≤ 2 * k - 1 ∧ d - r ≤ l))]

/-- For a bottom A cell `w = A(n2,j,l)`: `kyE (w + a) = 1`. -/
theorem kP1_A_ya {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) = 1 := by
  have hq : j < 4 * k - 1 := by omega
  have hl' : l < d := by have := hr; omega
  have hval : kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + j * d + l := by
    have e1 : kcellA k d r (2 * k - 1) j l + ((2 * k - 1) * d + r) =
        ((2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r)) + (j * d + l) := by
      rw [kcellA_bot_eq]; omega
    rw [e1, k_bot_a_eq hk]
    ring
  have h := kyE_D_form (k := k) (d := d) (r := r) hk hd hr hmr (q := j) (i := l) hq hl'
  rw [hval, h]
  rw [if_pos (by omega : j + 1 ≤ 2 * k - 1), if_pos (by omega : l < d - r)]

/-! ### Cast helpers for the B side -/

theorem k_cast_sub_one (n : ℕ) (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
  rw [Nat.cast_sub hn]; norm_num

theorem k_cast_nj1 (n j : ℕ) (hj : j < n) : ((n - j - 1 : ℕ) : ℤ) = (n : ℤ) - j - 1 := by
  have h : n - j - 1 = n - (j + 1) := by omega
  rw [h, Nat.cast_sub (by omega : j + 1 ≤ n)]
  push_cast; ring

theorem k_cast_drl (d r l : ℕ) (hl : l < d - r) :
    ((d - r - 1 - l : ℕ) : ℤ) = (d : ℤ) - r - l - 1 := by
  have h : d - r - 1 - l = d - (r + l + 1) := by omega
  rw [h, Nat.cast_sub (by omega : r + l + 1 ≤ d)]
  push_cast; ring

theorem k_cast_dl1 (d l : ℕ) (hl : l < d) : ((d - 1 - l : ℕ) : ℤ) = (d : ℤ) - l - 1 := by
  have h : d - 1 - l = d - (l + 1) := by omega
  rw [h, Nat.cast_sub (by omega : l + 1 ≤ d)]
  push_cast; ring

/-- Key B-side identity. -/
theorem k_bot_keyB {n d r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ d - r) :
    (2 * n + 1) * (n * d + r) + (n - 1) * d + (d - r - 1) + 1 =
      2 * n * ((n + 1) * d + r) := by
  have hl : 0 < d - r := by omega
  have hZ : (((2 * n + 1) * (n * d + r) + (n - 1) * d + (d - r - 1) + 1 : ℕ) : ℤ) =
      ((2 * n * ((n + 1) * d + r) : ℕ) : ℤ) := by
    push_cast
    have hdl : ((d - r - 1 : ℕ) : ℤ) = (d : ℤ) - r - 1 := by
      have h : d - r - 1 = d - (r + 1) := by omega
      rw [h, Nat.cast_sub (by omega : r + 1 ≤ d)]
      push_cast; ring
    rw [k_cast_sub_one n hn, hdl]
    ring
  exact_mod_cast hZ

/-- A `B`-cell form lemma: if `X + A + 1 = Qb` then `kcellB = X` (as `B = Qb - 1 - A`). -/
theorem kcellB_of_sum {k d r t j l X : ℕ}
    (hA : kcellA k d r t j l + 1 ≤ (4 * k - 2) * (2 * k * d + r))
    (hX : X + kcellA k d r t j l + 1 = (4 * k - 2) * (2 * k * d + r)) :
    kcellB k d r t j l = X := by
  have hZ : ((kcellB k d r t j l : ℕ) : ℤ) = ((X : ℕ) : ℤ) := by
    unfold kcellB
    have hsub : (4 * k - 2) * (2 * k * d + r) - 1 - kcellA k d r t j l =
        (4 * k - 2) * (2 * k * d + r) - (kcellA k d r t j l + 1) := by omega
    rw [hsub, Nat.cast_sub hA]
    have hXZ : ((X : ℕ) : ℤ) + (kcellA k d r t j l : ℤ) + 1 =
        (((4 * k - 2) * (2 * k * d + r) : ℕ) : ℤ) := by exact_mod_cast hX
    push_cast at hXZ ⊢
    omega
  exact_mod_cast hZ

/-- Casts of `2n - j - 1` and `2n - j`. -/
theorem k_cast_2nj1 (n j : ℕ) (hj : j < n) : ((2 * n - j - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - j - 1 := by
  have h : 2 * n - j - 1 = 2 * n - (j + 1) := by omega
  rw [h, Nat.cast_sub (by omega : j + 1 ≤ 2 * n)]
  push_cast; ring

theorem k_cast_2nj (n j : ℕ) (hj : j < n) : ((2 * n - j : ℕ) : ℤ) = 2 * (n : ℤ) - j := by
  rw [Nat.cast_sub (by omega : j ≤ 2 * n)]
  push_cast; ring

/-- Bottom-B sum identity: `X0 + A + 1 = Qb`. -/
theorem k_bot_Bsum_nat {n j d r l : ℕ} (hj : j < n) (hr : r < d) (hl : l < d - r) :
    (n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l) +
      (n * (n * d + r) + (j * d + l)) + 1 = 2 * n * ((n + 1) * d + r) := by
  have hZ : (((n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l) +
      (n * (n * d + r) + (j * d + l)) + 1 : ℕ) : ℤ) = ((2 * n * ((n + 1) * d + r) : ℕ) : ℤ) := by
    push_cast
    rw [k_cast_nj1 n j hj, k_cast_drl d r l hl]
    have key := k_bot_keyB (n := n) (d := d) (r := r) (by omega) (by omega)
    have keyZ : (((2 * n + 1) * (n * d + r) + (n - 1) * d + (d - r - 1) + 1 : ℕ) : ℤ) =
        ((2 * n * ((n + 1) * d + r) : ℕ) : ℤ) := by exact_mod_cast key
    push_cast at keyZ
    ring
  exact_mod_cast hZ

/-- `J + 2 ≤ Qb` for `k ≥ 1`, `d > 0`. -/
theorem k_bot_J_le_Qb {k d r : ℕ} (hk : 1 ≤ k) (hd : 0 < d) :
    2 * k * ((2 * k - 1) * d + r) + 2 ≤ (4 * k - 2) * (2 * k * d + r) := by
  have hkd : 2 ≤ 2 * k * d := by
    have h1 : 2 ≤ 2 * k := by omega
    have h2 : 1 ≤ d := by omega
    calc 2 = 2 * 1 := by ring
      _ ≤ (2 * k) * d := Nat.mul_le_mul h1 h2
  have hle : 2 * k ≤ 4 * k - 2 := by omega
  generalize ha : (2 * k - 1) * d + r = a at *
  generalize hb : 2 * k * d + r = b at *
  have hbd : b = a + d := by rw [← hb, ← ha]; exact k_b_def k d r hk
  have h1 : 2 * k * b ≤ (4 * k - 2) * b := Nat.mul_le_mul_right b hle
  have h2 : 2 * k * b = 2 * k * a + 2 * k * d := by rw [hbd, Nat.mul_add]
  omega

/-- `kcellB(n2,j,l) = J + (n2-j-1) d + (m-1-l)`: the bottom-B coordinate identity. -/
theorem kcellB_bot_eq {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kcellB k d r (2 * k - 1) j l =
      2 * k * ((2 * k - 1) * d + r) + ((2 * k - 1) - j - 1) * d + (d - r - 1 - l) := by
  set n := 2 * k - 1 with hn
  have hj' : j < n := by omega
  have hk2 : 2 * k = n + 1 := by omega
  have h4 : 4 * k - 2 = 2 * n := by omega
  have hA : kcellA k d r (2 * k - 1) j l = n * (n * d + r) + (j * d + l) := by
    rw [kcellA_bot_eq, ← hn]
  have hAlt : kcellA k d r (2 * k - 1) j l < (4 * k - 2) * (2 * k * d + r) - 1 := by
    have h := kcellA_bot_lt_J hk hd hr hj hl
    have h2 := k_bot_J_le_Qb (k := k) (d := d) (r := r) hk hd
    have h3 : kcellA k d r (2 * k - 1) j l < 2 * k * ((2 * k - 1) * d + r) := h
    omega
  have hle : kcellA k d r (2 * k - 1) j l + 1 ≤ (4 * k - 2) * (2 * k * d + r) := by omega
  apply kcellB_of_sum (X := 2 * k * ((2 * k - 1) * d + r) + (n - j - 1) * d + (d - r - 1 - l)) hle
  have hnat : (n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l) +
      (n * (n * d + r) + (j * d + l)) + 1 = 2 * n * ((n + 1) * d + r) :=
    k_bot_Bsum_nat hj' hr hl
  have hJ : 2 * k * ((2 * k - 1) * d + r) = (n + 1) * (n * d + r) := by rw [← hn, hk2]
  have hQb : (4 * k - 2) * (2 * k * d + r) = 2 * n * ((n + 1) * d + r) := by rw [h4, hk2]
  rw [hQb, ← hnat, ← hJ, hA]

/-- `J + (n2-j-1) d + (m-1-l) + a = J + (2n2-j-1) d + (d-1-l)`. -/
theorem k_bot_add_a_nat {n j d r l : ℕ} (hj : j < n) (hr : r < d) (hl : l < d - r) :
    ((n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l)) + (n * d + r) =
      (n + 1) * (n * d + r) + (2 * n - j - 1) * d + (d - 1 - l) := by
  have hZ : ((((n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l)) + (n * d + r) : ℕ) : ℤ) =
      (((n + 1) * (n * d + r) + (2 * n - j - 1) * d + (d - 1 - l) : ℕ) : ℤ) := by
    push_cast
    rw [k_cast_nj1 n j hj, k_cast_drl d r l hl, k_cast_dl1 d l (by omega), k_cast_2nj1 n j hj]
    ring
  exact_mod_cast hZ

/-- `J + (n2-j-1) d + (m-1-l) + b = J + (2n2-j) d + (d-1-l)`. -/
theorem k_bot_add_b_nat {n j d r l : ℕ} (hj : j < n) (hr : r < d) (hl : l < d - r) :
    ((n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l)) + ((n + 1) * d + r) =
      (n + 1) * (n * d + r) + (2 * n - j) * d + (d - 1 - l) := by
  have hZ : ((((n + 1) * (n * d + r) + (n - j - 1) * d + (d - r - 1 - l)) + ((n + 1) * d + r) : ℕ) : ℤ) =
      (((n + 1) * (n * d + r) + (2 * n - j) * d + (d - 1 - l) : ℕ) : ℤ) := by
    push_cast
    rw [k_cast_nj1 n j hj, k_cast_drl d r l hl, k_cast_dl1 d l (by omega), k_cast_2nj n j hj]
    ring
  exact_mod_cast hZ

/-- `B(n2,j,l) + a = J + (2n2-j-1) d + (d-1-l)`. -/
theorem kcellB_bot_add_a {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kcellB k d r (2 * k - 1) j l + ((2 * k - 1) * d + r) =
      2 * k * ((2 * k - 1) * d + r) + (2 * (2 * k - 1) - j - 1) * d + (d - 1 - l) := by
  set n := 2 * k - 1 with hn
  have hj' : j < n := by omega
  have hB := kcellB_bot_eq hk hd hr hj hl
  have hk2 : 2 * k = n + 1 := by omega
  have hstep := k_bot_add_a_nat (n := n) (j := j) (d := d) (r := r) (l := l) hj' hr hl
  have h2k : (2 * k - 1 - j - 1) = (n - j - 1) := by rw [← hn]
  have h2k' : (2 * (2 * k - 1) - j - 1) = (2 * n - j - 1) := by rw [← hn]
  have hJ : 2 * k * ((2 * k - 1) * d + r) = (n + 1) * (n * d + r) := by rw [← hn, hk2]
  have ha : (2 * k - 1) * d + r = n * d + r := by rw [← hn]
  rw [hB, h2k, h2k', hJ, ha]
  exact hstep

/-- `B(n2,j,l) + b = J + (2n2-j) d + (d-1-l)`. -/
theorem kcellB_bot_add_b {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kcellB k d r (2 * k - 1) j l + (2 * k * d + r) =
      2 * k * ((2 * k - 1) * d + r) + (2 * (2 * k - 1) - j) * d + (d - 1 - l) := by
  set n := 2 * k - 1 with hn
  have hj' : j < n := by omega
  have hB := kcellB_bot_eq hk hd hr hj hl
  have hk2 : 2 * k = n + 1 := by omega
  have hstep := k_bot_add_b_nat (n := n) (j := j) (d := d) (r := r) (l := l) hj' hr hl
  have h2k : (2 * k - 1 - j - 1) = (n - j - 1) := by rw [← hn]
  have h2k' : (2 * (2 * k - 1) - j) = (2 * n - j) := by rw [← hn]
  have hJ : 2 * k * ((2 * k - 1) * d + r) = (n + 1) * (n * d + r) := by rw [← hn, hk2]
  have hb : 2 * k * d + r = (n + 1) * d + r := by rw [hk2]
  rw [hB, h2k, h2k', hJ, hb]
  exact hstep

/-- For a bottom B cell `w = B(n2,j,l)`: `kxE w = 0`. -/
theorem kP1_B_x {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kxE k d r (kcellB k d r (2 * k - 1) j l) = 0 := by
  have hq : ((2 * k - 1) - j - 1) < 4 * k - 1 := by omega
  have hi : d - r - 1 - l < d := by omega
  have h := kxE_D_form (k := k) (d := d) (r := r) hk hd hr hmr
    (q := (2 * k - 1) - j - 1) (i := d - r - 1 - l) hq hi
  rw [kcellB_bot_eq hk hd hr hj hl, h]
  rw [if_neg (by omega : ¬ ((2 * k - 1) - j - 1 + 1 ≤ 2 * k - 1 ∧ d - r ≤ d - r - 1 - l))]

/-- For a bottom B cell `w = B(n2,j,l)`: `kyE w = 1`. -/
theorem kP1_B_y {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellB k d r (2 * k - 1) j l) = 1 := by
  have hq : ((2 * k - 1) - j - 1) < 4 * k - 1 := by omega
  have hi : d - r - 1 - l < d := by omega
  have h := kyE_D_form (k := k) (d := d) (r := r) hk hd hr hmr
    (q := (2 * k - 1) - j - 1) (i := d - r - 1 - l) hq hi
  rw [kcellB_bot_eq hk hd hr hj hl, h]
  rw [if_pos (by omega : (2 * k - 1) - j - 1 + 1 ≤ 2 * k - 1),
    if_pos (by omega : d - r - 1 - l < d - r)]

/-- For a bottom B cell `w = B(n2,j,l)`: `kxE (w + b) = 0`. -/
theorem kP1_B_xb {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kxE k d r (kcellB k d r (2 * k - 1) j l + (2 * k * d + r)) = 0 := by
  have hq : (2 * (2 * k - 1) - j) < 4 * k - 1 := by omega
  have hi : d - 1 - l < d := by omega
  have h := kxE_D_form (k := k) (d := d) (r := r) hk hd hr hmr
    (q := 2 * (2 * k - 1) - j) (i := d - 1 - l) hq hi
  rw [kcellB_bot_add_b hk hd hr hj hl, h]
  rw [if_neg (by omega : ¬ (2 * (2 * k - 1) - j + 1 ≤ 2 * k - 1 ∧ d - r ≤ d - 1 - l))]

/-- For a bottom B cell `w = B(n2,j,l)`: `kyE (w + a) = 1`. -/
theorem kP1_B_ya {k d r j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hj : j < 2 * k - 1) (hl : l < d - r) :
    kyE k d r (kcellB k d r (2 * k - 1) j l + ((2 * k - 1) * d + r)) = 1 := by
  have hq : (2 * (2 * k - 1) - j - 1) < 4 * k - 1 := by omega
  have hi : d - 1 - l < d := by omega
  have h := kyE_D_form (k := k) (d := d) (r := r) hk hd hr hmr
    (q := 2 * (2 * k - 1) - j - 1) (i := d - 1 - l) hq hi
  rw [kcellB_bot_add_a hk hd hr hj hl, h]
  rw [if_neg (by omega : ¬ (2 * (2 * k - 1) - j - 1 + 1 ≤ 2 * k - 1))]

/-! ## Sign convention `eps`, A-cell E-pattern -/

/-- `eps(t) = +1` for odd `t`, `-1` for even `t`. -/
def keps (t : ℕ) : ℤ := if t % 2 = 0 then -1 else 1

theorem keps_odd {t : ℕ} (h : t % 2 = 1) : keps t = 1 := by
  unfold keps; rw [if_neg (by omega)]

theorem keps_even {t : ℕ} (h : t % 2 = 0) : keps t = -1 := by
  unfold keps; rw [if_pos h]

theorem keps_succ_odd {t : ℕ} (h : t % 2 = 1) : keps (t + 1) = - keps t := by
  rw [keps_odd h]
  have : (t + 1) % 2 = 0 := by omega
  rw [keps_even this]

theorem keps_succ_even {t : ℕ} (h : t % 2 = 0) : keps (t + 1) = - keps t := by
  rw [keps_even h]
  have : (t + 1) % 2 = 1 := by omega
  rw [keps_odd this]; norm_num

/-- `A(t,j,l) = t a + (j d + l)`. -/
theorem kcellA_eq (k d r t j l : ℕ) :
    kcellA k d r t j l = t * ((2 * k - 1) * d + r) + (j * d + l) := by
  unfold kcellA; ring

/-- `j d + l < a` for cell parameters. -/
theorem kcell_u_lt_a {k d r t j l : ℕ} (hd : 0 < d) (hr : r < d)
    (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    j * d + l < (2 * k - 1) * d + r := by
  have h1 : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : t * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d ht2
  have h3 : l < d := by omega
  omega

/-- `kxE` at an `A` cell: `1` iff `t` even. -/
theorem kcellA_E_x {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kxE k d r (kcellA k d r t j l) = if t % 2 = 0 then 1 else 0 := by
  have hu : j * d + l < (2 * k - 1) * d + r := kcell_u_lt_a hd hr ht2 hj hl
  have hq : t < 2 * k := by omega
  have h := kxE_L_blk (k := k) (d := d) (r := r) (q := t) (u := j * d + l) hq hu
  have h2 : kcellA k d r t j l = t * ((2 * k - 1) * d + r) + (j * d + l) := kcellA_eq k d r t j l
  rw [h2, h]

/-- Quotient bound helper: if `b = a + d`, `1 ≤ t`, `(t-1)d ≤ a`, `u < a`, `u < t d`,
then `(t-1) b ≤ t a + u < t b`. -/
theorem k_div_bounds {a d t u b : ℕ} (hb : b = a + d) (ht : 1 ≤ t)
    (hle : (t - 1) * d ≤ a) (hu : u < a) (hud : u < t * d) :
    (t - 1) * b ≤ t * a + u ∧ t * a + u < t * b := by
  have h1 : (t - 1) * b = (t - 1) * a + (t - 1) * d := by rw [hb, Nat.mul_add]
  have h2 : t * a = (t - 1) * a + a := by
    nth_rewrite 1 [show t = (t - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have h3 : t * b = t * a + t * d := by rw [hb, Nat.mul_add]
  constructor <;> omega

/-- `A(t,j,l) / b = t - 1` for `1 ≤ t ≤ 2k-1`. -/
theorem kcellA_div_b {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kcellA k d r t j l / (2 * k * d + r) = t - 1 := by
  have hb0 : 0 < 2 * k * d + r := k_cell_b_pos hk hd
  have hbd : 2 * k * d + r = ((2 * k - 1) * d + r) + d := k_b_def k d r hk
  have hu : j * d + l < (2 * k - 1) * d + r := kcell_u_lt_a hd hr ht2 hj hl
  have hdl : l < d := by omega
  have hjd : j * d + d ≤ t * d := by
    have h1 : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  have hud : j * d + l < t * d := by omega
  have hle : (t - 1) * d ≤ (2 * k - 1) * d + r := by
    have h1 : (t - 1) * d ≤ (2 * k - 2) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (2 * k - 2) * d + d = (2 * k - 1) * d := by
      have h3 : ((2 * k - 2) + 1) * d = (2 * k - 1) * d := by
        congr 1; omega
      rw [← h3, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨hlo, hhi⟩ := k_div_bounds (a := (2 * k - 1) * d + r) (d := d) (t := t)
    (u := j * d + l) (b := 2 * k * d + r) hbd ht hle hu hud
  have hA : kcellA k d r t j l = t * ((2 * k - 1) * d + r) + (j * d + l) := kcellA_eq k d r t j l
  have ht1 : t - 1 + 1 = t := by omega
  rw [hA]
  have hhi' : t * ((2 * k - 1) * d + r) + (j * d + l) < (t - 1 + 1) * (2 * k * d + r) := by
    rw [ht1]; exact hhi
  exact Nat.div_eq_of_lt_le hlo hhi' 

/-- `kyE` at an `A` cell: `1` iff `t` odd. -/
theorem kcellA_E_y {k d r t j l : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (ht : 1 ≤ t) (ht2 : t ≤ 2 * k - 1) (hj : j < t) (hl : l < d - r) :
    kyE k d r (kcellA k d r t j l) = if t % 2 = 1 then 1 else 0 := by
  have hltJ : kcellA k d r t j l < 2 * k * ((2 * k - 1) * d + r) := by
    have hdl : l < d := by omega
    have hjd : j * d + d ≤ t * d := by
      have h1 : (j + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hud : j * d + l < t * d := by omega
    have hJ : 2 * k * ((2 * k - 1) * d + r) =
        (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) :=
      n_mul_pred_add (n := 2 * k) (m := (2 * k - 1) * d + r) (by omega)
    have hA : kcellA k d r t j l = t * ((2 * k - 1) * d + r) + (j * d + l) := kcellA_eq k d r t j l
    have hta : t * ((2 * k - 1) * d + r) ≤ (2 * k - 1) * ((2 * k - 1) * d + r) :=
      Nat.mul_le_mul_right _ ht2
    rw [hA, hJ]
    have h3 : t * ((2 * k - 1) * d + r) + (j * d + l) <
        t * ((2 * k - 1) * d + r) + t * d := Nat.add_lt_add_left hud _
    have htd5 : t * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right d ht2
    have h4 : t * ((2 * k - 1) * d + r) + t * d ≤
        (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by omega
    omega
  rw [kyE_of_lt_J hltJ, kcellA_div_b hk hd hr ht ht2 hj hl]
  by_cases h : t % 2 = 1
  · have h2 : (t - 1) % 2 = 0 := by omega
    rw [if_pos h2, if_pos h]
  · have h2 : ¬ ((t - 1) % 2 = 0) := by omega
    rw [if_neg h2, if_neg h]

/-- `A(t,j,l) + a = A(t+1,j,l)`. -/
theorem kcellA_add_a (k d r t j l : ℕ) :
    kcellA k d r t j l + ((2 * k - 1) * d + r) = kcellA k d r (t + 1) j l := by
  unfold kcellA; ring

/-- `A(t,j,l) + b = A(t+1,j,l) + d`. -/
theorem kcellA_add_b {k d r t j l : ℕ} (hk : 1 ≤ k) :
    kcellA k d r t j l + (2 * k * d + r) = kcellA k d r (t + 1) j l + d := by
  unfold kcellA
  have hbd := k_b_def k d r hk
  have h1 : (t + 1) * ((2 * k - 1) * d + r) = t * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  omega

/-! ## G7: position identities and bottom conflict -/

/-- Cast `(2k-1 : ℕ) ↦ 2k-1` in `ℤ`. -/
theorem k_cast_n2a {k : ℕ} (hk : 1 ≤ k) : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring

theorem k_cast_4k2 {k : ℕ} (hk : 1 ≤ k) : ((4 * k - 2 : ℕ) : ℤ) = 4 * (k : ℤ) - 2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast; ring

/-- General position identity: for bottom cells `vA = A(n2,j0,l0)` and
`vB = B(n2,j1,l1)` with `l0 + l1 = m - 1`,
`vA + a + (n2 - 1 - (j0 + j1)) d = vB`. -/
theorem kG7_pos_gen {k d r j0 l0 j1 l1 : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj0 : j0 < 2 * k - 1) (hl0 : l0 < d - r) (hj1 : j1 < 2 * k - 1) (hl1 : l1 < d - r)
    (hL : l0 + l1 = d - r - 1) (hJ : j0 + j1 ≤ 2 * k - 2) :
    kcellA k d r (2 * k - 1) j0 l0 + ((2 * k - 1) * d + r) +
        (2 * k - 2 - (j0 + j1)) * d = kcellB k d r (2 * k - 1) j1 l1 := by
  have hk1 : 1 ≤ k := by omega
  have hA := kcellA_bot_eq k d r j0 l0
  have hB := kcellB_bot_eq hk1 hd hr hj1 hl1
  have hAlt : kcellA k d r (2 * k - 1) j1 l1 + 1 ≤ (4 * k - 2) * (2 * k * d + r) := by
    have hlo := kcellA_lt_Qb (k := k) (d := d) (r := r) hk1 hd hr (by omega) (by omega) hj1 hl1
    have hQ : kQb k d r = (4 * k - 2) * (2 * k * d + r) := rfl
    rw [hQ] at hlo
    omega
  -- cast lemmas
  have hnj : ((2 * k - 2 - (j0 + j1) : ℕ) : ℤ) = 2 * (k : ℤ) - 2 - (j0 : ℤ) - (j1 : ℤ) := by
    have h : 2 * k - 2 - (j0 + j1) = 2 * k - (j0 + j1 + 2) := by omega
    rw [h, Nat.cast_sub (by omega : j0 + j1 + 2 ≤ 2 * k)]
    push_cast; ring
  have hl1c : (l1 : ℤ) = (d : ℤ) - (r : ℤ) - 1 - (l0 : ℤ) := by
    have h : l1 = d - r - 1 - l0 := by omega
    rw [h, k_cast_drl d r l0 hl0]
    ring
  have hsumZ : (((kcellA k d r (2 * k - 1) j0 l0 + ((2 * k - 1) * d + r) +
      (2 * k - 2 - (j0 + j1)) * d) + kcellA k d r (2 * k - 1) j1 l1 + 1 : ℕ) : ℤ) =
      (((4 * k - 2) * (2 * k * d + r) : ℕ) : ℤ) := by
    rw [hA, kcellA_bot_eq k d r j1 l1]
    push_cast
    rw [k_cast_n2a hk1, k_cast_4k2 hk1, hnj]
    -- remaining nat casts: none? `(d - r - 1 - l0)` is in l1 already
    rw [hl1c]
    ring
  have hsum : kcellA k d r (2 * k - 1) j0 l0 + ((2 * k - 1) * d + r) +
      (2 * k - 2 - (j0 + j1)) * d + kcellA k d r (2 * k - 1) j1 l1 + 1 =
      (4 * k - 2) * (2 * k * d + r) := by exact_mod_cast hsumZ
  exact (kcellB_of_sum (k := k) (d := d) (r := r) (t := 2 * k - 1) (j := j1) (l := l1)
    (X := kcellA k d r (2 * k - 1) j0 l0 + ((2 * k - 1) * d + r) +
      (2 * k - 2 - (j0 + j1)) * d) hAlt hsum).symm

/-- G7 case `j0 + j1 = n2 - 1`: `vB = vA + a`. -/
theorem kG7_pos_a {k d r j0 l0 j1 l1 : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj0 : j0 < 2 * k - 1) (hl0 : l0 < d - r) (hj1 : j1 < 2 * k - 1) (hl1 : l1 < d - r)
    (hL : l0 + l1 = d - r - 1) (hJ : j0 + j1 = 2 * k - 2) :
    kcellB k d r (2 * k - 1) j1 l1 =
      kcellA k d r (2 * k - 1) j0 l0 + ((2 * k - 1) * d + r) := by
  have h := kG7_pos_gen (k := k) (d := d) (r := r) hk hd hr hj0 hl0 hj1 hl1 hL (by omega)
  have h0 : 2 * k - 2 - (j0 + j1) = 0 := by omega
  rw [h0, Nat.zero_mul, Nat.add_zero] at h
  exact h.symm

/-- G7 case `j0 + j1 = n2 - 2`: `vB = vA + b`. -/
theorem kG7_pos_b {k d r j0 l0 j1 l1 : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d)
    (hj0 : j0 < 2 * k - 1) (hl0 : l0 < d - r) (hj1 : j1 < 2 * k - 1) (hl1 : l1 < d - r)
    (hL : l0 + l1 = d - r - 1) (hJ : j0 + j1 = 2 * k - 3) :
    kcellB k d r (2 * k - 1) j1 l1 =
      kcellA k d r (2 * k - 1) j0 l0 + (2 * k * d + r) := by
  have h := kG7_pos_gen (k := k) (d := d) (r := r) hk hd hr hj0 hl0 hj1 hl1 hL (by omega)
  have h1 : 2 * k - 2 - (j0 + j1) = 1 := by omega
  rw [h1, Nat.one_mul] at h
  have hbd := k_b_def k d r (by omega : 1 ≤ k)
  omega

/-- G7 bottom conflict rule: no 2-factor has `kk = 1` at two conflicting bottom cells. -/
theorem kG7 {k d r j0 l0 j1 l1 : ℕ}
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hk : 2 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk)
    (hj0 : j0 < 2 * k - 1) (hl0 : l0 < d - r) (hj1 : j1 < 2 * k - 1) (hl1 : l1 < d - r)
    (hL : l0 + l1 = d - r - 1)
    (hJ : j0 + j1 = 2 * k - 2 ∨ j0 + j1 = 2 * k - 3)
    (h0 : kk (kcellA k d r (2 * k - 1) j0 l0) = 1)
    (h1 : kk (kcellB k d r (2 * k - 1) j1 l1) = 1) :
    False := by
  have hk1 : 1 ≤ k := by omega
  have hltB : kcellB k d r (2 * k - 1) j1 l1 < 4 * k * (2 * k * d + r) - d :=
    kcellB_lt_n (k := k) (d := d) (r := r) (t := 2 * k - 1) (j := j1) (l := l1)
      hk1 hd hr (by omega)
  obtain ⟨hx, hy⟩ := hbits _ hltB
  rcases hJ with hJ | hJ
  · have hpos := kG7_pos_a (k := k) (d := d) (r := r) hk hd hr hj0 hl0 hj1 hl1 hL hJ
    have hlag : lagZK kk ((2 * k - 1) * d + r) (kcellB k d r (2 * k - 1) j1 l1) =
        kk (kcellA k d r (2 * k - 1) j0 l0) := by
      have ha_le : (2 * k - 1) * d + r ≤ kcellB k d r (2 * k - 1) j1 l1 := by omega
      simp only [lagZK, if_pos ha_le]
      have hsub : kcellB k d r (2 * k - 1) j1 l1 - ((2 * k - 1) * d + r) =
          kcellA k d r (2 * k - 1) j0 l0 := by omega
      rw [hsub]
    rw [hlag, h0, kP1_B_y hk1 hd hr hmr hj1 hl1, h1] at hy
    have := indB_le_one (E := F) (2 * k * d + r) (kcellB k d r (2 * k - 1) j1 l1)
    omega
  · have hpos := kG7_pos_b (k := k) (d := d) (r := r) hk hd hr hj0 hl0 hj1 hl1 hL hJ
    have hlag : lagZK kk (2 * k * d + r) (kcellB k d r (2 * k - 1) j1 l1) =
        kk (kcellA k d r (2 * k - 1) j0 l0) := by
      have hb_le : 2 * k * d + r ≤ kcellB k d r (2 * k - 1) j1 l1 := by omega
      simp only [lagZK, if_pos hb_le]
      have hsub : kcellB k d r (2 * k - 1) j1 l1 - (2 * k * d + r) =
          kcellA k d r (2 * k - 1) j0 l0 := by omega
      rw [hsub]
    rw [hlag, h0, kP1_B_x hk1 hd hr hmr hj1 hl1, h1] at hx
    have := indA_le_one (E := F) ((2 * k - 1) * d + r) (kcellB k d r (2 * k - 1) j1 l1)
    omega

/-! ## G6 from the bit equations + the cell sign rule (A side) -/

/-- G6 on the A side, conditional on the cell sign rule (G5 at A cells):
if `kk (A(t,j,l)) = eps(t)` for `1 ≤ t < n2`, then both children
`A(t+1,j,l)` and `A(t+1,j+1,l)` carry `eps(t+1)`. -/
theorem kG6_A {k d r t j l : ℕ}
    {F : Finset (Sym2 (Fin (4 * k * (2 * k * d + r) - d)))} {kk : ℕ → ℤ}
    (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hbits : IsKBits k d r F kk)
    (hG5 : ∀ t' j' l', 1 ≤ t' → t' ≤ 2 * k - 1 → j' < t' → l' < d - r →
      kk (kcellA k d r t' j' l') = 0 ∨ kk (kcellA k d r t' j' l') = keps t')
    (ht : 1 ≤ t) (ht2 : t < 2 * k - 1) (hj : j < t) (hl : l < d - r)
    (h0 : kk (kcellA k d r t j l) = keps t) :
    kk (kcellA k d r (t + 1) j l) = keps (t + 1) ∧
      kk (kcellA k d r (t + 1) (j + 1) l) = keps (t + 1) := by
  set v := kcellA k d r t j l with hv
  set w1 := kcellA k d r (t + 1) j l with hw1
  have hw1_lt : w1 < 4 * k * (2 * k * d + r) - d :=
    kcellA_lt_n (k := k) (d := d) (r := r) (t := t + 1) (j := j) (l := l)
      hk hd hr (by omega) (by omega) (by omega) hl
  have hadd := kcellA_add_a k d r t j l
  rw [← hv, ← hw1] at hadd
  have hv_le_w1 : (2 * k - 1) * d + r ≤ w1 := by omega
  have hsub1 : w1 - ((2 * k - 1) * d + r) = v := by omega
  have hlag1 : lagZK kk ((2 * k - 1) * d + r) w1 = kk v := by
    simp only [lagZK, if_pos hv_le_w1, hsub1]
  obtain ⟨-, hy1⟩ := hbits w1 hw1_lt
  have hyE1 := kcellA_E_y (k := k) (d := d) (r := r) (hk := hk) (hd := hd) (hr := hr)
    (t := t + 1) (j := j) (l := l) (by omega) (by omega) (by omega) hl
  rw [hyE1, hlag1, h0] at hy1
  have hG1 := hG5 (t + 1) j l (by omega) (by omega) (by omega) hl
  rw [← hw1] at hG1
  have hk1eq : keps (t + 1) = if (t + 1) % 2 = 0 then -1 else 1 := rfl
  have hleB := indB_le_one (E := F) (2 * k * d + r) w1
  constructor
  · by_cases hp : t % 2 = 1
    · have h2 : (t + 1) % 2 = 0 := by omega
      rw [if_neg (by omega : ¬ (t + 1) % 2 = 1)] at hy1
      rw [keps_odd hp] at hy1
      rw [hk1eq, if_pos h2]
      have hkt : keps (t + 1) = -1 := by rw [hk1eq, if_pos h2]
      rcases hG1 with hz | hz
      · omega
      · rw [hkt] at hz; omega
    · have h1 : t % 2 = 0 := by omega
      have h2 : (t + 1) % 2 = 1 := by omega
      rw [if_pos h2] at hy1
      rw [keps_even h1] at hy1
      rw [hk1eq, if_neg (by omega : ¬ (t + 1) % 2 = 0)]
      have hkt : keps (t + 1) = 1 := by rw [hk1eq, if_neg (by omega : ¬ (t + 1) % 2 = 0)]
      rcases hG1 with hz | hz
      · omega
      · rw [hkt] at hz; omega
  · set w2 := kcellA k d r (t + 1) (j + 1) l with hw2
    have hw2_lt : w2 < 4 * k * (2 * k * d + r) - d :=
      kcellA_lt_n (k := k) (d := d) (r := r) (t := t + 1) (j := j + 1) (l := l)
        hk hd hr (by omega) (by omega) (by omega) hl
    have hvb : v + (2 * k * d + r) = w2 := by
      have hab := kcellA_add_b (k := k) (d := d) (r := r) (t := t) (j := j) (l := l) hk
      have hw2eq : kcellA k d r (t + 1) (j + 1) l = kcellA k d r (t + 1) j l + d := by
        unfold kcellA; ring
      rw [hv, hw2, hab, hw2eq]
    have hvb_ge : 2 * k * d + r ≤ w2 := by omega
    have hsub2 : w2 - (2 * k * d + r) = v := by omega
    have hlag2 : lagZK kk (2 * k * d + r) w2 = kk v := by
      simp only [lagZK, if_pos hvb_ge, hsub2]
    obtain ⟨hx2, -⟩ := hbits w2 hw2_lt
    have hxE2 := kcellA_E_x (k := k) (d := d) (r := r) (hk := hk) (hd := hd) (hr := hr)
      (t := t + 1) (j := j + 1) (l := l) (by omega) (by omega) hl
    rw [hxE2, hlag2, h0] at hx2
    have hG2 := hG5 (t + 1) (j + 1) l (by omega) (by omega) (by omega) hl
    rw [← hw2] at hG2
    have hleA := indA_le_one (E := F) ((2 * k - 1) * d + r) w2
    have hEX : ∀ s : ℕ, (s % 2 = 0 → (if s % 2 = 0 then (1 : ℕ) else 0) = 1) ∧
        (s % 2 = 1 → (if s % 2 = 0 then (1 : ℕ) else 0) = 0) := by
      intro s; constructor
      · intro h; rw [if_pos h]
      · intro h; rw [if_neg (by omega)]
    by_cases hp : t % 2 = 1
    · have h2 : (t + 1) % 2 = 0 := by omega
      rw [(hEX (t + 1)).1 h2] at hx2
      rw [keps_odd hp] at hx2
      rw [hk1eq, if_pos h2]
      have hkt : keps (t + 1) = -1 := by rw [hk1eq, if_pos h2]
      rcases hG2 with hz | hz
      · omega
      · rw [hkt] at hz; omega
    · have h1 : t % 2 = 0 := by omega
      have h2 : (t + 1) % 2 = 1 := by omega
      rw [(hEX (t + 1)).2 h2] at hx2
      rw [keps_even h1] at hx2
      rw [hk1eq, if_neg (by omega : ¬ (t + 1) % 2 = 0)]
      have hkt : keps (t + 1) = 1 := by rw [hk1eq, if_neg (by omega : ¬ (t + 1) % 2 = 0)]
      rcases hG2 with hz | hz
      · omega
      · rw [hkt] at hz; omega

end Leaper
