import Proofs.Conj3UK_ArcsG9A

/-!
# Beluhov Conjecture 3 uniqueness, general even `alpha = 2k`: mirror invariance of `E` (Lemma 8.1)

`E` is invariant under `M(v) = n - 1 - v`: the `x`-edge `(v, v+a)` maps to the `x`-edge at
`n-1-a-v` and the `y`-edge `(v, v+b)` to the `y`-edge at `n-1-b-v`.

* `kxE_mirror`: `kxE (n-1-a-v) = kxE v` for `v + a < n`;
* `kyE_mirror`: `kyE (n-1-b-v) = kyE v` for `v + b < n`.
-/

namespace Leaper

theorem kdivmod {q c d : ℕ} (hd : 0 < d) (hc : c < d) : (q * d + c) / d = q ∧ (q * d + c) % d = c := by
  constructor
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem kite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

/-- Block split `i = s d + c`. -/
theorem kblock {i d : ℕ} (hd : 0 < d) : ∃ s c, c < d ∧ i = s * d + c :=
  ⟨i / d, i % d, Nat.mod_lt _ hd, by rw [Nat.mul_comm]; exact (Nat.div_add_mod i d).symm⟩

/-! ## `x` -/

/-- `D`-row symmetry of the `x` test: `i ↦ U0 - 1 - i`, `U0 = (2k-1)d + m`. -/
theorem kxD_sym {k d r i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hi : i < (2 * k - 1) * d + (d - r)) :
    (i / d + 1 ≤ 2 * k - 1 ∧ d - r ≤ i % d) ↔
      (((2 * k - 1) * d + (d - r) - 1 - i) / d + 1 ≤ 2 * k - 1 ∧
        d - r ≤ ((2 * k - 1) * d + (d - r) - 1 - i) % d) := by
  obtain ⟨s, c, hc, rfl⟩ := kblock (i := i) hd
  obtain ⟨h1, h2⟩ := kdivmod (q := s) hd hc
  rw [h1, h2]
  have hs : s ≤ 2 * k - 1 := by
    by_contra h
    have := Nat.mul_le_mul_right d (show 2 * k - 1 + 1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  by_cases hcm : c < d - r
  · have hm : (2 * k - 1 - s) * d + s * d = (2 * k - 1) * d := by
      rw [← Nat.add_mul]; congr 1; omega
    have hrep : (2 * k - 1) * d + (d - r) - 1 - (s * d + c) = (2 * k - 1 - s) * d + (d - r - 1 - c) := by
      omega
    obtain ⟨h3, h4⟩ := kdivmod (q := 2 * k - 1 - s) hd (show d - r - 1 - c < d by omega)
    rw [hrep, h3, h4]
    omega
  · have hs2 : s ≤ 2 * k - 2 := by
      by_contra h
      have hse : s = 2 * k - 1 := by omega
      subst hse
      omega
    have hm : (2 * k - 2 - s) * d + s * d + d = (2 * k - 1) * d := by
      have : ((2 * k - 2 - s) + s + 1) * d = (2 * k - 1) * d := by congr 1; omega
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
      exact this
    have hrep : (2 * k - 1) * d + (d - r) - 1 - (s * d + c) =
        (2 * k - 2 - s) * d + (2 * d - r - 1 - c) := by
      omega
    obtain ⟨h3, h4⟩ := kdivmod (q := 2 * k - 2 - s) hd (show 2 * d - r - 1 - c < d by omega)
    rw [hrep, h3, h4]
    omega

/-- Shared region facts. -/
theorem kreg_facts {k d r : ℕ} (hk : 1 ≤ k) (hr : r < d) (hmr : d < 2 * r) :
    4 * k * (2 * k * d + r) - d =
        2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d + 2 * k * ((2 * k - 1) * d + r) ∧
      (4 * k - 1) * d = ((2 * k - 1) * d + r) + (2 * k * d - r) ∧
      2 * k * d = (2 * k - 1) * d + d ∧
      2 * k * ((2 * k - 1) * d + r) = (2 * k - 1) * ((2 * k - 1) * d + r) + ((2 * k - 1) * d + r) :=
  ⟨k_n_eq hk, k_4k1_d_eq hk hr hmr, n_mul_pred_add (n := 2 * k) (m := d) (by omega),
    n_mul_pred_add (n := 2 * k) (m := (2 * k - 1) * d + r) (by omega)⟩

/-- `x` mirror, low block `v < J - a` (image in the `R` region). -/
theorem kxE_mirror_low {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv : v + ((2 * k - 1) * d + r) < 2 * k * ((2 * k - 1) * d + r)) :
    kxE k d r (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = kxE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  have ha0 : 0 < (2 * k - 1) * d + r := k_cell_a_pos hk hd
  rw [kxE_of_R hk hd (by omega) (by omega), kxE_of_lt_J (by omega)]
  have he : 4 * k * (2 * k * d + r) - d - 1 -
      (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = v + ((2 * k - 1) * d + r) := by
    omega
  rw [he, Nat.add_div_right _ ha0]
  exact kite_iff (by omega)

/-- `x` mirror, top `J`-block `J - a ≤ v < J` (image in the top of `D`): both values `0`. -/
theorem kxE_mirror_top {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) ≤ v + ((2 * k - 1) * d + r))
    (hv2 : v < 2 * k * ((2 * k - 1) * d + r)) :
    kxE k d r (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = kxE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  have hq : v / ((2 * k - 1) * d + r) = 2 * k - 1 :=
    Nat.div_eq_of_lt_le (by omega) (by rw [show 2 * k - 1 + 1 = 2 * k by omega]; omega)
  rw [kxE_of_lt_J hv2, hq, if_neg (by omega)]
  rw [kxE_of_D (by omega) (by omega)]
  have hge : 2 * k - 1 ≤ (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v -
      2 * k * ((2 * k - 1) * d + r)) / d := by
    rw [Nat.le_div_iff_mul_le hd]; omega
  rw [if_neg (by omega)]

/-- `x` mirror inside `D`. -/
theorem kxE_mirror_D {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) ≤ v)
    (hv2 : v + ((2 * k - 1) * d + r) < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d) :
    kxE k d r (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = kxE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  rw [kxE_of_D (by omega) (by omega), kxE_of_D (by omega) (by omega)]
  have he : 4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v -
      2 * k * ((2 * k - 1) * d + r) =
      (2 * k - 1) * d + (d - r) - 1 - (v - 2 * k * ((2 * k - 1) * d + r)) := by omega
  rw [he]
  exact kite_iff (kxD_sym hk hd hr (by omega)).symm

/-- Mirror invariance of `kxE`. -/
theorem kxE_mirror {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv : v + ((2 * k - 1) * d + r) < 4 * k * (2 * k * d + r) - d) :
    kxE k d r (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = kxE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  have hinv : 4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) -
      (4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v) = v := by omega
  by_cases h1 : v + ((2 * k - 1) * d + r) < 2 * k * ((2 * k - 1) * d + r)
  · exact kxE_mirror_low hk hd hr hmr h1
  by_cases h2 : v < 2 * k * ((2 * k - 1) * d + r)
  · exact kxE_mirror_top hk hd hr hmr (by omega) h2
  by_cases h3 : v + ((2 * k - 1) * d + r) < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
  · exact kxE_mirror_D hk hd hr hmr (by omega) h3
  by_cases h4' : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
  · have h := kxE_mirror_top (v := 4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v)
      hk hd hr hmr (by omega) (by omega)
    rw [hinv] at h; exact h.symm
  · have h := kxE_mirror_low (v := 4 * k * (2 * k * d + r) - d - 1 - ((2 * k - 1) * d + r) - v)
      hk hd hr hmr (by omega)
    rw [hinv] at h; exact h.symm

/-! ## `y` -/

/-- `D`-row symmetry of the `y` value: `i ↦ (2k-1)d - r - 1 - i`. -/
theorem kyD_sym {k d r i : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d)
    (hi : i < (2 * k - 1) * d - r) :
    (if ((2 * k - 1) * d - r - 1 - i) / d + 1 ≤ 2 * k - 1 then
        (if ((2 * k - 1) * d - r - 1 - i) % d < d - r then (1 : ℕ) else 0) else 1) =
      (if i / d + 1 ≤ 2 * k - 1 then (if i % d < d - r then 1 else 0) else 1) := by
  obtain ⟨s, c, hc, rfl⟩ := kblock (i := i) hd
  obtain ⟨h1, h2⟩ := kdivmod (q := s) hd hc
  rw [h1, h2]
  have hs : s ≤ 2 * k - 2 := by
    by_contra h
    have := Nat.mul_le_mul_right d (show 2 * k - 1 ≤ s by omega)
    omega
  by_cases hcm : c < d - r
  · have hm : (2 * k - 2 - s) * d + s * d + d = (2 * k - 1) * d := by
      have : ((2 * k - 2 - s) + s + 1) * d = (2 * k - 1) * d := by congr 1; omega
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
      exact this
    have hrep : (2 * k - 1) * d - r - 1 - (s * d + c) = (2 * k - 2 - s) * d + (d - r - 1 - c) := by
      omega
    obtain ⟨h3, h4⟩ := kdivmod (q := 2 * k - 2 - s) hd (show d - r - 1 - c < d by omega)
    rw [hrep, h3, h4]
    split_ifs <;> omega
  · have hs2 : s ≤ 2 * k - 3 := by
      by_contra h
      have hse : s = 2 * k - 2 := by omega
      subst hse
      have hm : (2 * k - 2) * d + d = (2 * k - 1) * d := by
        have : (2 * k - 2 + 1) * d = (2 * k - 1) * d := by congr 1; omega
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [show 2 * 1 - 1 = 1 by rfl, Nat.one_mul] at hi
      omega
    have hm : (2 * k - 3 - s) * d + s * d + 2 * d = (2 * k - 1) * d := by
      have : ((2 * k - 3 - s) + s + 2) * d = (2 * k - 1) * d := by congr 1; omega
      rw [Nat.add_mul, Nat.add_mul] at this
      exact this
    have hrep : (2 * k - 1) * d - r - 1 - (s * d + c) =
        (2 * k - 3 - s) * d + (2 * d - r - 1 - c) := by
      omega
    obtain ⟨h3, h4⟩ := kdivmod (q := 2 * k - 3 - s) hd (show 2 * d - r - 1 - c < d by omega)
    rw [hrep, h3, h4]
    split_ifs <;> omega

/-- `y` region facts. -/
theorem kreg_facts_y {k d r : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1) * (2 * k * d + r) = (2 * k - 1) * ((2 * k - 1) * d + r) + (2 * k - 1) * d ∧
      (2 * k - 1) * (2 * k * d + r) = (2 * k - 2) * (2 * k * d + r) + (2 * k * d + r) ∧
      2 * k * (2 * k * d + r) = 2 * k * ((2 * k - 1) * d + r) + 2 * k * d ∧
      (4 * k - 1) * d = (2 * k - 1) * d + 2 * k * d ∧
      (2 * k - 1) * d = (2 * k - 2) * d + d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [k_b_def k d r hk, Nat.mul_add]
  · rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  · rw [k_b_def k d r hk, Nat.mul_add]
  · rw [show 4 * k - 1 = (2 * k - 1) + 2 * k by omega, Nat.add_mul]
  · rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]

/-- `y` mirror, low block `v + b < J` (image in the `R` region). -/
theorem kyE_mirror_low {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv : v + (2 * k * d + r) < 2 * k * ((2 * k - 1) * d + r)) :
    kyE k d r (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = kyE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  have hb0 : 0 < 2 * k * d + r := k_cell_b_pos hk hd
  rw [kyE_of_R hk hd (by omega) (by omega), kyE_of_lt_J (by omega)]
  have he : 4 * k * (2 * k * d + r) - d - 1 -
      (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = v + (2 * k * d + r) := by
    omega
  rw [he, Nat.add_div_right _ hb0]
  exact kite_iff (by omega)

/-- `y` mirror, top `J`-block `J - b ≤ v < J` (image in the top of `D`). -/
theorem kyE_mirror_top {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) ≤ v + (2 * k * d + r))
    (hv2 : v < 2 * k * ((2 * k - 1) * d + r)) :
    kyE k d r (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = kyE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  obtain ⟨y1, y2, y3, y4, y5⟩ := kreg_facts_y (k := k) (d := d) (r := r) hk
  rw [kyE_of_lt_J hv2, kyE_of_D (by omega) (by omega)]
  by_cases hlo : v < (2 * k - 1) * (2 * k * d + r)
  · have hq : v / (2 * k * d + r) = 2 * k - 2 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega]; exact hlo)
    rw [hq, if_pos (show (2 * k - 2) % 2 = 0 by omega)]
    have hge : 2 * k - 1 ≤ (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
        2 * k * ((2 * k - 1) * d + r)) / d := by
      rw [Nat.le_div_iff_mul_le hd]; omega
    rw [if_neg (show ¬ ((4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
        2 * k * ((2 * k - 1) * d + r)) / d + 1 ≤ 2 * k - 1) by omega)]
  · have hq : v / (2 * k * d + r) = 2 * k - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [show 2 * k - 1 + 1 = 2 * k by omega]; omega)
    rw [hq, if_neg (show ¬ (2 * k - 1) % 2 = 0 by omega)]
    have hrep : 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
        2 * k * ((2 * k - 1) * d + r) =
        (2 * k - 2) * d + (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
          2 * k * ((2 * k - 1) * d + r) - (2 * k - 2) * d) := by omega
    obtain ⟨h5, h6⟩ := kdivmod (q := 2 * k - 2) (d := d)
      (c := 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
        2 * k * ((2 * k - 1) * d + r) - (2 * k - 2) * d) hd (by omega)
    rw [hrep, h5, h6, if_pos (show 2 * k - 2 + 1 ≤ 2 * k - 1 by omega)]
    rw [if_neg (show ¬ (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
        2 * k * ((2 * k - 1) * d + r) - (2 * k - 2) * d) < d - r by omega)]

/-- `y` mirror inside `D`. -/
theorem kyE_mirror_D {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv1 : 2 * k * ((2 * k - 1) * d + r) ≤ v)
    (hv2 : v + (2 * k * d + r) < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d) :
    kyE k d r (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = kyE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  obtain ⟨y1, y2, y3, y4, y5⟩ := kreg_facts_y (k := k) (d := d) (r := r) hk
  rw [kyE_of_D (by omega) (by omega), kyE_of_D (by omega) (by omega)]
  have he : 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v -
      2 * k * ((2 * k - 1) * d + r) =
      (2 * k - 1) * d - r - 1 - (v - 2 * k * ((2 * k - 1) * d + r)) := by omega
  rw [he]
  exact kyD_sym hk hd hr (by omega)

/-- Mirror invariance of `kyE`. -/
theorem kyE_mirror {k d r v : ℕ} (hk : 1 ≤ k) (hd : 0 < d) (hr : r < d) (hmr : d < 2 * r)
    (hv : v + (2 * k * d + r) < 4 * k * (2 * k * d + r) - d) :
    kyE k d r (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = kyE k d r v := by
  obtain ⟨hn, h4, h2k, hJ⟩ := kreg_facts (k := k) (d := d) (r := r) hk hr hmr
  obtain ⟨y1, y2, y3, y4, y5⟩ := kreg_facts_y (k := k) (d := d) (r := r) hk
  have hinv : 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) -
      (4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v) = v := by omega
  by_cases h1 : v + (2 * k * d + r) < 2 * k * ((2 * k - 1) * d + r)
  · exact kyE_mirror_low hk hd hr hmr h1
  by_cases h2 : v < 2 * k * ((2 * k - 1) * d + r)
  · exact kyE_mirror_top hk hd hr hmr (by omega) h2
  by_cases h3 : v + (2 * k * d + r) < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
  · exact kyE_mirror_D hk hd hr hmr (by omega) h3
  by_cases h4' : v < 2 * k * ((2 * k - 1) * d + r) + (4 * k - 1) * d
  · have h := kyE_mirror_top (v := 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v)
      hk hd hr hmr (by omega) (by omega)
    rw [hinv] at h; exact h.symm
  · have h := kyE_mirror_low (v := 4 * k * (2 * k * d + r) - d - 1 - (2 * k * d + r) - v)
      hk hd hr hmr (by omega)
    rw [hinv] at h; exact h.symm

end Leaper
