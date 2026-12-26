import Proofs.GuPoint
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases

/-!
# Ultra log-concavity of gamma polynomials of the full order

If `γ` is ultra log-concave of order `n`, then so is `∑ γ_k x^k (1 + x)^(n - 2 k)`.
-/

namespace GammaULC
open Finset Nat

/-- `u 0, …, u n` is ultra log-concave of order `n`: nonnegative, zero beyond `n`, without
internal zeros, and `u k / n.choose k` is log-concave. -/
structure IsULC (n : ℕ) (u : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  zero : ∀ k, n < k → u k = 0
  niz : ∀ i j k, i ≤ j → j ≤ k → u i ≠ 0 → u k ≠ 0 → u j ≠ 0
  lc : ∀ k, k + 2 ≤ n →
    u k / n.choose k * (u (k + 2) / n.choose (k + 2)) ≤ (u (k + 1) / n.choose (k + 1)) ^ 2

theorem exch_of_lc (V : ℕ → ℝ) (h0 : ∀ k, 0 ≤ V k)
    (hz : ∀ i j k, i ≤ j → j ≤ k → V i ≠ 0 → V k ≠ 0 → V j ≠ 0)
    (hl : ∀ k, V k * V (k + 2) ≤ V (k + 1) ^ 2) : Exch V := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    by_cases h1 : V i = 0
    · rw [h1, zero_mul]; exact mul_nonneg (h0 _) (h0 _)
    by_cases h2 : V (j + 1 + 1) = 0
    · rw [h2, mul_zero]; exact mul_nonneg (h0 _) (h0 _)
    have hj : 0 < V j := lt_of_le_of_ne (h0 j) (Ne.symm (hz i j (j + 1 + 1) hij (by omega) h1 h2))
    refine le_of_mul_le_mul_right ?_ hj
    calc V i * V (j + 1 + 1) * V j = V i * (V j * V (j + 2)) := by ring
      _ ≤ V i * V (j + 1) ^ 2 := mul_le_mul_of_nonneg_left (hl j) (h0 i)
      _ = V i * V (j + 1) * V (j + 1) := by ring
      _ ≤ V (i + 1) * V j * V (j + 1) := mul_le_mul_of_nonneg_right ih (h0 _)
      _ = V (i + 1) * V (j + 1) * V j := by ring

theorem IsULC.exch {n : ℕ} {u : ℕ → ℝ} (h : IsULC n u) :
    Exch fun k => u k / n.choose k := by
  have hc : ∀ k, k ≤ n → (n.choose k : ℝ) ≠ 0 := fun k hk => by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hu : ∀ k, u k / n.choose k ≠ 0 ↔ u k ≠ 0 := by
    intro k
    rcases Nat.lt_or_ge n k with hk | hk
    · simp [h.zero k hk]
    · simp [hc k hk]
  refine exch_of_lc _ (fun k => div_nonneg (h.nonneg k) (by positivity)) ?_ ?_
  · intro i j k hij hjk hi hk
    exact (hu j).2 (h.niz i j k hij hjk ((hu i).1 hi) ((hu k).1 hk))
  · intro k
    rcases Nat.lt_or_ge n (k + 2) with hk | hk
    · simp only [h.zero _ hk, zero_div, mul_zero]; positivity
    · exact h.lc k hk

theorem point_le {A B i j : ℕ} (hAB : A ≤ B) (hij : i ≤ j) (hj : j < A + 3) :
    ((B : ℝ) + 2) / (A + 1) *
      ((j - i + 1) * shift (wt (A + 1) (B + 1)) i * wt (A + 1) (B + 1) j
          / ((A : ℝ) + B + 2 - i - j + 2)
        + (i - j + 1) * shift (wt (A + 1) (B + 1)) j * wt (A + 1) (B + 1) i
          / ((A : ℝ) + B + 2 - i - j + 2))
      ≤ 2 * (wt (A + 1) (B + 1) i * wt (A + 1) (B + 1) j)
        - wt A (B + 2) i * wt (A + 2) B j - wt A (B + 2) j * wt (A + 2) B i := by
  rcases Nat.lt_or_ge j (A + 2) with h | h
  · -- both indices are at most `A + 1`
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hAB
    have hA : (A : ℝ) + 1 = i + p + q := by exact_mod_cast hq
    rw [ratio_shift (by omega) (by omega), ratio_shift (by omega) (by omega),
      ratio_down (k := i) hAB (by omega), ratio_down (k := i + p) hAB (by omega),
      ratio_up (k := i) (by omega) (by omega), ratio_up (k := i + p) (by omega) (by omega)]
    have hr := rational_ineq i p q r (by positivity) (by positivity) (by positivity)
      (by positivity) (by rw [← hA]; positivity)
    have hw : 0 ≤ wt (A + 1) (A + r + 1) i * wt (A + 1) (A + r + 1) (i + p) :=
      mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _)
    have hm := mul_le_mul_of_nonneg_left hr hw
    have hA' : (A : ℝ) = i + p + q - 1 := by linarith
    push_cast
    generalize wt (A + 1) (A + r + 1) i = x at hm ⊢
    generalize wt (A + 1) (A + r + 1) (i + p) = y at hm ⊢
    rw [hA']
    rw [show (i : ℝ) + p + q - 1 + 1 = i + p + q by ring,
      show (i : ℝ) + p + q - 1 + r + 1 = i + p + q + r by ring,
      show (i : ℝ) + p + q - 1 + r + 2 = i + p + q + r + 1 by ring,
      show (i : ℝ) + p + q - 1 + 2 = i + p + q + 1 by ring,
      show (i : ℝ) + p + q - 1 + (i + p + q - 1 + r) + 2 - i - (i + p) + 2
        = p + 2 * q + r + 2 by ring,
      show (i : ℝ) + p - i + 1 = p + 1 by ring, show (i : ℝ) - (i + p) + 1 = 1 - p by ring,
      show (i : ℝ) + p + q - i = p + q by ring, show (i : ℝ) + p + q - (i + p) = q by ring,
      show (i : ℝ) + p + q + r + 1 - i = p + q + r + 1 by ring,
      show (i : ℝ) + p + q + r + 1 - (i + p) = q + r + 1 by ring,
      show (i : ℝ) + p + q + r - i = p + q + r by ring,
      show (i : ℝ) + p + q + r - (i + p) = q + r by ring,
      show (i : ℝ) + p + q + 1 - i = p + q + 1 by ring,
      show (i : ℝ) + p + q + 1 - (i + p) = q + 1 by ring]
    refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq ?_)) <;> ring
  · -- `j = A + 2`
    obtain rfl : j = A + 2 := by omega
    have z1 : wt (A + 1) (B + 1) (A + 2) = 0 := wt_zero_left (by omega)
    have z2 : wt A (B + 2) (A + 2) = 0 := wt_zero_left (by omega)
    have z3 : shift (wt (A + 1) (B + 1)) (A + 2) = 1 := wt_top (by omega)
    rw [z1, z2, z3]
    rcases Nat.lt_or_ge A i with hi | hi
    · rw [wt_zero_left hi]
      rcases Nat.lt_or_ge i (A + 2) with hi2 | hi2
      · obtain rfl : i = A + 1 := by omega
        push_cast
        apply le_of_eq
        ring
      · obtain rfl : i = A + 2 := by omega
        rw [z1]; simp
    · have hd := ratio_down (k := i) hAB (by omega)
      have hiR : (i : ℝ) ≤ A := by exact_mod_cast hi
      have hBR : (A : ℝ) ≤ B := by exact_mod_cast hAB
      have hB : (0 : ℝ) < B + 2 - i := by linarith
      have hw := wt_nonneg (A + 1) (B + 1) i
      have hu : wt (A + 2) B (A + 2) ≤ 1 := by
        rcases Nat.lt_or_ge B (A + 2) with hb | hb
        · rw [wt_zero_right hb]; norm_num
        · rw [wt_top hb]
      have hD : 0 ≤ ((B : ℝ) + 2) * (A + 1 - i) / ((A + 1) * (B + 2 - i)) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hB.le)
      rw [hd]
      have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg hw hD)
      have h2 : ((B : ℝ) + 2) / (A + 1) *
          ((((A + 2 : ℕ) : ℝ) - i + 1) * shift (wt (A + 1) (B + 1)) i * 0
              / ((A : ℝ) + B + 2 - i - ((A + 2 : ℕ) : ℝ) + 2)
            + (i - ((A + 2 : ℕ) : ℝ) + 1) * 1 * wt (A + 1) (B + 1) i
              / ((A : ℝ) + B + 2 - i - ((A + 2 : ℕ) : ℝ) + 2))
          = -(wt (A + 1) (B + 1) i
              * (((B : ℝ) + 2) * (A + 1 - i) / ((A + 1) * (B + 2 - i)))) := by
        push_cast
        rw [show (A : ℝ) + B + 2 - i - (A + 2) + 2 = B + 2 - i by ring]
        have : (A : ℝ) + 1 ≠ 0 := by positivity
        have := hB.ne'
        field_simp
        ring
      rw [h2]
      linarith

theorem point {A B i j : ℕ} (hAB : A ≤ B) (hi : i < A + 3) (hj : j < A + 3) :
    ((B : ℝ) + 2) / (A + 1) *
      ((j - i + 1) * shift (wt (A + 1) (B + 1)) i * wt (A + 1) (B + 1) j
          / ((A : ℝ) + B + 2 - i - j + 2)
        + (i - j + 1) * shift (wt (A + 1) (B + 1)) j * wt (A + 1) (B + 1) i
          / ((A : ℝ) + B + 2 - i - j + 2))
      ≤ 2 * (wt (A + 1) (B + 1) i * wt (A + 1) (B + 1) j)
        - wt A (B + 2) i * wt (A + 2) B j - wt A (B + 2) j * wt (A + 2) B i := by
  rcases le_total i j with h | h
  · exact point_le hAB h hj
  · have := point_le hAB h hi
    rw [show (A : ℝ) + B + 2 - j - i + 2 = A + B + 2 - i - j + 2 by ring] at this
    rw [add_comm (((j : ℝ) - i + 1) * _ * _ / _)]
    linarith

/-- The normalised coefficient at `(a, b)`. -/
noncomputable def nc (V : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ k ∈ range (a + b + 1), wt a b k * V k

theorem nc_symm (V : ℕ → ℝ) (a b : ℕ) : nc V a b = nc V b a := by
  unfold nc
  rw [add_comm a b]
  exact sum_congr rfl fun k _ => by rw [wt_symm]

theorem nc_eq (V : ℕ → ℝ) {a b K : ℕ} (h : a < K) : nc V a b = ∑ k ∈ range K, wt a b k * V k := by
  have aux : ∀ M, a < M → ∑ k ∈ range M, wt a b k * V k = ∑ k ∈ range (a + 1), wt a b k * V k := by
    intro M hM
    symm
    refine sum_subset (range_subset_range.2 hM) fun k _ hk => ?_
    rw [wt_zero_left (by simpa using hk), zero_mul]
  unfold nc
  rw [aux _ (by omega), aux _ h]

theorem nc_step (V : ℕ → ℝ) (h0 : ∀ k, 0 ≤ V k) (hE : Exch V) {A B : ℕ} (hAB : A ≤ B) :
    nc V A (B + 2) * nc V (A + 2) B ≤ nc V (A + 1) (B + 1) ^ 2 := by
  rw [nc_eq V (show A < A + 3 by omega), nc_eq V (show A + 2 < A + 3 by omega),
    nc_eq V (show A + 1 < A + 3 by omega)]
  refine skeleton (wt (A + 1) (B + 1)) (wt A (B + 2)) (wt (A + 2) B) V (A + 3) ((A : ℝ) + B + 2)
    (((B : ℝ) + 2) / (A + 1)) (by positivity) h0 hE (wt_nonneg _ _)
    (fun k hk => wt_zero_left (by omega)) ?_ fun i j hi hj => point hAB hi hj
  intro i j hi hj
  have h1 := (wt_ne hi).1
  have h2 := (wt_ne hj).2
  have e1 : (i : ℝ) ≤ A + 1 := by exact_mod_cast h1
  have e2 : (j : ℝ) ≤ B + 1 := by exact_mod_cast h2
  linarith

theorem nc_lc (V : ℕ → ℝ) (h0 : ∀ k, 0 ≤ V k) (hE : Exch V) (A B : ℕ) :
    nc V A (B + 2) * nc V (A + 2) B ≤ nc V (A + 1) (B + 1) ^ 2 := by
  rcases le_total A B with h | h
  · exact nc_step V h0 hE h
  · have := nc_step V h0 hE h
    rw [nc_symm V A, nc_symm V (A + 2), nc_symm V (A + 1), mul_comm]
    exact this

/-- The symmetric polynomial with gamma coefficients `g` and centre `n / 2`. -/
noncomputable def gammaPoly (n : ℕ) (g : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (n / 2 + 1), Polynomial.C (g k) * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (n - 2 * k))

theorem coeff_gammaPoly (n : ℕ) (g : ℕ → ℝ) (a : ℕ) :
    (gammaPoly n g).coeff a
      = ∑ k ∈ range (n / 2 + 1), g k * (if k ≤ a then ((n - 2 * k).choose (a - k) : ℝ) else 0) := by
  unfold gammaPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs
  · rw [Polynomial.coeff_one_add_X_pow]
  · rfl

theorem choose_wt {a b k : ℕ} (hk : 2 * k ≤ a + b) :
    ((a + b).choose k : ℝ) * (if k ≤ a then ((a + b - 2 * k).choose (a - k) : ℝ) else 0)
      = (a + b).choose a * wt a b k := by
  split_ifs with h
  · rcases Nat.lt_or_ge b k with hb | hb
    · rw [wt_zero_right hb, Nat.choose_eq_zero_of_lt (show a + b - 2 * k < a - k by omega)]; simp
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [wt_add, show k + x + (k + y) - 2 * k = x + y by omega,
        show k + x - k = x by omega]
      rw [Nat.cast_choose ℝ (show k ≤ k + x + (k + y) by omega),
        Nat.cast_choose ℝ (show x ≤ x + y by omega),
        Nat.cast_choose ℝ (show k + x ≤ k + x + (k + y) by omega),
        show k + x + (k + y) - k = k + x + y by omega, show x + y - x = y by omega,
        show k + x + (k + y) - (k + x) = k + y by omega]
      have hx : (x ! : ℝ) ≠ 0 := by positivity
      have hy : (y ! : ℝ) ≠ 0 := by positivity
      have hk0 : (k ! : ℝ) ≠ 0 := by positivity
      have h1 : ((k + x)! : ℝ) ≠ 0 := by positivity
      have h2 : ((k + y)! : ℝ) ≠ 0 := by positivity
      have hn : ((k + x + y)! : ℝ) ≠ 0 := by positivity
      field_simp
  · rw [wt_zero_left (not_le.1 h)]; simp

theorem coeff_nc {a b : ℕ} (g : ℕ → ℝ) (hg : ∀ k, a + b < 2 * k → g k = 0) :
    (gammaPoly (a + b) g).coeff a / (a + b).choose a = nc (fun k => g k / (a + b).choose k) a b := by
  have hc : ((a + b).choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  rw [div_eq_iff hc, coeff_gammaPoly]
  unfold nc
  rw [sum_mul]
  rw [← sum_subset (range_subset_range.2 (show (a + b) / 2 + 1 ≤ a + b + 1 by omega))
    (fun k _ hk => by simp [hg k (by simp at hk; omega)])]
  refine sum_congr rfl fun k hk => ?_
  have hk2 : 2 * k ≤ a + b := by simp at hk; omega
  have hck : ((a + b).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ a + b by omega)).ne'
  have := choose_wt hk2
  calc _ = g k / (a + b).choose k * (((a + b).choose k : ℝ)
        * (if k ≤ a then ((a + b - 2 * k).choose (a - k) : ℝ) else 0)) := by field_simp
    _ = _ := by rw [this]; ring

theorem coeff_ne_iff {n a : ℕ} (g : ℕ → ℝ) (h0 : ∀ k, 0 ≤ g k) :
    (gammaPoly n g).coeff a ≠ 0 ↔ ∃ k, 2 * k ≤ n ∧ k ≤ a ∧ a + k ≤ n ∧ g k ≠ 0 := by
  rw [coeff_gammaPoly, Ne, sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (h0 k) (by split_ifs <;> positivity))]
  push_neg
  constructor
  · rintro ⟨k, hk, h⟩
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have hka : k ≤ a := by by_contra hc; simp [hc] at h2
    rw [if_pos hka] at h2
    have h3 : (n - 2 * k).choose (a - k) ≠ 0 := by exact_mod_cast h2
    have h4 : a - k ≤ n - 2 * k := by
      by_contra hc; exact h3 (Nat.choose_eq_zero_of_lt (not_le.1 hc))
    have h5 : 2 * k ≤ n := by simp at hk; omega
    exact ⟨k, h5, hka, by omega, h1⟩
  · rintro ⟨k, h1, h2, h3, h4⟩
    refine ⟨k, by simp; omega, mul_ne_zero h4 ?_⟩
    rw [if_pos h2]
    exact_mod_cast (Nat.choose_pos (show a - k ≤ n - 2 * k by omega)).ne'

/-- **Theorem A.**  If the gamma coefficients are ultra log-concave of order `n`, then the
polynomial `∑ g k * x ^ k * (1 + x) ^ (n - 2 k)` is ultra log-concave of order `n`. -/
theorem gamma_ulc (n : ℕ) (g : ℕ → ℝ) (hs : ∀ k, n < 2 * k → g k = 0) (hg : IsULC n g) :
    IsULC n fun a => (gammaPoly n g).coeff a where
  nonneg a := by
    rw [coeff_gammaPoly]
    exact sum_nonneg fun k _ => mul_nonneg (hg.nonneg k) (by split_ifs <;> positivity)
  zero a ha := by
    by_contra hc
    obtain ⟨k, _, _, h, _⟩ := (coeff_ne_iff g hg.nonneg).1 hc
    omega
  niz i j k hij hjk hi hk := by
    obtain ⟨s, s1, s2, s3, s4⟩ := (coeff_ne_iff g hg.nonneg).1 hi
    obtain ⟨t, t1, t2, t3, t4⟩ := (coeff_ne_iff g hg.nonneg).1 hk
    refine (coeff_ne_iff g hg.nonneg).2 ?_
    rcases Nat.lt_or_ge n (j + s) with h | h
    · exact ⟨t, t1, by omega, by omega, t4⟩
    · exact ⟨s, s1, by omega, h, s4⟩
  lc a ha := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hE := hg.exch
    have h0 : ∀ k, 0 ≤ (fun k => g k / ((a + 2 + b).choose k : ℝ)) k :=
      fun k => div_nonneg (hg.nonneg k) (by positivity)
    have key := nc_lc _ h0 hE a b
    have e0 : a + 2 + b = a + (b + 2) := by ring
    have e1 : a + 2 + b = a + 1 + (b + 1) := by ring
    have c0 := coeff_nc (a := a) (b := b + 2) g (by rw [← e0]; exact hs)
    have c1 := coeff_nc (a := a + 1) (b := b + 1) g (by rw [← e1]; exact hs)
    have c2 := coeff_nc (a := a + 2) (b := b) g hs
    rw [← e0] at c0
    rw [← e1] at c1
    rw [c0, c1, c2]
    exact key

/-- The gamma coefficients `1, 50, 1000`. -/
def exG : ℕ → ℝ
  | 0 => 1
  | 1 => 50
  | 2 => 1000
  | _ => 0

/-- **The order is optimal.**  `exG` is ultra log-concave of order `5`, but its polynomial with
`n = 4` is not ultra log-concave of order `4`. -/
theorem order_sharp : IsULC 5 exG ∧ ¬ IsULC 4 fun a => (gammaPoly 4 exG).coeff a := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; rcases k with _ | _ | _ | k <;> norm_num [exG]
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show 5 + m + 1 = m + 3 + 3 by ring]; rfl
    · intro i j k hij hjk hi hk
      rcases k with _ | _ | _ | k
      · obtain rfl : j = 0 := by omega
        norm_num [exG]
      · rcases j with _ | _ | j
        · norm_num [exG]
        · norm_num [exG]
        · omega
      · rcases j with _ | _ | _ | j
        · norm_num [exG]
        · norm_num [exG]
        · norm_num [exG]
        · omega
      · exact absurd rfl hk
    · intro k hk
      have : k ≤ 3 := by omega
      interval_cases k <;> norm_num [exG, Nat.choose]
  · intro h
    have := h.lc 0 (by norm_num)
    simp only [coeff_gammaPoly] at this
    norm_num [exG, sum_range_succ, Nat.choose] at this

end GammaULC
