import Proofs.GuMain
import Proofs.GuFrac
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The first-entry refinement of Lassalle's sequence

`K 0 = ∑ (-1)^i y^i / (i! (i+1)!)`, so `K 0` at `y = z^2` is `J_1(2 z) / z`.  The polynomial `row N` is
the part of degree `2 N` of `K(z) K(w) / K(z + w)` at `w = 1`.  We show that its coefficients are
ultra log-concave of order `2 N`.
-/

namespace GammaULC
open Finset Nat

/-- Coefficients of the normalised Bessel function of index `k + 1`. -/
noncomputable def kap (k i : ℕ) : ℝ := (-1) ^ i * (k + 1)! / (i ! * (k + 1 + i)!)

theorem kap_zero (k : ℕ) : kap k 0 = 1 := by
  unfold kap
  have : ((k + 1)! : ℝ) ≠ 0 := by positivity
  simp [this]

theorem kap_succ (k i : ℕ) : kap k (i + 1) * ((i + 1) * (k + 2 + i)) = - kap k i := by
  unfold kap
  have h1 : (i + 1)! = (i + 1) * i ! := Nat.factorial_succ i
  have h2 : (k + 1 + (i + 1))! = (k + 2 + i) * (k + 1 + i)! := by
    rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by ring, Nat.factorial_succ]
    ring
  rw [h1, h2]
  have a1 : (i ! : ℝ) ≠ 0 := by positivity
  have a2 : ((k + 1 + i)! : ℝ) ≠ 0 := by positivity
  have a3 : (i : ℝ) + 1 ≠ 0 := by positivity
  have a4 : (k : ℝ) + 2 + i ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp

theorem kap_index (k i : ℕ) : kap (k + 1) i * (k + 2 + i) = kap k i * (k + 2) := by
  unfold kap
  have h1 : (k + 1 + 1)! = (k + 2) * (k + 1)! := by rw [Nat.factorial_succ]
  have h2 : (k + 1 + 1 + i)! = (k + 2 + i) * (k + 1 + i)! := by
    rw [show k + 1 + 1 + i = (k + 1 + i) + 1 by ring, Nat.factorial_succ]
  rw [h1, h2]
  have a1 : (i ! : ℝ) ≠ 0 := by positivity
  have a2 : ((k + 1 + i)! : ℝ) ≠ 0 := by positivity
  have a4 : (k : ℝ) + 2 + i ≠ 0 := by positivity
  push_cast
  field_simp

/-- The continued fraction coefficients. -/
noncomputable def dd (k : ℕ) : ℝ := 1 / ((k + 2) * (k + 3))

theorem dd_pos (k : ℕ) : 0 < dd k := by unfold dd; positivity

theorem dd_anti (k : ℕ) : dd (k + 1) ≤ dd k := by
  unfold dd
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem kap_rec (k i : ℕ) : kap (k + 1) (i + 1) = kap k (i + 1) + dd k * kap (k + 2) i := by
  have h1 := kap_index k (i + 1)
  have h2 := kap_succ k i
  have h3 := kap_index k i
  have h4 := kap_index (k + 1) i
  unfold dd
  push_cast at h1 h4
  have a3 : (i : ℝ) + 1 ≠ 0 := by positivity
  have a4 : (k : ℝ) + 2 + i ≠ 0 := by positivity
  have a5 : (k : ℝ) + 3 + i ≠ 0 := by positivity
  have e1 : kap k i = - kap k (i + 1) * ((i + 1) * (k + 2 + i)) := by linarith
  have e3 : kap (k + 1) i = kap k i * (k + 2) / (k + 2 + i) := by rw [eq_div_iff a4]; exact h3
  have e4 : kap (k + 2) i = kap (k + 1) i * (k + 3) / (k + 3 + i) := by
    rw [eq_div_iff a5]; linarith
  have e2 : kap (k + 1) (i + 1) = kap k (i + 1) * (k + 2) / (k + 3 + i) := by
    rw [eq_div_iff a5]; linarith
  rw [e4, e3, e2, e1]
  field_simp
  ring

/-- The generating function of `kap k`. -/
noncomputable def K (k : ℕ) : PowerSeries ℝ := PowerSeries.mk (kap k)

/-- The coefficients of `1 / K 0`. -/
noncomputable def ei (m : ℕ) : ℝ := PowerSeries.coeff m (K 0)⁻¹

theorem K_mul_inv : K 0 * (K 0)⁻¹ = 1 := by
  refine PowerSeries.mul_inv_cancel _ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, K, PowerSeries.coeff_mk, kap_zero]
  norm_num

theorem K_rec (k : ℕ) : K (k + 1) = K k + PowerSeries.C (dd k) * (PowerSeries.X * K (k + 2)) := by
  ext i
  rw [map_add, PowerSeries.coeff_C_mul]
  rcases i with _ | i
  · simp [K, kap_zero]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [K, PowerSeries.coeff_mk]
    exact kap_rec k i

theorem coeff_K_inv (m : ℕ) : ∀ k, PowerSeries.coeff m (K k * (K 0)⁻¹) = fr dd m k := by
  induction m with
  | zero =>
    intro k
    have h : PowerSeries.constantCoeff (K 0) * PowerSeries.constantCoeff (K 0)⁻¹ = 1 := by
      rw [← map_mul, K_mul_inv, map_one]
    have hk : ∀ k, PowerSeries.constantCoeff (K k) = 1 := fun k => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, K, PowerSeries.coeff_mk, kap_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hk]
    rw [hk] at h
    rw [h]; rfl
  | succ m ih =>
    intro k
    induction k with
    | zero => rw [K_mul_inv, fr_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
    | succ k ihk =>
      rw [K_rec, add_mul, map_add, ihk, fr_succ, ← ih (k + 2), mul_assoc, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_succ_X_mul]

theorem fr_eq_sum (m k : ℕ) : fr dd m k = ∑ i ∈ range (m + 1), kap k i * ei (m - i) := by
  rw [← coeff_K_inv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by simp [K, ei]

/-- The coefficients of the Gegenbauer product formula. -/
noncomputable def bb (k : ℕ) : ℝ := 2 * (2 * k + 1)! / (k ! ^ 2 * (k + 1)! * (k + 2)!)

theorem bb_pos (k : ℕ) : 0 < bb k := by unfold bb; positivity

theorem bb_succ (k : ℕ) : bb (k + 1) * ((k + 1) * (k + 2) * (k + 3)) = bb k * (4 * k + 6) := by
  unfold bb
  have h1 : (2 * (k + 1) + 1)! = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1)!) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  have h2 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
  have h3 : (k + 1 + 1)! = (k + 2) * ((k + 1) * k !) := by rw [Nat.factorial_succ, h2]
  have h4 : (k + 1 + 2)! = (k + 3) * ((k + 2) * ((k + 1) * k !)) := by
    rw [show k + 1 + 2 = (k + 1 + 1) + 1 by ring, Nat.factorial_succ, h3]
  have h5 : (k + 2)! = (k + 2) * ((k + 1) * k !) := h3
  rw [h1, h4, h5, h2]
  have a1 : (k ! : ℝ) ≠ 0 := by positivity
  have a2 : (k : ℝ) + 1 ≠ 0 := by positivity
  have a3 : (k : ℝ) + 2 ≠ 0 := by positivity
  have a4 : (k : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The `k`-th term of the coefficient of `x ^ a` in the product formula. -/
noncomputable def tt (M a k : ℕ) : ℝ :=
  bb k * kap k (M - k) * (if k ≤ a then ((2 * M - 2 * k).choose (a - k) : ℝ) else 0)

theorem choose_step (n x : ℕ) : (n.choose (x + 1) : ℝ) * (x + 1) = n.choose x * (n - x) := by
  rcases Nat.lt_or_ge n x with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := Nat.choose_succ_right_eq n x
    rw [← Nat.cast_sub h]
    exact_mod_cast this

theorem choose_up (n x : ℕ) :
    ((n + 2).choose (x + 2) : ℝ) * ((x + 2) * (x + 1)) = n.choose x * ((n + 2) * (n + 1)) := by
  have h1 : ((n + 1 + 1 : ℕ) : ℝ) * (n + 1).choose (x + 1) = (n + 2).choose (x + 2) * (x + 1 + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) (x + 1)
  have h2 : ((n + 1 : ℕ) : ℝ) * n.choose x = (n + 1).choose (x + 1) * (x + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n x
  push_cast at h1 h2
  calc _ = ((n + 2).choose (x + 2) * ((x : ℝ) + 1 + 1)) * (x + 1) := by ring
    _ = (n + 2) * ((n + 1).choose (x + 1) * ((x : ℝ) + 1)) := by rw [← h1]; ring
    _ = _ := by rw [← h2]; ring

theorem tt_cert {M a k : ℕ} (hk : k ≤ M) :
    (((a : ℝ) + 2) * (a + 4) - k * (k + 2)) * tt (M + 1) (a + 2) k
      + (k + 1) * (k + 3) * tt (M + 1) (a + 2) (k + 1) = -4 * tt M a k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold tt
  rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 - (k + 1) = m by omega,
    show k + m - k = m by omega, show 2 * (k + m + 1) - 2 * k = 2 * m + 2 by omega,
    show 2 * (k + m + 1) - 2 * (k + 1) = 2 * m by omega,
    show 2 * (k + m) - 2 * k = 2 * m by omega]
  have hb := bb_succ k
  have h1 := kap_succ k m
  have h2 := kap_index k m
  have a1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have a2 : (k : ℝ) + 2 + m ≠ 0 := by positivity
  have a3 : (k : ℝ) + 1 ≠ 0 := by positivity
  have a4 : (k : ℝ) + 2 ≠ 0 := by positivity
  have a5 : (k : ℝ) + 3 ≠ 0 := by positivity
  have e1 : kap k (m + 1) = - kap k m / ((m + 1) * (k + 2 + m)) := by
    rw [eq_div_iff (mul_ne_zero a1 a2)]; exact h1
  have e2 : kap (k + 1) m = kap k m * (k + 2) / (k + 2 + m) := by rw [eq_div_iff a2]; exact h2
  have e3 : bb (k + 1) = bb k * (4 * k + 6) / ((k + 1) * (k + 2) * (k + 3)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero a3 a4) a5)]; exact hb
  rw [e1, e2, e3]
  rcases Nat.lt_or_ge a k with h | h
  · rcases Nat.lt_or_ge (a + 1) k with h' | h'
    · -- `k ≥ a + 2`
      rcases Nat.lt_or_ge (a + 2) k with h'' | h''
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · obtain rfl : k = a + 2 := by omega
        rw [if_neg (show ¬ a + 2 + 1 ≤ a + 2 by omega), if_neg (show ¬ a + 2 ≤ a by omega)]
        push_cast
        ring
    · obtain rfl : k = a + 1 := by omega
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
        show a + 2 - (a + 1) = 1 by omega, show a + 2 - (a + 1 + 1) = 0 by omega]
      simp only [Nat.choose_one_right, Nat.choose_zero_right]
      push_cast at *
      field_simp
      ring
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + x + 2 - k = x + 2 by omega, show k + x + 2 - (k + 1) = x + 1 by omega,
      show k + x - k = x by omega]
    have c1 := choose_step (2 * m) x
    have c2 := choose_up (2 * m) x
    have b1 : (x : ℝ) + 1 ≠ 0 := by positivity
    have b2 : (x : ℝ) + 2 ≠ 0 := by positivity
    have f1 : ((2 * m).choose (x + 1) : ℝ)
        = (2 * m).choose x * (((2 * m : ℕ) : ℝ) - x) / (x + 1) := by
      rw [eq_div_iff b1]; exact c1
    have f2 : ((2 * m + 2).choose (x + 2) : ℝ)
        = (2 * m).choose x * ((((2 * m : ℕ) : ℝ) + 2) * (((2 * m : ℕ) : ℝ) + 1))
          / ((x + 2) * (x + 1)) := by
      rw [eq_div_iff (mul_ne_zero b2 b1)]; exact c2
    rw [f1, f2]
    push_cast
    field_simp
    ring

/-- The right-hand side of the product formula, coefficient of `x ^ a`. -/
noncomputable def FF (M a : ℕ) : ℝ := ∑ k ∈ range (M + 1), tt M a k

/-- The left-hand side of the product formula, coefficient of `x ^ a`. -/
noncomputable def DD (M a : ℕ) : ℝ :=
  ∑ i ∈ range (M + 1), kap 0 i * kap 0 (M - i) * (if a = 2 * i then 1 else 0)

theorem FF_rec (M a : ℕ) : ((a : ℝ) + 2) * (a + 4) * FF (M + 1) (a + 2) = -4 * FF M a := by
  have hs : ∑ k ∈ range (M + 1), ((k : ℝ) + 1) * (k + 3) * tt (M + 1) (a + 2) (k + 1)
      = ∑ k ∈ range (M + 2), (k : ℝ) * (k + 2) * tt (M + 1) (a + 2) k := by
    rw [sum_range_succ' _ (M + 1)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => by push_cast; ring
  have htop : (((a : ℝ) + 2) * (a + 4) - (M + 1 : ℕ) * ((M + 1 : ℕ) + 2))
      * tt (M + 1) (a + 2) (M + 1) = 0 := by
    rcases lt_trichotomy (a + 2) (M + 1) with h | h | h
    · unfold tt; rw [if_neg (by omega)]; ring
    · have : (a : ℝ) + 2 = (M + 1 : ℕ) := by exact_mod_cast h
      rw [← this]; ring
    · unfold tt
      rw [if_pos (by omega), show 2 * (M + 1) - 2 * (M + 1) = 0 by omega,
        Nat.choose_eq_zero_of_lt (show 0 < a + 2 - (M + 1) by omega)]
      simp
  have hc : ∑ k ∈ range (M + 1), ((((a : ℝ) + 2) * (a + 4) - k * (k + 2)) * tt (M + 1) (a + 2) k
      + (k + 1) * (k + 3) * tt (M + 1) (a + 2) (k + 1)) = -4 * FF M a := by
    unfold FF
    rw [mul_sum]
    exact sum_congr rfl fun k hk => tt_cert (by have := mem_range.1 hk; omega)
  rw [sum_add_distrib, hs] at hc
  have h2 : ∑ k ∈ range (M + 2), (((a : ℝ) + 2) * (a + 4) - k * (k + 2)) * tt (M + 1) (a + 2) k
      = ∑ k ∈ range (M + 1), (((a : ℝ) + 2) * (a + 4) - k * (k + 2)) * tt (M + 1) (a + 2) k := by
    rw [sum_range_succ _ (M + 1), htop, add_zero]
  rw [← h2, ← sum_add_distrib] at hc
  rw [← hc]
  unfold FF
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem DD_rec (M a : ℕ) : ((a : ℝ) + 2) * (a + 4) * DD (M + 1) (a + 2) = -4 * DD M a := by
  unfold DD
  rw [sum_range_succ' _ (M + 1), if_neg (by omega), mul_zero, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show M + 1 - (i + 1) = M - i by omega]
  by_cases h : a = 2 * i
  · rw [if_pos (by omega), if_pos h, h]
    have := kap_succ 0 i
    push_cast at this ⊢
    linear_combination (4 * kap 0 (M - i)) * this
  · rw [if_neg (by omega), if_neg h]; ring

theorem bb_zero : bb 0 = 1 := by unfold bb; norm_num [Nat.factorial]
theorem bb_one : bb 1 = 1 := by unfold bb; norm_num [Nat.factorial]

theorem FF_zero (M : ℕ) : FF M 0 = kap 0 M := by
  unfold FF
  rw [sum_range_succ']
  have : ∑ k ∈ range M, tt M 0 (k + 1) = 0 := sum_eq_zero fun k _ => by simp [tt]
  rw [this]
  simp [tt, bb_zero]

theorem DD_zero (M : ℕ) : DD M 0 = kap 0 M := by
  unfold DD
  rw [sum_range_succ']
  have : ∑ i ∈ range M, kap 0 (i + 1) * kap 0 (M - (i + 1)) * (if 0 = 2 * (i + 1) then (1 : ℝ) else 0)
      = 0 := sum_eq_zero fun i _ => by simp
  rw [this]
  simp [kap_zero]

theorem DD_one (M : ℕ) : DD M 1 = 0 :=
  sum_eq_zero fun i _ => by rw [if_neg (by omega)]; ring

theorem FF_one (M : ℕ) : FF M 1 = 0 := by
  unfold FF
  rcases M with _ | M
  · simp [tt]
  rw [sum_range_succ', sum_range_succ']
  have : ∑ k ∈ range M, tt (M + 1) 1 (k + 1 + 1) = 0 := sum_eq_zero fun k _ => by simp [tt]
  rw [this]
  have h1 := kap_succ 0 M
  have h2 := kap_index 0 M
  have a2 : ((0 : ℕ) : ℝ) + 2 + M ≠ 0 := by positivity
  have a1 : (M : ℝ) + 1 ≠ 0 := by positivity
  have e1 : kap 0 M = - kap 0 (M + 1) * ((M + 1) * ((0 : ℕ) + 2 + M)) := by linarith
  have e2 : kap (0 + 1) M = kap 0 M * ((0 : ℕ) + 2) / ((0 : ℕ) + 2 + M) := by
    rw [eq_div_iff a2]; exact h2
  simp only [tt, zero_add, bb_zero, bb_one, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right,
    Nat.sub_zero, mul_zero, Nat.choose_one_right, Nat.add_sub_cancel, zero_le]
  rw [zero_add] at e2
  rw [e2, e1]
  push_cast
  field_simp
  ring

theorem product_formula (a : ℕ) : ∀ M, DD M a = FF M a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro M
    rcases a with _ | _ | a
    · rw [FF_zero, DD_zero]
    · rw [FF_one, DD_one]
    · rcases M with _ | M
      · simp [DD, FF, tt]
      · have h := ih a (by omega) M
        have h1 := FF_rec M a
        have h2 := DD_rec M a
        rw [h, ← h1] at h2
        exact mul_left_cancel₀ (by positivity) h2

/-- The degree `2 N` part of `K(z) K(w) / K(z + w)` at `w = 1`, where `K(z) = J_1(2 z) / z`. -/
noncomputable def row (N : ℕ) : Polynomial ℝ :=
  ∑ M ∈ range (N + 1), Polynomial.C (ei (N - M)) * ((1 + Polynomial.X) ^ (2 * (N - M))
    * ∑ i ∈ range (M + 1), Polynomial.C (kap 0 i * kap 0 (M - i)) * Polynomial.X ^ (2 * i))

/-- The gamma coefficients of `row N`. -/
noncomputable def gg (N k : ℕ) : ℝ := if k ≤ N then bb k * fr dd (N - k) k else 0

theorem poly_product (M : ℕ) :
    ∑ i ∈ range (M + 1), Polynomial.C (kap 0 i * kap 0 (M - i)) * Polynomial.X ^ (2 * i)
      = ∑ k ∈ range (M + 1), Polynomial.C (bb k * kap k (M - k))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * M - 2 * k)) := by
  ext a
  have h := product_formula a M
  unfold DD FF tt at h
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  exact h

theorem row_eq (N : ℕ) : row N = gammaPoly (2 * N) (gg N) := by
  unfold row gammaPoly
  rw [show 2 * N / 2 = N by omega]
  have h1 : ∀ M ∈ range (N + 1), Polynomial.C (ei (N - M)) * ((1 + Polynomial.X) ^ (2 * (N - M))
      * ∑ i ∈ range (M + 1), Polynomial.C (kap 0 i * kap 0 (M - i)) * Polynomial.X ^ (2 * i))
      = ∑ k ∈ range (N + 1), if k ≤ M then Polynomial.C (bb k * (kap k (M - k) * ei (N - M)))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * N - 2 * k)) else 0 := by
    intro M hM
    have hM' := mem_range.1 hM
    rw [poly_product, mul_sum, mul_sum]
    rw [← sum_subset (range_subset_range.2 (show M + 1 ≤ N + 1 by omega))
      (fun k _ hk => by rw [if_neg (by simpa using hk)])]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [if_pos (by omega), show 2 * N - 2 * k = 2 * (N - M) + (2 * M - 2 * k) by omega, pow_add]
    simp only [Polynomial.C_mul]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by have := mem_range.1 hk; omega
  unfold gg
  rw [if_pos hk', fr_eq_sum]
  have hsplit : range (N + 1) = range (k + (N - k + 1)) := by congr 1; omega
  rw [hsplit, sum_range_add]
  have h0 : ∑ M ∈ range k, (if k ≤ M then Polynomial.C (bb k * (kap k (M - k) * ei (N - M)))
        * (Polynomial.X ^ k * (1 + Polynomial.X) ^ (2 * N - 2 * k)) else 0) = 0 :=
    sum_eq_zero fun M hM => by rw [if_neg (by have := mem_range.1 hM; omega)]
  rw [h0, zero_add, mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega), show k + i - k = i by omega, show N - (k + i) = N - k - i by omega]

theorem gg_ne {N k : ℕ} : gg N k ≠ 0 ↔ k ≤ N ∧ (1 ≤ k ∨ N = 0) := by
  unfold gg
  constructor
  · intro h
    have hk : k ≤ N := by by_contra hc; exact h (if_neg hc)
    refine ⟨hk, ?_⟩
    by_contra hc
    push_neg at hc
    obtain rfl : k = 0 := by omega
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.2
    apply h
    rw [if_pos hk, Nat.sub_zero, fr_zero, mul_zero]
  · rintro ⟨hk, h⟩
    rw [if_pos hk]
    refine mul_ne_zero (bb_pos k).ne' ?_
    rcases h with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact (fr_pos dd_pos _ _).ne'
    · subst h
      obtain rfl : k = 0 := by omega
      simp [fr]

theorem gg_nonneg (N k : ℕ) : 0 ≤ gg N k := by
  unfold gg
  split_ifs
  · exact mul_nonneg (bb_pos k).le (fr_nonneg dd_pos _ _)
  · exact le_rfl

theorem fr_one (k : ℕ) : fr dd 1 k = k / (2 * (k + 2)) := by
  induction k with
  | zero => simp [fr]
  | succ k ih =>
    rw [fr_succ, ih]
    simp only [fr, dd]
    push_cast
    field_simp
    ring

theorem fr_two (k : ℕ) : fr dd 2 k = k / (6 * (k + 3)) := by
  induction k with
  | zero => simp [fr]
  | succ k ih =>
    rw [fr_succ, ih, fr_one]
    simp only [dd]
    push_cast
    field_simp
    ring

/-- The binomial part, with the centre at `c = k + 2` and `N = c + m + 1`. -/
theorem bb_ratio (k m : ℕ) :
    bb (k + 1) / (2 * (k + m + 3)).choose (k + 1) * (bb (k + 3) / (2 * (k + m + 3)).choose (k + 3))
      = (bb (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2
        * ((2 * k + 7) * (k + 3) * (k + 2 * m + 5) / ((2 * k + 5) * (k + 5) * (k + 2 * m + 4))) := by
  have b1 := bb_succ (k + 1)
  have b2 := bb_succ (k + 2)
  have c1 := choose_step (2 * (k + m + 3)) (k + 1)
  have c2 := choose_step (2 * (k + m + 3)) (k + 2)
  have p0 := bb_pos (k + 2)
  have q0 : (0 : ℝ) < (2 * (k + m + 3)).choose (k + 2) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have q1 : (0 : ℝ) < (2 * (k + m + 3)).choose (k + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  push_cast at b1 b2 c1 c2
  rw [show k + 1 + 1 = k + 2 from rfl] at b1 c1
  rw [show k + 2 + 1 = k + 3 from rfl] at b2 c2
  have k0 : (0 : ℝ) ≤ k := by positivity
  have m0 : (0 : ℝ) ≤ m := by positivity
  have e1 : bb (k + 1) = bb (k + 2) * ((k + 2) * (k + 3) * (k + 4)) / (4 * k + 10) := by
    rw [eq_div_iff (by positivity)]; linarith
  have e2 : bb (k + 3) = bb (k + 2) * (4 * k + 14) / ((k + 3) * (k + 4) * (k + 5)) := by
    rw [eq_div_iff (by positivity)]; linarith
  have f1 : ((2 * (k + m + 3)).choose (k + 1) : ℝ)
      = (2 * (k + m + 3)).choose (k + 2) * (k + 2) / (k + 2 * m + 5) := by
    rw [eq_div_iff (by positivity)]; linarith
  have f2 : ((2 * (k + m + 3)).choose (k + 3) : ℝ)
      = (2 * (k + m + 3)).choose (k + 2) * (k + 2 * m + 4) / (k + 3) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e1, e2, f1, f2]
  generalize ((2 * (k + m + 3)).choose (k + 2) : ℝ) = q at q0 ⊢
  generalize bb (k + 2) = p at p0 ⊢
  field_simp
  ring

theorem gg_ulc (N : ℕ) : IsULC (2 * N) (gg N) where
  nonneg := gg_nonneg N
  zero k hk := by unfold gg; rw [if_neg (by omega)]
  niz i j k hij hjk hi hk := by
    have h1 := gg_ne.1 hi
    have h2 := gg_ne.1 hk
    exact gg_ne.2 ⟨by omega, by omega⟩
  lc k _ := by
    by_cases h1 : N < k + 2
    · have : gg N (k + 2) = 0 := by unfold gg; rw [if_neg (by omega)]
      rw [this]; simp only [zero_div, mul_zero]; positivity
    rcases k with _ | k
    · have : gg N 0 = 0 := by
        by_contra hc
        have := (gg_ne.1 hc).2
        omega
      rw [this]; simp only [zero_div, zero_mul]; positivity
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    have hN : k + 1 + 2 + m = k + m + 3 := by ring
    rw [hN]
    unfold gg
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + m + 3 - (k + 1) = m + 2 by omega, show k + m + 3 - (k + 1 + 2) = m by omega,
      show k + m + 3 - (k + 1 + 1) = m + 1 by omega, show k + 1 + 2 = k + 3 by ring,
      show k + 1 + 1 = k + 2 by ring]
    have hb := bb_ratio k m
    have hB : 0 ≤ (bb (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2 := sq_nonneg _
    have k0 : (0 : ℝ) ≤ k := by positivity
    have m0 : (0 : ℝ) ≤ m := by positivity
    have hr : (2 * (k : ℝ) + 7) * (k + 3) * (k + 2 * m + 5)
        / ((2 * k + 5) * (k + 5) * (k + 2 * m + 4)) * (fr dd (m + 2) (k + 1) * fr dd m (k + 3))
        ≤ fr dd (m + 1) (k + 2) ^ 2 := by
      rcases m with _ | m
      · rw [show 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl, fr_two, fr_one,
          show fr dd 0 (k + 3) = 1 from rfl]
        push_cast
        rw [mul_one, _root_.div_mul_div_comm, _root_.div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [← sub_nonneg]
        have : ((k : ℝ) + 2) ^ 2 * ((2 * k + 5) * (k + 5) * (k + 2 * 0 + 4) * (6 * (k + 1 + 3)))
            - (2 * k + 7) * (k + 3) * (k + 2 * 0 + 5) * (k + 1) * (2 * (k + 2 + 2)) ^ 2
            = 2 * (k + 4) ^ 2 * (k + 5) * (2 * k ^ 3 + 9 * k ^ 2 + 16 * k + 18) := by ring
        rw [this]
        positivity
      · have hle : (2 * (k : ℝ) + 7) * (k + 3) * (k + 2 * (m + 1 : ℕ) + 5)
            / ((2 * k + 5) * (k + 5) * (k + 2 * (m + 1 : ℕ) + 4)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          push_cast
          have m1 : (0 : ℝ) ≤ m := by positivity
          nlinarith [mul_nonneg k0 m1]
        have hG := fr_antidiag dd_pos dd_anti (m + 1) (k + 1)
        refine le_trans (mul_le_of_le_one_left ?_ hle) hG
        exact mul_nonneg (fr_nonneg dd_pos _ _) (fr_nonneg dd_pos _ _)
    calc _ = bb (k + 1) / (2 * (k + m + 3)).choose (k + 1)
          * (bb (k + 3) / (2 * (k + m + 3)).choose (k + 3))
          * (fr dd (m + 2) (k + 1) * fr dd m (k + 3)) := by ring
      _ = (bb (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2
          * ((2 * (k : ℝ) + 7) * (k + 3) * (k + 2 * m + 5)
            / ((2 * k + 5) * (k + 5) * (k + 2 * m + 4))
            * (fr dd (m + 2) (k + 1) * fr dd m (k + 3))) := by rw [hb]; ring
      _ ≤ (bb (k + 2) / (2 * (k + m + 3)).choose (k + 2)) ^ 2 * fr dd (m + 1) (k + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hr hB
      _ = _ := by ring

/-- **Theorem D.**  The coefficients of the degree `2 N` part of `K(z) K(w) / K(z + w)`,
`K(z) = J_1(2 z) / z`, are ultra log-concave of order `2 N`. -/
theorem row_ulc (N : ℕ) : IsULC (2 * N) fun a => (row N).coeff a := by
  rw [row_eq]
  refine gamma_ulc (2 * N) (gg N) (fun k hk => ?_) (gg_ulc N)
  unfold gg
  rw [if_neg (by omega)]

end GammaULC
