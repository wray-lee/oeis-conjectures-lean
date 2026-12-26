import Proofs.SkNum
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination

/-!
# The coefficients of `2x / (1 - 2x + √(1 - 4x³))`
-/

namespace Sock

open PowerSeries

/-- The Catalan series in `X ^ 3` over the rationals. -/
noncomputable def T : PowerSeries ℚ :=
  PowerSeries.expand 3 (by decide) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)

theorem T_eq : T = 1 + X ^ 3 * T ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have h2 := congrArg (PowerSeries.expand 3 (by decide)) h
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.expand_X] at h2
  unfold T
  linear_combination -h2

theorem coeff_T (n : ℕ) : coeff n T = ((if 3 ∣ n then catalan (n / 3) else 0 : ℕ) : ℚ) := by
  unfold T
  rw [PowerSeries.coeff_expand]
  split_ifs <;> simp

theorem rec_series : (1 - X - X ^ 2) * PowerSeries.mk (fun n => (a n : ℚ)) = 1 - X ^ 2 * T := by
  have e : (1 - X - X ^ 2) * PowerSeries.mk (fun n => (a n : ℚ)) =
      PowerSeries.mk (fun n => (a n : ℚ)) - X * PowerSeries.mk (fun n => (a n : ℚ)) -
        X * (X * PowerSeries.mk (fun n => (a n : ℚ))) := by ring
  have e2 : (1 : PowerSeries ℚ) - X ^ 2 * T = 1 - X * (X * T) := by ring
  rw [e, e2]
  ext n
  rcases n with _ | _ | n
  · simp [a_zero]
  · simp [a_zero, a_one, coeff_succ_X_mul, coeff_one]
  · simp only [map_sub, coeff_succ_X_mul, coeff_mk, coeff_T, coeff_one]
    have h := a_rec n
    have h' : ((a (n + 2) : ℚ)) + ((if 3 ∣ n then catalan (n / 3) else 0 : ℕ) : ℚ) =
        a (n + 1) + a n := by exact_mod_cast h
    rw [ite_eq_right (by omega)]
    linear_combination h'

theorem S_eq {S : PowerSeries ℚ} (h0 : constantCoeff S = 1) (h2 : S ^ 2 = 1 - 4 * X ^ 3) :
    S = 1 - 2 * X ^ 3 * T := by
  have h : (S - (1 - 2 * X ^ 3 * T)) * (S + (1 - 2 * X ^ 3 * T)) = 0 := by
    linear_combination h2 + 4 * X ^ 3 * T_eq
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · have := congrArg constantCoeff h
    simp [h0] at this

/-- The coefficients of the conjectured generating function are the numbers `a n`. -/
theorem coeff_F {S F : PowerSeries ℚ} (h0 : constantCoeff S = 1) (h2 : S ^ 2 = 1 - 4 * X ^ 3)
    (hF : (1 - 2 * X + S) * F = 2 * X) (n : ℕ) : coeff (n + 1) F = (a n : ℚ) := by
  rw [S_eq h0 h2] at hF
  have h1 : (1 - X - X ^ 3 * T) * F = X := by
    have h3 : (2 : PowerSeries ℚ) * ((1 - X - X ^ 3 * T) * F - X) = 0 := by
      linear_combination hF
    rcases mul_eq_zero.1 h3 with h | h
    · have h' : (2 : ℚ) = 0 := by
        simpa only [map_ofNat, map_zero] using congrArg (constantCoeff (R := ℚ)) h
      norm_num at h'
    · exact sub_eq_zero.1 h
  have hD : (1 - X - X ^ 3 * T : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hE : (1 - X - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have h4 : F = X * PowerSeries.mk (fun n => (a n : ℚ)) := by
    refine mul_left_cancel₀ hD (mul_left_cancel₀ hE ?_)
    linear_combination (1 - X - X ^ 2) * h1 - X * (1 - X - X ^ 3 * T) * rec_series
      + X ^ 3 * T_eq
  rw [h4, coeff_succ_X_mul, coeff_mk]

end Sock
