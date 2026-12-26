import Proofs.GuWeight

/-!
# The pointwise inequality for the gamma weights
-/

namespace GammaULC
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The rational inequality behind `point`, for `i ≤ j ≤ a ≤ b` with `j = i + p`, `a = j + q`,
`b = a + r`. -/
theorem rational_ineq (i p q r : ℝ) (hi : 0 ≤ i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : 0 < i + p + q) :
    (i + p + q + r + 1) / (i + p + q)
      * ((p + 1) * ef (i + p + q) (i + p + q + r) i / (p + 2 * q + r + 2)
        + (1 - p) * ef (i + p + q) (i + p + q + r) (i + p) / (p + 2 * q + r + 2))
      ≤ 2 - (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
          - (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1))) := by
  have hb : 0 < i + p + q + r := by linarith
  have key : 2 - (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
          - (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1)))
        - (i + p + q + r + 1) / (i + p + q)
      * ((p + 1) * ef (i + p + q) (i + p + q + r) i / (p + 2 * q + r + 2)
        + (1 - p) * ef (i + p + q) (i + p + q + r) (i + p) / (p + 2 * q + r + 2))
      = ((2*i + 2*p + 2*q + r + 1)*(4*i^2*p^3*q + 4*i^2*p^3*r + 4*i^2*p^3 + 4*i^2*p^2*q^2 + 8*i^2*p^2*q*r + 10*i^2*p^2*q + 3*i^2*p^2*r^2 + 9*i^2*p^2*r + 6*i^2*p^2 + 6*i^2*p*q^2 + 6*i^2*p*q*r + 8*i^2*p*q + i^2*p*r^2 + 3*i^2*p*r + 2*i^2*p + 4*i^2*q^3 + 6*i^2*q^2*r + 8*i^2*q^2 + 2*i^2*q*r^2 + 6*i^2*q*r + 4*i^2*q + 8*i*p^4*q + 8*i*p^4*r + 8*i*p^4 + 16*i*p^3*q^2 + 32*i*p^3*q*r + 32*i*p^3*q + 13*i*p^3*r^2 + 29*i*p^3*r + 16*i*p^3 + 8*i*p^2*q^3 + 24*i*p^2*q^2*r + 36*i*p^2*q^2 + 20*i*p^2*q*r^2 + 54*i*p^2*q*r + 38*i*p^2*q + 5*i*p^2*r^3 + 19*i*p^2*r^2 + 24*i*p^2*r + 10*i*p^2 + 20*i*p*q^3 + 30*i*p*q^2*r + 38*i*p*q^2 + 12*i*p*q*r^2 + 32*i*p*q*r + 20*i*p*q + i*p*r^3 + 4*i*p*r^2 + 5*i*p*r + 2*i*p + 8*i*q^4 + 16*i*q^3*r + 20*i*q^3 + 10*i*q^2*r^2 + 26*i*q^2*r + 16*i*q^2 + 2*i*q*r^3 + 8*i*q*r^2 + 10*i*q*r + 4*i*q + 4*p^5*q + 4*p^5*r + 4*p^5 + 12*p^4*q^2 + 24*p^4*q*r + 22*p^4*q + 10*p^4*r^2 + 20*p^4*r + 10*p^4 + 12*p^3*q^3 + 36*p^3*q^2*r + 36*p^3*q^2 + 31*p^3*q*r^2 + 61*p^3*q*r + 32*p^3*q + 8*p^3*r^3 + 24*p^3*r^2 + 24*p^3*r + 8*p^3 + 4*p^2*q^4 + 16*p^2*q^3*r + 22*p^2*q^3 + 21*p^2*q^2*r^2 + 49*p^2*q^2*r + 32*p^2*q^2 + 11*p^2*q*r^3 + 35*p^2*q*r^2 + 40*p^2*q*r + 16*p^2*q + 2*p^2*r^4 + 8*p^2*r^3 + 12*p^2*r^2 + 8*p^2*r + 2*p^2 + 4*p*q^4 + 8*p*q^3*r + 10*p*q^3 + 5*p*q^2*r^2 + 13*p*q^2*r + 8*p*q^2 + p*q*r^3 + 4*p*q*r^2 + 5*p*q*r + 2*p*q))
        / ((i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1) * (p + 2 * q + r + 2)
          * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)) := by
    unfold ef
    rw [show i + p + q + (i + p + q + r) - 2 * i + 2 = 2 * p + 2 * q + r + 2 by ring,
      show i + p + q + (i + p + q + r) - 2 * i + 1 = 2 * p + 2 * q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - i + 1 = i + 2 * p + 2 * q + r + 1 by ring,
      show i + p + q - i + 1 = p + q + 1 by ring,
      show i + p + q + r - i + 1 = p + q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - 2 * (i + p) + 2 = 2 * q + r + 2 by ring,
      show i + p + q + (i + p + q + r) - 2 * (i + p) + 1 = 2 * q + r + 1 by ring,
      show i + p + q + (i + p + q + r) - (i + p) + 1 = i + p + 2 * q + r + 1 by ring,
      show i + p + q - (i + p) + 1 = q + 1 by ring,
      show i + p + q + r - (i + p) + 1 = q + r + 1 by ring]
    have h1 : i + p + q ≠ 0 := ha.ne'
    have h2 : i + p + q + r ≠ 0 := hb.ne'
    have h3 : p + q + r + 1 ≠ 0 := by positivity
    have h4 : q + 1 ≠ 0 := by positivity
    have h5 : q + r + 1 ≠ 0 := by positivity
    have h6 : p + q + 1 ≠ 0 := by positivity
    have h7 : p + 2 * q + r + 2 ≠ 0 := by positivity
    have h8 : i + 2 * p + 2 * q + r + 1 ≠ 0 := by positivity
    have h9 : i + p + 2 * q + r + 1 ≠ 0 := by positivity
    -- common denominator, one term at a time
    obtain ⟨D, hD⟩ : ∃ D, D = (i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1)
      * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
      * ((q + 1) * (p + q + 1)) := ⟨_, rfl⟩
    have hD0 : D ≠ 0 := by rw [hD]; positivity
    have t0 : (2 : ℝ) = 2 * D / D := by field_simp
    have t1 : (i + p + q + r + 1) * (p + q) / ((i + p + q) * (p + q + r + 1))
            * ((i + p + q + 1) * (q + r) / ((i + p + q + r) * (q + 1)))
        = (i + p + q + r + 1) * (p + q) * (i + p + q + 1) * (q + r) * ((q + r + 1)
          * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
          * (p + q + 1)) / D := by
      rw [hD, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t2 : (i + p + q + r + 1) * q / ((i + p + q) * (q + r + 1))
            * ((i + p + q + 1) * (p + q + r) / ((i + p + q + r) * (p + q + 1)))
        = (i + p + q + r + 1) * q * (i + p + q + 1) * (p + q + r) * ((p + q + r + 1)
          * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)
          * (q + 1)) / D := by
      rw [hD, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t3 : (i + p + q + r + 1) / (i + p + q) * ((p + 1) * (i * (2 * p + 2 * q + r + 2)
          * (2 * p + 2 * q + r + 1) / ((i + 2 * p + 2 * q + r + 1) * (p + q + 1)
          * (p + q + r + 1))) / (p + 2 * q + r + 2))
        = (i + p + q + r + 1) * (p + 1) * i * (2 * p + 2 * q + r + 2) * (2 * p + 2 * q + r + 1)
          * ((q + r + 1) * (i + p + q + r) * (i + p + 2 * q + r + 1) * (q + 1)) / D := by
      rw [hD, ← mul_div_assoc (p + 1), div_div, div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    have t4 : (i + p + q + r + 1) / (i + p + q) * ((1 - p) * ((i + p) * (2 * q + r + 2)
          * (2 * q + r + 1) / ((i + p + 2 * q + r + 1) * (q + 1)
          * (q + r + 1))) / (p + 2 * q + r + 2))
        = (i + p + q + r + 1) * (1 - p) * (i + p) * (2 * q + r + 2) * (2 * q + r + 1)
          * ((p + q + r + 1) * (i + p + q + r) * (i + 2 * p + 2 * q + r + 1) * (p + q + 1))
          / D := by
      rw [hD, ← mul_div_assoc (1 - p), div_div, div_mul_div_comm,
        div_eq_div_iff (by positivity) (by positivity)]; ac_rfl
    rw [mul_add ((i + p + q + r + 1) / (i + p + q)), t1, t2, t3, t4]
    nth_rewrite 1 [t0]
    rw [← mul_div_mul_right _ ((i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1)
      * (p + 2 * q + r + 2) * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1))
      (mul_ne_zero h4 h6), ← hD, ← add_div, ← sub_div, ← sub_div, ← sub_div]
    congr 1
    rw [hD]
    ring
  have : 0 ≤ ((2*i + 2*p + 2*q + r + 1)*(4*i^2*p^3*q + 4*i^2*p^3*r + 4*i^2*p^3 + 4*i^2*p^2*q^2 + 8*i^2*p^2*q*r + 10*i^2*p^2*q + 3*i^2*p^2*r^2 + 9*i^2*p^2*r + 6*i^2*p^2 + 6*i^2*p*q^2 + 6*i^2*p*q*r + 8*i^2*p*q + i^2*p*r^2 + 3*i^2*p*r + 2*i^2*p + 4*i^2*q^3 + 6*i^2*q^2*r + 8*i^2*q^2 + 2*i^2*q*r^2 + 6*i^2*q*r + 4*i^2*q + 8*i*p^4*q + 8*i*p^4*r + 8*i*p^4 + 16*i*p^3*q^2 + 32*i*p^3*q*r + 32*i*p^3*q + 13*i*p^3*r^2 + 29*i*p^3*r + 16*i*p^3 + 8*i*p^2*q^3 + 24*i*p^2*q^2*r + 36*i*p^2*q^2 + 20*i*p^2*q*r^2 + 54*i*p^2*q*r + 38*i*p^2*q + 5*i*p^2*r^3 + 19*i*p^2*r^2 + 24*i*p^2*r + 10*i*p^2 + 20*i*p*q^3 + 30*i*p*q^2*r + 38*i*p*q^2 + 12*i*p*q*r^2 + 32*i*p*q*r + 20*i*p*q + i*p*r^3 + 4*i*p*r^2 + 5*i*p*r + 2*i*p + 8*i*q^4 + 16*i*q^3*r + 20*i*q^3 + 10*i*q^2*r^2 + 26*i*q^2*r + 16*i*q^2 + 2*i*q*r^3 + 8*i*q*r^2 + 10*i*q*r + 4*i*q + 4*p^5*q + 4*p^5*r + 4*p^5 + 12*p^4*q^2 + 24*p^4*q*r + 22*p^4*q + 10*p^4*r^2 + 20*p^4*r + 10*p^4 + 12*p^3*q^3 + 36*p^3*q^2*r + 36*p^3*q^2 + 31*p^3*q*r^2 + 61*p^3*q*r + 32*p^3*q + 8*p^3*r^3 + 24*p^3*r^2 + 24*p^3*r + 8*p^3 + 4*p^2*q^4 + 16*p^2*q^3*r + 22*p^2*q^3 + 21*p^2*q^2*r^2 + 49*p^2*q^2*r + 32*p^2*q^2 + 11*p^2*q*r^3 + 35*p^2*q*r^2 + 40*p^2*q*r + 16*p^2*q + 2*p^2*r^4 + 8*p^2*r^3 + 12*p^2*r^2 + 8*p^2*r + 2*p^2 + 4*p*q^4 + 8*p*q^3*r + 10*p*q^3 + 5*p*q^2*r^2 + 13*p*q^2*r + 8*p*q^2 + p*q*r^3 + 4*p*q*r^2 + 5*p*q*r + 2*p*q))
        / ((i + p + q) * (q + r + 1) * (i + p + q + r) * (p + q + r + 1) * (p + 2 * q + r + 2)
          * (i + p + 2 * q + r + 1) * (i + 2 * p + 2 * q + r + 1)) := by positivity
  linarith

end GammaULC
