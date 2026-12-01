import Proofs.INT_20_A78.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Conjecture 2 modulo `Φ₉ = 1 + q³ + q⁶`: the divisibility part and the corrected congruence

In `ℤ[X] ⧸ (Φ₉)` we have `x⁹ = 1`, so the coefficients of the recurrence depend only on
`N mod 9`. For `N ≡ 3, 6 (mod 9)` they are `A = 0`, `B = -1`, which gives
`P_{9j} ≡ P_{9j+3} ≡ P_{9j+6}`. Eliminating `P_{9j+1}, P_{9j+4}` then gives
`P_{9j+7} ≡ λ · P_{9j} - B₇B₄B₁ · P_{9j-2}` with `λ = A₇ - B₇A₄ + B₇B₄A₁ ≡ 0`.
-/

open Polynomial

namespace INT20A78

abbrev R9 : Type := ℤ[X] ⧸ Ideal.span ({Φ9} : Set ℤ[X])

noncomputable abbrev π9 : ℤ[X] →+* R9 := Ideal.Quotient.mk _
noncomputable abbrev x9 : R9 := π9 X

lemma dvd9_iff (p : ℤ[X]) : Φ9 ∣ p ↔ π9 p = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma hΦ9 : 1 + x9 ^ 3 + x9 ^ 6 = 0 := by
  have : π9 Φ9 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simp only [Φ9, map_add, map_one, map_pow] at this
  exact this

lemma x9_pow_nine : x9 ^ 9 = 1 := by linear_combination (x9 ^ 3 - 1) * hΦ9

lemma x9_pow (n : ℕ) : x9 ^ n = x9 ^ (n % 9) := by
  conv_lhs => rw [← Nat.div_add_mod n 9, pow_add, pow_mul, x9_pow_nine, one_pow, one_mul]

lemma π9_rec (n : ℕ) : π9 (P (n + 3)) = (1 + x9 ^ ((n + 3) % 9) + x9 ^ (2 * (n + 3) % 9))
    * π9 (P (n + 2)) - (x9 ^ ((n + 3) % 9) + x9 ^ (2 * (n + 3) % 9)) * π9 (P n) := by
  rw [P_rec]
  simp only [map_sub, map_mul, map_add, map_one, map_pow]
  rw [x9_pow (n + 3), x9_pow (2 * (n + 3))]

/-- `P_{9j+3} ≡ P_{9j}` -/
lemma shift3 (j : ℕ) : π9 (P (9 * j + 3)) = π9 (P (9 * j)) := by
  rw [π9_rec, show (9 * j + 3) % 9 = 3 by omega, show 2 * (9 * j + 3) % 9 = 6 by omega]
  linear_combination (π9 (P (9 * j + 2)) - π9 (P (9 * j))) * hΦ9

/-- `P_{9j+6} ≡ P_{9j+3}` -/
lemma shift6 (j : ℕ) : π9 (P (9 * j + 6)) = π9 (P (9 * j + 3)) := by
  rw [show 9 * j + 6 = (9 * j + 3) + 3 by ring, π9_rec,
    show (9 * j + 3 + 3) % 9 = 6 by omega, show 2 * (9 * j + 3 + 3) % 9 = 3 by omega]
  linear_combination (π9 (P (9 * j + 3 + 2)) - π9 (P (9 * j + 3))) * hΦ9

/-- The key identity `λ ≡ 0 (mod Φ₉)`. -/
lemma lam (a : R9) :
    (1 + x9 ^ 7 + x9 ^ 5) * a - (x9 ^ 7 + x9 ^ 5) *
      ((1 + x9 ^ 4 + x9 ^ 8) * a - (x9 ^ 4 + x9 ^ 8) * ((1 + x9 + x9 ^ 2) * a)) = 0 := by
  linear_combination (x9 ^ 11 + x9 ^ 10 + x9 ^ 9 - x9 ^ 3 + 1) * a * hΦ9

/-- From `P_{9j+1} ≡ A₁ P_{9j}` to `P_{9j+7} ≡ 0`. -/
lemma seven_of_one (j : ℕ) (h1 : π9 (P (9 * j + 1)) = (1 + x9 + x9 ^ 2) * π9 (P (9 * j))) :
    π9 (P (9 * j + 7)) = 0 := by
  have h4 : π9 (P (9 * j + 4)) = (1 + x9 ^ 4 + x9 ^ 8) * π9 (P (9 * j))
      - (x9 ^ 4 + x9 ^ 8) * ((1 + x9 + x9 ^ 2) * π9 (P (9 * j))) := by
    rw [show 9 * j + 4 = (9 * j + 1) + 3 by ring, π9_rec,
      show (9 * j + 1 + 3) % 9 = 4 by omega, show 2 * (9 * j + 1 + 3) % 9 = 8 by omega,
      show 9 * j + 1 + 2 = 9 * j + 3 by ring, shift3, h1]
  rw [show 9 * j + 7 = (9 * j + 4) + 3 by ring, π9_rec,
    show (9 * j + 4 + 3) % 9 = 7 by omega, show 2 * (9 * j + 4 + 3) % 9 = 5 by omega,
    show 9 * j + 4 + 2 = 9 * j + 6 by ring, shift6, shift3, h4]
  exact lam _

/-- `Φ₉ ∣ P_{9j+7}` for every `j`. -/
theorem dvd_nine_mul_add_seven (j : ℕ) : Φ9 ∣ P (9 * j + 7) := by
  rw [dvd9_iff]
  induction j with
  | zero =>
    apply seven_of_one
    simp [P_one, P_zero]
  | succ j ih =>
    apply seven_of_one
    rw [show 9 * (j + 1) + 1 = (9 * j + 7) + 3 by ring, π9_rec,
      show (9 * j + 7 + 3) % 9 = 1 by omega, show 2 * (9 * j + 7 + 3) % 9 = 2 by omega,
      show 9 * j + 7 + 2 = 9 * (j + 1) by ring, ih, pow_one]
    ring

/-- The corrected form of the second sentence of Conjecture 2:
`P_{9j} ≡ P_{9j+3} ≡ P_{9j+6} (mod Φ₉)`. -/
theorem corrected_period (j : ℕ) :
    Φ9 ∣ P (9 * j + 3) - P (9 * j) ∧ Φ9 ∣ P (9 * j + 6) - P (9 * j + 3) := by
  simp only [dvd9_iff, map_sub, shift6, shift3, sub_self, and_self]

end INT20A78
