import Proofs.INT_20_A78.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-!
# Theorem 1 and Conjecture 1: `P_N` modulo powers of `Φ₃ = 1 + q + q²`

Computations take place in `ℤ[X] ⧸ (Φ₃²)`, where `x³ = 1 + d` with `d = (x - 1)Φ₃` and
`d² = 0`, hence `x^{3m} = 1 + m d`.
-/

open Polynomial

namespace INT20A78

/-- `S k = Σ_{j=0}^{k} (3j+1)(-2)^j` -/
def S (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), (3 * j + 1 : ℤ) * (-2) ^ j

/-- `T k = 3 · C(k+1, 2)` -/
def T (k : ℕ) : ℤ := 3 * ((k + 1).choose 2 : ℕ)

lemma S_succ (k : ℕ) : S (k + 1) = S k + (3 * k + 4) * (-2) ^ (k + 1) := by
  rw [S, Finset.sum_range_succ, ← S]; push_cast; ring

lemma T_succ (k : ℕ) : T (k + 1) = T k + 3 * (k + 1) := by
  rw [T, T, show k + 1 + 1 = (k + 1) + 1 by rfl, Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast; ring

lemma dvd_iff_mk {f p : ℤ[X]} : f ∣ p ↔ Ideal.Quotient.mk (Ideal.span {f}) p = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

section SecR2

abbrev R2 : Type := ℤ[X] ⧸ Ideal.span {Φ3 ^ 2}

noncomputable abbrev π2 : ℤ[X] →+* R2 := Ideal.Quotient.mk (Ideal.span {Φ3 ^ 2})
noncomputable abbrev x2 : R2 := π2 X

lemma hw2 : (1 + x2 + x2 ^ 2) ^ 2 = 0 := by
  have : π2 (Φ3 ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simp only [Φ3, map_pow, map_add, map_one] at this
  exact this

lemma x3m (m : ℕ) : x2 ^ (3 * m) = 1 + (m : R2) * ((x2 - 1) * (1 + x2 + x2 ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, pow_add, ih]
    push_cast
    linear_combination ((m : R2) * x2 ^ 2 - 2 * (m : R2) * x2 + (m : R2)) * hw2

lemma π2_rec (n : ℕ) : π2 (P (n + 3)) = (1 + x2 ^ (n + 3) + x2 ^ (2 * (n + 3))) * π2 (P (n + 2))
    - (x2 ^ (n + 3) + x2 ^ (2 * (n + 3))) * π2 (P n) := by
  rw [P_rec]; simp

lemma π2_C (c : ℤ) : π2 (C c) = (c : R2) := by
  have : (C c : ℤ[X]) = (c : ℤ[X]) := by simpa using (Polynomial.C_eq_intCast (R := ℤ) c)
  rw [this, map_intCast]

/-- the three residue classes modulo `Φ₃²` -/
lemma main2 (k : ℕ) :
    π2 (P (3 * k + 1)) = (S k : R2) * (1 + x2 + x2 ^ 2) ∧ π2 (P (3 * k + 2)) = 0 ∧
      π2 (P (3 * k + 3)) = (-2 : R2) ^ k * ((T (k + 1) : R2) * (1 - x2 ^ 3) - 2) := by
  induction k with
  | zero =>
    have h1 : π2 (P 1) = 1 + x2 + x2 ^ 2 := by simp [P_one]
    have h2 : π2 (P 2) = 0 := by
      simp only [P_two, map_mul, map_add, map_one, map_pow]
      linear_combination (x2 ^ 2 - x2 + 1) * hw2
    refine ⟨by rw [show 3 * 0 + 1 = 1 from rfl, h1]; simp [S], h2, ?_⟩
    have hT1 : (T (0 + 1) : R2) = 3 := by simp [T]
    rw [show 3 * 0 + 3 = 0 + 3 from rfl, π2_rec, show 0 + 2 = 2 from rfl, h2, P_zero, map_one, hT1]
    linear_combination (-x2 ^ 2 + 2 * x2 - 1) * hw2
  | succ k ih =>
    obtain ⟨hP1, hP2, hP3⟩ := ih
    have hE : x2 ^ (3 * (k + 1)) = 1 + ((k : R2) + 1) * ((x2 - 1) * (1 + x2 + x2 ^ 2)) := by
      rw [x3m]; push_cast; ring
    have hE2 : x2 ^ (3 * (k + 2)) = 1 + ((k : R2) + 2) * ((x2 - 1) * (1 + x2 + x2 ^ 2)) := by
      rw [x3m]; push_cast; ring
    have hS : (S (k + 1) : R2) = (S k : R2) + (3 * (k : R2) + 4) * (-2 : R2) ^ (k + 1) := by
      rw [S_succ]; push_cast; ring
    have hT : (T (k + 2) : R2) = (T (k + 1) : R2) + 3 * ((k : R2) + 2) := by
      rw [T_succ]; push_cast; ring
    -- P(3k+4)
    have h4 : π2 (P (3 * (k + 1) + 1)) = (S (k + 1) : R2) * (1 + x2 + x2 ^ 2) := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, π2_rec,
        show 3 * k + 1 + 2 = 3 * k + 3 by ring, hP3, hP1]
      linear_combination (-x2*(x2^(3*(k+1))*x2 + (k:R2)*x2^4 - (k:R2)*x2 + x2^4 + 1)*((S k : R2)*x2^2 + (S k : R2)*x2 + (S k : R2) + (T (k+1) : R2)*(-2:R2)^k*x2^3 - (T (k+1) : R2)*(-2:R2)^k + 2*(-2:R2)^k)) * hE + (-(S k : R2)*(k:R2)^2*x2^6 + (S k : R2)*(k:R2)^2*x2^5 + (S k : R2)*(k:R2)^2*x2^3 - (S k : R2)*(k:R2)^2*x2^2 - 2*(S k : R2)*(k:R2)*x2^6 + 2*(S k : R2)*(k:R2)*x2^5 - (S k : R2)*(k:R2)*x2^2 + (S k : R2)*(k:R2)*x2 - (S k : R2)*x2^6 + (S k : R2)*x2^5 - (S k : R2)*x2^3 + (S k : R2)*x2 - (S k : R2) - (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^7 + 2*(T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^6 - (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^5 + (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^4 - 2*(T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^3 + (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^2 - 2*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^7 + 4*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^6 - 2*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^5 - (T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^3 + 2*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^2 - (T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2 - (T (k+1) : R2)*(-2:R2)^k*x2^7 + 2*(T (k+1) : R2)*(-2:R2)^k*x2^6 - (T (k+1) : R2)*(-2:R2)^k*x2^5 - (T (k+1) : R2)*(-2:R2)^k*x2^4 + (T (k+1) : R2)*(-2:R2)^k*x2^3 + (T (k+1) : R2)*(-2:R2)^k*x2^2 - 2*(T (k+1) : R2)*(-2:R2)^k*x2 + (T (k+1) : R2)*(-2:R2)^k - 2*(k:R2)^2*(-2:R2)^k*x2^4 + 4*(k:R2)^2*(-2:R2)^k*x2^3 - 2*(k:R2)^2*(-2:R2)^k*x2^2 - 4*(k:R2)*(-2:R2)^k*x2^4 + 8*(k:R2)*(-2:R2)^k*x2^3 - 4*(k:R2)*(-2:R2)^k*x2^2 - 4*(k:R2)*(-2:R2)^k*x2 + 6*(k:R2)*(-2:R2)^k - 2*(-2:R2)^k*x2^4 + 4*(-2:R2)^k*x2^3 - 2*(-2:R2)^k*x2^2 - 4*(-2:R2)^k*x2 + 6*(-2:R2)^k) * hw2 + (-(1 + x2 + x2 ^ 2)) * hS
    -- P(3k+5)
    have h5 : π2 (P (3 * (k + 1) + 2)) = 0 := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, π2_rec,
        show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring, h4, hP2]
      linear_combination ((S (k+1) : R2)*x2^2*(x2^2 + x2 + 1)*(x2^(3*(k+1))*x2^2 + (k:R2)*x2^5 - (k:R2)*x2^2 + x2^5 + 1)) * hE + ((S (k+1) : R2)*(k:R2)^2*x2^8 - (S (k+1) : R2)*(k:R2)^2*x2^7 - (S (k+1) : R2)*(k:R2)^2*x2^5 + (S (k+1) : R2)*(k:R2)^2*x2^4 + 2*(S (k+1) : R2)*(k:R2)*x2^8 - 2*(S (k+1) : R2)*(k:R2)*x2^7 + (S (k+1) : R2)*(k:R2)*x2^3 - (S (k+1) : R2)*(k:R2)*x2^2 + (S (k+1) : R2)*x2^8 - (S (k+1) : R2)*x2^7 + (S (k+1) : R2)*x2^5 - (S (k+1) : R2)*x2^4 + (S (k+1) : R2)*x2^3 - (S (k+1) : R2)*x2 + (S (k+1) : R2)) * hw2
    -- P(3k+6)
    have h6 : π2 (P (3 * (k + 1) + 3)) = (-2 : R2) ^ (k + 1) * ((T (k + 1 + 1) : R2) * (1 - x2 ^ 3) - 2) := by
      rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring, π2_rec,
        show 3 * k + 3 + 2 = 3 * (k + 1) + 2 by ring, h5, hP3]
      linear_combination ((-2:R2)^k*((T (k+1) : R2)*x2^3 - (T (k+1) : R2) + 2)*(x2^(3*(k+2)) + (k:R2)*x2^3 - (k:R2) + 2*x2^3)) * hE2 + ((T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^5 - 2*(T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^4 + (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^3 - (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2^2 + 2*(T (k+1) : R2)*(k:R2)^2*(-2:R2)^k*x2 - (T (k+1) : R2)*(k:R2)^2*(-2:R2)^k + 4*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^5 - 8*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^4 + 4*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^3 - (T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2^2 + 2*(T (k+1) : R2)*(k:R2)*(-2:R2)^k*x2 - (T (k+1) : R2)*(k:R2)*(-2:R2)^k + 4*(T (k+1) : R2)*(-2:R2)^k*x2^5 - 8*(T (k+1) : R2)*(-2:R2)^k*x2^4 + 4*(T (k+1) : R2)*(-2:R2)^k*x2^3 + 2*(T (k+1) : R2)*(-2:R2)^k*x2^2 - 4*(T (k+1) : R2)*(-2:R2)^k*x2 + 2*(T (k+1) : R2)*(-2:R2)^k + 2*(k:R2)^2*(-2:R2)^k*x2^2 - 4*(k:R2)^2*(-2:R2)^k*x2 + 2*(k:R2)^2*(-2:R2)^k + 8*(k:R2)*(-2:R2)^k*x2^2 - 16*(k:R2)*(-2:R2)^k*x2 + 8*(k:R2)*(-2:R2)^k + 8*(-2:R2)^k*x2^2 - 16*(-2:R2)^k*x2 + 8*(-2:R2)^k) * hw2 + (2 * (-2 : R2) ^ k * (1 - x2 ^ 3)) * hT
    exact ⟨h4, h5, h6⟩

/-- `A_{3m+2} ≡ -(3m+2) q Φ₃ (mod Φ₃²)` -/
lemma A_three_mul_add_two (m : ℕ) :
    Φ3 ^ 2 ∣ (1 + X ^ (3 * m + 2) + X ^ (2 * (3 * m + 2))) + C ((3 * m + 2 : ℕ) : ℤ) * X * Φ3 := by
  rw [dvd_iff_mk]
  have hE := x3m m
  simp only [map_add, map_one, map_pow, map_mul, π2_C]
  push_cast
  linear_combination (x2^2*(x2^(3*m)*x2^2 + (m:R2)*x2^5 - (m:R2)*x2^2 + x2^2 + 1)) * hE + ((m:R2)^2*x2^6 - 2*(m:R2)^2*x2^5 + (m:R2)^2*x2^4 + 2*(m:R2)*x2^3 - 4*(m:R2)*x2^2 + 3*(m:R2)*x2 + 1) * hw2

end SecR2

section SecR1

abbrev R1 : Type := ℤ[X] ⧸ Ideal.span ({Φ3} : Set ℤ[X])

lemma B_three_mul_add_two (m : ℕ) : Φ3 ∣ X ^ (3 * m + 2) + X ^ (2 * (3 * m + 2)) + 1 := by
  rw [dvd_iff_mk]
  set x : R1 := Ideal.Quotient.mk _ X
  have hw : 1 + x + x ^ 2 = 0 := by
    have : Ideal.Quotient.mk (Ideal.span ({Φ3} : Set ℤ[X])) Φ3 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ3, map_pow, map_add, map_one] at this
    exact this
  have h3 : x ^ 3 = 1 := by linear_combination (x - 1) * hw
  simp only [map_add, map_one, map_pow]
  rw [show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by ring, pow_add, pow_add, pow_mul, pow_mul, h3,
    one_pow, one_pow]
  linear_combination hw

end SecR1

section Statements

lemma C_int (c : ℤ) : (C c : ℤ[X]) = (c : ℤ[X]) := by
  simpa using (Polynomial.C_eq_intCast (R := ℤ) c)

lemma Φ3_ne_zero : Φ3 ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp at this

lemma natDegree_Φ3 : Φ3.natDegree = 2 := by
  unfold Φ3; compute_degree!

lemma not_Φ3_dvd_C_mul_X_pow {c : ℤ} (hc : c ≠ 0) (n : ℕ) (hn : n < 2) :
    ¬ Φ3 ∣ C c * X ^ n := by
  intro h
  have := natDegree_le_of_dvd h (by simp [hc])
  rw [natDegree_Φ3, natDegree_C_mul_X_pow n c hc] at this
  omega

lemma conj1_B' (k : ℕ) : Φ3 ^ 2 ∣ P (3 * k + 1) - Φ3 * C (S k) := by
  rw [dvd_iff_mk, map_sub, map_mul, (main2 k).1, π2_C]
  simp only [Φ3, map_add, map_one, map_pow]
  ring

lemma conj1_A' (k : ℕ) :
    Φ3 ^ 2 ∣ P (3 * k + 3) - C ((-2) ^ k) * (C (T (k + 1)) * (1 - X ^ 3) - 2) := by
  rw [dvd_iff_mk, map_sub, map_mul, (main2 k).2.2, π2_C]
  simp only [map_sub, map_mul, map_one, map_pow, π2_C, map_ofNat]
  push_cast
  ring

lemma S_odd (k : ℕ) : Odd (S k) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_succ]
    exact ih.add_even ⟨(3 * k + 4) * (-1) * (-2) ^ k, by ring⟩

lemma S_closed (k : ℕ) : 3 * S k = (6 * k + 4) * (-2) ^ k - 1 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [S_succ]; push_cast
    linear_combination ih

lemma S_ne_zero (k : ℕ) : S k ≠ 0 := by
  intro h0
  have := Int.odd_iff.mp (S_odd k)
  rw [h0] at this
  norm_num at this

/-- `γ k` is the coefficient with `P(3k+2) ≡ γ_k q Φ₃² (mod Φ₃³)` -/
def γ : ℕ → ℤ
  | 0 => -2
  | k + 1 => γ k - (3 * k + 5) * S (k + 1)

lemma γ_closed (k : ℕ) :
    18 * γ k = 2 * (-36 * k ^ 2 - 72 * k - 28) * (-2) ^ k + 9 * k ^ 2 + 21 * k + 20 := by
  induction k with
  | zero => simp [γ]
  | succ k ih =>
    have hS := S_closed (k + 1)
    simp only [γ]
    push_cast at hS ⊢
    linear_combination ih - 6 * (3 * (k : ℤ) + 5) * hS

lemma γ_ne_zero (k : ℕ) : γ k ≠ 0 := by
  intro h0
  have h := γ_closed k
  rw [h0] at h
  have ht : 1 ≤ ((-2 : ℤ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact one_le_pow₀ (by norm_num)
  have hk : (0 : ℤ) ≤ k := by positivity
  have hab : (72 * (k : ℤ) ^ 2 + 144 * k + 56) * (-2) ^ k = 9 * (k : ℤ) ^ 2 + 21 * k + 20 := by
    linear_combination h
  have h1 : (9 * (k : ℤ) ^ 2 + 21 * k + 20) ^ 2
      = (72 * (k : ℤ) ^ 2 + 144 * k + 56) ^ 2 * ((-2 : ℤ) ^ k) ^ 2 := by
    rw [← hab]; ring
  have h2 : (72 * (k : ℤ) ^ 2 + 144 * k + 56) ^ 2
      ≤ (72 * (k : ℤ) ^ 2 + 144 * k + 56) ^ 2 * ((-2 : ℤ) ^ k) ^ 2 :=
    le_mul_of_one_le_right (sq_nonneg _) ht
  nlinarith

lemma γ_dvd (k : ℕ) : Φ3 ^ 3 ∣ P (3 * k + 2) - C (γ k) * X * Φ3 ^ 2 := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    rw [show 3 * 0 + 2 = 2 from rfl, P_two, show γ 0 = -2 from rfl, C_int]
    push_cast; ring
  | succ k ih =>
    obtain ⟨Z, hZ⟩ := ih
    obtain ⟨U, hU⟩ := A_three_mul_add_two (k + 1)
    obtain ⟨Tt, hT⟩ := B_three_mul_add_two (k + 1)
    obtain ⟨V, hV⟩ := conj1_B' (k + 1)
    simp only [C_int] at hZ hU hV ⊢
    push_cast at hZ hU hV ⊢
    refine ⟨(S (k + 1) : ℤ[X]) * U - (γ k : ℤ[X]) * Tt * X - 3 * (k : ℤ[X]) * V * X - Tt * X ^ 2 * Z
      - Tt * X * Z - Tt * Z + U * V * X ^ 2 + U * V * X + U * V - 5 * V * X + Z, ?_⟩
    rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, P_rec,
      show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring]
    simp only [γ]
    push_cast
    linear_combination (P (3 * (k + 1) + 1)) * hU
      + (Φ3 ^ 2 * U - (3 * ((k : ℤ[X]) + 1) + 2) * X * Φ3) * hV
      - (P (3 * k + 2)) * hT - (Φ3 * Tt - 1) * hZ

/-! ### Main statements -/

/-- Theorem 1 of the source. -/
theorem theorem1 (k : ℕ) :
    Φ3 ∣ P (3 * k + 1) ∧ Φ3 ^ 2 ∣ P (3 * k + 2) ∧ Φ3 ∣ P (3 * k) - C ((-2) ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · have := dvd_add ((dvd_pow_self Φ3 two_ne_zero).trans (conj1_B' k)) (dvd_mul_right Φ3 (C (S k)))
    simpa using this
  · rw [dvd_iff_mk]; exact (main2 k).2.1
  · rcases k with _ | j
    · simp [P_zero]
    · have h1 := (dvd_pow_self Φ3 two_ne_zero).trans (conj1_A' j)
      have h2 : Φ3 ∣ C ((-2) ^ j) * C (T (j + 1)) * (1 - X ^ 3) :=
        ⟨-(C ((-2) ^ j) * C (T (j + 1)) * (X - 1)), by unfold Φ3; ring⟩
      convert dvd_add h1 h2 using 1
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, pow_succ, C_mul]
      simp only [map_neg, map_ofNat]
      ring

/-- Conjecture 1, the formula for `N = 3k` (`k ≥ 1`). -/
theorem conjecture1_three_mul (k : ℕ) (hk : 1 ≤ k) :
    Φ3 ^ 2 ∣ P (3 * k) - C ((-2) ^ (k - 1)) * (C (3 * ((k + 1).choose 2 : ℤ)) * (1 - X ^ 3) - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 3 * (j + 1) = 3 * j + 3 by ring, show j + 1 - 1 = j by omega]
  exact conj1_A' j

/-- Conjecture 1, the formula for `N = 3k + 1`. -/
theorem conjecture1_three_mul_add_one (k : ℕ) :
    Φ3 ^ 2 ∣ P (3 * k + 1) - Φ3 * C (∑ j ∈ Finset.range (k + 1), (3 * j + 1 : ℤ) * (-2) ^ j) :=
  conj1_B' k

/-- Conjecture 1, strictness: `Φ₃ ∥ P_{3k+1}` and `Φ₃² ∥ P_{3k+2}`. -/
theorem conjecture1_strict (k : ℕ) : ¬ Φ3 ^ 2 ∣ P (3 * k + 1) ∧ ¬ Φ3 ^ 3 ∣ P (3 * k + 2) := by
  constructor
  · intro h
    have h1 : Φ3 * Φ3 ∣ Φ3 * C (S k) := by
      have := dvd_sub h (conj1_B' k)
      rw [sq] at this
      simpa using this
    have h2 : Φ3 ∣ C (S k) * X ^ 0 := by
      simpa using (mul_dvd_mul_iff_left Φ3_ne_zero).mp h1
    exact not_Φ3_dvd_C_mul_X_pow (S_ne_zero k) 0 (by norm_num) h2
  · intro h
    have h1 : Φ3 ^ 2 * Φ3 ∣ Φ3 ^ 2 * (C (γ k) * X ^ 1) := by
      have := dvd_sub h (γ_dvd k)
      rw [show Φ3 ^ 3 = Φ3 ^ 2 * Φ3 by ring] at this
      convert this using 1; ring
    exact not_Φ3_dvd_C_mul_X_pow (γ_ne_zero k) 1 (by norm_num)
      ((mul_dvd_mul_iff_left (pow_ne_zero 2 Φ3_ne_zero)).mp h1)

lemma not_Φ3_dvd_of_natDegree_lt {p : ℤ[X]} (hp : p ≠ 0) (h : p.natDegree < 2) : ¬ Φ3 ∣ p := by
  intro hd
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_Φ3] at this
  omega

lemma T_pos (k : ℕ) : 0 < T (k + 1) := by
  rw [T]
  have : 0 < (k + 1 + 1).choose 2 := Nat.choose_pos (by omega)
  positivity

/-- Conjecture 1, strictness of the third divisibility of Theorem 1 (false for `k = 0`). -/
theorem conjecture1_strict_three_mul (k : ℕ) (hk : 1 ≤ k) : ¬ Φ3 ^ 2 ∣ P (3 * k) - C ((-2) ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 3 * (j + 1) = 3 * j + 3 by ring]
  intro h
  have h1 := dvd_sub h (conj1_A' j)
  have e : (P (3 * j + 3) - C ((-2) ^ (j + 1))) -
      (P (3 * j + 3) - C ((-2) ^ j) * (C (T (j + 1)) * (1 - X ^ 3) - 2))
      = Φ3 * (C (-((-2) ^ j * T (j + 1))) * (X - 1)) := by
    simp only [C_int, Φ3]; push_cast; ring
  rw [e, sq] at h1
  have h2 := (mul_dvd_mul_iff_left Φ3_ne_zero).mp h1
  have hc : -((-2 : ℤ) ^ j * T (j + 1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (T_pos j).ne')
  refine not_Φ3_dvd_of_natDegree_lt ?_ ?_ h2
  · exact mul_ne_zero (C_ne_zero.mpr hc) (by simpa using X_sub_C_ne_zero (1 : ℤ))
  · have : (C (-((-2 : ℤ) ^ j * T (j + 1))) * (X - 1)).natDegree ≤ 1 := by compute_degree
    omega

end Statements

end INT20A78
