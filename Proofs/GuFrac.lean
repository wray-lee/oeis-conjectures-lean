import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Antidiagonal log-concavity for a continued fraction with decreasing coefficients

`fr d m k` satisfies `fr d 0 k = 1`, `fr d (m + 1) 0 = 0` and
`fr d (m + 1) (k + 1) = fr d (m + 1) k + d k * fr d m (k + 2)`.
-/

namespace GammaULC
open Finset

/-- The array attached to the coefficients `d`. -/
noncomputable def fr (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, k => ∑ j ∈ range k, d j * fr d m (j + 2)

variable {d : ℕ → ℝ}

theorem fr_succ (m k : ℕ) : fr d (m + 1) (k + 1) = fr d (m + 1) k + d k * fr d m (k + 2) := by
  simp only [fr, sum_range_succ]

theorem fr_zero (m : ℕ) : fr d (m + 1) 0 = 0 := by simp [fr]

theorem fr_nonneg (hd : ∀ j, 0 < d j) (m k : ℕ) : 0 ≤ fr d m k := by
  induction m generalizing k with
  | zero => simp [fr]
  | succ m ih => exact sum_nonneg fun j _ => mul_nonneg (hd j).le (ih _)

theorem fr_pos (hd : ∀ j, 0 < d j) (m k : ℕ) : 0 < fr d m (k + 1) := by
  induction m generalizing k with
  | zero => simp [fr]
  | succ m ih =>
    rw [fr_succ]
    exact add_pos_of_nonneg_of_pos (fr_nonneg hd _ _) (mul_pos (hd k) (ih (k + 1)))

theorem fr_mono (hd : ∀ j, 0 < d j) (m : ℕ) {i k : ℕ} (h : i ≤ k) : fr d m i ≤ fr d m k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rcases m with _ | m
    · simp [fr]
    · rw [fr_succ]; linarith [mul_nonneg (hd k).le (fr_nonneg hd m (k + 2))]

/-- Rows `L ≤ M`, columns `i ≤ k`: the two by two minors are nonnegative. -/
theorem fr_minor (hd : ∀ j, 0 < d j) (L : ℕ) : ∀ M i k, L ≤ M → i ≤ k →
    fr d M i * fr d L k ≤ fr d L i * fr d M k := by
  induction L with
  | zero =>
    intro M i k _ hik
    simp only [fr, mul_one, one_mul]
    exact fr_mono hd M hik
  | succ L ih =>
    intro M i k hM hik
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    induction k, hik using Nat.le_induction with
    | base => exact le_of_eq (mul_comm _ _)
    | succ k hik ihk =>
      rw [fr_succ, fr_succ]
      have h : fr d (M + 1) i * fr d L (k + 2) ≤ fr d (L + 1) i * fr d M (k + 2) := by
        simp only [fr, sum_mul]
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.1 hj
        have := mul_le_mul_of_nonneg_left (ih M (j + 2) (k + 2) (by omega) (by omega)) (hd j).le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h (hd k).le
      linarith

theorem fr_step (hd : ∀ j, 0 < d j) (m k : ℕ) :
    fr d (m + 2) k * fr d m (k + 1) ≤ fr d (m + 1) k * fr d (m + 1) (k + 1) := by
  rw [show fr d (m + 2) k = ∑ j ∈ range k, d j * fr d (m + 1) (j + 2) from rfl,
    show fr d (m + 1) k = ∑ j ∈ range k, d j * fr d m (j + 2) from rfl, sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  have := mul_le_mul_of_nonneg_left
    (fr_minor hd m (m + 1) (j + 2) (k + 1) (by omega) (by omega)) (hd j).le
  linarith

/-- **Theorem C.**  For positive decreasing `d` the array is log-concave along antidiagonals. -/
theorem fr_antidiag (hd : ∀ j, 0 < d j) (hm : ∀ j, d (j + 1) ≤ d j) (m : ℕ) : ∀ k,
    fr d (m + 2) k * fr d m (k + 2) ≤ fr d (m + 1) (k + 1) ^ 2 := by
  induction m with
  | zero =>
    intro k
    have h := fr_step hd 0 k
    have h1 := fr_succ (d := d) 0 k
    have p := mul_nonneg (hd k).le (fr_nonneg hd (0 + 1) (k + 1))
    simp only [fr, mul_one] at h ⊢
    simp only [fr, mul_one] at h1 p
    have e : (∑ j ∈ range (k + 1), d j) ^ 2
        = (∑ j ∈ range k, d j) * (∑ j ∈ range (k + 1), d j)
          + d k * ∑ j ∈ range (k + 1), d j := by
      rw [sq]; nth_rewrite 1 [h1]; ring
    linarith
  | succ m ih =>
    intro k
    rcases k with _ | k
    · rw [show fr d (m + 1 + 2) 0 = 0 from fr_zero _, zero_mul]; positivity
    set U := fr d (m + 1 + 1) (k + 1 + 1) with hU
    set W := fr d (m + 1) (k + 1 + 2) with hW
    set A := fr d (m + 1 + 2) (k + 1) with hA
    set Q := fr d (m + 1 + 1) (k + 1) with hQ
    set Z := fr d m (k + 1 + 1 + 2) with hZ
    set Y := fr d (m + 1) (k + 1 + 1) with hY
    have e1 : U = Q + d (k + 1) * W := fr_succ _ _
    have e2 : W = Y + d (k + 1 + 1) * Z := fr_succ _ _
    have hJ : A * Y ≤ Q * U := fr_step hd (m + 1) (k + 1)
    have hI : U * Z ≤ W ^ 2 := ih (k + 1 + 1)
    have hQ0 : 0 < Q := fr_pos hd _ _
    have hU0 : 0 ≤ U := fr_nonneg hd _ _
    have hW0 : 0 ≤ W := fr_nonneg hd _ _
    have hA0 : 0 ≤ A := fr_nonneg hd _ _
    have hdk := hm (k + 1)
    have h1 := mul_le_mul_of_nonneg_left hI (mul_nonneg (hd (k + 1 + 1)).le hA0)
    have h2 := mul_le_mul_of_nonneg_right hdk (mul_nonneg hA0 (sq_nonneg W))
    have h3 := mul_le_mul_of_nonneg_left hJ hU0
    have key : 0 ≤ Q * (U ^ 2 - A * W) := by
      have : Q * (U ^ 2 - A * W) = U * (U ^ 2 - A * W) - d (k + 1) * W * (U ^ 2 - A * W) := by
        rw [e1]; ring
      have h4 : U * (U ^ 2 - A * W)
          = U * (Q * U - A * Y) + d (k + 1) * U ^ 2 * W - d (k + 1 + 1) * A * (U * Z) := by
        have : U ^ 2 - A * W = Q * U + d (k + 1) * U * W - A * (Y + d (k + 1 + 1) * Z) := by
          rw [← e2, sq]; nth_rewrite 1 [e1]; ring
        rw [this]; ring
      rw [this, h4]
      linarith
    have := nonneg_of_mul_nonneg_right key hQ0
    linarith

end GammaULC
