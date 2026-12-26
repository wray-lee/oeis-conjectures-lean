import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A pointwise inequality that transports log-concavity through a gamma expansion

`shift w k = w (k - 1)`, with value `0` at `0`.  If three weight sequences satisfy the pointwise
inequality `hP` below, then `(∑ w' V) (∑ w'' V) ≤ (∑ w V) ^ 2` for every log-concave `V`.
-/

namespace GammaULC
open Finset

/-- The sequence `w` moved one step to the right. -/
def shift (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => w k

/-- Log-concavity without internal zeros, as the vanishing-free exchange inequality. -/
def Exch (V : ℕ → ℝ) : Prop := ∀ i j, i ≤ j → V i * V (j + 1) ≤ V (i + 1) * V j

theorem skeleton (w w' w'' V : ℕ → ℝ) (K : ℕ) (n c : ℝ) (hc : 0 ≤ c)
    (hV : ∀ k, 0 ≤ V k) (hE : Exch V) (hw : ∀ k, 0 ≤ w k) (hK : ∀ k, K ≤ k + 1 → w k = 0)
    (hn : ∀ i j, w i ≠ 0 → w j ≠ 0 → 0 < n - i - j + 1)
    (hP : ∀ i j, i < K → j < K →
      c * ((j - i + 1) * shift w i * w j / (n - i - j + 2)
        + (i - j + 1) * shift w j * w i / (n - i - j + 2))
        ≤ 2 * (w i * w j) - w' i * w'' j - w' j * w'' i) :
    (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
      ≤ (∑ k ∈ range K, w k * V k) ^ 2 := by
  set g : ℕ → ℕ → ℝ := fun i j => (j - i + 1) * shift w i * w j / (n - i - j + 2) with hg
  set f : ℕ → ℕ → ℝ := fun i j => w i * w j * (j - i) / (n - i - j + 1) with hf
  -- the shifted sum
  have hS : ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j
      = ∑ i ∈ range K, ∑ j ∈ range K, V (i + 1) * V j * f i j := by
    rcases K with _ | K
    · simp
    rw [sum_range_succ' (fun i => ∑ j ∈ range (K + 1), V i * V j * g i j),
      sum_range_succ (fun i => ∑ j ∈ range (K + 1), V (i + 1) * V j * f i j)]
    have h0 : ∑ j ∈ range (K + 1), V 0 * V j * g 0 j = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [hg, shift]
    have h1 : ∑ j ∈ range (K + 1), V (K + 1) * V j * f K j = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [hf, hK K le_rfl]
    rw [h0, h1]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hg, hf, shift]
    push_cast
    have e1 : (j : ℝ) - (i + 1) + 1 = j - i := by ring
    have e2 : n - ((i : ℝ) + 1) - j + 2 = n - i - j + 1 := by ring
    rw [e1, e2]
    ring
  have hS' : 0 ≤ ∑ i ∈ range K, ∑ j ∈ range K, V (i + 1) * V j * f i j := by
    have hsym : 2 * ∑ i ∈ range K, ∑ j ∈ range K, V (i + 1) * V j * f i j
        = ∑ i ∈ range K, ∑ j ∈ range K, (V (i + 1) * V j * f i j + V (j + 1) * V i * f j i) := by
      rw [two_mul]
      nth_rewrite 2 [sum_comm]
      simp only [← sum_add_distrib]
    have : 0 ≤ 2 * ∑ i ∈ range K, ∑ j ∈ range K, V (i + 1) * V j * f i j := by
      rw [hsym]
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      have hfs : f j i = - f i j := by
        simp only [hf]
        have : n - (j : ℝ) - i + 1 = n - i - j + 1 := by ring
        rw [this]; ring
      rw [hfs]
      by_cases hi : w i = 0
      · simp [hf, hi]
      by_cases hj : w j = 0
      · simp [hf, hj]
      have hd := hn i j hi hj
      have hq : 0 ≤ w i * w j / (n - i - j + 1) :=
        div_nonneg (mul_nonneg (hw i) (hw j)) hd.le
      have key : V (i + 1) * V j * f i j + V (j + 1) * V i * -f i j
          = w i * w j / (n - i - j + 1)
            * (((j : ℝ) - i) * (V (i + 1) * V j - V i * V (j + 1))) := by
        simp only [hf]; ring
      rw [key]
      refine mul_nonneg hq ?_
      rcases le_total i j with hij | hij
      · have h1 : (0 : ℝ) ≤ (j : ℝ) - i := by
          have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith
        exact mul_nonneg h1 (by linarith [hE i j hij])
      · have h1 : (j : ℝ) - i ≤ 0 := by
          have : (j : ℝ) ≤ i := by exact_mod_cast hij
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith [hE j i hij])
    linarith
  have hgs : ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g j i
      = ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hmain : c * (∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g i j
        + ∑ i ∈ range K, ∑ j ∈ range K, V i * V j * g j i)
      ≤ ∑ i ∈ range K, ∑ j ∈ range K,
        V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i) := by
    simp only [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have h := hP i j (mem_range.1 hi) (mem_range.1 hj)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg (hV i) (hV j))
    have e : g j i = (i - j + 1) * shift w j * w i / (n - i - j + 2) := by
      simp only [hg]
      have : n - (j : ℝ) - i + 2 = n - i - j + 2 := by ring
      rw [this]
    rw [e]
    calc _ = V i * V j * (c * ((j - i + 1) * shift w i * w j / (n - i - j + 2)
        + (i - j + 1) * shift w j * w i / (n - i - j + 2))) := by simp only [hg]; ring
      _ ≤ _ := h2
  have hexp : ∑ i ∈ range K, ∑ j ∈ range K,
        V i * V j * (2 * (w i * w j) - w' i * w'' j - w' j * w'' i)
      = 2 * ((∑ k ∈ range K, w k * V k) ^ 2
        - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)) := by
    have a1 : (∑ k ∈ range K, w k * V k) ^ 2
        = ∑ i ∈ range K, ∑ j ∈ range K, (w i * V i) * (w j * V j) := by
      rw [sq, sum_mul_sum]
    have a2 : (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
        = ∑ i ∈ range K, ∑ j ∈ range K, (w' i * V i) * (w'' j * V j) := by
      rw [sum_mul_sum]
    have a3 : (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
        = ∑ i ∈ range K, ∑ j ∈ range K, (w' j * V j) * (w'' i * V i) := by
      rw [a2, sum_comm]
    have : 2 * ((∑ k ∈ range K, w k * V k) ^ 2
        - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k))
        = 2 * (∑ k ∈ range K, w k * V k) ^ 2
          - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k)
          - (∑ k ∈ range K, w' k * V k) * (∑ k ∈ range K, w'' k * V k) := by ring
    rw [this, a1]
    nth_rewrite 1 [a2]
    rw [a3]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hexp, hgs, hS] at hmain
  have := mul_nonneg hc hS'
  linarith

end GammaULC
