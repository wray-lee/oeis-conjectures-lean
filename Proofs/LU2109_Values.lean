import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Proofs.LU2109_Defs

/-!
# LU2109 数值与反例（S1）

数值与反例陈述逐字照冻结稿；冻结稿里 `example` 的 sanity 改为具名引理便于复核。
-/

namespace LU2109

lemma h_two : h 2 = -1 := by norm_num [h, t, s2, Nat.digits_def']
lemma h_three : h 3 = 0 := by norm_num [h, t, s2, Nat.digits_def']
lemma h_five : h 5 = -1 := by norm_num [h, t, s2, Nat.digits_def']
lemma h_ten : h 10 = -5 := by norm_num [h, t, s2, Nat.digits_def']
lemma h_29 : h 29 = -45 := by
  norm_num [h, t, s2, Nat.digits_def']

theorem conjecture_5_2_second_counterexample :
    ¬ (h (2 * (2 ^ (2 * 2 - 1) - 3)) ≡
      -2 [ZMOD h (2 ^ (2 * 2 + 1) - 3)]) := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

theorem B_pointwise_counterexample :
    ¬ ((2 / 7 : ℚ) * |h (2 ^ 0 * 2 + 0)| ≤ |h (2 ^ 0 * 2 + 0 + 1)|) := by
  norm_num [h, t, s2, Nat.digits_def']

lemma sanity_small : h 0 = 0 ∧ h 1 = 1 ∧ h 2 = -1 ∧ h 3 = 0 ∧ h 5 = -1 := by
  norm_num [h, t, s2, Nat.digits_def']

-- 非平凡 C sanity：e=4 偶分支（h13=5，h26=-45）；e=5 奇分支（h29=-45，h58=-4457）。
lemma sanity_even : h 26 ≡ 0 [ZMOD h 13] := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

lemma sanity_odd : h 58 ≡ -2 [ZMOD h 29] := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

lemma sanity_not_ten : ¬ (h 10 ≡ -2 [ZMOD h 29]) := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

lemma sanity_even_not : ¬ (h 26 ≡ -2 [ZMOD h 13]) := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

lemma sanity_odd_not : ¬ (h 58 ≡ 0 [ZMOD h 29]) := by
  norm_num [h, t, s2, Nat.digits_def', Int.ModEq]

lemma sanity_B_small : ¬ ((2 / 7 : ℚ) * |h 2| ≤ |h 3|) := by
  norm_num [h, t, s2, Nat.digits_def']

end LU2109
