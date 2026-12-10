import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# LU2109 定义（Lipka–Ulas 线，S1）

定义逐字照冻结稿 `LU-stmt-frozen.lean`（命名空间简化为 `LU2109`）。
原文：arXiv:2109.15243v1，Introduction 定义
  t_n = (-1)^{s_2(n)}，s_2(n) 是二进制展开中 1 的个数，
  h_0 = 0，h_1 = 1，h_n = t_n h_{n-1} + h_{n-2}。
-/

namespace LU2109

/-- 原文 `s_2(n)`：二进制展开（little-endian）各位之和。 -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- 原文 `t_n = (-1)^{s_2(n)}`。 -/
def t (n : ℕ) : ℤ := (-1 : ℤ) ^ s2 n

/-- 原文序列，严格采用 `h_0=0, h_1=1, h_n=t_n h_{n-1}+h_{n-2}`。 -/
def h : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t (n + 2) * h (n + 1) + h n

lemma s2_zero : s2 0 = 0 := by simp [s2]

lemma t_zero : t 0 = 1 := by simp [t, s2_zero]

lemma h_rec (n : ℕ) : h (n + 2) = t (n + 2) * h (n + 1) + h n := rfl

lemma h_zero : h 0 = 0 := rfl
lemma h_one : h 1 = 1 := rfl

end LU2109
