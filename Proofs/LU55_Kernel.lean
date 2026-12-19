import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# LU55 通用引理：LSB 自动机读出序列的 2-kernel 有限

对应任务第 (4) 层。本文件全部证完：LSB 方向的通用 kernel 引理是纯组合
论证。

设 `step : S → Bool → S`、`out : S → ℕ`、`init : S`，对 `n` 的 LSB-first
展开 `run n = List.foldl step init (Nat.digits 2 n)`，序列 `seq n = out (run n)`。
则对任意 `e c`（`c < 2^e`），`fun n => seq (2^e * n + c)` 只依赖于初始状态
`padRun e c`（从 `init` 读完 `c` 的低 `e` 位、含高位补零之后的状态）
与它之上追加的 `n` 的位：

  seq (2^e * n + c) = out (foldl step (padRun e c) (digits 2 n))   (c < 2^e, n ≠ 0)

证明要点：`2^e * n + c` 的 LSB 展开 = `c` 补零到 `e` 位后的位 ++ `n` 的位
（`n ≥ 1` 时；`n = 0` 时 LHS = `bits c`，补零尾被 `Nat.digits` 截断，
这正是旧蓝图陈述为假的根源，见下方 `bits_append_mul_add` 的 `n ≠ 0` 前提）。
前 `e` 位把自动机从 `init` 带到 `padRun e c`。

于是 kernel 元在 `n ≥ 1` 处由初态 `padRun e c` 的函数决定，在 `n = 0` 处取
`seq c`；`seqOf_kernel_eq_update` 把每个 kernel 元写成 padRun 函数的单点
修改，初态取遍有限状态集 `S × S`，故 kernel 有限：`Set.Finite` 由
`Set.finite_range` 与 `Set.Finite.subset` 得到。

来源: proof.txt §5 (kernel 元 = 状态函数) + Allouche-Shallit Thm 6.6.2 的 LSB 方向。
-/

namespace LU55Kernel

open Nat in
/-- n 的 binary 展开（little-endian，即 `Nat.digits 2 n`）。 -/
def bits (n : ℕ) : List Bool := (Nat.digits 2 n).map (fun d => d != 0)

/-- 从状态 st 读入 n 的 LSB 位序列后的状态。 -/
def runFrom {S : Type*} (step : S → Bool → S) (st : S) (n : ℕ) : S :=
  (bits n).foldl step st

/-- 从初态读 n 的全部位。 -/
def run {S : Type*} (step : S → Bool → S) (init : S) (n : ℕ) : S :=
  runFrom step init n

/-- LSB 自动机读出的序列。 -/
def seqOf {S : Type*} (step : S → Bool → S) (init : S) (out : S → ℕ) (n : ℕ) : ℕ :=
  out (run step init n)

/-- pad：把长度 < e 的位列表补 false 到长 e（低位侧的零填充）。 -/
def pad (e : Nat) (l : List Bool) : List Bool :=
  l ++ List.replicate (e - l.length) false

/-- 从初态读完 `c` 的低 `e` 位（含高位补零）后的状态：kernel 元的修正初态。 -/
def padRun {S : Type*} (step : S → Bool → S) (init : S) (e c : ℕ) : S :=
  (pad e (bits c)).foldl step init

theorem bits_length_le {n e : ℕ} (h : n < 2 ^ e) : (bits n).length ≤ e := by
  unfold bits
  rw [List.length_map]
  exact (Nat.digits_length_le_iff (by decide) n).mpr h
-- 来源: Nat.digits_length_le_iff; proof.txt 无直接行 (LSB 通用引理的工具引理)。

theorem map_ne_zero_replicate_false (k : ℕ) :
    (List.replicate k (0 : ℕ)).map (fun d => d != 0) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, ih, List.replicate_succ]
    rfl

theorem bits_append_mul_add {e c n : ℕ} (hc : c < 2 ^ e) (hn : n ≠ 0) :
    bits (2 ^ e * n + c) = pad e (bits c) ++ bits n := by
  have hlen : (Nat.digits 2 c).length ≤ e :=
    (Nat.digits_length_le_iff (by decide) c).mpr hc
  have h := Nat.digits_append_zeroes_append_digits (b := 2) (n := c)
    (k := e - (Nat.digits 2 c).length) (m := n) (by decide) (Nat.pos_of_ne_zero hn)
  rw [Nat.add_sub_cancel' hlen] at h
  unfold bits pad
  rw [add_comm (2 ^ e * n) c, ← h, List.map_append, List.map_append,
    map_ne_zero_replicate_false, List.length_map]
-- 来源: Nat.digits_append_zeroes_append_digits (低位 pad ++ 高位 digits);
-- n = 0 时须截断补零尾, 故须 n ≠ 0 前提 (审查报告 (3a) 的修复)。

theorem run_mul_add {S : Type*} (step : S → Bool → S) (init : S)
    {e c n : ℕ} (hc : c < 2 ^ e) (hn : n ≠ 0) :
    run step init (2 ^ e * n + c) = runFrom step (padRun step init e c) n := by
  unfold run runFrom padRun
  rw [bits_append_mul_add hc hn]
  exact List.foldl_append
-- 来源: bits_append_mul_add + List.foldl_append; 中间状态是读完 pad e (bits c)
-- 后的 padRun, 非旧蓝图的 runFrom c (审查报告 (3b) 的修复)。

theorem seqOf_mul_add {S : Type*} (step : S → Bool → S) (init : S) (out : S → ℕ)
    {e c n : ℕ} (hc : c < 2 ^ e) (hn : n ≠ 0) :
    seqOf step init out (2 ^ e * n + c) =
      out (runFrom step (padRun step init e c) n) := by
  unfold seqOf
  rw [run_mul_add step init hc hn]
-- 来源: run_mul_add 定义 unfold; 中间状态为 padRun (同上)。

/-- kernel 元的单点表示：n ≥ 1 处由 padRun 初态决定, n = 0 处取 seqOf c
    （n = 0 时 2^e * 0 + c = c, 不读补零尾）。 -/
theorem seqOf_kernel_eq_update {S : Type*} (step : S → Bool → S) (init : S)
    (out : S → ℕ) {e c : ℕ} (hc : c < 2 ^ e) :
    (fun n => seqOf step init out (2 ^ e * n + c)) =
      Function.update (fun n => out (runFrom step (padRun step init e c) n))
        0 (seqOf step init out c) := by
  funext n
  by_cases hn : n = 0
  · subst hn
    simp [Function.update_self]
  · rw [Function.update_of_ne hn]
    exact seqOf_mul_add step init out hc hn

/-- 收尾定理：LSB 自动机序列的 2-kernel 有限（状态空间有限时）。 -/
theorem kernel_finite {S : Type*} [Finite S] (step : S → Bool → S) (init : S)
    (out : S → ℕ) :
    Set.Finite {f : ℕ → ℕ | ∃ e c : ℕ, c < 2 ^ e ∧
      f = fun n => seqOf step init out (2 ^ e * n + c)} := by
  apply Set.Finite.subset
    (s := Set.range (fun p : S × S =>
      Function.update (fun n => out (runFrom step p.1 n)) 0 (out p.2)))
  · exact Set.finite_range _
  · rintro f ⟨e, c, hc, rfl⟩
    refine ⟨(padRun step init e c, run step init c), ?_⟩
    rw [seqOf_kernel_eq_update step init out hc]
    rfl
-- 来源: proof.txt §5 (kernel 元 = 状态函数) + Allouche-Shallit Thm 6.6.2 的 LSB 方向;
-- 证明: 每个 kernel 元是 padRun 函数的单点修改 (n=0 处), 修改值由 run c 决定,
-- 初态对 (padRun, run c) 只取有限状态集 S × S。

end LU55Kernel
