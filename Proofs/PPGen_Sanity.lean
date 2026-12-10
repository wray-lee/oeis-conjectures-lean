import Proofs.PPGen_Main
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# r25 genm 阶段 2C：Sanity 小检查（冻结稿 Sanity 段原样搬入）

冻结稿 `GenM-stmt-frozen.lean` 的 6 条检查（3 条 `GenHyp` 算术、2 条窗口长度、
1 条 presenter `δ 0 = id`）逐字搬入本模块，全部用 `decide`/`simp` 证明，
不用 `native_decide`。`digitSumPres`/`digitSumDelta` 为冻结稿必要性段定义，
sanity 只用前者。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-! ## 必要性（proof.md §2.4）：数字和 presenter -/

/-- 数字和 presenter 的字母作用：`δ d` 为 `Fin (b-1)` 上移位 `d` 次。
`d = 0` 时是恒等，故 `δ 0 = 1` 成立（`b = 2` 时 `b - 1 = 1`，状态空间退化为单点）。 -/
def digitSumPres (b d : ℕ) : Equiv.Perm (Fin (b - 1)) :=
  (finRotate (b - 1)) ^ d

/-- 数字和 presenter 的完整四元组（§2.4 构造，`F = {0}`、`c0 = 0`）。 -/
def digitSumDelta (b : ℕ) : ℕ → Equiv.Perm (Fin (b - 1)) :=
  fun d => digitSumPres b d

/-! ## Sanity（不用 native_decide） -/

/-- 算术 sanity 1：`b = 6`、`m0 = 4` 时不满足 `GenHyp`（`gcd(4,6)=2`，`K1 = 2`，`gcd(2,6)=2 ≠ 1`）。 -/
theorem sanity_not_genhyp_6_4 : ¬ GenHyp 4 6 := by decide

/-- 算术 sanity 2：`b = 36`、`m0 = 12` 时满足 `GenHyp`（`gcd(12,36)=12`，`K1 = 1`，`gcd(1,36)=1`）。 -/
theorem sanity_genhyp_36_12 : GenHyp 12 36 := by decide

/-- 算术 sanity 3：`b = 36`、`m0 = 18` 时满足 `GenHyp`（`gcd(18,36)=18`，`K1 = 1`）。 -/
theorem sanity_genhyp_36_18 : GenHyp 18 36 := by decide

/-- 窗口 sanity：`b = 36`、`m0 = 12`、`β = 0` 时 `g_0(d) = ⌊d/12⌋` 取 `0,1,2`，窗口长度为 3。 -/
theorem sanity_genwindow_36_12 :
    (genWindow 36 12 0 (by decide)).U - (genWindow 36 12 0 (by decide)).L = 3 := by
  decide

/-- 窗口 sanity：`b = 36`、`m0 = 32`、`β = 0` 时 `g_0(d) = ⌊d/32⌋` 取 `0,1`，窗口长度为 2。 -/
theorem sanity_genwindow_36_32 :
    (genWindow 36 32 0 (by decide)).U - (genWindow 36 32 0 (by decide)).L = 2 := by
  decide

/-- 必要性 presenter sanity：`b = 10`、`d = 0` 时 `digitSumPres 10 0 = 1`（`δ 0 = id`）。 -/
theorem sanity_digitSumPres_zero : digitSumPres 10 0 = 1 := by
  simp [digitSumPres]

#print axioms sanity_not_genhyp_6_4
#print axioms sanity_genhyp_36_12
#print axioms sanity_genhyp_36_18
#print axioms sanity_genwindow_36_12
#print axioms sanity_genwindow_36_32
#print axioms sanity_digitSumPres_zero

end PPSpec
