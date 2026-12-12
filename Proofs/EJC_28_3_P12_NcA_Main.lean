import Proofs.EJC_28_3_P12_NcA_BpBridge
import Proofs.EJC_28_3_P12_NcA_Base2
import Proofs.EJC_28_3_P12_NcA_Chain
import Proofs.EJC_28_3_P12_NcA_Recur

/-!
# r31 NcA 主定理（定理 H）：`j` 归纳组装

对 `j` 归纳（与 `sc_pow_zero_digit` 在 M7.lean 的组装方式相同：
`r = b * q + d` 拆分、`induction j generalizing r`）：
- 底块 `j = 0`：`nc_base_sc`（Base2，§3.4 的
  `sc (L b 0 M R k a0) = baseH b M R k a0`）；
- `R ≠ 0` 步：`nc_sc_step_ne`（Chain，§4）加 `nc_scH_succ_ne`（Recur），
  两处 `+1` 与 `scH` 的 `j` 项平移抵消；
- `R = 0` 步：`nc_sc_step_zero`（Chain，§5）加 `nc_scH_succ_zero`（Recur），
  两处 `epsH` 顶项逐字相同直接抵消。

主定理陈述与冻结件 `.scratch/r31-nc-aligned/stmt-frozen.lean` 逐字相同
（比对脚本 `bp_compare.py`，输出记入 `blueprint.md` §7）。
本文件不含任何占位符；仅依赖骨架引理（其未完证部分透传计入各文件）。
-/

namespace EJC28P12

theorem sc_nc_aligned_zero_digit (b M R k j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b)
    (hB : bPart b k ∣ b) (hr : r < k * b ^ j) :
    sc (L b 0 M R (k * b ^ j) r) = scH b M R k j r := by
  induction j generalizing r with
  | zero =>
    have hr0 : r < k := by simpa using hr
    have hbase : sc (L b 0 M R k r) = baseH b M R k r :=
      nc_base_sc b M R k r hb hM hR hk hbk hgcd hB hr0
    have hscH : scH b M R k 0 r = baseH b M R k r := by
      unfold scH
      simp
    rw [hscH]
    simpa using hbase
  | succ j ih =>
    have hb0 : 0 < b := by omega
    have hmod : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
    have hrq : r / b < k * b ^ j := by
      rw [Nat.div_lt_iff_lt_mul hb0, ← hmod]
      exact hr
    have ihq := ih (r / b) hrq
    by_cases hR0 : R = 0
    · subst hR0
      rw [nc_sc_step_zero b M k j r hb hM hk hbk hgcd hB hr,
        nc_scH_succ_zero b M k j r, ihq]
    · rw [nc_sc_step_ne b M R k j r hb hM hR hk hr hR0,
        nc_scH_succ_ne b M R k j r hR0, ihq]

end EJC28P12
