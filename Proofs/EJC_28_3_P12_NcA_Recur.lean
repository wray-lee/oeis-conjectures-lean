import Proofs.EJC_28_3_P12_NcA_BpBridge
import Proofs.EJC_28_3_P12_GenM_Bridge
import Mathlib.Data.Finset.Sum

/-!
# r31 NcA：`scH` 递推（纯组合，不涉及 DFA）

纸面：proof.md §4、§5.4、§6。设 `r < k*b^(j+1)`、`q = r/b`：
- `R ≠ 0`：`scH (j+1) r = scH j q + 1`
  （`r / b^(j+1) = q / b^j`，`baseH` 项不变、`j` 项 +1）；
- `R = 0`：`scH (j+1) r = scH j q + 1 + epsH (j+1) r (j+1)`
  （`t ≤ j-1` 链项与 `epsH j q (t+1)` 逐项相同；新增 `t = j` 项是
  `m0 = k*b^j`、`ri = r` 的那一步）。

本文件是纯算术递推：`epsH` 的 `ri` 在 `r/b^(j+1-i)` 与 `q/b^(j-i)` 间平移
（`Nat.div_div_eq_div_mul`），`m0` 分量不变。难度 S。Chain 的
`nc_sc_step_zero` 给出 `sc` 步的同形递推，两附加项在 Main 组装时抵消。
-/

namespace EJC28P12

/-- `r / b^(j+1) = (r/b) / b^j`（`Nat.div_div_eq_div_mul` 加 `pow_succ`）。
`nc_scH_succ_ne` / `nc_scH_succ_zero` 共用。 -/
lemma nc_div_pow_succ (b j r : ℕ) : r / b ^ (j + 1) = (r / b) / b ^ j := by
  rw [pow_succ, mul_comm (b ^ j) b, Nat.div_div_eq_div_mul]

/-- `R ≠ 0` 时 `scH` 递推。纸面 §4（L1047–1052）。难度 S（已真证）。 -/
lemma nc_scH_succ_ne (b M R k j r : ℕ)
    (hR : R ≠ 0) :
    scH b M R k (j + 1) r = scH b M R k j (r / b) + 1 := by
  have ha0 := nc_div_pow_succ b j r
  unfold scH
  rw [ha0]
  simp only [hR, ↓reduceIte]
  omega

/-- `R = 0` 时 `scH` 递推（命题 5.4 桥的算术半，L1254–1260）。
新增链项 `epsH b M k (j+1) r (j+1)`：`ri = r / b^0 = r`、`m0 = k*b^j`。
难度 S（已真证，Finset 求和剥顶项）。 -/
lemma nc_scH_succ_zero (b M k j r : ℕ) :
    scH b M 0 k (j + 1) r =
      scH b M 0 k j (r / b) + 1 + epsH b M k (j + 1) r (j + 1) := by
  have ha0 := nc_div_pow_succ b j r
  have hterm : ∀ t ∈ Finset.range j,
      epsH b M k (j + 1) r (t + 1) = epsH b M k j (r / b) (t + 1) := by
    intro t ht
    have htj : t < j := Finset.mem_range.mp ht
    unfold epsH
    have e1 : r / b ^ (j + 1 - (t + 1)) = (r / b) / b ^ (j - (t + 1)) := by
      have h1 : j + 1 - (t + 1) = j - t := by omega
      rw [h1]
      have h2 : j - t = (j - (t + 1)) + 1 := by omega
      rw [h2, pow_succ, Nat.div_div_eq_div_mul, mul_comm]
    have e2 : j + 1 - (t + 1) = j - t := by omega
    rw [e1]
  unfold scH
  rw [ha0]
  simp only [↓reduceIte]
  rw [scH_chain_eq_sum, scH_chain_eq_sum]
  rw [Finset.sum_range_succ]
  have hsum : ∑ t ∈ Finset.range j, epsH b M k (j + 1) r (t + 1) =
      ∑ t ∈ Finset.range j, epsH b M k j (r / b) (t + 1) :=
    Finset.sum_congr rfl fun t ht => hterm t ht
  rw [hsum]
  omega

/-- 链和的剥顶项形式（`nc_scH_succ_zero` 的求和核）：`∑_{t<j+1} epsH (j+1) r (t+1)
= (∑_{t<j} epsH j (r/b) (t+1)) + epsH (j+1) r (j+1)`。纯求和恒等，难度 S。 -/
lemma nc_chain_succ (b M k j r : ℕ) :
    ∑ t ∈ Finset.range (j + 1), epsH b M k (j + 1) r (t + 1) =
      (∑ t ∈ Finset.range j, epsH b M k j (r / b) (t + 1)) +
        epsH b M k (j + 1) r (j + 1) := by
  rw [Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have htj : t < j := Finset.mem_range.mp ht
  unfold epsH
  have e1 : r / b ^ (j + 1 - (t + 1)) = (r / b) / b ^ (j - (t + 1)) := by
    have h1 : j + 1 - (t + 1) = j - t := by omega
    rw [h1]
    have h2 : j - t = (j - (t + 1)) + 1 := by omega
    rw [h2, pow_succ, Nat.div_div_eq_div_mul, mul_comm]
  rw [e1]

/-- 顶项 `epsH (j+1) r (j+1)` 的展开：`ri = r`、`m0 = k*b^j`，
即命题 5.1–5.3 与 `epsH` 定义（Stmt L116–128）的判据本条。难度 S（已真证）。 -/
lemma nc_epsH_top (b M k j r : ℕ) :
    epsH b M k (j + 1) r (j + 1) =
      (if (decide (0 < r) && decide (r < k * b ^ j) &&
          ((match stairH b r (k * b ^ j) with
            | some s => decide (s % M ≠ M - 1)
            | none => false) ||
            decide (r = k / b))) then 1 else 0) := by
  unfold epsH
  simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.add_sub_cancel]
  rfl

end EJC28P12
