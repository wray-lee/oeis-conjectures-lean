import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_GenM_Base2
import Proofs.EJC_28_3_P12_GenM_Chain
import Proofs.EJC_28_3_P12_GenM_Recur

/-!
# r30 GenM 主定理（定理 G）：`j` 归纳组装

对 `j` 归纳（与 `sc_pow_zero_digit` 在 M7.lean 的组装方式相同：
`r = b * q + d` 拆分、`induction j generalizing r`）：
- 底块 `j = 0`：`bp_base_sc`（Base2，§3 的 `sc (L b 0 M R k a0)`）；
- `R ≠ 0` 步：`bp_sc_step_ne`（Chain）加 `bp_extraG_succ_ne`（Recur）；
- `R = 0` 步：`bp_sc_step_zero`（Chain）加 `bp_extraG_succ_zero`（Recur），
  两处附加项逐字相同直接抵消。
主定理陈述与冻结件 `.scratch/r30-general-m/stmt-frozen.lean` 逐字相同；
全部依赖已证完；`#print axioms` 只列 propext、Classical.choice、Quot.sound。
-/

namespace EJC28P12

theorem sc_general_zero_digit (b M R k j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hr : r < k * b ^ j) :
    sc (L b 0 M R (k * b ^ j) r) =
      k * M + (Nat.digits b (k * b ^ j)).length + extraG b M R k j r := by
  induction j generalizing r with
  | zero =>
    have hr0 : r < k := by simpa using hr
    simpa using bp_base_sc b M R k r hb hM hR hk hkb hr0
  | succ j ih =>
    have hb0 : 0 < b := by omega
    have hmod : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
    have hrq : r / b < k * b ^ j := by
      rw [Nat.div_lt_iff_lt_mul hb0, ← hmod]
      exact hr
    have ihq := ih (r / b) hrq
    have hlen : (Nat.digits b (k * b ^ (j + 1))).length =
        (Nat.digits b (k * b ^ j)).length + 1 := by
      rw [bp_digits_length_mul_pow b k (j + 1) hb hk,
        bp_digits_length_mul_pow b k j hb hk]
      omega
    by_cases hR0 : R = 0
    · subst hR0
      rw [bp_sc_step_zero b M k j r hb hM hk hkb hr,
        bp_extraG_succ_zero b M k j r hb hk, ihq, hlen]
      omega
    · rw [bp_sc_step_ne b M R k j r hb hM hR hk hkb hr hR0,
        bp_extraG_succ_ne b M R k j r hR0 hb hk, ihq, hlen]
      omega

end EJC28P12
