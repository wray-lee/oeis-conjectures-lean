import Proofs.EJC_28_3_P12_NcI_Count
import Proofs.PPGen_Main
import Mathlib.Tactic

/-!
# r32 定理 I 主定理组装（`sc_nc_aligned_digit`）

路线：`L_eq_LP_δI` 换 presenter → `sc_gen_window_mul`（t = j，`δ 0 = 1`、
`MinimalPresenter`、`XP` 非空、`GenHyp`、参数系 `A1 = B`、`K1 = K0`）
→ `count_genGW`（NcI_Count）→ `scI` 展开 + `accP = 1`。
本文件主定理证明体只组装上述引理。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EJC28P12

open PPSpec
open GroupSC
open PermSC

/-- 定理 I（`stmt.py`、`proof.md` §1）：`2 ≤ b`、`0 < c < b`、`2 ≤ M`、
`R < M`、`0 < k`、`¬ b ∣ k`、`1 < Nat.gcd k b`、`bPart b k ∣ b`、
`r < k * b ^ j` 时，`sc (L b c M R (k * b ^ j) r) = scI b c M k j r`。
与冻结件 `stmt-frozen.lean` 逐字相同（脚本比对见 blueprint.md）。 -/
theorem sc_nc_aligned_digit (b c M R k j r : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b)
    (hB : bPart b k ∣ b) (hr : r < k * b ^ j) :
    sc (L b c M R (k * b ^ j) r) = scI b c M k j r := by
  haveI : NeZero M := ⟨by omega⟩
  have hb0 : 0 < b := by omega
  have hpowpos : 0 < b ^ j := pow_pos hb0 j
  have hmpos : 0 < k * b ^ j := Nat.mul_pos hk hpowpos
  have hmdiv : k * b ^ j / b ^ j = k := by
    rw [Nat.mul_comm k (b ^ j)]; exact Nat.mul_div_cancel_left k hpowpos
  have hm_eq : k * b ^ j = (k * b ^ j / b ^ j) * b ^ j := by
    rw [hmdiv]
  have hr0 : r / b ^ j < k := by
    rw [Nat.div_lt_iff_lt_mul hpowpos]
    calc r < k * b ^ j := hr
      _ = k * b ^ j := rfl
  have hL : L b c M R (k * b ^ j) r =
      LP b (δI b c M) 0 {(R : ZMod M)} (k * b ^ j) r := L_eq_LP_δI b c M R _ _ hR
  have hbk' : ¬ b ∣ k * b ^ j / b ^ j := by rw [hmdiv]; exact hbk
  have hgen' : GenHyp (k * b ^ j / b ^ j) b := by
    rw [hmdiv]; exact genHyp_of_bPart_dvd b k hb hk hB
  rw [hL]
  rw [sc_gen_window_mul b (k * b ^ j) r hb hmpos hr
    (δI b c M) 0 {(R : ZMod M)} (δI_zero b c M hc0)
    (minimal_δI b c M R hb hc0 hc hM)
    (XP_nonempty_δI b c M R hb hc0 hc hR)
    j hm_eq hbk' hgen']
  rw [hmdiv, accP_δI_eq_one b c M R hb hc0 hc hM hR]
  rw [count_genGW b c M R k (r / b ^ j) hb hc0 hc hM hR hk hbk hgcd hB hr0]
  unfold scI
  simp only [Nat.mul_one]

end EJC28P12
