import Proofs.GroupSC_MultC
import Proofs.GroupSC_Int
import Proofs.EJC_28_3_P12_Long_M2

/-!
# GroupSC 第二阶段：乘底迭代（推论 C）与数字计数特例的乘底律

* `sc_LG_mul_base_step`：把定理 B（`GroupSC_MultC.sc_LG_mul_base`）用在
  `m' = m * b^(z-1)`、`r' = r / b`、`d0 = r % b` 上，得到从 `z` 层到 `z-1` 层的一步。
* `sc_LG_mul_pow`（推论 C）：对 `z` 归纳迭代上一步，每步多一个 `tCnt`。
* `sc_mul_base_of_group`：已发表乘底律。经 `GroupSC_Int.L_eq_LG_ind` 换到 `LG`，
  再由定理 B 加上 `tCnt = 1` 得到；不引用 `EJC28P12.sc_mul_base`。
  `tCnt = 1` 在这里不用一般计数：`phiInd` 时 `H = ⊤`（`Hgen_phiInd`），
  故 `U = {R}`，而 `Kstab` 的成员平移 `R` 须留在 `U` 中，所以 `K = ⊥`。

写法照旧 `EJC_28_3_P12_Long_M2` 的 `sc_mul_base_step`、`sc_mul_base_pow`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

section Stage2

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- 定理 B 的一步迭代形式：从 `z` 层降到 `z-1` 层，多一个 `tCnt`。 -/
theorem sc_LG_mul_base_step (b : ℕ) (φ : ℕ → G) (S : Set G) (m r z : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hz : 0 < z)
    (hr : r < m * b ^ z) :
    sc (LG b φ S (m * b ^ z) r) =
      sc (LG b φ S (m * b ^ (z - 1)) (r / b)) + tCnt b φ S := by
  have hbpos : 0 < b := by omega
  have hm0 : 0 < m * b ^ (z - 1) := Nat.mul_pos hm (pow_pos hbpos _)
  have hpow : b ^ z = b ^ (z - 1) * b := by
    rw [← pow_succ]; congr 1; omega
  have hr0 : r / b < m * b ^ (z - 1) := by
    rw [Nat.div_lt_iff_lt_mul hbpos]
    calc r < m * b ^ z := hr
      _ = m * b ^ (z - 1) * b := by rw [hpow]; ring
  have h := sc_LG_mul_base b φ S (m * b ^ (z - 1)) (r / b) (r % b)
    hb hφ0 hm0 hr0 (Nat.mod_lt _ hbpos)
  rw [show m * b ^ (z - 1) * b = m * b ^ z by rw [hpow]; ring,
    show b * (r / b) + r % b = r from Nat.div_add_mod r b] at h
  exact h

/-- 推论 C（迭代）。同上不需要 `U ≠ ∅`。 -/
theorem sc_LG_mul_pow (b : ℕ) (φ : ℕ → G) (S : Set G) (m z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m * b ^ z) :
    sc (LG b φ S (m * b ^ z) r) = sc (LG b φ S m (r / b ^ z)) + z * tCnt b φ S := by
  induction z generalizing r with
  | zero => simp
  | succ z ih =>
    rw [sc_LG_mul_base_step b φ S m r (z + 1) hb hφ0 hm (by omega) hr]
    have hr' : r / b < m * b ^ z := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa only [pow_succ, Nat.mul_assoc] using hr
    simp only [Nat.add_sub_cancel]
    rw [ih (r / b) hr']
    have hdiv : r / b / b ^ z = r / b ^ (z + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm b]
    rw [hdiv]
    ring

end Stage2

/-! ### 推论 (ii)：已发表乘底律的群值版 -/

/-- 第二阶段推论：已发表乘底律 `EJC28P12.sc_mul_base`（`t = 1`）。
由定理 B（`sc_LG_mul_base`）经 `L_eq_LG_ind` 得到，不引用 `EJC28P12.sc_mul_base`。 -/
theorem sc_mul_base_of_group (b c M R m r d0 : ℕ)
    (hb : 2 ≤ b) (hc0 : 0 < c) (hcb : c < b) (hM : 2 ≤ M) (hR : R < M)
    (hm : 0 < m) (hr : r < m) (hd0 : d0 < b) :
    sc (L b c M R (m * b) (b * r + d0)) = sc (L b c M R m r) + 1 := by
  have : NeZero M := ⟨by omega⟩
  have hφ0 : phiInd M c 0 = 0 := by unfold phiInd; rw [ite_eq_right (by omega)]
  have hH : Hgen b (phiInd M c) = ⊤ := Hgen_phiInd b c M hcb
  have hU : Utar b (phiInd M c) {(R : ZMod M)} = {(R : ZMod M)} := by
    unfold Utar
    rw [hH]
    simp
  have hK : Kstab b (phiInd M c) {(R : ZMod M)} = ⊥ := by
    ext h
    rw [mem_Kstab_iff, AddSubgroup.mem_bot]
    constructor
    · intro hh
      have hRmem : (R : ZMod M) ∈ Utar b (phiInd M c) {(R : ZMod M)} := by
        rw [hU]; exact Set.mem_singleton _
      have hmem := (hh.2 (R : ZMod M)).2 hRmem
      rw [hU, Set.mem_singleton_iff] at hmem
      have h0 : h + (R : ZMod M) = 0 + (R : ZMod M) := by rw [hmem]; simp
      exact add_right_cancel h0
    · intro hh
      rw [hh]
      exact ⟨zero_mem _, fun g => by simp⟩
  have ht : tCnt b (phiInd M c) {(R : ZMod M)} = 1 := by
    refine (tCnt_eq_one_iff b (phiInd M c) {(R : ZMod M)}).2 ⟨(R : ZMod M), ?_⟩
    rw [hU, hK]
    ext x
    simp
  rw [L_eq_LG_ind b c M R (m * b) (b * r + d0) hR,
    L_eq_LG_ind b c M R m r hR]
  have h := sc_LG_mul_base b (phiInd M c) {(R : ZMod M)} m r d0
    hb hφ0 hm hr hd0
  rwa [ht] at h

/-! ### 陈述忠实性检验：与已发表定理定义等价 -/

example : @sc_mul_base_of_group = @EJC28P12.sc_mul_base := rfl

end GroupSC
