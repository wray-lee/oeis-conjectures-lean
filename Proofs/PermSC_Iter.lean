import Proofs.PermSC_ZLower
import Proofs.PermSC_MultC

/-!
# PermSC M8：乘底律迭代与 aligned formula

沿 `GroupSC_Iter.sc_LG_mul_pow` 的证明，先证一步降层，再对 `z` 归纳。
aligned formula 用 `PermSC_ZLower.sc_LP_coprime` 处理剩余的低阶部分。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*} [Finite σ]

/-- 乘底律的一步迭代形式：从 `z` 层降到 `z - 1` 层。 -/
lemma sc_LP_mul_base_step (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (m r z : ℕ) (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hz : 0 < z)
    (hr : r < m * b ^ z) :
    sc (LP b δ c0 F (m * b ^ z) r) =
      sc (LP b δ c0 F (m * b ^ (z - 1)) (r / b)) + accP b δ c0 F := by
  have hbpos : 0 < b := by omega
  have hm0 : 0 < m * b ^ (z - 1) := Nat.mul_pos hm (pow_pos hbpos _)
  have hpow : b ^ z = b ^ (z - 1) * b := by
    rw [← pow_succ]
    congr 1
    omega
  have hr0 : r / b < m * b ^ (z - 1) := by
    rw [Nat.div_lt_iff_lt_mul hbpos]
    calc
      r < m * b ^ z := hr
      _ = m * b ^ (z - 1) * b := by rw [hpow]; ring
  have h := sc_LP_mul_base b δ c0 F (m * b ^ (z - 1)) (r / b) (r % b)
    hb hδ0 hm0 hr0 (Nat.mod_lt _ hbpos)
  rw [show m * b ^ (z - 1) * b = m * b ^ z by rw [hpow]; ring,
    show b * (r / b) + r % b = r from Nat.div_add_mod r b] at h
  exact h

/-- 乘底律迭代（纸面证明 §7）。 -/
theorem sc_LP_mul_pow (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (m z r : ℕ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hm : 0 < m) (hr : r < m * b ^ z) :
    sc (LP b δ c0 F (m * b ^ z) r) = sc (LP b δ c0 F m (r / b ^ z)) + z * accP b δ c0 F := by
  induction z generalizing r with
  | zero => simp
  | succ z ih =>
    rw [sc_LP_mul_base_step b δ c0 F m r (z + 1) hb hδ0 hm (by omega) hr]
    have hr' : r / b < m * b ^ z := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa only [pow_succ, Nat.mul_assoc] using hr
    simp only [Nat.add_sub_cancel]
    rw [ih (r / b) hr']
    have hdiv : r / b / b ^ z = r / b ^ (z + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm b]
    rw [hdiv]
    ring

/-- 猜想 `conj:perm`（aligned formula）。假设与稿件一致：`b ≥ 2`、字母 `0` 作用为恒等、
`m = k b^z`、`gcd(k, b) = 1`、`0 ≤ r < m`、`acc(X) > 0`。`σ` 不限于最小自动机，
`δ` 不要求交换。`0 < k` 由 `r < k b^z` 推出，这里照 `GroupSC` 的写法保留。 -/
theorem sc_LP_aligned (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (k z r : ℕ)
    (hb : 2 ≤ b) (hδ0 : δ 0 = 1) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hacc : 0 < accP b δ c0 F) :
    sc (LP b δ c0 F (k * b ^ z) r) = k * sc (LP b δ c0 F 1 0) + z * accP b δ c0 F := by
  have hbpos : 0 < b := by omega
  have hkpos : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos hbpos z)
  have hrk : r / b ^ z < k := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hbpos z)]
    exact hr
  have h := sc_LP_mul_pow b δ c0 F k z r hb hδ0 hk hr
  rw [sc_LP_coprime hb hδ0 c0 F k (r / b ^ z) hk hkb hrk hacc] at h
  exact h

end PermSC
