import Proofs.RS_Step

/-!
# r36 定理 RS：迭代组装（paper Theorem 6）

`sc_rs` 陈述与冻结件逐字相同（compare.py 核对）。证明体由 `sc_odd`
（z=0）与 `sc_step` 步进归纳组装，纯算术步由 `arith_step_zero`/
`arith_step_succ` 给出。
-/

namespace RS

open EJC28P12

lemma scRS_zero (M k r : ℕ) :
    scRS M k 0 r = M * (k + 1) + (if (k - 1) / 2 < r then 2 else 0) := by
  simp [scRS]

lemma scRS_succ (M k z r : ℕ) (hz : 1 ≤ z) :
    scRS M k z r = M * (k + 1) +
      (if r / 2 ^ (z - 1) = (k - 1) / 2 then z - 1
       else if r / 2 ^ (z - 1) < k then z
       else if r / 2 ^ (z - 1) = k then 2 * z
       else 2 * z + 2) := by
  unfold scRS
  rw [if_neg (by omega : z ≠ 0)]

lemma arith_step_zero (M k r : ℕ) (hk : k % 2 = 1) (hr : r < k * 2) :
    scRS M k 1 r = scRS M k 0 (r / 2) +
      (if r = (k - 1) / 2 then 0 else if r < k then 1 else 2) := by
  have hkpos : 0 < k := by omega
  rw [scRS_succ M k 1 r (by norm_num), scRS_zero]
  have ha : r / 2 ^ (1 - 1) = r := by simp
  rw [ha]
  by_cases h1 : r = (k - 1) / 2
  · have h2 : ¬ ((k - 1) / 2 < r / 2) := by omega
    have h3 : ¬ ((k - 1) / 2 < (k - 1) / 2 / 2) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · by_cases h2 : r < k
    · by_cases h3 : (k - 1) / 2 < r / 2
      · exfalso; omega
      · simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h3 : (k - 1) / 2 < r / 2
      · by_cases h4 : r = k
        · subst h4; omega
        · simp only [h1, h2, h3, ↓reduceIte]
          have h5 : r ≠ k := h4
          simp only [h5, ↓reduceIte]
      · simp only [h1, h2, h3, ↓reduceIte]
        by_cases h4 : r = k
        · subst h4
          have hr2 : r / 2 = (r - 1) / 2 := by omega
          simp [hr2]
        · omega

lemma arith_step_succ (M k z r : ℕ) (hk : k % 2 = 1) (hz : 1 ≤ z)
    (hr : r < k * 2 ^ (z + 1)) :
    scRS M k (z + 1) r = scRS M k z (r / 2) +
      (if r < k * 2 ^ z then 1 else 2) := by
  have hkpos : 0 < k := by omega
  rw [scRS_succ M k (z + 1) r (by omega), scRS_succ M k z (r / 2) hz]
  have ha : (r / 2) / 2 ^ (z - 1) = r / 2 ^ z := by
    have hze : z - 1 + 1 = z := by omega
    have hpow : 2 ^ z = 2 * 2 ^ (z - 1) := by
      conv_lhs => rw [← hze]
      rw [pow_succ]
      ring
    rw [hpow, Nat.div_div_eq_div_mul]
  have hexp : (z + 1) - 1 = z := by omega
  rw [hexp, ha]
  have hlt_iff : (r / 2 ^ z < k) ↔ (r < k * 2 ^ z) :=
    Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < 2 ^ z)
  by_cases h1 : r / 2 ^ z = (k - 1) / 2
  · have h2 : r < k * 2 ^ z := hlt_iff.1 (by omega)
    simp only [h1, h2, ↓reduceIte]
    omega
  · by_cases h2 : r / 2 ^ z < k
    · have h3 : r < k * 2 ^ z := hlt_iff.1 h2
      simp only [h1, h2, h3, ↓reduceIte]
      omega
    · have h3 : ¬ (r < k * 2 ^ z) := fun hh => h2 (hlt_iff.2 hh)
      by_cases h4 : r / 2 ^ z = k
      · have hk1 : k ≠ (k - 1) / 2 := by omega
        have hk2 : ¬ (k < k) := by omega
        simp only [h1, h2, h3, h4, hk1, hk2, ↓reduceIte, show z + 1 - 1 = z from rfl]
        omega
      · have hk1 : ¬ (r / 2 ^ z < k) := h2
        simp only [h1, h2, h3, h4, hk1, ↓reduceIte, show z + 1 - 1 = z from rfl]
        omega

/-- 定理 RS（`TASK-proof.md`）：`2 ≤ M`、`R < M`、`k % 2 = 1`（k 奇）、
`r < k * 2 ^ z` 时，
`sc (LRS M R (k * 2 ^ z) r) = scRS M k z r`（特别地与 R 无关）。

假设取舍：`k % 2 = 1` 字面写奇偶（蕴含 `0 < k`，公式中 `(k - 1) / 2`
即 `h`）；`2 ≤ M`、`R < M` 对应参考实现的模数域（M = 1 时模平凡、
公式的 `M * (k + 1)` 层结构不成立，见说明）。 -/
theorem sc_rs (M R k z r : ℕ)
    (hM : 2 ≤ M) (hR : R < M) (hk : k % 2 = 1) (hr : r < k * 2 ^ z) :
    sc (LRS M R (k * 2 ^ z) r) = scRS M k z r := by
  induction z generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr ⊢
    rw [sc_odd M R k r hM hR hk hr]
    simp [scRS]
  | succ z ih =>
    -- 一步：m = k*2^z，r' = r，r0 = r/2，d0 = r%2
    have hkpos : 0 < k := by omega
    have hmpos : 0 < k * 2 ^ z := Nat.mul_pos hkpos (by positivity)
    have hr0 : r / 2 < k * 2 ^ z := by
      have h1 : k * 2 ^ (z + 1) = (k * 2 ^ z) * 2 := by rw [pow_succ]; ring
      rw [h1] at hr
      exact (Nat.div_lt_iff_lt_mul (by norm_num : (0:ℕ) < 2)).2 (by omega)
    have hstep := sc_step M R (k * 2 ^ z) (r / 2) (r % 2) hM hR hmpos hr0 (Nat.mod_lt _ (by norm_num))
    have hdecomp : 2 * (r / 2) + r % 2 = r := (Nat.div_add_mod r 2).symm ▸ by omega
    have hm2 : 2 * (k * 2 ^ z) = k * 2 ^ (z + 1) := by rw [pow_succ]; ring
    rw [hdecomp, hm2] at hstep
    rw [hstep, ih (r / 2) hr0]
    -- δ 对齐：z=0 时 m=k 奇（走 arith_step_zero）；z≥1 时 m 偶（走 arith_step_succ）
    rcases Nat.eq_zero_or_pos z with rfl | hzpos
    · have hmod : (k * 2 ^ 0) % 2 = 1 := by simp [hk]
      rw [if_pos hmod]
      have hkk : (k * 2 ^ 0 - 1) / 2 = (k - 1) / 2 := by simp
      rw [hkk]
      have hkm : k * 2 ^ 0 = k := by simp
      rw [hkm]
      exact (arith_step_zero M k r hk hr).symm
    · have hmod : ¬ ((k * 2 ^ z) % 2 = 1) := by
        have h1 : k * 2 ^ z = 2 * (k * 2 ^ (z - 1)) := by
          conv_lhs => rw [show z = (z - 1) + 1 from by omega]
          rw [pow_succ]; ring
        rw [h1, Nat.mul_mod_right]
        omega
      rw [if_neg hmod]
      exact (arith_step_succ M k z r hk hzpos hr).symm

end RS
