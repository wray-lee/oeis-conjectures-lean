import Proofs.TD_Step

/-!
# r38 TD：迭代组装（paper Theorem 6）

`sc_td` 陈述与冻结件逐字相同（compare.py 核对）。证明体由 `sc_coprime`
（z=0）与 `sc_step` 步进归纳组装，纯算术步由 `arith_step` 给出。
`#print axioms TD.sc_td` 见 `Proofs/Check/TD.lean`。
-/

namespace TD

open EJC28P12

lemma scTD_zero (b M k r : ℕ) :
    scTD b M k 0 r = M * (k + 1) + (if thresh b k < r then 2 else 0) := by
  unfold scTD thresh
  dsimp only []
  rw [if_pos rfl]

lemma scTD_succ (b M k z r : ℕ) (hz : 1 ≤ z) :
    scTD b M k z r = M * (k + 1) +
      (z * (1 + (if k * (b - 1) ≤ r / b ^ (z - 1) then 1 else 0)) +
        (if b * (thresh b k + 1) ≤ r / b ^ (z - 1) then 2 else 0)) := by
  unfold scTD thresh
  rw [if_neg (by omega : z ≠ 0)]

lemma thresh_eq (b k : ℕ) : thresh b k = k * (b - 1) / b := rfl

/-- 算术步（z=0）：`scTD 1 r = scTD 0 (r/b) + (1 + [⌊r/k⌋=c])`。 -/
lemma arith_step_zero (b M k r : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b)
    (hr : r < k * b) :
    scTD b M k 1 r = scTD b M k 0 (r / b) +
      (1 + (if r / k = b - 1 then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hbpos : 0 < b := by omega
  rw [scTD_succ b M k 1 r (by norm_num), scTD_zero]
  have ha : r / b ^ (1 - 1) = r := by simp
  rw [ha]
  have h1m : (1:ℕ) - 1 = 0 := by norm_num
  have hth : thresh b k = k * (b - 1) / b := rfl
  have hdiv_iff : (thresh b k < r / b) ↔ (b * (thresh b k + 1) ≤ r) := by
    constructor
    · intro hgt
      have h1 : thresh b k + 1 ≤ r / b := by omega
      have h2 : b * (thresh b k + 1) ≤ b * (r / b) := Nat.mul_le_mul_left b h1
      have h3 : b * (r / b) ≤ r := Nat.mul_div_le r b
      omega
    · intro hge
      have h1 : b * (thresh b k + 1) ≤ r := hge
      have h2 : (b * (thresh b k + 1)) / b ≤ r / b := Nat.div_le_div_right h1
      have h3 : (b * (thresh b k + 1)) / b = thresh b k + 1 := by
        rw [Nat.mul_div_right _ hbpos]
      omega
  have hq_iff : ((r / k = b - 1) ↔ (k * (b - 1) ≤ r)) := by
    constructor
    · intro hq
      have hle : k * (r / k) ≤ r := Nat.mul_div_le r k
      rw [hq] at hle
      exact hle
    · intro hle
      have hlt_r : r < k * b := by
        have h1 : b * r + 0 < k * b * b := by
          have h2 : r < k * b := hr
          nlinarith
        omega
      have hdm := Nat.div_add_mod r k
      have hmodlt : r % k < k := Nat.mod_lt _ hk0
      have hge1 : b - 1 ≤ r / k := by
        by_contra hlt
        have hlt1 : r / k + 1 ≤ b - 1 := by omega
        have hmul : k * (r / k + 1) ≤ k * (b - 1) := Nat.mul_le_mul_left k hlt1
        have e : k * (r / k + 1) = k * (r / k) + k := by ring
        rw [e] at hmul
        omega
      have hle1 : r / k ≤ b - 1 := by
        by_contra hgt
        have hge2 : b ≤ r / k := by omega
        have hmul2 : k * b ≤ k * (r / k) := Nat.mul_le_mul_left k hge2
        have hle2 : k * (r / k) ≤ r := Nat.mul_div_le r k
        omega
      omega
  by_cases h1 : b * (thresh b k + 1) ≤ r
  · have h2 : thresh b k < r / b := hdiv_iff.2 h1
    rw [if_pos h2, if_pos h1]
    by_cases h3 : r / k = b - 1
    · rw [if_pos h3, if_pos (hq_iff.1 h3)]
    · rw [if_neg h3, if_neg (fun hh => h3 (hq_iff.2 hh))]
  · have h2 : ¬ (thresh b k < r / b) := fun hh => h1 (hdiv_iff.1 hh)
    rw [if_neg h2, if_neg h1]
    by_cases h3 : r / k = b - 1
    · rw [if_pos h3, if_pos (hq_iff.1 h3)]
    · rw [if_neg h3, if_neg (fun hh => h3 (hq_iff.2 hh))]

/-- 算术步（z≥1）：`scTD (z+1) r = scTD z (r/b) + (1 + [a ≥ kc])`，
其中 `a = r / b^z`。 -/
lemma arith_step_succ (b M k z r : ℕ) (hb : 3 ≤ b) (hk : Nat.Coprime k b)
    (hz : 1 ≤ z) (hr : r < k * b ^ (z + 1)) :
    scTD b M k (z + 1) r = scTD b M k z (r / b) +
      (1 + (if k * (b - 1) ≤ r / b ^ z then 1 else 0)) := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  have hbpos : 0 < b := by omega
  rw [scTD_succ b M k (z + 1) r (by omega), scTD_succ b M k z (r / b) hz]
  have hexp1 : (z + 1) - 1 = z := by omega
  rw [hexp1]
  have ha : (r / b) / b ^ (z - 1) = r / b ^ z := by
    have hze : z - 1 + 1 = z := by omega
    have hpow : b ^ z = b ^ (z - 1) * b := by
      conv_lhs => rw [← hze]
      rw [pow_succ]
    rw [hpow, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [ha]
  by_cases h1 : k * (b - 1) ≤ r / b ^ z
  · rw [if_pos h1]
    by_cases h2 : b * (thresh b k + 1) ≤ r / b ^ z
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega
  · rw [if_neg h1]
    by_cases h2 : b * (thresh b k + 1) ≤ r / b ^ z
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

/-- 定理 TD（`TASK-proof.md`）：`3 ≤ b`、`2 ≤ M`、`R < M`、
`Nat.Coprime k b`、`r < k * b ^ z` 时，
`sc (LTD b M R (k * b ^ z) r) = scTD b M k z r`（特别地与 `R` 无关）。

假设取舍：`Nat.Coprime k b` 字面对应参考实现的 `gcd(k, b) == 1`，
它在 `b ≥ 3` 时蕴含 `0 < k`（`k = 0` 时 `gcd 0 b = b ≠ 1`），故另设
`0 < k` 假设多余（证明中需 `0 < k` 时由此推出）；`2 ≤ M`、`R < M`
对应模数域（`M = 1` 时模平凡、公式的 `M * (k + 1)` 层结构不成立）；
`r < k * b ^ z` 对应参考实现的 `r` 域（`r` 取 `0..m-1`）。结论是
`sc`（左商个数）与公式 `scTD` 相等。 -/
theorem sc_td (b M R k z r : ℕ)
    (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : Nat.Coprime k b)
    (hr : r < k * b ^ z) :
    sc (LTD b M R (k * b ^ z) r) = scTD b M k z r := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [Nat.Coprime, Nat.gcd_zero_left] at hk
      omega
    · exact hpos
  induction z generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr ⊢
    rw [sc_coprime b M R k r hb hM hR hk hr]
    rw [scTD_zero]
  | succ z ih =>
    -- 一步：m = k*b^z，r'=r，r0=r/b，d0=r%b
    have hmpos : 0 < k * b ^ z := Nat.mul_pos hkpos (by positivity)
    have hr0 : r / b < k * b ^ z := by
      have h1 : k * b ^ (z + 1) = (k * b ^ z) * b := by rw [pow_succ]; ring
      rw [h1] at hr
      exact (Nat.div_lt_iff_lt_mul (by omega : (0:ℕ) < b)).2 (by omega)
    have hstep := sc_step b M R (k * b ^ z) (r / b) (r % b) hb hM hR hmpos hr0
      (Nat.mod_lt _ (by omega : (0:ℕ) < b))
    have hdecomp : b * (r / b) + r % b = r := Nat.div_add_mod r b
    have hm2 : b * (k * b ^ z) = k * b ^ (z + 1) := by rw [pow_succ]; ring
    rw [hdecomp, hm2] at hstep
    rw [hstep, ih (r / b) hr0]
    rcases Nat.eq_zero_or_pos z with rfl | hzpos
    · have hkm : k * b ^ 0 = k := by simp
      rw [hkm]
      have hr1 : r < k * b := by
        have h1 : b ^ (0 + 1) = b := by simp
        rw [h1] at hr
        exact hr
      exact (arith_step_zero b M k r hb hk hr1).symm
    · -- hstep 的 δ 已是 r/(k*b^z)（hdecomp 已代入），无需再 rw
      have hge_iff : (r / (k * b ^ z) = b - 1) ↔ (k * (b - 1) ≤ r / b ^ z) := by
        constructor
        · intro hq
          have hle : (k * b ^ z) * (r / (k * b ^ z)) ≤ r := Nat.mul_div_le r _
          rw [hq] at hle
          have h1 : (k * b ^ z) * (b - 1) = (k * (b - 1)) * b ^ z := by ring
          rw [h1] at hle
          have h2 : (k * (b - 1)) * b ^ z ≤ r := hle
          exact (Nat.le_div_iff_mul_le (by positivity)).2 (by
            calc k * (b - 1) * b ^ z ≤ r := h2
              _ = r := rfl)
        · intro hge
          have hdm := Nat.div_add_mod r (k * b ^ z)
          have hmodlt : r % (k * b ^ z) < k * b ^ z := Nat.mod_lt _ hmpos
          have hlt_r : r < k * b ^ z * b := by
            have h1 : k * b ^ (z + 1) = (k * b ^ z) * b := by rw [pow_succ]; ring
            rw [← h1]
            exact hr
          have hge1 : b - 1 ≤ r / (k * b ^ z) := by
            by_contra hlt
            have hlt1 : r / (k * b ^ z) + 1 ≤ b - 1 := by omega
            have hmul : (k * b ^ z) * (r / (k * b ^ z) + 1) ≤ (k * b ^ z) * (b - 1) :=
              Nat.mul_le_mul_left _ hlt1
            have e : (k * b ^ z) * (r / (k * b ^ z) + 1) =
                (k * b ^ z) * (r / (k * b ^ z)) + (k * b ^ z) := by ring
            rw [e] at hmul
            have h2 : (k * (b - 1)) * b ^ z ≤ r := by
              have h3 := (Nat.le_div_iff_mul_le (by positivity : (0:ℕ) < b ^ z)).1 hge
              calc (k * (b - 1)) * b ^ z = k * (b - 1) * b ^ z := rfl
                _ ≤ r := h3
            have e2 : (k * b ^ z) * (b - 1) = (k * (b - 1)) * b ^ z := by ring
            rw [e2] at hmul
            omega
          have hle1 : r / (k * b ^ z) ≤ b - 1 := by
            by_contra hgt
            have hge2 : b ≤ r / (k * b ^ z) := by omega
            have hmul2 : (k * b ^ z) * b ≤ (k * b ^ z) * (r / (k * b ^ z)) :=
              Nat.mul_le_mul_left _ hge2
            have hle2 : (k * b ^ z) * (r / (k * b ^ z)) ≤ r := Nat.mul_div_le r _
            have h3 : (k * b ^ z) * b = k * b ^ (z + 1) := by rw [pow_succ]; ring
            rw [h3] at hmul2
            omega
          omega
      have harith := arith_step_succ b M k z r hb hk hzpos hr
      by_cases hq1 : r / (k * b ^ z) = b - 1
      · rw [if_pos hq1]
        rw [if_pos (hge_iff.1 hq1)] at harith
        exact harith.symm
      · rw [if_neg hq1]
        rw [if_neg (fun hh => hq1 (hge_iff.2 hh))] at harith
        exact harith.symm

end TD
