import Proofs.NCTD_Zero
import Proofs.TD_Step

/-!
# r41 NCTD：迭代组装（主定理 `sc_nctd`，陈述与冻结件一致）

迭代 `TD.sc_step`（TD_Step.lean:169，无互素假设：`3≤b, 2≤M, R<M, 0<m, r<m, d0<b`）
得每步增量 `1+[q0=c]`；算术步把判据化成 `k*(b−1) ≤ r/b^(z−1)`。
`TD_Main.arith_step_zero`（TD_Main.lean:31）与 `arith_step_succ`（:101）签名带
`Nat.Coprime k b`，但证明体只用 `0<k`（`hq_iff`/`hge_iff` 均不依赖互素），
此处写无互素版 `arith_step_zero_nc`/`arith_step_succ_nc`，证明体照抄 TD 版
（把 `hk` 换成 `hkpos`）；唯一实质替换点见蓝图「TD 引理互素用处核查」。
-/

namespace NCTD

open EJC28P12

/-- `scNCTD` 的 `z≥1` 展开（S，已证：`if z=0` 取 else 支，与冻结定义逐字）。 -/
lemma scNCTD_succ (b M k z r : ℕ) (hz : 1 ≤ z) :
    scNCTD b M k z r = M * (k / Bpart b k + 2) + eNCTD b k (r / b ^ z) +
      z * (1 + (if k * (b - 1) ≤ r / b ^ (z - 1) then 1 else 0)) := by
  unfold scNCTD
  rw [if_neg (by omega : z ≠ 0)]

/-- 算术步（z=0，无互素版）：`scNCTD 1 r = scNCTD 0 (r/b) + (1 + [⌊r/k⌋=c])`。
证明体：仿 `TD_Main.arith_step_zero`（TD_Main.lean:31-97），仅两处替换：
`hkpos` 由 `¬b∣k` 推出（`0<k`）代替 `Nat.Coprime` 推导的 `hk0`；
`thresh` 换 `if t<r/b then 1 else 0` 的 NCTD 形（`t=k*(b−1)/b` 与 `TD.thresh` 同式）。
判据两条 `thresh < r/b ⇔ b*(thresh+1) ≤ r`、`r/k=b−1 ⇔ k*(b−1)≤r`
（后者在 `r<k*b` 下）为纯除法，与互素无关。M。 -/
lemma arith_step_zero_nc (b M k r : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k)
    (hr : r < k * b) :
    scNCTD b M k 1 r = scNCTD b M k 0 (r / b) +
      (1 + (if r / k = b - 1 then 1 else 0)) := by
  have hbpos : 0 < b := by omega
  rw [scNCTD_succ b M k 1 r (by norm_num)]
  have hpow1 : b ^ (1 : ℕ) = b := pow_one b
  have h10 : (1 : ℕ) - 1 = 0 := by norm_num
  rw [hpow1, h10]
  unfold scNCTD
  simp only [pow_zero, Nat.div_one, ↓reduceIte]
  have hq_iff : ((r / k = b - 1) ↔ (k * (b - 1) ≤ r)) := by
    constructor
    · intro hq
      have hle : k * (r / k) ≤ r := Nat.mul_div_le r k
      rw [hq] at hle
      exact hle
    · intro hle
      have hdm := Nat.div_add_mod r k
      have hmodlt : r % k < k := Nat.mod_lt _ hkpos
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
  by_cases h1 : k * (b - 1) ≤ r
  · rw [if_pos h1]
    by_cases h3 : r / k = b - 1
    · rw [if_pos h3]
    · rw [if_neg h3]; omega
  · rw [if_neg h1]
    by_cases h3 : r / k = b - 1
    · rw [if_pos h3]; omega
    · rw [if_neg h3]


lemma arith_step_succ_nc (b M k z r : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k)
    (hz : 1 ≤ z) (hr : r < k * b ^ (z + 1)) :
    scNCTD b M k (z + 1) r = scNCTD b M k z (r / b) +
      (1 + (if k * (b - 1) ≤ r / b ^ z then 1 else 0)) := by
  have hbpos : 0 < b := by omega
  rw [scNCTD_succ b M k (z + 1) r (by omega), scNCTD_succ b M k z (r / b) hz]
  have hexp1 : (z + 1) - 1 = z := by omega
  rw [hexp1]
  have ha : r / b ^ (z + 1) = (r / b) / b ^ z := by
    rw [pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have ha2 : (r / b) / b ^ (z - 1) = r / b ^ z := by
    have hze : z - 1 + 1 = z := by omega
    have hpow : b ^ z = b ^ (z - 1) * b := by
      conv_lhs => rw [← hze]
      rw [pow_succ]
    rw [hpow, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [ha, ha2]
  by_cases h1 : k * (b - 1) ≤ r / b ^ z
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    omega

/-- 定理 NCTD（`TASK-proof.md`「候选定理 NCTD」、`proof-v4.md` 第 24–35 行）：
`3 ≤ b`、`2 ≤ M`、`R < M`、`¬ b ∣ k`、`1 < Nat.gcd k b`、
`Bpart b k ∣ b`、`r < k * b ^ z` 时，
`sc (TD.LTD b M R (k * b ^ z) r) = scNCTD b M k z r`
（特别地与 R 无关；块仍是 cc，故语言与定理 TD 完全相同，直接复用
`TD.LTD`）。 -/
theorem sc_nctd (b M R k z r : ℕ)
    (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hr : r < k * b ^ z) :
    sc (TD.LTD b M R (k * b ^ z) r) = scNCTD b M k z r := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  induction z generalizing r with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hr ⊢
    rw [sc_zero b M R k r hb hM hR hk1 hk2 hk3 hr, scNCTD_zero]
  | succ z ih =>
    have hmpos : 0 < k * b ^ z := Nat.mul_pos hkpos (by positivity)
    have hr0 : r / b < k * b ^ z := by
      have h1 : k * b ^ (z + 1) = (k * b ^ z) * b := by rw [pow_succ]; ring
      rw [h1] at hr
      exact (Nat.div_lt_iff_lt_mul (by omega : (0 : ℕ) < b)).2 (by omega)
    have hstep := TD.sc_step b M R (k * b ^ z) (r / b) (r % b) hb hM hR hmpos hr0
      (Nat.mod_lt _ (by omega : (0 : ℕ) < b))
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
      exact (arith_step_zero_nc b M k r hb hkpos hr1).symm
    · have hge_iff : (r / (k * b ^ z) = b - 1) ↔ (k * (b - 1) ≤ r / b ^ z) := by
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
              have h3 := (Nat.le_div_iff_mul_le (by positivity : (0 : ℕ) < b ^ z)).1 hge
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
      have harith := arith_step_succ_nc b M k z r hb hkpos hzpos hr
      by_cases hq1 : r / (k * b ^ z) = b - 1
      · rw [if_pos hq1]
        rw [if_pos (hge_iff.1 hq1)] at harith
        exact harith.symm
      · rw [if_neg hq1]
        rw [if_neg (fun hh => hq1 (hge_iff.2 hh))] at harith
        exact harith.symm

end NCTD
