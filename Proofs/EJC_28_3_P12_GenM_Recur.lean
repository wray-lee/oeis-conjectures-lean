import Proofs.EJC_28_3_P12_GenM_BpBridge

/-!
# r30 GenM：`extraG` 递推（纯组合，不涉及 DFA）

纸面：proof.md §6（`R ≠ 0` 时 `E_0` 的层对应 `d = j + ℓ`；
`R = 0` 时底块层对应 `d ≥ j`，链步对应 `d < j`）。
设 `m0 = k * b^j`、`r < k * b^(j+1)`、`q = r / b`，则
`r / b^(d+1) = q / b^d`（`Nat.div_div_eq_div_mul`）。
四条证明体均已补证（S 难度，List filter 平移）。
-/

namespace EJC28P12

/-- 辅助：`phiCondG` 的 `R ≠ 0` 单支展开。 -/
lemma phiCondG_ne_eq (b M R k j d s : ℕ) (hR : R ≠ 0) :
    phiCondG b M R k j d s =
      decide (((d : ℤ) - (j : ℤ) + eK b k s) % (M : ℤ) = (R : ℤ)) := by
  unfold phiCondG
  rw [if_neg hR]

/-- 辅助：`phiCondG` 的 `R = 0` 单支展开。 -/
lemma phiCondG_zero_eq (b M k j d s : ℕ) :
    phiCondG b M 0 k j d s =
      decide (((j : ℤ) - (d : ℤ) - eK b k s) % (M : ℤ) ≠ 0) := by
  unfold phiCondG
  rw [if_pos rfl]

/-- 辅助：`0 :: map succ (range n)` 上 Bool 过滤的长度平移。 -/
lemma list_range_filter_succ_aux (n : ℕ) (p q : ℕ → Bool) (e : Bool)
    (h0 : p 0 = e) (h : ∀ i, p (i + 1) = q i) :
    ((List.range (n + 1)).filter p).length =
      (if e then 1 else 0) + ((List.range n).filter q).length := by
  have hcongr : List.filter (p ∘ Nat.succ) (List.range n) = List.filter q (List.range n) := by
    apply List.filter_congr
    intro x _
    exact h x
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, hcongr, h0]
  cases e with
  | false => simp
  | true => simp <;> omega

/-- `R ≠ 0` 时 `extraG` 下乘底不变：`d ↦ d + 1` 平移，
`s_{d+1}(r) = s_d(q)`，`Φ_R` 在平移下不变
（`(d+1) - (j+1) = d - j`），`dmin` 从 `j` 变为 `j + 1` 与平移吻合。
纸面：proof.md §6 `R ≠ 0` 段。 -/
lemma bp_extraG_succ_ne (b M R k j r : ℕ) (hR : R ≠ 0)
    (hb : 2 ≤ b) (hk : 0 < k) :
    extraG b M R k (j + 1) r = extraG b M R k j (r / b) := by
  have hlm : (Nat.digits b (k * b ^ (j + 1))).length =
      (Nat.digits b (k * b ^ j)).length + 1 := by
    rw [bp_digits_length_mul_pow b k (j + 1) hb hk,
      bp_digits_length_mul_pow b k j hb hk]
    omega
  let P1 : ℕ → Bool := fun d =>
    decide ((if R = 0 then 0 else j + 1) ≤ d) &&
    decide (1 ≤ r / b ^ d) &&
    (!isProperPrefix b k (r / b ^ d)) &&
    phiCondG b M R k (j + 1) d (r / b ^ d)
  let P0 : ℕ → Bool := fun d =>
    decide ((if R = 0 then 0 else j) ≤ d) &&
    decide (1 ≤ (r / b) / b ^ d) &&
    (!isProperPrefix b k ((r / b) / b ^ d)) &&
    phiCondG b M R k j d ((r / b) / b ^ d)
  have h0 : P1 0 = false := by
    dsimp only [P1]
    rw [if_neg hR]
    have hj : ¬ (j + 1 ≤ 0) := by omega
    simp [hj]
  have hshift : ∀ i, P1 (i + 1) = P0 i := by
    intro i
    have hdiv : (r / b) / b ^ i = r / b ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    dsimp only [P1, P0]
    rw [if_neg hR, if_neg hR]
    have e1 : decide (j + 1 ≤ i + 1) = decide (j ≤ i) := decide_eq_decide.mpr (by omega)
    have e2 : decide (1 ≤ r / b ^ (i + 1)) = decide (1 ≤ (r / b) / b ^ i) := by rw [hdiv]
    have e3 : (!isProperPrefix b k (r / b ^ (i + 1))) =
        (!isProperPrefix b k ((r / b) / b ^ i)) := by rw [hdiv]
    have e4 : phiCondG b M R k (j + 1) (i + 1) (r / b ^ (i + 1)) =
        phiCondG b M R k j i ((r / b) / b ^ i) := by
      rw [hdiv, phiCondG_ne_eq b M R k (j + 1) (i + 1) (r / b ^ (i + 1)) hR,
        phiCondG_ne_eq b M R k j i (r / b ^ (i + 1)) hR]
      push_cast
      have harith : (↑i + 1 - (↑j + 1) + eK b k (r / b ^ (i + 1))) =
          (↑i - ↑j + eK b k (r / b ^ (i + 1))) := by ring
      rw [harith]
    rw [e1, e2, e3, e4]
  unfold extraG
  dsimp only
  rw [hlm]
  change ((List.range ((Nat.digits b (k * b ^ j)).length + 1)).filter P1).length =
    ((List.range (Nat.digits b (k * b ^ j)).length).filter P0).length
  simpa using list_range_filter_succ_aux (Nat.digits b (k * b ^ j)).length P1 P0 false h0 hshift

/-- `R = 0` 时 `extraG` 下乘底多出一项 `d = 0`：
`extraG (j+1) r = extraG j q + [r ≥ 1 ∧ ¬PP(r) ∧ Φ_0(j+1, 0, r)]`。
平移同上（`Φ_0` 里 `(j+1) - (d+1) = j - d` 不变），`d = 0` 单独剥出。
纸面：proof.md §5.4、§6 `R = 0` 段。 -/
lemma bp_extraG_succ_zero (b M k j r : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    extraG b M 0 k (j + 1) r = extraG b M 0 k j (r / b) +
      (if 1 ≤ r ∧ isProperPrefix b k r = false ∧
          phiCondG b M 0 k (j + 1) 0 r = true then 1 else 0) := by
  have hlm : (Nat.digits b (k * b ^ (j + 1))).length =
      (Nat.digits b (k * b ^ j)).length + 1 := by
    rw [bp_digits_length_mul_pow b k (j + 1) hb hk,
      bp_digits_length_mul_pow b k j hb hk]
    omega
  let P1 : ℕ → Bool := fun d =>
    decide ((if (0 : ℕ) = 0 then 0 else j + 1) ≤ d) &&
    decide (1 ≤ r / b ^ d) &&
    (!isProperPrefix b k (r / b ^ d)) &&
    phiCondG b M 0 k (j + 1) d (r / b ^ d)
  let P0 : ℕ → Bool := fun d =>
    decide ((if (0 : ℕ) = 0 then 0 else j) ≤ d) &&
    decide (1 ≤ (r / b) / b ^ d) &&
    (!isProperPrefix b k ((r / b) / b ^ d)) &&
    phiCondG b M 0 k j d ((r / b) / b ^ d)
  have hP10 : P1 0 = decide (1 ≤ r ∧ isProperPrefix b k r = false ∧
      phiCondG b M 0 k (j + 1) 0 r = true) := by
    dsimp only [P1]
    rw [if_pos rfl, pow_zero, Nat.div_one]
    by_cases h1 : 1 ≤ r <;> by_cases h2 : isProperPrefix b k r = false <;>
      by_cases h3 : phiCondG b M 0 k (j + 1) 0 r = true <;> simp_all
  have hshift : ∀ i, P1 (i + 1) = P0 i := by
    intro i
    have hdiv : (r / b) / b ^ i = r / b ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    dsimp only [P1, P0]
    rw [if_pos rfl, if_pos rfl]
    have e1 : decide (0 ≤ i + 1) = decide (0 ≤ i) := decide_eq_decide.mpr (by omega)
    have e2 : decide (1 ≤ r / b ^ (i + 1)) = decide (1 ≤ (r / b) / b ^ i) := by rw [hdiv]
    have e3 : (!isProperPrefix b k (r / b ^ (i + 1))) =
        (!isProperPrefix b k ((r / b) / b ^ i)) := by rw [hdiv]
    have e4 : phiCondG b M 0 k (j + 1) (i + 1) (r / b ^ (i + 1)) =
        phiCondG b M 0 k j i ((r / b) / b ^ i) := by
      rw [hdiv, phiCondG_zero_eq b M k (j + 1) (i + 1) (r / b ^ (i + 1)),
        phiCondG_zero_eq b M k j i (r / b ^ (i + 1))]
      push_cast
      have harith : (↑j + 1 - (↑i + 1) - eK b k (r / b ^ (i + 1))) =
          (↑j - ↑i - eK b k (r / b ^ (i + 1))) := by ring
      rw [harith]
    rw [e1, e2, e3, e4]
  have hdec : (if decide (1 ≤ r ∧ isProperPrefix b k r = false ∧
      phiCondG b M 0 k (j + 1) 0 r = true) then 1 else 0) =
      (if (1 ≤ r ∧ isProperPrefix b k r = false ∧
        phiCondG b M 0 k (j + 1) 0 r = true) then 1 else 0) := by
    by_cases h : (1 ≤ r ∧ isProperPrefix b k r = false ∧
        phiCondG b M 0 k (j + 1) 0 r = true) <;> simp [h]
  unfold extraG
  dsimp only
  rw [hlm]
  change ((List.range ((Nat.digits b (k * b ^ j)).length + 1)).filter P1).length =
    ((List.range (Nat.digits b (k * b ^ j)).length).filter P0).length +
      (if 1 ≤ r ∧ isProperPrefix b k r = false ∧
        phiCondG b M 0 k (j + 1) 0 r = true then 1 else 0)
  have haux := list_range_filter_succ_aux (Nat.digits b (k * b ^ j)).length P1 P0
    (decide (1 ≤ r ∧ isProperPrefix b k r = false ∧
      phiCondG b M 0 k (j + 1) 0 r = true)) hP10 hshift
  rw [haux, hdec, Nat.add_comm]

/-- `R = 0` 的单步附加项即链步判据：
`Φ_0(j+1, 0, r)` 在 `eK` 刻画下等价于
`((j + 1 : ℤ) - eK b k r) % (M : ℤ) ≠ 0`。
由 `bp_phiCondG_iff`（取 `R = 0`、`d = 0`）化简。
纸面：proof.md §5.4。 -/
lemma bp_phi0_succ_iff (b M k j r : ℕ) (hM : 2 ≤ M) :
    phiCondG b M 0 k (j + 1) 0 r = true ↔
      ((j : ℤ) + 1 - eK b k r) % (M : ℤ) ≠ 0 := by
  unfold phiCondG
  rw [if_pos rfl, decide_eq_true_iff]
  push_cast
  simp

/-- `r ≥ k * b^j`（即 `r` 已到顶层，`j < len_b(r) ≤ j + ...`）时
`eK b k r = j + 1`，故 `Φ_0(j+1, 0, r)` 为假。
前提 `k * b^j ≤ r < k * b^(j+1)`。由 `bp_eK_eq_of_mem` 导出。
纸面：proof.md §5.4 末。 -/
lemma bp_phi0_succ_false_of_ge (b M k j r : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hM : 2 ≤ M) (hlo : k * b ^ j ≤ r) (hhi : r < k * b ^ (j + 1)) :
    phiCondG b M 0 k (j + 1) 0 r = false := by
  have heK := bp_eK_eq_of_mem b k j r hb hk hlo hhi
  have hiff := bp_phi0_succ_iff b M k j r hM
  rw [heK] at hiff
  have hzero : ((j : ℤ) + 1 - ((j : ℤ) + 1)) % (M : ℤ) = 0 := by
    have h : (j : ℤ) + 1 - ((j : ℤ) + 1) = 0 := by ring
    rw [h, Int.zero_emod]
  rw [hzero] at hiff
  have hnot : ¬ phiCondG b M 0 k (j + 1) 0 r = true := by
    rw [hiff]
    simp
  cases h : phiCondG b M 0 k (j + 1) 0 r <;> simp_all


end EJC28P12
