import Proofs.EJC_28_3_P12_Long_M7b

/-!
# r29 冻结陈述（c = 0、m = b^j 闭式）

纸面证明见 `.scratch/r29-c0power/proof.md`（定理 A、B），基底是论文第 10 节
`thm:zero`（`paper.tex` L2096，Lean `EJC28P12.M6`）。三条陈述逐字取自冻结件
`.scratch/r29-c0power/stmt-frozen.lean`；前两条的证明体在 M7a、M7b。
-/

namespace EJC28P12

/-- 定理 B 第 1 步（`j = 0` 情形）：`sc_b(X_{b,0,M,R}) = M + 1`。
此处 `L b 0 M R 1 0` 即 `m = 1, r = 0` 的语言 `X_{b,0,M,R}`。
对应 `proof.md` 定理 B 证明第 1 步；论文第 10 节同设 `c = 0`、`b ≥ 2`、`M ≥ 2`、`0 ≤ R < M`。 -/
theorem sc_X_zero_digit (b M R : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) :
    sc (L b 0 M R 1 0) = M + 1 := by
  exact sc_X_aux b M R hb hM hR

/-- 定理 A（`proof.md`）：`R = 0`、`m = b^j`（`j ≥ 1`）时，乘底一步的增量
`δ = sc(L b 0 M 0 (b^j * b) (b * r + d0)) - sc(L b 0 M 0 (b^j) r)` 为：
`b * r + d0 ≥ 1` 且 `(j - len_b(b * r + d0)) % M ≠ M - 1` 时 `δ = 2`，否则 `δ = 1`
（`b * r + d0 = 0` 时 `δ = 1`，由 proof.md (e)）。参数次序与乘法写法 `(b ^ j) * b`
与 `M6` 的 `L b 0 M R (m * b) (b * r + d0)` 一致，此处 `m = b ^ j`、`R = 0`。
自然数减法 `j - len_b(b * r + d0)` 在假设 `b * r + d0 < b ^ j` 下不截断：
`len_b(n) ≤ j`（`n = 0` 时为 0；`n ≥ 1` 时 `b ^ (len_b(n) - 1) ≤ n < b ^ j`）。
对应论文第 10 节 `thm:zero`，本式是其在幂族 `m = b ^ j` 上的特化闭式。 -/
theorem delta_pow (b M j r d0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hj : 0 < j)
    (hr : r < b ^ j) (hd0 : d0 < b) (hrp : b * r + d0 < b ^ j) :
    sc (L b 0 M 0 (b ^ j * b) (b * r + d0)) =
      sc (L b 0 M 0 (b ^ j) r) +
        (if 0 < b * r + d0 ∧ (j - (Nat.digits b (b * r + d0)).length) % M ≠ M - 1
          then 2 else 1) := by
  exact delta_pow_aux b M j r d0 hb hM hj hr hd0 hrp

/-- 定理 B（`proof.md`）：`sc_b(b^j X_{b,0,M,R} + r) = M + 1 + j + [R = 0]·len_b(r)·[M ∤ (j - len_b(r))]`
的 Lean 陈述。`R ≠ 0` 时 `if` 左合取为假，公式退化为 `M + 1 + j`；
`r = 0` 时 `len_b(r) = 0`，附加项亦为 0。自然数减法 `j - len_b(r)` 在假设
`r < b ^ j` 下不截断：`len_b(r) ≤ j`（`r = 0` 时为 0；`r ≥ 1` 时
`b ^ (len_b(r) - 1) ≤ r < b ^ j`）。允许 `j = 0`（此时 `r = 0`、附加项为 0，
与 `sc_X_zero_digit` 一致）。论文第 10 节 `thm:zero` 给出通用判据，本式是
`m = b ^ j` 时由定理 A 沿乘底链归纳得到的闭式，超出论文原文（论文未声称此闭式）。 -/
theorem sc_pow_zero_digit (b M R j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hr : r < b ^ j) :
    sc (L b 0 M R (b ^ j) r) =
      M + 1 + j +
        (if R = 0 ∧ ¬ M ∣ (j - (Nat.digits b r).length)
          then (Nat.digits b r).length else 0) := by
  induction j generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    rw [pow_zero, sc_X_aux b M R hb hM hR]
    simp
  | succ j ih =>
    have hb0 : 0 < b := by omega
    have hpos : 0 < b ^ j := pow_pos hb0 j
    obtain ⟨q, d, hdlt, rfl⟩ : ∃ q d, d < b ∧ r = b * q + d :=
      ⟨r / b, r % b, Nat.mod_lt r hb0, (Nat.div_add_mod r b).symm⟩
    have hq : q < b ^ j := by
      by_contra h
      push_neg at h
      have h1 : b ^ j * b ≤ b * q := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left b h
      rw [pow_succ] at hr
      omega
    have ihq := ih q hq
    rw [pow_succ]
    by_cases hR0 : R = 0
    · subst hR0
      by_cases hrp0 : b * q + d = 0
      · have hq0 : q = 0 := by
          have hbq : b * q = 0 := by omega
          rcases Nat.mul_eq_zero.mp hbq with h | h
          · omega
          · exact h
        have hd0 : d = 0 := by omega
        subst hq0
        subst hd0
        rw [sc_step_zero_rp hb hM, ihq]
        simp only [Nat.mul_zero, Nat.add_zero, Nat.digits_zero, List.length_nil, ite_self]
        omega
      · have hrp0' : 0 < b * q + d := Nat.pos_of_ne_zero hrp0
        have hdiv : (b * q + d) / b = q := by
          rw [show b * q + d = d + b * q by ring, Nat.add_mul_div_left _ _ hb0,
            Nat.div_eq_of_lt hdlt, Nat.zero_add]
        have hlen : (Nat.digits b (b * q + d)).length = (Nat.digits b q).length + 1 := by
          rw [len_succ_of_pos hb hrp0', hdiv]
        by_cases hlt : b * q + d < b ^ j
        · have hj : 0 < j := by
            rcases Nat.eq_zero_or_pos j with h | h
            · subst h
              rw [pow_zero] at hlt
              omega
            · exact h
          have hLj : (Nat.digits b q).length + 1 ≤ j := by
            rw [← hlen]
            exact len_le_of_lt_pow hb hlt
          rw [delta_pow_aux b M j q d hb hM hj hq hdlt hlt, ihq, hlen,
            Nat.add_sub_add_right]
          have hkey : (0 < b * q + d ∧ (j - ((Nat.digits b q).length + 1)) % M ≠ M - 1) ↔
              ¬ M ∣ (j - (Nat.digits b q).length) := by
            rw [dvd_iff_mod, ne_eq, ← mod_add_one_eq_zero_iff' M _ hM,
              show j - ((Nat.digits b q).length + 1) + 1 = j - (Nat.digits b q).length by
                omega]
            exact ⟨fun h => h.2, fun h => ⟨hrp0', h⟩⟩
          simp only [hkey, true_and]
          by_cases hdvd : M ∣ (j - (Nat.digits b q).length)
          · simp only [hdvd, not_true_eq_false, ↓reduceIte]
            omega
          · simp only [hdvd, not_false_eq_true, ↓reduceIte]
            omega
        · have hlenr : (Nat.digits b (b * q + d)).length = j + 1 := by
            apply le_antisymm
            · exact len_le_of_lt_pow hb hr
            · have h1 : j < (Nat.digits b (b * q + d)).length :=
                (Nat.lt_digits_length_iff (by omega) _).mpr (by omega)
              omega
          have hLq : (Nat.digits b q).length = j := by omega
          rw [sc_step_one_zero hb hM hpos hq hdlt (Or.inl hlt), ihq, hlenr, hLq]
          simp only [Nat.sub_self, dvd_zero, not_true_eq_false, and_false, ↓reduceIte]
          omega
    · rw [sc_step_one_ne hb hM hR hpos hq hdlt hR0, ihq]
      simp only [hR0, false_and, ↓reduceIte]
      omega

end EJC28P12
