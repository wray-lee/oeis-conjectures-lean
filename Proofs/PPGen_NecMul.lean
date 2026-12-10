import Proofs.PPGen_Main
import Proofs.PPGen_Nec
import Proofs.PPGenStar_Basic

/-!
# r28 A 组：thm:gennec 一般 z 必要性与精确范围等价（冻结陈述，证明组装）

- `sc_gen_necessity_mul`：`PermSC.sc_LP_mul_pow` 把 `sc (LP … m 0)` 化为
  `sc (LP … (m / b^t) 0) + t * accP`，再接 `sc_gen_necessity`（`GenHyp` 与其
  `¬ Nat.Coprime …` 展开形定义相等）。
- `sc_gen_exact_range`：(→) 经 `genHyp_iff_genB_dvd` 得 `GenHyp`，两支用
  `sc_gen_window` 与 `sc_gen_empty`；(←) 反证，在数字和 presenter
  （`Fin (b-1)`、`digitSumDelta b`、`r0 = 0`，b = 2 时由假设矛盾直接得）处
  实例化，与 `sc_gen_necessity` 的 `<` 矛盾。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

/-- 一般 `z` 存在性必要性（论文 `thm:gennec` L1901 的 "Moreover" 条款
在一般乘子 `m = (m / b^t) * b^t` 下的形式，`z` 平移项由
Corollary `cor:pC` 给出，见 L1912）：当 `B_b(m / b^t) ∤ b`
（以 `¬ GenHyp (m / b^t) b` 表达）时，数字和 presenter 在余数 `r = 0`
处已严格小于窗口计数加平移项，即
`sc_b(mX) < GW(b, m/b^t, 0) + t * acc(X)`。
参数形状（`t`、`hm_eq`、`hbn0` 的次序）与
`sc_gen_window_mul`（`PPGen_Main.lean`）对齐。 -/
theorem sc_gen_necessity_mul (b m : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t)
    (hbn0 : ¬ b ∣ m / b ^ t)
    (hnotgen : ¬ GenHyp (m / b ^ t) b) :
    sc (LP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} m 0) <
      genGW b (m / b ^ t) (by omega) (digitSumDelta b) {⟨0, by omega⟩} 0
        + t * accP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩} := by
  have hbpos : 0 < b := by omega
  have hm0 : 0 < m / b ^ t := by
    by_contra hzero
    push_neg at hzero
    have hz : m / b ^ t = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz, Nat.zero_mul] at hm_eq
    omega
  have hnotcop : ¬ Nat.Coprime ((m / b ^ t) / Nat.gcd (m / b ^ t) b) b := hnotgen
  have hmul := sc_LP_mul_pow b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩}
    (m / b ^ t) t 0 hb (digitSumDelta_zero b) hm0 (by
      calc (0 : ℕ) < m := hm
        _ = (m / b ^ t) * b ^ t := hm_eq)
  rw [← hm_eq] at hmul
  simp only [Nat.zero_div] at hmul
  have hnec := sc_gen_necessity b (m / b ^ t) hb hm0 hbn0 hnotcop
  omega

/-- 精确范围等价（论文 `thm:gennec` L1895–1900）：对固定
`b ≥ 2`、`m0 ≥ 1`、`b ∤ m0`，算术条件 `B_b(m0) ∣ b`（`genB b m0 ∣ b`）
等价于：对每个极小置换 presenter（`σ : Type`、`Finite σ`、`δ 0 = 1`）
与每个 `r0 < m0`，非空语言时一步窗口计数正确
（`sc = genGW`），空语言时 `sc = 1`。
论文 (ii) 只在 `m0` 本身（`z = 0`）陈述，不含 `z * acc` 项；
一般 `m` 的充分性已在 `sc_gen_window_mul`。 -/
theorem sc_gen_exact_range (b m0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0) :
    genB b m0 ∣ b ↔
      ∀ (σ : Type) [Finite σ] (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ),
        δ 0 = 1 → MinimalPresenter b δ c0 F →
        ∀ r0 < m0,
          ((XP b δ c0 F).Nonempty →
            sc (LP b δ c0 F m0 r0) = genGW b m0 (by omega) δ F r0) ∧
          (XP b δ c0 F = ∅ →
            sc (LP b δ c0 F m0 r0) = 1) := by
  constructor
  · intro hdvd
    have hgen : GenHyp m0 b := (genHyp_iff_genB_dvd hb hm0).mpr hdvd
    intro σ _ δ c0 F hδ0 hmin r0 hr0
    constructor
    · intro hne
      exact sc_gen_window b m0 r0 hb hm0 hbn0 hgen hr0 δ c0 F hδ0 hmin hne
    · intro hempty
      exact sc_gen_empty b m0 r0 δ c0 F hempty
  · intro hRHS
    by_contra hnot
    have hnotgen : ¬ GenHyp m0 b :=
      fun hg => hnot ((genHyp_iff_genB_dvd hb hm0).mp hg)
    have hnotcop : ¬ Nat.Coprime (m0 / Nat.gcd m0 b) b := hnotgen
    by_cases hb2eq : b = 2
    · subst hb2eq
      apply hnotcop
      have hcop : Nat.Coprime m0 2 :=
        Nat.coprime_comm.1 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 hbn0)
      have hgcd : Nat.gcd m0 2 = 1 := hcop
      rw [hgcd, Nat.div_one]
      exact hcop
    · have hb3 : 3 ≤ b := by omega
      have hmin : MinimalPresenter b (digitSumDelta b) ⟨0, by omega⟩
          {⟨0, by omega⟩} := digitSum_minimal hb3
      have hne : (XP b (digitSumDelta b) ⟨0, by omega⟩ {⟨0, by omega⟩}).Nonempty :=
        ⟨0, by simp [XP, run_zero]⟩
      have hspec := (hRHS (Fin (b - 1)) (digitSumDelta b) ⟨0, by omega⟩
        {⟨0, by omega⟩} (digitSumDelta_zero b) hmin 0 hm0).1 hne
      have hnec := sc_gen_necessity b m0 hb hm0 hbn0 hnotcop
      exact (ne_of_lt hnec) hspec

end PPSpec
