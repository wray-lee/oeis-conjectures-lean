import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Proofs.LU2109_Bridge
import Proofs.LU2109_Values

/-!
# LU2109 多项式特化（Lipka–Ulas 线，S3）

四变量 `MvPolynomial (Fin 4) ℤ`（顺序 `p q r s`），`Δ = p*s - q*r - 1`。
直接用 `MvPolynomial.eval` 特化到 `U e` 四分量 `(p₀,q₀,r₀,s₀)`，
不走商环 `P ⧸ Ideal.span {Δ}` 归约：单理想下 `π H_e = 0` 不成立
（例 `(p,q,r,s)=(1,0,0,1)` 满足 `Δ=0` 但 `H_even=2`）。
与 Bridge 的 `H_eq`/`K_eq` 及 `U_det_entries` 拼接得到 C 修正版。
-/

namespace LU2109

noncomputable abbrev P : Type := MvPolynomial (Fin 4) ℤ

noncomputable abbrev pv : P := MvPolynomial.X 0
noncomputable abbrev qv : P := MvPolynomial.X 1
noncomputable abbrev rv : P := MvPolynomial.X 2
noncomputable abbrev sv : P := MvPolynomial.X 3

/-- `Δ = p*s - q*r - 1`。 -/
noncomputable def Δ : P := pv * sv - qv * rv - 1

/-- 偶分支 `H = p - q - r + s`。 -/
noncomputable def H_even : P := pv - qv - rv + sv

/-- 偶分支 `K = p^2 - p*q - p*r + q*s + r*s - s^2`。 -/
noncomputable def K_even : P := pv ^ 2 - pv * qv - pv * rv + qv * sv + rv * sv - sv ^ 2

/-- 奇分支 `H = p - q + r - s`。 -/
noncomputable def H_odd : P := pv - qv + rv - sv

/-- 奇分支 `K = -p^2 + p*q - p*r + 2*q*r - q*s + r*s - s^2`。 -/
noncomputable def K_odd : P := -pv ^ 2 + pv * qv - pv * rv + 2 * qv * rv - qv * sv + rv * sv - sv ^ 2

lemma even_polynomial_identity : K_even = (pv - sv) * H_even := by
  simp only [H_even, K_even]
  ring

lemma odd_polynomial_identity : K_odd + 2 = (sv - pv) * H_odd - 2 * Δ := by
  simp only [H_odd, K_odd, Δ]
  ring

/-- 特化赋值 `val = ![p₀, q₀, r₀, s₀]`。 -/
abbrev val (p₀ q₀ r₀ s₀ : ℤ) : Fin 4 → ℤ := ![p₀, q₀, r₀, s₀]

lemma eval_Δ {p₀ q₀ r₀ s₀ : ℤ} (hdet : p₀ * s₀ - q₀ * r₀ = 1) :
    MvPolynomial.eval (val p₀ q₀ r₀ s₀) Δ = 0 := by
  simp [Δ, val, hdet]

lemma eval_H_even (p₀ q₀ r₀ s₀ : ℤ) :
    MvPolynomial.eval (val p₀ q₀ r₀ s₀) H_even = p₀ - q₀ - r₀ + s₀ := by
  simp [H_even, val, pv, qv, rv, sv]

lemma eval_K_even (p₀ q₀ r₀ s₀ : ℤ) :
    MvPolynomial.eval (val p₀ q₀ r₀ s₀) K_even =
      p₀ ^ 2 - p₀ * q₀ - p₀ * r₀ + q₀ * s₀ + r₀ * s₀ - s₀ ^ 2 := by
  simp [K_even, val, pv, qv, rv, sv]

lemma eval_H_odd (p₀ q₀ r₀ s₀ : ℤ) :
    MvPolynomial.eval (val p₀ q₀ r₀ s₀) H_odd = p₀ - q₀ + r₀ - s₀ := by
  simp [H_odd, val, pv, qv, rv, sv]

lemma eval_K_odd (p₀ q₀ r₀ s₀ : ℤ) :
    MvPolynomial.eval (val p₀ q₀ r₀ s₀) K_odd =
      -p₀ ^ 2 + p₀ * q₀ - p₀ * r₀ + 2 * q₀ * r₀ - q₀ * s₀ + r₀ * s₀ - s₀ ^ 2 := by
  simp [K_odd, val, pv, qv, rv, sv]

/-- C 修正版：`e ≥ 2` 时 `h_(2a) ≡ (if Even e then 0 else -2) [ZMOD h_a]`，`a = 2^e - 3`。 -/
theorem corrected_C {e : ℕ} (he : 2 ≤ e) :
    h (2 * (2 ^ e - 3)) ≡
      if Even e then 0 else -2 [ZMOD h (2 ^ e - 3)] := by
  rcases Nat.even_or_odd e with hev | hodd
  · rw [if_pos hev]
    set p₀ := (U e) 0 0 with hp
    set q₀ := (U e) 0 1 with hq
    set r₀ := (U e) 1 0 with hr
    set s₀ := (U e) 1 1 with hs
    have hH := H_eq_even he hev
    have hK := K_eq_even he hev
    have hid := congrArg (MvPolynomial.eval (val p₀ q₀ r₀ s₀)) even_polynomial_identity
    have epv : MvPolynomial.eval (val p₀ q₀ r₀ s₀) pv = p₀ := by simp [val, pv]
    have esv : MvPolynomial.eval (val p₀ q₀ r₀ s₀) sv = s₀ := by simp [val, sv]
    simp only [map_mul, map_sub, eval_K_even, eval_H_even, epv, esv] at hid
    rw [← hH, ← hK] at hid
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨p₀ - s₀, by linarith [hid]⟩
  · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    set p₀ := (U e) 0 0 with hp
    set q₀ := (U e) 0 1 with hq
    set r₀ := (U e) 1 0 with hr
    set s₀ := (U e) 1 1 with hs
    have hdet : p₀ * s₀ - q₀ * r₀ = 1 := U_det_entries (by omega)
    have hH := H_eq_odd he (Nat.not_even_iff_odd.mpr hodd)
    have hK := K_eq_odd he (Nat.not_even_iff_odd.mpr hodd)
    have hid := congrArg (MvPolynomial.eval (val p₀ q₀ r₀ s₀)) odd_polynomial_identity
    have epv : MvPolynomial.eval (val p₀ q₀ r₀ s₀) pv = p₀ := by simp [val, pv]
    have esv : MvPolynomial.eval (val p₀ q₀ r₀ s₀) sv = s₀ := by simp [val, sv]
    simp only [map_add, map_sub, map_mul, map_ofNat, eval_K_odd, eval_H_odd, eval_Δ hdet, epv, esv] at hid
    rw [← hH, ← hK] at hid
    apply Int.modEq_iff_dvd.mpr
    use p₀ - s₀
    linarith [hid]

/-- 冻结陈述的具名副本（证明用），陈述与冻结稿 `corrected_C` 逐字一致，仅命名空间不同。 -/
theorem corrected_C_stmt {e : ℕ} (he : 2 ≤ e) :
    h (2 * (2 ^ e - 3)) ≡
      if Even e then 0 else -2 [ZMOD h (2 ^ e - 3)] :=
  corrected_C he

/-- 猜想 5.2 第一条：`e = 2n`，`n ≥ 1`。 -/
theorem conjecture_5_2_first {n : ℕ} (hn : 1 ≤ n) :
    h (2 * (2 ^ (2 * n) - 3)) ≡ 0 [ZMOD h (2 ^ (2 * n) - 3)] := by
  have hev : Even (2 * n) := ⟨n, by ring⟩
  have hC := corrected_C (e := 2 * n) (by omega)
  rw [if_pos hev] at hC
  exact hC

end LU2109
