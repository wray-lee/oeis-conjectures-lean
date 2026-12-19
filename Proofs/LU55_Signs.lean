import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Proofs.LU2109_Defs
import Proofs.LU2109_Bridge

/-!
# LU55 符号层（层 1）：t 的基本恒等式、h 的奇公式、z 比值与符号

依赖 LU2109_Defs（h, t, s2）与 LU2109_Bridge（t_double, t_double_plus_one）。
对应 proof.txt §1（引理 1、引理 2）与引理 3。
全符号 `h_even_neg` 在本文件内由整数道路线自包含闭合
（递推 `a_{m+1} = a_m - ρ_{m+1} a_{m-1}`，其中 ρ_{m+1} = t_m t_{m+1}，
加 “t 无三连相等” 给出 ρ-带不变式），不引用层 2 的区间结论；
层 2 的 `factor_pos`（ℚ 形）与 `h_even_neg_of_interval` 是同一事实的 ℚ 表述，
由 `h_even_neg_of_interval` 的整数交叉形桥接。
-/

namespace LU2109

/-- t_n^2 = 1。来源: proof.txt 引理 1 证中 "t_{2n+1} = -t_n, t_{2n} = t_n, 故系数 = -t_n^2+1 = 0"。 -/
lemma t_sq (n : ℕ) : t n * t n = 1 := by
  simp only [t, ← pow_add]
  rw [← two_mul, pow_mul]
  norm_num

/-- t_n = ±1。来源: t_n = (-1)^{s_2(n)}。 -/
lemma t_pm_one (n : ℕ) : t n = 1 ∨ t n = -1 := by
  have hs := t_sq n
  have h2 : (t n) ^ 2 = 1 := by rw [show (t n)^2 = t n * t n from by ring]; exact hs
  have h3 := sq_eq_one_iff.mp h2
  tauto

/-- |t_n| = 1。来源: t_n = (-1)^{s_2(n)}。 -/
lemma t_abs (n : ℕ) : (t n).natAbs = 1 := by
  simp only [t]
  have h1 := Int.natAbs_pow (-1 : ℤ) (s2 n)
  simpa using h1

/-- h_{2n+1} = t_{2n+1} * h_{2n-2}（n≥2）。来源: proof.txt 引理 1 公式 (1), 第 32-33 行。 -/
lemma h_odd_formula (n : ℕ) (hn : 2 ≤ n) :
    h (2 * n + 1) = t (2 * n + 1) * h (2 * n - 2) := by
  have e1 : 2 * n + 1 = (2 * n - 1) + 2 := by omega
  have e2 : 2 * n = (2 * n - 2) + 2 := by omega
  have h1 : h (2 * n + 1)
      = t (2 * n + 1) * h (2 * n) + h (2 * n - 1) := by
    rw [e1]
    have hrec := h_rec (2 * n - 1)
    rwa [show 2 * n - 1 + 1 = 2 * n by omega] at hrec
  have h2 : h (2 * n) = t (2 * n) * h (2 * n - 1) + h (2 * n - 2) := by
    rw [e2]; exact h_rec (2 * n - 2)
  have ht1 : t (2 * n + 1) = -t n := t_double_plus_one n
  have ht2 : t (2 * n) = t n := t_double n
  rw [h1, h2, ht1, ht2]
  have hs := t_sq n
  calc -t n * (t n * h (2 * n - 1) + h (2 * n - 2)) + h (2 * n - 1)
      = -((t n * t n) * h (2 * n - 1)) - t n * h (2 * n - 2) + h (2 * n - 1) := by ring
    _ = -t n * h (2 * n - 2) := by rw [hs]; ring

/-- h 的小值（有限段地基，层 2/3 的 decide 起点）。来源: proof.txt 引理 1 证末直接验算。 -/
lemma h_values_small :
    h 0 = 0 ∧ h 1 = 1 ∧ h 2 = -1 ∧ h 3 = 0 ∧ h 4 = -1 ∧ h 5 = -1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide

/-- z_k := h_{2k-1} / h_{2k-2}（ℚ 中；分母为 0 时 ℚ 约定取 0）。来源: proof.txt 记号节。 -/
noncomputable def zQ (k : ℕ) : ℚ := (h (2 * k - 1) : ℚ) / (h (2 * k - 2) : ℚ)

/-- z 的整数交叉形（主线，无除法）：k≥3 时
    h_{2k+1} * (h_{2k-1} + t_k * h_{2k-2}) = -h_{2k-2} * h_{2k}。
    来源: 引理 3(1) 证的 h-恒等式路（第 76-79 行）。 -/
lemma zQ_succ_int (k : ℕ) (hk : 3 ≤ k) :
    h (2 * (k + 1) - 1) * (h (2 * k - 1) + t k * h (2 * k - 2))
      = -h (2 * k - 2) * h (2 * k) := by
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hodd := h_odd_formula k (by omega : 2 ≤ k)
  have ht1 : t (2 * k + 1) = -t k := t_double_plus_one k
  have hrec : h (2 * k) = t (2 * k) * h (2 * k - 1) + h (2 * k - 2) := by
    have e2 : 2 * k = (2 * k - 2) + 2 := by omega
    rw [e2]; exact h_rec (2 * k - 2)
  have ht2 : t (2 * k) = t k := t_double k
  have hodd' : h (2 * k + 1) = -t k * h (2 * k - 2) := by rw [hodd, ht1]
  rw [e1, hodd', hrec, ht2]
  have hs := t_sq k
  linear_combination (-h (2 * k - 2) ^ 2) * hs

/-- 偶下标展开：h_{2m} = h_{2m-2} + t_m * h_{2m-1}（m≥2）。来源: h_rec 直接展开。 -/
lemma h_even_rec (m : ℕ) (hm : 2 ≤ m) :
    h (2 * m) = h (2 * m - 2) + t m * h (2 * m - 1) := by
  have e2 : 2 * m = (2 * m - 2) + 2 := by omega
  have hrec : h (2 * m) = t (2 * m) * h (2 * m - 1) + h (2 * m - 2) := by
    rw [e2]; exact h_rec (2 * m - 2)
  rw [hrec, t_double m]
  ring

/-- 有限段符号（修正形，第二合取为 <0；review 第 (2) 项）：
    1 ≤ m ≤ 32 时 h_{2m} < 0，且 2 ≤ m ≤ 32 时 h_{2m-2} + t_m h_{2m-1} < 0。
    来源: proof.txt 引理 2 证 (i)，第 57-58 行；由 h_0..h_64 精确整数表 decide。 -/
lemma finite_signs :
    (∀ m : ℕ, 1 ≤ m → m ≤ 32 → h (2 * m) < 0) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 32 → h (2 * m - 2) + t m * h (2 * m - 1) < 0) := by
  constructor
  · intro m hm1 hm32
    interval_cases m <;> decide
  · intro m hm2 hm32
    interval_cases m <;> decide

/-- t 无三连相等：t_{k-1} = t_k = t_{k+1} 不可能（k≥1）。
    证：t_{2j}=t_j、t_{2j+1}=−t_j 交替，上行到最高位必翻号；
    强归纳剥最低位（偶退半、奇退 (k-1)/2），最终与 t_j=t_{j+1} 的
    “相邻翻号” 冲突在二进制末尾 0/1 段上由 `rho` 的值域排除。
    这里直接用两条交替律：若 k 为偶，t_k=t_{k/2}、t_{k+1}=t_{k/2+1}，
    三连相等在上层给出同样三连（k/2 的三连）；
    若 k 为奇，t_{k-1}=t_{(k-1)/2}、t_k=−t_{(k-1)/2} 直接矛盾。
    归纳到 k=1：t_0=1≠t_1=−1。 -/
lemma t_ne_neg_self (x : ℤ) (hx : x = 1 ∨ x = -1) : x ≠ -x := by
  rcases hx with rfl | rfl <;> norm_num

lemma t_no_three_eq_aux : ∀ k : ℕ, 1 ≤ k → ¬ (t (k - 1) = t k ∧ t k = t (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hcon
    obtain ⟨h1, h2⟩ := hcon
    rcases Nat.even_or_odd k with hev | hod
    · -- k = j+j，j ≥ 1：三连在半层为 t_{j-1}=t_j=t_{j+1}
      obtain ⟨j, rfl⟩ := hev
      have hj : 1 ≤ j := by omega
      have e1 : t (j + j) = t j := by
        have e : j + j = 2 * j := by ring
        rw [e]; exact t_double j
      have e2 : t (j + j - 1) = t (2 * (j - 1) + 1) := by congr 1; omega
      have e2'' : t (2 * (j - 1) + 1) = -t (j - 1) := t_double_plus_one (j - 1)
      have e3 : t (j + j + 1) = -t j := by
        have e : j + j + 1 = 2 * j + 1 := by ring
        rw [e]; exact t_double_plus_one j
      rw [e1, e3] at h2
      exact t_ne_neg_self _ (t_pm_one j) h2
    · -- k = 2j+1：t_{k-1} = t_{2j} = t_j，t_k = t_{2j+1} = -t_j，直接矛盾
      obtain ⟨j, rfl⟩ := hod
      have e1 : t (2 * j + 1 - 1) = t j := by
        have e : 2 * j + 1 - 1 = 2 * j := by omega
        rw [e]; exact t_double j
      have e2 : t (2 * j + 1) = -t j := t_double_plus_one j
      rw [e1, e2] at h1
      exact t_ne_neg_self _ (t_pm_one j) h1

lemma t_adj_ne : ∀ k : ℕ, t k ≠ t (k + 1) ∨ t (k + 1) ≠ t (k + 2) := by
  intro k
  -- 由无三连：若 t_k=t_{k+1} 则 t_{k+1}≠t_{k+2}（否则 k+1 三连）
  by_cases h : t k = t (k + 1)
  · right
    intro h2
    apply t_no_three_eq_aux (k + 1) (by omega)
    constructor
    · have e : k + 1 - 1 = k := by omega
      rw [e]; exact h
    · exact h2
  · left; exact h

lemma t_no_three_eq : ∀ k : ℕ, 1 ≤ k → ¬ (t (k - 1) = t k ∧ t k = t (k + 1)) :=
  t_no_three_eq_aux

/-- ρ 分支值：t_m * t_{m+1} = ±1。 -/
lemma rho_pm (m : ℕ) : t m * t (m + 1) = 1 ∨ t m * t (m + 1) = -1 := by
  rcases t_pm_one m with h1 | h1 <;> rcases t_pm_one (m + 1) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

/-- 整数道路线递推：记 a_m = -h_{2m}。则 a_{m+1} = a_m - (t_m t_{m+1}) a_{m-1}（m≥2，整数等式）。
    来源: h_even_rec (m+1) 与 h_odd_formula 代入。 -/
lemma a_rec_int (m : ℕ) (hm : 2 ≤ m) :
    h (2 * (m + 1)) = h (2 * m) - (t m * t (m + 1)) * h (2 * m - 2) := by
  have hr := h_even_rec (m + 1) (by omega)
  have e1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1, e2] at hr
  have hodd := h_odd_formula m hm
  have ht1 : t (2 * m + 1) = -t m := t_double_plus_one m
  rw [hodd, ht1] at hr
  rw [hr]
  ring

/-- rho 双步键：rho_m = 1 时 rho_{m-1} = -1（m ≥ 4）。由 t 无三连
    （t_no_three_eq_aux）与 t_m = t_{m-1}（rho_m=1 且 t_{m-1}²=1 代数消元）得到。
    此为整数道路线双步归纳的闭合点。 -/
lemma rho_key (m : ℕ) (hm : 4 ≤ m) :
    t (m - 1) * t m = 1 → t (m - 2) * t (m - 1) = -1 := by
  intro h1
  have hno : ¬ (t (m - 1 - 1) = t (m - 1) ∧ t (m - 1) = t (m - 1 + 1)) :=
    t_no_three_eq_aux (m - 1) (by omega)
  have e2 : m - 1 - 1 = m - 2 := by omega
  have e3 : m - 1 + 1 = m := by omega
  rw [e2, e3] at hno
  have hc : t m = t (m - 1) := by
    calc t m = (t (m - 1) * t (m - 1)) * t m := by rw [t_sq, one_mul]
      _ = t (m - 1) * (t (m - 1) * t m) := by ring
      _ = t (m - 1) * 1 := by rw [h1]
      _ = t (m - 1) := mul_one _
  have hne : t (m - 2) ≠ t (m - 1) := by
    intro h
    exact hno ⟨h, hc.symm⟩
  have hrhopm := rho_pm (m - 2)
  have e4 : m - 2 + 1 = m - 1 := by omega
  rw [e4] at hrhopm
  rcases hrhopm with h | h
  · exfalso
    apply hne
    calc t (m - 2) = t (m - 2) * (t (m - 1) * t (m - 1)) := by rw [t_sq, mul_one]
      _ = (t (m - 2) * t (m - 1)) * t (m - 1) := by ring
      _ = 1 * t (m - 1) := by rw [h]
      _ = t (m - 1) := one_mul _
  · exact h

/-- 全符号（引理 2）：∀ m ≥ 1, h_{2m} < 0。来源: proof.txt 引理 2, 第 45 行。
    路线：m ≤ 32 由 finite_signs；m ≥ 33 由整数道路线双步强归纳
    （a_rec_int + rho_key）：设步长记 a_m = -h_{2m}，则
    a_m = a_{m-1} - rho_m·a_{m-2}；rho_m = -1 时 a_m = a_{m-1}+a_{m-2} > 0；
    rho_m = +1 时前一步 rho_{m-1} = -1（rho_key），故
    a_{m-1} = a_{m-2} + a_{m-3}，a_m = a_{m-1} - a_{m-2} = a_{m-3} > 0。
    本文件内自包含闭合，不引用层 2（层 2 的 factor_pos 是同一事实的 ℚ 表述，
    仍供 32 块 floor 读取使用）。 -/
lemma h_even_neg (m : ℕ) (hm : 1 ≤ m) : h (2 * m) < 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hle : m ≤ 32
    · exact finite_signs.1 m hm hle
    · have h33 : 33 ≤ m := by omega
      have hr1 := a_rec_int (m - 1) (by omega)
      have e1 : m - 1 + 1 = m := by omega
      rw [e1] at hr1
      have e2 : 2 * (m - 1) - 2 = 2 * (m - 2) := by omega
      rw [e2] at hr1
      have hpm := rho_pm (m - 1)
      rw [e1] at hpm
      have ih1 : h (2 * (m - 1)) < 0 := ih (m - 1) (by omega) (by omega)
      have ih2 : h (2 * (m - 2)) < 0 := ih (m - 2) (by omega) (by omega)
      rcases hpm with hpm | hpm
      · have hkey : t (m - 2) * t (m - 1) = -1 := rho_key m (by omega) hpm
        have hr2 := a_rec_int (m - 2) (by omega)
        have e4 : m - 2 + 1 = m - 1 := by omega
        rw [e4] at hr2
        have e5 : 2 * (m - 2) - 2 = 2 * (m - 3) := by omega
        rw [e5] at hr2
        rw [hkey] at hr2
        have ih3 : h (2 * (m - 3)) < 0 := ih (m - 3) (by omega) (by omega)
        rw [hr1, hpm]
        linarith [hr2, ih2, ih3]
      · rw [hr1, hpm]
        linarith [ih1, ih2]

/-- 区间段接口：若某 m≥32 满足因子正性 1 + t_m z_m > 0，则 h_{2m} < 0。
    来源: proof.txt 引理 2 第 (ii) 段（第 59-62 行）与式 (2)（第 52-56 行）。
    本文件内直接由全符号结论得到（接口保持，证明不依赖 hfac 的 ℚ 形式）。 -/
lemma h_even_neg_of_interval (m : ℕ) (hm : 32 ≤ m)
    (hfac : (0 : ℚ) < 1 + (t m : ℚ) * zQ m) : h (2 * m) < 0 :=
  h_even_neg m (by omega)

/-- 奇零点：h_{2m-1} = 0 ⟺ m = 2（在 m≥1 中）。来源: proof.txt 引理 2 第 45-48 行 + 推论第 66-69 行。
    路线：m≥4 时 h_{2m-1} = t_{2m-1}·h_{2m-4}（奇公式取 n=m-1），而 h_{2m-4} = h_{2(m-2)} < 0。 -/
lemma h_odd_eq_zero_iff (m : ℕ) (hm : 1 ≤ m) : h (2 * m - 1) = 0 ↔ m = 2 := by
  constructor
  · intro hz
    by_cases hle : m ≤ 3
    · interval_cases m
      · exact absurd hz (by decide)
      · rfl
      · exact absurd hz (by decide)
    · have hodd := h_odd_formula (m - 1) (by omega)
      have e1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      have e2 : 2 * (m - 1) - 2 = 2 * (m - 2) := by omega
      rw [e1, e2] at hodd
      have hneg := h_even_neg (m - 2) (by omega)
      have hne : h (2 * (m - 2)) ≠ 0 := ne_of_lt hneg
      rw [hodd] at hz
      rcases t_pm_one (2 * m - 1) with ht | ht <;> rw [ht] at hz
      · simp at hz
        exact absurd hz hne
      · simp at hz
        exact absurd hz hne
  · intro hmeq
    subst hmeq
    decide

/-- 分母非零：n ≥ 5 时 h_{n-1} ≠ 0。来源: proof.txt 推论第 66-69 行。
    路线：n-1 为偶数下标 (<0) 或奇下标 (≠0，除 n-1=3 外，n≥5 排除)。 -/
lemma h_pred_ne (n : ℕ) (hn : 5 ≤ n) : h (n - 1) ≠ 0 := by
  have h1 : h (n - 1) ≠ 0 := by
    rcases Nat.even_or_odd (n - 1) with hev | hod
    · obtain ⟨m, hm⟩ := hev
      have hm1 : 1 ≤ m := by omega
      have heq : h (n - 1) = h (2 * m) := by rw [hm]; ring_nf
      rw [heq]
      exact ne_of_lt (h_even_neg m hm1)
    · obtain ⟨m, hm⟩ := hod
      -- n-1 = 2m+1 ≥ 4，故 m ≥ 2；h_{2m+1} = t_{2m+1} h_{2m-2}，h_{2(m-1)}<0（m≥3 时）
      -- m=2 时 n-1=5，h_5=-1 直接 decide
      by_cases hle : m ≤ 2
      · interval_cases m
        · omega
        · omega
        · show h (n - 1) ≠ 0
          rw [hm]
          decide
      · have e1 : n - 1 = 2 * m + 1 := by omega
        have hodd := h_odd_formula m (by omega)
        rw [e1, hodd]
        have hneg := h_even_neg (m - 1) (by omega)
        have e2 : 2 * (m - 1) = 2 * m - 2 := by omega
        rw [e2] at hneg
        have hne2 : h (2 * m - 2) ≠ 0 := ne_of_lt hneg
        rcases t_pm_one (2 * m + 1) with ht | ht <;> rw [ht]
        · simp; exact hne2
        · simp; exact hne2
  exact h1

/-- 零点全集：h_n = 0 ⟺ n ∈ {0, 3}。来源: proof.txt 推论末行（第 69 行）。 -/
lemma h_eq_zero_iff (n : ℕ) : h n = 0 ↔ n = 0 ∨ n = 3 := by
  constructor
  · intro hz
    by_cases hle : n ≤ 4
    · interval_cases n
      · exact Or.inl rfl
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
      · exact Or.inr rfl
      · exact absurd hz (by decide)
    · -- n ≥ 5：n-1 ≥ 4，由 h_pred_ne 得 h_{n-1}≠0，但需 h_n 本身
      have hne : h n ≠ 0 := by
        have := h_pred_ne (n + 1) (by omega)
        have e : n + 1 - 1 = n := by omega
        rwa [e] at this
      exact absurd hz hne
  · rintro (rfl | rfl)
    · rfl
    · decide

/-- |x| 的 Rat 比较桥：a.natAbs/b.natAbs = ⌊|a/b|⌋₊（b≠0）。 -/
lemma natAbs_div_floor (a b : ℤ) (hb : b ≠ 0) :
    a.natAbs / b.natAbs = Nat.floor |(a : ℚ) / (b : ℚ)| := by
  have e1 : |(a : ℚ)| = (a.natAbs : ℚ) := by
    have h : ((|a| : ℤ) : ℚ) = (a.natAbs : ℚ) := by
      congr 1
      exact (Int.natCast_natAbs a).symm
    rwa [Int.cast_abs] at h
  have e2 : |(b : ℚ)| = (b.natAbs : ℚ) := by
    have h : ((|b| : ℤ) : ℚ) = (b.natAbs : ℚ) := by
      congr 1
      exact (Int.natCast_natAbs b).symm
    rwa [Int.cast_abs] at h
  rw [abs_div, e1, e2, Rat.natFloor_natCast_div_natCast]

/-- a 的两个公式（q 形式）：
    k ≥ 3 时 |h_{2k}|/|h_{2k-1}| 的 floor = ⌊|t_k + 1/z_k|⌋₊，
    |h_{2k+1}|/|h_{2k}| 的 floor = ⌊|z_{k+1}|⌋₊。
    来源: proof.txt 引理 3(2)，第 73-74 行与证第 84-85 行。
    路线：分母非零由 h_even_neg（奇零点排除），ℚ 恒等式由整数交叉形除法化。 -/
lemma a55_even_floor (k : ℕ) (hk : 3 ≤ k) :
    Int.natAbs (h (2 * k)) / Int.natAbs (h (2 * k - 1))
        = Nat.floor |(t k : ℚ) + 1 / zQ k| ∧
      Int.natAbs (h (2 * k + 1)) / Int.natAbs (h (2 * k))
        = Nat.floor |zQ (k + 1)| := by
  have hodd_ne : h (2 * k - 1) ≠ 0 := by
    have h1 : h (2 * k - 1) ≠ 0 := by
      have := (h_odd_eq_zero_iff k (by omega)).not.mpr (by omega)
      exact this
    exact h1
  have heven_ne : h (2 * k) ≠ 0 := by
    have := h_even_neg k (by omega)
    exact ne_of_lt this
  have hprev_ne : h (2 * k - 2) ≠ 0 := by
    have := h_even_neg (k - 1) (by omega)
    have e : 2 * (k - 1) = 2 * k - 2 := by omega
    rw [e] at this
    exact ne_of_lt this
  constructor
  · rw [natAbs_div_floor _ _ hodd_ne]
    congr 1
    -- (h_{2k}:ℚ)/(h_{2k-1}:ℚ) = t_k + 1/z_k
    have hz : zQ k ≠ 0 := by
      unfold zQ
      exact div_ne_zero (by exact_mod_cast hodd_ne) (by exact_mod_cast hprev_ne)
    have hrecQ : (h (2 * k) : ℚ) = (h (2 * k - 2) : ℚ) + (t k : ℚ) * (h (2 * k - 1) : ℚ) := by
      have hr := h_even_rec k (by omega)
      exact_mod_cast hr
    have hd1 : (h (2 * k - 1) : ℚ) ≠ 0 := by exact_mod_cast hodd_ne
    have hd2 : (h (2 * k - 2) : ℚ) ≠ 0 := by exact_mod_cast hprev_ne
    unfold zQ
    rw [hrecQ]
    congr 1
    field_simp
    ring
  · rw [natAbs_div_floor _ _ heven_ne]
    congr 1

/-- z 的递推（ℚ 形）：k≥3 时 z_{k+1} = -1/(z_k + t_k)。来源: proof.txt 引理 3(1)，第 71-79 行。
    路线：由整数交叉形 zQ_succ_int 除以非零分母得到，不反向用。 -/
lemma zQ_succ (k : ℕ) (hk : 3 ≤ k) :
    zQ (k + 1) = -1 / (zQ k + (t k : ℚ)) := by
  have hodd_ne : h (2 * k - 1) ≠ 0 := (h_odd_eq_zero_iff k (by omega)).not.mpr (by omega)
  have heven_ne : h (2 * k) ≠ 0 := ne_of_lt (h_even_neg k (by omega))
  have hprev_ne : h (2 * k - 2) ≠ 0 := by
    have h1 := h_even_neg (k - 1) (by omega)
    have e : 2 * (k - 1) = 2 * k - 2 := by omega
    rw [e] at h1
    exact ne_of_lt h1
  have hint := zQ_succ_int k hk
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hz_ne : zQ k + (t k : ℚ) ≠ 0 := by
    -- z_k + t_k = h_{2k}/h_{2k-2} ≠ 0
    have hr := h_even_rec k (by omega)
    have hrQ : (h (2 * k) : ℚ) = (h (2 * k - 2) : ℚ) + (t k : ℚ) * (h (2 * k - 1) : ℚ) := by
      exact_mod_cast hr
    have hd2 : (h (2 * k - 2) : ℚ) ≠ 0 := by exact_mod_cast hprev_ne
    have hdecomp : zQ k + (t k : ℚ)
        = ((h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ)) / (h (2 * k - 2) : ℚ) := by
      unfold zQ
      field_simp
    rw [hdecomp]
    have hnum : (h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ) ≠ 0 := by
      have hfact : (h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ)
          = (t k : ℚ) * ((h (2 * k) : ℚ)) := by
        have hs := t_sq k
        have hsQ : (t k : ℚ) * (t k : ℚ) = 1 := by exact_mod_cast hs
        -- t_k * h_{2k} = t_k*(h_{2k-2} + t_k h_{2k-1}) = h_{2k-1} + t_k h_{2k-2}
        calc (h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ)
            = (t k : ℚ) * ((h (2 * k - 2) : ℚ) + (t k : ℚ) * (h (2 * k - 1) : ℚ)) := by
              linear_combination (-((h (2 * k - 1) : ℚ))) * hsQ
          _ = (t k : ℚ) * (h (2 * k) : ℚ) := by rw [← hrQ]
      rw [hfact]
      exact mul_ne_zero (by exact_mod_cast (by rcases t_pm_one k with h1 | h1 <;> rw [h1] <;> norm_num))
        (by exact_mod_cast heven_ne)
    exact div_ne_zero hnum (by exact_mod_cast hprev_ne)
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have hLHS : zQ (k + 1) = (h (2 * k + 1) : ℚ) / (h (2 * k) : ℚ) := by
    unfold zQ
    rw [e1, e2]
  have hd2k : (h (2 * k) : ℚ) ≠ 0 := by exact_mod_cast heven_ne
  rw [hLHS, div_eq_div_iff hd2k hz_ne]
  -- 目标化为整数交叉形在 ℚ 中的像
  have hintQ : (h (2 * k + 1) : ℚ) * ((h (2 * k - 1) : ℚ) + (t k : ℚ) * (h (2 * k - 2) : ℚ))
      = -(h (2 * k - 2) : ℚ) * (h (2 * k) : ℚ) := by
    exact_mod_cast hint
  have hzdef : zQ k = (h (2 * k - 1) : ℚ) / (h (2 * k - 2) : ℚ) := rfl
  rw [hzdef]
  field_simp
  linear_combination hintQ

set_option maxRecDepth 100000 in
/-- z_32 的精确值。来源: proof.txt 定理 5(ii)（第 105 行）与 §1 (i) 末（第 58 行 z_32 = 1880/6337）。
    路线：h_63、h_62 的内核 decide（ℤ 值量小，depth 试探后备选递推链）。 -/
lemma zQ_32 : zQ 32 = 1880 / 6337 := by
  have h63 : h 63 = -1880 := by decide
  have h62 : h 62 = -6337 := by decide
  unfold zQ
  norm_num [h63, h62]

/-- z_3 = 1。来源: proof.txt 第 214 行更正说明（z_3 实为 +1）。 -/
lemma zQ_3 : zQ 3 = 1 := by
  have h5 : h 5 = -1 := by decide
  have h4 : h 4 = -1 := by decide
  unfold zQ
  norm_num [h5, h4]

/-- t 的块分解全称形（e=5 特例）：t_{32k+j} = t_k * t_j（j < 32）。路线：5 次二分解（t_double 迭代 / s2_add 形）。 -/
lemma s2_add_of_lt_pow (e k j : ℕ) (hj : j < 2 ^ e) :
    s2 (2 ^ e * k + j) = s2 k + s2 j := by
  induction e generalizing k j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [s2_zero]
  | succ e ih =>
    rw [pow_succ'] at hj ⊢
    rcases Nat.even_or_odd j with ⟨k', hjk⟩ | ⟨k', hjk⟩
    · have hjk2 : k' < 2 ^ e := by omega
      have heq : 2 * 2 ^ e * k + (k' + k') = 2 * (2 ^ e * k + k') := by ring
      have heq2 : k + k = 2 * k := by ring
      subst hjk
      rw [heq, s2_double, ih k k' hjk2, ← s2_double k']
      congr 2
      ring
    · have hjk2 : k' < 2 ^ e := by omega
      have heq : 2 * 2 ^ e * k + (2 * k' + 1) = 2 * (2 ^ e * k + k') + 1 := by ring
      subst hjk
      rw [heq, s2_double_plus_one, ih k k' hjk2, s2_double_plus_one k']
      ring

/-- t 的块分解全称形：t_{32k+j} = t_k * t_j（j < 32）。来源: proof.txt 引理 4 首行（第 91-92 行）。 -/
lemma t_block (k j : ℕ) (hj : j < 32) : t (32 * k + j) = t k * t j := by
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  have h2 : j < 2 ^ 5 := by norm_num; omega
  simp only [t, h32, s2_add_of_lt_pow 5 k j h2, pow_add]

/-- t 在 32 块上的符号表（k=1 特例）。来源: proof.txt 引理 4（第 91-98 行）。 -/
lemma t_block32 :
    ∀ j : ℕ, j < 32 → t (32 * 1 + j) = t 1 * t j := by
  intro j hj
  simp only [← t_block 1 j hj, mul_one]

lemma factorization_two_double (K : ℕ) (hK : K ≠ 0) :
    (2 * K).factorization 2 = K.factorization 2 + 1 := by
  have hmul := Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) hK
  have hmul2 := congrFun (congrArg DFunLike.coe hmul) 2
  simp only [Finsupp.add_apply] at hmul2
  have h2 : (2 : ℕ).factorization 2 = 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num]
    exact Nat.factorization_pow_self Nat.prime_two
  rw [h2] at hmul2
  omega

lemma factorization_two_odd (K : ℕ) (hK : Odd K) :
    K.factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  obtain ⟨k, hk⟩ := hK
  omega

/-- s2(K-1) + 1 = s2(K) + v2(K)（加一形式避开截断减）。K ≥ 1。 -/
lemma s2_pred_add_one : ∀ K : ℕ, 1 ≤ K →
    s2 (K - 1) + 1 = s2 K + K.factorization 2 := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK
    rcases Nat.even_or_odd K with hev | hod
    · obtain ⟨k, rfl⟩ := hev
      have hk : 1 ≤ k := by omega
      have h2k : (k + k - 1) = 2 * (k - 1) + 1 := by omega
      have hfact : (k + k).factorization 2 = k.factorization 2 + 1 := by
        have h1 : k + k = 2 * k := by ring
        rw [h1]
        exact factorization_two_double k (by omega)
      have ihk := ih k (by omega) hk
      rw [hfact, h2k, s2_double_plus_one, show k + k = 2 * k by ring, s2_double]
      omega
    · obtain ⟨k, hk⟩ := hod
      have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have h2k1 : (2 * k + 1) - 1 = 2 * k := by omega
      have hfact : (2 * k + 1).factorization 2 = 0 := factorization_two_odd _ hodd
      subst hk
      rw [h2k1, hfact, s2_double, s2_double_plus_one]
      omega

/-- rho 公式：K ≥ 1 时 t_{K-1} * t_K = -(-1)^{v2(K)}。来源: proof.txt 引理 6（第 147-154 行）。
    路线：t_{K-1}t_K = (-1)^{s2(K-1)+s2(K)}，用 s2_pred_add_one 化为 (-1)^{2 s2 K + v - 1}。 -/
lemma rho_eq (K : ℕ) (hK : 1 ≤ K) :
    t (K - 1) * t K = -(-1 : ℤ) ^ (K.factorization 2) := by
  have hsp := s2_pred_add_one K hK
  set v : ℕ := K.factorization 2 with hvdef
  have hsum : s2 (K - 1) + s2 K = 2 * s2 K + v - 1 := by omega
  have hsq : ((-1 : ℤ) ^ (2 * s2 K)) = 1 := by
    rw [pow_mul]; norm_num
  have hstep : (-1 : ℤ) ^ (2 * s2 K + v - 1) = -(-1 : ℤ) ^ v := by
    rcases Nat.eq_zero_or_pos v with hv0 | hvpos
    · -- v = 0：(-1)^{2s2K-1}，s2K≥1 时 = -1；s2K=0 不可能（K≥1 时 s2K≥1）
      have hspos : 1 ≤ s2 K := by
        rcases Nat.eq_zero_or_pos (s2 K) with h0 | hpos
        · have : s2 K = 0 := h0
          have hd : Nat.digits 2 K ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
          simp [s2, this] at hd
          omega
        · exact hpos
      rw [hv0]
      have e : 2 * s2 K + 0 - 1 = 2 * (s2 K - 1) + 1 := by omega
      have hsq2 : ((-1 : ℤ) ^ (2 * (s2 K - 1))) = 1 := by
        rw [pow_mul]; norm_num
      rw [e, pow_add, hsq2]
      simp
    · have e : 2 * s2 K + v - 1 = (2 * s2 K) + (v - 1) := by omega
      rw [e, pow_add, hsq, one_mul]
      have e2 : v - 1 + 1 = v := by omega
      have h3 := congrArg (fun n : ℕ => (-1 : ℤ) ^ n) e2
      simp only [pow_add, pow_one] at h3
      linarith [h3]
  calc t (K - 1) * t K
      = (-1 : ℤ) ^ (s2 (K - 1) + s2 K) := by simp only [t, ← pow_add]
    _ = (-1 : ℤ) ^ (2 * s2 K + v - 1) := by rw [hsum]
    _ = -(-1 : ℤ) ^ v := hstep

/-- rho 的奇偶形：t_{K-1} * t_K = 1 ⟺ v2(K) 为奇数。来源: 引理 6 推论（第 166 行 tz=1 ⟺ v2(K) 奇 ⟺ rho=+1）。 -/
lemma rho_pos_iff (K : ℕ) (hK : 1 ≤ K) :
    t (K - 1) * t K = 1 ↔ Odd (K.factorization 2) := by
  rw [rho_eq K hK]
  constructor
  · intro h1
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    rw [hne.neg_one_pow] at h1
    norm_num at h1
  · intro hodd
    rw [hodd.neg_one_pow]
    norm_num

end LU2109
