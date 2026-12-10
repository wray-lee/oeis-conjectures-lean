import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Proofs.LU2109_Defs

open scoped Matrix

/-!
# LU2109 矩阵桥接（Lipka–Ulas 线，S2）

建立 Prouhet–Thue–Morse 系数 `t_n` 的二进制翻倍性质、降序 2×2 矩阵乘积 `mProd`、
块矩阵递推 `U (e + 1) = D * U e * D * U e`、行列式 `det (U e) = 1`，以及
`W_e = A_e * U_e * C`、`V_e = L_inv * (D * U_e * D * U_e) * C` 与 `(0,0)` 分量公式。
-/

namespace LU2109

/-! ### 1. 二进制数字和 `s2` 与符号 `t` 的基本恒等式 -/

lemma s2_double (n : ℕ) : s2 (2 * n) = s2 n := by
  by_cases hn : n = 0
  · subst hn; simp [s2_zero]
  · have hd : Nat.digits 2 (0 + 2 * n) = 0 :: Nat.digits 2 n :=
      Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
    simp only [s2] at hd ⊢
    rw [← Nat.zero_add (2 * n), hd, List.sum_cons, zero_add]

lemma s2_double_plus_one (n : ℕ) : s2 (2 * n + 1) = 1 + s2 n := by
  have hd : Nat.digits 2 (1 + 2 * n) = 1 :: Nat.digits 2 n :=
    Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  simp only [s2] at hd ⊢
  rw [Nat.add_comm (2 * n) 1, hd, List.sum_cons]

lemma t_double (n : ℕ) : t (2 * n) = t n := by
  simp only [t, s2_double]

lemma t_double_plus_one (n : ℕ) : t (2 * n + 1) = -t n := by
  simp only [t, s2_double_plus_one, pow_add, pow_one, neg_one_mul]

lemma t_one : t 1 = -1 := by
  have h := t_double_plus_one 0
  simpa [t_zero] using h

lemma s2_two_pow_add : ∀ {e j : ℕ}, j < 2 ^ e → s2 (2 ^ e + j) = 1 + s2 j
  | 0, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [s2_zero] using s2_double_plus_one 0
  | e + 1, j, hj => by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : k < 2 ^ e := by
          rw [pow_succ'] at hj
          omega
        have heq : 2 ^ (e + 1) + (k + k) = 2 * (2 ^ e + k) := by
          rw [pow_succ']
          ring
        have hk2 : k + k = 2 * k := by ring
        rw [heq, hk2, s2_double, s2_double, s2_two_pow_add hk]
      · have hk : k < 2 ^ e := by
          rw [pow_succ'] at hj
          omega
        have heq : 2 ^ (e + 1) + (2 * k + 1) = 2 * (2 ^ e + k) + 1 := by
          rw [pow_succ']
          ring
        rw [heq, s2_double_plus_one, s2_double_plus_one, s2_two_pow_add hk]

lemma t_two_pow_add {e j : ℕ} (hj : j < 2 ^ e) : t (2 ^ e + j) = -t j := by
  simp only [t, s2_two_pow_add hj, pow_add, pow_one, neg_one_mul]

lemma s2_two_pow_sub_one : ∀ e : ℕ, s2 (2 ^ e - 1) = e
  | 0 => s2_zero
  | e + 1 => by
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have heq : 2 ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 := by
        rw [pow_succ']
        omega
      rw [heq, s2_double_plus_one, s2_two_pow_sub_one e]
      ring

lemma t_two_pow_sub_one (e : ℕ) : t (2 ^ e - 1) = (-1 : ℤ) ^ e := by
  simp only [t, s2_two_pow_sub_one]

lemma t_two_pow_sub_two {e : ℕ} (he : 1 ≤ e) : t (2 ^ e - 2) = -(-1 : ℤ) ^ e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have heq : 2 ^ (k + 1) - 2 = 2 * (2 ^ k - 1) := by
    rw [pow_succ']
    omega
  rw [heq, t_double, t_two_pow_sub_one k, pow_succ]
  ring

lemma t_two_pow_sub_three {e : ℕ} (he : 2 ≤ e) : t (2 ^ e - 3) = -(-1 : ℤ) ^ e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    rw [pow_succ']
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have heq : 2 ^ (k + 2) - 3 = 2 * (2 ^ (k + 1) - 2) + 1 := by
    rw [pow_succ' _ (k + 1)]
    omega
  rw [heq, t_double_plus_one, t_two_pow_sub_two (by omega : 1 ≤ k + 1), pow_succ]
  ring

/-! ### 2. 2×2 矩阵定义、基本乘法与显式逆 -/

/-- 转移矩阵 `M(x) = !![x, 1; 1, 0]`。 -/
def M (x : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![x, 1; 1, 0]

/-- 符号翻转对角矩阵 `D = diag(1, -1)`。 -/
def D : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- 显式右逆 `C = M(t_0)⁻¹ * M(t_1)⁻¹ = !![1, 1; -1, 0]`。 -/
def C : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 0]

/-- 单步显式逆 `M_inv(x) = !![0, 1; 1, -x]`。 -/
def M_inv (x : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -x]

/-- `M(ε) * M(-ε)` 的显式左逆 `A_e(ε) = !![1, -ε; ε, 0]`。 -/
def A_e (ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -ε; ε, 0]

/-- `U_{e+1}` 前端五因子 `L_e(ε) = M(-ε) * M(ε) * M(ε) * M(-ε) * M(ε)`。 -/
def L_e (ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  M (-ε) * M ε * M ε * M (-ε) * M ε

/-- `L_e(ε)` 的显式五因子左逆。 -/
def L_inv (ε : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  M_inv ε * M_inv (-ε) * M_inv ε * M_inv ε * M_inv (-ε)

lemma M_mulVec (x u v : ℤ) : M x *ᵥ ![u, v] = ![x * u + v, u] := by
  ext i
  fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma det_M (x : ℤ) : (M x).det = -1 := by
  simp [M, Matrix.det_fin_two]

lemma det_D : D.det = -1 := by
  simp [D, Matrix.det_fin_two]

lemma D_mul_D : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

lemma M_neg (x : ℤ) : M (-x) = -(D * M x * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, D, Matrix.mul_apply, Fin.sum_univ_two]

lemma M_inv_mul (x : ℤ) : M_inv x * M x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M_inv, M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma C_right_cancel : M (t 1) * M (t 0) * C = 1 := by
  rw [t_one, t_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, C, Matrix.mul_apply, Fin.sum_univ_two]

lemma A_e_left_cancel {ε : ℤ} (hε : ε ^ 2 = 1) : A_e ε * (M ε * M (-ε)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A_e, M, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination hε
      | (refine Or.inr ?_; linear_combination -hε)

lemma L_inv_left_cancel (ε : ℤ) : L_inv ε * L_e ε = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L_inv, L_e, M_inv, M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma neg_one_pow_sq (e : ℕ) : ((-1 : ℤ) ^ e) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-! ### 3. 降序矩阵乘积 `mProd`、`h_column` 与 `U_double` -/

/-- 降序乘积 `M (f (lo + len - 1)) * ... * M (f lo)`，`len = 0` 时为 `1`。 -/
def mProd (f : ℕ → ℤ) (lo : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | len + 1 => M (f (lo + len)) * mProd f lo len

lemma mProd_add (f : ℕ → ℤ) (lo k : ℕ) :
    ∀ m : ℕ, mProd f lo (m + k) = mProd f (lo + k) m * mProd f lo k
  | 0 => by simp [mProd]
  | m + 1 => by
      have h1 : m + 1 + k = (m + k) + 1 := by omega
      have hidx : lo + (m + k) = lo + k + m := by omega
      rw [h1]
      simp only [mProd, hidx, mProd_add f lo k m, mul_assoc]

lemma h_column : ∀ N : ℕ, ![h (N + 1), h N] = (mProd t 2 N) *ᵥ ![1, 0]
  | 0 => by simp [mProd, h_one, h_zero]
  | N + 1 => by
      have hidx : 2 + N = N + 2 := by omega
      rw [h_rec N, mProd, hidx, ← Matrix.mulVec_mulVec, ← h_column N, M_mulVec]

lemma h_succ_eq_mProd (N : ℕ) : h (N + 1) = (mProd t 2 N) 0 0 := by
  have h0 := congr_fun (h_column N) 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact h0

/-- 完整块乘积 `U_e = M(t_{2^e - 1}) * ... * M(t_0)`。 -/
def U (e : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := mProd t 0 (2 ^ e)

/-- `W_e = M(t_{2^e - 3}) * ... * M(t_2)`（共 `2^e - 4` 个因子）。 -/
def W (e : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := mProd t 2 (2 ^ e - 4)

/-- `V_e = M(t_{2(2^e - 3)}) * ... * M(t_2)`（共 `2(2^e - 3) - 1` 个因子）。 -/
def V (e : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := mProd t 2 (2 * (2 ^ e - 3) - 1)

lemma mProd_two_pow_add {e : ℕ} :
    ∀ {k : ℕ}, k ≤ 2 ^ e → mProd t (2 ^ e) k = (-1 : ℤ) ^ k • (D * mProd t 0 k * D)
  | 0, _ => by simp [mProd, D_mul_D]
  | k + 1, hk => by
      have hk_lt : k < 2 ^ e := by omega
      have hk_le : k ≤ 2 ^ e := by omega
      have key : D * M (t k) * D * (D * mProd t 0 k * D)
          = D * (M (t k) * mProd t 0 k) * D := by
        calc D * M (t k) * D * (D * mProd t 0 k * D)
            = D * M (t k) * (D * D) * mProd t 0 k * D := by simp only [mul_assoc]
          _ = D * (M (t k) * mProd t 0 k) * D := by
                rw [D_mul_D, mul_one]; simp only [mul_assoc]
      simp only [mProd, zero_add]
      rw [t_two_pow_add hk_lt, M_neg, mProd_two_pow_add hk_le]
      simp only [neg_mul, mul_smul_comm]
      rw [key]
      simp [pow_succ, mul_smul, smul_neg]

theorem U_double {e : ℕ} (he : 1 ≤ e) : U (e + 1) = D * U e * D * U e := by
  unfold U
  have hpow : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
    rw [pow_succ']
    ring
  rw [hpow, mProd_add t 0 (2 ^ e) (2 ^ e), zero_add, mProd_two_pow_add le_rfl]
  have hev : Even (2 ^ e) := even_two.pow_of_ne_zero (by omega : e ≠ 0)
  rw [hev.neg_one_pow, one_smul]

theorem det_U : ∀ {e : ℕ}, 1 ≤ e → (U e).det = 1
  | 0, he => by omega
  | 1, _ => by
      simp [U, mProd, Matrix.det_mul, det_M]
  | e + 2, _ => by
      rw [U_double (by omega : 1 ≤ e + 1)]
      simp only [Matrix.det_mul, det_D, det_U (by omega : 1 ≤ e + 1)]
      ring

lemma U_det_entries {e : ℕ} (he : 1 ≤ e) :
    (U e) 0 0 * (U e) 1 1 - (U e) 0 1 * (U e) 1 0 = 1 := by
  rw [← Matrix.det_fin_two (U e)]
  exact det_U he

/-! ### 4. `W_e` 与 `V_e` 的矩阵桥接及 `(0,0)` 分量公式 -/

theorem W_bridge {e : ℕ} (he : 2 ≤ e) : W e = A_e ((-1 : ℤ) ^ e) * U e * C := by
  have h4 : 4 ≤ 2 ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have hsplit1 : 2 ^ e = (2 ^ e - 2) + 2 := by omega
  have hsplit2 : 2 ^ e - 2 = 2 + (2 ^ e - 4) := by omega
  have htop : mProd t (2 + (2 ^ e - 4)) 2 = M ((-1 : ℤ) ^ e) * M (-(-1 : ℤ) ^ e) := by
    simp only [mProd, mul_one]
    rw [show 2 + (2 ^ e - 4) + 1 = 2 ^ e - 1 by omega,
      show 2 + (2 ^ e - 4) + 0 = 2 ^ e - 2 by omega,
      t_two_pow_sub_one e, t_two_pow_sub_two (by omega : 1 ≤ e)]
  have hbot : mProd t 0 2 = M (t 1) * M (t 0) := by simp [mProd]
  have hU : U e = M ((-1 : ℤ) ^ e) * M (-(-1 : ℤ) ^ e) * W e * (M (t 1) * M (t 0)) := by
    unfold U W
    rw [hsplit1, mProd_add t 0 2 (2 ^ e - 2), zero_add, hsplit2,
      mProd_add t 2 (2 ^ e - 4) 2, htop, hbot]
    simp only [mul_assoc]
    rw [show 2 + (2 ^ e - 4) + 2 - 4 = 2 ^ e - 4 by omega]
  calc
    W e = 1 * W e * 1 := by simp
    _ = (A_e ((-1 : ℤ) ^ e) * (M ((-1 : ℤ) ^ e) * M (-(-1 : ℤ) ^ e))) * W e *
          (M (t 1) * M (t 0) * C) := by
          rw [A_e_left_cancel (neg_one_pow_sq e), C_right_cancel]
    _ = A_e ((-1 : ℤ) ^ e) *
          (M ((-1 : ℤ) ^ e) * M (-(-1 : ℤ) ^ e) * W e * (M (t 1) * M (t 0))) * C := by
          simp only [mul_assoc]
    _ = A_e ((-1 : ℤ) ^ e) * U e * C := by rw [← hU]

theorem V_bridge {e : ℕ} (he : 2 ≤ e) :
    V e = L_inv ((-1 : ℤ) ^ e) * (D * U e * D * U e) * C := by
  have h4 : 4 ≤ 2 ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have h8 : 8 ≤ 2 ^ (e + 1) := by
    rw [pow_succ']
    omega
  set m : ℕ := 2 * (2 ^ e - 3) - 1
  have hm : m = 2 ^ (e + 1) - 7 := by
    dsimp [m]
    rw [pow_succ']
    omega
  have hsplit1 : 2 ^ (e + 1) = (2 ^ (e + 1) - 2) + 2 := by omega
  have hsplit2 : 2 ^ (e + 1) - 2 = 5 + m := by omega
  have htop : mProd t (2 + m) 5 = L_e ((-1 : ℤ) ^ e) := by
    have hi4 : 2 + m + 4 = 2 ^ (e + 1) - 1 := by omega
    have hi3 : 2 + m + 3 = 2 ^ (e + 1) - 2 := by omega
    have hi2 : 2 + m + 2 = 2 ^ (e + 1) - 3 := by omega
    have hi1 : 2 + m + 1 = 2 * (2 ^ e - 2) := by
      rw [pow_succ'] at hm
      omega
    have hi0 : 2 + m + 0 = 2 * (2 ^ e - 3) + 1 := by
      rw [pow_succ'] at hm
      omega
    simp only [mProd, mul_one, hi4, hi3, hi2, hi1, hi0]
    rw [t_two_pow_sub_one (e + 1), t_two_pow_sub_two (by omega : 1 ≤ e + 1),
      t_two_pow_sub_three (by omega : 2 ≤ e + 1), t_double, t_two_pow_sub_two (by omega : 1 ≤ e),
      t_double_plus_one, t_two_pow_sub_three he]
    have hpow : (-1 : ℤ) ^ (e + 1) = -(-1 : ℤ) ^ e := by
      rw [pow_succ]
      ring
    simp only [L_e, hpow, neg_neg, mul_assoc]
  have hU1 : U (e + 1) = L_e ((-1 : ℤ) ^ e) * V e * (M (t 1) * M (t 0)) := by
    unfold U V
    change mProd t 0 (2 ^ (e + 1)) = L_e ((-1 : ℤ) ^ e) * mProd t 2 m * (M (t 1) * M (t 0))
    rw [hsplit1, mProd_add t 0 2 (2 ^ (e + 1) - 2), zero_add, hsplit2, mProd_add t 2 m 5, htop]
    simp only [mProd, mul_one, mul_assoc]
  calc
    V e = 1 * V e * 1 := by simp
    _ = (L_inv ((-1 : ℤ) ^ e) * L_e ((-1 : ℤ) ^ e)) * V e * (M (t 1) * M (t 0) * C) := by
          rw [L_inv_left_cancel, C_right_cancel]
    _ = L_inv ((-1 : ℤ) ^ e) * (L_e ((-1 : ℤ) ^ e) * V e * (M (t 1) * M (t 0))) * C := by
          simp only [mul_assoc]
    _ = L_inv ((-1 : ℤ) ^ e) * U (e + 1) * C := by rw [← hU1]
    _ = L_inv ((-1 : ℤ) ^ e) * (D * U e * D * U e) * C := by
          rw [U_double (by omega : 1 ≤ e)]

lemma h_a_eq_W_zero_zero {e : ℕ} (he : 2 ≤ e) : h (2 ^ e - 3) = (W e) 0 0 := by
  have h4 : 4 ≤ 2 ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have ha : 2 ^ e - 3 = (2 ^ e - 4) + 1 := by omega
  rw [ha, h_succ_eq_mProd]
  rfl

lemma h_two_a_eq_V_zero_zero {e : ℕ} (he : 2 ≤ e) : h (2 * (2 ^ e - 3)) = (V e) 0 0 := by
  have h4 : 4 ≤ 2 ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have h2a : 2 * (2 ^ e - 3) = (2 * (2 ^ e - 3) - 1) + 1 := by omega
  rw [h2a, h_succ_eq_mProd]
  rfl

theorem H_eq_even {e : ℕ} (he : 2 ≤ e) (hev : Even e) :
    h (2 ^ e - 3) = (U e) 0 0 - (U e) 0 1 - (U e) 1 0 + (U e) 1 1 := by
  rw [h_a_eq_W_zero_zero he, W_bridge he, hev.neg_one_pow]
  simp [A_e, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem H_eq_odd {e : ℕ} (he : 2 ≤ e) (hodd : ¬ Even e) :
    h (2 ^ e - 3) = (U e) 0 0 - (U e) 0 1 + (U e) 1 0 - (U e) 1 1 := by
  rw [h_a_eq_W_zero_zero he, W_bridge he, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]
  simp [A_e, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem K_eq_even {e : ℕ} (he : 2 ≤ e) (hev : Even e) :
    h (2 * (2 ^ e - 3)) =
      (U e) 0 0 ^ 2 - (U e) 0 0 * (U e) 0 1 - (U e) 0 0 * (U e) 1 0 +
      (U e) 0 1 * (U e) 1 1 + (U e) 1 0 * (U e) 1 1 - (U e) 1 1 ^ 2 := by
  rw [h_two_a_eq_V_zero_zero he, V_bridge he, hev.neg_one_pow]
  simp [L_inv, M_inv, D, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem K_eq_odd {e : ℕ} (he : 2 ≤ e) (hodd : ¬ Even e) :
    h (2 * (2 ^ e - 3)) =
      -(U e) 0 0 ^ 2 + (U e) 0 0 * (U e) 0 1 - (U e) 0 0 * (U e) 1 0 +
      2 * (U e) 0 1 * (U e) 1 0 - (U e) 0 1 * (U e) 1 1 +
      (U e) 1 0 * (U e) 1 1 - (U e) 1 1 ^ 2 := by
  rw [h_two_a_eq_V_zero_zero he, V_bridge he, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]
  simp [L_inv, M_inv, D, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

end LU2109
