import Proofs.NCTD_Defs
import Proofs.TD_Coprime
import Mathlib.Data.Nat.Factorization.Basic

/-!
# r41 NCTD：对齐算术（proof.md Lemma A）

`B = Bpart b k`，`K0 = k/B`，`Q1 = b/B`，`t = ⌊k(b−1)/b⌋`（即 `TD.thresh`），
`δ = k(b−1) − b·t`。填充路线：`Bpart` 的 `p`-adic 刻画
（`Nat.gcd k (b^k)`）需把 gcd 逐素因子论证写出，`δ ≥ 1`、t 分解
`t = (B−1)·K0 + s_t` 等纯由 `gcd(K0,b)=1` 与整除推出（仿
`TD_Coprime.thresh_bounds`/`delta_pos`，去掉互素假设换对齐假设）。
已证（Round 1 + Round 2，2026-12-14）：`thresh_bounds_nc`、`B_lt_b`、`two_le_B`、
`coprime_K0_b`、`delta_pos_nc`、`t_eq`、`st_eq_t0_iff`、`carry_nc`、`s4_closed`、
`succ_mod_k_of_s`（本模块 0 sorry）。
-/

namespace NCTD

open EJC28P12

/- 设定参数包在各引理里就地展开（不另设结构）；下文记号：
`B := Bpart b k`、`K0 := k / B`、`Q1 := b / B`、`t := TD.thresh b k`、
`δ := k * (b - 1) - b * t`。主设定三条：`¬ b ∣ k`、`1 < Nat.gcd k b`、
`B ∣ b`，外加 `3 ≤ b`。 -/

/-- 【已证，纯复用】`TD.thresh_bounds`：`b*t ≤ k*(b−1) ∧ k*(b−1) < b*(t+1)`。
原文假设 `Nat.Coprime k b` 只用于推出 `0<k`，此处改传 `0<k`
（对齐设定下由 `¬ b ∣ k` 得 `k ≥ 1`，填充时先证）；签名直接透传 TD 版
需要互素，故这里给出无互素版，证明体仿 `TD_Coprime.lean:87-108` 逐行改（S）。 -/
lemma thresh_bounds_nc (b k : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k) :
    b * TD.thresh b k ≤ k * (b - 1) ∧ k * (b - 1) < b * (TD.thresh b k + 1) := by
  have hdm := Nat.div_add_mod (k * (b - 1)) b
  have hmodlt : k * (b - 1) % b < b := Nat.mod_lt _ (by omega)
  have ht : TD.thresh b k = k * (b - 1) / b := rfl
  rw [ht]
  have hmul : b * (k * (b - 1) / b) ≤ k * (b - 1) := by
    have h : (k * (b - 1) / b) * b ≤ k * (b - 1) := Nat.div_mul_le_self _ _
    omega
  have hlt : k * (b - 1) < b * (k * (b - 1) / b + 1) := by
    have e : b * (k * (b - 1) / b + 1) = (k * (b - 1) / b) * b + b := by ring
    rw [e]
    have hcomm : (k * (b - 1) / b) * b = b * (k * (b - 1) / b) := Nat.mul_comm _ _
    omega
  exact ⟨hmul, hlt⟩

lemma le_two_pow_aux (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Lemma A(i)（proof.md:44-45）：`B∣b` 与 `¬b∣k` 给 `B<b`，从而 `Q1 ≥ 2`。证明：`B=b` 时 `k=B·K0=b·K0` 与 `¬b∣k` 矛盾。S。 -/
lemma B_lt_b (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk3 : Bpart b k ∣ b) :
    Bpart b k < b := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hle : Bpart b k ≤ b := Nat.le_of_dvd (by omega) hk3
  rcases eq_or_lt_of_le hle with h | h
  · exfalso
    apply hk1
    rw [← h]
    exact hBdk
  · exact h

/-- Lemma A(ii-readiness)：`2 ≤ B`。由 `1 < gcd k b` 与 `gcd∣B∣b`（Bpart 本质是 gcd 的约数部分，填充时先证 `Nat.gcd k b ∣ Bpart b k`，M）。 -/
lemma two_le_B (b k : ℕ) (hb : 3 ≤ b) (hkpos : 0 < k) (hk2 : 1 < Nat.gcd k b) :
    2 ≤ Bpart b k := by
  obtain ⟨q, hq, hqgcd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd k b ≠ 1 by omega)
  have hqk : q ∣ k := dvd_trans hqgcd (Nat.gcd_dvd_left k b)
  have hqb : q ∣ b := dvd_trans hqgcd (Nat.gcd_dvd_right k b)
  have hBq : (Bpart b k).factorization q = k.factorization q := by
    have hkne : k ≠ 0 := by omega
    have h1 := Nat.factorization_gcd hkne (pow_ne_zero k (by omega : b ≠ 0))
    have h2 : (b ^ k).factorization q = k * b.factorization q := by
      rw [Nat.factorization_pow]
      rfl
    have hbfac : 1 ≤ b.factorization q :=
      (hq.dvd_iff_one_le_factorization (by omega : b ≠ 0)).1 hqb
    unfold Bpart
    rw [h1, Finsupp.inf_apply, h2]
    apply min_eq_left
    have hle1 : k.factorization q ≤ k := by
      have hpow : k ≤ 2 ^ k := le_two_pow_aux k
      have hle : k ≤ q ^ k :=
        le_trans hpow (Nat.pow_le_pow_left hq.two_le k)
      exact Nat.factorization_le_of_le_pow hle
    calc k.factorization q ≤ k := hle1
      _ ≤ k * b.factorization q := Nat.le_mul_of_pos_right k (by omega)
  have hpos : 0 < (Bpart b k).factorization q := by
    rw [hBq]
    exact hq.factorization_pos_of_dvd (by omega : k ≠ 0) hqk
  have hBne : Bpart b k ≠ 0 := by
    unfold Bpart
    exact (Nat.gcd_pos_of_pos_left _ hkpos).ne'
  have hqdvdB : q ∣ Bpart b k := (hq.dvd_iff_one_le_factorization hBne).2 hpos
  have hqle : q ≤ Bpart b k := Nat.le_of_dvd (Nat.pos_of_ne_zero hBne) hqdvdB
  have hq2 : 2 ≤ q := hq.two_le
  omega

/-- Lemma A 前置（proof.md:18-19）：`gcd(K0,b)=1`，即 `Bpart` 切出的部分与 b 互素。填充路线：`Nat.factorization` 逐素因子，或 `Nat.Coprime` 的 gcd 定义加 `dvd_gcd`/`gcd_dvd` 双向；`Bpart b k = gcd k (b^k)` 的素幂刻画见蓝图。M/L。 -/
lemma coprime_K0_b (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    Nat.Coprime (k / Bpart b k) b := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hbpos : 0 < b := by omega
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hBne : Bpart b k ≠ 0 := by omega
  have hkne : k ≠ 0 := by omega
  have hK0ne : k / Bpart b k ≠ 0 := by
    have hpos := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
    omega
  have hfacB : ∀ q : ℕ, (Bpart b k).factorization q =
      min (k.factorization q) ((b ^ k).factorization q) := by
    intro q
    have h1 := Nat.factorization_gcd hkne (pow_ne_zero k (by omega : b ≠ 0))
    unfold Bpart
    rw [h1]
    exact Finsupp.inf_apply _ _ _
  have hfac_pow : ∀ q : ℕ, (b ^ k).factorization q = k * b.factorization q := by
    intro q
    rw [Nat.factorization_pow]
    rfl
  have hle_all : ∀ j : ℕ, k.factorization j ≤ k := by
    intro j
    have hpow : k ≤ 2 ^ k := le_two_pow_aux k
    by_cases hj : j.Prime
    · have hle : k ≤ j ^ k :=
        le_trans hpow (Nat.pow_le_pow_left hj.two_le k)
      exact Nat.factorization_le_of_le_pow hle
    · rw [Nat.factorization_eq_zero_of_not_prime k hj]
      exact Nat.zero_le k
  have hK0fac : ∀ q : ℕ, q.Prime → q ∣ b → (k / Bpart b k).factorization q = 0 := by
    intro q hq hqb
    have hbfac : 1 ≤ b.factorization q :=
      (hq.dvd_iff_one_le_factorization (by omega : b ≠ 0)).1 hqb
    have hle1 : k.factorization q ≤ k := hle_all q
    have hBq : (Bpart b k).factorization q = k.factorization q := by
      rw [hfacB q, hfac_pow q]
      apply min_eq_left
      calc k.factorization q ≤ k := hle1
        _ ≤ k * b.factorization q := Nat.le_mul_of_pos_right k (by omega)
    have hdivfac := Nat.factorization_div hBdk
    have h2 := congrFun (congrArg DFunLike.coe hdivfac) q
    have h3 : (k / Bpart b k).factorization q = k.factorization q - (Bpart b k).factorization q := h2
    rw [hBq, Nat.sub_self] at h3
    exact h3
  apply Nat.coprime_of_dvd'
  intro q hq hqd1 hqd2
  have hpos : 1 ≤ (k / Bpart b k).factorization q :=
    (hq.dvd_iff_one_le_factorization hK0ne).1 hqd1
  have hzero := hK0fac q hq hqd2
  omega

/-- Lemma A(ii)（proof.md:47-54）：`1 ≤ δ ∧ δ < b`（`δ=0` 不出现；上界即 `thresh_bounds_nc` 右侧）。
填充路线：`δ=0 ⇔ b∣k(b−1) ⇔ Q1∣K0(b−1)`，而 `gcd(K0,Q1)=1` 且 `gcd(b−1,b)=1`，迫 `Q1∣1`，与 `Q1≥2` 矛盾。仿 `TD_Coprime.delta_pos`（:623-636）换假设。M。 -/
lemma delta_pos_nc (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    1 ≤ k * (b - 1) - b * TD.thresh b k ∧
      k * (b - 1) - b * TD.thresh b k < b := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  obtain ⟨h1, h2⟩ := thresh_bounds_nc b k hb hkpos
  have hne : b * TD.thresh b k ≠ k * (b - 1) := by
    intro heq
    have hdvd1 : b ∣ k * (b - 1) := ⟨TD.thresh b k, heq.symm⟩
    have hcopK0b : Nat.Coprime (k / Bpart b k) b := coprime_K0_b b k hb hk1 hk2 hk3
    have hBpos : 0 < Bpart b k := by
      unfold Bpart
      exact Nat.gcd_pos_of_pos_left _ hkpos
    have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
    obtain ⟨K0v, hK0v⟩ : ∃ c, Bpart b k * (k / Bpart b k) = Bpart b k * c := ⟨k / Bpart b k, rfl⟩
    have hmul : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
    have hQdvd : b / Bpart b k ∣ (k / Bpart b k) * (b - 1) := by
      have hb_eq : b = Bpart b k * (b / Bpart b k) := (Nat.mul_div_cancel' hk3).symm
      obtain ⟨w, hw⟩ := hdvd1
      refine ⟨w, ?_⟩
      have h3 : Bpart b k * ((b / Bpart b k) * w) = Bpart b k * ((k / Bpart b k) * (b - 1)) := by
        calc Bpart b k * ((b / Bpart b k) * w)
            = (Bpart b k * (b / Bpart b k)) * w := by ring
          _ = b * w := by rw [Nat.mul_div_cancel' hk3]
          _ = k * (b - 1) := hw.symm
          _ = Bpart b k * ((k / Bpart b k) * (b - 1)) := by
            have e2 : Bpart b k * ((k / Bpart b k) * (b - 1)) = (Bpart b k * (k / Bpart b k)) * (b - 1) := by ring
            rw [e2, hmul]
      exact (Nat.mul_left_cancel (by omega : 0 < Bpart b k) h3).symm
    have hcopK0Q1 : Nat.Coprime (k / Bpart b k) (b / Bpart b k) :=
      Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd hk3) hcopK0b
    have hQ1cop : Nat.Coprime (b / Bpart b k) (k / Bpart b k) := hcopK0Q1.symm
    have hQ1dvd : b / Bpart b k ∣ b - 1 := hQ1cop.dvd_of_dvd_mul_left hQdvd
    have hQ1dvdb : b / Bpart b k ∣ b := Nat.div_dvd_of_dvd hk3
    have hQ1dvd1 : b / Bpart b k ∣ 1 := by
      obtain ⟨u1, hu1⟩ := hQ1dvdb
      obtain ⟨u2, hu2⟩ := hQ1dvd
      have e1 : b - (b - 1) = 1 := by omega
      have h1' : b / Bpart b k ∣ b - (b - 1) := by
        refine ⟨u1 - u2, ?_⟩
        have hsub : (b / Bpart b k) * (u1 - u2) = b - (b - 1) := by
          rw [Nat.mul_sub]
          omega
        exact hsub.symm
      rwa [e1] at h1'
    have hQ1le : b / Bpart b k ≤ 1 := Nat.le_of_dvd one_pos hQ1dvd1
    have hBlt : Bpart b k < b := B_lt_b b k hb hk1 hk3
    have hQ1ge : 2 ≤ b / Bpart b k := by
      have hB1 : 1 ≤ Bpart b k := hBpos
      have hQ1pos : 1 ≤ b / Bpart b k := by
        have hBle : Bpart b k ≤ b := Nat.le_of_dvd (by omega) hk3
        exact Nat.div_pos hBle hBpos
      have hmulK : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
      rcases eq_or_lt_of_le hQ1pos with hEq | hLt
      · exfalso
        have h1 : b / Bpart b k = 1 := hEq.symm
        rw [h1, mul_one] at hmulK
        omega
      · exact hLt
    omega
  have h2' : b * (TD.thresh b k + 1) = b * TD.thresh b k + b := by ring
  constructor <;> omega

/-- Lemma A(iii)（proof.md:56-91）：`L1 := ⌈K0/Q1⌉` 满足
`t = B·K0 − L1`，从而 `a_t = B−1`、`s_t = K0 − L1`（即 `t = (B−1)*K0 + (K0−L1)`）且 `1 ≤ L1 ≤ K0`。
填充路线：`k(b−1)/b = BK0 − K0/Q1` 的 floor 恒等式（`Q1∤K0` 由互素）+ `1≤L1≤K0`。M。 -/
lemma t_eq (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    TD.thresh b k = Bpart b k * (k / Bpart b k) -
      ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ∧
    1 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ∧
    ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ k / Bpart b k := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hBlt : Bpart b k < b := B_lt_b b k hb hk1 hk3
  have hQ1ge2 : 2 ≤ b / Bpart b k := by
    have h1 : 1 ≤ b / Bpart b k := by
      have hBle : Bpart b k ≤ b := Nat.le_of_dvd (by omega) hk3
      exact Nat.div_pos hBle hBpos
    rcases eq_or_lt_of_le h1 with hEq | hLt
    · exfalso
      have h2 : b / Bpart b k = 1 := hEq.symm
      rw [h2, mul_one] at hb_eq
      omega
    · exact hLt
  have hK0ge1 : 1 ≤ k / Bpart b k :=
    Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  -- ceiling 夹逼
  have hceil_lo : k / Bpart b k ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
    have h1 : (k / Bpart b k) + b / Bpart b k - 1 <
        (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) + b / Bpart b k := by
      have hdm := Nat.div_add_mod ((k / Bpart b k) + b / Bpart b k - 1) (b / Bpart b k)
      have hmodlt : ((k / Bpart b k) + b / Bpart b k - 1) % (b / Bpart b k) < b / Bpart b k :=
        Nat.mod_lt _ (by omega)
      have hcomm : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) :=
        Nat.mul_comm _ _
      omega
    omega
  have hceil_hi : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤
      (k / Bpart b k) + b / Bpart b k - 1 := by
    have h := Nat.mul_div_le ((k / Bpart b k) + b / Bpart b k - 1) (b / Bpart b k)
    have hcomm : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) :=
      Nat.mul_comm _ _
    omega
  have hL1pos : 1 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) :=
    Nat.div_pos (by omega) (by omega)
  have hL1leK0 : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ k / Bpart b k := by
    have h1 : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤
        (b / Bpart b k) * (k / Bpart b k) := by
      have e1 : (b / Bpart b k) * (k / Bpart b k) = k / Bpart b k + ((b / Bpart b k) - 1) * (k / Bpart b k) := by
        have hq : b / Bpart b k - 1 + 1 = b / Bpart b k := by omega
        calc (b / Bpart b k) * (k / Bpart b k) = ((b / Bpart b k) - 1 + 1) * (k / Bpart b k) := by rw [hq]
          _ = k / Bpart b k + ((b / Bpart b k) - 1) * (k / Bpart b k) := by ring
      have hc : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤ (k / Bpart b k) + b / Bpart b k - 1 := hceil_hi
      have hle2 : (b / Bpart b k) - 1 ≤ ((b / Bpart b k) - 1) * (k / Bpart b k) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- KC：k*(b-1) = b*(B*K0) - B*K0
  have hKC : k * (b - 1) =
      b * (Bpart b k * (k / Bpart b k)) - Bpart b k * (k / Bpart b k) := by
    have e1 : b * (Bpart b k * (k / Bpart b k)) =
        Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) := by
      have h2 : b * (Bpart b k * (k / Bpart b k)) =
          Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) := by
        have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
        calc b * (Bpart b k * (k / Bpart b k))
            = (Bpart b k * (b / Bpart b k)) * (Bpart b k * (k / Bpart b k)) := by rw [← hbe]
          _ = Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) := by ring
      exact h2
    have e2 : k * (b - 1) = Bpart b k * ((k / Bpart b k) * (b - 1)) := by
      calc k * (b - 1) = (Bpart b k * (k / Bpart b k)) * (b - 1) := by rw [hk_eq]
        _ = Bpart b k * ((k / Bpart b k) * (b - 1)) := by ring
    have e3 : (k / Bpart b k) * (b - 1) =
        (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) - k / Bpart b k := by
      have h1 : (k / Bpart b k) * (Bpart b k * (b / Bpart b k) - 1) =
          (k / Bpart b k) * (Bpart b k * (b / Bpart b k)) - k / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h2 : (k / Bpart b k) * (Bpart b k * (b / Bpart b k)) =
          (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
      have hbe2 : b - 1 = Bpart b k * (b / Bpart b k) - 1 := by omega
      rw [hbe2, h1, h2]
    have e4 : Bpart b k * ((k / Bpart b k) * (b - 1)) =
        Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) - Bpart b k * (k / Bpart b k) := by
      rw [e3, Nat.mul_sub]
    rw [e2, e4, ← e1]
  -- b*t' 展开
  have hbt' : b * (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
      b * (Bpart b k * (k / Bpart b k)) -
        Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) := by
    have h1 : b * (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
        b * (Bpart b k * (k / Bpart b k)) -
          b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
      rw [Nat.mul_sub]
    have h2 : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
        Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) := by
      have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
      calc b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
          = (Bpart b k * (b / Bpart b k)) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by rw [← hbe]
        _ = Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) := by ring
    rw [h1, h2]
  -- 核心恒等式：k*(b-1) = b*t' + δ'
  have hcast : k * (b - 1) = b * (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
      Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - k / Bpart b k) := by
    have h1 : Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - k / Bpart b k) =
        Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) -
          Bpart b k * (k / Bpart b k) := by
      rw [Nat.mul_sub]
    have hle : Bpart b k * (k / Bpart b k) ≤
        Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) :=
      Nat.mul_le_mul_left _ hceil_lo
    rw [h1, hbt', hKC]
    have hge : Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) ≤
        b * (Bpart b k * (k / Bpart b k)) := by
      have hbBK : b * (Bpart b k * (k / Bpart b k)) =
          Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) := by
        have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
        calc b * (Bpart b k * (k / Bpart b k))
            = (Bpart b k * (b / Bpart b k)) * (Bpart b k * (k / Bpart b k)) := by rw [← hbe]
          _ = Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) := by ring
      have hinner : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤
          (b / Bpart b k) * (k / Bpart b k) :=
        Nat.mul_le_mul_left _ hL1leK0
      have hK0le : k / Bpart b k ≤ Bpart b k * (k / Bpart b k) :=
        Nat.le_mul_of_pos_left _ hBpos
      have hinner2 : (b / Bpart b k) * (k / Bpart b k) ≤
          (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) :=
        Nat.mul_le_mul_left _ hK0le
      have hge1 : Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) ≤
          Bpart b k * ((b / Bpart b k) * (k / Bpart b k)) :=
        Nat.mul_le_mul_left _ hinner
      have hge2 : Bpart b k * ((b / Bpart b k) * (k / Bpart b k)) ≤
          Bpart b k * ((b / Bpart b k) * (Bpart b k * (k / Bpart b k))) :=
        Nat.mul_le_mul_left _ hinner2
      rw [hbBK]
      exact le_trans hge1 hge2
    omega
  obtain ⟨hd1, hd2⟩ := delta_pos_nc b k hb hk1 hk2 hk3
  have hfloor : TD.thresh b k = Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by
    have hcomm : (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b =
        b * (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) :=
      Nat.mul_comm _ _
    have hstep : (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + 1) * b =
        b * (Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) + b := by ring
    have hδle : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - k / Bpart b k ≤
        (b / Bpart b k) - 1 := by omega
    have hδ'le : Bpart b k * ((b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - k / Bpart b k) ≤
        Bpart b k * ((b / Bpart b k) - 1) :=
      Nat.mul_le_mul_left _ hδle
    have hδ'' : Bpart b k * ((b / Bpart b k) - 1) = b - Bpart b k := by
      have h1 : Bpart b k * ((b / Bpart b k) - 1) = Bpart b k * (b / Bpart b k) - Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one]
      rw [h1, hb_eq]
    unfold TD.thresh
    apply Nat.div_eq_of_lt_le (k := Bpart b k * (k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
    · omega
    · omega
  exact ⟨hfloor, hL1pos, hL1leK0⟩

/-- Lemma A(iii) 续（proof.md:71-80）：`s_t = t0 ⇔ L1 = ⌈K0/b⌉ = 1 ⇔ K0 < Q1`，且此时 `t = k−1`、`t0 = K0−1`。
此处 `s_t := K0 − L1`（见 `t_eq`），`t0 := K0*(b−1)/b`。M。 -/
lemma st_eq_t0_iff (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) =
        (k / Bpart b k) * (b - 1) / b) ↔ (k / Bpart b k < b / Bpart b k) := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hcop : Nat.Coprime (k / Bpart b k) b := coprime_K0_b b k hb hk1 hk2 hk3
  have hQ1ge2 : 2 ≤ b / Bpart b k := by
    have hBlt : Bpart b k < b := B_lt_b b k hb hk1 hk3
    have h1 : 1 ≤ b / Bpart b k := by
      have hBle : Bpart b k ≤ b := Nat.le_of_dvd (by omega) hk3
      exact Nat.div_pos hBle hBpos
    rcases eq_or_lt_of_le h1 with hEq | hLt
    · exfalso
      have h2 : b / Bpart b k = 1 := hEq.symm
      rw [h2, mul_one] at hb_eq
      omega
    · exact hLt
  obtain ⟨hfloor, hL1pos, hL1leK0⟩ := t_eq b k hb hk1 hk2 hk3
  -- ceiling facts（记 L1、Q1、K0 由表达式本身）
  have hceil_lo : k / Bpart b k ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
    have h1 : (k / Bpart b k) + b / Bpart b k - 1 <
        (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) + b / Bpart b k := by
      have hdm := Nat.div_add_mod ((k / Bpart b k) + b / Bpart b k - 1) (b / Bpart b k)
      have hmodlt : ((k / Bpart b k) + b / Bpart b k - 1) % (b / Bpart b k) < b / Bpart b k :=
        Nat.mod_lt _ (by omega)
      have hcomm : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) :=
        Nat.mul_comm _ _
      omega
    omega
  have hceil_hi : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤
      (k / Bpart b k) + b / Bpart b k - 1 := by
    have h := Nat.mul_div_le ((k / Bpart b k) + b / Bpart b k - 1) (b / Bpart b k)
    have hcomm : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) :=
      Nat.mul_comm _ _
    omega
  -- t0 ceiling facts: K0*(b-1)/b = K0 - ceil(K0/b)（同 hfloor 法，但未证，只用下界/上界夹逼够判相等）
  -- 直接用 div 夹逼：t0 = K0 - L1b 需要的只在 →/← 两侧各用一侧界，先证 L1b=b*(…)? 不，
  -- 改法：用 Nat.div_eq_iff_lt? 用唯一性：先证 b*(K0-L1b) ≤ K0*(b-1) < b*(K0-L1b+1) 若 L1b=ceil(K0/b)。
  -- 这里直接取 L1b := (K0+b-1)/b 并证其 floor 刻画（同 t_eq 的 hfloor 手法写一遍会很长），
  -- 替代：用 (Nat.div_lt_iff_lt_mul) 与 (Nat.le_div_iff_mul_le) 做双侧判别（只需要比较大小，不需全恒等式）。
  -- → 方向：假设 st=t0。st = K0-L1。若 K0 ≥ Q1，则 L1 ≥ 2（由 hceil_lo: K0 ≤ Q1*L1 且假设 ≥Q1 推 L1≥2），
  --   于是 st ≤ K0-2。而 t0 ≥ K0-1 当 K0 ≤ b 时……K0 可大于 b。改走 proof.md 的 (q-1)(b-Q1)<Q1 论证（见下）。
  -- ← 方向：K0 < Q1 时 L1=1（ceil_hi: Q1*1 ≤ K0+Q1-1 且 K0<Q1 ⇒ L1=1 见下）、t0=K0-1（div 夹逼，K0≤b 由 Q1≤b）。
  constructor
  · -- →：st = t0 ⇒ K0 < Q1。由 contradiction：设 K0 ≥ Q1。
    intro heq
    by_contra hnot
    push_neg at hnot
    -- L1b 夹逼（用 div 的上下界）
    have hbpos : 0 < b := by omega
    have hQ1le : b / Bpart b k ≤ b := Nat.div_le_self b _
    have hK0geQ1 : b / Bpart b k ≤ k / Bpart b k := hnot
    -- L1 ≥ 2
    have hL1ge2 : 2 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by
      by_contra hlt
      push_neg at hlt
      have hL1le1 : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ 1 := by omega
      have hmul : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤
          (b / Bpart b k) * 1 := Nat.mul_le_mul_left _ hL1le1
      rw [mul_one] at hmul
      have hcl : k / Bpart b k ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := hceil_lo
      have hg : b / Bpart b k ≤ k / Bpart b k := hK0geQ1
      have hle : b / Bpart b k ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) :=
        le_trans hg hcl
      have hhmul : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤ b / Bpart b k := hmul
      have hcontra2 : b / Bpart b k ≤ b / Bpart b k := le_trans hle hhmul
      -- K0 = Q1 支：由 hg 与 hcl/hmul 得 K0 ≤ Q1，故 K0=Q1 ≥2，与 coprime 矛盾（见下）
      have hK0leQ1 : k / Bpart b k ≤ b / Bpart b k := le_trans hcl hhmul
      have hK0eqQ1 : k / Bpart b k = b / Bpart b k := le_antisymm hK0leQ1 hg
      have hQ1dvdK0 : b / Bpart b k ∣ k / Bpart b k := ⟨1, by rw [hK0eqQ1]; ring_nf⟩
      have hQ1dvdb : b / Bpart b k ∣ b := Nat.div_dvd_of_dvd hk3
      have hQ1dvdgcd : b / Bpart b k ∣ Nat.gcd (k / Bpart b k) b := Nat.dvd_gcd hQ1dvdK0 hQ1dvdb
      rw [hcop] at hQ1dvdgcd
      have hle1 : b / Bpart b k ≤ 1 := Nat.le_of_dvd one_pos hQ1dvdgcd
      omega
    -- q := L1 ≥ 2 侧的 ceiling：K0 ≤ Q1*q（hceil_lo）与 Q1*(q-1) < K0（由 hceil_hi - Q1：(q-1) 的 floor 界）。
    have hq_lo : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) <
        k / Bpart b k := by
      have h1 : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)
          = (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - b / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h2 : (k / Bpart b k) + b / Bpart b k - 1 <
          (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) + b / Bpart b k := by
        have hdm := Nat.div_add_mod ((k / Bpart b k) + b / Bpart b k - 1) (b / Bpart b k)
        have hmodlt : ((k / Bpart b k) + b / Bpart b k - 1) % (b / Bpart b k) < b / Bpart b k :=
          Nat.mod_lt _ (by omega)
        have hcomm : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
            (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (b / Bpart b k) :=
          Nat.mul_comm _ _
        omega
      omega
    -- t0 的双边界经 heq 换 st：b*t0 ≤ K0*(b-1) < b*(t0+1)，且 t0 = K0-q
    have hdm0 := Nat.div_add_mod ((k / Bpart b k) * (b - 1)) b
    have hmod0 : ((k / Bpart b k) * (b - 1)) % b < b := Nat.mod_lt _ hbpos
    have hcomm0 : b * ((k / Bpart b k) * (b - 1) / b) = ((k / Bpart b k) * (b - 1) / b) * b :=
      Nat.mul_comm _ _
    -- 桥 1：(q-1)*b < K0（由 hq_lo 与 K0 ≤ q*Q1… 不，需要 (q-1)*b < K0 的直接形式：
    --   由 heq，t0 = K0-q，故 b*(K0-q) ≤ K0*(b-1) < b*(K0-q+1) 是 div_add_mod 的展开，两侧乘积展开后给出
    --   (q-1)*b < K0 ≤ q*Q1，两侧需 (q-1)*b 展开桥与 q*b 展开桥。）
    have hK0eq : (k / Bpart b k) * (b - 1) = b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
        ((k / Bpart b k) * (b - 1)) % b := by
      rw [← heq] at hdm0
      exact hdm0.symm
    have hqb_lo : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) < k / Bpart b k := by
      have e1 : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1)
          = b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - b := by
        rw [Nat.mul_sub, Nat.mul_one]
      have e2 : b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
          = b * (k / Bpart b k) - b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
        rw [Nat.mul_sub]
      have e3 : (k / Bpart b k) * (b - 1) = b * (k / Bpart b k) - k / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (k / Bpart b k) b]
      have hstle : b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) ≤ b * (k / Bpart b k) :=
        Nat.mul_le_mul_left _ hL1leK0
      have e2b : b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
          = b * (k / Bpart b k) - b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := e2
      omega
    -- 桥 2：b - Q1 = Q1*(B-1)，且 (q-1)*(b-Q1) < Q1
    have hbQ : b - b / Bpart b k = (b / Bpart b k) * (Bpart b k - 1) := by
      have h1 : (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h2 : (b / Bpart b k) * Bpart b k = b := by
        rw [Nat.mul_comm]; exact hb_eq
      omega
    have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
    have hqb_ge : (b / Bpart b k) * (Bpart b k - 1) ≥ b / Bpart b k := by
      have h1 : (b / Bpart b k) * (Bpart b k - 1) =
          (b / Bpart b k) + (b / Bpart b k) * (Bpart b k - 2) := by
        have hq : Bpart b k - 1 = 1 + (Bpart b k - 2) := by omega
        calc (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) * (1 + (Bpart b k - 2)) := by rw [hq]
          _ = (b / Bpart b k) + (b / Bpart b k) * (Bpart b k - 2) := by ring
      omega
    have hcontra : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b <
        (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
      have e1 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b
          = (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b - b := by
        rw [Nat.sub_mul, Nat.one_mul]
      have e2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b
          = (b / Bpart b k) * (Bpart b k * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) := by
        have h2 : (b / Bpart b k) * (Bpart b k * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)))
            = (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (Bpart b k * (b / Bpart b k)) := by ring
        have h3 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * (Bpart b k * (b / Bpart b k))
            = (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b := by rw [hb_eq]
        rw [← h3, ← h2]
      have hqb2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b =
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b - b := e1
      have hst : b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
          b * (k / Bpart b k) - b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
        rw [Nat.mul_sub]
      have hcommq : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) * b =
          b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := Nat.mul_comm _ _
      have hcommq1 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b =
          b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) := Nat.mul_comm _ _
      omega
    have hq1pos : 1 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1 := by omega
    have hmono : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) ≤
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b :=
      Nat.mul_le_mul_left _ (Nat.div_le_self b _)
    have hposQ : 0 < (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) :=
      Nat.mul_pos (by omega) (by omega)
    have hfinal : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) <
        (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
      have h1 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) <
          (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
        calc (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k)
            ≤ (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b := hmono
          _ < (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := hcontra
      exact h1
    have hltQ : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b - b / Bpart b k) <
        (b / Bpart b k) := by
      have e1 : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) =
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) + b / Bpart b k := by
        have h2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) - 1 + 1 =
            ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by omega
        have hstep : (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
            = (b / Bpart b k) * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + 1) :=
          congrArg (fun x : ℕ => (b / Bpart b k) * x) h2.symm
        calc (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))
            = (b / Bpart b k) * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + 1) := hstep
          _ = (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) + b / Bpart b k := by ring
      have hleK0 : k / Bpart b k ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := hceil_lo
      have hsplit : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b - b / Bpart b k)
          = (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b -
            (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) := by
        rw [Nat.mul_sub]
      have hcommb : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b =
          b * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) := Nat.mul_comm _ _
      have hqb3 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b <
          (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
        rw [hcommb]; exact lt_of_lt_of_le hqb_lo hleK0
      rw [hsplit]
      have hqb4 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * b <
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) + b / Bpart b k := by
        rw [← e1]; exact hqb3
      omega
    have hgeQ : b / Bpart b k ≤ (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) := by
      have hv : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1 ≥ 1 := by omega
      have h1 : (1 : ℕ) * (b / Bpart b k) ≤
          (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) :=
        Nat.mul_le_mul_right _ hv
      rwa [Nat.one_mul] at h1
    have hge_bQ : b / Bpart b k ≤ b - b / Bpart b k := by
      rw [hbQ]
      have h1 : (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) + (b / Bpart b k) * (Bpart b k - 2) := by
        have hq : Bpart b k - 1 = 1 + (Bpart b k - 2) := by omega
        calc (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) * (1 + (Bpart b k - 2)) := by rw [hq]
          _ = (b / Bpart b k) + (b / Bpart b k) * (Bpart b k - 2) := by ring
      omega
    have hmono2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b / Bpart b k) ≤
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) * (b - b / Bpart b k) :=
      Nat.mul_le_mul_left _ hge_bQ
    exact absurd (lt_of_le_of_lt (le_trans hgeQ hmono2) hltQ) (lt_irrefl _)
  · -- ←：K0 < Q1 ⇒ L1=1 且 t0=K0-1
    intro hlt
    have hL1eq1 : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) = 1 := by
      have h1 : 1 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := hL1pos
      have h2 : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) := by omega
        have hmul : (b / Bpart b k) * 2 ≤ (b / Bpart b k) * (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) :=
          Nat.mul_le_mul_left _ hge2
        have e2 : (b / Bpart b k) * 2 = (b / Bpart b k) + b / Bpart b k := by ring
        rw [e2] at hmul
        omega
      omega
    have hbpos : 0 < b := by omega
    have hK0leb : k / Bpart b k ≤ b := le_trans (le_of_lt hlt) (Nat.div_le_self b _)
    -- t0 = K0-1：div 唯一性（K0*(b-1)/b）
    have ht0 : (k / Bpart b k) * (b - 1) / b = k / Bpart b k - 1 := by
      have hK : 1 ≤ k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
      have h1 : (k / Bpart b k - 1) * b = b * (k / Bpart b k) - b := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
      have h2 : (k / Bpart b k) * (b - 1) = b * (k / Bpart b k) - k / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (k / Bpart b k) b]
      have h3 : k / Bpart b k ≤ b * (k / Bpart b k) := Nat.le_mul_of_pos_left _ hbpos
      have h4 : (k / Bpart b k - 1 + 1) * b = b * (k / Bpart b k) := by
        have h5 : k / Bpart b k - 1 + 1 = k / Bpart b k := by omega
        rw [h5, Nat.mul_comm]
      apply Nat.div_eq_of_lt_le (k := k / Bpart b k - 1)
      · omega
      · omega
    rw [hL1eq1, ht0]

/-- Lemma A(iv)（proof.md:93-107）：进位判据（s 坐标版）。对 `β = α*K0 + s`、`d < b`：
`(b*β+d)/k = b−1 ⇔ α = B−1 ∧ b*s + d ≥ b*s_t + δ`，其中 `s_t := K0 − L1`。
填充路线：`bβ+d = α*Q1*k + (bs+d)` 与 `0 ≤ (bs+d)/k ≤ Q1−1`（`bs+d ≤ Q1*k−1`），仿 `TD_Coprime.carry_eq_c_iff`（:44-85）加 s 坐标分解。`κ=c` 的另一写法 `k*(b−1) ≤ b*β+d ∧ b*β+d < k*b` 直接复用 `TD.carry_eq_c_iff`（无互素假设，已证）。M。 -/
lemma carry_nc (b k β d : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hβ : β < k) (hd : d < b) :
    (b * β + d) / k = b - 1 ↔
      (β / (k / Bpart b k) = Bpart b k - 1 ∧
        b * (β % (k / Bpart b k)) + d ≥
          b * (k / Bpart b k -
            ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
            (k * (b - 1) - b * TD.thresh b k)) := by
  have hkpos : 0 < k := by
    by_contra h
    push_neg at h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk1 (dvd_zero b)
  have hBpos : 0 < Bpart b k := by
    unfold Bpart
    exact Nat.gcd_pos_of_pos_left _ hkpos
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  obtain ⟨hfloor, hL1pos, hL1leK0⟩ := t_eq b k hb hk1 hk2 hk3
  have hK0pos : 0 < k / Bpart b k := Nat.div_pos (Nat.le_of_dvd hkpos hBdk) hBpos
  -- β 分解：β = α*K0 + s，α = β/K0，s = β%K0
  have hβdecomp : β = (β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k) := by
    have h := Nat.div_add_mod β (k / Bpart b k)
    have hcomm : (β / (k / Bpart b k)) * (k / Bpart b k) = ((k / Bpart b k)) * (β / (k / Bpart b k)) := Nat.mul_comm _ _
    omega
  have hslt : β % (k / Bpart b k) < k / Bpart b k := Nat.mod_lt _ hK0pos
  -- b*β+d = α*Q1*k + (b*s+d)
  have hdecomp : b * β + d = (β / (k / Bpart b k)) * (b / Bpart b k) * k + (b * (β % (k / Bpart b k)) + d) := by
    have e1 : b * β = β / (k / Bpart b k) * (b / Bpart b k) * k + b * (β % (k / Bpart b k)) := by
      have h2 : b * ((β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k))
          = b * ((β / (k / Bpart b k)) * (k / Bpart b k)) + b * (β % (k / Bpart b k)) := by ring
      have h3 : (β / (k / Bpart b k)) * (b / Bpart b k) * k
          = (β / (k / Bpart b k)) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by
        rw [hk_eq]
      have h4 : b * ((β / (k / Bpart b k)) * (k / Bpart b k))
          = (β / (k / Bpart b k)) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by
        have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
        calc b * ((β / (k / Bpart b k)) * (k / Bpart b k))
            = (Bpart b k * (b / Bpart b k)) * ((β / (k / Bpart b k)) * (k / Bpart b k)) := by rw [← hbe]
          _ = (β / (k / Bpart b k)) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
      have hstep : b * ((β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k))
          = (β / (k / Bpart b k)) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) + b * (β % (k / Bpart b k)) := by
        rw [h2, h4]
      rw [← h3] at hstep
      rw [← hβdecomp] at hstep
      exact hstep
    omega
  -- (b*s+d)/k ≤ Q1-1：b*s+d < Q1*k
  have hlt : b * (β % (k / Bpart b k)) + d < (b / Bpart b k) * k := by
    have e1 : b * (β % (k / Bpart b k)) + d ≤ b * (k / Bpart b k - 1) + (b - 1) := by
      have h1 : β % (k / Bpart b k) ≤ k / Bpart b k - 1 := by omega
      have h2 : b * (β % (k / Bpart b k)) ≤ b * (k / Bpart b k - 1) := Nat.mul_le_mul_left _ h1
      have h3 : d ≤ b - 1 := by omega
      omega
    have e2 : b * (k / Bpart b k - 1) + (b - 1) = b * (k / Bpart b k) - 1 := by
      have h1 : b * (k / Bpart b k - 1) = b * (k / Bpart b k) - b := by rw [Nat.mul_sub, Nat.mul_one]
      have hge1 : b ≤ b * (k / Bpart b k) := by
        calc b = b * 1 := by rw [Nat.mul_one]
          _ ≤ b * (k / Bpart b k) := Nat.mul_le_mul_left _ hK0pos
      omega
    have e3 : b * (k / Bpart b k) = (b / Bpart b k) * k := by
      have h4 : b * (k / Bpart b k) = (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) := by
        have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
        rw [← hbe]
      have h5 : (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) = (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
      rw [h4, h5, hk_eq]
    omega
  -- 商 = α*Q1 + (b*s+d)/k
  have hquot : (b * β + d) / k = (β / (k / Bpart b k)) * (b / Bpart b k) + (b * (β % (k / Bpart b k)) + d) / k := by
    have hcomm : (β / (k / Bpart b k)) * (b / Bpart b k) * k = k * ((β / (k / Bpart b k)) * (b / Bpart b k)) := by ring
    rw [hdecomp, hcomm, Nat.add_comm, Nat.add_mul_div_left _ _ hkpos]
    omega
  -- α ≤ B-1（由 β<k=B*K0）
  have hαle : β / (k / Bpart b k) ≤ Bpart b k - 1 := by
    by_contra hgt
    have hge : Bpart b k ≤ β / (k / Bpart b k) := by omega
    have hmul : Bpart b k * (k / Bpart b k) ≤ (β / (k / Bpart b k)) * (k / Bpart b k) :=
      Nat.mul_le_mul_right _ hge
    have hle2 : (β / (k / Bpart b k)) * (k / Bpart b k) ≤ β :=
      Nat.div_mul_le_self β _
    omega
  -- s 侧下界等价：b*s+d ≥ b*s_t+δ ↔ k*(b-1) ≤ α*Q1*k + (b*s+d) 在 α=B-1 时（项模式）
  have hkc : k * (b - 1) = (Bpart b k - 1) * (b / Bpart b k) * k +
      (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
        (k * (b - 1) - b * TD.thresh b k)) := by
    have hδ : k * (b - 1) - b * TD.thresh b k + b * TD.thresh b k = k * (b - 1) := by
      have h1 : b * TD.thresh b k ≤ k * (b - 1) := by
        have h := (thresh_bounds_nc b k hb hkpos).1
        exact h
      omega
    have ht : TD.thresh b k = (Bpart b k - 1) * (k / Bpart b k) +
        (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
      have h1 : Bpart b k * (k / Bpart b k) = (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) := by
        have hq : Bpart b k - 1 + 1 = Bpart b k := by omega
        calc Bpart b k * (k / Bpart b k) = (Bpart b k - 1 + 1) * (k / Bpart b k) := by rw [hq]
          _ = (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) := by ring
      omega
    have hbt : b * TD.thresh b k = (Bpart b k - 1) * (b / Bpart b k) * k +
        b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by
      have h2 : b * ((Bpart b k - 1) * (k / Bpart b k)) = (Bpart b k - 1) * (b / Bpart b k) * k := by
        have h3 : (Bpart b k - 1) * (b / Bpart b k) * k = (Bpart b k - 1) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by rw [hk_eq]
        have h4 : b * ((Bpart b k - 1) * (k / Bpart b k)) = (b / Bpart b k) * (Bpart b k * ((Bpart b k - 1) * (k / Bpart b k))) := by
          have hbe : b = Bpart b k * (b / Bpart b k) := hb_eq.symm
          calc b * ((Bpart b k - 1) * (k / Bpart b k))
              = (Bpart b k * (b / Bpart b k)) * ((Bpart b k - 1) * (k / Bpart b k)) := by rw [← hbe]
            _ = (b / Bpart b k) * (Bpart b k * ((Bpart b k - 1) * (k / Bpart b k))) := by ring
        have h5 : (b / Bpart b k) * (Bpart b k * ((Bpart b k - 1) * (k / Bpart b k)))
            = (Bpart b k - 1) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
        rw [h4, h5, ← h3]
      calc b * TD.thresh b k = b * ((Bpart b k - 1) * (k / Bpart b k) +
            (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k))) := by rw [ht]
        _ = b * ((Bpart b k - 1) * (k / Bpart b k)) +
            b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by ring
        _ = (Bpart b k - 1) * (b / Bpart b k) * k +
            b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) := by rw [h2]
    omega
  constructor
  · intro hq
    rw [hquot] at hq
    have hqle : (b * (β % (k / Bpart b k)) + d) / k ≤ b / Bpart b k - 1 := by
      have h1 : (b * (β % (k / Bpart b k)) + d) / k < b / Bpart b k := by
        rw [Nat.div_lt_iff_lt_mul hkpos]
        exact hlt
      omega
    have hαeq : β / (k / Bpart b k) = Bpart b k - 1 := by
      have h1 : (β / (k / Bpart b k)) * (b / Bpart b k) ≤ (Bpart b k - 1) * (b / Bpart b k) :=
        Nat.mul_le_mul_right _ hαle
      have h2 : (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h3 : (b / Bpart b k) * Bpart b k = b := by rw [Nat.mul_comm]; exact hb_eq
      have h4 : (Bpart b k - 1) * (b / Bpart b k) + (b / Bpart b k - 1) = (b - 1) := by
        have h5 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * (Bpart b k - 1) := Nat.mul_comm _ _
        have h6 : (b / Bpart b k) * Bpart b k = b := h3
        have h7 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
          rw [h5, h2]
        have h6' : (b / Bpart b k) * Bpart b k = b := h6
        calc (Bpart b k - 1) * (b / Bpart b k) + (b / Bpart b k - 1)
            = ((b / Bpart b k) * Bpart b k - b / Bpart b k) + (b / Bpart b k - 1) := by rw [h7]
          _ = b - 1 := by
            rw [h6']
            have hQ1le : b / Bpart b k ≤ b := Nat.div_le_self b _
            have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
            omega
      have h7 : (β / (k / Bpart b k)) * (b / Bpart b k) ≤ (Bpart b k - 1) * (b / Bpart b k) := h1
      have h8 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
        have h5 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * (Bpart b k - 1) := Nat.mul_comm _ _
        rw [h5, h2]
      have h9 : (b / Bpart b k) * Bpart b k = b := h3
      by_contra hne
      have hltα : β / (k / Bpart b k) < Bpart b k - 1 := by omega
      have hmul2 : (β / (k / Bpart b k)) * (b / Bpart b k) + (b / Bpart b k) ≤ (Bpart b k - 1) * (b / Bpart b k) := by
        calc (β / (k / Bpart b k)) * (b / Bpart b k) + (b / Bpart b k)
            = ((β / (k / Bpart b k)) + 1) * (b / Bpart b k) := by ring
          _ ≤ (Bpart b k - 1) * (b / Bpart b k) := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨hαeq, ?_⟩
    -- 由 hkc 与 hq 的商等式得下界
    have hge : k * (b - 1) ≤ (β / (k / Bpart b k)) * (b / Bpart b k) * k + (b * (β % (k / Bpart b k)) + d) := by
      have h1 : k * ((b * β + d) / k) ≤ b * β + d := Nat.mul_div_le _ _
      rw [hquot, hq] at h1
      rw [hdecomp] at h1
      have h2 : k * (b - 1) = (Bpart b k - 1) * (b / Bpart b k) * k +
          (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
            (k * (b - 1) - b * TD.thresh b k)) := hkc
      omega
    have hαk : (β / (k / Bpart b k)) * (b / Bpart b k) * k = (Bpart b k - 1) * (b / Bpart b k) * k := by rw [hαeq]
    omega
  · rintro ⟨hαeq, hge⟩
    rw [hquot, hαeq]
    have h1 : (Bpart b k - 1) * (b / Bpart b k) + (b * (β % (k / Bpart b k)) + d) / k = b - 1 := by
      have hge2 : k * (b - 1) ≤ (Bpart b k - 1) * (b / Bpart b k) * k + (b * (β % (k / Bpart b k)) + d) := by
        rw [hkc]
        omega
      have hkc2 : k * (b - 1) = (Bpart b k - 1) * (b / Bpart b k) * k +
          (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
            (k * (b - 1) - b * TD.thresh b k)) := hkc
      have hup : (b * (β % (k / Bpart b k)) + d) / k < b / Bpart b k := by
        rw [Nat.div_lt_iff_lt_mul hkpos]
        exact hlt
      have hgeQ : b / Bpart b k - 1 ≤ (b * (β % (k / Bpart b k)) + d) / k := by
        by_contra hlt2
        have hlt3 : (b * (β % (k / Bpart b k)) + d) / k + 1 ≤ b / Bpart b k - 1 := by omega
        have hmul : k * ((b * (β % (k / Bpart b k)) + d) / k + 1) ≤ k * (b / Bpart b k - 1) :=
          Nat.mul_le_mul_left _ hlt3
        have hdivle : k * ((b * (β % (k / Bpart b k)) + d) / k) ≤ b * (β % (k / Bpart b k)) + d :=
          Nat.mul_div_le _ _
        have e1 : k * ((b * (β % (k / Bpart b k)) + d) / k + 1) =
            k * ((b * (β % (k / Bpart b k)) + d) / k) + k := by ring
        have e2 : k * (b / Bpart b k - 1) = k * (b / Bpart b k) - k := by
          rw [Nat.mul_sub, Nat.mul_one]
        rw [e1, e2] at hmul
        have hkc3 : (Bpart b k - 1) * (b / Bpart b k) * k + (k * (b / Bpart b k) - k) =
            (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k) - k := by
          have hge3 : k ≤ k * (b / Bpart b k) :=
            Nat.le_mul_of_pos_right k (Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos)
          have h1 : (Bpart b k - 1) * (b / Bpart b k) * k + (k * (b / Bpart b k) - k) =
              ((Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k)) - k :=
            (Nat.add_sub_assoc hge3 ((Bpart b k - 1) * (b / Bpart b k) * k)).symm
          have h2 : (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k) - k =
              (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k) - k := rfl
          exact h1
        have hbridge : (Bpart b k - 1) * (b / Bpart b k) * k + (k * (b / Bpart b k) - k) = k * (b - 1) := by
          have h1 : (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k) = (Bpart b k) * (b / Bpart b k) * k := by
            have hq : Bpart b k - 1 + 1 = Bpart b k := by omega
            calc (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k)
                = ((Bpart b k - 1) + 1) * (b / Bpart b k) * k := by ring
              _ = (Bpart b k) * (b / Bpart b k) * k := by rw [hq]
          have h2 : (Bpart b k) * (b / Bpart b k) = b := hb_eq
          have h3 : b * k = k * (b - 1) + k := by
            have hq : b - 1 + 1 = b := by omega
            calc b * k = (b - 1 + 1) * k := by rw [hq]
              _ = k * (b - 1) + k := by ring
          have h1' : (Bpart b k - 1) * (b / Bpart b k) * k + k * (b / Bpart b k) = b * k := by
            have h4 : (Bpart b k) * (b / Bpart b k) * k = b * k := by rw [h2]
            omega
          omega
        have hbridge2 : (Bpart b k - 1) * (b / Bpart b k) * k + (k * (b / Bpart b k) - k) = k * (b - 1) := hbridge
        have hge2' : k * (b - 1) ≤ (Bpart b k - 1) * (b / Bpart b k) * k + (b * (β % (k / Bpart b k)) + d) := hge2
        have hkc2' : k * (b - 1) = (Bpart b k - 1) * (b / Bpart b k) * k +
            (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
              (k * (b - 1) - b * TD.thresh b k)) := hkc2
        have hmul2 : k * ((b * (β % (k / Bpart b k)) + d) / k) + k ≤ k * (b / Bpart b k) - k := hmul
        have hdivle2 : k * ((b * (β % (k / Bpart b k)) + d) / k) ≤ b * (β % (k / Bpart b k)) + d := hdivle
        have hmodX : (b * (β % (k / Bpart b k)) + d) % k < k := Nat.mod_lt _ hkpos
        have hdmX : k * ((b * (β % (k / Bpart b k)) + d) / k) + (b * (β % (k / Bpart b k)) + d) % k =
            b * (β % (k / Bpart b k)) + d := Nat.div_add_mod _ _
        have hS : (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
            (k * (b - 1) - b * TD.thresh b k)) = k * (b / Bpart b k) - k := by
          have hkc2'' : k * (b - 1) = (Bpart b k - 1) * (b / Bpart b k) * k +
              (b * (k / Bpart b k - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k)) +
                (k * (b - 1) - b * TD.thresh b k)) := hkc2'
          have hbridge3 : (Bpart b k - 1) * (b / Bpart b k) * k + (k * (b / Bpart b k) - k) = k * (b - 1) := hbridge2
          have hge3 : k ≤ k * (b / Bpart b k) :=
            Nat.le_mul_of_pos_right k (Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos)
          omega
        omega
      have hQ1B : (b / Bpart b k) * Bpart b k = b := by rw [Nat.mul_comm]; exact hb_eq
      have htop : (Bpart b k - 1) * (b / Bpart b k) + (b / Bpart b k - 1) = b - 1 := by
        have h1 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * (Bpart b k - 1) := Nat.mul_comm _ _
        have h2 : (b / Bpart b k) * (Bpart b k - 1) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
          rw [Nat.mul_sub, Nat.mul_one]
        have h3 : (b / Bpart b k) * Bpart b k = b := hQ1B
        have h3' : (b / Bpart b k) * Bpart b k = b := h3
        have h7 : (Bpart b k - 1) * (b / Bpart b k) = (b / Bpart b k) * Bpart b k - b / Bpart b k := by
          rw [h1, h2]
        calc (Bpart b k - 1) * (b / Bpart b k) + (b / Bpart b k - 1)
            = ((b / Bpart b k) * Bpart b k - b / Bpart b k) + (b / Bpart b k - 1) := by rw [h7]
          _ = b - 1 := by
            rw [h3']
            have hQ1le : b / Bpart b k ≤ b := Nat.div_le_self b _
            have hQ1pos : 0 < b / Bpart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hk3) hBpos
            omega
      have h10 : (b * (β % (k / Bpart b k)) + d) / k = b / Bpart b k - 1 :=
        le_antisymm (by omega) hgeQ
      rw [h10]
      exact htop
    exact h1

/-- Lemma A(iii/v)（proof.md:83-88, 109-110）：`s4` 闭形与非负性
`s4 = K0 − b*(L2−1)`（`L2 := ⌈L1/b⌉`），从而 `s4 ≥ 0` 且 `L2=1 ⇔ s4=K0`；并 `β*b^L % k` 只依赖 `s=β%K0`（`L≥1`，因 `K0*b^L≡0 (mod k)` 当 `B∣b^L`）。
填充路线：`(L1−1) mod b` 恒等式 + `B∣b∣b^L` 的整除。M。 -/
lemma s4_closed (b k : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (k / Bpart b k) - b * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) =
      ((k / Bpart b k) - ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + 1) +
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) % b := by
  obtain ⟨hfloor, hL1pos, hL1leK0⟩ := t_eq b k hb hk1 hk2 hk3
  -- 记 L1 := ⌈K0/Q1⌉，b ≥ 3
  have hbpos : 0 < b := by omega
  -- L2 = ⌈L1/b⌉ 的 floor 刻画：(L1-1) = b*(L2-1) + (L1-1)%b，其中 L2 = (L1+b-1)/b
  have hL2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1 =
      (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b := by
    have hn : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) =
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b := by omega
    have hdm := Nat.div_add_mod (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) b
    have hmodlt : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) % b < b :=
      Nat.mod_lt _ hbpos
    have hcomm : b * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) * b := Nat.mul_comm _ _
    have hstep : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) / b =
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b + 1 := by
      have hcomm2 : (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b =
          b * 1 + (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) := by ring
      rw [hcomm2, Nat.add_comm (b * 1) _, Nat.add_mul_div_left _ _ hbpos]
    have hn2 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b) =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) + 1 := by
      have h1 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b) =
          ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) + b) / b := by rw [hn]
      rw [h1]; exact hstep
    have hn3 : ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) :=
      Nat.sub_eq_of_eq_add hn2
    exact hn3
  have hdecomp : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1 =
      b * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) +
        (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) % b := by
    have hdm := Nat.div_add_mod (((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) b
    rw [hL2]
    have hcomm : b * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) =
        ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1) / b) * b := Nat.mul_comm _ _
    omega
  -- K0 - b*(L2-1) = (K0 - L1 + 1) + (L1-1)%b：由 hdecomp 与 L1 ≤ K0、b*(L2-1) ≤ L1-1 ≤ K0，omega 桥
  have hble : b * ((((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) + b - 1) / b - 1) ≤
      ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) - 1 := by omega
  have hK0ge : ((k / Bpart b k) + b / Bpart b k - 1) / (b / Bpart b k) ≤ k / Bpart b k := hL1leK0
  omega


lemma succ_mod_k_of_s (b k β d : ℕ) (hk3 : Bpart b k ∣ b) (hK0 : (k / Bpart b k) * Bpart b k = k) :
    (b * β + d) % k = (b * (β % (k / Bpart b k)) + d) % k := by
  -- β = α*K0 + s；b*β+d = α*(Q1*k) + (b*s+d)，其中 Q1*k = b*K0（需 hk3 给 B*Q1=b）
  have hbB : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hK0' : Bpart b k * (k / Bpart b k) = k := by rw [Nat.mul_comm]; exact hK0
  have hβdecomp : β = (β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k) := by
    have h := Nat.div_add_mod β (k / Bpart b k)
    have hcomm : (β / (k / Bpart b k)) * (k / Bpart b k) = ((k / Bpart b k)) * (β / (k / Bpart b k)) := Nat.mul_comm _ _
    omega
  have hdecomp : b * β + d = k * ((β / (k / Bpart b k)) * (b / Bpart b k)) + (b * (β % (k / Bpart b k)) + d) := by
    have h2 : b * ((β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k))
        = b * ((β / (k / Bpart b k)) * (k / Bpart b k)) + b * (β % (k / Bpart b k)) := by ring
    have h4 : b * ((β / (k / Bpart b k)) * (k / Bpart b k))
        = k * ((β / (k / Bpart b k)) * (b / Bpart b k)) := by
      have hbe : b = Bpart b k * (b / Bpart b k) := hbB.symm
      calc b * ((β / (k / Bpart b k)) * (k / Bpart b k))
          = (Bpart b k * (b / Bpart b k)) * ((β / (k / Bpart b k)) * (k / Bpart b k)) := by rw [← hbe]
        _ = (β / (k / Bpart b k)) * (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
        _ = k * ((β / (k / Bpart b k)) * (b / Bpart b k)) := by rw [hK0']; ring
    have hstep : b * ((β / (k / Bpart b k)) * (k / Bpart b k) + β % (k / Bpart b k))
        = k * ((β / (k / Bpart b k)) * (b / Bpart b k)) + b * (β % (k / Bpart b k)) := by
      rw [h2, h4]
    rw [← hβdecomp] at hstep
    omega
  rw [hdecomp, Nat.add_comm, Nat.add_mul_mod_self_left]

end NCTD
