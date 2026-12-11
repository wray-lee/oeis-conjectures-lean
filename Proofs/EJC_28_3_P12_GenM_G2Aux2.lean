import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M7a

/-!
# r30 GenM G2 辅助件 2（底块 §3）：判别后缀构造

供 `EJC_28_3_P12_GenM_Base1` 与 `_Base2` 共用。五个判别构造：
`main_ne_of_pair_ne`（主类两两可分）、`main_hit_exists` /
`transient_hit_exists`（命中后缀）、`tier_block_exists`（有档长层 d=t0 块）、
`pp_band_exists`（真前缀两带各含对齐块）。`exists_large_len2` 是 Base1 内
`exists_large_len` 的自包含副本（Base2 不导入 Base1）。
-/

namespace EJC28P12

/-- 长度 ℓ 选择：使命中区间长 `b^ℓ/k - 1 > 3 * b^C` 且 `k ≤ b^ℓ`、`C < ℓ`。 -/
lemma exists_large_len2 (b k C : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    ∃ ℓ : ℕ, 3 * b ^ C < b ^ ℓ / k - 1 ∧ k ≤ b ^ ℓ ∧ C < ℓ := by
  have hb0 : 0 < b := by omega
  set n := k * (3 * b ^ C + 2) + 1 with hn
  have hbC : 1 ≤ b ^ C := Nat.one_le_pow C b hb0
  have hkey : k * (3 * b ^ C + 2) ≤ b ^ (C + n) := by
    have hn1 : k * (3 * b ^ C + 2) < n := by omega
    have h2n : (2 : ℕ) ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
    have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hbn : k * (3 * b ^ C + 2) ≤ b ^ n :=
      (le_of_lt hn1).trans ((le_of_lt hnlt).trans h2n)
    rw [pow_add]
    calc k * (3 * b ^ C + 2) ≤ b ^ n := hbn
      _ = 1 * b ^ n := (Nat.one_mul _).symm
      _ ≤ b ^ C * b ^ n := Nat.mul_le_mul_right _ hbC
  refine ⟨C + n, ?_, ?_, by omega⟩
  · have hdiv : 3 * b ^ C + 2 ≤ b ^ (C + n) / k :=
      (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact hkey)
    omega
  · exact (Nat.le_mul_of_pos_right k (by omega : 0 < 3 * b ^ C + 2)).trans hkey

/-- 对齐块打包的便捷形：取大 ℓ 与段长大于 `3 b^(M-1)` 的命中块，
块内每剩余 ρ 有命中后缀 `(ℓ,e,u)`。 -/
lemma hit_block_big (b M k a0 res : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (ha0 : a0 < k) (hres : res < k) :
    ∃ ℓ A : ℕ, 1 ≤ A ∧ k ≤ b ^ ℓ ∧ M - 1 < ℓ ∧ (M - 1) ≤ ℓ ∧
      ∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
        (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
        chi b 0 M u = ρ ∧ (Nat.digits b u).length = (Nat.digits b A).length + (M - 1) ∧
        res * b ^ ℓ ≤ k * u + a0 ∧ k * u + a0 < (res + 1) * b ^ ℓ := by
  obtain ⟨ℓ, hℓ1, hℓ2, hℓ3⟩ := exists_large_len2 b k (M - 1) hb hk
  obtain ⟨A, hA, hhit⟩ := hit_block_usable b M k a0 res ℓ (M - 1)
    ((res * b ^ ℓ + k - 1) / k) (b ^ ℓ / k - 1) hb hM hk ha0
    (by omega) (by omega) (by omega)
    (fun u hu1 hu2 => hit_interval_subset k a0 res ℓ u hk ha0 hℓ2 hu1 hu2)
  exact ⟨ℓ, A, hA, hℓ2, hℓ3, by omega, hhit⟩

/-- 主类命中后缀：取大 ℓ 的命中块，块内 `len u` 恒定，取
`ρ ≡ R - x - d (mod M)`（`d = ℓ - len`），使主类 `(res,x)` 成员性为真，
且在任一 `(res',x')`、`(res,x') (x'≠x)`、transient `res` 下为假
（`res'≠res` 时余数不合；`x'≠x` 时 chi 条件差 `x'-x ≢ 0`；
transient 时 chi 条件差 `d+x ≢ 0` 由调用方保证）。 -/
lemma main_hit_exists (b M R k a0 res : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (ha0 : a0 < k) (hres : res < k)
    (x : ℕ) (hx : x < M) :
    ∃ ℓ e u : ℕ, e < b ^ ℓ ∧ (res * b ^ ℓ + e) % k = a0 ∧
      (res * b ^ ℓ + e) / k = u ∧
      (chi b 0 M (b ^ x) + chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M = R := by
  obtain ⟨ℓ, A, hA, hℓ2, hℓ3, hℓ4, hhit⟩ := hit_block_big b M k a0 res hb hM hk ha0 hres
  have hb0 : 0 < b := by omega
  set d := ℓ - ((Nat.digits b A).length + (M - 1)) with hddef
  have hMpos : 0 < M := by omega
  have hchix : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  obtain ⟨kk, hkk⟩ := exists_add_mod_eq M (x + d) R hR
  set ρ := kk % M with hρdef
  have hρlt : ρ < M := Nat.mod_lt kk hMpos
  have hρeq : (x + d + ρ) % M = R := by
    have h1 : (x + d + kk) % M = R := hkk
    have h2 : (x + d + ρ) % M = (x + d + kk) % M := by
      rw [Nat.add_mod_mod]
    omega
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hlo, hhi⟩ := hhit ρ hρlt
  have hdlen : ℓ - (Nat.digits b u).length = d := by rw [hlen, hddef]
  refine ⟨ℓ, e, u, he, hmod, hdiv, ?_⟩
  rw [hchix, hchi, hdlen]
  have heq : (x + ρ + d) % M = R := by
    have h := hρeq
    rw [show x + ρ + d = x + d + ρ by ring]
    exact h
  exact heq

/-- transient 命中后缀：同上大 ℓ 命中块，取 `ρ = R` 使 transient 成员性为真。 -/
lemma transient_hit_exists (b M R k a0 res : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (ha0 : a0 < k) (hres : res < k) :
    ∃ ℓ e u : ℕ, e < b ^ ℓ ∧ (res * b ^ ℓ + e) % k = a0 ∧
      (res * b ^ ℓ + e) / k = u ∧ chi b 0 M u = R := by
  obtain ⟨ℓ, A, hA, hℓ2, hℓ3, hℓ4, hhit⟩ := hit_block_big b M k a0 res hb hM hk ha0 hres
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hlo, hhi⟩ := hhit R hR
  exact ⟨ℓ, e, u, he, hmod, hdiv, hchi⟩

/-- 有档长层块（命题 3.2 长层）：`ℓ > t0` 且命中块内 `len u = ℓ - t0`
恒定（`len_eq_tier`），块内 chi 命中任意 `ρ`。 -/
lemma tier_block_exists (b M R k a0 res t0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (ha0 : a0 < k) (hres : res < k)
    (ht1 : (res + 1) * b ^ t0 ≤ k) (ht2 : k ≤ res * b ^ (t0 + 1)) :
    ∃ ℓ : ℕ, t0 < ℓ ∧ k ≤ b ^ ℓ ∧ M - 1 < ℓ ∧
      ∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
        (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
        chi b 0 M u = ρ ∧ (Nat.digits b u).length = ℓ - t0 := by
  obtain ⟨ℓ, hℓ1, hℓ2, hℓ3⟩ := exists_large_len2 b k (max (M - 1) t0) hb hk
  have hℓt : t0 < ℓ := lt_of_le_of_lt (le_max_right _ _) hℓ3
  have hℓM : M - 1 < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ3
  obtain ⟨A, hA, hhit⟩ := hit_block_usable b M k a0 res ℓ (M - 1)
    ((res * b ^ ℓ + k - 1) / k) (b ^ ℓ / k - 1) hb hM hk ha0
    (by omega) (by omega) (by
      have h3 : 3 * b ^ (M - 1) ≤ 3 * b ^ (max (M - 1) t0) :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      omega)
    (fun u hu1 hu2 => hit_interval_subset k a0 res ℓ u hk ha0 hℓ2 hu1 hu2)
  refine ⟨ℓ, hℓt, hℓ2, hℓM, fun ρ hρ => ?_⟩
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hlo, hhi⟩ := hhit ρ hρ
  exact ⟨e, u, he, hmod, hdiv, hchi,
    len_eq_tier b k a0 res t0 ℓ u hb hk ha0 ht1 ht2 hℓt hlo hhi⟩

/-- 子区间命中块：`[X, X+Len)` 全在命中集内且长 `> 3 b^(M-1)` 时，
块内每剩余 ρ 有命中后缀 `(ℓ,e,u)` 且 `len u` 由块长恒定给出。
供 pp 两带共用（`hsub` 由 `hit_interval_subset` 在子区间内推出）。 -/
lemma band_hit (b M k a0 res ℓ X Len : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (ha0 : a0 < k) (hℓk : k ≤ b ^ ℓ)
    (hLen : 3 * b ^ (M - 1) < Len)
    (hsub : ∀ u : ℕ, X ≤ u → u < X + Len →
      (res * b ^ ℓ + k - 1) / k ≤ u ∧ u < (res * b ^ ℓ + k - 1) / k + (b ^ ℓ / k - 1)) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
      (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
      chi b 0 M u = ρ ∧ (Nat.digits b u).length = (Nat.digits b A).length + (M - 1) ∧
      X ≤ u ∧ u < X + Len ∧
      res * b ^ ℓ ≤ k * u + a0 ∧ k * u + a0 < (res + 1) * b ^ ℓ := by
  obtain ⟨A2, hA2, hX2, hXLen2, hcnt2⟩ := aligned_block_exists b (M - 1) X Len hb (by omega) hLen
  refine ⟨A2, hA2, fun ρ hρ => ?_⟩
  -- A2 块内点 u2 = A2*b^(M-1) + (b^i-1) 满足 ρ 命中（同 hit_block_usable 的构造）
  obtain ⟨kk, hkk⟩ := exists_add_mod_eq M ((Nat.digits b A2).count 0) ρ hρ
  set r0 := kk % M with hr0def
  have hr0lt : r0 < M := Nat.mod_lt kk (by omega)
  have hr0le : r0 ≤ M - 1 := by omega
  set i := (M - 1) - r0 with hidef
  have hile : i ≤ M - 1 := Nat.sub_le _ _
  set u2 := A2 * b ^ (M - 1) + (b ^ i - 1) with hu2def
  have hu2len : (Nat.digits b u2).length = (Nat.digits b A2).length + (M - 1) := by
    apply len_block_eq b A2 (b ^ i - 1) (M - 1) hb hA2
    have hpow_le : b ^ i ≤ b ^ (M - 1) := Nat.pow_le_pow_right (by omega) hile
    have hpow_pos : 1 ≤ b ^ (M - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hu2chi : chi b 0 M u2 = ρ := by
    rw [chi_def, hcnt2 i hile]
    have hsub3 : (Nat.digits b A2).count 0 + (M - 1) - i = (Nat.digits b A2).count 0 + r0 := by omega
    rw [hsub3]
    dsimp only [r0]
    rw [Nat.add_mod_mod]
    exact hkk
  have hu2lo : X ≤ u2 := le_trans hX2 (Nat.le_add_right _ _)
  have hu2hi : u2 < X + Len := by
    have hpow_le : b ^ i ≤ b ^ (M - 1) := Nat.pow_le_pow_right (by omega) hile
    have hpow_pos : 1 ≤ b ^ (M - 1) := Nat.one_le_pow _ _ (by omega)
    have hlt : u2 < (A2 + 1) * b ^ (M - 1) := by
      have e1 : (A2 + 1) * b ^ (M - 1) = A2 * b ^ (M - 1) + b ^ (M - 1) := by ring
      rw [hu2def, e1]
      omega
    exact lt_of_lt_of_le hlt hXLen2
  obtain ⟨hlo3, hhi3⟩ := hit_interval_subset k a0 res ℓ u2 hk ha0 hℓk (hsub u2 hu2lo hu2hi).1 (hsub u2 hu2lo hu2hi).2
  have hele : k * u2 + a0 - res * b ^ ℓ < b ^ ℓ := by
    have hsucc : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
    omega
  refine ⟨k * u2 + a0 - res * b ^ ℓ, u2, hele, ?_, ?_, hu2chi, hu2len, hu2lo, hu2hi, hlo3, hhi3⟩
  · have heq : res * b ^ ℓ + (k * u2 + a0 - res * b ^ ℓ) = k * u2 + a0 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]
  · have heq : res * b ^ ℓ + (k * u2 + a0 - res * b ^ ℓ) = k * u2 + a0 := by omega
    rw [heq, Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]

/-- 真前缀两带（命题 3.5 第九步的整式版）：取充分大 ℓ，两带
`{u : len u = ℓ - t0}`（`d=t0`）与 `{u : len u = ℓ - t0 + 1}`（`d=t0-1`）
内各含对齐块，块内 chi 命中任意 ρ。 -/
lemma pp_band_exists (b M k a0 res t0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (ha0 : a0 < k) (hres : res < k) (hres1 : 1 ≤ res)
    (h1 : res * b ^ t0 < k) (h2 : k < (res + 1) * b ^ t0) :
    ∃ ℓ : ℕ, t0 < ℓ ∧ k ≤ b ^ ℓ ∧ M - 1 < ℓ ∧
      (∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
        (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
        chi b 0 M u = ρ ∧ (Nat.digits b u).length = ℓ - t0) ∧
      (∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
        (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
        chi b 0 M u = ρ ∧ (Nat.digits b u).length = ℓ - t0 + 1) := by
  have hb0 : 0 < b := by omega
  -- 取 ℓ 使 b^(ℓ-t0) 巨大：ℓ = t0 + n，n = 3*b^(M-1)*k + k*(3*b^(M-1)+2)。
  -- 命中区间 [X0, X0+Len0) 中，X0 ≤ res*b^ℓ/k + 1 < B = b^(ℓ-t0)（res*b^t0 < k），
  -- 右端 > (res+1)*b^ℓ/k - 1 > B（(res+1)*b^t0 > k）。
  -- 两带长 ≥ (k - res*b^t0)*B/k - 2 与 ((res+1)*b^t0 - k)*B/k - 2，
  -- 取 B > k*(3*b^(M-1)+2) 时两带长 > 3*b^(M-1)。
  set n := k * (3 * b ^ (M - 1) + 3) + 1 with hndef
  obtain ⟨ℓ0, hℓ1, hℓ2, hℓ3⟩ := exists_large_len2 b k (t0 + n) hb hk
  -- exists_large_len2 给 ℓ0 > t0+n，故 ℓ0 - t0 > n，B = b^(ℓ0-t0) > b^n ≥ 2^n > n。
  -- 基本量：X0 = ⌈res b^ℓ0/k⌉（整式 (res*b^ℓ0+k-1)/k）、Len0 = b^ℓ0/k - 1、
  -- B = b^(ℓ0-t0)、c1' = k - res*b^t0 ≥ 1、c2' = (res+1)*b^t0 - k ≥ 1。
  set X0 := (res * b ^ ℓ0 + k - 1) / k with hX0def
  set Len0 := b ^ ℓ0 / k - 1 with hLen0def
  set Bv := b ^ (ℓ0 - t0) with hBdef
  have hℓ0t : t0 < ℓ0 := by omega
  have hpow : b ^ ℓ0 = b ^ t0 * Bv := by
    rw [hBdef, ← pow_add, Nat.add_sub_cancel' hℓ0t.le]
  have hBbig : Bv > k * (3 * b ^ (M - 1) + 3) := by
    have h1 : n < b ^ n := by
      have h2n : (2:ℕ) ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
      have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have h2 : b ^ n ≤ Bv := Nat.pow_le_pow_right hb0 (by omega)
    have h3 : k * (3 * b ^ (M - 1) + 3) < b ^ n := by omega
    omega
  have hX0hi : k * X0 ≤ res * b ^ ℓ0 + k - 1 := Nat.mul_div_le _ _
  have hX0lo : res * b ^ ℓ0 ≤ k * X0 + (k - 1) := by
    have h := Nat.div_add_mod (res * b ^ ℓ0 + k - 1) k
    have hm := Nat.mod_lt (res * b ^ ℓ0 + k - 1) hk
    rw [hX0def] at *
    omega
  have hLen0 : Len0 = b ^ ℓ0 / k - 1 := rfl
  have hRHS : X0 + Len0 > Bv := by
    -- X0 + Len0 ≥ res*b^ℓ0/k + b^ℓ0/k - 2 > Bv（(res+1)*b^t0 > k）
    have hq : k * (b ^ ℓ0 / k) ≥ b ^ ℓ0 - (k - 1) := by
      have h := Nat.div_add_mod (b ^ ℓ0) k
      have hm := Nat.mod_lt (b ^ ℓ0) hk
      omega
    have hsucc : (res + 1) * b ^ ℓ0 = res * b ^ ℓ0 + b ^ ℓ0 := by ring
    -- k*(X0+Len0) ≥ k*X0 + (b^ℓ0 - (k-1)) - k ≥ res*b^ℓ0 + b^ℓ0 - 2k + 1
    -- 与 k*Bv = k*b^(ℓ0-t0) 比较：k*Bv ≤ (res+1)*b^ℓ0 - Bv ≤ ... 用 h2：
    have hkB : k * Bv < (res + 1) * b ^ ℓ0 := by
      have e1 : (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := by rw [hpow]; ring
      have e2 : (res + 1) * b ^ t0 = k + ((res + 1) * b ^ t0 - k) := by omega
      have hge : Bv ≤ ((res + 1) * b ^ t0 - k) * Bv := by
        simpa using Nat.mul_le_mul_right Bv (show 1 ≤ (res + 1) * b ^ t0 - k by omega)
      have hpos : 0 < Bv := pow_pos hb0 _
      have e3 : ((res + 1) * b ^ t0) * Bv = k * Bv + ((res + 1) * b ^ t0 - k) * Bv := by
        conv_lhs => rw [e2]
        ring
      omega
    have hkle : k * (X0 + Len0) ≥ (res + 1) * b ^ ℓ0 - 3 * k + 1 := by
      have h1 : k * (X0 + Len0) = k * X0 + k * Len0 := by ring
      have h2 : k * Len0 = k * (b ^ ℓ0 / k) - k := by
        have hq1 : 1 ≤ b ^ ℓ0 / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hℓ2)
        have e1 : Len0 + 1 = b ^ ℓ0 / k := by rw [hLen0def]; omega
        have e2 : k * Len0 + k = k * (b ^ ℓ0 / k) := by
          rw [← e1]; ring
        omega
      have hge : (res + 1) * b ^ ℓ0 + 2 ≤ k * (X0 + Len0) + 3 * k := by
        have hsucc2 : (res + 1) * b ^ ℓ0 = res * b ^ ℓ0 + b ^ ℓ0 := by ring
        have hq2 : b ^ ℓ0 ≤ k * (b ^ ℓ0 / k) + (k - 1) := by
          have h := Nat.div_add_mod (b ^ ℓ0) k
          have hm := Nat.mod_lt (b ^ ℓ0) hk
          omega
        omega
      have hX0pos : 1 ≤ X0 := by
        rw [hX0def]
        have h1 : res * b ^ ℓ0 + k - 1 ≥ k := by
          have hr1 : 1 ≤ res * b ^ ℓ0 := by
            calc (1:ℕ) = 1 * 1 := (Nat.mul_one 1).symm
              _ ≤ res * b ^ ℓ0 := Nat.mul_le_mul hres1 (Nat.one_le_pow _ _ hb0)
          omega
        have h2 : 1 * k ≤ res * b ^ ℓ0 + k - 1 := by
          calc 1 * k = k := Nat.one_mul k
            _ ≤ res * b ^ ℓ0 + k - 1 := h1
        exact (Nat.le_div_iff_mul_le hk).mpr h2
      have hkX : k ≤ k * (X0 + Len0) := by
        have h1 : k * 1 ≤ k * (X0 + Len0) :=
          Nat.mul_le_mul_left k (by omega)
        have heq : k = k * 1 := (Nat.mul_one k).symm
        conv_lhs => rw [heq]
        exact h1
      omega
    by_contra hc
    push_neg at hc
    have h3 := Nat.mul_le_mul_left k hc
    -- 差量：(res+1)*b^ℓ0 = k*Bv + ((res+1)*b^t0-k)*Bv ≥ k*Bv + Bv > k*Bv + 3k
    have hdiff : (res + 1) * b ^ ℓ0 ≥ k * Bv + Bv + 3 * k := by
      have e1 : (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := by rw [hpow]; ring
      have e2 : ((res + 1) * b ^ t0) * Bv = k * Bv + ((res + 1) * b ^ t0 - k) * Bv := by
        have hkk : (res + 1) * b ^ t0 = k + ((res + 1) * b ^ t0 - k) := by omega
        conv_lhs => rw [hkk]
        ring
      have hge : ((res + 1) * b ^ t0 - k) * Bv ≥ Bv := by
        simpa using Nat.mul_le_mul_right Bv (show 1 ≤ (res + 1) * b ^ t0 - k by omega)
      have hBk : Bv ≥ 3 * k := by
        have hge2 : 3 * b ^ (M - 1) + 3 ≥ 3 := by omega
        have hle : 3 * k ≤ k * (3 * b ^ (M - 1) + 3) := by
          rw [Nat.mul_comm k (3 * b ^ (M - 1) + 3)]
          exact Nat.mul_le_mul_right k hge2
        omega
      omega
    omega
  have hX0ltB : X0 < Bv := by
    -- k*X0 ≤ res*b^ℓ0 + k - 1 < k*Bv（res*b^t0 < k）
    have hkB : res * b ^ ℓ0 + k - 1 < k * Bv := by
      have e1 : res * b ^ ℓ0 = (res * b ^ t0) * Bv := by rw [hpow]; ring
      have e2 : k * Bv = (k - res * b ^ t0) * Bv + (res * b ^ t0) * Bv := by
        have hkk : k = (k - res * b ^ t0) + res * b ^ t0 := by omega
        conv_lhs => rw [hkk]
        ring
      have hpos : 0 < Bv := pow_pos hb0 _
      have hge : (k - res * b ^ t0) * Bv ≥ Bv := by
        simpa using Nat.mul_le_mul_right Bv (show 1 ≤ k - res * b ^ t0 by omega)
      have hBk : Bv > k := by
        have hge2 : 3 * b ^ (M - 1) + 3 ≥ 3 := by omega
        have hlt : k * 1 < k * (3 * b ^ (M - 1) + 3) :=
          (Nat.mul_lt_mul_left hk).mpr (by omega)
        omega
      omega
    by_contra hc
    push_neg at hc
    have h3 := Nat.mul_le_mul_left k hc
    omega
  have hℓM : M - 1 < ℓ0 := by
    have hpowM : M - 1 < b ^ (M - 1) + 1 := by
      have h1 : M - 1 < 2 ^ (M - 1) + 1 := by
        have hlt : M - 1 < 2 ^ (M - 1) := Nat.lt_two_pow_self
        omega
      have h2 : 2 ^ (M - 1) ≤ b ^ (M - 1) := Nat.pow_le_pow_left hb _
      omega
    have hBk : M - 1 ≤ b ^ (M - 1) * k + 1 := by
      have h1 : b ^ (M - 1) ≤ b ^ (M - 1) * k :=
        Nat.le_mul_of_pos_right _ hk
      omega
    have hge : b ^ (M - 1) * k + 1 ≤ n := by
      rw [hndef]
      have h1 : b ^ (M - 1) * k ≤ k * (3 * b ^ (M - 1) + 3) := by
        rw [Nat.mul_comm (b ^ (M - 1)) k]
        exact Nat.mul_le_mul_left k (by omega)
      omega
    omega
  refine ⟨ℓ0, hℓ0t, hℓ2, hℓM, ?_, ?_⟩
  · -- d=t0 带：子区间 [X0, Bv)，长 Bv - X0 > 3*b^(M-1)
    intro ρ hρ
    have hLen1 : 3 * b ^ (M - 1) < Bv - X0 := by
      have hkB : k * Bv ≥ res * b ^ ℓ0 + k * (3 * b ^ (M - 1) + 3) := by
        have e2 : k * Bv = (k - res * b ^ t0) * Bv + res * b ^ ℓ0 := by
          have hkk : k = (k - res * b ^ t0) + res * b ^ t0 := by omega
          have e1 : res * b ^ ℓ0 = (res * b ^ t0) * Bv := by rw [hpow]; ring
          rw [e1]
          conv_lhs => rw [hkk]
          ring
        have e3 : (k - res * b ^ t0) * Bv ≥ Bv := by
          simpa using Nat.mul_le_mul_right Bv (show 1 ≤ k - res * b ^ t0 by omega)
        omega
      by_contra hc
      push_neg at hc
      have h7 := Nat.mul_le_mul_left k hc
      rw [Nat.mul_sub] at h7
      have hge : k * (3 * b ^ (M - 1)) < k * Bv - k * X0 := by
        have hX : k * X0 ≤ res * b ^ ℓ0 + k - 1 := hX0hi
        have h3 : k * (3 * b ^ (M - 1) + 3) = k * (3 * b ^ (M - 1)) + 3 * k := by ring
        omega
      omega
    obtain ⟨A, hA, hhit⟩ := band_hit b M k a0 res ℓ0 X0 (Bv - X0) hb hM hk ha0 hℓ2 hLen1
      (fun u hu1 hu2 => ⟨hu1, by
        have h2 : u < Bv := by omega
        have h3 : X0 + (Bv - X0) = Bv := by omega
        have h4 : u < X0 + Len0 := by omega
        omega⟩)
    obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hge, hlt, hlo, hhi2⟩ := hhit ρ hρ
    have hbound : b ^ (ℓ0 - t0 - 1) ≤ u ∧ u < b ^ (ℓ0 - t0) := by
      have h1 : u < Bv := by omega
      have h2 : b ^ (ℓ0 - t0 - 1) ≤ u := by
        -- 命中下界：k*u ≥ res*b^ℓ0 - a0 ≥ res*b^ℓ0 - (k-1)；
        -- 键 k < res*b^(t0+1)（由 h2 与 res≥1、b≥2）且差 ≥ b^(ℓ0-t0-1) > k
        obtain ⟨hlo', -⟩ := hit_interval_subset k a0 res ℓ0 u hk ha0 hℓ2 hge (by omega)
        have hkey : k < res * b ^ (t0 + 1) := by
          have e1 : res * b ^ (t0 + 1) = res * b * b ^ t0 := by rw [pow_succ]; ring
          have e2 : (res + 1) * b ^ t0 ≤ res * b * b ^ t0 := by
            have h3 : res + 1 ≤ res * b := by
              have h1 : res ≤ res * b := by
                simpa using Nat.mul_le_mul_left res (show 1 ≤ b by omega)
              have h2 : 1 ≤ res := hres1
              have h4 : res + 1 ≤ res + res := by omega
              have h5 : res + res ≤ res * b := by
                calc res + res = res * 2 := by ring
                  _ ≤ res * b := Nat.mul_le_mul_left res hb
              omega
            exact Nat.mul_le_mul_right _ h3
          omega
        -- 整式下界：b^ℓ0 = b^(t0+1) * b^(ℓ0-t0-1)（ℓ0 ≥ t0+1）
        have hpow2 : b ^ ℓ0 = b ^ (t0 + 1) * b ^ (ℓ0 - t0 - 1) := by
          rw [← pow_add, show t0 + 1 + (ℓ0 - t0 - 1) = ℓ0 by omega]
        have h3 : k * b ^ (ℓ0 - t0 - 1) ≤ res * b ^ ℓ0 := by
          have hlt : k * b ^ (ℓ0 - t0 - 1) < (res * b ^ (t0 + 1)) * b ^ (ℓ0 - t0 - 1) :=
            (Nat.mul_lt_mul_right (pow_pos hb0 _)).mpr hkey
          have heq2 : (res * b ^ (t0 + 1)) * b ^ (ℓ0 - t0 - 1) = res * b ^ ℓ0 := by
            rw [hpow2]; ring
          omega
        have h4 : k * b ^ (ℓ0 - t0 - 1) ≤ k * u + (k - 1) := by omega
        by_contra hc
        push_neg at hc
        have h5 : u + 1 ≤ b ^ (ℓ0 - t0 - 1) := by omega
        have h6 := Nat.mul_le_mul_left k h5
        have h7 : k * (u + 1) = k * u + k := by ring
        omega
      exact ⟨h2, h1⟩
    have hlen_eq : (Nat.digits b u).length = ℓ0 - t0 := by
      have h := len_eq_of_bounds b u (ℓ0 - t0) hb (by omega) hbound.1 hbound.2
      have e1 : ℓ0 - t0 - 1 = ℓ0 - t0 - 1 := rfl
      exact h
    exact ⟨e, u, he, hmod, hdiv, hchi, hlen_eq⟩
  · -- d=t0-1 带：子区间 [Bv, X0+Len0)，长 X0+Len0-Bv > 3*b^(M-1)
    intro ρ hρ
    have hLen2 : 3 * b ^ (M - 1) < (X0 + Len0) - Bv := by
      by_contra hc
      push_neg at hc
      have h7 := Nat.mul_le_mul_left k hc
      rw [Nat.mul_sub] at h7
      -- k*((X0+Len0)-Bv) ≤ 3*b^(M-1)*k 与下界矛盾（同 hRHS 证明）
      have hq : k * (b ^ ℓ0 / k) ≥ b ^ ℓ0 - (k - 1) := by
        have h := Nat.div_add_mod (b ^ ℓ0) k
        have hm := Nat.mod_lt (b ^ ℓ0) hk
        omega
      have hkB : k * Bv < (res + 1) * b ^ ℓ0 := by
        have e1 : (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := by rw [hpow]; ring
        have e2 : (res + 1) * b ^ t0 = k + ((res + 1) * b ^ t0 - k) := by omega
        have hpos : 0 < Bv := pow_pos hb0 _
        have hge : Bv ≤ ((res + 1) * b ^ t0 - k) * Bv := by
          simpa using Nat.mul_le_mul_right Bv (show 1 ≤ (res + 1) * b ^ t0 - k by omega)
        have e3 : ((res + 1) * b ^ t0) * Bv = k * Bv + ((res + 1) * b ^ t0 - k) * Bv := by
          conv_lhs => rw [e2]
          ring
        omega
      have hkle : k * (X0 + Len0) ≥ (res + 1) * b ^ ℓ0 - 3 * k + 1 := by
        have h1 : k * (X0 + Len0) = k * X0 + k * Len0 := by ring
        have h2 : k * Len0 = k * (b ^ ℓ0 / k) - k := by
          have hq1 : 1 ≤ b ^ ℓ0 / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hℓ2)
          have e1 : Len0 + 1 = b ^ ℓ0 / k := by rw [hLen0def]; omega
          have e2 : k * Len0 + k = k * (b ^ ℓ0 / k) := by
            rw [← e1]; ring
          omega
        have hge : (res + 1) * b ^ ℓ0 + 2 ≤ k * (X0 + Len0) + 3 * k := by
          have hsucc2 : (res + 1) * b ^ ℓ0 = res * b ^ ℓ0 + b ^ ℓ0 := by ring
          have hq2 : b ^ ℓ0 ≤ k * (b ^ ℓ0 / k) + (k - 1) := by
            have h := Nat.div_add_mod (b ^ ℓ0) k
            have hm := Nat.mod_lt (b ^ ℓ0) hk
            omega
          omega
        have hX0pos : 1 ≤ X0 := by
          rw [hX0def]
          have h1 : res * b ^ ℓ0 + k - 1 ≥ k := by
            have hr1 : 1 ≤ res * b ^ ℓ0 := by
              calc (1:ℕ) = 1 * 1 := (Nat.mul_one 1).symm
                _ ≤ res * b ^ ℓ0 := Nat.mul_le_mul hres1 (Nat.one_le_pow _ _ hb0)
            omega
          have h2 : 1 * k ≤ res * b ^ ℓ0 + k - 1 := by
            calc 1 * k = k := Nat.one_mul k
              _ ≤ res * b ^ ℓ0 + k - 1 := h1
          exact (Nat.le_div_iff_mul_le hk).mpr h2
        have hkX : k ≤ k * (X0 + Len0) := by
          have h1 : k * 1 ≤ k * (X0 + Len0) :=
            Nat.mul_le_mul_left k (by omega)
          have heq : k = k * 1 := (Nat.mul_one k).symm
          conv_lhs => rw [heq]
          exact h1
        omega
      have hBk : Bv > 2 * k := by
        have hge3 : 3 ≤ 3 * b ^ (M - 1) + 3 := by omega
        have hle : 3 * k ≤ k * (3 * b ^ (M - 1) + 3) := by
          rw [Nat.mul_comm k (3 * b ^ (M - 1) + 3)]
          exact Nat.mul_le_mul_right k hge3
        omega
      have hBk2 : k * (3 * b ^ (M - 1)) + 3 * k < Bv := by
        have e3 : k * (3 * b ^ (M - 1) + 3) = k * (3 * b ^ (M - 1)) + 3 * k := by ring
        rw [e3] at hBbig
        exact hBbig
      have hge2 : k * (X0 + Len0) + 2 * k ≥ k * Bv + Bv := by
        have hdiff2 : (res + 1) * b ^ ℓ0 ≥ k * Bv + Bv := by
          have e1 : (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := by rw [hpow]; ring
          have e2 : (res + 1) * b ^ t0 = k + ((res + 1) * b ^ t0 - k) := by omega
          have hge3 : Bv ≤ ((res + 1) * b ^ t0 - k) * Bv := by
            simpa using Nat.mul_le_mul_right Bv (show 1 ≤ (res + 1) * b ^ t0 - k by omega)
          have e3 : ((res + 1) * b ^ t0) * Bv = k * Bv + ((res + 1) * b ^ t0 - k) * Bv := by
            conv_lhs => rw [e2]
            ring
          omega
        omega
      omega
    obtain ⟨A, hA, hhit⟩ := band_hit b M k a0 res ℓ0 Bv ((X0 + Len0) - Bv) hb hM hk ha0 hℓ2 hLen2
      (fun u hu1 hu2 => ⟨by omega, by omega⟩)
    obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hge, hlt, hlo2, hhi2⟩ := hhit ρ hρ
    have hB1 : Bv ≤ u := hge
    have hB2 : u < b ^ (ℓ0 - t0 + 1) := by
      have hpow3 : b ^ (ℓ0 - t0 + 1) = Bv * b := by
        rw [hBdef, pow_succ]
      obtain ⟨-, hhi⟩ := hit_interval_subset k a0 res ℓ0 u hk ha0 hℓ2 (by omega) (by omega)
      have hkey : (res + 1) * b ^ t0 ≤ 2 * res * b ^ t0 := by
        have h1 : res + 1 ≤ 2 * res := by omega
        calc (res + 1) * b ^ t0 ≤ (2 * res) * b ^ t0 := Nat.mul_le_mul_right _ h1
          _ = 2 * res * b ^ t0 := by ring
      have hkey2 : k * b ^ (ℓ0 - t0 + 1) = k * Bv * b := by rw [hpow3]; ring
      have hkey3 : (res + 1) * b ^ ℓ0 < k * b ^ (ℓ0 - t0 + 1) := by
        have e1 : (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := by rw [hpow]; ring
        -- (res+1)*b^t0 ≤ res*b^(t0+1)/b^t0... 整式：(res+1)*b^t0 < k*b 当 res≥1?
        -- k < (res+1)*b^t0 ≤ (res+1)*b^t0; 需 (res+1)*b^t0 ≤ k*b:
        -- 因 k ≥ res*b^t0 + 1 ≥ ... (res+1)*b^t0 ≤ res*b^t0 + b^t0 ≤ ... 用 b^t0 ≤ k? 不真.
        -- 正确键：c2 < b：(res+1)*b^t0 < k*b ⟺ (res+1)*b^(t0-1) < k*b^(?)...
        -- 由 res*b^(t0) < k 与 res ≥ 1：(res+1)*b^t0 = res*b^t0 + b^t0 < k + b^t0；
        -- 又 b^t0 ≤ res*b^t0*(b-1)+... 当 b≥2, res≥1: b^t0 ≤ (b-1)*res*b^t0 ≤ (b-1)*k
        -- 故 (res+1)*b^t0 < k + (b-1)*k = b*k. ✓
        have hbt : b ^ t0 ≤ (b - 1) * k := by
          have hbt1 : b ^ t0 ≤ (b - 1) * (res * b ^ t0) := by
            have h5 : 1 ≤ (b - 1) * res := by
              have hb1 : 1 ≤ b - 1 := by omega
              calc (1:ℕ) = 1 * 1 := (Nat.mul_one 1).symm
                _ ≤ (b - 1) * res := Nat.mul_le_mul hb1 (by omega)
            calc b ^ t0 = 1 * b ^ t0 := (one_mul _).symm
              _ ≤ ((b - 1) * res) * b ^ t0 := Nat.mul_le_mul_right _ h5
              _ = (b - 1) * (res * b ^ t0) := by ring
          have h6 : (b - 1) * (res * b ^ t0) ≤ (b - 1) * k :=
            Nat.mul_le_mul_left _ (le_of_lt h1)
          omega
        have hlt2 : (res + 1) * b ^ t0 < b * k := by
          have e3 : (res + 1) * b ^ t0 = res * b ^ t0 + b ^ t0 := by ring
          have e4 : b * k = k + (b - 1) * k := by
            cases b with
            | zero => omega
            | succ b' => simp [Nat.succ_mul]; ring
          omega
        calc (res + 1) * b ^ ℓ0 = ((res + 1) * b ^ t0) * Bv := e1
          _ < (b * k) * Bv := (Nat.mul_lt_mul_right (pow_pos hb0 _)).mpr hlt2
          _ = k * b ^ (ℓ0 - t0 + 1) := by rw [hpow3]; ring
      by_contra hc
      push_neg at hc
      have h4 := Nat.mul_le_mul_left k hc
      omega
    have hlen_eq : (Nat.digits b u).length = ℓ0 - t0 + 1 := by
      have h1 : b ^ (ℓ0 - t0 + 1 - 1) ≤ u := by
        have e1 : ℓ0 - t0 + 1 - 1 = ℓ0 - t0 := by omega
        rw [e1]
        exact hB1
      exact len_eq_of_bounds b u (ℓ0 - t0 + 1) hb (by omega) h1 hB2
    exact ⟨e, u, he, hmod, hdiv, hchi, hlen_eq⟩

end EJC28P12
