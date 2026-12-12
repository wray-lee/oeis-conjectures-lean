import Proofs.EJC_28_3_P12_NcA_BpBridge
import Proofs.EJC_28_3_P12_GenM_Chain
import Proofs.EJC_28_3_P12_Long_M7b
import Proofs.EJC_28_3_P12_Long_M6b
import Proofs.EJC_28_3_P12_NcA_Layers
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_GenM_Base1
import Mathlib.Tactic

/-!
# r31 NcA：乘底链（`R ≠ 0` 步与 `R = 0` 步，proof.md §4–§5）

`m0 = k*b^j`，链步 `rp = b*rprev + d0`，`T = T(m0, rprev)`。
增量判据来自 `M6`（M6c L638）及其包装 `sc_step_one_ne` / `sc_step_one_zero` /
`sc_step_two`（M7b L213/L222/L238）。

- `R ≠ 0` 步：`δ = 1`，直接取 `sc_step_one_ne`（对一般 `m` 成立，无互素假设，
  GenM `bp_sc_step_ne` 同型，已真证可转发重命名）。
- `R = 0` 步：`δ = 1 + eps_top`，由命题 5.1（有档）、5.2（`rp = 0`）、
  5.3a（`t ≥ 2` 前缀单点）、5.3b（`t = 1` 前缀 `c` 非单点）四支加桥引理 2.3
  与 `M6` 拼装。`eps_top` 写成 `epsH b M k (j+1) r (j+1)`（Recur `nc_epsH_top`），
  与之逐字相同，在 Main 组装时抵消。
- 本文件内的 `nc_` 大 L 条均属 `R = 0` 链的语言层判据，与 Base2 的
  命题 3.4'／3.6 同源（层方程、两带），只是模数换为一般 `m0 = k*b^h`。
  填写时可与 Base2 并行（互不 import，只共用 BpBridge 接口）。
-/

namespace EJC28P12

/-- `R ≠ 0` 的链步：`δ = 1`。直接包装 `sc_step_one_ne`（M7b L213）：
`sc (L b 0 M R (k*b^(j+1)) r) = sc (L b 0 M R (k*b^j) (r/b)) + 1`。
转发 GenM `bp_sc_step_ne` 的同型证明（依赖 `Nat.Coprime` 假设，
见 blueprint §6 说明：GenM 版带 `hkb` 假设，本条去掉它）。难度 S。 -/
lemma nc_sc_step_ne (b M R k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k)
    (hr : r < k * b ^ (j + 1)) (hR0 : R ≠ 0) :
    sc (L b 0 M R (k * b ^ (j + 1)) r) =
      sc (L b 0 M R (k * b ^ j) (r / b)) + 1 := by
  have hb0 : 0 < b := by omega
  have hmk : 0 < k * b ^ j := Nat.mul_pos hk (pow_pos hb0 j)
  have hmod : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
  have hrq : r / b < k * b ^ j := by
    rw [Nat.div_lt_iff_lt_mul hb0, ← hmod]
    exact hr
  have step := sc_step_one_ne (b := b) (M := M) (R := R) (m := k * b ^ j)
    (r := r / b) (d0 := r % b) hb hM hR hmk hrq (Nat.mod_lt r hb0) hR0
  rw [Nat.div_add_mod r b, ← hmod] at step
  exact step

/-- `R = 0` 且 `rp ≥ m0` 的链步：`δ = 1`（`M6` 的 `rp < m` 合取项为假）。
直接包装 `sc_step_one_zero`（M7b L222）取 `Or.inl`。难度 S（已真证）。 -/
lemma nc_sc_step_zero_of_ge (b M k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hr : r < k * b ^ (j + 1)) (hge : ¬ r < k * b ^ j) :
    sc (L b 0 M 0 (k * b ^ (j + 1)) r) =
      sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 := by
  have hb0 : 0 < b := by omega
  have hmk : 0 < k * b ^ j := Nat.mul_pos hk (pow_pos hb0 j)
  have hmod : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
  have hrq : r / b < k * b ^ j := by
    rw [Nat.div_lt_iff_lt_mul hb0, ← hmod]
    exact hr
  have hnot : ¬ b * (r / b) + r % b < k * b ^ j := by
    rw [Nat.div_add_mod r b]
    exact hge
  have step := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j)
    (r := r / b) (d0 := r % b) hb hM hmk hrq (Nat.mod_lt r hb0) (Or.inl hnot)
  rw [Nat.div_add_mod r b, ← hmod] at step
  exact step

/-- 命题 5.4（链式无阻挡，L1246–1252）：`rprev / b^ℓ ≠ rp`
（`rp = b*rprev + d0`，`0 < rp`）。`ℓ = 0` 连同 `rp = b*rprev + d0`、
`0 < rp` 矛盾；`ℓ ≥ 1` 时 `rprev/b^ℓ ≤ rprev/b < rp`。难度 S。 -/
lemma nc_chain_no_short_block (b rprev d0 rp ℓ : ℕ) (hb : 2 ≤ b)
    (hrp_eq : rp = b * rprev + d0) (hrp0 : 0 < rp) :
    rprev / b ^ ℓ ≠ rp := by
  intro h
  rcases Nat.eq_zero_or_pos ℓ with h0 | h0
  · subst h0
    simp only [pow_zero, Nat.div_one] at h
    have hrprev : rprev < rp := by
      rw [hrp_eq]
      nlinarith [hb, hrp0]
    omega
  · have hle : rprev / b ^ ℓ ≤ rprev / b := by
      have hpow : b ≤ b ^ ℓ := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ ℓ := Nat.pow_le_pow_right (by omega) h0
      exact Nat.div_le_div_left hpow (by omega : 0 < b)
    have hlt : rprev / b < rp := by
      by_cases hr0 : rprev = 0
      · rw [hr0]
        simp
        omega
      · have h1 : rprev / b < rprev := Nat.div_lt_self (by omega) hb
        have hrprev : rprev < rp := by
          rw [hrp_eq]
          nlinarith [hb, hrp0]
        omega
    omega

/-- 命题 5.2（`rp = 0`，L1085–1093）：`C_T(0)` 单点，即
`¬ 2 ≤ card (clsZ b M 0 m0 0 0)`（任意 `m0 ≥ 1`）。
GenM `bp_not_two_le_card_clsZ_zero_genm` 已证，只用空后缀／全零后缀扫描，
不需要互素、不计主类。直接转发。 -/
lemma nc_not_two_le_card_zero (b M m0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hm0 : 0 < m0) :
    ¬ 2 ≤ Nat.card (clsZ b M 0 m0 0 0) :=
  bp_not_two_le_card_clsZ_zero_genm b M m0 hb hM hm0

lemma f3_two_le_card_tier_aux (b M k h rprev d0 rp s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hrprev : rprev < k * b ^ h) (hd0 : d0 < b)
    (hrp_eq : rp = b * rprev + d0) (hrp0 : 0 < rp) (hrp : rp < k * b ^ h)
    (htier1 : (rp + 1) * b ^ s ≤ k * b ^ h)
    (htier2 : k * b ^ h ≤ rp * b ^ (s + 1)) :
    2 ≤ Nat.card (clsZ b M 0 (k * b ^ h) rprev rp) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  have hrr : rprev < rp := by
    have := lt_bmul_add (b := b) (r := rprev) (d0 := d0) hb (by omega)
    omega
  -- 长层：ℓ ≥ s 时 len(u) = ℓ - s
  have hlen_long : ∀ ℓ e : ℕ, e < b ^ ℓ → s ≤ ℓ →
      (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - s := by
    intro ℓ e he hℓ
    have hb1 : 1 < b := by omega
    have hsplit : b ^ ℓ = b ^ s * b ^ (ℓ - s) := by
      rw [← pow_add]; congr 1; omega
    have hVlo : s < ℓ → b ^ (ℓ - s - 1) ≤ (rp * b ^ ℓ + e) / (k * b ^ h) := by
      intro hsℓ
      rw [Nat.le_div_iff_mul_le hm0]
      have hsplit1 : b ^ ℓ = b ^ (ℓ - s - 1) * b ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      calc b ^ (ℓ - s - 1) * (k * b ^ h) ≤ b ^ (ℓ - s - 1) * (rp * b ^ (s + 1)) :=
            Nat.mul_le_mul_left _ htier2
        _ = rp * b ^ ℓ := by rw [hsplit1]; ring
        _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
    have hVhi : (rp * b ^ ℓ + e) / (k * b ^ h) < b ^ (ℓ - s) := by
      rw [Nat.div_lt_iff_lt_mul hm0]
      have h1 : rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
        calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
          _ = (rp + 1) * b ^ ℓ := by ring
      have h2 : (rp + 1) * b ^ ℓ ≤ (k * b ^ h) * b ^ (ℓ - s) := by
        rw [hsplit]
        calc (rp + 1) * (b ^ s * b ^ (ℓ - s)) = ((rp + 1) * b ^ s) * b ^ (ℓ - s) := by ring
          _ ≤ (k * b ^ h) * b ^ (ℓ - s) := Nat.mul_le_mul_right _ htier1
      have h4 : (k * b ^ h) * b ^ (ℓ - s) = b ^ (ℓ - s) * (k * b ^ h) := by ring
      omega
    have hle1 : (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length ≤ ℓ - s :=
      (Nat.digits_length_le_iff hb1 _).mpr hVhi
    have hge1 : ℓ - s ≤ (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length := by
      rcases Nat.eq_zero_or_pos (ℓ - s) with hz | hp
      · rw [hz]; exact Nat.zero_le _
      · have hh := (Nat.lt_digits_length_iff hb1 ((rp * b ^ ℓ + e) / (k * b ^ h))).mpr (hVlo (by omega))
        omega
    omega
  -- 短层：ℓ < s 时 V < m0，故 u = 0
  have hshort : ∀ ℓ e : ℕ, e < b ^ ℓ → ℓ < s →
      rp * b ^ ℓ + e < k * b ^ h := by
    intro ℓ e he hℓ
    have h1 : rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
      calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
        _ = (rp + 1) * b ^ ℓ := by ring
    have h2 : (rp + 1) * b ^ ℓ ≤ (rp + 1) * b ^ s := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right hb0 (by omega)
    have h3 : rp * b ^ ℓ + e < k * b ^ h := lt_of_lt_of_le h1 (le_trans h2 htier1)
    exact h3
  -- 短层两侧同空：命中要求 rprev / b^ℓ = rp（ℓ=0 时 rprev=rp），由链式无阻挡排除
  have hshort_empty : ∀ ℓ e : ℕ, e < b ^ ℓ → ℓ < s →
      ¬ ((rp * b ^ ℓ + e) % (k * b ^ h) = rprev) := by
    intro ℓ e he hℓ hhit
    have hV := hshort ℓ e he hℓ
    rw [Nat.mod_eq_of_lt hV] at hhit
    have hge : rp * b ^ ℓ ≤ rprev := by
      have : rp * b ^ ℓ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
      omega
    have hdiv : rp ≤ rprev / b ^ ℓ := by
      rw [Nat.le_div_iff_mul_le (pow_pos hb0 ℓ)]
      exact hge
    have hle : rprev / b ^ ℓ ≤ rp := by
      rcases Nat.eq_zero_or_pos ℓ with hz | hp
      · subst hz
        simp only [pow_zero, Nat.div_one]
        have h1 : rprev ≤ b * rprev := by
          calc rprev = 1 * rprev := (Nat.one_mul rprev).symm
            _ ≤ b * rprev := Nat.mul_le_mul_right rprev (by omega)
        omega
      · have hpow : b ≤ b ^ ℓ := by
          calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ ℓ := Nat.pow_le_pow_right hb0 hp
        have h3 : rprev / b ^ ℓ ≤ rprev / b :=
          Nat.div_le_div_left hpow hb0
        have h4 : rprev / b < rp := by
          rw [hrp_eq]
          rcases Nat.eq_zero_or_pos rprev with hr | hr
          · subst hr
            simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_div]
            omega
          · rw [Nat.div_lt_iff_lt_mul hb0]
            have h5 : rprev * 1 < rprev * b :=
              Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hr
            have h6 : rprev * b = b * rprev := by ring
            have h7 : b * rprev ≤ (b * rprev + d0) * b := by
              have h8 : b * rprev * 1 ≤ b * rprev * b :=
                Nat.mul_le_mul_left (b * rprev) (by omega : 1 ≤ b)
              have h9 : b * rprev * b ≤ (b * rprev + d0) * b :=
                Nat.mul_le_mul_right b (by omega : b * rprev ≤ b * rprev + d0)
              omega
            omega
        omega
    have heq : rprev / b ^ ℓ = rp := le_antisymm hle hdiv
    exact nc_chain_no_short_block b rprev d0 rp ℓ hb hrp_eq hrp0 heq
  obtain ⟨t, ht⟩ := exists_add_mod_eq M s 0 (by omega)
  have hq : qT b 0 M 0 (k * b ^ h) rprev (b ^ t * (k * b ^ h) + rp) =
      qT b 0 M 0 (k * b ^ h) rprev rp := by
    rw [qT_eq_iff _ _ _ _ _ _ _ _ hb]
    intro ℓ e he
    by_cases hℓ : s ≤ ℓ
    · rw [inT_gm_pos hb hm0 hrp (pow_pos hb0 t) he, hlen_long ℓ e he hℓ,
        chi_pow_digit b M t hb]
      change _ ↔ ((rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧ chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) = 0)
      refine and_congr_right (fun _ => ?_)
      have h0 : (t % M + (ℓ - (ℓ - s))) % M = 0 := by
        have hsub : ℓ - (ℓ - s) = s := by omega
        rw [Nat.mod_add_mod, Nat.add_comm, hsub]
        exact ht
      rw [show ∀ a c d : ℕ, a + c + d = c + (a + d) from fun a c d => by omega,
        mod_add_of_mod_eq_zero _ _ h0, chi_mod]
    · push_neg at hℓ
      have hV := hshort ℓ e he hℓ
      have hu0 : (rp * b ^ ℓ + e) / (k * b ^ h) = 0 := Nat.div_eq_of_lt hV
      have hempty := hshort_empty ℓ e he hℓ
      constructor
      · intro hmem
        rw [inT_gm hm0] at hmem
        exact absurd hmem.1 hempty
      · intro hmem
        exact absurd hmem.1 hempty
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hm0 (by omega)]
  refine ⟨piZ b M (k * b ^ h) (b ^ t * (k * b ^ h) + rp), piZ b M (k * b ^ h) rp,
    ⟨_, rfl, hq⟩, ⟨_, rfl, rfl⟩, ?_⟩
  intro hh
  have h2 : decide (b ^ t * (k * b ^ h) + rp < k * b ^ h) = decide (rp < k * b ^ h) :=
    congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) hh
  have hge : ¬ (b ^ t * (k * b ^ h) + rp < k * b ^ h) := by
    have hh2 : k * b ^ h ≤ b ^ t * (k * b ^ h) := by
      calc k * b ^ h = 1 * (k * b ^ h) := (Nat.one_mul _).symm
        _ ≤ b ^ t * (k * b ^ h) := Nat.mul_le_mul_right _ (one_le_pow' hb t)
    omega
  rw [decide_eq_false hge, decide_eq_true hrp] at h2
  exact Bool.false_ne_true h2

set_option maxHeartbeats 1600000 in
/-- 命题 5.1(i) 后半（类比较，推广 M7b 的 `qT_rp_eq_iff`）：
有档时 `C_T(rp) = C_T(rp + m0 * b)`（写成 `qT` 相等，经
`clsZ_eq_of_qT_eq`/`qT_eq_of_clsZ_eq` 与 M6 对齐）当且仅当档号
`s ≡ M - 1 (mod M)`。长层 `d = s` 两侧差 `s + 1`；
短层由命题 5.3 两侧同空。拼接时再用 `bp_tier_eq` 把 `s` 换成
`h - e_k(rp)`，得 `Φ_0` 判据（§5.4）。难度 L。
纸面：proof.md 命题 5.1(i)。 -/
lemma f3_qT_eq_iff_tier_aux (b M k h rprev d0 rp s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hrprev : rprev < k * b ^ h) (hd0 : d0 < b)
    (hrp_eq : rp = b * rprev + d0) (hrp0 : 0 < rp) (hrp : rp < k * b ^ h)
    (htier1 : (rp + 1) * b ^ s ≤ k * b ^ h)
    (htier2 : k * b ^ h ≤ rp * b ^ (s + 1)) :
    qT b 0 M 0 (k * b ^ h) rprev rp =
        qT b 0 M 0 (k * b ^ h) rprev (rp + (k * b ^ h) * b * 1) ↔
      s % M = M - 1 := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  have hrr : rprev < rp := by
    have := lt_bmul_add (b := b) (r := rprev) (d0 := d0) hb (by omega)
    omega
  -- 长层：ℓ ≥ s 时 len(u) = ℓ - s
  have hlen_long : ∀ ℓ e : ℕ, e < b ^ ℓ → s ≤ ℓ →
      (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - s := by
    intro ℓ e he hℓ
    have hb1 : 1 < b := by omega
    have hsplit : b ^ ℓ = b ^ s * b ^ (ℓ - s) := by
      rw [← pow_add]; congr 1; omega
    have hVlo : s < ℓ → b ^ (ℓ - s - 1) ≤ (rp * b ^ ℓ + e) / (k * b ^ h) := by
      intro hsℓ
      rw [Nat.le_div_iff_mul_le hm0]
      have hsplit1 : b ^ ℓ = b ^ (ℓ - s - 1) * b ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      calc b ^ (ℓ - s - 1) * (k * b ^ h) ≤ b ^ (ℓ - s - 1) * (rp * b ^ (s + 1)) :=
            Nat.mul_le_mul_left _ htier2
        _ = rp * b ^ ℓ := by rw [hsplit1]; ring
        _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
    have hVhi : (rp * b ^ ℓ + e) / (k * b ^ h) < b ^ (ℓ - s) := by
      rw [Nat.div_lt_iff_lt_mul hm0]
      have h1 : rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
        calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
          _ = (rp + 1) * b ^ ℓ := by ring
      have h2 : (rp + 1) * b ^ ℓ ≤ (k * b ^ h) * b ^ (ℓ - s) := by
        rw [hsplit]
        calc (rp + 1) * (b ^ s * b ^ (ℓ - s)) = ((rp + 1) * b ^ s) * b ^ (ℓ - s) := by ring
          _ ≤ (k * b ^ h) * b ^ (ℓ - s) := Nat.mul_le_mul_right _ htier1
      have h4 : (k * b ^ h) * b ^ (ℓ - s) = b ^ (ℓ - s) * (k * b ^ h) := by ring
      omega
    have hle1 : (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length ≤ ℓ - s :=
      (Nat.digits_length_le_iff hb1 _).mpr hVhi
    have hge1 : ℓ - s ≤ (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length := by
      rcases Nat.eq_zero_or_pos (ℓ - s) with hz | hp
      · rw [hz]; exact Nat.zero_le _
      · have hh := (Nat.lt_digits_length_iff hb1 ((rp * b ^ ℓ + e) / (k * b ^ h))).mpr (hVlo (by omega))
        omega
    omega
  -- 短层：ℓ < s 时 V < m0，故 u = 0
  have hshort : ∀ ℓ e : ℕ, e < b ^ ℓ → ℓ < s →
      rp * b ^ ℓ + e < k * b ^ h := by
    intro ℓ e he hℓ
    have h1 : rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
      calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
        _ = (rp + 1) * b ^ ℓ := by ring
    have h2 : (rp + 1) * b ^ ℓ ≤ (rp + 1) * b ^ s := by
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right hb0 (by omega)
    have h3 : rp * b ^ ℓ + e < k * b ^ h := lt_of_lt_of_le h1 (le_trans h2 htier1)
    exact h3
  -- 短层两侧同空：命中要求 rprev / b^ℓ = rp（ℓ=0 时 rprev=rp），由链式无阻挡排除
  have hshort_empty : ∀ ℓ e : ℕ, e < b ^ ℓ → ℓ < s →
      ¬ ((rp * b ^ ℓ + e) % (k * b ^ h) = rprev) := by
    intro ℓ e he hℓ hhit
    have hV := hshort ℓ e he hℓ
    rw [Nat.mod_eq_of_lt hV] at hhit
    have hge : rp * b ^ ℓ ≤ rprev := by
      have : rp * b ^ ℓ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
      omega
    have hdiv : rp ≤ rprev / b ^ ℓ := by
      rw [Nat.le_div_iff_mul_le (pow_pos hb0 ℓ)]
      exact hge
    have hle : rprev / b ^ ℓ ≤ rp := by
      rcases Nat.eq_zero_or_pos ℓ with hz | hp
      · subst hz
        simp only [pow_zero, Nat.div_one]
        have h1 : rprev ≤ b * rprev := by
          calc rprev = 1 * rprev := (Nat.one_mul rprev).symm
            _ ≤ b * rprev := Nat.mul_le_mul_right rprev (by omega)
        omega
      · have hpow : b ≤ b ^ ℓ := by
          calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ ℓ := Nat.pow_le_pow_right hb0 hp
        have h3 : rprev / b ^ ℓ ≤ rprev / b :=
          Nat.div_le_div_left hpow hb0
        have h4 : rprev / b < rp := by
          rw [hrp_eq]
          rcases Nat.eq_zero_or_pos rprev with hr | hr
          · subst hr
            simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_div]
            omega
          · rw [Nat.div_lt_iff_lt_mul hb0]
            have h5 : rprev * 1 < rprev * b :=
              Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hr
            have h6 : rprev * b = b * rprev := by ring
            have h7 : b * rprev ≤ (b * rprev + d0) * b := by
              have h8 : b * rprev * 1 ≤ b * rprev * b :=
                Nat.mul_le_mul_left (b * rprev) (by omega : 1 ≤ b)
              have h9 : b * rprev * b ≤ (b * rprev + d0) * b :=
                Nat.mul_le_mul_right b (by omega : b * rprev ≤ b * rprev + d0)
              omega
            omega
        omega
    have heq : rprev / b ^ ℓ = rp := le_antisymm hle hdiv
    exact nc_chain_no_short_block b rprev d0 rp ℓ hb hrp_eq hrp0 heq
  have hNB : rp + (k * b ^ h) * b * 1 = b * (k * b ^ h) + rp := by ring
  rw [hNB, qT_eq_iff _ _ _ _ _ _ _ _ hb]
  constructor
  · intro hall
    by_contra hne
    -- 取足够大的 ℓ 使长层见证引理的阈值成立，ρ=0
    obtain ⟨ℓ0, hℓ0⟩ : ∃ ℓ0 : ℕ, 3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) < b ^ ℓ0 := by
      refine ⟨3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) + 1, ?_⟩
      calc 3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) <
            2 ^ (3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h))) := Nat.lt_two_pow_self
        _ ≤ b ^ (3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h))) :=
            Nat.pow_le_pow_left hb _
        _ ≤ b ^ (3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) + 1) :=
            Nat.pow_le_pow_right hb0 (by omega)
    have hℓs : s ≤ ℓ0 := by
      by_contra hcon
      push_neg at hcon
      have h1 : b ^ ℓ0 ≤ b ^ s := Nat.pow_le_pow_right hb0 (by omega)
      have h2 : b ^ ℓ0 ≤ k * b ^ h := by
        calc b ^ ℓ0 ≤ (rp + 1) * b ^ s := by
              calc b ^ ℓ0 ≤ 1 * b ^ s := by rw [Nat.one_mul]; exact h1
                _ ≤ (rp + 1) * b ^ s := Nat.mul_le_mul_right _ (by omega)
          _ ≤ k * b ^ h := htier1
      have h3 : 1 * (k * b ^ h) ≤ 3 * (k * b ^ h) * b ^ (M - 1) := by
        have hh : 1 ≤ 3 * b ^ (M - 1) := by
          have := Nat.one_le_pow (M - 1) b hb0
          omega
        calc 1 * (k * b ^ h) ≤ (3 * b ^ (M - 1)) * (k * b ^ h) := Nat.mul_le_mul_right _ hh
          _ = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
      omega
    obtain ⟨e, he, hmod, hlen, hchi⟩ :=
      exists_long_witness hb hM hk hrp0 hrp hrprev htier1 htier2 hℓ0 (ρ := 0) (by omega)
    have hmem_rp : inT b 0 M 0 (k * b ^ h) rprev (rp * b ^ ℓ0 + e) := by
      change (rp * b ^ ℓ0 + e) % (k * b ^ h) = rprev ∧
        chi b 0 M ((rp * b ^ ℓ0 + e) / (k * b ^ h)) = 0
      exact ⟨hmod, hchi⟩
    have hmem_NB := (hall ℓ0 e he).mp hmem_rp
    rw [inT_gm_pos hb hm0 hrp (by omega : 0 < b) he, hlen, chi_base b M hb hM] at hmem_NB
    obtain ⟨-, hNB⟩ := hmem_NB
    have hcontra : ((1 : ℕ) + 0 + s) % M = 0 := by
      have hh := hNB
      rw [hchi] at hh
      have hsub : ℓ0 - (ℓ0 - s) = s := by omega
      rw [hsub] at hh
      exact hh
    apply hne
    have hcontra2 : (s + 1) % M = 0 := by
      rw [show s + 1 = 1 + 0 + s by omega]
      exact hcontra
    exact (mod_add_one_eq_zero_iff' M s hM).mp hcontra2
  · intro hmod ℓ e he
    by_cases hℓ : s ≤ ℓ
    · rw [inT_gm_pos hb hm0 hrp (by omega : 0 < b) he, hlen_long ℓ e he hℓ, chi_base b M hb hM]
      change ((rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧ chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) = 0) ↔ _
      refine and_congr_right (fun _ => ?_)
      have hsub : ℓ - (ℓ - s) = s := by omega
      rw [hsub, show ∀ c d : ℕ, 1 + c + d = c + (d + 1) from fun c d => by omega,
        mod_add_of_mod_eq_zero _ _ ((mod_add_one_eq_zero_iff' M _ hM).mpr hmod), chi_mod]
    · push_neg at hℓ
      have hempty := hshort_empty ℓ e he hℓ
      constructor
      · intro hmem
        exact absurd hmem.1 hempty
      · intro hmem
        rw [inT_gm_pos hb hm0 hrp (by omega : 0 < b) he] at hmem
        exact absurd hmem.1 hempty

lemma f3_div_lt_div_dvd (k B d : ℕ) (hBpos : 0 < B) (hBdvd : B ∣ k) (hBlt : B < d)
    (hd : d ≤ k) :
    k / d < k / B := by
  have hpos : 0 < k / d := Nat.div_pos hd (by omega)
  have h1 : (k / d) * B < (k / d) * d := Nat.mul_lt_mul_of_pos_left hBlt hpos
  have h2 : (k / d) * d ≤ k := Nat.div_mul_le_self k d
  have h3 : (k / B) * B = k := Nat.div_mul_cancel hBdvd
  have h4 : (k / d) * B < (k / B) * B := by omega
  exact (Nat.mul_lt_mul_right hBpos).mp h4

lemma f3_prefix_facts (b k t : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k) (ht1 : 1 ≤ t)
    (htL : t < (Nat.digits b k).length) (hpos : 1 ≤ k / b ^ t) :
    (k / b ^ t) * b ^ t < k ∧ k < (k / b ^ t + 1) * b ^ t ∧ k / b ^ t < k := by
  have hb0 : 0 < b := by omega
  have hpt : (k / b ^ t) * b ^ t ≤ k := Nat.div_mul_le_self k (b ^ t)
  have hlt : k < (k / b ^ t + 1) * b ^ t :=
    (Nat.div_lt_iff_lt_mul (pow_pos hb0 t)).mp (Nat.lt_succ_self _)
  have hb1t : 1 < b ^ t := by
    calc (1:ℕ) < b := by omega
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ t := Nat.pow_le_pow_right hb0 ht1
  have hpk : k / b ^ t < k := Nat.div_lt_self hk hb1t
  have hstrict : (k / b ^ t) * b ^ t < k := by
    by_contra hc
    push_neg at hc
    have heq : (k / b ^ t) * b ^ t = k := le_antisymm hpt hc
    have hdvd : b ∣ k := by
      have h1 : b ∣ b ^ t := by
        rcases t with _ | t'
        · omega
        · rw [pow_succ']; exact ⟨b ^ t', by ring⟩
      have h2 : b ∣ (k / b ^ t) * b ^ t := Dvd.dvd.mul_left h1 _
      rwa [heq] at h2
    exact hbk hdvd
  exact ⟨hstrict, hlt, hpk⟩

lemma f3_b_pow_le_k (b k t : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (htL : t < (Nat.digits b k).length) :
    b ^ t ≤ k := by
  have hb0 : 0 < b := by omega
  have hlen1 : 1 ≤ (Nat.digits b k).length := len_pos hb hk
  have h1 : b ^ t ≤ b ^ ((Nat.digits b k).length - 1) :=
    Nat.pow_le_pow_right hb0 (by omega)
  exact le_trans h1 (pow_len_pred_le hb hk)

lemma f3_b_lt_k (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hL : 2 ≤ (Nat.digits b k).length) : b < k := by
  have h1 : b ≤ k := by
    have h := f3_b_pow_le_k b k 1 hb hk (by omega)
    rwa [pow_one] at h
  by_cases heq : b = k
  · exfalso
    apply hbk
    exact heq ▸ dvd_refl b
  · omega

lemma f3_c_lt_K0 (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hL : 2 ≤ (Nat.digits b k).length) :
    k / b < k / bPart b k := by
  obtain ⟨hB2, hBlt, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hbgt := f3_b_lt_k b k hb hk hbk hL
  have hBdvd : bPart b k ∣ k := (bPart_spec b k hb hk).1
  exact f3_div_lt_div_dvd k (bPart b k) b (by omega) hBdvd hBlt (by omega)

lemma f3_pt_lt_K0 (b k t : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (ht2 : 2 ≤ t)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (htL : t < (Nat.digits b k).length) :
    k / b ^ t < k / bPart b k := by
  obtain ⟨hB2, hBlt, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hb0 : 0 < b := by omega
  have h1 : bPart b k < b ^ t := by
    calc bPart b k < b := hBlt
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ t := Nat.pow_le_pow_right hb0 (by omega)
  have hle : b ^ t ≤ k := f3_b_pow_le_k b k t hb hk htL
  have hBdvd : bPart b k ∣ k := (bPart_spec b k hb hk).1
  exact f3_div_lt_div_dvd k (bPart b k) (b ^ t) (by omega) hBdvd h1 hle

lemma f3_cK0_lt_k (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hL : 2 ≤ (Nat.digits b k).length) :
    k / b + k / bPart b k < k := by
  obtain ⟨hB2, hBlt, hBle, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hb0 : 0 < b := by omega
  have hBpos : 0 < bPart b k := by omega
  have hbgt := f3_b_lt_k b k hb hk hbk hL
  have hK0lt : k / bPart b k < k := Nat.div_lt_self hk (by omega)
  have hclt : k / b < k / bPart b k := f3_c_lt_K0 b k hb hk hbk hgcd hB hL
  have h1 : (k / b) * bPart b k < k := by
    calc (k / b) * bPart b k < (k / b) * b :=
          Nat.mul_lt_mul_of_pos_left hBlt (Nat.div_pos (le_of_lt hbgt) hb0)
      _ ≤ k := Nat.div_mul_le_self k b
  have h2 : (k / bPart b k) * bPart b k = k := by rw [mul_comm]; exact hmul
  by_cases hB2case : bPart b k = 2
  · have hB2' : bPart b k = 2 := hB2case
    have hmul2 : 2 * (k / 2) = k := by
      have h := hmul
      rw [hB2'] at h
      omega
    have hclt2 : k / b ≤ k / 2 := by
      have hdvd2 : (2:ℕ) ∣ k := by
        have h := (bPart_spec b k hb hk).1
        rw [hB2'] at h
        exact h
      have hpos : 0 < k / b := Nat.div_pos (by omega) hb0
      by_contra hcon
      push_neg at hcon
      have h3 : (k / b) * 2 ≥ (k / 2 + 1) * 2 := Nat.mul_le_mul_right 2 hcon
      have h4 : (k / b) * 2 ≤ (k / b) * b := Nat.mul_le_mul_left _ (by omega)
      have h5 : (k / b) * b ≤ k := Nat.div_mul_le_self k b
      have h6 : (k / 2 + 1) * 2 = k + 2 := by omega
      omega
    by_cases hbeq : k / b = k / 2
    · exfalso
      have hb2 : b = 2 := by
        by_contra hc2
        have hbgt2 : 2 < b := by omega
        have hBdvd2 : (2:ℕ) ∣ k := by
          have h := (bPart_spec b k hb hk).1
          rw [hB2'] at h
          exact h
        have hlt : k / b < k / 2 := f3_div_lt_div_dvd k 2 b (by norm_num) hBdvd2 hbgt2 (by omega)
        omega
      apply hbk
      rw [hb2]
      have hBdvd2 : (2:ℕ) ∣ k := by
        have h := (bPart_spec b k hb hk).1
        rw [hB2'] at h
        exact h
      exact hBdvd2
    · have hlt3 : k / b < k / 2 := by omega
      have hK02 : k / bPart b k = k / 2 := by rw [hB2']
      omega
  · have hgoal : (k / b + k / bPart b k) * bPart b k < k * bPart b k := by
      have he : (k / b + k / bPart b k) * bPart b k =
          (k / b) * bPart b k + (k / bPart b k) * bPart b k := by ring
      have h5 : k + k ≤ k * bPart b k := by
        calc k + k = k * 2 := by ring
          _ ≤ k * bPart b k := Nat.mul_le_mul_left k (by omega)
      omega
    by_contra hc
    push_neg at hc
    have hge : k * bPart b k ≤ (k / b + k / bPart b k) * bPart b k := Nat.mul_le_mul_right _ hc
    omega


/-- chi 与 padz 的模桥：`(chi u + (ℓ - len u)) ≡ ℓ + padz u - 1 [MOD M]` 的 ℕ 形转述由调用方用 Int 完成；
此处只给出前导零支的 chi 差分（ℕ）：`chi (u + A*b^s) % M = (chi u + (count0 A - len A) + (s - len u) - s + len u ...)` 不直接用。
改为给出 padz 与 chi 的恒等（ℤ）：padz u = count0 u + 1 - len u，且 chi u = count0 u % M。 -/
lemma f3_padz_chi (b M u : ℕ) :
    (padz b u : ℤ) = ((Nat.digits b u).count 0 : ℤ) + 1 - ((Nat.digits b u).length : ℤ) := rfl

/-- 在见证后缀上，候选 N 的成员性（N = y*m0 + res2 型拆分走 inT_gm_pos / 直达）。
本条处理一般候选的 ℓ 层比较所需的商拆分：`N = res2 + c*m0`、`res2 < m0` 时
`(N*b^ℓ+e) = (res2*b^ℓ+e) + (c*b^ℓ)*m0`，故余数同 res2 侧、商 = c*b^ℓ + u2。 -/
lemma f3_split (b m0 res2 c ℓ e : ℕ) (hm0 : 0 < m0) :
    ((res2 + c * m0) * b ^ ℓ + e) % m0 = (res2 * b ^ ℓ + e) % m0 ∧
    ((res2 + c * m0) * b ^ ℓ + e) / m0 = c * b ^ ℓ + (res2 * b ^ ℓ + e) / m0 := by
  have h1 : (res2 + c * m0) * b ^ ℓ + e = (res2 * b ^ ℓ + e) + (c * b ^ ℓ) * m0 := by ring
  rw [h1, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hm0]
  exact ⟨rfl, by rw [Nat.add_comm]⟩

set_option maxHeartbeats 1600000 in
/-- 一位数 padz：`1 ≤ w < b → padz b w = 0`。 -/
lemma f3_padz_one_digit (b w : ℕ) (hb : 2 ≤ b) (h1 : 1 ≤ w) (h2 : w < b) :
    padz b w = 0 := by
  unfold padz
  rw [Nat.digits_of_lt b w (by omega) h2]
  simp [show w ≠ 0 by omega]

/-- 命题 5.1（`rp` 在 `m0 = k*b^h` 下有档 `s`，L1064–1082）：
`|C_T(rp)| ≥ 2` 且 `C_T(rp) = C_T(rp + m0*b) ↔ s % M = M - 1`。
难度 L。路线：取 `t + s ≡ 0`、`y = b^t`、`N₁ = rp + y*m0` 长层恒等；
短层由 `nc_chain_no_short_block` 同空；类比较经 `qT_eq_iff`（M7a L98）
与 `clsZ_eq_of_qT_eq`／`qT_eq_of_clsZ_eq`（M6b L43/L59）对齐 `M6`。
GenM `bp_two_le_card_clsZ_tier_genm`／`bp_qT_eq_iff_tier_genm` 是同型 r30 件，
但彼处档位走互素桥（`bp_tier_eq`）；NcA 走 Layers 引理 2.3。 -/
lemma nc_tier_cls (b M k h rprev d0 rp s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hrp_eq : rp = b * rprev + d0) (hd0 : d0 < b) (hrp : 0 < rp ∧ rp < k * b ^ h)
    (htier : (rp + 1) * b ^ s ≤ k * b ^ h ∧ k * b ^ h ≤ rp * b ^ (s + 1)) :
    2 ≤ Nat.card (clsZ b M 0 (k * b ^ h) rprev rp) ∧
      (qT b 0 M 0 (k * b ^ h) rprev rp = qT b 0 M 0 (k * b ^ h) rprev (rp + (k * b ^ h) * b * 1) ↔
        s % M = M - 1) := by
  have hrprev : rprev < k * b ^ h := by
    by_contra hc
    push_neg at hc
    have hcall : k * b ^ h ≤ b * rprev + d0 := by
      calc k * b ^ h ≤ rprev := hc
        _ ≤ b * rprev := Nat.le_mul_of_pos_left rprev (by omega)
        _ ≤ b * rprev + d0 := Nat.le_add_right _ _
    omega
  exact ⟨f3_two_le_card_tier_aux b M k h rprev d0 rp s hb hM hk hrprev hd0 hrp_eq hrp.1 hrp.2 htier.1 htier.2,
    f3_qT_eq_iff_tier_aux b M k h rprev d0 rp s hb hM hk hrprev hd0 hrp_eq hrp.1 hrp.2 htier.1 htier.2⟩

set_option maxHeartbeats 1600000 in
/-- 命题 5.3a（`t ≥ 2` 前缀单点，L1114–1164）：
`rp = p_t`（`2 ≤ t < L`）时链式前驱下 `C_T(rp)` 单点，即
`¬ 2 ≤ card (clsZ ... rp)`。难度 L。
路线：长层两带（相对层 `d_rel ∈ {t0-1, t0}`，`t0 ≥ 2`，引理 3.5 一般 `h` 版）
差 `1` 不可兼；异 `α' ≥ 1` 同 `β` 候选含 `α' ≥ B` 补段（前导零支，
`nc_padz_shift` 的一般式 `δ = z(α'u1) - len(α'u1)` 两带相同）；
transient 伴随由原始 `dz` 两带差 `1` 排除；短层 `u = 0` 由命题 5.4 排除。 -/
lemma nc_prefix_ge2_single (b M k h rprev d0 rp t : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hrp_eq : rp = b * rprev + d0) (hd0 : d0 < b)
    (hrp : rp = k / b ^ t) (ht : 2 ≤ t ∧ t < (Nat.digits b k).length) :
    ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ h) rprev rp) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  obtain ⟨ht2, htL⟩ := ht
  have hpos : 1 ≤ rp := by
    rw [hrp]
    have h1 : b ^ t ≤ k := f3_b_pow_le_k b k t hb hk htL
    exact (Nat.one_le_div_iff (pow_pos hb0 t)).mpr h1
  obtain ⟨hlo, hcrit, hrpk⟩ := f3_prefix_facts b k t hb hk hbk (by omega) htL (by rw [← hrp]; exact hpos)
  have hlo' : rp * b ^ t < k := by rw [hrp]; exact hlo
  have hcrit' : k < (rp + 1) * b ^ t := by rw [hrp]; exact hcrit
  have hrpk' : rp < k := by rw [hrp]; exact hrpk
  have hhi' : k ≤ rp * b ^ (t + 1) := by
    have h1 : k < (rp + 1) * b ^ t := hcrit'
    have h2 : (rp + 1) * b ^ t ≤ rp * b ^ (t + 1) := by
      rw [pow_succ]
      have h3 : rp + 1 ≤ rp * b := by
        have h4 : rp * 2 ≤ rp * b := Nat.mul_le_mul_left rp hb
        omega
      calc (rp + 1) * b ^ t ≤ (rp * b) * b ^ t := Nat.mul_le_mul_right _ h3
        _ = rp * (b ^ t * b) := by ring
        _ = rp * b ^ (t + 1) := by rw [pow_succ]
    omega
  have hrp_lt_m0 : rp < k * b ^ h := by
    calc rp < k := hrpk'
      _ ≤ k * b ^ h := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  have hrprev_lt : rprev < k * b ^ h := by
    by_contra hc
    push_neg at hc
    have hcall : k * b ^ h ≤ b * rprev + d0 := by
      calc k * b ^ h ≤ rprev := hc
        _ ≤ b * rprev := Nat.le_mul_of_pos_left rprev (by omega)
        _ ≤ b * rprev + d0 := Nat.le_add_right _ _
    omega
  -- 大 ℓ
  obtain ⟨ℓ, hℓge, hℓbig⟩ : ∃ ℓ, h + t + 1 ≤ ℓ ∧
      3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t < b ^ ℓ := by
    refine ⟨h + t + 1 + (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t) + 1, by omega, ?_⟩
    calc 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t <
          2 ^ (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t) := Nat.lt_two_pow_self
      _ ≤ b ^ (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t) :=
          Nat.pow_le_pow_left hb _
      _ ≤ b ^ (h + t + 1 + (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t + 9 * (k * b ^ h) * b ^ t) + 1) :=
          Nat.pow_le_pow_right hb0 (by omega)
  obtain ⟨⟨e1, he1, hmod1, hchi1, hlen1⟩, ⟨e2, he2, hmod2, hchi2, hlen2⟩⟩ :=
    exists_band_witness hb hM hk hpos hrpk' hrprev_lt hlo' hhi' hcrit' hℓge hℓbig
  have hmem1 : inT b 0 M 0 (k * b ^ h) rprev (rp * b ^ ℓ + e1) := ⟨hmod1, hchi1⟩
  have hmem2 : inT b 0 M 0 (k * b ^ h) rprev (rp * b ^ ℓ + e2) := ⟨hmod2, hchi2⟩
  -- rp < K0
  have hrpK0 : rp < k / bPart b k := by
    have h := f3_pt_lt_K0 b k t hb hk ht2 hbk hgcd hB htL
    rw [hrp]
    exact h
  -- 主分离：N ≠ rp ⟹ qT 不同
  have hmain : ∀ N : ℕ, N ≠ rp → qT b 0 M 0 (k * b ^ h) rprev N ≠ qT b 0 M 0 (k * b ^ h) rprev rp := by
    intro N hNrp hq
    have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp hq
    obtain ⟨resN, hresNlt, hpiN⟩ : ∃ res : ℕ, res < k * b ^ h ∧
        (piZ b M (k * b ^ h) N = (res, true, 0) ∨ ∃ x, x < M ∧ piZ b M (k * b ^ h) N = (res, false, x)) := by
      rcases bp_piZ_cases b M (k * b ^ h) N hm0 (by omega) with ⟨res, x, h1, h2, h3⟩ | ⟨res, h1, h3⟩
      · exact ⟨res, h1, Or.inr ⟨x, h2, h3⟩⟩
      · exact ⟨res, h1, Or.inl h3⟩
    have hNmod : N % (k * b ^ h) = resN := by
      unfold piZ at hpiN
      rcases hpiN with h | ⟨x, -, h⟩
      · exact congrArg Prod.fst h
      · exact congrArg Prod.fst h
    -- N 的商余拆分：N = y*m0 + resN
    have hNdecomp : N = N / (k * b ^ h) * (k * b ^ h) + resN := by
      have h := Nat.div_add_mod N (k * b ^ h)
      rw [mul_comm] at h
      omega
    -- 候选在见证 e1,e2 接受（tau 侧真）
    have hacc1 : inT b 0 M 0 (k * b ^ h) rprev (N * b ^ ℓ + e1) := (hall ℓ e1 he1).mpr hmem1
    have hacc2 : inT b 0 M 0 (k * b ^ h) rprev (N * b ^ ℓ + e2) := (hall ℓ e2 he2).mpr hmem2
    -- 余数：两见证同命中给 resN 侧余数 = rprev
    have hmodN1 : (resN * b ^ ℓ + e1) % (k * b ^ h) = rprev := by
      have h1 : (N * b ^ ℓ + e1) % (k * b ^ h) = rprev := hacc1.1
      have h2 : N * b ^ ℓ + e1 = (resN * b ^ ℓ + e1) + ((N / (k * b ^ h)) * b ^ ℓ) * (k * b ^ h) := by
        conv_lhs => rw [hNdecomp]
        ring
      rw [h2, Nat.add_mul_mod_self_right] at h1
      exact h1
    have hmodN2 : (resN * b ^ ℓ + e2) % (k * b ^ h) = rprev := by
      have h1 : (N * b ^ ℓ + e2) % (k * b ^ h) = rprev := hacc2.1
      have h2 : N * b ^ ℓ + e2 = (resN * b ^ ℓ + e2) + ((N / (k * b ^ h)) * b ^ ℓ) * (k * b ^ h) := by
        conv_lhs => rw [hNdecomp]
        ring
      rw [h2, Nat.add_mul_mod_self_right] at h1
      exact h1
    -- 步骤1: resN ≡ rp [MOD K0]（模 K0 分离）
    have hbeta : resN % (k / bPart b k) = rp % (k / bPart b k) := by
      obtain ⟨hBdvd, hcopK0, -⟩ := bPart_spec b k hb hk
      obtain ⟨hB2, hBlt, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
      set B := bPart b k with hBdef
      set K0 := k / B with hK0def
      have hK0dvd_k : K0 ∣ k := ⟨B, by rw [mul_comm]; exact hmul.symm⟩
      have hK0dvd_m0 : K0 ∣ k * b ^ h := Dvd.dvd.mul_right hK0dvd_k _
      have hmeq : rp * b ^ ℓ + e1 ≡ resN * b ^ ℓ + e1 [MOD k * b ^ h] := by
        show (rp * b ^ ℓ + e1) % (k * b ^ h) = (resN * b ^ ℓ + e1) % (k * b ^ h)
        rw [hmod1, hmodN1]
      have hmul_eq : rp * b ^ ℓ ≡ resN * b ^ ℓ [MOD k * b ^ h] :=
        Nat.ModEq.add_right_cancel' e1 hmeq
      have hmodK0 : rp * b ^ ℓ ≡ resN * b ^ ℓ [MOD K0] := hmul_eq.of_dvd hK0dvd_m0
      have hcop : Nat.Coprime K0 b := hcopK0
      have hmeq2 : rp ≡ resN [MOD K0] :=
        Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow_right ℓ hcop) hmodK0
      exact hmeq2.symm
    have hrpmod : rp % (k / bPart b k) = rp := Nat.mod_eq_of_lt hrpK0
    -- resN = rp + mu*K0
    obtain ⟨mu, hmu_eq⟩ : ∃ mu : ℕ, resN = rp + mu * (k / bPart b k) := by
      have hge : rp ≤ resN := by
        by_contra hc
        push_neg at hc
        have h1 : resN % (k / bPart b k) = resN := Nat.mod_eq_of_lt (by omega)
        omega
      have hdvd : (k / bPart b k) ∣ resN - rp := by
        rw [Nat.dvd_iff_mod_eq_zero]
        exact Nat.sub_mod_eq_zero_of_mod_eq hbeta
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hcomm : q * (k / bPart b k) = (k / bPart b k) * q := by ring
      omega
    -- 商记号
    set m0 : ℕ := k * b ^ h with hm0def
    set yN : ℕ := N / m0 with hyNdef
    have hNdecomp2 : N = yN * m0 + resN := hNdecomp
    by_cases hmu0 : mu = 0
    · -- resN = rp
      have hreseq : resN = rp := by rw [hmu_eq, hmu0]; simp
      rcases hpiN with htr | ⟨xN, hxNlt, hmainN⟩
      · -- transient 且 resN=rp：N = rp（small）
        have hsmall : N < m0 := by
          unfold piZ at htr
          have h2 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) htr
          simp only [decide_eq_true_eq] at h2
          exact h2
        have : N = resN := by
          have := hNmod
          rw [Nat.mod_eq_of_lt hsmall] at this
          exact this
        exact hNrp (by rw [this, hreseq])
      · -- 主类同 res：两带差 1
        have hypos : 0 < yN := by
          unfold piZ at hmainN
          have h2 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) hmainN
          simp only [decide_eq_false_iff_not] at h2
          by_contra hc
          push_neg at hc
          have hy0 : yN = 0 := by exact Nat.eq_zero_of_le_zero hc
          have hNeq : N = resN := by rw [hNdecomp2, hy0]; simp
          have hlt : N < m0 := by rw [hNeq]; exact hresNlt
          exact h2 hlt
        have hxN : xN = chi b 0 M yN := by
          unfold piZ at hmainN
          have h3 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.2) hmainN
          simp only [] at h3
          exact h3.symm
        -- N 写成 yN*m0+rp 后用 inT_gm_pos
        have hNform : N = yN * m0 + rp := by rw [hNdecomp2, hreseq]
        have hc1 : (chi b 0 M yN + chi b 0 M ((rp * b ^ ℓ + e1) / m0) +
            (ℓ - (Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length)) % M = 0 := by
          have hmem := hacc1
          rw [hNform] at hmem
          have := (inT_gm_pos hb hm0 hrp_lt_m0 hypos he1).mp hmem
          exact this.2
        have hc2 : (chi b 0 M yN + chi b 0 M ((rp * b ^ ℓ + e2) / m0) +
            (ℓ - (Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length)) % M = 0 := by
          have hmem := hacc2
          rw [hNform] at hmem
          have := (inT_gm_pos hb hm0 hrp_lt_m0 hypos he2).mp hmem
          exact this.2
        rw [hchi1, hlen1] at hc1
        rw [hchi2, hlen2] at hc2
        have hd1 : ℓ - (ℓ - h - t) = h + t := by omega
        have hd2 : ℓ - (ℓ - h - t + 1) = h + t - 1 := by omega
        rw [hd1] at hc1
        rw [hd2] at hc2
        simp only [Nat.add_zero] at hc1 hc2
        -- (x + (h+t))%M=0 与 (x+(h+t-1))%M=0 不可兼（差 1）
        have hS1 : 1 ≤ chi b 0 M yN + (h + t) := by omega
        have hchain : chi b 0 M yN + (h + t - 1) = (chi b 0 M yN + (h + t)) - 1 := by omega
        rw [hchain] at hc2
        have hcontra : ((chi b 0 M yN + (h + t)) - 1) % M = M - 1 := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hc1
          have hq1 : 1 ≤ q := by
            by_contra hc1'
            push_neg at hc1'
            have hz : q = 0 := by omega
            rw [hz] at hq
            simp at hq
            omega
          have h2 : chi b 0 M yN + (h + t) - 1 = M * (q - 1) + (M - 1) := by
            have he : chi b 0 M yN + (h + t) = M * (q - 1) + M := by
              calc chi b 0 M yN + (h + t) = M * q := hq
                _ = M * (q - 1) + M := by rw [← Nat.mul_succ]; congr 1; omega
            omega
          rw [h2, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          simp
        rw [hcontra] at hc2
        omega
    · -- mu ≥ 1, resN = rp + mu*K0, 位移 D
      have hmu1 : 1 ≤ mu := by omega
      have hdis1 := nc_displacement b k h ℓ mu rp e1 hb hk hbk hgcd hB (by omega)
      have hdis2 := nc_displacement b k h ℓ mu rp e2 hb hk hbk hgcd hB (by omega)
      -- 商拆分：u2i = ui + D
      have hquot1 : (resN * b ^ ℓ + e1) / m0 =
          (rp * b ^ ℓ + e1) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) := by
        have h1 : resN * b ^ ℓ + e1 = (rp * b ^ ℓ + e1) +
            (mu * (b / bPart b k) * b ^ (ℓ - h - 1)) * m0 := by
          have e : resN * b ^ ℓ + e1 = (rp + mu * (k / bPart b k)) * b ^ ℓ + e1 := by rw [hmu_eq]
          rw [e]
          exact hdis1
        rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.add_comm]
      have hquot2 : (resN * b ^ ℓ + e2) / m0 =
          (rp * b ^ ℓ + e2) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) := by
        have h1 : resN * b ^ ℓ + e2 = (rp * b ^ ℓ + e2) +
            (mu * (b / bPart b k) * b ^ (ℓ - h - 1)) * m0 := by
          have e : resN * b ^ ℓ + e2 = (rp + mu * (k / bPart b k)) * b ^ ℓ + e2 := by rw [hmu_eq]
          rw [e]
          exact hdis2
        rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.add_comm]
      -- 前导零支条件：u_i < b^(ℓ-h-1)
      have hs1 : (Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length ≤ ℓ - h - 1 := by
        rw [hlen1]; omega
      have hs2 : (Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length ≤ ℓ - h - 1 := by
        rw [hlen2]; omega
      have hu1lt : (rp * b ^ ℓ + e1) / m0 < b ^ (ℓ - h - 1) := by
        have h1 : (rp * b ^ ℓ + e1) / m0 < b ^ ((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length) :=
          lt_pow_len hb _
        have h2 : b ^ ((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length) ≤ b ^ (ℓ - h - 1) :=
          Nat.pow_le_pow_right hb0 hs1
        omega
      have hu2lt : (rp * b ^ ℓ + e2) / m0 < b ^ (ℓ - h - 1) := by
        have h1 : (rp * b ^ ℓ + e2) / m0 < b ^ ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length) :=
          lt_pow_len hb _
        have h2 : b ^ ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length) ≤ b ^ (ℓ - h - 1) :=
          Nat.pow_le_pow_right hb0 hs2
        omega
      have hApos : 0 < mu * (b / bPart b k) := by
        have hu1 : 1 ≤ b / bPart b k := by
          obtain ⟨hB2, hBlt, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
          exact Nat.div_pos (by omega) (by omega)
        exact Nat.mul_pos (by omega) hu1
      -- padz 差分（ℤ）
      have hpadz1 : padz b ((resN * b ^ ℓ + e1) / m0) - padz b ((rp * b ^ ℓ + e1) / m0) =
          ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) -
            ((Nat.digits b (mu * (b / bPart b k))).length : ℤ) := by
        rw [hquot1]
        have hsh := nc_padz_shift b ((rp * b ^ ℓ + e1) / m0) (ℓ - h - 1) (mu * (b / bPart b k)) hb hu1lt hApos
        have he : (rp * b ^ ℓ + e1) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) =
            (rp * b ^ ℓ + e1) / m0 + (mu * (b / bPart b k)) * b ^ (ℓ - h - 1) := by ring
        rw [he]
        exact hsh
      have hpadz2 : padz b ((resN * b ^ ℓ + e2) / m0) - padz b ((rp * b ^ ℓ + e2) / m0) =
          ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) -
            ((Nat.digits b (mu * (b / bPart b k))).length : ℤ) := by
        rw [hquot2]
        have hsh := nc_padz_shift b ((rp * b ^ ℓ + e2) / m0) (ℓ - h - 1) (mu * (b / bPart b k)) hb hu2lt hApos
        have he : (rp * b ^ ℓ + e2) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) =
            (rp * b ^ ℓ + e2) / m0 + (mu * (b / bPart b k)) * b ^ (ℓ - h - 1) := by ring
        rw [he]
        exact hsh
      -- 计数恒等：count0(u2) + (ℓ - len(u2)) 的 ℤ 值 = (ℓ-1) + padz(u2)
      have hcnt_id : ∀ w : ℕ, (padz b w : ℤ) + ((ℓ : ℤ) - 1) =
          ((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) := by
        intro w
        unfold padz
        ring
      -- len(u2) 的下界用于 Nat 减法转 ℤ（u2 的位数 ≤ ℓ）
      have hlen2le : ∀ e : ℕ, e < b ^ ℓ →
          (Nat.digits b ((resN * b ^ ℓ + e) / m0)).length ≤ ℓ := by
        intro e he
        have hlt : (resN * b ^ ℓ + e) / m0 < b ^ ℓ := by
          rw [Nat.div_lt_iff_lt_mul hm0]
          calc resN * b ^ ℓ + e < resN * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
            _ = (resN + 1) * b ^ ℓ := by ring
            _ ≤ m0 * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
            _ = b ^ ℓ * m0 := by ring
        exact (Nat.digits_length_le_iff (show 1 < b by omega) _).mpr hlt
      rcases hpiN with htr | ⟨xN, hxNlt, hmainN⟩
      · -- transient 候选 resN：chi(u2i)=0 两带，dz 差 1
        have htr1 : chi b 0 M ((resN * b ^ ℓ + e1) / m0) = 0 := by
          have hmem := hacc1
          have hsmall : N < m0 := by
            unfold piZ at htr
            have h2 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) htr
            simp only [decide_eq_true_eq] at h2
            exact h2
          have hNeq : N = resN := by
            have hh := hNmod
            rw [Nat.mod_eq_of_lt hsmall] at hh
            exact hh
          rw [hNeq] at hmem
          exact hmem.2
        have htr2 : chi b 0 M ((resN * b ^ ℓ + e2) / m0) = 0 := by
          have hmem := hacc2
          have hsmall : N < m0 := by
            unfold piZ at htr
            have h2 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) htr
            simp only [decide_eq_true_eq] at h2
            exact h2
          have hNeq : N = resN := by
            have hh := hNmod
            rw [Nat.mod_eq_of_lt hsmall] at hh
            exact hh
          rw [hNeq] at hmem
          exact hmem.2
        -- count0 差：dz_i = count0(A) + (s - len(ui))，s=ℓ-h-1
        have hdz : ∀ (e : ℕ) (he : e < b ^ ℓ) (hsv : (rp * b ^ ℓ + e) / m0 < b ^ (ℓ - h - 1)),
            ((Nat.digits b ((resN * b ^ ℓ + e) / m0)).count 0 : ℤ) =
              ((Nat.digits b ((rp * b ^ ℓ + e) / m0)).count 0 : ℤ) +
              ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
              (((ℓ - h - 1 : ℕ) : ℤ) - ((Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℤ)) := by
          intro e he hsv
          have hquot : (resN * b ^ ℓ + e) / m0 =
              (rp * b ^ ℓ + e) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) := by
            have hdis := nc_displacement b k h ℓ mu rp e hb hk hbk hgcd hB (by omega)
            have h1 : resN * b ^ ℓ + e = (rp * b ^ ℓ + e) +
                (mu * (b / bPart b k) * b ^ (ℓ - h - 1)) * m0 := by
              have ee : resN * b ^ ℓ + e = (rp + mu * (k / bPart b k)) * b ^ ℓ + e := by rw [hmu_eq]
              rw [ee]
              exact hdis
            rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.add_comm]
          have hlenA : (Nat.digits b ((resN * b ^ ℓ + e) / m0)).length =
              (Nat.digits b (mu * (b / bPart b k))).length + (ℓ - h - 1) := by
            rw [hquot]
            have he2 : (rp * b ^ ℓ + e) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) =
                (mu * (b / bPart b k)) * b ^ (ℓ - h - 1) + (rp * b ^ ℓ + e) / m0 := by ring
            rw [he2]
            exact len_block_eq b (mu * (b / bPart b k)) ((rp * b ^ ℓ + e) / m0) (ℓ - h - 1) hb hApos hsv
          have hpad := nc_padz_shift b ((rp * b ^ ℓ + e) / m0) (ℓ - h - 1) (mu * (b / bPart b k)) hb hsv hApos
          have hpadz1 : padz b ((resN * b ^ ℓ + e) / m0) =
              padz b ((rp * b ^ ℓ + e) / m0) +
              ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) -
              ((Nat.digits b (mu * (b / bPart b k))).length : ℤ) := by
            have hh := hpad
            rw [hquot]
            have he3 : (rp * b ^ ℓ + e) / m0 + mu * (b / bPart b k) * b ^ (ℓ - h - 1) =
                (rp * b ^ ℓ + e) / m0 + (mu * (b / bPart b k)) * b ^ (ℓ - h - 1) := by ring
            rw [he3]
            omega
          unfold padz at hpadz1
          rw [hlenA] at hpadz1
          push_cast at hpadz1 ⊢
          omega
        have hdz1 := hdz e1 he1 hu1lt
        have hdz2 := hdz e2 he2 hu2lt
        rw [hlen1] at hdz1
        rw [hlen2] at hdz2
        -- chi 条件：count0 % M = 0
        have hc1 : (((Nat.digits b ((resN * b ^ ℓ + e1) / m0)).count 0 : ℤ)) % (M : ℤ) = 0 := by
          have hh : (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).count 0 % M = 0 := htr1
          have h8 : (((Nat.digits b ((resN * b ^ ℓ + e1) / m0)).count 0 : ℤ)) % (M : ℤ) =
              (((Nat.digits b ((resN * b ^ ℓ + e1) / m0)).count 0 % M : ℕ) : ℤ) := by
            rw [← Int.natCast_mod]
          rw [h8, hh]
          simp
        have hc2 : (((Nat.digits b ((resN * b ^ ℓ + e2) / m0)).count 0 : ℤ)) % (M : ℤ) = 0 := by
          have hh : (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).count 0 % M = 0 := htr2
          have h8 : (((Nat.digits b ((resN * b ^ ℓ + e2) / m0)).count 0 : ℤ)) % (M : ℤ) =
              (((Nat.digits b ((resN * b ^ ℓ + e2) / m0)).count 0 % M : ℕ) : ℤ) := by
            rw [← Int.natCast_mod]
          rw [h8, hh]
          simp
        have ht1 : (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ)) % (M : ℤ) = 0 := by
          have hh : (Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 % M = 0 := hchi1
          have h8 : (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ)) % (M : ℤ) =
              (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 % M : ℕ) : ℤ) := by
            rw [← Int.natCast_mod]
          rw [h8, hh]
          simp
        rw [hdz1] at hc1
        rw [hdz2] at hc2
        -- dz1 - dz2 = 1（两带 len 差 1），模 M 不可同 0
        have hcast1 : (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t : ℕ) : ℤ)) = ((t - 1 : ℕ) : ℤ) := by
          have h3 : ℓ - h - t ≤ ℓ - h - 1 := by omega
          have h4 : (ℓ - h - 1) - (ℓ - h - t) = t - 1 := by omega
          have h5 : (((ℓ - h - 1 - (ℓ - h - t) : ℕ)) : ℤ) = ((t - 1 : ℕ) : ℤ) := by rw [h4]
          rw [Nat.cast_sub h3] at h5
          omega
        have hcast2 : (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t + 1 : ℕ) : ℤ)) = ((t - 2 : ℕ) : ℤ) := by
          have h3 : ℓ - h - t + 1 ≤ ℓ - h - 1 := by omega
          have h4 : (ℓ - h - 1) - (ℓ - h - t + 1) = t - 2 := by omega
          have h5 : (((ℓ - h - 1 - (ℓ - h - t + 1) : ℕ)) : ℤ) = ((t - 2 : ℕ) : ℤ) := by rw [h4]
          rw [Nat.cast_sub h3] at h5
          omega
        -- hc1: (C1 + CA + (s - len1)) % M = 0, hc2: (C2 + CA + (s - len2)) % M = 0, ht1: C1%M=0; 缺 C2%M=0
        have ht2 : (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ)) % (M : ℤ) = 0 := by
          have hh : (Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 % M = 0 := hchi2
          have h8 : (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ)) % (M : ℤ) =
              (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 % M : ℕ) : ℤ) := by
            rw [← Int.natCast_mod]
          rw [h8, hh]
          simp
        -- 整数差：hc1 表达式 - hc2 表达式 = (C1-C2) + 1
        have hdiff : (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t : ℕ) : ℤ))) -
          (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t + 1 : ℕ) : ℤ))) =
          (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) -
            ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ)) + 1 := by
          omega
        -- 三个 count0 整除 M，故差+1 模 M = 1 ≠ 0，与 hc1,hc2 同 0 矛盾
        have hdvd1 : (M : ℤ) ∣ ((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) -
            ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) := by
          have h1 : (M : ℤ) ∣ ((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) :=
            Int.dvd_of_emod_eq_zero ht1
          have h2 : (M : ℤ) ∣ ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) :=
            Int.dvd_of_emod_eq_zero ht2
          exact Int.dvd_sub h1 h2
        have hmoddiff : ((((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) -
            ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ)) + 1) % (M : ℤ) = 1 % (M : ℤ) := by
          have h3 : ∃ z : ℤ, ((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) -
              ((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) = (M : ℤ) * z := hdvd1
          obtain ⟨z, hz⟩ := h3
          rw [hz]
          have hcomm : (M : ℤ) * z + 1 = 1 + (M : ℤ) * z := by ring
          rw [hcomm, Int.add_mul_emod_self_left]
        have hM1 : (1 : ℤ) % (M : ℤ) = 1 := by
          have h2 : (0 : ℤ) ≤ 1 := by norm_num
          have h3 : (1 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 1 < M)
          exact Int.emod_eq_of_lt h2 h3
        have hne10 : (1 : ℤ) % (M : ℤ) ≠ 0 := by rw [hM1]; omega
        have hA1 : (((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t : ℕ) : ℤ))) % (M : ℤ) = 0 := hc1
        have hA2 : (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t + 1 : ℕ) : ℤ))) % (M : ℤ) = 0 := hc2
        have hsubmod : ((((Nat.digits b ((rp * b ^ ℓ + e1) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t : ℕ) : ℤ))) -
          (((Nat.digits b ((rp * b ^ ℓ + e2) / m0)).count 0 : ℤ) +
            ((Nat.digits b (mu * (b / bPart b k))).count 0 : ℤ) +
            (((ℓ - h - 1 : ℕ) : ℤ) - ((ℓ - h - t + 1 : ℕ) : ℤ)))) % (M : ℤ) = 0 := by
          rw [Int.sub_emod, hA1, hA2]
          simp
        rw [hdiff] at hsubmod
        rw [hmoddiff] at hsubmod
        exact hne10 hsubmod
      · -- 主类候选 resN：inT_gm_pos 两带，padz 整数恒等
        have hypos : 0 < yN := by
          unfold piZ at hmainN
          have h2 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.1) hmainN
          simp only [decide_eq_false_iff_not] at h2
          by_contra hc
          push_neg at hc
          have hy0 : yN = 0 := Nat.eq_zero_of_le_zero hc
          have hNeq : N = resN := by rw [hNdecomp2, hy0]; simp
          have hlt : N < m0 := by rw [hNeq]; exact hresNlt
          exact h2 hlt
        have hxN : xN = chi b 0 M yN := by
          unfold piZ at hmainN
          have h3 := congrArg (fun τ : ℕ × Bool × ℕ => τ.2.2) hmainN
          exact h3.symm
        have hNform : N = yN * m0 + resN := hNdecomp2
        have hc1 : (chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e1) / m0) +
            (ℓ - (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length)) % M = 0 := by
          have hmem := hacc1
          rw [hNform] at hmem
          have hlt2 : resN < m0 := hresNlt
          have := (inT_gm_pos hb hm0 hlt2 hypos he1).mp hmem
          exact this.2
        have hc2 : (chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e2) / m0) +
            (ℓ - (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length)) % M = 0 := by
          have hmem := hacc2
          rw [hNform] at hmem
          have hlt2 : resN < m0 := hresNlt
          have := (inT_gm_pos hb hm0 hlt2 hypos he2).mp hmem
          exact this.2
        -- 转 ℤ：chi(w) + (ℓ - len w) ≡ padz(w) + (ℓ-1) [mod M]，且 len w ≤ ℓ 使 Nat 减法已无截断
        have hcast : ∀ (w : ℕ) (hw : (Nat.digits b w).length ≤ ℓ),
            ((chi b 0 M w + (ℓ - (Nat.digits b w).length) : ℕ) : ℤ) % (M : ℤ) =
              (padz b w + ((ℓ : ℤ) - 1)) % (M : ℤ) := by
          intro w hw
          have h1 : ((chi b 0 M w + (ℓ - (Nat.digits b w).length) : ℕ) : ℤ) =
              ((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) +
                (-(((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ))) := by
            have hchi : (chi b 0 M w : ℤ) = ((Nat.digits b w).count 0 % M : ℕ) := by
              rw [chi_def]
            have hsub : (((ℓ - (Nat.digits b w).length : ℕ)) : ℤ) =
                (ℓ : ℤ) - ((Nat.digits b w).length : ℤ) := by
              exact (Nat.cast_sub hw)
            rw [Nat.cast_add, hsub, hchi]
            ring
          have h2 : (((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)) % (M : ℤ) = 0 := by
            have hchi : (chi b 0 M w : ℤ) = ((Nat.digits b w).count 0 % M : ℕ) := by
              rw [chi_def]
            have h3 : (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) =
                (((Nat.digits b w).count 0 % M : ℕ) : ℤ) := by rw [← Int.natCast_mod]
            have h4 : ((chi b 0 M w : ℤ)) % (M : ℤ) = (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) := by
              rw [hchi, Int.natCast_mod, Int.emod_emod]
            rw [Int.sub_emod, h3, h4]
            simp
          -- 目标：((count + (ℓ-len)) - (count-chi)) % M = (padz + (ℓ-1)) % M
          have h3 : (padz b w + ((ℓ : ℤ) - 1)) =
              ((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) := by
            unfold padz
            ring
          rw [h1]
          have hdiff : ((((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) +
              (-(((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)))) =
              (padz b w + ((ℓ : ℤ) - 1)) - (((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)) := by
            rw [← h3]
            ring
          rw [hdiff, Int.sub_emod, h2]
          simp
        -- ℤ 条件（两带）
        have hlen2_1 : (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length ≤ ℓ := hlen2le e1 he1
        have hlen2_2 : (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length ≤ ℓ := hlen2le e2 he2
        have hlen1le : (Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length ≤ ℓ := by
          rw [hlen1]; omega
        have hlen2le2 : (Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length ≤ ℓ := by
          rw [hlen2]; omega
        have hz1 : ((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e1) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = 0 := by
          have h1 := hcast ((resN * b ^ ℓ + e1) / m0) hlen2_1
          have h2 : ((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e1) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length) : ℕ) : ℤ) % (M : ℤ) = 0 := by
            have h8 : (((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e1) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length)) % M : ℕ) : ℤ) = 0 := by
              rw [hc1]; simp
            rwa [Int.natCast_mod] at h8
          have h3 : ((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e1) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length) : ℕ) : ℤ) =
              (chi b 0 M yN : ℤ) + ((chi b 0 M ((resN * b ^ ℓ + e1) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e1) / m0)).length) : ℕ) : ℤ) := by
            push_cast
            ring
          rw [h3, Int.add_emod, h1] at h2
          rw [Int.add_emod]
          exact h2
        have hz2 : ((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e2) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = 0 := by
          have h1 := hcast ((resN * b ^ ℓ + e2) / m0) hlen2_2
          have h2 : ((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e2) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length) : ℕ) : ℤ) % (M : ℤ) = 0 := by
            have h8 : (((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e2) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length)) % M : ℕ) : ℤ) = 0 := by
              rw [hc2]; simp
            rwa [Int.natCast_mod] at h8
          have h3 : ((chi b 0 M yN + chi b 0 M ((resN * b ^ ℓ + e2) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length) : ℕ) : ℤ) =
              (chi b 0 M yN : ℤ) + ((chi b 0 M ((resN * b ^ ℓ + e2) / m0) +
              (ℓ - (Nat.digits b ((resN * b ^ ℓ + e2) / m0)).length) : ℕ) : ℤ) := by
            push_cast
            ring
          rw [h3, Int.add_emod, h1] at h2
          rw [Int.add_emod]
          exact h2
        -- tau 侧 P(ui) 模：chi(ui)=0，故 P(ui) ≡ ℓ - len(ui)
        have ht1z : (padz b ((rp * b ^ ℓ + e1) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ) =
            ((ℓ - (ℓ - h - t) : ℕ) : ℤ) % (M : ℤ) := by
          have h1 := hcast ((rp * b ^ ℓ + e1) / m0) hlen1le
          rw [hchi1, hlen1] at h1
          simpa using h1.symm
        have ht2z : (padz b ((rp * b ^ ℓ + e2) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ) =
            ((ℓ - (ℓ - h - t + 1) : ℕ) : ℤ) % (M : ℤ) := by
          have h1 := hcast ((rp * b ^ ℓ + e2) / m0) hlen2le2
          rw [hchi2, hlen2] at h1
          simpa using h1.symm
        have hd1 : ℓ - (ℓ - h - t) = h + t := by omega
        have hd2 : ℓ - (ℓ - h - t + 1) = h + t - 1 := by omega
        rw [hd1] at ht1z
        rw [hd2] at ht2z
        -- padz2i = padzi + δ；hz_i 给 chi yN + padzi + δ + (ℓ-1) ≡ 0
        -- 两带相减：(ℓ-1) 与 chi yN 消去，得 padz 差带间 ≡ (h+t) - (h+t-1) = 1，但 δ 两带相同
        have hδ : padz b ((resN * b ^ ℓ + e1) / m0) - padz b ((rp * b ^ ℓ + e1) / m0) =
            padz b ((resN * b ^ ℓ + e2) / m0) - padz b ((rp * b ^ ℓ + e2) / m0) := by
          rw [hpadz1, hpadz2]
        -- 整数恒等：(chi yN + P2_1) - (chi yN + P2_2) = (P1 - P2) + (δ-δ) = (h+t)-(h+t-1)=1 的模形式
        have hdiff_int : ((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e1) / m0) + ((ℓ : ℤ) - 1))) -
            ((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e2) / m0) + ((ℓ : ℤ) - 1))) =
            (padz b ((rp * b ^ ℓ + e1) / m0) + ((ℓ : ℤ) - 1)) -
            (padz b ((rp * b ^ ℓ + e2) / m0) + ((ℓ : ℤ) - 1)) := by omega
        have hmodsub : (((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e1) / m0) + ((ℓ : ℤ) - 1))) -
            ((chi b 0 M yN : ℤ) + (padz b ((resN * b ^ ℓ + e2) / m0) + ((ℓ : ℤ) - 1)))) % (M : ℤ) = 0 := by
          rw [Int.sub_emod, hz1, hz2]
          simp
        rw [hdiff_int, Int.sub_emod, ht1z, ht2z] at hmodsub
        have hvals := hmodsub
        have hcast_ht : (((h + t - 1 : ℕ) : ℤ)) = ((h + t : ℕ) : ℤ) - 1 := by
          have h3 : h + t - 1 + 1 = h + t := by omega
          have h4 : ((h + t - 1 : ℕ) : ℤ) + 1 = ((h + t : ℕ) : ℤ) := by exact_mod_cast h3
          omega
        rw [hcast_ht] at hvals
        have hdiffmod : (((h + t : ℕ) : ℤ) % (M : ℤ) - (((h + t : ℕ) : ℤ) - 1) % (M : ℤ)) % (M : ℤ) = 1 % (M : ℤ) := by
          have h1 : (((h + t : ℕ) : ℤ) - (((h + t : ℕ) : ℤ) - 1)) % (M : ℤ) =
              (((h + t : ℕ) : ℤ) % (M : ℤ) - (((h + t : ℕ) : ℤ) - 1) % (M : ℤ)) % (M : ℤ) := Int.sub_emod _ _ _
          have h3 : ((h + t : ℕ) : ℤ) - (((h + t : ℕ) : ℤ) - 1) = 1 := by ring
          rw [h3] at h1
          exact h1.symm
        have hM1 : (1 : ℤ) % (M : ℤ) = 1 := by
          have h2 : (0 : ℤ) ≤ 1 := by norm_num
          have h3 : (1 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 1 < M)
          exact Int.emod_eq_of_lt h2 h3
        rw [hM1] at hdiffmod
        omega
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hm0 (by omega)]
  rintro ⟨τ1, τ2, ⟨N1, rfl, hq1⟩, ⟨N2, rfl, hq2⟩, hne⟩
  have hN1 : N1 = rp := by
    by_contra hc
    exact hmain N1 hc hq1
  have hN2 : N2 = rp := by
    by_contra hc
    exact hmain N2 hc hq2
  exact hne (by rw [hN1, hN2])

set_option maxHeartbeats 1600000 in
/-- 命题 5.3b（`t = 1` 前缀 `c` 非单点且类不同，L1166–1234，一般 `h`）：
`rp = c = ⌊k/b⌋ > 0`、`L ≥ 2` 时 `|C_T(rp)| ≥ 2` 且
`C_T(rp) ≠ C_T(rp + m0*b)`，故 `δ = 2`。难度 L。
路线：伴随 `res2 = c + K0`（`h ≥ 1` 时 `res2 < k ≤ m0`；`h = 0` 且
`res2 ≥ k` 时底块命题 3.6(c) 结算，见 Base2）；
伙伴 `x' ≡ -h`，两带绝对差均为 `h`（引理 3.5(2) 的 `t0 = 1` 无档支）；
`ℓ = h+1` 层 `u ∈ {0,1}` 两支直接验算（不引用 5.4）；
类不同由两带 `d ∈ {h, h+1}` 至多一带满足 `d + 1 ≡ 0`。 -/
lemma nc_prefix_one_cls (b M k h rprev d0 rp : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hrp_eq : rp = b * rprev + d0) (hd0 : d0 < b)
    (hrp : rp = k / b) (hL : 2 ≤ (Nat.digits b k).length)
    (hrprev_eq : rprev = rp / b) :
    2 ≤ Nat.card (clsZ b M 0 (k * b ^ h) rprev rp) ∧
      qT b 0 M 0 (k * b ^ h) rprev rp ≠
        qT b 0 M 0 (k * b ^ h) rprev (rp + (k * b ^ h) * b * 1) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  set m0 : ℕ := k * b ^ h with hm0def
  set B : ℕ := bPart b k with hBdef
  set K0 : ℕ := k / B with hK0def
  set u1 : ℕ := b / B with hu1def
  obtain ⟨hB2, hBlt, hBle, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hbB : B * u1 = b := Nat.mul_div_cancel' hB
  have hbgt : b < k := f3_b_lt_k b k hb hk hbk hL
  have hcpos : 1 ≤ rp := by
    rw [hrp]
    exact Nat.div_pos (by omega) hb0
  have hclt : rp < K0 := by
    have h := f3_c_lt_K0 b k hb hk hbk hgcd hB hL
    rw [hrp]
    exact h
  have hres2lt : rp + K0 < k := by
    have h := f3_cK0_lt_k b k hb hk hbk hgcd hB hL
    rw [hrp]
    exact h
  have hres2lt_m0 : rp + K0 < m0 := by
    calc rp + K0 < k := hres2lt
      _ ≤ m0 := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  obtain ⟨hlo, hcrit, hrpk⟩ := f3_prefix_facts b k 1 hb hk hbk (by omega) (by omega) (by rw [pow_one]; rw [← hrp]; exact hcpos)
  have hlo' : rp * b < k := by
    have h1 : (k / b ^ 1) * b ^ 1 < k := hlo
    rw [pow_one] at h1
    rw [← hrp] at h1
    exact h1
  have hcrit' : k < (rp + 1) * b := by
    have h1 : k < (k / b ^ 1 + 1) * b ^ 1 := hcrit
    rw [pow_one] at h1
    rw [← hrp] at h1
    exact h1
  have hrprev_lt : rprev < m0 := by
    have h1 : rprev = rp / b := hrprev_eq
    have h2 : rp / b < rp := Nat.div_lt_self (by omega) (by omega)
    calc rprev = rp / b := h1
      _ < rp := h2
      _ < k := by rw [hrp, ← pow_one b]; exact hrpk
      _ ≤ m0 := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  -- 伙伴指数 tchoice：(tchoice + h) % M = 0，x' = tchoice % M = (-h) 的代表
  obtain ⟨tchoice, htchoice⟩ := exists_add_mod_eq M h 0 (by omega)
  -- htchoice : (h + tchoice) % M = 0
  have hx' : (tchoice % M + h) % M = 0 := by
    have h1 : tchoice % M + h ≡ h + tchoice [MOD M] := by
      have h2 : (tchoice % M + h) % M = (h + tchoice) % M := by
        have e1 : (tchoice % M + h) % M = (h + tchoice % M) % M := by rw [Nat.add_comm]
        have e2 : (h + tchoice) % M = (h + tchoice % M) % M := by rw [Nat.add_mod_mod]
        rw [e1, e2]
      exact h2
    rw [h1]
    exact htchoice
  -- 伙伴 N2 = b^tchoice * m0 + (rp+K0)
  set N2 : ℕ := b ^ tchoice * m0 + (rp + K0) with hN2def
  have hN2pos : 0 < b ^ tchoice := pow_pos hb0 tchoice
  have hpiN2 : piZ b M m0 N2 = (rp + K0, false, tchoice % M) := by
    unfold piZ
    have hmod : N2 % m0 = rp + K0 := by
      rw [hN2def, show b ^ tchoice * m0 + (rp + K0) = (rp + K0) + (b ^ tchoice) * m0 by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hres2lt_m0]
    have hdiv : N2 / m0 = b ^ tchoice := by
      rw [hN2def, show b ^ tchoice * m0 + (rp + K0) = (rp + K0) + (b ^ tchoice) * m0 by ring,
        Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hres2lt_m0, Nat.zero_add]
    have hge : ¬ N2 < m0 := by
      have h1 : m0 ≤ b ^ tchoice * m0 := Nat.le_mul_of_pos_left m0 hN2pos
      omega
    rw [hmod, hdiv, chi_pow_digit b M tchoice hb,
      show decide (N2 < m0) = false from by simp [hge]]
  -- 伙伴全等：∀ ℓ e, inT rp ↔ inT N2
  have hpartner : qT b 0 M 0 m0 rprev rp = qT b 0 M 0 m0 rprev N2 := by
    rw [qT_eq_iff _ _ _ _ _ _ _ _ hb]
    intro ℓ e he
    by_cases hshort : ℓ ≤ h
    · -- 短层：两侧均无命中（u=0 且 res>rprev）
      have hno_tau : ¬ inT b 0 M 0 m0 rprev (rp * b ^ ℓ + e) := by
        rintro ⟨hmodhit, -⟩
        have hbound : (rp + 1) * b ^ ℓ ≤ m0 := by
          have h1 : rp + 1 ≤ k := by
            calc rp + 1 ≤ rp + K0 := by omega
              _ ≤ k := by omega
          have h2 : (rp + 1) * b ^ ℓ ≤ k * b ^ h := by
            calc (rp + 1) * b ^ ℓ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ h1
              _ ≤ k * b ^ h := Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb0 hshort)
          exact h2
        have hlt : rp * b ^ ℓ + e < m0 := by
          calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
            _ = (rp + 1) * b ^ ℓ := by ring
            _ ≤ m0 := hbound
        rw [Nat.mod_eq_of_lt hlt] at hmodhit
        have hrprev_c : rprev < rp := by
          rw [hrprev_eq]
          exact Nat.div_lt_self hcpos (by omega)
        have hge : rp ≤ rp * b ^ ℓ + e := by
          calc rp = rp * 1 := (Nat.mul_one rp).symm
            _ ≤ rp * b ^ ℓ := Nat.mul_le_mul_left rp (one_le_pow' hb ℓ)
            _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
        omega
      have hno_partner : ¬ inT b 0 M 0 m0 rprev (N2 * b ^ ℓ + e) := by
        rintro ⟨hmodhit, -⟩
        have hbound : (rp + K0 + 1) * b ^ ℓ ≤ m0 := by
          have h1 : rp + K0 + 1 ≤ k := by omega
          calc (rp + K0 + 1) * b ^ ℓ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ h1
            _ ≤ k * b ^ h := Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb0 hshort)
            _ = m0 := rfl
        have hresid : (N2 * b ^ ℓ + e) % m0 = ((rp + K0) * b ^ ℓ + e) % m0 := by
          have h1 : N2 * b ^ ℓ + e = ((rp + K0) * b ^ ℓ + e) + (b ^ tchoice * b ^ ℓ) * m0 := by
            rw [hN2def]; ring
          rw [h1, Nat.add_mul_mod_self_right]
        rw [hresid] at hmodhit
        have hlt : (rp + K0) * b ^ ℓ + e < m0 := by
          calc (rp + K0) * b ^ ℓ + e < (rp + K0) * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
            _ = (rp + K0 + 1) * b ^ ℓ := by ring
            _ ≤ m0 := hbound
        rw [Nat.mod_eq_of_lt hlt] at hmodhit
        have hrprev_c : rprev < rp + K0 := by
          have h1 : rprev < rp := by
            rw [hrprev_eq]
            exact Nat.div_lt_self hcpos (by omega)
          omega
        have hge : rp + K0 ≤ (rp + K0) * b ^ ℓ + e := by
          calc rp + K0 = (rp + K0) * 1 := (Nat.mul_one _).symm
            _ ≤ (rp + K0) * b ^ ℓ := Nat.mul_le_mul_left _ (one_le_pow' hb ℓ)
            _ ≤ (rp + K0) * b ^ ℓ + e := Nat.le_add_right _ _
        omega
      exact ⟨fun hh => absurd hh hno_tau, fun hh => absurd hh hno_partner⟩
    · -- ℓ ≥ h+1：余数同命中（位移整除 m0）
      have hℓ1 : h + 1 ≤ ℓ := by omega
      have hdis := nc_displacement b k h ℓ 1 rp e hb hk hbk hgcd hB hℓ1
      -- (rp+K0)*b^ℓ+e = (rp*b^ℓ+e) + (u1*b^(ℓ-h-1))*m0
      have hquot : ((rp + K0) * b ^ ℓ + e) / m0 =
          (rp * b ^ ℓ + e) / m0 + u1 * b ^ (ℓ - h - 1) := by
        have h1 : (rp + K0) * b ^ ℓ + e = (rp * b ^ ℓ + e) + (u1 * b ^ (ℓ - h - 1)) * m0 := by
          have hh := hdis
          have hK0v : (k / bPart b k) = K0 := rfl
          rw [hK0v] at hh
          simpa [hm0def, mul_one, one_mul] using hh
        rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.add_comm]
      have hmodhit : ((rp + K0) * b ^ ℓ + e) % m0 = (rp * b ^ ℓ + e) % m0 := by
        have h1 : (rp + K0) * b ^ ℓ + e = (rp * b ^ ℓ + e) + (u1 * b ^ (ℓ - h - 1)) * m0 := by
          have hh := hdis
          have hK0v : (k / bPart b k) = K0 := rfl
          rw [hK0v] at hh
          simpa [hm0def, mul_one, one_mul] using hh
        rw [h1, Nat.add_mul_mod_self_right]
      by_cases hℓeq : ℓ = h + 1
      · -- ℓ = h+1：u ∈ {0,1}，u2 = u+u1，padz_{h+1}(u2)=h
        have hℓ' : ℓ - h - 1 = 0 := by omega
        rw [hℓ'] at hquot
        simp only [pow_zero, Nat.mul_one] at hquot
        -- u ≤ 1
        have hu_le : (rp * b ^ ℓ + e) / m0 ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hm0]
          have hbound : (rp + 1) * b ^ ℓ ≤ 2 * m0 := by
            have h1 : (rp + 1) * b ≤ 2 * k := by
              calc (rp + 1) * b = rp * b + b := by ring
                _ ≤ k + b := by omega
                _ ≤ 2 * k := by omega
            have h2 : b ^ ℓ = b * b ^ h := by
              rw [hℓeq, pow_succ]
              ring
            calc (rp + 1) * b ^ ℓ = ((rp + 1) * b) * b ^ h := by rw [h2]; ring
              _ ≤ (2 * k) * b ^ h := Nat.mul_le_mul_right _ h1
              _ = 2 * m0 := by ring
          have hlt : rp * b ^ ℓ + e < 2 * m0 := by
            calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
              _ = (rp + 1) * b ^ ℓ := by ring
              _ ≤ 2 * m0 := hbound
          omega
        -- 成员性：两侧余数同（hmodhit），商条件：
        constructor
        · rintro ⟨hmodhit_tau, hchi_tau⟩
          have hresidN2 : (N2 * b ^ ℓ + e) % m0 = ((rp + K0) * b ^ ℓ + e) % m0 := by
            have h1 : N2 * b ^ ℓ + e = ((rp + K0) * b ^ ℓ + e) + (b ^ tchoice * b ^ ℓ) * m0 := by
              rw [hN2def]; ring
            rw [h1, Nat.add_mul_mod_self_right]
          refine ⟨?_, ?_⟩
          · rw [hresidN2, hmodhit]; exact hmodhit_tau
          · -- N2 侧：inT_gm_pos（y=b^tchoice）
            have hmem : inT b 0 M 0 m0 rprev (N2 * b ^ ℓ + e) := by
              have hh : N2 = b ^ tchoice * m0 + (rp + K0) := rfl
              rw [hh]
              rw [inT_gm_pos hb hm0 hres2lt_m0 hN2pos he]
              refine ⟨?_, ?_⟩
              · rw [hmodhit]; exact hmodhit_tau
              · -- chi 条件：(chi(b^tc) + chi(u2) + (ℓ-len u2))%M=0
                have hu2eq : ((rp + K0) * b ^ ℓ + e) / m0 = (rp * b ^ ℓ + e) / m0 + u1 := hquot
                have hu01 : (rp * b ^ ℓ + e) / m0 = 0 ∨ (rp * b ^ ℓ + e) / m0 = 1 :=
                  Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le
                rcases hu01 with hu0 | hu1v
                · rw [hu0] at hu2eq
                  simp only [Nat.zero_add] at hu2eq
                  rw [hu2eq, hℓeq]
                  have hpad : padz b u1 = 0 := by
                    apply f3_padz_one_digit b u1 hb
                    · obtain ⟨hB2, hBlt, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
                      have hbB2 : B * (b / B) = b := Nat.mul_div_cancel' hB
                      have hu1pos : 0 < b / B := Nat.div_pos (by omega) (by omega)
                      omega
                    · have hbB2 : B * u1 = b := hbB
                      have hu1pos : 0 < u1 := by
                        have hh : 0 < b / B := Nat.div_pos (by omega) (by omega)
                        exact hh
                      have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
                      rw [mul_comm u1 B, hbB] at h3
                      omega
                  -- chi 条件：chi(b^tc)=tc%M，chi(u1)=0（padz=0 且 len=1，count0=0），len(u1)=1，ℓ=h+1
                  have hchi_u1 : chi b 0 M u1 = 0 := by
                    have h1 : padz b u1 = 0 := hpad
                    unfold padz at h1
                    have hlen1 : (Nat.digits b u1).length = 1 := by
                      have hlt : u1 < b := by
                        have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
                        have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
                        rw [mul_comm u1 B, hbB] at h3
                        omega
                      have hge : 1 ≤ u1 := by
                        have hh : 0 < b / B := Nat.div_pos (by omega) (by omega)
                        exact hh
                      exact len_eq_of_bounds b u1 1 hb (by norm_num) (by simpa using hge) (by rwa [pow_one])
                    rw [hlen1] at h1
                    have hc0 : ((Nat.digits b u1).count 0 : ℤ) = 0 := by omega
                    have hc0nat : (Nat.digits b u1).count 0 = 0 := by exact_mod_cast hc0
                    rw [chi_def, hc0nat]
                    simp
                  have hlen_u1 : (Nat.digits b u1).length = 1 := by
                    have hlt : u1 < b := by
                      have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
                      have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
                      rw [mul_comm u1 B, hbB] at h3
                      omega
                    have hge : 1 ≤ u1 := Nat.div_pos (by omega) (by omega)
                    exact len_eq_of_bounds b u1 1 hb (by norm_num) (by simpa using hge) (by rwa [pow_one])
                  rw [chi_pow_digit b M tchoice hb, hchi_u1, hlen_u1]
                  have hgoal : (tchoice % M + (h + 1 - 1)) % M = 0 := by
                    have h1 : h + 1 - 1 = h := by omega
                    rw [h1]
                    exact hx'
                  exact hgoal
                · -- u=1：u2 = 1+u1，padz_{h+1}(u2)=h 两支
                  rw [hu1v] at hu2eq
                  have hu2form : (rp * b ^ ℓ + e) / m0 + u1 = 1 + u1 := by rw [hu1v]
                  rw [hu2eq]
                  have hu1lt : u1 < b := by
                    have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
                    have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
                    rw [mul_comm u1 B, hbB] at h3
                    omega
                  have hcase : 1 + u1 < b ∨ 1 + u1 = b := by
                    have hle : 1 + u1 ≤ b := by
                      have h2 : u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
                      rw [mul_comm u1 B, hbB] at h2
                      omega
                    omega
                  have hpadz_u2 : (chi b 0 M (1 + u1) + (ℓ - (Nat.digits b (1 + u1)).length)) % M = h % M := by
                    rcases hcase with hlt | heq
                    · have hlen1 : (Nat.digits b (1 + u1)).length = 1 := by
                        have hge : b ^ (1 - 1) ≤ 1 + u1 := by simp
                        have hlt2 : 1 + u1 < b ^ 1 := by rwa [pow_one]
                        exact len_eq_of_bounds b (1 + u1) 1 hb (by norm_num) hge hlt2
                      have hchi1 : chi b 0 M (1 + u1) = 0 := by
                        have hne : (1 + u1) ≠ 0 := by simp
                        rw [chi_def, Nat.digits_of_lt b (1 + u1) hne hlt]
                        simp [hne]
                      rw [hlen1, hchi1, hℓeq]
                      simp
                    · exfalso
                      have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
                      have hBeq : B * u1 = b := hbB
                      have hBge : 2 ≤ B := hB2
                      have h2 : u1 = b - 1 := by omega
                      have h3 : B * (b - 1) = b := by rw [← h2]; exact hBeq
                      have h4 : 2 * (b - 1) ≤ B * (b - 1) := Nat.mul_le_mul_right _ hBge
                      have hb2 : b ≤ 2 := by
                        have h5 : 1 ≤ b - 1 := by omega
                        nlinarith [h3, h4, hb]
                      have hb_eq2 : b = 2 := by omega
                      have hB_eq2 : B = 2 := by omega
                      apply hbk
                      rw [hb_eq2]
                      have hdvd : B ∣ k := (bPart_spec b k hb hk).1
                      rw [hB_eq2] at hdvd
                      exact hdvd
                  have hchi_u2 := hpadz_u2
                  rw [chi_pow_digit b M tchoice hb]
                  -- goal: (tc%M + (chi(1+u1) + (ℓ-len(1+u1))))%M=0；chi+... ≡ h
                  have hgoal2 : (tchoice % M + (chi b 0 M (1 + u1) + (ℓ - (Nat.digits b (1 + u1)).length))) % M =
                      (tchoice % M + h) % M := by
                    have h1 : (chi b 0 M (1 + u1) + (ℓ - (Nat.digits b (1 + u1)).length)) % M = h % M := hchi_u2
                    rw [← Nat.add_mod_mod, h1, Nat.add_mod_mod]
                  have heassoc : (tchoice % M + chi b 0 M (1 + u1) + (ℓ - (Nat.digits b (1 + u1)).length)) =
                      (tchoice % M + (chi b 0 M (1 + u1) + (ℓ - (Nat.digits b (1 + u1)).length))) := by ring
                  rw [heassoc, hgoal2]
                  exact hx'
            exact hmem.2
        · -- 反向：N2 接受 ⟹ tau 接受（ℓ=h+1，u∈{0,1} 两支同 u=0/u=1 计算，chi(u)=0）
          rintro ⟨hmodhit2, hchi2cond⟩
          refine ⟨?_, ?_⟩
          · have hresidN2 : (N2 * b ^ ℓ + e) % m0 = ((rp + K0) * b ^ ℓ + e) % m0 := by
              have h1 : N2 * b ^ ℓ + e = ((rp + K0) * b ^ ℓ + e) + (b ^ tchoice * b ^ ℓ) * m0 := by
                rw [hN2def]; ring
              rw [h1, Nat.add_mul_mod_self_right]
            rw [hresidN2, hmodhit] at hmodhit2; exact hmodhit2
          · have hu01 : (rp * b ^ ℓ + e) / m0 = 0 ∨ (rp * b ^ ℓ + e) / m0 = 1 :=
              Nat.le_one_iff_eq_zero_or_eq_one.mp hu_le
            rcases hu01 with hu0 | hu1v
            · rw [hu0]; simp [chi_zero]
            · rw [hu1v]
              exact chi_one b M hb
      · -- ℓ ≥ h+2：两带（t0=1），下带前导零 δ=-1、上带最高位 δ=0，x'≡-h 相消
        have hℓ2 : h + 2 ≤ ℓ := by omega
        have hband := len_u_band (b := b) (k := k) (h := h) (rp := rp) (t0 := 1) (ℓ := ℓ) (e := e)
          hb hk hcpos (by rw [hrp]; rwa [pow_one] at hrpk) (by simpa using hlo') (by
            have h1 : k ≤ rp * b ^ 2 := by
              have h2 : rp + 1 ≤ rp * b := by
                have h3 : rp * 2 ≤ rp * b := Nat.mul_le_mul_left rp hb
                omega
              have h4 : (rp + 1) * b ≤ rp * b ^ 2 := by
                calc (rp + 1) * b ≤ (rp * b) * b := Nat.mul_le_mul_right b h2
                  _ = rp * b ^ 2 := by rw [pow_two]; ring
              omega
            simpa using h1) (by simpa using hcrit') he (by omega)
        -- hcast 复用（本层）：chi(w)+(ℓ-len w) ≡ padz(w)+(ℓ-1)... 用 ℤ 恒等直接展开
        have hcast : ∀ (w : ℕ) (hw : (Nat.digits b w).length ≤ ℓ),
            ((chi b 0 M w + (ℓ - (Nat.digits b w).length) : ℕ) : ℤ) % (M : ℤ) =
              (padz b w + ((ℓ : ℤ) - 1)) % (M : ℤ) := by
          intro w hw
          have h1 : ((chi b 0 M w + (ℓ - (Nat.digits b w).length) : ℕ) : ℤ) =
              ((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) +
                (-(((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ))) := by
            have hchi : (chi b 0 M w : ℤ) = ((Nat.digits b w).count 0 % M : ℕ) := by
              rw [chi_def]
            have hsub : (((ℓ - (Nat.digits b w).length : ℕ)) : ℤ) =
                (ℓ : ℤ) - ((Nat.digits b w).length : ℤ) := Nat.cast_sub hw
            rw [Nat.cast_add, hsub, hchi]
            ring
          have h2 : (((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)) % (M : ℤ) = 0 := by
            have hchi : (chi b 0 M w : ℤ) = ((Nat.digits b w).count 0 % M : ℕ) := by
              rw [chi_def]
            have h3 : (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) =
                (((Nat.digits b w).count 0 % M : ℕ) : ℤ) := by rw [← Int.natCast_mod]
            have h4 : ((chi b 0 M w : ℤ)) % (M : ℤ) = (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) := by
              rw [hchi, Int.natCast_mod, Int.emod_emod]
            rw [Int.sub_emod, h3, h4]
            simp
          have h3 : (padz b w + ((ℓ : ℤ) - 1)) =
              ((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) := by
            unfold padz
            ring
          rw [h1]
          have hdiff : ((((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) +
              (-(((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)))) =
              (padz b w + ((ℓ : ℤ) - 1)) - (((Nat.digits b w).count 0 : ℤ) - (chi b 0 M w : ℤ)) := by
            rw [← h3]
            ring
          rw [hdiff, Int.sub_emod, h2]
          simp
        -- len(u) ≤ ℓ 与 len(u2) ≤ ℓ（u2 的界由 hquot 与 u<2b^(ℓ-h-1)+... 直接由商< b^ℓ）
        have hlen_le : (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length ≤ ℓ := by
          have hrp_lt : rp < m0 := by
            calc rp < k := by rw [hrp]; rwa [pow_one] at hrpk
              _ ≤ m0 := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
          have hlt : (rp * b ^ ℓ + e) / m0 < b ^ ℓ := by
            rw [Nat.div_lt_iff_lt_mul hm0]
            calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
              _ = (rp + 1) * b ^ ℓ := by ring
              _ ≤ m0 * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
              _ = b ^ ℓ * m0 := by ring
          exact (Nat.digits_length_le_iff (by omega) _).mpr hlt
        have hlen2_le : (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length ≤ ℓ := by
          have hlt2 : ((rp + K0) * b ^ ℓ + e) / m0 < b ^ ℓ := by
            rw [Nat.div_lt_iff_lt_mul hm0]
            calc (rp + K0) * b ^ ℓ + e < (rp + K0) * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
              _ = (rp + K0 + 1) * b ^ ℓ := by ring
              _ ≤ m0 * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
              _ = b ^ ℓ * m0 := by ring
          exact (Nat.digits_length_le_iff (by omega) _).mpr hlt2
        -- u2 = u + u1*b^(ℓ-h-1)（hquot），记 s = ℓ-h-1
        set s : ℕ := ℓ - h - 1 with hsdef
        have hs_eq : ℓ - h - 1 = s := rfl
        have hu2eq : ((rp + K0) * b ^ ℓ + e) / m0 = (rp * b ^ ℓ + e) / m0 + u1 * b ^ s := hquot
        -- padz 差分（ℤ）：分两带
        -- 带值：ℓ-len(u) ∈ {h+1, h}
        have hband' : (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = ℓ - h - 1 ∨
            (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = ℓ - h - 1 + 1 := hband
        -- ℓ - len(u)：两带分别为 h+1（下带）与 h（上带）
        have hd_band : ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = h + 1 ∨
            ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = h := by
          rcases hband' with hh | hh
          · left; rw [hh]; omega
          · right; rw [hh]; omega
        -- padz 差分按带
        have hpadz_case : (padz b (((rp + K0) * b ^ ℓ + e) / m0) - padz b ((rp * b ^ ℓ + e) / m0) = -1 ∧
            ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = h + 1) ∨
          (padz b (((rp + K0) * b ^ ℓ + e) / m0) - padz b ((rp * b ^ ℓ + e) / m0) = 0 ∧
            ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = h) := by
          have hu1_eq : (b / bPart b k) = u1 := rfl
          have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
          have hu1lt : u1 < b := by
            have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
            rw [mul_comm u1 B, hbB] at h3
            omega
          rcases hband' with hh | hh
          · -- 下带：len = ℓ-h-1 = s，u < b^s，前导零支
            left
            refine ⟨?_, by rw [hh]; omega⟩
            have hult : (rp * b ^ ℓ + e) / m0 < b ^ s := by
              have h1 : (rp * b ^ ℓ + e) / m0 < b ^ ((Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) :=
                lt_pow_len hb _
              rw [hh] at h1
              exact h1
            rw [hu2eq]
            have hsh := nc_padz_shift b ((rp * b ^ ℓ + e) / m0) s u1 hb hult hu1pos
            have he : (rp * b ^ ℓ + e) / m0 + u1 * b ^ s =
                (rp * b ^ ℓ + e) / m0 + u1 * b ^ s := rfl
            rw [hsh]
            have hlen_u1 : (Nat.digits b u1).length = 1 :=
              len_eq_of_bounds b u1 1 hb (by norm_num) (by simp; omega) (by rwa [pow_one])
            have hc_u1 : (Nat.digits b u1).count 0 = 0 := by
              rw [Nat.digits_of_lt b u1 (by omega : u1 ≠ 0) hu1lt]
              simp [show u1 ≠ 0 by omega]
            rw [hlen_u1, hc_u1]
            simp
          · -- 上带：len = ℓ-h = s+1，最高位数字 = 1（u < 2*b^s）
            right
            refine ⟨?_, by rw [hh]; omega⟩
            have hu_ge : b ^ s ≤ (rp * b ^ ℓ + e) / m0 := by
              have h2 : (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length = s + 1 := by omega
              have hupos : 0 < (rp * b ^ ℓ + e) / m0 := by
                by_contra hc0
                push_neg at hc0
                have hz : (rp * b ^ ℓ + e) / m0 = 0 := Nat.eq_zero_of_le_zero hc0
                rw [hz] at h2
                simp at h2
              have h3 : b ^ ((Nat.digits b ((rp * b ^ ℓ + e) / m0)).length - 1) ≤ (rp * b ^ ℓ + e) / m0 :=
                pow_len_pred_le hb hupos
              rw [h2] at h3
              have h4 : s + 1 - 1 = s := by omega
              rwa [h4] at h3
            have hu_lt2 : (rp * b ^ ℓ + e) / m0 < 2 * b ^ s := by
              rw [Nat.div_lt_iff_lt_mul hm0]
              have hbound : (rp + 1) * b ^ ℓ ≤ 2 * b ^ s * m0 := by
                have h1 : (rp + 1) * b ≤ 2 * k := by
                  calc (rp + 1) * b = rp * b + b := by ring
                    _ ≤ k + b := by omega
                    _ ≤ 2 * k := by omega
                have h2 : b ^ ℓ = b * b ^ s * b ^ h := by
                  have hs2 : s + h + 1 = ℓ := by omega
                  calc b ^ ℓ = b ^ (s + h + 1) := by rw [hs2]
                    _ = b * b ^ s * b ^ h := by rw [pow_add, pow_succ]; ring
                calc (rp + 1) * b ^ ℓ = ((rp + 1) * b) * b ^ s * b ^ h := by rw [h2]; ring
                  _ ≤ (2 * k) * b ^ s * b ^ h := by
                      apply Nat.mul_le_mul_right
                      exact Nat.mul_le_mul_right _ h1
                  _ = 2 * b ^ s * m0 := by ring
              calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
                _ = (rp + 1) * b ^ ℓ := by ring
                _ ≤ 2 * b ^ s * m0 := hbound
                _ = (2 * b ^ s) * m0 := by ring
            -- u = 1*b^s + w，w = u % b^s < b^s
            obtain ⟨w, -, -, hwmodeq⟩ : ∃ w : ℕ, b ^ s ≤ (rp * b ^ ℓ + e) / m0 ∧ (rp * b ^ ℓ + e) / m0 < 2 * b ^ s ∧ w = (rp * b ^ ℓ + e) / m0 % b ^ s := by
              exact ⟨(rp * b ^ ℓ + e) / m0 % b ^ s, hu_ge, hu_lt2, rfl⟩
            have huform : (rp * b ^ ℓ + e) / m0 = 1 * b ^ s + w := by
              have hdm := Nat.div_add_mod ((rp * b ^ ℓ + e) / m0) (b ^ s)
              have hq1 : (rp * b ^ ℓ + e) / m0 / b ^ s = 1 := by
                by_contra hc
                have hge2 : 2 ≤ (rp * b ^ ℓ + e) / m0 / b ^ s := by
                  have hpos : 0 < (rp * b ^ ℓ + e) / m0 / b ^ s :=
                    Nat.div_pos hu_ge (pow_pos hb0 s)
                  omega
                have hle : 2 * b ^ s ≤ ((rp * b ^ ℓ + e) / m0 / b ^ s) * b ^ s :=
                  Nat.mul_le_mul_right _ hge2
                have hle2 : ((rp * b ^ ℓ + e) / m0 / b ^ s) * b ^ s ≤ (rp * b ^ ℓ + e) / m0 :=
                  Nat.div_mul_le_self _ _
                omega
              rw [hq1] at hdm
              have hcomm : b ^ s * 1 + (rp * b ^ ℓ + e) / m0 % b ^ s =
                  1 * b ^ s + w := by rw [← hwmodeq]; ring
              omega
            -- u2 = (1+u1)*b^s + w，padz 两块差 0
            have hu1ltb : u1 < b := by
              have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
              have h3 : u1 * 1 < u1 * B := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hu1pos
              rw [mul_comm u1 B, hbB] at h3
              omega
            have h1u1lt : 1 + u1 < b ∨ 1 + u1 = b := by
              have hle : 1 + u1 ≤ b := by
                have h2 : u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
                rw [mul_comm u1 B, hbB] at h2
                omega
              omega
            have hu2form : ((rp + K0) * b ^ ℓ + e) / m0 = (1 + u1) * b ^ s + w := by
              rw [hu2eq, huform]
              ring
            have hwlt : w < b ^ s := by
              rw [hwmodeq]
              exact Nat.mod_lt _ (pow_pos hb0 s)
            have hpadz_u : padz b ((rp * b ^ ℓ + e) / m0) =
                padz b 1 + ((Nat.digits b w).count 0 : ℤ) - ((Nat.digits b w).length : ℤ) := by
              have h1 : (rp * b ^ ℓ + e) / m0 = 1 * b ^ s + w := huform
              rw [h1]
              exact nc_padz_block_aux b 1 w s hb (by norm_num) hwlt
            have hpadz_u2 : padz b (((rp + K0) * b ^ ℓ + e) / m0) =
                padz b (1 + u1) + ((Nat.digits b w).count 0 : ℤ) - ((Nat.digits b w).length : ℤ) := by
              rw [hu2form]
              exact nc_padz_block_aux b (1 + u1) w s hb (by omega) hwlt
            have hpadz1 : padz b 1 = 0 :=
              f3_padz_one_digit b 1 hb (by norm_num) (by omega)
            have hpadz1u1 : padz b (1 + u1) = 0 := by
              rcases h1u1lt with hlt | heq
              · exact f3_padz_one_digit b (1 + u1) hb (by omega) hlt
              · exfalso
                have hu1pos : 0 < u1 := Nat.div_pos (by omega) (by omega)
                have h2eq : u1 = b - 1 := by omega
                have h3 : B * (b - 1) = b := by rw [← h2eq]; exact hbB
                have h4 : 2 * (b - 1) ≤ B * (b - 1) := Nat.mul_le_mul_right _ hB2
                have hb2 : b ≤ 2 := by nlinarith [h3, h4, hb]
                have hb_eq2 : b = 2 := by omega
                have hB_eq2 : B = 2 := by omega
                apply hbk
                rw [hb_eq2]
                have hdvd : B ∣ k := (bPart_spec b k hb hk).1
                rwa [hB_eq2] at hdvd
            rw [hpadz_u2, hpadz_u, hpadz1u1, hpadz1]
            simp
        -- 成员性（ℓ≥h+2）：两侧同余数（hmodhit），商条件由两带 padz + x'≡-h
        have hmem_iff : inT b 0 M 0 m0 rprev (rp * b ^ ℓ + e) ↔
            inT b 0 M 0 m0 rprev (N2 * b ^ ℓ + e) := by
          have hN2form : N2 = b ^ tchoice * m0 + (rp + K0) := rfl
          have hresidN2 : (N2 * b ^ ℓ + e) % m0 = ((rp + K0) * b ^ ℓ + e) % m0 := by
            have h1 : N2 * b ^ ℓ + e = ((rp + K0) * b ^ ℓ + e) + (b ^ tchoice * b ^ ℓ) * m0 := by
              rw [hN2def]; ring
            rw [h1, Nat.add_mul_mod_self_right]
          constructor
          · rintro ⟨hmodhit_tau, hchi_tau⟩
            refine ⟨?_, ?_⟩
            · rw [hresidN2, hmodhit]; exact hmodhit_tau
            · have hmem : inT b 0 M 0 m0 rprev (N2 * b ^ ℓ + e) := by
                rw [hN2form, inT_gm_pos hb hm0 hres2lt_m0 hN2pos he]
                refine ⟨?_, ?_⟩
                · rw [hmodhit]; exact hmodhit_tau
                · -- ℤ 化：(tc%M + P(u2))%M=0，其中 P(w)=padz(w)+(ℓ-1)；tau: chi(u)=0 给 P(u)≡ℓ-len(u)
                  have hcast_u := hcast ((rp * b ^ ℓ + e) / m0) hlen_le
                  have hcast_u2 := hcast (((rp + K0) * b ^ ℓ + e) / m0) hlen2_le
                  have htauP : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ) =
                      ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) % (M : ℤ) := by
                    have h1 : chi b 0 M ((rp * b ^ ℓ + e) / m0) = 0 := hchi_tau
                    rw [h1] at hcast_u
                    simp only [Nat.zero_add] at hcast_u
                    exact hcast_u.symm
                  have hgoal_int : ((tchoice % M : ℤ) +
                      (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = 0 := by
                    have hx'_int : ((tchoice % M : ℤ) + (h : ℤ)) % (M : ℤ) = 0 := by
                      have h7 : (((tchoice % M + h) % M : ℕ) : ℤ) = 0 := by rw [hx']; simp
                      have h8 : (((tchoice % M + h : ℕ) : ℤ)) % (M : ℤ) = 0 := by
                        rwa [Int.natCast_mod] at h7
                      have h9 : ((tchoice % M : ℤ) + (h : ℤ)) = ((tchoice % M + h : ℕ) : ℤ) := by push_cast; ring
                      rwa [h9]
                    have hδeq : padz b (((rp + K0) * b ^ ℓ + e) / m0) =
                        padz b ((rp * b ^ ℓ + e) / m0) +
                        (padz b (((rp + K0) * b ^ ℓ + e) / m0) - padz b ((rp * b ^ ℓ + e) / m0)) := by ring
                    have hPmod : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) ≡
                        ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) [ZMOD (M : ℤ)] := htauP
                    rcases hpadz_case with ⟨hδ, hd⟩ | ⟨hδ, hd⟩
                    · have hG : ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) = (h : ℤ) + 1 := by
                        rw [hd]; push_cast; ring
                      have hsum : ((tchoice % M : ℤ) +
                          (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) ≡
                          ((tchoice % M : ℤ) + (h : ℤ)) [ZMOD (M : ℤ)] := by
                        have h1 : (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                            (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + (-1) := by
                          rw [hδeq, hδ]; ring
                        rw [h1]
                        have hPmod2 : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) ≡ ((h : ℤ) + 1) [ZMOD (M : ℤ)] := by
                          rwa [hG] at hPmod
                        have h2 := (Int.ModEq.add_left (tchoice % M : ℤ) hPmod2).add_right (-1)
                        have e1 : ((tchoice % M : ℤ) + ((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + (-1))) =
                            (((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) + (-1)) := by ring
                        have e2 : ((tchoice % M : ℤ) + (h : ℤ)) =
                            (((tchoice % M : ℤ) + ((h : ℤ) + 1)) + (-1)) := by ring
                        rw [e1, e2]
                        exact h2
                      have hXmod : ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = ((tchoice % M : ℤ) + (h : ℤ)) % (M : ℤ) := hsum
                      exact hXmod.trans hx'_int
                    · have hG : ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) = (h : ℤ) := by
                        rw [hd]
                      have hsum : ((tchoice % M : ℤ) +
                          (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) ≡
                          ((tchoice % M : ℤ) + (h : ℤ)) [ZMOD (M : ℤ)] := by
                        have h1 : (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                            (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + 0 := by
                          rw [hδeq, hδ]; ring
                        rw [h1]
                        have hPmod2 : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) ≡ (h : ℤ) [ZMOD (M : ℤ)] := by
                          rwa [hG] at hPmod
                        have h2 := (Int.ModEq.add_left (tchoice % M : ℤ) hPmod2).add_right 0
                        have e1 : ((tchoice % M : ℤ) + ((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + 0)) =
                            (((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) + 0) := by ring
                        have e2 : ((tchoice % M : ℤ) + (h : ℤ)) =
                            (((tchoice % M : ℤ) + (h : ℤ)) + 0) := by ring
                        rw [e1, e2]
                        exact h2
                      have hXmod : ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = ((tchoice % M : ℤ) + (h : ℤ)) % (M : ℤ) := hsum
                      exact hXmod.trans hx'_int
                  -- 回 Nat：chi(b^tc) + chi(u2) + (ℓ-len u2)，ℤ%M=0 ⟹ ℕ%M=0
                  rw [chi_pow_digit b M tchoice hb]
                  have hcast2 := hcast_u2
                  have hnat : ((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                      (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) % (M : ℤ) = 0 := by
                    have h3 : ((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                        (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) =
                        (tchoice % M : ℤ) + ((chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                        (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) := by
                      push_cast
                      ring
                    rw [h3, Int.add_emod, hcast2, ← Int.add_emod, hgoal_int]
                  have h8 : (((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                      (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length)) % M : ℕ) : ℤ) = 0 := by
                    rwa [← Int.natCast_mod] at hnat
                  have h9 : (tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                      (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length)) % M = 0 := by
                    exact_mod_cast h8
                  exact h9
              exact hmem.2
          · rintro ⟨hmodhit2, hchi2cond⟩
            have hmodhit2' : (N2 * b ^ ℓ + e) % m0 = rprev := hmodhit2
            refine ⟨?_, ?_⟩
            · rw [hresidN2, hmodhit] at hmodhit2; exact hmodhit2
            · -- 反向：tau 侧目标 chi(u)=0（inT 无 ℓ-len 项）；NB 侧 ℤ 化与正向对称
              have hmem2 : (tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                  (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length)) % M = 0 := by
                have hh : N2 = b ^ tchoice * m0 + (rp + K0) := rfl
                have hmemN2 : inT b 0 M 0 m0 rprev (N2 * b ^ ℓ + e) := by
                  refine ⟨?_, ?_⟩
                  · exact hmodhit2'
                  · exact hchi2cond
                rw [hh, inT_gm_pos hb hm0 hres2lt_m0 hN2pos he] at hmemN2
                rw [chi_pow_digit b M tchoice hb] at hmemN2
                exact hmemN2.2
              have hcast_u := hcast ((rp * b ^ ℓ + e) / m0) hlen_le
              have hcast_u2 := hcast (((rp + K0) * b ^ ℓ + e) / m0) hlen2_le
              -- ℤ 化 hmem2：(tc%M + P(u2)) % M = 0，其中 P(w)=padz(w)+(ℓ-1)
              have hP2z : ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = 0 := by
                have h8 : (((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                    (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length)) % M : ℕ) : ℤ) = 0 := by
                  exact_mod_cast hmem2
                have h9 : ((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                    (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) % (M : ℤ) = 0 := by
                  rw [← Int.natCast_mod] 
                  exact h8
                have h10 : ((tchoice % M + chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                    (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) =
                    (tchoice % M : ℤ) + ((chi b 0 M (((rp + K0) * b ^ ℓ + e) / m0) +
                    (ℓ - (Nat.digits b (((rp + K0) * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) := by
                  push_cast; ring
                rw [h10, Int.add_emod, hcast_u2, ← Int.add_emod] at h9
                exact h9
              -- 反读：tc+P(u2) = tc+P(u)+δ；hcast_u：P(u)≡chi(u)+(ℓ-len u)；
              -- hx'：tc+h≡0；band1 δ=-1,ℓ-len=h+1；band2 δ=0,ℓ-len=h。
              -- 目标 P(u)≡(ℓ-len u) (ℤ%M)：由两式 tc+P(u)+δ≡0、tc+(ℓ-len u)≡-δ（hx'+hd）相减。
              have hPu : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ) =
                  ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) % (M : ℤ) := by
                have hx'_int : ((tchoice % M : ℤ) + (h : ℤ)) % (M : ℤ) = 0 := by
                  have h7 : (((tchoice % M + h) % M : ℕ) : ℤ) = 0 := by rw [hx']; simp
                  have h8 : (((tchoice % M + h : ℕ) : ℤ)) % (M : ℤ) = 0 := by
                    rwa [Int.natCast_mod] at h7
                  have h9 : ((tchoice % M : ℤ) + (h : ℤ)) = (((tchoice % M + h : ℕ)) : ℤ) := by push_cast; ring
                  rwa [h9]
                have hδeq : padz b (((rp + K0) * b ^ ℓ + e) / m0) =
                    padz b ((rp * b ^ ℓ + e) / m0) +
                    (padz b (((rp + K0) * b ^ ℓ + e) / m0) - padz b ((rp * b ^ ℓ + e) / m0)) := by ring
                rcases hpadz_case with ⟨hδ, hd⟩ | ⟨hδ, hd⟩
                · have hG : ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) = (h : ℤ) + 1 := by
                    rw [hd]; push_cast; ring
                  have hPeq : (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                      (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + (-1) := by
                    rw [hδeq, hδ]; ring
                  have hA : ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) ≡
                      (1 : ℤ) [ZMOD (M : ℤ)] := by
                    have e1 : (tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                        ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) + 1 := by
                      rw [hPeq]; ring
                    show (((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ)) =
                      ((1 : ℤ) % (M : ℤ))
                    rw [e1]
                    have h2 : ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) = 0 := hP2z
                    have h3 : ((((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) + 1) % (M : ℤ)) = (1 : ℤ) % (M : ℤ) := by
                      rw [Int.add_emod, h2, Int.zero_add, Int.emod_emod]
                    exact h3
                  have hB : ((tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) ≡
                      (1 : ℤ) [ZMOD (M : ℤ)] := by
                    have e2 : (tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) =
                        ((tchoice % M : ℤ) + (h : ℤ)) + 1 := by rw [hG]; ring
                    show (((tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) % (M : ℤ)) =
                      ((1 : ℤ) % (M : ℤ))
                    rw [e2, Int.add_emod, hx'_int, Int.zero_add, Int.emod_emod]
                  have hdiff := hA.sub hB
                  have h4 : ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) -
                      ((tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) =
                      (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                      ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) := by ring
                  rw [h4] at hdiff
                  have h5 : (((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                      ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) % (M : ℤ)) = 0 % (M : ℤ) := hdiff
                  have h6 : ((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ)) =
                      (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) % (M : ℤ)) := by
                    have e3 : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                        (((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                        ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) +
                        ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) := by ring
                    rw [e3, Int.add_emod, h5]
                    simp [Int.emod_emod]
                  exact h6
                · have hG : ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) = (h : ℤ) := by
                    rw [hd]
                  have hPeq : (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                      (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) + 0 := by
                    rw [hδeq, hδ]; ring
                  have hA : ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) ≡
                      (0 : ℤ) [ZMOD (M : ℤ)] := by
                    have e1 : (tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                        (tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) := by
                      rw [hPeq]; ring
                    show ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) =
                      ((0 : ℤ) % (M : ℤ))
                    rw [show ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) =
                        ((tchoice % M : ℤ) + (padz b (((rp + K0) * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) % (M : ℤ) from by rw [e1]]
                    exact hP2z
                  have hB : ((tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) ≡
                      (0 : ℤ) [ZMOD (M : ℤ)] := by
                    have e2 : (tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) =
                        ((tchoice % M : ℤ) + (h : ℤ)) := by rw [hG]
                    rw [e2]
                    exact hx'_int
                  have hdiff := hA.sub hB
                  have h4 : ((tchoice % M : ℤ) + (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1))) -
                      ((tchoice % M : ℤ) + ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) =
                      (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                      ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) := by ring
                  rw [h4] at hdiff
                  have h5 : (((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                      ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) % (M : ℤ)) = 0 % (M : ℤ) := hdiff
                  have h6 : ((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) % (M : ℤ)) =
                      (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) % (M : ℤ)) := by
                    have e3 : (padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) =
                        (((padz b ((rp * b ^ ℓ + e) / m0) + ((ℓ : ℤ) - 1)) -
                        ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) +
                        ((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ)) := by ring
                    rw [e3, Int.add_emod, h5]
                    simp [Int.emod_emod]
                  exact h6
              -- hcast_u：((chi(u)+(ℓ-len u)):ℤ)%M = P(u)%M = ((ℓ-len u):ℤ)%M
              -- ⟹ ((chi(u):ℤ))%M = 0 ⟹ chi(u)=0（chi(u)<M）
              have hchi0 : chi b 0 M ((rp * b ^ ℓ + e) / m0) % M = 0 := by
                have h1 : (((chi b 0 M ((rp * b ^ ℓ + e) / m0) +
                    (ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) % (M : ℤ)) =
                    (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length : ℕ) : ℤ) % (M : ℤ)) :=
                  hcast_u.trans hPu
                have h2 : ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ)) % (M : ℤ) = 0 := by
                  have e1 : ((chi b 0 M ((rp * b ^ ℓ + e) / m0) +
                      (ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) =
                      ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ)) +
                      (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) := by
                    push_cast; ring
                  rw [e1] at h1
                  -- h1 : ((chi:ℤ)%M + (L%M))%M = (L%M), i.e. (chi:ℤ) + L ≡ L
                  have hmod1 : ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ) +
                      (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ)) ≡
                      (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) [ZMOD (M : ℤ)] := h1
                  have hmod2 : ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
                    have h8 := hmod1.add_left (-(((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ))
                    have e1 : (-(((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ)) +
                        ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ) +
                        (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ)) =
                        ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ)) := by ring
                    have e2 : (-(((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ)) +
                        (((ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length) : ℕ) : ℤ) = (0 : ℤ) := by ring
                    rw [e1, e2] at h8
                    exact h8
                  exact hmod2
                have h2' : ((chi b 0 M ((rp * b ^ ℓ + e) / m0) : ℤ)) % (M : ℤ) = 0 := h2
                exact_mod_cast h2'
              have h5 : chi b 0 M ((rp * b ^ ℓ + e) / m0) = 0 := by
                have hlt : chi b 0 M ((rp * b ^ ℓ + e) / m0) < M := chi_lt b 0 M (by omega) _
                rw [Nat.mod_eq_of_lt hlt] at hchi0
                exact hchi0
              exact h5
        exact hmem_iff
  -- 末：card≥2（rp 与 N2 的 piZ 相异）+ 类不等（大 ℓ 两带）
  have hrp_lt_m0 : rp < m0 := by
    calc rp < k := by rw [hrp]; rwa [pow_one] at hrpk
      _ ≤ m0 := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  have hpi_rp : piZ b M m0 rp = (rp, true, 0) := by
    unfold piZ
    rw [Nat.mod_eq_of_lt hrp_lt_m0, Nat.div_eq_of_lt hrp_lt_m0,
      show decide (rp < m0) = true from by simp [hrp_lt_m0]]
    simp [chi_zero]
  have hcard : 2 ≤ Nat.card (clsZ b M 0 m0 rprev rp) := by
    rw [two_le_card_clsZ_iff b M 0 m0 rprev rp hm0 (by omega)]
    refine ⟨piZ b M m0 rp, piZ b M m0 N2, ⟨rp, rfl, rfl⟩, ?_, ?_⟩
    · exact ⟨N2, rfl, by rw [hpartner]⟩
    · rw [hpi_rp, hpiN2]
      intro hcon
      have h2 := congrArg Prod.fst hcon
      simp at h2
      omega
  refine ⟨hcard, ?_⟩
  intro hqT
  -- 大 ℓ：取 b^ℓ > 阈值（Archimedean 的归纳形）
  have hex_pow : ∃ ℓ, h + 2 ≤ ℓ ∧
      3 * (k * b ^ h) * b ^ (M - 1) * b ^ 1 + 9 * (k * b ^ h) * b ^ 1 < b ^ ℓ := by
    have hpos : 0 < 3 * (k * b ^ h) * b ^ (M - 1) * b ^ 1 + 9 * (k * b ^ h) * b ^ 1 := by positivity
    have hpowge : ∀ n : ℕ, b * n ≤ b ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h2 : b ^ (n + 2) = b * b ^ (n + 1) := by rw [pow_succ']
        show b * (n + 1) ≤ b ^ (n + 2)
        rw [h2]
        have h4 : b * n ≤ b ^ (n + 1) := ih
        have h5 : b ≤ b ^ (n + 1) := by
          have h6 : b ^ 1 ≤ b ^ (n + 1) := Nat.pow_le_pow_right hb0 (by omega)
          rwa [pow_one] at h6
        have h7 : b * (n + 1) = b * n + b * 1 := by ring
        rw [h7]
        have h8 : b * n + b * 1 ≤ b ^ (n + 1) + b ^ (n + 1) := Nat.add_le_add h4 (by simpa using h5)
        have h9 : b ^ (n + 1) + b ^ (n + 1) ≤ b * b ^ (n + 1) := by
          have h10 : (1 + 1) * b ^ (n + 1) ≤ b * b ^ (n + 1) :=
            Nat.mul_le_mul_right _ hb
          have h11 : b ^ (n + 1) + b ^ (n + 1) = (1 + 1) * b ^ (n + 1) := by ring
          rw [h11]; exact h10
        exact le_trans h8 h9
    set T : ℕ := 3 * (k * b ^ h) * b ^ (M - 1) * b ^ 1 + 9 * (k * b ^ h) * b ^ 1 with hTdef
    refine ⟨max (h + 2) T + 1, by omega, ?_⟩
    have h3 : b ^ (max (h + 2) T + 1) ≥ b ^ (T + 1) := Nat.pow_le_pow_right hb0 (by omega)
    have h4 : b ^ (T + 1) ≥ b * T := hpowge T
    have h5 : b * T > T := by
      have h6 : T * 1 < T * b := Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hpos
      rw [Nat.mul_comm T b, Nat.mul_one] at h6
      exact h6
    omega
  obtain ⟨ℓ, hℓ2, hbig⟩ := hex_pow
  have hhi' : k ≤ rp * b ^ (1 + 1) := by
    have h2 : rp + 1 ≤ rp * b := by
      have h3 : rp * 2 ≤ rp * b := Nat.mul_le_mul_left rp hb
      omega
    have h4 : (rp + 1) * b ≤ rp * b ^ 2 := by
      have h5 : rp * b ^ 2 = (rp * b) * b := by rw [pow_two]; ring
      rw [h5]
      exact Nat.mul_le_mul_right b h2
    have h6 : k < (rp + 1) * b := hcrit'
    have h7 : b ^ (1 + 1) = b ^ 2 := rfl
    rw [h7]
    omega
  obtain ⟨⟨e1, he1, hmod1, hchi1, hlen1⟩, ⟨e2, he2, hmod2, hchi2, hlen2⟩⟩ :=
    exists_band_witness (b := b) (M := M) (k := k) (h := h) (rprev := rprev) (rp := rp) (t0 := 1) (ℓ := ℓ)
      hb hM hk hcpos (by rw [hrp]; rwa [pow_one] at hrpk) hrprev_lt
      (by simpa using hlo') hhi' (by simpa using hcrit') (by omega) hbig
  have hNBform : rp + m0 * b * 1 = b * m0 + rp := by ring
  have hiff_all := (qT_eq_iff b 0 M 0 m0 rprev rp (rp + m0 * b * 1) hb).mp hqT
  -- NB 侧商条件：len 两带，chi(y=b)=1，chi(u) 由 hchi 给 0
  -- 两带 tau 接受性：(0+0+(ℓ-len))%M：下带 (h+1)%M，上带 h%M —— 一般不为 0，
  -- 故取交义改为 NB 侧两带互斥：tau 的 chi 条件由 qT 相等经 NB 侧给出
  -- NB 侧（inT_gm_pos, y=b）：商条件 (1 + 0 + (ℓ-len))%M=0 ⟹ (ℓ-len)%M 与 1 之和 ≡0；
  --   两带 ℓ-len ∈ {h+1, h}，相差 1，不能同时使 1+x≡0 (mod M)（M≥2）。
  -- tau 接受经 hiff_all 与 NB 接受等价，chi(u)=0（hchi），故两带 ℓ-len 的余类互斥。
  -- tau 接受两带（inT 直接：modhit + chi(u)=0）；NB 经 hiff_all 接受两带；
  -- NB 的 inT_gm_pos 商条件：(1 + 0 + (ℓ-len))%M=0，两带 ℓ-len=h+1、h 两式不能同 0。
  have hchi1' : chi b 0 M ((rp * b ^ ℓ + e1) / m0) = 0 := hchi1
  have hmod1' : (rp * b ^ ℓ + e1) % m0 = rprev := hmod1
  have hchi2' : chi b 0 M ((rp * b ^ ℓ + e2) / m0) = 0 := hchi2
  have hmod2' : (rp * b ^ ℓ + e2) % m0 = rprev := hmod2
  have hNBacc1' : inT b 0 M 0 m0 rprev ((rp + m0 * b * 1) * b ^ ℓ + e1) :=
    (hiff_all ℓ e1 he1).mp ⟨hmod1', hchi1'⟩
  have hNBacc2' : inT b 0 M 0 m0 rprev ((rp + m0 * b * 1) * b ^ ℓ + e2) :=
    (hiff_all ℓ e2 he2).mp ⟨hmod2', hchi2'⟩
  have hcond1 : (1 + (ℓ - (Nat.digits b ((rp * b ^ ℓ + e1) / m0)).length)) % M = 0 := by
    have hNB1 : inT b 0 M 0 m0 rprev ((b * m0 + rp) * b ^ ℓ + e1) := by
      have hform : rp + m0 * b * 1 = b * m0 + rp := by ring
      rwa [hform] at hNBacc1'
    have h := ((inT_gm_pos (m0 := m0) (r := rprev) (rp := rp) (y := b) (ℓ := ℓ) (e := e1)
      hb hm0 hrp_lt_m0 (by omega : 0 < b) he1).mp hNB1).2
    rw [chi_base b M hb hM, hchi1'] at h
    simp only [add_zero] at h
    exact h
  have hcond2 : (1 + (ℓ - (Nat.digits b ((rp * b ^ ℓ + e2) / m0)).length)) % M = 0 := by
    have hNB2 : inT b 0 M 0 m0 rprev ((b * m0 + rp) * b ^ ℓ + e2) := by
      have hform : rp + m0 * b * 1 = b * m0 + rp := by ring
      rwa [hform] at hNBacc2'
    have h := ((inT_gm_pos (m0 := m0) (r := rprev) (rp := rp) (y := b) (ℓ := ℓ) (e := e2)
      hb hm0 hrp_lt_m0 (by omega : 0 < b) he2).mp hNB2).2
    rw [chi_base b M hb hM, hchi2'] at h
    simp only [add_zero] at h
    exact h
  rw [hlen1] at hcond1
  rw [hlen2] at hcond2
  have hd1 : ℓ - (ℓ - h - 1) = h + 1 := by omega
  have hd2 : ℓ - (ℓ - h - 1 + 1) = h := by omega
  rw [hd1] at hcond1
  rw [hd2] at hcond2
  have hcontra3 : ¬ ((1 + (h + 1)) % M = 0 ∧ (1 + h) % M = 0) := by
    rintro ⟨h1, h2⟩
    have hdvd : M ∣ 1 + h := Nat.dvd_of_mod_eq_zero h2
    have h3 : (1 + (h + 1)) % M = 1 % M := by
      have e1 : 1 + (h + 1) = (1 + h) + 1 := by ring
      rw [e1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod]
    rw [h3] at h1
    have h5 : 1 % M ≠ 0 := by
      by_cases hM1 : 1 < M
      · rw [Nat.mod_eq_of_lt hM1]; omega
      · omega
    exact h5 h1
  exact hcontra3 ⟨hcond1, hcond2⟩

set_option maxHeartbeats 1600000 in
/-- `R = 0` 一般链步（命题 5.1–5.4 桥，L1254–1260）：
`sc (L b 0 M 0 (k*b^(j+1)) r) = sc (L b 0 M 0 (k*b^j) (r/b)) + 1 + epsH b M k (j+1) r (j+1)`。
难度 L。路线：四情形——`rp ≥ m0` 用 `nc_sc_step_zero_of_ge`（此时 `epsH` 项为 0，
因 `ri = r ≥ m0`，`epsH_eq_zero_iff`）；
`rp = 0` 用命题 5.2（`nc_not_two_le_card_zero`，`epsH` 项为 0 因 `0 < ri` 为假）；
真前缀 `t ≥ 2` 用 5.3a；`t = 1` 前缀 `c` 用 5.3b；
有档用 5.1 两条加 Layers 引理 2.3 的档位改写（`stairH_m0_high`／`stairH_m0_low`），
经 `sc_step_one_zero`／`sc_step_two`（M7b）与 `M6` 判据拼装。
两附加项与 Recur `nc_scH_succ_zero` 的 `epsH` 顶项逐字相同，Main 抵消。 -/
lemma nc_sc_step_zero (b M k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hr : r < k * b ^ (j + 1)) :
    sc (L b 0 M 0 (k * b ^ (j + 1)) r) =
      sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 + epsH b M k (j + 1) r (j + 1) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ j := Nat.mul_pos hk (pow_pos hb0 j)
  have hmkb : 0 < k * b ^ (j + 1) := Nat.mul_pos hk (pow_pos hb0 (j + 1))
  have hmodj : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
  set rprev : ℕ := r / b with hrprevdef
  have hrprev_lt : rprev < k * b ^ j := by
    rw [hrprevdef, Nat.div_lt_iff_lt_mul hb0, ← hmodj]
    exact hr
  have hrp_eq : r = b * rprev + r % b := by
    rw [hrprevdef]
    exact (Nat.div_add_mod r b).symm
  have hd0 : r % b < b := Nat.mod_lt r hb0
  -- epsH 顶项两路归一（ri=r，kk=k*b^j）
  have heps1 : ∀ (hc : 0 < r ∧ r < k * b ^ j ∧
        ((∃ s, (r + 1) * b ^ s ≤ k * b ^ j ∧ k * b ^ j ≤ r * b ^ (s + 1) ∧ s % M ≠ M - 1) ∨
          r = k / b)),
      epsH b M k (j + 1) r (j + 1) = 1 := by
    intro hc
    rw [epsH_eq_one_iff b M k (j + 1) r (j + 1) hb]
    have e1 : (j + 1) - (j + 1) = 0 := Nat.sub_self _
    have e2 : (j + 1) - 1 = j := by omega
    simp only [e1, e2, pow_zero, Nat.div_one]
    exact hc
  have heps0 : ∀ (hc : ¬ (0 < r ∧ r < k * b ^ j ∧
        ((∃ s, (r + 1) * b ^ s ≤ k * b ^ j ∧ k * b ^ j ≤ r * b ^ (s + 1) ∧ s % M ≠ M - 1) ∨
          r = k / b))),
      epsH b M k (j + 1) r (j + 1) = 0 := by
    intro hc
    rw [epsH_eq_zero_iff b M k (j + 1) r (j + 1) hb]
    have e1 : (j + 1) - (j + 1) = 0 := Nat.sub_self _
    have e2 : (j + 1) - 1 = j := by omega
    simp only [e1, e2, pow_zero, Nat.div_one]
    exact hc
  -- sc_step_one_zero 的统一入口（m=k*b^j, r=rprev, d0=r%b），结论改写为本命题形
  have hstep1 : ∀ (hcond : ¬ b * rprev + r % b < k * b ^ j ∨
        qT b 0 M 0 (k * b ^ j) rprev r = qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1) ∨
        ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev r)),
      sc (L b 0 M 0 (k * b ^ (j + 1)) r) = sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 := by
    intro hcond
    have h0 : ¬ b * rprev + r % b < k * b ^ j ∨
        qT b 0 M 0 (k * b ^ j) rprev (b * rprev + r % b) =
          qT b 0 M 0 (k * b ^ j) rprev (b * rprev + r % b + (k * b ^ j) * b * 1) ∨
        ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev (b * rprev + r % b)) := by
      rw [← hrp_eq]
      rcases hcond with h | h | h
      · have esum : b * rprev + r % b = r := hrp_eq.symm
        rw [esum] at h
        exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j) (r := rprev) (d0 := r % b)
      hb hM hm0 hrprev_lt hd0 h0
    rw [← hrp_eq, ← hmodj] at h
    exact h
  have hstep2 : ∀ (hlt : r < k * b ^ j)
        (hne : qT b 0 M 0 (k * b ^ j) rprev r ≠ qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1))
        (hcard : 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev r)),
      sc (L b 0 M 0 (k * b ^ (j + 1)) r) = sc (L b 0 M 0 (k * b ^ j) (r / b)) + 2 := by
    intro hlt hne hcard
    have h := sc_step_two (b := b) (M := M) (m := k * b ^ j) (r := rprev) (d0 := r % b)
      hb hM hm0 hrprev_lt hd0 (by rwa [← hrp_eq]) (by rwa [← hrp_eq]) (by rwa [← hrp_eq])
    rw [← hrp_eq, ← hmodj] at h
    exact h
  by_cases hrge : ¬ r < k * b ^ j
  · -- 情形1：r ≥ m0
    have hstep := nc_sc_step_zero_of_ge b M k j r hb hM hk hr hrge
    have he0 : epsH b M k (j + 1) r (j + 1) = 0 := by
      apply heps0
      rintro ⟨-, h2, -⟩
      exact hrge h2
    rw [hstep, he0]
  · have hrlt : r < k * b ^ j := by omega
    by_cases hr0 : r = 0
    · -- 情形2：r = 0
      subst hr0
      have hcond : ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev (b * rprev + 0 % b)) := by
        have e1 : rprev = 0 := by simp [hrprevdef]
        have e2 : b * rprev + 0 % b = 0 := by simp [e1]
        rw [e2, e1]
        exact nc_not_two_le_card_zero b M (k * b ^ j) hb hM hm0
      have hstep : sc (L b 0 M 0 (k * b ^ (j + 1)) 0) = sc (L b 0 M 0 (k * b ^ j) (0 / b)) + 1 := by
        have h0 : ¬ b * rprev + 0 % b < k * b ^ j ∨
            qT b 0 M 0 (k * b ^ j) rprev (b * rprev + 0 % b) =
              qT b 0 M 0 (k * b ^ j) rprev (b * rprev + 0 % b + (k * b ^ j) * b * 1) ∨
            ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev (b * rprev + 0 % b)) :=
          Or.inr (Or.inr hcond)
        have h := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j) (r := rprev) (d0 := 0 % b)
          hb hM hm0 hrprev_lt (Nat.mod_lt 0 hb0) h0
        have e3 : b * rprev + 0 % b = 0 := by simp [hrprevdef]
        rw [e3, ← hmodj] at h
        exact h
      have he0 : epsH b M k (j + 1) 0 (j + 1) = 0 := by
        apply heps0
        rintro ⟨h1, -, -⟩
        omega
      rw [hstep, he0]
    · -- 0 < r < m0：stairH 分类
      have hrpos : 0 < r := by omega
      have hstep1' : ∀ (hcond : ¬ b * rprev + r % b < k * b ^ j ∨
            qT b 0 M 0 (k * b ^ j) rprev r = qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1) ∨
            ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev r)),
          sc (L b 0 M 0 (k * b ^ (j + 1)) r) = sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 := hstep1
      rcases (by
        by_cases hs : stairH b r (k * b ^ j) = none
        · exact Or.inr hs
        · obtain ⟨s, hseq⟩ := Option.ne_none_iff_exists'.mp hs
          exact Or.inl ⟨s, hseq⟩ : (∃ s, stairH b r (k * b ^ j) = some s) ∨ stairH b r (k * b ^ j) = none) with
        ⟨s, hseq⟩ | hnone
      · -- 有档 s
        have htier : (r + 1) * b ^ s ≤ k * b ^ j ∧ k * b ^ j ≤ r * b ^ (s + 1) :=
          (stairH_eq_some_iff b r (k * b ^ j) s hb hrpos hrlt).mp hseq
        have hrp : 0 < r ∧ r < k * b ^ j := ⟨hrpos, hrlt⟩
        have htc := nc_tier_cls b M k j rprev (r % b) r s hb hM hk hbk hgcd hB
          hrp_eq hd0 hrp htier
        by_cases hsmod : s % M = M - 1
        · -- s≡M-1：step_one（qT 等）+ eps=0（档唯一 + 前缀无档）
          have hqTeq : qT b 0 M 0 (k * b ^ j) rprev r =
              qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1) := htc.2.mpr hsmod
          have hstep := hstep1' (Or.inr (Or.inl hqTeq))
          have he0 : epsH b M k (j + 1) r (j + 1) = 0 := by
            apply heps0
            rintro ⟨-, -, hor⟩
            rcases hor with ⟨s', ht1, ht2, hne'⟩ | hprefix
            · have hs' : s' = s := stair_cond_unique b r (k * b ^ j) s' s hb hrpos ⟨ht1, ht2⟩ htier
              subst hs'
              exact hne' hsmod
            · -- r = k/b：stairH_m0_prefix_none（t=1）与 some 矛盾；需 1 < L
              have hL1 : 1 < (Nat.digits b k).length := by
                by_contra hc
                push_neg at hc
                have hle1 : (Nat.digits b k).length ≤ 1 := hc
                have h1 : k < b ^ (Nat.digits b k).length := lt_pow_len hb k
                have h2 : b ^ (Nat.digits b k).length ≤ b ^ 1 :=
                  Nat.pow_le_pow_right hb0 hle1
                have h3 : r = k / b := hprefix
                have h4 : b ≤ k := by
                  have h5 : 1 ≤ k / b := by rw [← h3]; omega
                  have h6 : b ≤ k := (Nat.one_le_div_iff hb0).mp h5
                  exact h6
                have hbne : b ≠ k := by
                  rintro hbk_eq
                  exact hbk (hbk_eq ▸ dvd_refl b)
                have h2' : b ^ (Nat.digits b k).length ≤ b := by rwa [pow_one] at h2
                omega
              have hpos1 : 1 ≤ k / b ^ 1 := by
                rw [pow_one, ← hprefix]
                omega
              have hnone' : stairH b (k / b ^ 1) (k * b ^ j) = none :=
                stairH_m0_prefix_none b k j 1 hb hbk (by omega) hL1 hpos1
              rw [pow_one, ← hprefix] at hnone'
              rw [hseq] at hnone'
              simp at hnone'
          rw [hstep, he0]
        · -- s≢M-1：step_two + eps=1（Or.inl）
          have hqTne : qT b 0 M 0 (k * b ^ j) rprev r ≠
              qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1) :=
            fun h => hsmod (htc.2.mp h)
          have hstep := hstep2 hrlt hqTne htc.1
          have he1 : epsH b M k (j + 1) r (j + 1) = 1 := by
            apply heps1
            exact ⟨hrpos, hrlt, Or.inl ⟨s, htier.1, htier.2, hsmod⟩⟩
          rw [hstep, he1]
      · -- 无档：r < k（stairH_m0_high），且 stairH b r k = none
        -- （stairH_eq_none_iff 在 kk=k 与 kk=k*b^j 两处：无档于大 kk ⟹ 无档于小 kk，
        --  因 tier 于 k 提升为 tier 于 k*b^j（s ↦ s+j）；再由引理 2.6 得 r=k/b^t）
        have hrk : r < k := by
          by_contra hc
          push_neg at hc
          have hsome := (stairH_m0_high b k j r hb hk hc hrlt).1
          rw [hnone] at hsome
          simp at hsome
        have hnone_k : stairH b r k = none := by
          rw [stairH_eq_none_iff b r k hb hrpos hrk]
          rintro ⟨s, hl, hr'⟩
          have hnot := (stairH_eq_none_iff b r (k * b ^ j) hb hrpos hrlt).mp hnone
          apply hnot
          refine ⟨s + j, ?_, ?_⟩
          · have e1 : (r + 1) * b ^ (s + j) = ((r + 1) * b ^ s) * b ^ j := by rw [pow_add]; ring
            rw [e1]
            exact Nat.mul_le_mul_right _ hl
          · have e2 : r * b ^ (s + j + 1) = (r * b ^ (s + 1)) * b ^ j := by
              have e22 : s + j + 1 = (s + 1) + j := by ring
              rw [e22, pow_add]; ring
            rw [e2]
            exact Nat.mul_le_mul_right _ hr'
        obtain ⟨t, ht1, htL, hrt⟩ := (stairH_none_iff_prefix b k r hb hbk hrpos hrk).mp hnone_k
        by_cases ht1' : t = 1
        · -- t=1：r=k/b，命题 5.3b + step_two + eps=1（Or.inr）
          subst ht1'
          rw [pow_one] at hrt
          have hL2 : 2 ≤ (Nat.digits b k).length := htL
          have hrprev_eq : rprev = r / b := rfl
          have hpc := nc_prefix_one_cls b M k j rprev (r % b) r hb hM hk hbk hgcd hB
            hrp_eq hd0 hrt hL2 hrprev_eq
          have hqTne : qT b 0 M 0 (k * b ^ j) rprev r ≠
              qT b 0 M 0 (k * b ^ j) rprev (r + (k * b ^ j) * b * 1) := hpc.2
          have hcard : 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev r) := hpc.1
          have hstep := hstep2 hrlt hqTne hcard
          have he1 : epsH b M k (j + 1) r (j + 1) = 1 := by
            apply heps1
            exact ⟨hrpos, hrlt, Or.inr hrt⟩
          rw [hstep, he1]
        · -- t≥2：命题 5.3a 单点 + step_one + eps=0
          have ht2 : 2 ≤ t := by omega
          have hsingle : ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ j) rprev r) :=
            nc_prefix_ge2_single b M k j rprev (r % b) r t hb hM hk hbk hgcd hB
              hrp_eq hd0 hrt ⟨ht2, htL⟩
          have hstep := hstep1' (Or.inr (Or.inr hsingle))
          have he0 : epsH b M k (j + 1) r (j + 1) = 0 := by
            apply heps0
            rintro ⟨-, -, hor⟩
            rcases hor with ⟨s', ht1', ht2', -⟩ | hprefix
            · have hsome : stairH b r (k * b ^ j) = some s' :=
                (stairH_eq_some_iff b r (k * b ^ j) s' hb hrpos hrlt).mpr ⟨ht1', ht2'⟩
              rw [hnone] at hsome
              simp at hsome
            · -- r=k/b 与 r=k/b^t（t≥2）矛盾：r*b^t<k（¬b∣k 严格）与 k<(r+1)*b 联立 ⟹ b^(t-1)≤1
              obtain ⟨hlo, hcrit, -⟩ := f3_prefix_facts b k t hb hk hbk ht1 htL (by
                rw [← hrt]; omega)
              have hlo' : (k / b ^ t) * b ^ t < k := hlo
              have hcrit' : k < (k / b ^ t + 1) * b ^ t := hcrit
              rw [← hrt] at hlo' hcrit'
              have hcrit1 : k < (r + 1) * b := by
                have h2 : k = b * (k / b) + k % b := (Nat.div_add_mod k b).symm
                have h4 : k % b < b := Nat.mod_lt k hb0
                have h5 : (r + 1) * b = (k / b + 1) * b := by rw [hprefix]
                rw [h5]
                have h6 : (k / b + 1) * b = b * (k / b) + b := by ring
                rw [h6]
                omega
              have h1 : r * b ^ t < (r + 1) * b := by omega
              have h2 : r * b ^ (t - 1) < r + 1 := by
                have e1 : r * b ^ t = (r * b ^ (t - 1)) * b := by
                  have et : t = (t - 1) + 1 := by omega
                  conv_lhs => rw [et]
                  rw [pow_succ]
                  ring
                rw [e1] at h1
                exact Nat.lt_of_mul_lt_mul_right h1
              have h3 : b ^ (t - 1) ≤ r * b ^ (t - 1) :=
                Nat.le_mul_of_pos_left _ hrpos
              have h4 : b ^ (t - 1) < r + 1 := by omega
              have h5 : b ≤ b ^ (t - 1) := by
                have h6 : b ^ 1 ≤ b ^ (t - 1) := Nat.pow_le_pow_right hb0 (by omega)
                rwa [pow_one] at h6
              have h7 : r * b ≤ r * b ^ (t - 1) := Nat.mul_le_mul_left r h5
              have h9 : r * 2 ≤ r * b := Nat.mul_le_mul_left r hb
              omega
          rw [hstep, he0]

end EJC28P12
