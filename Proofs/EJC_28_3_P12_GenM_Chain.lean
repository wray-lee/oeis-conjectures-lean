import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_Long_M7b
import Proofs.EJC_28_3_P12_Long_M6b

/-!
# r30 GenM：`R = 0` 乘底链（proof.md §5）

`m0 = k * b^j`，链步 `rp = b * rprev + d0`，`T = T(m0, rprev)`。
增量判据来自 `M6`（M6c L638）及其包装 `sc_step_one_zero` /
`sc_step_two`（M7b L222/L238）。
- `R ≠ 0` 步与 `rp ≥ m0` 步直接由现成引理得到；
- `R = 0` 一般步 `bp_sc_step_zero` 由命题 5.1(i)、5.1(ii)、5.2、5.3 的
  四个子引理加 `bp_tier_eq` 拼装。
-/

namespace EJC28P12

/-- `R ≠ 0` 的链步：`δ = 1`。直接包装 `sc_step_one_ne`
（M7b L213），把 `r = b * (r / b) + r % b` 与
`k * b^(j+1) = (k * b^j) * b` 代入。难度 S（已证）。
纸面：proof.md §4。 -/
lemma bp_sc_step_ne (b M R k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b)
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
直接包装 `sc_step_one_zero`（M7b L222）取 `Or.inl`。难度 S（已证）。
纸面：proof.md §5.4 末、`bp_phi0_succ_false_of_ge` 与此对应。 -/
lemma bp_sc_step_zero_of_ge (b M k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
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

/-- 命题 5.3（链式无阻挡）：链上恒有 `rprev / b^ℓ ≠ rp`
（`ℓ = 0` 时要求 `rprev = rp`，连同 `rp = b * rprev + d0` 只在
`rprev = d0 = rp = 0` 成立，与 `0 < rp` 矛盾；
`ℓ ≥ 1` 时 `rprev / b^ℓ ≤ rprev / b < rp`）。难度 S。
纸面：proof.md 命题 5.3。 -/
lemma bp_chain_no_short_block (b rprev d0 rp ℓ : ℕ) (hb : 2 ≤ b)
    (hrp_eq : rp = b * rprev + d0) (hrp0 : 0 < rp) :
    rprev / b ^ ℓ ≠ rp := by
  intro h
  rcases Nat.eq_zero_or_pos ℓ with h0 | h0
  · subst h0
    simp only [pow_zero, Nat.div_one] at h
    subst h
    rcases Nat.eq_zero_or_pos rprev with hz | hp
    · subst hz
      simp only [Nat.mul_zero, Nat.zero_add] at hrp_eq
      omega
    · have h1 : 2 * rprev ≤ b * rprev := Nat.mul_le_mul_right rprev hb
      omega
  · have hpow : b ≤ b ^ ℓ := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ ℓ := Nat.pow_le_pow_right (by omega) h0
    have h3 : rprev / b ^ ℓ ≤ rprev / b := by
      apply Nat.div_le_div_left
      · exact hpow
      · omega
    have h4 : rprev / b < rp := by
      rw [hrp_eq]
      rcases Nat.eq_zero_or_pos rprev with hz | hp
      · subst hz
        simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_div]
        omega
      · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
        have h5 : rprev * 1 < rprev * b :=
          Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) hp
        have h6 : rprev * b = b * rprev := by ring
        have h7 : b * rprev ≤ (b * rprev + d0) * b := by
          have h8 : b * rprev * 1 ≤ b * rprev * b :=
            Nat.mul_le_mul_left (b * rprev) (by omega : 1 ≤ b)
          have h9 : b * rprev * b ≤ (b * rprev + d0) * b :=
            Nat.mul_le_mul_right b (by omega : b * rprev ≤ b * rprev + d0)
          omega
        omega
    omega

/-- 命题 5.2（`rp = 0`）：任意模数 `m0` 下 `C_T(0)` 单点，
即 `|C_T(0)| ≥ 2` 为假（`T = T(m0, 0)`、`R = 0`）。
空后缀区分 `res ≠ 0` 与 `x ≠ 0`，全零后缀 `0^ℓ`（取 `ℓ = 1`）
区分 `(0, false, 0)`；不需要互素、不计主类。
推广 M7b 的 `qT_zero_ne` / `not_two_le_card_clsZ_zero`（只适用于 `b^j`）。
难度 M。纸面：proof.md 命题 5.2。 -/
lemma bp_not_two_le_card_clsZ_zero_genm (b M m0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hm0 : 0 < m0) :
    ¬ 2 ≤ Nat.card (clsZ b M 0 m0 0 0) := by
  have h0mem : inT b 0 M 0 m0 0 0 := by
    change (0 : ℕ) % m0 = 0 ∧ chi b 0 M (0 / m0) = 0
    simp [chi_zero]
  have hne : ∀ N : ℕ, N ≠ 0 → qT b 0 M 0 m0 0 N ≠ qT b 0 M 0 m0 0 0 := by
    intro N hN h
    have hN0 : 0 < N := Nat.pos_of_ne_zero hN
    have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp h
    by_cases hres : N % m0 = 0 ∧ chi b 0 M (N / m0) = 0
    · obtain ⟨hmod0, hchi0⟩ := hres
      have hy : N / m0 ≠ 0 := by
        intro hy0
        have : N = 0 := by
          have hd := Nat.div_add_mod N m0
          rw [hy0, hmod0] at hd
          omega
        exact hN this
      have hy0 : 0 < N / m0 := Nat.pos_of_ne_zero hy
      have h1 := hall 1 0 (pow_pos (by omega) 1)
      have hR : inT b 0 M 0 m0 0 (0 * b ^ 1 + 0) := by
        change _ ∧ _
        simp [chi_zero]
      have hL := h1.mpr hR
      obtain ⟨hmN, hcN⟩ := hL
      have hdiv : (N * b ^ 1 + 0) / m0 = b * (N / m0) := by
        have hd := Nat.div_add_mod N m0
        rw [hmod0] at hd
        have e : N * b ^ 1 + 0 = (b * (N / m0)) * m0 + 0 := by
          rw [pow_one]
          have hN' : N = m0 * (N / m0) := by omega
          calc N * b + 0 = (m0 * (N / m0)) * b + 0 := by
                conv_lhs => rw [hN']
            _ = (b * (N / m0)) * m0 + 0 := by ring
        rw [e, show b * (N / m0) * m0 + 0 = m0 * (b * (N / m0)) + 0 by ring,
          Nat.mul_add_div hm0, Nat.div_eq_of_lt hm0, add_zero]
      rw [hdiv] at hcN
      have eN : b * (N / m0) = b ^ 1 * (N / m0) := by rw [pow_one]
      rw [eN, chi_mul_pow_zero b M 1 (N / m0) hb hy0, hchi0] at hcN
      simp at hcN
      omega
    · have hnot : ¬ inT b 0 M 0 m0 0 N := by
        intro hmem
        exact hres hmem
      have h1 := hall 0 0 (pow_pos (by omega) 0)
      simp only [pow_zero, Nat.mul_one, Nat.add_zero] at h1
      exact hnot (h1.mpr h0mem)
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hm0 (by omega)]
  rintro ⟨τ1, τ2, ⟨N1, rfl, h1⟩, ⟨N2, rfl, h2⟩, hne'⟩
  have hN1 : N1 = 0 := by
    by_contra h
    exact hne N1 h h1
  have hN2 : N2 = 0 := by
    by_contra h
    exact hne N2 h h2
  exact hne' (by rw [hN1, hN2])

/-- 一般模数版商拆分：`inT` 对 `y*m0+rp` 前缀的余数/商拆分。 -/
lemma inT_gm {b M m0 r rp y ℓ e : ℕ} (hm0 : 0 < m0) :
    inT b 0 M 0 m0 r ((y * m0 + rp) * b ^ ℓ + e) ↔
      ((rp * b ^ ℓ + e) % m0 = r ∧
        chi b 0 M (y * b ^ ℓ + (rp * b ^ ℓ + e) / m0) = 0) := by
  have e1 : (y * m0 + rp) * b ^ ℓ + e = (rp * b ^ ℓ + e) + (y * b ^ ℓ) * m0 := by ring
  change ((y * m0 + rp) * b ^ ℓ + e) % m0 = r ∧
      chi b 0 M (((y * m0 + rp) * b ^ ℓ + e) / m0) = 0 ↔ _
  rw [e1, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hm0,
    Nat.add_comm ((rp * b ^ ℓ + e) / m0)]

lemma qA_gm {b m0 rp ℓ e : ℕ} (hm0 : 0 < m0) (hrp : rp < m0) (he : e < b ^ ℓ) :
    (rp * b ^ ℓ + e) / m0 < b ^ ℓ := by
  rw [Nat.div_lt_iff_lt_mul hm0]
  calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
    _ = (rp + 1) * b ^ ℓ := by ring
    _ ≤ m0 * b ^ ℓ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrp)
    _ = b ^ ℓ * m0 := by ring

/-- 档位混合公式：`y ≥ 1` 时成员性化为 `chi y + chi u + (ℓ - len u) ≡ 0`。 -/
lemma inT_gm_pos {b M m0 r rp y ℓ e : ℕ} (hb : 2 ≤ b) (hm0 : 0 < m0)
    (hrp : rp < m0) (hy : 0 < y) (he : e < b ^ ℓ) :
    inT b 0 M 0 m0 r ((y * m0 + rp) * b ^ ℓ + e) ↔
      ((rp * b ^ ℓ + e) % m0 = r ∧
        (chi b 0 M y + chi b 0 M ((rp * b ^ ℓ + e) / m0) +
          (ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / m0)).length)) % M = 0) := by
  rw [inT_gm hm0]
  refine and_congr_right (fun _ => ?_)
  rw [chi_block_zero b M y _ ℓ hb hy (qA_gm hm0 hrp he)]

/-- 区间内 chi 见证：长 `> 3*b^(M-1)` 的区间含 chi = ρ 的点。 -/
lemma exists_chi_in_interval {b M X Len ρ : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hLen : 3 * b ^ (M - 1) < Len) (hρ : ρ < M) :
    ∃ u, X ≤ u ∧ u < X + Len ∧ chi b 0 M u = ρ := by
  have hs0 : 1 ≤ M - 1 := by omega
  have hMs : M ≤ (M - 1) + 1 := by omega
  obtain ⟨A, hA, hlo, hhi, hhit⟩ :=
    aligned_block_hits_all_residues b M (M - 1) X Len hb hM hs0 hMs hLen
  obtain ⟨v, hv, hchi⟩ := hhit ρ hρ
  refine ⟨A * b ^ (M - 1) + v, by omega, ?_, hchi⟩
  have hlt : A * b ^ (M - 1) + v < (A + 1) * b ^ (M - 1) := by
    calc A * b ^ (M - 1) + v < A * b ^ (M - 1) + b ^ (M - 1) := Nat.add_lt_add_left hv _
      _ = (A + 1) * b ^ (M - 1) := by ring
  omega

/-- 长层见证：取 ℓ 使可达区间长足够大，存在后缀使余数命中且 chi(u)=ρ、len(u)=ℓ-s。 -/
lemma exists_long_witness {b M k h rprev rp s ρ ℓ : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hrp0 : 0 < rp) (hrp : rp < k * b ^ h) (hrprev : rprev < k * b ^ h)
    (htier1 : (rp + 1) * b ^ s ≤ k * b ^ h)
    (htier2 : k * b ^ h ≤ rp * b ^ (s + 1))
    (hℓ : 3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) < b ^ ℓ) (hρ : ρ < M) :
    ∃ e : ℕ, e < b ^ ℓ ∧ (rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧
      (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - s ∧
      chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) = ρ := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  have hb1 : 1 < b := by omega
  have hℓs : s ≤ ℓ := by
    by_contra hcon
    push_neg at hcon
    have h1 : b ^ ℓ ≤ b ^ s := Nat.pow_le_pow_right hb0 (by omega)
    have h2 : b ^ ℓ ≤ (rp + 1) * b ^ s := by
      calc b ^ ℓ ≤ 1 * b ^ s := by rw [Nat.one_mul]; exact h1
        _ ≤ (rp + 1) * b ^ s := Nat.mul_le_mul_right _ (by omega)
    have h3 : (rp + 1) * b ^ s ≤ k * b ^ h := htier1
    have h4 : 3 * (k * b ^ h) * b ^ (M - 1) + (5 * (k * b ^ h)) < b ^ ℓ := hℓ
    have h5 : k * b ^ h ≤ b ^ ℓ := by omega
    have h6 : 1 * (k * b ^ h) ≤ 3 * (k * b ^ h) * b ^ (M - 1) := by
      have hh : 1 ≤ 3 * b ^ (M - 1) := by
        have := Nat.one_le_pow (M - 1) b hb0
        omega
      calc 1 * (k * b ^ h) ≤ (3 * b ^ (M - 1)) * (k * b ^ h) := Nat.mul_le_mul_right _ hh
        _ = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
    omega
  -- 可达区间左端 X 与长度 Len（ℤ 区间转为 Nat）
  set X : ℕ := (rp * b ^ ℓ) / (k * b ^ h) + 1 with hXdef
  set Len : ℕ := (b ^ ℓ) / (k * b ^ h) - 2 with hLendef
  have hLen_gt : 3 * b ^ (M - 1) < Len := by
    have hq : (3 * b ^ (M - 1) + 5) * (k * b ^ h) < b ^ ℓ := by
      have hh : (3 * b ^ (M - 1) + 5) * (k * b ^ h) = 3 * (k * b ^ h) * b ^ (M - 1) + 5 * (k * b ^ h) := by ring
      omega
    have hq2 : 3 * b ^ (M - 1) + 5 ≤ (b ^ ℓ) / (k * b ^ h) := (Nat.le_div_iff_mul_le hm0).mpr (le_of_lt hq)
    rw [hLendef]
    omega
  obtain ⟨u, huX, huLen, huchi⟩ := exists_chi_in_interval hb hM hLen_gt hρ (X := X) (Len := Len)
  -- u 可达：由 reachability_iff 的 ℤ 条件
  have hureach : ∃ e : ℕ, e < b ^ ℓ ∧ (rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧
      (rp * b ^ ℓ + e) / (k * b ^ h) = u := by
    rw [reachability_iff b (k * b ^ h) rp rprev ℓ u hm0 hrprev]
    constructor
    · -- 0 ≤ u*m0 + rprev - rp*b^ℓ
      have h1 : rp * b ^ ℓ < (k * b ^ h) * X := by
        rw [hXdef]
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        have hgoal : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := hmul
        omega
      have h2 : (k * b ^ h) * X ≤ (k * b ^ h) * u := Nat.mul_le_mul_left _ huX
      have h3 : (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) ≥ ((k * b ^ h) * u : ℕ) := by
        push_cast
        rw [mul_comm] 
      have h4 : ((rp * b ^ ℓ : ℕ) : ℤ) ≤ ((k * b ^ h) * u : ℕ) := by exact_mod_cast (by omega)
      push_cast at h4
      have h5 : (rp : ℤ) * (b : ℤ) ^ ℓ ≤ (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) + (rprev : ℤ) := by
        have e1 : ((rp * b ^ ℓ : ℕ) : ℤ) = (rp : ℤ) * (b : ℤ) ^ ℓ := by push_cast; ring
        omega
      omega
    · -- u*m0 + rprev - rp*b^ℓ < b^ℓ
      have hXu : u < X + Len := huLen
      have hXlt : X ≤ rp * b ^ ℓ / (k * b ^ h) + 1 := by rw [hXdef]
      have hLenle : Len * (k * b ^ h) ≤ b ^ ℓ := by
        rw [hLendef]
        have hqle : ((b ^ ℓ) / (k * b ^ h) - 2) * (k * b ^ h) ≤ ((b ^ ℓ) / (k * b ^ h)) * (k * b ^ h) := by
          apply Nat.mul_le_mul_right
          omega
        exact le_trans hqle (Nat.div_mul_le_self _ _)
      have h1 : (k * b ^ h) * u < (k * b ^ h) * (X + Len) :=
        (Nat.mul_lt_mul_left hm0).mpr (by omega)
      have h2 : (k * b ^ h) * X ≤ rp * b ^ ℓ + (k * b ^ h) := by
        rw [hXdef]
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        have hgoal : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := hmul
        omega
      have h3 : (k * b ^ h) * u + (k * b ^ h) ≤ rp * b ^ ℓ + b ^ ℓ := by
        have hmul2 : (k * b ^ h) * (X + Len) = (k * b ^ h) * X + (k * b ^ h) * Len := by ring
        have hqge : 2 ≤ (b ^ ℓ) / (k * b ^ h) := by
          have hq : (3 * b ^ (M - 1) + 5) * (k * b ^ h) < b ^ ℓ := by
            have hh : (3 * b ^ (M - 1) + 5) * (k * b ^ h) = 3 * (k * b ^ h) * b ^ (M - 1) + 5 * (k * b ^ h) := by ring
            omega
          have hq2 : 3 * b ^ (M - 1) + 5 ≤ (b ^ ℓ) / (k * b ^ h) := (Nat.le_div_iff_mul_le hm0).mpr (le_of_lt hq)
          omega
        have hLenEq : (k * b ^ h) * Len + 2 * (k * b ^ h) = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by
          rw [hLendef]
          have hh : ((b ^ ℓ) / (k * b ^ h) - 2) + 2 = (b ^ ℓ) / (k * b ^ h) := by omega
          calc (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h) - 2) + 2 * (k * b ^ h)
              = (k * b ^ h) * (((b ^ ℓ) / (k * b ^ h) - 2) + 2) := by ring
            _ = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by rw [hh]
        have hqm : (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) ≤ b ^ ℓ := by
          rw [mul_comm]; exact Nat.div_mul_le_self _ _
        omega
      have h4 : (((k * b ^ h) * u + (k * b ^ h) : ℕ) : ℤ) ≤ ((rp * b ^ ℓ + b ^ ℓ : ℕ) : ℤ) := by
        exact_mod_cast h3
      push_cast at h4
      have h5 : (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) + (rprev : ℤ) - (rp : ℤ) * (b : ℤ) ^ ℓ < ((b ^ ℓ : ℕ) : ℤ) := by
        have e1 : ((rp * b ^ ℓ : ℕ) : ℤ) = (rp : ℤ) * (b : ℤ) ^ ℓ := by push_cast; ring
        have e2 : ((b ^ ℓ : ℕ) : ℤ) = (b : ℤ) ^ ℓ := by push_cast; ring
        have hrr : (rprev : ℤ) < ((k * b ^ h : ℕ) : ℤ) := by exact_mod_cast hrprev
        have hcomm : (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) = ((k * b ^ h : ℕ) : ℤ) * (u : ℤ) := by ring
        omega
      have e2 : ((b ^ ℓ : ℕ) : ℤ) = (b : ℤ) ^ ℓ := by push_cast; ring
      omega
  obtain ⟨e, he, hmod, hdiv⟩ := hureach
  refine ⟨e, he, hmod, ?_, ?_⟩
  · rw [hdiv]
    have hsplit : b ^ ℓ = b ^ s * b ^ (ℓ - s) := by
      rw [← pow_add]; congr 1; omega
    have hVlo : b ^ (ℓ - s - 1) ≤ u := by
      rw [← hdiv, Nat.le_div_iff_mul_le hm0]
      have hsℓ : s < ℓ := by
        by_contra hcon
        push_neg at hcon
        have h1 : b ^ ℓ ≤ b ^ s := Nat.pow_le_pow_right hb0 hcon
        have h2 : b ^ ℓ ≤ (rp + 1) * b ^ s := by
          calc b ^ ℓ ≤ 1 * b ^ s := by rw [Nat.one_mul]; exact h1
            _ ≤ (rp + 1) * b ^ s := Nat.mul_le_mul_right _ (by omega)
        have h3 : (rp + 1) * b ^ s ≤ k * b ^ h := htier1
        have h4 : 1 * (k * b ^ h) ≤ 3 * (k * b ^ h) * b ^ (M - 1) := by
          have hh : 1 ≤ 3 * b ^ (M - 1) := by
            have := Nat.one_le_pow (M - 1) b hb0
            omega
          calc 1 * (k * b ^ h) ≤ (3 * b ^ (M - 1)) * (k * b ^ h) := Nat.mul_le_mul_right _ hh
            _ = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
        omega
      have hsplit1 : b ^ ℓ = b ^ (ℓ - s - 1) * b ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      calc b ^ (ℓ - s - 1) * (k * b ^ h) ≤ b ^ (ℓ - s - 1) * (rp * b ^ (s + 1)) :=
            Nat.mul_le_mul_left _ htier2
        _ = rp * b ^ ℓ := by rw [hsplit1]; ring
        _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
    have hVhi : u < b ^ (ℓ - s) := by
      rw [← hdiv, Nat.div_lt_iff_lt_mul hm0]
      have hh1 : rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
        calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
          _ = (rp + 1) * b ^ ℓ := by ring
      have hh2 : (rp + 1) * b ^ ℓ ≤ (k * b ^ h) * b ^ (ℓ - s) := by
        rw [hsplit]
        calc (rp + 1) * (b ^ s * b ^ (ℓ - s)) = ((rp + 1) * b ^ s) * b ^ (ℓ - s) := by ring
          _ ≤ (k * b ^ h) * b ^ (ℓ - s) := Nat.mul_le_mul_right _ htier1
      have hh4 : (k * b ^ h) * b ^ (ℓ - s) = b ^ (ℓ - s) * (k * b ^ h) := by ring
      omega
    have hle1 : (Nat.digits b u).length ≤ ℓ - s :=
      (Nat.digits_length_le_iff hb1 u).mpr hVhi
    have hge1 : ℓ - s ≤ (Nat.digits b u).length := by
      rcases Nat.eq_zero_or_pos (ℓ - s) with hz | hp
      · rw [hz]; exact Nat.zero_le _
      · have hh := (Nat.lt_digits_length_iff hb1 u).mpr hVlo
        omega
    omega
  · rw [hdiv]; exact huchi

/-- 命题 5.1(i) 前半：有档时 `|C_T(rp)| ≥ 2`（推广 M7b 的
`two_le_card_clsZ_rp`，那里模数为 `b^j`）。
构造 `N₁ = rp + b^t * m0`，取 `t + s ≡ 0 (mod M)`；
长层 `d = s`、短层由 `bp_chain_no_short_block` 无命中，
故 `qT N₁ = qT rp` 而 `piZ` 不同（small 标志）。
经 `two_le_card_clsZ_iff`（M6b L68）。难度 L。
纸面：proof.md 命题 5.1(i)。 -/
lemma bp_two_le_card_clsZ_tier_genm (b M k h rprev d0 rp s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hrprev : rprev < k * b ^ h) (hd0 : d0 < b)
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
    exact bp_chain_no_short_block b rprev d0 rp ℓ hb hrp_eq hrp0 heq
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

/-- 命题 5.1(i) 后半（类比较，推广 M7b 的 `qT_rp_eq_iff`）：
有档时 `C_T(rp) = C_T(rp + m0 * b)`（写成 `qT` 相等，经
`clsZ_eq_of_qT_eq`/`qT_eq_of_clsZ_eq` 与 M6 对齐）当且仅当档号
`s ≡ M - 1 (mod M)`。长层 `d = s` 两侧差 `s + 1`；
短层由命题 5.3 两侧同空。拼接时再用 `bp_tier_eq` 把 `s` 换成
`h - e_k(rp)`，得 `Φ_0` 判据（§5.4）。难度 L。
纸面：proof.md 命题 5.1(i)。 -/
lemma bp_qT_eq_iff_tier_genm (b M k h rprev d0 rp s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hrprev : rprev < k * b ^ h) (hd0 : d0 < b)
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
    exact bp_chain_no_short_block b rprev d0 rp ℓ hb hrp_eq hrp0 heq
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

/-- 真前缀长层带宽：`ℓ ≥ h+t0+1` 时 `len(u) ∈ {ℓ-h-t0, ℓ-h-t0+1}`。 -/
lemma len_u_band {b k h rp t0 ℓ e : ℕ} (hb : 2 ≤ b) (hk : 0 < k)
    (hrp1 : 1 ≤ rp) (hrp : rp < k)
    (hlo : rp * b ^ t0 < k) (hhi : k ≤ rp * b ^ (t0 + 1))
    (hcrit : k < (rp + 1) * b ^ t0)
    (he : e < b ^ ℓ) (hℓ : h + t0 + 1 ≤ ℓ) :
    (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - h - t0 ∨
    (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - h - t0 + 1 := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  set B : ℕ := b ^ (ℓ - h - t0) with hBdef
  have hBpos : 0 < B := pow_pos hb0 _
  have hpowℓ : b ^ ℓ = B * b ^ (h + t0) := by
    rw [hBdef, ← pow_add]; congr 1; omega
  have hℓ1 : 1 ≤ ℓ - h - t0 := by omega
  have hsplit1 : b ^ ℓ = b ^ (ℓ - h - t0 - 1) * b ^ (h + t0 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hsplit2 : b ^ (ℓ - h - t0 - 1) * b = B := by
    rw [hBdef, ← pow_succ]
    congr 1; omega
  -- 下界：b^(ℓ-h-t0-1) ≤ u
  have hlo_pow : b ^ (ℓ - h - t0 - 1) ≤ (rp * b ^ ℓ + e) / (k * b ^ h) := by
    rw [Nat.le_div_iff_mul_le hm0]
    have hstep : k * b ^ h ≤ rp * b ^ (t0 + 1) * b ^ h := Nat.mul_le_mul_right _ hhi
    calc b ^ (ℓ - h - t0 - 1) * (k * b ^ h) ≤ b ^ (ℓ - h - t0 - 1) * (rp * b ^ (t0 + 1) * b ^ h) :=
          Nat.mul_le_mul_left _ hstep
      _ = rp * b ^ ℓ := by
          rw [hsplit1, pow_succ]; ring
      _ ≤ rp * b ^ ℓ + e := Nat.le_add_right _ _
  -- 上界：u < b^(ℓ-h-t0+1)
  have hhi_pow : (rp * b ^ ℓ + e) / (k * b ^ h) < b ^ (ℓ - h - t0 + 1) := by
    rw [Nat.div_lt_iff_lt_mul hm0]
    calc rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
          calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
            _ = (rp + 1) * b ^ ℓ := by ring
      _ ≤ (k * b ^ h) * b ^ (ℓ - h - t0 + 1) := by
          have hsplit3 : b ^ ℓ = B * b ^ (h + t0) := hpowℓ
          have hup : (rp + 1) * b ^ ℓ = ((rp + 1) * b ^ t0) * (B * b ^ h) := by
            rw [hsplit3]; ring
          have hlow : (k * b ^ h) * b ^ (ℓ - h - t0 + 1) = (k * b * B) * b ^ h := by
            have hh : b ^ (ℓ - h - t0 + 1) = B * b := by
              rw [hBdef, pow_succ]
            rw [hh, hBdef]; ring
          have hcrit' : (rp + 1) * b ^ t0 ≤ k * b := by
            have h2 : (rp + 1) * b ^ t0 = rp * b ^ t0 + b ^ t0 := by ring
            have h4 : b ^ t0 < k := by
              have hle : b ^ t0 ≤ rp * b ^ t0 := by
                calc b ^ t0 = 1 * b ^ t0 := (Nat.one_mul _).symm
                  _ ≤ rp * b ^ t0 := Nat.mul_le_mul_right _ hrp1
              omega
            have h5 : 2 * k ≤ k * b := by
              calc 2 * k ≤ b * k := Nat.mul_le_mul_right k hb
                _ = k * b := by ring
            omega
          calc (rp + 1) * b ^ ℓ = ((rp + 1) * b ^ t0) * (B * b ^ h) := hup
            _ ≤ (k * b) * (B * b ^ h) := Nat.mul_le_mul_right _ hcrit'
            _ = (k * b ^ h) * b ^ (ℓ - h - t0 + 1) := by rw [hlow]; ring
      _ = b ^ (ℓ - h - t0 + 1) * (k * b ^ h) := by ring
  have hle1 : (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length ≤ ℓ - h - t0 + 1 :=
    (Nat.digits_length_le_iff hb1 _).mpr hhi_pow
  have hge1 : ℓ - h - t0 - 1 < (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length :=
    (Nat.lt_digits_length_iff hb1 _).mpr hlo_pow
  omega

/-- 真前缀两带见证：大 ℓ 时，u<B 带与 u≥B 带各有余数命中且 chi(u)=0 的后缀。 -/
lemma exists_band_witness {b M k h rprev rp t0 ℓ : ℕ} (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hrp1 : 1 ≤ rp) (hrpk : rp < k) (hrprev : rprev < k * b ^ h)
    (hlo : rp * b ^ t0 < k) (hhi : k ≤ rp * b ^ (t0 + 1))
    (hcrit : k < (rp + 1) * b ^ t0)
    (hℓ : h + t0 + 1 ≤ ℓ)
    (hℓbig : 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 < b ^ ℓ) :
    (∃ e : ℕ, e < b ^ ℓ ∧ (rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧
      chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) = 0 ∧
      (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - h - t0) ∧
    (∃ e : ℕ, e < b ^ ℓ ∧ (rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧
      chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) = 0 ∧
      (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length = ℓ - h - t0 + 1) := by
  have hb0 : 0 < b := by omega
  have hb1 : 1 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  set B : ℕ := b ^ (ℓ - h - t0) with hBdef
  have hBpos : 0 < B := pow_pos hb0 _
  have hpowℓ : b ^ ℓ = B * b ^ (h + t0) := by
    rw [hBdef, ← pow_add]; congr 1; omega
  -- 通用可达：u ∈ [X, X+Len) 蕴 e 存在（同 exists_long_witness 的 ℤ 界）
  set X : ℕ := (rp * b ^ ℓ) / (k * b ^ h) + 1 with hXdef
  set Len : ℕ := (b ^ ℓ) / (k * b ^ h) - 2 with hLendef
  have hreach : ∀ u : ℕ, X ≤ u → u < X + Len →
      ∃ e : ℕ, e < b ^ ℓ ∧ (rp * b ^ ℓ + e) % (k * b ^ h) = rprev ∧
        (rp * b ^ ℓ + e) / (k * b ^ h) = u := by
    intro u huX huLen
    rw [reachability_iff b (k * b ^ h) rp rprev ℓ u hm0 hrprev]
    constructor
    · have h1 : rp * b ^ ℓ < (k * b ^ h) * X := by
        rw [hXdef]
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        omega
      have h2 : (k * b ^ h) * X ≤ (k * b ^ h) * u := Nat.mul_le_mul_left _ huX
      have h4 : ((rp * b ^ ℓ : ℕ) : ℤ) ≤ ((k * b ^ h) * u : ℕ) := by exact_mod_cast (by omega)
      push_cast at h4
      have e1 : ((rp * b ^ ℓ : ℕ) : ℤ) = (rp : ℤ) * (b : ℤ) ^ ℓ := by push_cast; ring
      have hcomm : (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) = ((k * b ^ h : ℕ) : ℤ) * (u : ℤ) := by ring
      omega
    · have hLenle : Len * (k * b ^ h) ≤ b ^ ℓ := by
        rw [hLendef]
        have hqle : ((b ^ ℓ) / (k * b ^ h) - 2) * (k * b ^ h) ≤ ((b ^ ℓ) / (k * b ^ h)) * (k * b ^ h) := by
          apply Nat.mul_le_mul_right
          omega
        exact le_trans hqle (Nat.div_mul_le_self _ _)
      have h1 : (k * b ^ h) * u < (k * b ^ h) * (X + Len) :=
        (Nat.mul_lt_mul_left hm0).mpr (by omega)
      have h2 : (k * b ^ h) * X ≤ rp * b ^ ℓ + (k * b ^ h) := by
        rw [hXdef]
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        omega
      have hqge : 2 ≤ (b ^ ℓ) / (k * b ^ h) := by
        have hq : (3 * b ^ (M - 1) + 9) * (k * b ^ h) < b ^ ℓ := by
          have hh : (3 * b ^ (M - 1) + 9) * (k * b ^ h) =
              3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) := by ring
          have ht0ge : 1 ≤ b ^ t0 := Nat.one_le_pow t0 b hb0
          have hmul1 : 3 * (k * b ^ h) * b ^ (M - 1) ≤ 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 := by
            calc 3 * (k * b ^ h) * b ^ (M - 1) = (3 * (k * b ^ h) * b ^ (M - 1)) * 1 := (Nat.mul_one _).symm
              _ ≤ (3 * (k * b ^ h) * b ^ (M - 1)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
          have hmul2 : 9 * (k * b ^ h) ≤ 9 * (k * b ^ h) * b ^ t0 := by
            calc 9 * (k * b ^ h) = (9 * (k * b ^ h)) * 1 := (Nat.mul_one _).symm
              _ ≤ (9 * (k * b ^ h)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
          omega
        have hq2 : 3 * b ^ (M - 1) + 9 ≤ (b ^ ℓ) / (k * b ^ h) :=
          (Nat.le_div_iff_mul_le hm0).mpr (le_of_lt hq)
        omega
      have hLenEq : (k * b ^ h) * Len + 2 * (k * b ^ h) = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by
        rw [hLendef]
        have hh : ((b ^ ℓ) / (k * b ^ h) - 2) + 2 = (b ^ ℓ) / (k * b ^ h) := by omega
        calc (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h) - 2) + 2 * (k * b ^ h)
            = (k * b ^ h) * (((b ^ ℓ) / (k * b ^ h) - 2) + 2) := by ring
          _ = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by rw [hh]
      have hqm : (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) ≤ b ^ ℓ := by
        rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have h3 : (k * b ^ h) * u + (k * b ^ h) ≤ rp * b ^ ℓ + b ^ ℓ := by
        have hmul2 : (k * b ^ h) * (X + Len) = (k * b ^ h) * X + (k * b ^ h) * Len := by ring
        omega
      have h4 : (((k * b ^ h) * u + (k * b ^ h) : ℕ) : ℤ) ≤ ((rp * b ^ ℓ + b ^ ℓ : ℕ) : ℤ) := by
        exact_mod_cast h3
      push_cast at h4
      have e1 : ((rp * b ^ ℓ : ℕ) : ℤ) = (rp : ℤ) * (b : ℤ) ^ ℓ := by push_cast; ring
      have e2 : ((b ^ ℓ : ℕ) : ℤ) = (b : ℤ) ^ ℓ := by push_cast; ring
      have hrr : (rprev : ℤ) < ((k * b ^ h : ℕ) : ℤ) := by exact_mod_cast hrprev
      have hcomm : (u : ℤ) * ((k * b ^ h : ℕ) : ℤ) = ((k * b ^ h : ℕ) : ℤ) * (u : ℤ) := by ring
      omega
  -- 两带长度：B-X 与 (X+Len)-B 均 > 3*b^(M-1)
  have hBm0 : B * (k * b ^ h) = k * b ^ (ℓ - t0) := by
    rw [hBdef]
    have hh : b ^ (ℓ - h - t0) * b ^ h = b ^ (ℓ - t0) := by
      rw [← pow_add]; congr 1; omega
    calc b ^ (ℓ - h - t0) * (k * b ^ h) = k * (b ^ (ℓ - h - t0) * b ^ h) := by ring
      _ = k * b ^ (ℓ - t0) := by rw [hh]
  have hsplitℓ : b ^ ℓ = b ^ (ℓ - t0) * b ^ t0 := by
    rw [← pow_add]; congr 1; omega
  have hXm0 : (k * b ^ h) * X ≤ rp * b ^ ℓ + (k * b ^ h) := by
    rw [hXdef]
    have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
    have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
    have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
        (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
    omega
  have hXB : X ≤ B := by
    have h2 : rp * b ^ ℓ < k * b ^ (ℓ - t0) := by
      rw [hsplitℓ]
      calc rp * (b ^ (ℓ - t0) * b ^ t0) = (rp * b ^ t0) * b ^ (ℓ - t0) := by ring
        _ < k * b ^ (ℓ - t0) := by
          apply Nat.mul_lt_mul_of_pos_right hlo (pow_pos hb0 _)
    have h3 : (rp * b ^ ℓ) / (k * b ^ h) < B := by
      rw [Nat.div_lt_iff_lt_mul hm0, hBm0]
      exact h2
    rw [hXdef]
    omega
  have hgap1m : (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) < (B - X) * (k * b ^ h) := by
    have hsub1 : (B - X) * (k * b ^ h) = B * (k * b ^ h) - X * (k * b ^ h) := by
      rw [Nat.sub_mul]
    have hXle2 : X * (k * b ^ h) ≤ rp * b ^ ℓ + (k * b ^ h) := by
      rw [mul_comm X _]; exact hXm0
    have hBlo : b ^ (ℓ - t0) ≤ B * (k * b ^ h) - rp * b ^ ℓ := by
      have h2 : rp * b ^ ℓ < k * b ^ (ℓ - t0) := by
        rw [hsplitℓ]
        calc rp * (b ^ (ℓ - t0) * b ^ t0) = (rp * b ^ t0) * b ^ (ℓ - t0) := by ring
          _ < k * b ^ (ℓ - t0) := Nat.mul_lt_mul_of_pos_right hlo (pow_pos hb0 _)
      have h3 : k * b ^ (ℓ - t0) = B * (k * b ^ h) := hBm0.symm
      have h4 : (k - rp * b ^ t0) * b ^ (ℓ - t0) = k * b ^ (ℓ - t0) - rp * b ^ ℓ := by
        rw [Nat.sub_mul, hsplitℓ]; ring_nf
      have h5 : 1 * b ^ (ℓ - t0) ≤ (k - rp * b ^ t0) * b ^ (ℓ - t0) := by
        apply Nat.mul_le_mul_right
        omega
      omega
    have hbig : (k * b ^ h) * (3 * b ^ (M - 1)) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 < b ^ ℓ := by
      have hh : (k * b ^ h) * (3 * b ^ (M - 1)) * b ^ t0 = 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 := by ring
      omega
    have hsplitℓ2 : b ^ ℓ = b ^ (ℓ - t0) * b ^ t0 := hsplitℓ
    have h6 : (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) < b ^ (ℓ - t0) - (k * b ^ h) := by
      have hdiv : 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) < b ^ (ℓ - t0) := by
        have hh : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 < b ^ (ℓ - t0) * b ^ t0 := by
          rw [← hsplitℓ]
          have e : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 =
              3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 := by ring
          omega
        exact (Nat.mul_lt_mul_right (pow_pos hb0 t0)).mp hh
      have h7 : (k * b ^ h) * (3 * b ^ (M - 1)) = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
      omega
    omega
  -- 带1：u ∈ [X, B)，长 B-X > 3*b^(M-1)（由 hgap1m 除 m0）
  have hgap1 : 3 * b ^ (M - 1) < B - X := by
    have hgt : (3 * b ^ (M - 1)) * (k * b ^ h) < (B - X) * (k * b ^ h) := by
      have hcomm : (k * b ^ h) * (3 * b ^ (M - 1)) = (3 * b ^ (M - 1)) * (k * b ^ h) := by ring
      calc (3 * b ^ (M - 1)) * (k * b ^ h) = (k * b ^ h) * (3 * b ^ (M - 1)) := by ring
        _ ≤ (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) := Nat.le_add_right _ _
        _ < (B - X) * (k * b ^ h) := hgap1m
    exact (Nat.mul_lt_mul_right hm0).mp hgt
  obtain ⟨u1, hu1X, hu1B, hu1chi⟩ := exists_chi_in_interval hb hM hgap1 (ρ := 0) (by omega) (X := X) (Len := B - X)
  have hBXLen : B ≤ X + Len := by
    have h1 : B * (k * b ^ h) ≤ (X + Len) * (k * b ^ h) := by
      have hXm : rp * b ^ ℓ < (k * b ^ h) * X := by
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        rw [hXdef]
        omega
      have hLenm : b ^ ℓ ≤ (k * b ^ h) * Len + 3 * (k * b ^ h) := by
        have hLenEq : (k * b ^ h) * Len + 2 * (k * b ^ h) = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by
          rw [hLendef]
          have hh2 : ((b ^ ℓ) / (k * b ^ h) - 2) + 2 = (b ^ ℓ) / (k * b ^ h) := by
            have hq : (3 * b ^ (M - 1) + 9) * (k * b ^ h) < b ^ ℓ := by
              have ht0ge : 1 ≤ b ^ t0 := Nat.one_le_pow t0 b hb0
              have hh0 : (3 * b ^ (M - 1) + 9) * (k * b ^ h) = 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) := by ring
              have hmul1 : 3 * (k * b ^ h) * b ^ (M - 1) ≤ 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 := by
                calc 3 * (k * b ^ h) * b ^ (M - 1) = (3 * (k * b ^ h) * b ^ (M - 1)) * 1 := (Nat.mul_one _).symm
                  _ ≤ (3 * (k * b ^ h) * b ^ (M - 1)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
              have hmul2 : 9 * (k * b ^ h) ≤ 9 * (k * b ^ h) * b ^ t0 := by
                calc 9 * (k * b ^ h) = (9 * (k * b ^ h)) * 1 := (Nat.mul_one _).symm
                  _ ≤ (9 * (k * b ^ h)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
              omega
            have hq2 : 3 * b ^ (M - 1) + 9 ≤ (b ^ ℓ) / (k * b ^ h) :=
              (Nat.le_div_iff_mul_le hm0).mpr (le_of_lt hq)
            omega
          calc (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h) - 2) + 2 * (k * b ^ h)
              = (k * b ^ h) * (((b ^ ℓ) / (k * b ^ h) - 2) + 2) := by ring
            _ = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by rw [hh2]
        have hh := Nat.div_add_mod (b ^ ℓ) (k * b ^ h)
        have hmodlt : (b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hcomm : (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) = ((b ^ ℓ) / (k * b ^ h)) * (k * b ^ h) := by ring
        omega
      have hBmlt : k * b ^ (ℓ - t0) + b ^ (ℓ - t0) ≤ (rp + 1) * b ^ ℓ := by
        have h1 : k < (rp + 1) * b ^ t0 := hcrit
        have h2 : (k + 1) * b ^ (ℓ - t0) ≤ (rp + 1) * b ^ t0 * b ^ (ℓ - t0) :=
          Nat.mul_le_mul_right _ h1
        have h3 : (rp + 1) * b ^ t0 * b ^ (ℓ - t0) = (rp + 1) * b ^ ℓ := by
          rw [hsplitℓ]; ring
        have h4 : (k + 1) * b ^ (ℓ - t0) = k * b ^ (ℓ - t0) + b ^ (ℓ - t0) := by ring
        omega
      have hbig : 3 * (k * b ^ h) < b ^ (ℓ - t0) := by
        have hdiv : 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) < b ^ (ℓ - t0) := by
          have hh : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 < b ^ (ℓ - t0) * b ^ t0 := by
            rw [← hsplitℓ]
            have e : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 =
                3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 := by ring
            omega
          exact (Nat.mul_lt_mul_right (pow_pos hb0 t0)).mp hh
        have hge : 1 ≤ b ^ (M - 1) := Nat.one_le_pow _ _ hb0
        have hmul : 3 * (k * b ^ h) ≤ 3 * (k * b ^ h) * b ^ (M - 1) := by
          calc 3 * (k * b ^ h) = (3 * (k * b ^ h)) * 1 := (Nat.mul_one _).symm
            _ ≤ (3 * (k * b ^ h)) * b ^ (M - 1) := Nat.mul_le_mul_left _ hge
        omega
      have hsplit2 : (X + Len) * (k * b ^ h) = (k * b ^ h) * X + (k * b ^ h) * Len := by ring
      have hcommB : B * (k * b ^ h) = (k * b ^ h) * B := by ring
      have hrp1eq : (rp + 1) * b ^ ℓ = rp * b ^ ℓ + b ^ ℓ := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 hm0
  obtain ⟨e1, he1, hmod1, hdiv1⟩ := hreach u1 hu1X (by
    have hh : u1 < X + (B - X) := hu1B
    omega)
  have hlen1 : (Nat.digits b ((rp * b ^ ℓ + e1) / (k * b ^ h))).length = ℓ - h - t0 := by
    rw [hdiv1]
    have hband := len_u_band hb hk hrp1 hrpk hlo hhi hcrit he1 hℓ
    rw [hdiv1] at hband
    have hu1lt : u1 < B := by omega
    have hle : (Nat.digits b u1).length ≤ ℓ - h - t0 := by
      have hh : b ^ (ℓ - h - t0) = B := rfl
      rw [← hh] at hu1lt
      exact (Nat.digits_length_le_iff hb1 u1).mpr hu1lt
    omega
  -- 带2：hgap2 对称（(X+Len)-B)*m0 ≥ ((rp+1)b^t0-k)*b^(ℓ-t0) - ... 由 hcrit 严格
  have hgap2m : (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) <
      ((X + Len) - B) * (k * b ^ h) := by
    have hXm0le : (k * b ^ h) * (X + Len) = (k * b ^ h) * X + (k * b ^ h) * Len := by ring
    have hXge : (k * b ^ h) * X > rp * b ^ ℓ := by
      have h1 : rp * b ^ ℓ < (k * b ^ h) * X := by
        rw [hXdef]
        have hh := Nat.div_add_mod (rp * b ^ ℓ) (k * b ^ h)
        have hmodlt : (rp * b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        have hmul : (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h) + 1) =
            (k * b ^ h) * ((rp * b ^ ℓ) / (k * b ^ h)) + (k * b ^ h) := by ring
        omega
      exact h1
    have hLenEq : (k * b ^ h) * Len + 2 * (k * b ^ h) = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by
      rw [hLendef]
      have hh : ((b ^ ℓ) / (k * b ^ h) - 2) + 2 = (b ^ ℓ) / (k * b ^ h) := by
        have hq : (3 * b ^ (M - 1) + 9) * (k * b ^ h) < b ^ ℓ := by
          have hh0 : (3 * b ^ (M - 1) + 9) * (k * b ^ h) = 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) := by ring
          have ht0ge : 1 ≤ b ^ t0 := Nat.one_le_pow t0 b hb0
          have hmul1 : 3 * (k * b ^ h) * b ^ (M - 1) ≤ 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 := by
            calc 3 * (k * b ^ h) * b ^ (M - 1) = (3 * (k * b ^ h) * b ^ (M - 1)) * 1 := (Nat.mul_one _).symm
              _ ≤ (3 * (k * b ^ h) * b ^ (M - 1)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
          have hmul2 : 9 * (k * b ^ h) ≤ 9 * (k * b ^ h) * b ^ t0 := by
            calc 9 * (k * b ^ h) = (9 * (k * b ^ h)) * 1 := (Nat.mul_one _).symm
              _ ≤ (9 * (k * b ^ h)) * b ^ t0 := Nat.mul_le_mul_left _ ht0ge
          omega
        have hq2 : 3 * b ^ (M - 1) + 9 ≤ (b ^ ℓ) / (k * b ^ h) :=
          (Nat.le_div_iff_mul_le hm0).mpr (le_of_lt hq)
        omega
      calc (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h) - 2) + 2 * (k * b ^ h)
          = (k * b ^ h) * (((b ^ ℓ) / (k * b ^ h) - 2) + 2) := by ring
        _ = (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) := by rw [hh]
    have hqm : (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) > b ^ ℓ - (k * b ^ h) := by
      have hh := Nat.div_add_mod (b ^ ℓ) (k * b ^ h)
      have hmodlt : (b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
      have hcomm : (k * b ^ h) * ((b ^ ℓ) / (k * b ^ h)) = ((b ^ ℓ) / (k * b ^ h)) * (k * b ^ h) := by ring
      omega
    have hprev : (rp + 1) * b ^ ℓ ≤ (k * b ^ h) * (X + Len) + 3 * (k * b ^ h) := by
      have hXgt : rp * b ^ ℓ < (k * b ^ h) * X := hXge
      have hLenGt : b ^ ℓ - (k * b ^ h) ≤ (k * b ^ h) * Len + 2 * (k * b ^ h) := by
        rw [hLenEq]
        have hh := Nat.div_add_mod (b ^ ℓ) (k * b ^ h)
        have hmodlt : (b ^ ℓ) % (k * b ^ h) < k * b ^ h := Nat.mod_lt _ hm0
        omega
      have hsplit : (k * b ^ h) * (X + Len) = (k * b ^ h) * X + (k * b ^ h) * Len := by ring
      have hrp1eq : (rp + 1) * b ^ ℓ = rp * b ^ ℓ + b ^ ℓ := by ring
      omega
    -- (X+Len-B)*m0 = m0*(X+Len) - B*m0 > ((rp+1)b^t0-k)*b^(ℓ-t0) - m0 ≥ b^(ℓ-t0)-m0
    have hgap2 : (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) <
        b ^ (ℓ - t0) - (k * b ^ h) := by
      have hdiv : 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) < b ^ (ℓ - t0) := by
        have hh : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 < b ^ (ℓ - t0) * b ^ t0 := by
          rw [← hsplitℓ]
          have e : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 =
              3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 := by ring
          omega
        exact (Nat.mul_lt_mul_right (pow_pos hb0 t0)).mp hh
      have h7 : (k * b ^ h) * (3 * b ^ (M - 1)) = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
      omega
    have hBmlt : (rp + 1) * b ^ ℓ ≥ k * b ^ (ℓ - t0) + b ^ (ℓ - t0) := by
      have h1 : k < (rp + 1) * b ^ t0 := hcrit
      have h2 : (k + 1) * b ^ (ℓ - t0) ≤ (rp + 1) * b ^ t0 * b ^ (ℓ - t0) :=
        Nat.mul_le_mul_right _ h1
      have h3 : (rp + 1) * b ^ t0 * b ^ (ℓ - t0) = (rp + 1) * b ^ ℓ := by
        rw [hsplitℓ]; ring
      have h4 : (k + 1) * b ^ (ℓ - t0) = k * b ^ (ℓ - t0) + b ^ (ℓ - t0) := by ring
      omega
    have hsub2 : ((X + Len) - B) * (k * b ^ h) = (k * b ^ h) * (X + Len) - B * (k * b ^ h) := by
      rw [Nat.sub_mul]; ring_nf
    have hcommB : B * (k * b ^ h) = (k * b ^ h) * B := by ring
    have hgap2s : (k * b ^ h) * (3 * b ^ (M - 1)) + 2 * (k * b ^ h) < b ^ (ℓ - t0) - 3 * (k * b ^ h) := by
      have hdiv : 3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h) < b ^ (ℓ - t0) := by
        have hh : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 < b ^ (ℓ - t0) * b ^ t0 := by
          rw [← hsplitℓ]
          have e : (3 * (k * b ^ h) * b ^ (M - 1) + 9 * (k * b ^ h)) * b ^ t0 =
              3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 := by ring
          omega
        exact (Nat.mul_lt_mul_right (pow_pos hb0 t0)).mp hh
      have h7 : (k * b ^ h) * (3 * b ^ (M - 1)) = 3 * (k * b ^ h) * b ^ (M - 1) := by ring
      omega
    omega
  have hgap2' : 3 * b ^ (M - 1) < (X + Len) - B := by
    by_contra hcon
    push Not at hcon
    have h1 : ((X + Len) - B) * (k * b ^ h) ≤ (3 * b ^ (M - 1)) * (k * b ^ h) :=
      Nat.mul_le_mul_right _ hcon
    have hcomm : (k * b ^ h) * (3 * b ^ (M - 1)) = (3 * b ^ (M - 1)) * (k * b ^ h) := by ring
    omega
  obtain ⟨u2, hu2B, hu2Len, hu2chi⟩ := exists_chi_in_interval hb hM hgap2' (ρ := 0) (by omega) (X := B) (Len := (X + Len) - B)
  obtain ⟨e2, he2, hmod2, hdiv2⟩ := hreach u2 (by omega) (by omega)
  have hlen2 : (Nat.digits b ((rp * b ^ ℓ + e2) / (k * b ^ h))).length = ℓ - h - t0 + 1 := by
    rw [hdiv2]
    have hband := len_u_band hb hk hrp1 hrpk hlo hhi hcrit he2 hℓ
    rw [hdiv2] at hband
    have hu2ge : B ≤ u2 := hu2B
    by_contra hcon
    push Not at hcon
    have hlen_eq : (Nat.digits b u2).length = ℓ - h - t0 := by omega
    have hlt : u2 < b ^ (ℓ - h - t0) := by
      have hh : u2 < b ^ (Nat.digits b u2).length := lt_pow_len hb u2
      rw [hlen_eq] at hh
      exact hh
    have hhB : b ^ (ℓ - h - t0) = B := rfl
    have hcontra : B < B := by
      rw [← hhB]
      exact lt_of_le_of_lt hu2ge hlt
    exact (lt_irrefl B hcontra).elim
  exact ⟨⟨e1, he1, hmod1, by rw [hdiv1]; exact hu1chi, hlen1⟩,
    ⟨e2, he2, hmod2, by rw [hdiv2]; exact hu2chi, hlen2⟩⟩

/-- 命题 5.1(ii)（真前缀）：`rp` 是 `k` 的真非零前缀时
`C_T(rp)` 单点，`|C_T(rp)| ≥ 2` 为假。
长层两值 `d ∈ {h + t0 - 1, h + t0}`（`t0 = -e_k(rp)`），两带各含对齐块；
情形 A（`N ≢ rp (mod k)`）用 `Coprime k b` 的仿射可逆，
情形 B（`N ≡ rp (mod k)`）用引理 0 的平移 `d + K_N`。
难度 L。纸面：proof.md 命题 5.1(ii) 情形 A/B。 -/
lemma bp_not_two_le_card_clsZ_properPrefix_genm
    (b M k h rprev d0 rp : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hrprev : rprev < k * b ^ h) (hd0 : d0 < b)
    (hrp_eq : rp = b * rprev + d0) (hrp0 : 0 < rp) (hrp : rp < k * b ^ h)
    (hpp : isProperPrefix b k rp = true) :
    ¬ 2 ≤ Nat.card (clsZ b M 0 (k * b ^ h) rprev rp) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ h := Nat.mul_pos hk (pow_pos hb0 h)
  obtain ⟨hrp1, hrpk, hcrit⟩ : 1 ≤ rp ∧ rp < k ∧ k < (rp + 1) * b ^ eKLow b k rp := by
    unfold isProperPrefix at hpp
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hpp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpp
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  set t0 : ℕ := eKLow b k rp with ht0def
  obtain ⟨hlo, hhi⟩ := eKLow_spec b k rp hb hrp1 hrpk
  have ht01 : 1 ≤ t0 := by
    by_contra hcon
    push Not at hcon
    have hz : t0 = 0 := by omega
    rw [hz] at hcrit
    simp only [pow_zero, Nat.mul_one] at hcrit
    omega
  -- 取足够大 ℓ 使两带见证阈值成立
  obtain ⟨ℓ, hℓge, hℓbig⟩ : ∃ ℓ, h + t0 + 1 ≤ ℓ ∧
      3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 < b ^ ℓ := by
    refine ⟨h + t0 + 1 + (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0) + 1, by omega, ?_⟩
    calc 3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0 <
          2 ^ (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0) := Nat.lt_two_pow_self
      _ ≤ b ^ (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0) :=
          Nat.pow_le_pow_left hb _
      _ ≤ b ^ (h + t0 + 1 + (3 * (k * b ^ h) * b ^ (M - 1) * b ^ t0 + 9 * (k * b ^ h) * b ^ t0) + 1) :=
          Nat.pow_le_pow_right hb0 (by omega)
  obtain ⟨hband1, hband2⟩ := exists_band_witness hb hM hk hrp1 hrpk hrprev hlo hhi hcrit hℓge hℓbig
  obtain ⟨e1, he1, hmod1, hchi1, hlen1⟩ := hband1
  obtain ⟨e2, he2, hmod2, hchi2, hlen2⟩ := hband2
  have hmem1 : inT b 0 M 0 (k * b ^ h) rprev (rp * b ^ ℓ + e1) := ⟨hmod1, hchi1⟩
  have hmem2 : inT b 0 M 0 (k * b ^ h) rprev (rp * b ^ ℓ + e2) := ⟨hmod2, hchi2⟩
  -- 反设：存在 N≠rp 与 rp 同 qT；分情形 A/B 得到矛盾
  rw [two_le_card_clsZ_iff _ _ _ _ _ _ hm0 (by omega)]
  rintro ⟨τ1, τ2, ⟨N1, rfl, hq1⟩, ⟨N2, rfl, hq2⟩, hne⟩
  have hmain : ∀ N : ℕ, N ≠ rp → qT b 0 M 0 (k * b ^ h) rprev N ≠ qT b 0 M 0 (k * b ^ h) rprev rp := by
    intro N hNrp hq
    have hall := (qT_eq_iff _ _ _ _ _ _ _ _ hb).mp hq
    by_cases hA : ¬ ((k : ℤ) ∣ (N : ℤ) - (rp : ℤ))
    · -- 情形 A：N ≢ rp (mod k)
      have hmemN1 := (hall ℓ e1 he1).mpr hmem1
      obtain ⟨hmodN1, -⟩ := hmemN1
      have hmodEq : (N * b ^ ℓ + e1) % (k * b ^ h) = (rp * b ^ ℓ + e1) % (k * b ^ h) := by
        rw [hmodN1, hmod1]
      have hdvd : (k * b ^ h : ℤ) ∣ ((N * b ^ ℓ + e1 : ℕ) : ℤ) - ((rp * b ^ ℓ + e1 : ℕ) : ℤ) := by
        have h2 : (((rp * b ^ ℓ + e1 : ℕ) : ℤ) ≡ ((N * b ^ ℓ + e1 : ℕ) : ℤ) [ZMOD ((k * b ^ h : ℕ) : ℤ)]) := by
          rw [Int.natCast_modEq_iff]
          unfold Nat.ModEq
          rw [hmodEq]
        exact Int.modEq_iff_dvd.mp h2
      have hdvd2 : ((k : ℤ) * (b : ℤ) ^ h) ∣ ((N : ℤ) - (rp : ℤ)) * (b : ℤ) ^ ℓ := by
        have e : ((N * b ^ ℓ + e1 : ℕ) : ℤ) - ((rp * b ^ ℓ + e1 : ℕ) : ℤ) =
            ((N : ℤ) - (rp : ℤ)) * (b : ℤ) ^ ℓ := by push_cast; ring
        rw [e] at hdvd
        exact hdvd
      have hdvd3 : (k : ℤ) ∣ ((N : ℤ) - (rp : ℤ)) * (b : ℤ) ^ ℓ :=
        dvd_trans (by exact ⟨(b : ℤ) ^ h, by ring⟩) hdvd2
      have hcop : IsCoprime (k : ℤ) ((b : ℤ) ^ ℓ) := by
        have h1 : IsCoprime (k : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hkb
        exact h1.pow_right
      exact hA (hcop.dvd_of_dvd_mul_right hdvd3)
    · -- 情形 B：N ≡ rp (mod k)，N = rp + c*k
      push Not at hA
      have hmodeq : N % k = rp % k := by
        have h2 : ((rp : ℤ) ≡ (N : ℤ) [ZMOD (k : ℤ)]) := Int.modEq_iff_dvd.mpr hA
        have h3 : (rp : ℤ) % (k : ℤ) = (N : ℤ) % (k : ℤ) := h2
        rw [← Int.natCast_mod, ← Int.natCast_mod] at h3
        exact_mod_cast h3.symm
      have hrpmod : rp % k = rp := Nat.mod_eq_of_lt hrpk
      have hNc : ∃ c : ℕ, c ≥ 1 ∧ N = rp + c * k := by
        have hle : rp ≤ N := by
          by_contra hcon
          push Not at hcon
          have h1 : N % k = N := Nat.mod_eq_of_lt (by omega)
          omega
        have hdvd : k ∣ N - rp := by
            have h1 : N % k = rp % k := hmodeq
            rw [hrpmod] at h1
            rw [Nat.dvd_iff_mod_eq_zero]
            have e : (N - rp) % k = 0 := by
              have hh : N % k = rp := h1
              have hk0 : 0 < k := hk
              have h1' : N = rp + (N - rp) := by omega
              have h2 : (rp + (N - rp)) % k = rp := by rw [← h1']; exact hh
              rw [Nat.add_mod, Nat.mod_eq_of_lt hrpk] at h2
              have hlt : (N - rp) % k < k := Nat.mod_lt _ hk0
              have h3 : (rp + (N - rp) % k) % k = rp := h2
              by_cases hsum : rp + (N - rp) % k < k
              · rw [Nat.mod_eq_of_lt hsum] at h3
                omega
              · have h5 : (rp + (N - rp) % k) % k = rp + (N - rp) % k - k := by
                  have hge : k ≤ rp + (N - rp) % k := by omega
                  have hlt2 : rp + (N - rp) % k - k < k := by omega
                  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
                omega
            exact e
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨c, ?_, by rw [mul_comm c k]; omega⟩
        by_contra hc1
        push Not at hc1
        have hc0 : c = 0 := by omega
        rw [hc0] at hc
        simp at hc
        omega
      obtain ⟨c, hc1, hNc⟩ := hNc
      -- 对见证后缀：N 侧商 = c*b^(ℓ-h) + u，chi_N = chi(u)+d+K_N
      have hqu : ∀ e : ℕ, e < b ^ ℓ →
          (N * b ^ ℓ + e) / (k * b ^ h) = c * b ^ (ℓ - h) + (rp * b ^ ℓ + e) / (k * b ^ h) := by
        intro e he
        have h1 : N * b ^ ℓ + e = (rp * b ^ ℓ + e) + (c * b ^ (ℓ - h)) * (k * b ^ h) := by
          rw [hNc]
          have hsplit : b ^ ℓ = b ^ (ℓ - h) * b ^ h := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit]; ring
        rw [h1, Nat.add_mul_div_right _ _ hm0, Nat.add_comm]
      have hqmod : ∀ e : ℕ, e < b ^ ℓ →
          (N * b ^ ℓ + e) % (k * b ^ h) = (rp * b ^ ℓ + e) % (k * b ^ h) := by
        intro e he
        have h1 : N * b ^ ℓ + e = (rp * b ^ ℓ + e) + (c * b ^ (ℓ - h)) * (k * b ^ h) := by
          rw [hNc]
          have hsplit : b ^ ℓ = b ^ (ℓ - h) * b ^ h := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit]; ring
        rw [h1, Nat.add_mul_mod_self_right]
      -- 两带 d 值：band1 d=h+t0，band2 d=h+t0-1；K_N = chi(c)-h（ℤ 意义下取模）
      have hchiN : ∀ e : ℕ, e < b ^ ℓ → (rp * b ^ ℓ + e) % (k * b ^ h) = rprev →
          chi b 0 M ((N * b ^ ℓ + e) / (k * b ^ h)) =
            (chi b 0 M ((rp * b ^ ℓ + e) / (k * b ^ h)) +
             (chi b 0 M c + (ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length - h))) % M := by
        intro e he hhit
        rw [hqu e he]
        have hu_lt : (rp * b ^ ℓ + e) / (k * b ^ h) < b ^ (ℓ - h) := by
          rw [Nat.div_lt_iff_lt_mul hm0]
          calc rp * b ^ ℓ + e < (rp + 1) * b ^ ℓ := by
                calc rp * b ^ ℓ + e < rp * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
                  _ = (rp + 1) * b ^ ℓ := by ring
            _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
            _ = b ^ (ℓ - h) * (k * b ^ h) := by
                rw [show b ^ ℓ = b ^ (ℓ - h) * b ^ h from by rw [← pow_add]; congr 1; omega]; ring
        have hc0 : 0 < c := hc1
        rw [chi_block_zero b M c ((rp * b ^ ℓ + e) / (k * b ^ h)) (ℓ - h) hb hc0 hu_lt]
        have hlen_le : (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length ≤ ℓ - h :=
          (Nat.digits_length_le_iff (by omega) _).mpr hu_lt
        have hsub : ℓ - h - (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length =
            ℓ - (Nat.digits b ((rp * b ^ ℓ + e) / (k * b ^ h))).length - h := by omega
        rw [hsub]
        congr 1
        omega
      -- 取带：d+K_N ≢ 0 的带，见证后缀在 rp 侧在、N 侧不在
      -- d1 = ℓ-(ℓ-h-t0) = h+t0（band1），d2 = ℓ-(ℓ-h-t0+1) = h+t0-1（band2）
      have hd1 : ℓ - (ℓ - h - t0) = h + t0 := by omega
      have hd2 : ℓ - (ℓ - h - t0 + 1) = h + t0 - 1 := by omega
      by_cases hK1 : (chi b 0 M c + ((h + t0) - h)) % M = 0
      · -- band1 的 d+K ≡ 0，则 band2 的 ≡ -1 ≢ 0（M≥2）：用 e2
        have hmemN2 := (hall ℓ e2 he2).mpr hmem2
        obtain ⟨-, hchiN2mem⟩ := hmemN2
        rw [hchiN e2 he2 hmod2, hchi2, hlen2, hd2] at hchiN2mem
        have hne2 : (chi b 0 M c + ((h + t0 - 1) - h)) % M ≠ 0 := by
          intro hh
          have hK1' : (chi b 0 M c + t0) % M = 0 := by
            have e : chi b 0 M c + ((h + t0) - h) = chi b 0 M c + t0 := by omega
            rw [e] at hK1
            exact hK1
          have hh' : (chi b 0 M c + ((h + t0 - 1) - h)) = (chi b 0 M c + t0) - 1 := by omega
          rw [hh'] at hh
          have hx1 : 1 ≤ chi b 0 M c + t0 := by omega
          have hcontra : ((chi b 0 M c + t0) - 1) % M = M - 1 := by
            have hk0 : 0 < M := by omega
            obtain ⟨q, hqq⟩ := Nat.dvd_of_mod_eq_zero hK1'
            have hq1 : 1 ≤ q := by
              by_contra hc
              push Not at hc
              have hz : q = 0 := by omega
              rw [hz] at hqq
              simp at hqq
              omega
            have h2 : chi b 0 M c + t0 - 1 = M * (q - 1) + (M - 1) := by
              have he : chi b 0 M c + t0 = M * (q - 1) + M := by
                calc chi b 0 M c + t0 = M * q := hqq
                  _ = M * (q - 1) + M := by rw [← Nat.mul_succ]; congr 1; omega
              omega
            rw [h2, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
            simp
          omega
        have hkk2 : (chi b 0 M c + ((h + t0 - 1) - h)) % M = 0 := by simpa using hchiN2mem
        exact hne2 hkk2
      · have hmemN1 := (hall ℓ e1 he1).mpr hmem1
        obtain ⟨-, hchiN1mem⟩ := hmemN1
        rw [hchiN e1 he1 hmod1, hchi1, hlen1, hd1] at hchiN1mem
        have hkk : (chi b 0 M c + ((h + t0) - h)) % M = 0 := by simpa using hchiN1mem
        exact hK1 hkk
  have hN1 : N1 = rp := by
    by_contra hc
    exact hmain N1 hc hq1
  have hN2 : N2 = rp := by
    by_contra hc
    exact hmain N2 hc hq2
  exact hne (by rw [hN1, hN2])

/-- `R = 0` 的一般链步（主引理，§5 总装）：
`sc(T(m0 * b, r)) = sc(T(m0, r / b)) + 1 + [r ≥ 1 ∧ ¬PP(r) ∧ Φ_0(j+1, 0, r)]`，
其中附加项与 `bp_extraG_succ_zero`（Recur）剥出的 `d = 0` 项逐字相同。
填充路线：`rp ≥ m0` 用 `bp_sc_step_zero_of_ge`（且此时 Φ_0 为假，
`bp_phi0_succ_false_of_ge`）；`rp = 0` 用命题 5.2
（`bp_not_two_le_card_clsZ_zero_genm`，但注意此处 `rprev = 0`）；
真前缀用命题 5.1(ii)；有档用命题 5.1(i) 两条加 `bp_tier_eq`
（`s = j - e_k(rp)`）化为 `Φ_0`（§5.4），经 `sc_step_one_zero`
（M7b L222）/`sc_step_two`（M7b L238）。难度 L。
纸面：proof.md §5（命题 5.1、5.2、5.3 与 §5.4）。 -/
lemma bp_sc_step_zero (b M k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (hr : r < k * b ^ (j + 1)) :
    sc (L b 0 M 0 (k * b ^ (j + 1)) r) =
      sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 +
        (if 1 ≤ r ∧ isProperPrefix b k r = false ∧
            phiCondG b M 0 k (j + 1) 0 r = true then 1 else 0) := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < k * b ^ j := Nat.mul_pos hk (pow_pos hb0 j)
  have hmod : k * b ^ (j + 1) = (k * b ^ j) * b := by rw [pow_succ]; ring
  have hrq : r / b < k * b ^ j := by
    rw [Nat.div_lt_iff_lt_mul hb0, ← hmod]
    exact hr
  have hd0 : r % b < b := Nat.mod_lt r hb0
  have hrp_eq : r = b * (r / b) + r % b := (Nat.div_add_mod r b).symm
  by_cases hge : ¬ r < k * b ^ j
  · have hstep := bp_sc_step_zero_of_ge b M k j r hb hM hk hr hge
    have hphi : phiCondG b M 0 k (j + 1) 0 r = false := by
      have hr1 : 1 ≤ r := by
        have hmpos : 0 < k * b ^ j := hm0
        omega
      have heK : eK b k r = (j : ℤ) + 1 := by
        apply bp_eK_eq_of_mem b k j r hb hk
        · omega
        · calc r < k * b ^ (j + 1) := hr
            _ = k * b ^ (j + 1) := rfl
      unfold phiCondG
      simp only [if_true, decide_eq_false_iff_not]
      rw [heK]
      simp
    rw [hstep]
    have hnot : ¬ (1 ≤ r ∧ isProperPrefix b k r = false ∧ phiCondG b M 0 k (j + 1) 0 r = true) := by
      rintro ⟨-, -, hph⟩
      rw [hphi] at hph
      exact Bool.false_ne_true hph
    simp [hnot]
  · push_neg at hge
    by_cases hr0 : r = 0
    · subst hr0
      have hstep : sc (L b 0 M 0 (k * b ^ (j + 1)) 0) = sc (L b 0 M 0 (k * b ^ j) 0) + 1 := by
        have h1 := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j) (r := 0) (d0 := 0)
          hb hM hm0 (by omega) (by omega)
          (Or.inr (Or.inr (bp_not_two_le_card_clsZ_zero_genm b M (k * b ^ j) hb hM hm0)))
        simpa [hmod] using h1
      rw [hstep]
      simp
    · have hr1 : 1 ≤ r := by omega
      by_cases hpp : isProperPrefix b k r = true
      · have hstep : sc (L b 0 M 0 (k * b ^ (j + 1)) r) = sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 := by
          have hq := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j) (r := r / b) (d0 := r % b)
            hb hM hm0 hrq hd0 (Or.inr (Or.inr (by
              have hh := bp_not_two_le_card_clsZ_properPrefix_genm b M k j (r / b) (r % b) r hb hM hk hkb hrq hd0 hrp_eq hr1 hge hpp
              rw [Nat.div_add_mod r b]
              exact hh)))
          rwa [Nat.div_add_mod r b, ← hmod] at hq
        rw [hstep]
        have hnot : ¬ (1 ≤ r ∧ isProperPrefix b k r = false ∧ phiCondG b M 0 k (j + 1) 0 r = true) := by
          rintro ⟨-, hpf, -⟩
          rw [hpp] at hpf
          exact Bool.false_ne_true hpf.symm
        simp [hnot]
      · have hpf : isProperPrefix b k r = false := by
          cases h : isProperPrefix b k r with
          | false => rfl
          | true => exact absurd h hpp
        obtain ⟨s, hs1, hs2⟩ := (bp_exists_tier_iff b k j r hb hk hkb hr1 hge).mpr hpf
        have htier : (s : ℤ) = (j : ℤ) - eK b k r := bp_tier_eq b k j r s hb hk hkb hr1 hge hs1 hs2
        by_cases hphi : phiCondG b M 0 k (j + 1) 0 r = true
        · have hstep := sc_step_two (b := b) (M := M) (m := k * b ^ j) (r := r / b) (d0 := r % b)
            hb hM hm0 hrq hd0 (by rwa [Nat.div_add_mod r b])
            (by
              have hh := bp_qT_eq_iff_tier_genm b M k j (r / b) (r % b) r s hb hM hk hkb hrq hd0 hrp_eq hr1 hge hs1 hs2
              intro hqe
              rw [Nat.div_add_mod r b] at hqe
              have hmod1 : s % M = M - 1 := hh.mp hqe
              have hphi' : ((j + 1 : ℤ) - 0 - eK b k r) % (M : ℤ) ≠ 0 := by
                have hh2 := (bp_phiCondG_iff b M 0 k (j + 1) 0 r hM (by omega)).mp hphi
                simpa using hh2
              have hdiv : ((j + 1 : ℤ) - 0 - eK b k r) = (s : ℤ) + 1 := by
                omega
              rw [hdiv] at hphi'
              have hzero : ((s : ℤ) + 1) % (M : ℤ) = 0 := by
                have e1 : ((s : ℤ) + 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
                  have h2 : (s : ℤ) ≡ ((M - 1 : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
                    rw [Int.natCast_modEq_iff]
                    unfold Nat.ModEq
                    rw [hmod1, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
                  have h3 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
                  rw [h3] at h2
                  have h4 : ((s : ℤ) + 1) ≡ ((M : ℤ) - 1 + 1) [ZMOD (M : ℤ)] := Int.ModEq.add_right 1 h2
                  have h5 : ((M : ℤ) - 1 + 1) = (M : ℤ) := by ring
                  rw [h5] at h4
                  have h6 : (M : ℤ) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
                    rw [Int.modEq_iff_dvd]
                    exact ⟨-1, by ring⟩
                  exact h4.trans h6
                exact Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp e1)
              exact hphi' hzero)
            (by
              have hh := bp_two_le_card_clsZ_tier_genm b M k j (r / b) (r % b) r s hb hM hk hkb hrq hd0 hrp_eq hr1 hge hs1 hs2
              rw [Nat.div_add_mod r b]
              exact hh)
          rw [Nat.div_add_mod r b, ← hmod] at hstep
          rw [hstep]
          have hcond : 1 ≤ r ∧ isProperPrefix b k r = false ∧ phiCondG b M 0 k (j + 1) 0 r = true :=
            ⟨hr1, hpf, hphi⟩
          simp [hcond]
        · have hphi2 : phiCondG b M 0 k (j + 1) 0 r = false := by
            cases h : phiCondG b M 0 k (j + 1) 0 r with
            | false => rfl
            | true => exact absurd h hphi
          have hmod1 : s % M = M - 1 := by
            have hphi' : ¬ (((j + 1 : ℤ) - 0 - eK b k r) % (M : ℤ) ≠ 0) := by
              intro hc
              have hphit : phiCondG b M 0 k (j + 1) 0 r = true := by
                rw [bp_phiCondG_iff b M 0 k (j + 1) 0 r hM (by omega)]
                simpa using hc
              rw [hphi2] at hphit
              exact Bool.noConfusion hphit
            have hdiv : ((j + 1 : ℤ) - 0 - eK b k r) = (s : ℤ) + 1 := by omega
            rw [hdiv] at hphi'
            push_neg at hphi'
            have hzero : ((s : ℤ) + 1) % (M : ℤ) = 0 := hphi'
            have hnat : (s + 1) % M = 0 := by
              have e : (((s + 1 : ℕ)) : ℤ) % (M : ℤ) = 0 := by
                have e2 : (((s + 1 : ℕ)) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
                rw [e2]; exact hzero
              rw [← Int.natCast_mod] at e
              exact_mod_cast e
            exact (mod_add_one_eq_zero_iff' M s hM).mp hnat
          have hstep1 : sc (L b 0 M 0 (k * b ^ (j + 1)) r) = sc (L b 0 M 0 (k * b ^ j) (r / b)) + 1 := by
            have hq := sc_step_one_zero (b := b) (M := M) (m := k * b ^ j) (r := r / b) (d0 := r % b)
              hb hM hm0 hrq hd0 (Or.inr (Or.inl (by
                have hh := bp_qT_eq_iff_tier_genm b M k j (r / b) (r % b) r s hb hM hk hkb hrq hd0 hrp_eq hr1 hge hs1 hs2
                rw [Nat.div_add_mod r b]
                exact hh.mpr hmod1)))
            rwa [Nat.div_add_mod r b, ← hmod] at hq
          rw [hstep1]
          have hnot : ¬ (1 ≤ r ∧ isProperPrefix b k r = false ∧ phiCondG b M 0 k (j + 1) 0 r = true) := by
            rintro ⟨-, -, hph⟩
            rw [hphi2] at hph
            exact Bool.false_ne_true hph
          simp [hnot]

end EJC28P12
