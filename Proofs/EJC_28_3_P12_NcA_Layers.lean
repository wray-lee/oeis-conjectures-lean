import Proofs.EJC_28_3_P12_NcA_Bridge
import Proofs.EJC_28_3_P12_GenM_Bridge

/-!
# r31 NcA 第二阶段 a：纸面证明 §2 的算术引理

对应 `.scratch/r31-nc-aligned/proof.md`（v5）第 2 节（L120–237）
与引理 2.6（L1039–1052）。
-/

namespace EJC28P12

/-! ### 引理 2.2（前缀无档） -/

/-- 引理 2.2（前缀无档）：`2 ≤ b`、`¬ b ∣ k`、`1 ≤ t`、`t < (Nat.digits b k).length`、
`1 ≤ k / b ^ t` 时 `stairH b (k / b ^ t) k = none`。
纸面出处：proof.md v5 引理 2.2（L152–160）及 §2.1 注关于 (A) 前缀无档的说明。 -/
lemma stairH_prefix_none (b k t : ℕ) (hb : 2 ≤ b) (hbk : ¬ b ∣ k)
    (ht1 : 1 ≤ t) (htL : t < (Nat.digits b k).length) (hpos : 1 ≤ k / b ^ t) :
    stairH b (k / b ^ t) k = none := by
  have hb0 : 0 < b := by omega
  have hkpos : 0 < k := by
    have h1 := Nat.div_mul_le_self k (b ^ t)
    have h2 : 0 < (k / b ^ t) * b ^ t := Nat.mul_pos hpos (pow_pos hb0 t)
    omega
  have hb2t : 2 ≤ b ^ t := by
    calc (2 : ℕ) ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ t := Nat.pow_le_pow_right hb0 ht1
  have hpt : (k / b ^ t) * b ^ t ≤ k := Nat.div_mul_le_self k (b ^ t)
  have hlt : k < (k / b ^ t + 1) * b ^ t :=
    (Nat.div_lt_iff_lt_mul (pow_pos hb0 t)).mp (Nat.lt_succ_self _)
  have hpk : k / b ^ t < k := Nat.div_lt_self hkpos (by omega)
  rw [stairH_eq_none_iff b (k / b ^ t) k hb hpos hpk]
  rintro ⟨s, hl, hr⟩
  by_cases hst : s ≥ t
  · have hge : b ^ t ≤ b ^ s := Nat.pow_le_pow_right hb0 hst
    have hle : (k / b ^ t + 1) * b ^ t ≤ (k / b ^ t + 1) * b ^ s :=
      Nat.mul_le_mul_left _ hge
    omega
  · have hslt : s < t := by omega
    have hle1 : (k / b ^ t) * b ^ (s + 1) ≤ (k / b ^ t) * b ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 (by omega))
    have heq : (k / b ^ t) * b ^ (s + 1) = k := by omega
    have hb_dvd : b ∣ k := by
      refine ⟨(k / b ^ t) * b ^ s, ?_⟩
      calc k = (k / b ^ t) * b ^ (s + 1) := heq.symm
        _ = b * ((k / b ^ t) * b ^ s) := by rw [pow_succ]; ring
    exact hbk hb_dvd

/-! ### 系 2.4（档位即最大指数） -/

/-- 系 2.4：`1 ≤ r' < k` 且 `r'` 在 `k` 下有档 `s` 时，`s = eKLow b k r'`、
`eK b k r' = -(s : ℤ)`，且 `s` 是满足 `r' * b ^ t < k` 的最大指数。
纸面出处：proof.md v5 系 2.4（L182–185），同定理 G 系 2.3。 -/
lemma stair_tier_maximal (b k r' s : ℕ) (hb : 2 ≤ b) (hr1 : 1 ≤ r') (hrk : r' < k)
    (hl : (r' + 1) * b ^ s ≤ k) (hr : k ≤ r' * b ^ (s + 1)) :
    s = eKLow b k r' ∧ eK b k r' = -(s : ℤ) ∧ r' * b ^ s < k ∧
      (∀ t : ℕ, r' * b ^ t < k → t ≤ s) := by
  have hb0 : 0 < b := by omega
  obtain ⟨glo, ghi⟩ := eKLow_spec b k r' hb hr1 hrk
  have hseq : s = eKLow b k r' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge : r' * b ^ (s + 1) ≤ r' * b ^ (eKLow b k r') :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hlt)
      omega
    · have hge : (r' + 1) * b ^ (eKLow b k r' + 1) ≤ (r' + 1) * b ^ s :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hgt)
      have e : (r' + 1) * b ^ (eKLow b k r' + 1) =
          r' * b ^ (eKLow b k r' + 1) + b ^ (eKLow b k r' + 1) := by ring
      have hp := pow_pos hb0 (eKLow b k r' + 1)
      omega
  have hlt_s : r' * b ^ s < k := by
    have e : (r' + 1) * b ^ s = r' * b ^ s + b ^ s := by ring
    have hp := pow_pos hb0 s
    omega
  have hmax : ∀ t : ℕ, r' * b ^ t < k → t ≤ s := by
    intro t ht
    by_contra hcon
    have hge : r' * b ^ (s + 1) ≤ r' * b ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 (by omega))
    omega
  refine ⟨hseq, ?_, hlt_s, hmax⟩
  rw [eK_eq_neg_eKLow b k r' hr1 hrk, ← hseq]

/-! ### 引理 2.3（m0 = k·b^h 下的档位） -/

/-- 引理 2.3(i)：`k ≤ r' < k * b ^ h` 时 `r'` 在 `m0 = k * b ^ h` 下有档，
档位等于 `h - eKHigh b k r'`（即 `h - e_k(r')` 的 ℕ 表述），且 `eKHigh b k r' ≤ h`。
纸面出处：proof.md v5 引理 2.3(i)（L167，L171–174）。 -/
lemma stairH_m0_high (b k h r' : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkr : k ≤ r') (hrm : r' < k * b ^ h) :
    stairH b r' (k * b ^ h) = some (h - eKHigh b k r') ∧ eKHigh b k r' ≤ h ∧
      eK b k r' = (eKHigh b k r' : ℤ) := by
  have hb0 : 0 < b := by omega
  obtain ⟨he1, hlo, hhi⟩ := eKHigh_spec b k r' hb hk hkr
  have hle : eKHigh b k r' ≤ h := by
    by_contra hcon
    have h1 : k * b ^ h ≤ k * b ^ (eKHigh b k r' - 1) :=
      Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb0 (by omega))
    omega
  have hs1' : (r' + 1) * b ^ (h - eKHigh b k r') ≤ k * b ^ h := by
    have h1 : r' + 1 ≤ k * b ^ eKHigh b k r' := by omega
    have h2 : (r' + 1) * b ^ (h - eKHigh b k r') ≤
        (k * b ^ eKHigh b k r') * b ^ (h - eKHigh b k r') :=
      Nat.mul_le_mul_right _ h1
    have h3 : b ^ eKHigh b k r' * b ^ (h - eKHigh b k r') = b ^ h := by
      rw [← pow_add]; congr 1; omega
    calc (r' + 1) * b ^ (h - eKHigh b k r')
        ≤ (k * b ^ eKHigh b k r') * b ^ (h - eKHigh b k r') := h2
      _ = k * (b ^ eKHigh b k r' * b ^ (h - eKHigh b k r')) := by ring
      _ = k * b ^ h := by rw [h3]
  have hs2' : k * b ^ h ≤ r' * b ^ (h - eKHigh b k r' + 1) := by
    have h2 : k * b ^ (eKHigh b k r' - 1) * b ^ (h - eKHigh b k r' + 1)
        ≤ r' * b ^ (h - eKHigh b k r' + 1) :=
      Nat.mul_le_mul_right _ hlo
    have h3 : b ^ (eKHigh b k r' - 1) * b ^ (h - eKHigh b k r' + 1) = b ^ h := by
      rw [← pow_add]; congr 1; omega
    calc k * b ^ h
        = k * (b ^ (eKHigh b k r' - 1) * b ^ (h - eKHigh b k r' + 1)) := by rw [← h3]
      _ = k * b ^ (eKHigh b k r' - 1) * b ^ (h - eKHigh b k r' + 1) := by ring
      _ ≤ r' * b ^ (h - eKHigh b k r' + 1) := h2
  refine ⟨?_, hle, eK_eq_eKHigh b k r' hkr (by omega)⟩
  exact (stairH_eq_some_iff b r' (k * b ^ h) (h - eKHigh b k r') hb (by omega) hrm).mpr
    ⟨hs1', hs2'⟩

/-- 引理 2.3(ii)：`1 ≤ r' < k` 且 `r'` 在 `k` 下有档 `s` 时，`r'` 在 `m0 = k * b ^ h`
下有档 `h + s`。
纸面出处：proof.md v5 引理 2.3(ii)（L168，L175–176）。 -/
lemma stairH_m0_low (b k h r' s : ℕ) (hb : 2 ≤ b) (hr1 : 1 ≤ r') (hrk : r' < k)
    (hst : stairH b r' k = some s) :
    stairH b r' (k * b ^ h) = some (h + s) := by
  have hb0 : 0 < b := by omega
  obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b r' k s hb hr1 hrk).mp hst
  have hkle : k ≤ k * b ^ h := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  have hrm : r' < k * b ^ h := by omega
  apply (stairH_eq_some_iff b r' (k * b ^ h) (h + s) hb hr1 hrm).mpr
  constructor
  · have e1 : (r' + 1) * b ^ (h + s) = ((r' + 1) * b ^ s) * b ^ h := by
      rw [pow_add]; ring
    rw [e1]
    exact Nat.mul_le_mul_right _ hl
  · have e3 : r' * b ^ (h + s + 1) = (r' * b ^ (s + 1)) * b ^ h := by
      have he : h + s + 1 = (s + 1) + h := by ring
      rw [he, pow_add]; ring
    rw [e3]
    exact Nat.mul_le_mul_right _ hr

/-- 引理 2.3(iii)：`r'` 是 `k` 的真前缀（`r' = k / b ^ t`，`1 ≤ t < L`）时，
`r'` 在 `m0 = k * b ^ h` 下无档。
纸面出处：proof.md v5 引理 2.3(iii)（L169，L177–180）。 -/
lemma stairH_m0_prefix_none (b k h t : ℕ) (hb : 2 ≤ b) (hbk : ¬ b ∣ k)
    (ht1 : 1 ≤ t) (htL : t < (Nat.digits b k).length) (hpos : 1 ≤ k / b ^ t) :
    stairH b (k / b ^ t) (k * b ^ h) = none := by
  have hb0 : 0 < b := by omega
  have hkpos : 0 < k := by
    have h1 := Nat.div_mul_le_self k (b ^ t)
    have h2 : 0 < (k / b ^ t) * b ^ t := Nat.mul_pos hpos (pow_pos hb0 t)
    omega
  have hb2t : 2 ≤ b ^ t := by
    calc (2 : ℕ) ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ t := Nat.pow_le_pow_right hb0 ht1
  have hpk : k / b ^ t < k := Nat.div_lt_self hkpos (by omega)
  have hkle : k ≤ k * b ^ h := Nat.le_mul_of_pos_right k (pow_pos hb0 h)
  have hpm : k / b ^ t < k * b ^ h := by omega
  rw [stairH_eq_none_iff b (k / b ^ t) (k * b ^ h) hb hpos hpm]
  rintro ⟨s, hl, hr⟩
  have hs_ge : h ≤ s := by
    by_contra hcon
    have h1 : (k / b ^ t) * b ^ (s + 1) ≤ (k / b ^ t) * b ^ h :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 (by omega))
    have h2 : (k / b ^ t) * b ^ h < k * b ^ h :=
      (Nat.mul_lt_mul_right (pow_pos hb0 h)).mpr hpk
    omega
  obtain ⟨s', rfl⟩ : ∃ s', s = h + s' := ⟨s - h, by omega⟩
  have hl' : (k / b ^ t + 1) * b ^ s' ≤ k := by
    have e : (k / b ^ t + 1) * b ^ (h + s') = ((k / b ^ t + 1) * b ^ s') * b ^ h := by
      rw [pow_add]; ring
    rw [e] at hl
    exact Nat.le_of_mul_le_mul_right hl (pow_pos hb0 h)
  have hr' : k ≤ (k / b ^ t) * b ^ (s' + 1) := by
    have e : (k / b ^ t) * b ^ (h + s' + 1) = ((k / b ^ t) * b ^ (s' + 1)) * b ^ h := by
      have he : h + s' + 1 = (s' + 1) + h := by ring
      rw [he, pow_add]; ring
    rw [e] at hr
    exact Nat.le_of_mul_le_mul_right hr (pow_pos hb0 h)
  exact (stairH_eq_none_iff b (k / b ^ t) k hb hpos hpk).mp
    (stairH_prefix_none b k t hb hbk ht1 htL hpos) ⟨s', hl', hr'⟩

/-! ### 引理 2.6（无档集） -/

/-- 引理 2.6（无档集）：`¬ b ∣ k` 下，`1 ≤ r' < k` 在 `k` 下无档当且仅当
`r' = k / b ^ t` 对某个 `1 ≤ t < L` 成立。
纸面出处：proof.md v5 引理 2.6（L1039–1051）。 -/
lemma stairH_none_iff_prefix (b k r' : ℕ) (hb : 2 ≤ b) (hbk : ¬ b ∣ k)
    (hr1 : 1 ≤ r') (hrk : r' < k) :
    stairH b r' k = none ↔
      ∃ t, 1 ≤ t ∧ t < (Nat.digits b k).length ∧ r' = k / b ^ t := by
  have hb0 : 0 < b := by omega
  constructor
  · intro hnone
    obtain ⟨hlo, hhi⟩ := eKLow_spec b k r' hb hr1 hrk
    set t0 := eKLow b k r' with ht0def
    have hcrit : k < (r' + 1) * b ^ t0 := by
      by_contra hc
      have hle : (r' + 1) * b ^ t0 ≤ k := Nat.le_of_not_gt hc
      have hsome : stairH b r' k = some t0 :=
        (stairH_eq_some_iff b r' k t0 hb hr1 hrk).mpr ⟨hle, hhi⟩
      rw [hnone] at hsome
      simp at hsome
    have ht0pos : 1 ≤ t0 := by
      by_contra hc
      have ht00 : t0 = 0 := by omega
      rw [ht00] at hcrit
      simp only [pow_zero, Nat.mul_one] at hcrit
      omega
    have ht0L : t0 < (Nat.digits b k).length := by
      by_contra hc
      have hLle : (Nat.digits b k).length ≤ t0 := by omega
      have hklt : k < b ^ (Nat.digits b k).length := lt_pow_len hb k
      have hmono : b ^ (Nat.digits b k).length ≤ b ^ t0 :=
        Nat.pow_le_pow_right hb0 hLle
      have hge : 1 * b ^ t0 ≤ r' * b ^ t0 := Nat.mul_le_mul_right _ hr1
      simp only [one_mul] at hge
      omega
    have hr'eq : r' = k / b ^ t0 := by
      apply le_antisymm
      · exact (Nat.le_div_iff_mul_le (pow_pos hb0 t0)).mpr hlo.le
      · have hlt : k / b ^ t0 < r' + 1 :=
          (Nat.div_lt_iff_lt_mul (pow_pos hb0 t0)).mpr hcrit
        omega
    exact ⟨t0, ht0pos, ht0L, hr'eq⟩
  · rintro ⟨t, ht1, htL, rfl⟩
    have hkpos : 0 < k := by omega
    have hbt_le : b ^ t ≤ k := by
      have h1 : b ^ t ≤ b ^ ((Nat.digits b k).length - 1) :=
        Nat.pow_le_pow_right hb0 (by omega)
      exact le_trans h1 (pow_len_pred_le hb hkpos)
    have hpos : 1 ≤ k / b ^ t := (Nat.one_le_div_iff (pow_pos hb0 t)).mpr hbt_le
    exact stairH_prefix_none b k t hb hbk ht1 htL hpos

/-! ### 引理 2.5（层区间结构）：抽象算术版 -/

/-- 引理 2.5(i) 抽象版：设 `k = B * K0`、`b = B * u1`、`¬ u1 ∣ K0`，则跨零条件
`β * b < k ∧ k ≤ β * b + b - 1` 当且仅当 `β = (K0 - 1) / u1`。
（`¬ u1 ∣ K0` 在主定理假设下由 `¬ b ∣ k` 推出；无此假设时 `u1 ∣ K0` 的
边界层不跨零，见 phase2a 报告。）
纸面出处：proof.md v5 引理 2.5(i)（L205，L217–220）。 -/
lemma aux_layer_cross (B K0 u1 b k β : ℕ) (hBpos : 0 < B) (hu1 : 1 ≤ u1)
    (hK0 : 1 ≤ K0) (hk_eq : k = B * K0) (hb_eq : b = B * u1) (hb : 2 ≤ b)
    (hu1K0 : ¬ u1 ∣ K0) :
    (β * b < k ∧ k ≤ β * b + b - 1) ↔ β = (K0 - 1) / u1 := by
  have hu1pos : 0 < u1 := by omega
  have e1 : β * b = B * (β * u1) := by rw [hb_eq]; ring
  have e2 : β * b + b = B * ((β + 1) * u1) := by rw [hb_eq]; ring
  constructor
  · rintro ⟨hA, hB2⟩
    rw [e1, hk_eq] at hA
    have hB2' : B * K0 < B * ((β + 1) * u1) := by
      rw [hk_eq] at hB2
      omega
    have h1lt : β * u1 < K0 := Nat.lt_of_mul_lt_mul_left hA
    have h2lt : K0 < (β + 1) * u1 := Nat.lt_of_mul_lt_mul_left hB2'
    apply le_antisymm
    · have hβle : β * u1 ≤ K0 - 1 := by omega
      exact (Nat.le_div_iff_mul_le hu1pos).mpr hβle
    · have hlt : (K0 - 1) / u1 < β + 1 :=
        (Nat.div_lt_iff_lt_mul hu1pos).mpr (by omega)
      omega
  · intro hβeq
    have hβu : β * u1 ≤ K0 - 1 := by
      rw [hβeq]
      exact Nat.div_mul_le_self (K0 - 1) u1
    have hlt1 : β * u1 < K0 := by omega
    have hlt2 : K0 - 1 < (β + 1) * u1 := by
      have hlt : (K0 - 1) / u1 < β + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul hu1pos).mp hlt
    have hK0sub : K0 - 1 + 1 = K0 := Nat.sub_add_cancel hK0
    have hne2 : K0 ≠ (β + 1) * u1 := by
      intro hh
      apply hu1K0
      exact ⟨β + 1, by rw [hh]; ring⟩
    have hle2 : K0 ≤ (β + 1) * u1 := by omega
    have hlt2' : K0 < (β + 1) * u1 := lt_of_le_of_ne hle2 hne2
    have h3 : B * (β * u1) < B * K0 := (Nat.mul_lt_mul_left hBpos).mpr hlt1
    have h4 : B * K0 < B * ((β + 1) * u1) := (Nat.mul_lt_mul_left hBpos).mpr hlt2'
    constructor
    · rw [e1, hk_eq]
      exact h3
    · have hkeq : B * K0 = k := hk_eq.symm
      have he2eq : B * ((β + 1) * u1) = β * b + b := e2.symm
      omega

/-- 引理 2.5(ii) 下段抽象版：`β < β*` 时 `(β * b + b - 1) / k = 0`。
纸面出处：proof.md v5 引理 2.5(ii)（L206–207，L221–223）。 -/
lemma aux_layer_below (B K0 u1 b k β : ℕ) (hBpos : 0 < B) (hu1 : 1 ≤ u1)
    (hK0 : 1 ≤ K0) (hk_eq : k = B * K0) (hb_eq : b = B * u1)
    (hβlt : β < (K0 - 1) / u1) :
    (β * b + b - 1) / k = 0 := by
  have e2 : β * b + b = B * ((β + 1) * u1) := by rw [hb_eq]; ring
  apply Nat.div_eq_of_lt
  have hβ1le : β + 1 ≤ (K0 - 1) / u1 := hβlt
  have h1 : (β + 1) * u1 ≤ ((K0 - 1) / u1) * u1 := Nat.mul_le_mul_right _ hβ1le
  have h2 : ((K0 - 1) / u1) * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
  have h3 : B * ((β + 1) * u1) ≤ B * (K0 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : B * (K0 - 1) < B * K0 := (Nat.mul_lt_mul_left hBpos).mpr (by omega)
  omega

/-- 引理 2.5(ii) 上段抽象版：`β* < β < K0` 时 `1 ≤ β * b / k` 且
`(β * b + b - 1) / k ≤ u1 - 1`。
纸面出处：proof.md v5 引理 2.5(ii)（L207–209，L224–226）。 -/
lemma aux_layer_above (B K0 u1 b k β : ℕ) (hBpos : 0 < B) (hu1 : 1 ≤ u1)
    (hK0 : 1 ≤ K0) (hk_eq : k = B * K0) (hb_eq : b = B * u1)
    (hβgt : (K0 - 1) / u1 < β) (hβK0 : β < K0) :
    1 ≤ β * b / k ∧ (β * b + b - 1) / k ≤ u1 - 1 := by
  have hu1pos : 0 < u1 := by omega
  have hkpos : 0 < k := by
    rw [hk_eq]; exact Nat.mul_pos hBpos (by omega)
  have e1 : β * b = B * (β * u1) := by rw [hb_eq]; ring
  have e2 : β * b + b = B * ((β + 1) * u1) := by rw [hb_eq]; ring
  have hlt : K0 - 1 < (((K0 - 1) / u1) + 1) * u1 :=
    (Nat.div_lt_iff_lt_mul hu1pos).mp (Nat.lt_succ_self _)
  have hge : (((K0 - 1) / u1) + 1) * u1 ≤ β * u1 :=
    Nat.mul_le_mul_right _ (by omega)
  have hK0le : K0 ≤ β * u1 := by omega
  constructor
  · apply (Nat.one_le_div_iff hkpos).mpr
    have hle : B * K0 ≤ B * (β * u1) := Nat.mul_le_mul_left _ hK0le
    omega
  · have hlt2 : (β * b + b - 1) / k < u1 := by
      apply (Nat.div_lt_iff_lt_mul hkpos).mpr
      have h1le : (β + 1) * u1 ≤ K0 * u1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : B * ((β + 1) * u1) ≤ B * (K0 * u1) :=
        Nat.mul_le_mul_left _ h1le
      have e3 : B * (K0 * u1) = u1 * k := by rw [hk_eq]; ring
      have hkupos : 0 < u1 * k := Nat.mul_pos hu1pos hkpos
      omega
    omega

/-- 引理 2.5(iii) 抽象版：`b ≤ k` 时 `β*` 层上端 `(β* * b + b - 1) / k = 1`。
纸面出处：proof.md v5 引理 2.5(iii)（L210，L228–229）。 -/
lemma aux_layer_star (B K0 u1 b k : ℕ) (hBpos : 0 < B) (hu1 : 1 ≤ u1)
    (hK0 : 1 ≤ K0) (hk_eq : k = B * K0) (hb_eq : b = B * u1) (hb : 2 ≤ b)
    (hu1K0 : ¬ u1 ∣ K0) (hbk_le : b ≤ k) :
    (((K0 - 1) / u1) * b + b - 1) / k = 1 := by
  have hkpos : 0 < k := by
    rw [hk_eq]; exact Nat.mul_pos hBpos (by omega)
  have hcross := (aux_layer_cross B K0 u1 b k ((K0 - 1) / u1)
    hBpos hu1 hK0 hk_eq hb_eq hb hu1K0).mpr rfl
  apply le_antisymm
  · have hlt2 : (((K0 - 1) / u1) * b + b - 1) / k < 2 := by
      apply (Nat.div_lt_iff_lt_mul hkpos).mpr
      omega
    omega
  · exact (Nat.one_le_div_iff hkpos).mpr hcross.2

/-- 引理 2.5(iv) 一位数部分抽象版：`β* < β < K0`、`α < B`、
`g ∈ [β * b / k, (β * b + b - 1) / k]` 时 `α * u1 + g` 是一位数（`1 ≤ · < b`）。
padz 在一位数上恒为 0，故 `g` 上常值；本条只交一位数不等式。
纸面出处：proof.md v5 引理 2.5(iv) 第二步（L231–235）。 -/
lemma aux_layer_digit (B K0 u1 b k β α g : ℕ) (hBpos : 0 < B) (hu1 : 1 ≤ u1)
    (hK0 : 1 ≤ K0) (hk_eq : k = B * K0) (hb_eq : b = B * u1)
    (hβgt : (K0 - 1) / u1 < β) (hβK0 : β < K0) (hα : α < B)
    (hg1 : β * b / k ≤ g) (hg2 : g ≤ (β * b + b - 1) / k) :
    1 ≤ α * u1 + g ∧ α * u1 + g < b := by
  obtain ⟨hlo1, hhi1⟩ := aux_layer_above B K0 u1 b k β
    hBpos hu1 hK0 hk_eq hb_eq hβgt hβK0
  constructor
  · omega
  · have hkey : α * u1 ≤ (B - 1) * u1 := Nat.mul_le_mul_right _ (by omega)
    have ekey : (B - 1) * u1 + u1 = B * u1 := by
      calc (B - 1) * u1 + u1 = ((B - 1) + 1) * u1 := (Nat.succ_mul (B - 1) u1).symm
        _ = B * u1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ B)]
    omega

/-! ### 引理 2.5 主定理假设版（包装抽象版） -/

/-- 引理 2.5(i) 主假设版：`B = bPart b k`、`K0 = k / B`、`u1 = b / B` 时，
跨零 `β = (K0 - 1) / u1`。
纸面出处：proof.md v5 引理 2.5(i)（L205，L217–220）。 -/
lemma layer_cross_iff (b k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    (β * b < k ∧ k ≤ β * b + b - 1) ↔
      β = (k / bPart b k - 1) / (b / bPart b k) := by
  obtain ⟨hB2le, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hu1K0 : ¬ (b / bPart b k) ∣ (k / bPart b k) := by
    rintro ⟨q, hq⟩
    apply hbk
    refine ⟨q, ?_⟩
    have hb_eq : b = bPart b k * (b / bPart b k) := (Nat.mul_div_cancel' hB).symm
    have hk_eq : k = bPart b k * (k / bPart b k) := hmul.symm
    calc k = bPart b k * (k / bPart b k) := hk_eq
      _ = bPart b k * ((b / bPart b k) * q) := by rw [hq]
      _ = (bPart b k * (b / bPart b k)) * q := by ring
      _ = b * q := congrArg (· * q) hb_eq.symm
  exact aux_layer_cross (bPart b k) (k / bPart b k) (b / bPart b k) b k β
    hBpos hu1 hK0ge hmul.symm (Nat.mul_div_cancel' hB).symm hb hu1K0

/-- 引理 2.5(ii) 下段主假设版：`β < β*` 时 `(β * b + b - 1) / k = 0`。
纸面出处：proof.md v5 引理 2.5(ii)（L206–207，L221–223）。 -/
lemma layer_below_eq_zero (b k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hβlt : β < (k / bPart b k - 1) / (b / bPart b k)) :
    (β * b + b - 1) / k = 0 := by
  obtain ⟨hB2le, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  exact aux_layer_below (bPart b k) (k / bPart b k) (b / bPart b k) b k β
    hBpos hu1 hK0ge hmul.symm (Nat.mul_div_cancel' hB).symm hβlt

/-- 引理 2.5(ii) 上段主假设版：`β* < β < K0` 时 `1 ≤ β * b / k` 且
`(β * b + b - 1) / k ≤ u1 - 1`。
纸面出处：proof.md v5 引理 2.5(ii)（L207–209，L224–226）。 -/
lemma layer_above_bounds (b k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hβgt : (k / bPart b k - 1) / (b / bPart b k) < β)
    (hβK0 : β < k / bPart b k) :
    1 ≤ β * b / k ∧ (β * b + b - 1) / k ≤ b / bPart b k - 1 := by
  obtain ⟨hB2le, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  exact aux_layer_above (bPart b k) (k / bPart b k) (b / bPart b k) b k β
    hBpos hu1 hK0ge hmul.symm (Nat.mul_div_cancel' hB).symm hβgt hβK0

/-- 引理 2.5(iii) 主假设版：`b ≤ k`（即 `L ≥ 2`）时 `(β* * b + b - 1) / k = 1`。
纸面出处：proof.md v5 引理 2.5(iii)（L210，L228–229）。 -/
lemma layer_star_eq_one (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hbk_le : b ≤ k) :
    (((k / bPart b k - 1) / (b / bPart b k)) * b + b - 1) / k = 1 := by
  obtain ⟨hB2le, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hu1K0 : ¬ (b / bPart b k) ∣ (k / bPart b k) := by
    rintro ⟨q, hq⟩
    apply hbk
    refine ⟨q, ?_⟩
    have hb_eq : b = bPart b k * (b / bPart b k) := (Nat.mul_div_cancel' hB).symm
    have hk_eq : k = bPart b k * (k / bPart b k) := hmul.symm
    calc k = bPart b k * (k / bPart b k) := hk_eq
      _ = bPart b k * ((b / bPart b k) * q) := by rw [hq]
      _ = (bPart b k * (b / bPart b k)) * q := by ring
      _ = b * q := congrArg (· * q) hb_eq.symm
  exact aux_layer_star (bPart b k) (k / bPart b k) (b / bPart b k) b k
    hBpos hu1 hK0ge hmul.symm (Nat.mul_div_cancel' hB).symm hb hu1K0 hbk_le

/-- 引理 2.5(iv) 一位数部分主假设版：`β* < β < K0`、`α < B`、
`g ∈ [β * b / k, (β * b + b - 1) / k]` 时 `α * u1 + g` 是一位数。
padz 部分不另表述：一位非零数的零计数为 0 已由 `chi_q0`（M6a）给出，
本条只交一位数不等式（见 phase2a 报告说明）。
纸面出处：proof.md v5 引理 2.5(iv) 第二步（L231–235）。 -/
lemma layer_digit_one_digit (b k β α g : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hβgt : (k / bPart b k - 1) / (b / bPart b k) < β)
    (hβK0 : β < k / bPart b k) (hα : α < bPart b k)
    (hg1 : β * b / k ≤ g) (hg2 : g ≤ (β * b + b - 1) / k) :
    1 ≤ α * (b / bPart b k) + g ∧ α * (b / bPart b k) + g < b := by
  obtain ⟨hB2le, -, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  exact aux_layer_digit (bPart b k) (k / bPart b k) (b / bPart b k) b k β α g
    hBpos hu1 hK0ge hmul.symm (Nat.mul_div_cancel' hB).symm hβgt hβK0 hα hg1 hg2

end EJC28P12
