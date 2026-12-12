import Proofs.EJC_28_3_P12_NcA_Base1
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_GenM_G2Aux2
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M7a
import Mathlib.Data.Nat.Digits.Defs

/-!
# r31 NcA F2 辅助件（Base2 §3.2–3.4 填充用）

层方程驱动：同 res 候选比较、异 res 同 β 候选位移、无档两带。
不改任何已有签名；被 `NcA_Base2` import。
-/

namespace EJC28P12

/-- 阻挡层谓词（`BlkP` 的 Aux 复制，与 Base2 逐字同）。 -/
abbrev BlkPf (b M R k a0 ℓ : ℕ) : Prop :=
  1 ≤ a0 / b ^ ℓ ∧ ∃ s ≤ k, (a0 / b ^ ℓ + 1) * b ^ s ≤ k ∧
    k ≤ (a0 / b ^ ℓ) * b ^ (s + 1) ∧
    (if R = 0 then ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
     else ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)

/-- 失败谓词（`ncFailP` 的 Aux 复制，与 Base2 逐字同）。 -/
abbrev ncFailPf (b M R k a0 res : ℕ) : Prop :=
  res = 0 ∨
    (∃ t : ℕ, 2 ≤ t ∧ t < (Nat.digits b k).length ∧ res = k / b ^ t) ∨
    (∃ ℓ : ℕ, (0 ≤ ℓ ∧ ℓ ≤ (Nat.digits b k).length - 2) ∧ a0 / b ^ ℓ = res ∧
      BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ)) ∨
    (R = 0 ∧ res = k / b ∧
      (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)))

/-- 同 res 短层（`(res+1)*b^ℓ ≤ k`）：`V < k`，商 `u = 0`。成员性直读。 -/
lemma f2_short (b M R k a0 res x ℓ e : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hres : res < k)
    (ht1 : (res + 1) * b ^ ℓ ≤ k) (he : e < b ^ ℓ) (hx : x < M) :
    (inT b 0 M R k a0 (res * b ^ ℓ + e) ↔ (res * b ^ ℓ + e = a0 ∧ R = 0)) ∧
      (inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + e) ↔
        (res * b ^ ℓ + e = a0 ∧ (ℓ + x) % M = R)) := by
  have hb0 : 0 < b := by omega
  have hlt : res * b ^ ℓ + e < k := by
    have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
    omega
  have hdiv : (res * b ^ ℓ + e) / k = 0 := Nat.div_eq_of_lt hlt
  have hmod : (res * b ^ ℓ + e) % k = res * b ^ ℓ + e := Nat.mod_eq_of_lt hlt
  refine ⟨?_, ?_⟩
  · rw [mem_transient_iff, hdiv, hmod, chi_zero]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  · rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he,
      hdiv, hmod, chi_zero, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx,
      Nat.digits_zero, List.length_nil, Nat.sub_zero, Nat.add_zero, Nat.add_comm x ℓ]

/-- 同 res 长层（`s < ℓ`）：命中时 `len u = ℓ - s`，`d = s`。`x ≡ -s` 时成员性全同。 -/
lemma f2_long (b M R k a0 res s x ℓ e : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hk : 0 < k)
    (ha0 : a0 < k) (hres : res < k)
    (ht1 : (res + 1) * b ^ s ≤ k) (ht2 : k ≤ res * b ^ (s + 1))
    (hxs : (x + s) % M = 0) (hx : x < M) (hℓ : s < ℓ) (he : e < b ^ ℓ) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  rw [mem_transient_iff,
    mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he]
  by_cases hmod : (res * b ^ ℓ + e) % k = a0
  · have hV := Nat.div_add_mod (res * b ^ ℓ + e) k
    rw [hmod] at hV
    have hlo : res * b ^ ℓ ≤ k * ((res * b ^ ℓ + e) / k) + a0 := by omega
    have hhi : k * ((res * b ^ ℓ + e) / k) + a0 < (res + 1) * b ^ ℓ := by
      have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      omega
    have hlen := len_eq_tier b k a0 res s ℓ ((res * b ^ ℓ + e) / k) hb hk ha0 ht1 ht2 hℓ hlo hhi
    have hlen' : (Nat.digits b ((res * b ^ ℓ + e) / k)).length = ℓ - s := hlen
    rw [hlen', chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx, show ℓ - (ℓ - s) = s by omega]
    have hc : chi b 0 M ((res * b ^ ℓ + e) / k) < M := chi_lt b 0 M hM _
    obtain ⟨c, hc'⟩ : M ∣ x + s := Nat.dvd_of_mod_eq_zero hxs
    have key : (x + chi b 0 M ((res * b ^ ℓ + e) / k) + s) % M =
        chi b 0 M ((res * b ^ ℓ + e) / k) := by
      rw [show x + chi b 0 M ((res * b ^ ℓ + e) / k) + s =
          chi b 0 M ((res * b ^ ℓ + e) / k) + M * c by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [key]
  · exact ⟨fun h => absurd h.1 hmod, fun h => absurd h.1 hmod⟩

/-- `B ∣ b^ℓ`（`ℓ ≥ 1`、`B ∣ b`）⇒ `k ∣ K0 * b^ℓ`（`k = B * K0`）。 -/
lemma f2_K0dvd (b k ℓ : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hℓ : 1 ≤ ℓ) :
    k ∣ (k / bPart b k) * b ^ ℓ := by
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  obtain ⟨u1, hu1⟩ := hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
    calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
      _ = b * b ^ (ℓ - 1) := by ring
  refine ⟨u1 * b ^ (ℓ - 1), ?_⟩
  have hkB : k = B * K0 := hmul.symm
  calc K0 * b ^ ℓ = K0 * (b * b ^ (ℓ - 1)) := by rw [hpow]
    _ = K0 * ((B * u1) * b ^ (ℓ - 1)) := by rw [hu1]
    _ = k * (u1 * b ^ (ℓ - 1)) := by rw [hkB]; ring

/-- `ℓ ≥ 1` 时同 β 两候选的余数同：`(res2*b^ℓ+e) % k = (res*b^ℓ+e) % k`
（`res2 ≡ res [MOD K0]`）。证走倍数分解：`res2 = res + K0*w`（或反向）、
`b^ℓ = B*t`，差 `= K0*B*(w*t) = k*(w*t)`。 -/
lemma f2_mod_same (b k res res2 ℓ e : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hℓ : 1 ≤ ℓ)
    (hcong : res2 % (k / bPart b k) = res % (k / bPart b k)) :
    (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k := by
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  obtain ⟨u1, hu1⟩ := hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
    calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
      _ = b * b ^ (ℓ - 1) := by ring
  have hBdvd_pow : B ∣ b ^ ℓ := ⟨u1 * b ^ (ℓ - 1), by rw [hpow, hu1]; ring⟩
  have hmodeq : res2 ≡ res [MOD K0] := hcong
  rcases Nat.lt_or_ge res2 res with hlt | hle
  swap
  · have hdvd2 : K0 ∣ res2 - res := (Nat.modEq_iff_dvd' hle).mp hmodeq.symm
    obtain ⟨w, hw⟩ := hdvd2
    have hres2 : res2 = res + K0 * w := by omega
    obtain ⟨t, ht⟩ := hBdvd_pow
    have e1 : res2 * b ^ ℓ + e = (res * b ^ ℓ + e) + k * (w * t) := by
      rw [hres2, ht]
      have hkB : k = B * K0 := hmul.symm
      rw [hkB]; ring
    rw [e1, Nat.add_mul_mod_self_left]
  · have hdvd2 : K0 ∣ res - res2 := (Nat.modEq_iff_dvd' hlt.le).mp hmodeq
    obtain ⟨w, hw⟩ := hdvd2
    have hres : res = res2 + K0 * w := by omega
    obtain ⟨t, ht⟩ := hBdvd_pow
    have e1 : res * b ^ ℓ + e = (res2 * b ^ ℓ + e) + k * (w * t) := by
      rw [hres, ht]
      have hkB : k = B * K0 := hmul.symm
      rw [hkB]; ring
    have e2 : ((res2 * b ^ ℓ + e) + k * (w * t)) % k = (res2 * b ^ ℓ + e) % k :=
      Nat.add_mul_mod_self_left _ _ _
    rw [e1]
    exact e2.symm

/-- 引理 3.4a（`nc_companion_exists` 的 Aux 版，签名与 Base2 逐字相同）：
`R ≠ 0`、`a0 ≥ 1` 有档 `s`、`-s ≡ R`、无 `ℓ ≥ 1` 阻挡层时 `a0 + K0 < k`。
反设 `α0 = B-1`（即 `a0 + K0 ≥ k`）得 `b^s < B/(B-1)` 型上界；
`s ≥ 1` 与 `b^s ≥ b ≥ B`（B≥3 时 `3 > 3/2`；B=2 时 b 偶且 b≠2 给 b≥4>2）矛盾，
故 `s = 0`，与 `-s ≡ R ≠ 0` 矛盾。 -/
lemma f2_companion_exists (b M R k a0 s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha01 : 1 ≤ a0)
    (htier : (a0 + 1) * b ^ s ≤ k ∧ k ≤ a0 * b ^ (s + 1))
    (hblock0 : ((-(s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hR0 : R ≠ 0) :
    a0 + (k / bPart b k) < k := by
  obtain ⟨hB2lt, hBltb, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hK0pos : 0 < k / bPart b k := by omega
  have hb0 : 0 < b := by omega
  -- 系 2.4：a0*b^s < k（tier 左式 (a0+1)*b^s ≤ k 给 a0*b^s < k 直接由 omega+pow_pos）
  have hlt_s : a0 * b ^ s < k := by
    have h1 : b ^ s ≥ 1 := Nat.one_le_pow s b hb0
    have e : (a0 + 1) * b ^ s = a0 * b ^ s + b ^ s := by ring
    omega
  -- s = 0 与 -s ≡ R ≠ 0 矛盾：hblock0 给 (-R) % M = 0，Int 模直算
  have hs0_contra : s = 0 → False := by
    intro hs0
    rw [hs0] at hblock0
    simp only [Nat.cast_zero, neg_zero, zero_sub] at hblock0
    have hRposN : 0 < R := Nat.pos_of_ne_zero hR0
    have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
    have hRltZ : (R : ℤ) < (M : ℤ) := by exact_mod_cast hR
    have hRposZ : (0 : ℤ) < (R : ℤ) := by exact_mod_cast hRposN
    have hmod : (-(R : ℤ)) % (M : ℤ) = (M : ℤ) - (R : ℤ) := by
      have h1 : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by omega) hRltZ
      have hne : ¬ (M : ℤ) ∣ (R : ℤ) := by
        intro hd
        obtain ⟨c, hc⟩ := hd
        have h1' : (R : ℤ) = (M : ℤ) * c := hc
        have hcpos : 0 < c := by
          by_contra hc0
          have : c ≤ 0 := by omega
          have : (M : ℤ) * c ≤ 0 := by nlinarith [hMposZ]
          omega
        have : (M : ℤ) ≤ (R : ℤ) := by
          calc (M : ℤ) = (M : ℤ) * 1 := by ring
            _ ≤ (M : ℤ) * c := by
                apply mul_le_mul_of_nonneg_left _ (by omega)
                exact_mod_cast hcpos
            _ = (R : ℤ) := by rw [← h1']
        omega
      rw [Int.neg_emod, if_neg hne, h1]
      have h2 : (↑(M : ℤ).natAbs - (R : ℤ)) = (M : ℤ) - (R : ℤ) := by simp
      rw [h2]
    rw [hmod] at hblock0
    omega
  -- 反设 a0 + K0 ≥ k：则 a0 ≥ (B-1)*K0，b^s < k/a0 ≤ B/(B-1)
  by_contra hcon
  push_neg at hcon
  have hge1 : (bPart b k - 1) * (k / bPart b k) ≤ a0 := by
    have h1 : bPart b k * (k / bPart b k) = k := hmul
    have e : (bPart b k - 1) * (k / bPart b k) + (k / bPart b k) =
        bPart b k * (k / bPart b k) := by
      rw [show bPart b k * (k / bPart b k) =
          ((bPart b k - 1) + 1) * (k / bPart b k) by rw [Nat.sub_add_cancel hBpos]]
      ring
    omega
  -- s ≥ 1 时 b^s ≥ b ≥ B；与 a0*b^s < k ≤ B*a0/(B-1) 型矛盾（整式化）
  have hsge1 : 1 ≤ s ∨ s = 0 := by omega
  rcases hsge1 with hs1 | hs0
  · -- b^s ≥ b ≥ B ≥ 2，且 a0 ≥ (B-1)K0 给 b^s * a0 ≥ B*(B-1)*K0 ≥ ...
    have hbs_ge : bPart b k ≤ b ^ s := by
      have h1 : b ≤ b ^ s := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ s := Nat.pow_le_pow_right hb0 hs1
      have h2 : bPart b k ≤ b := by
        have hBle : bPart b k ≤ b := Nat.le_of_dvd hb0 (by exact hB)
        exact hBle
      omega
    have hmul1 : bPart b k * ((bPart b k - 1) * (k / bPart b k)) ≤ b ^ s * a0 :=
      Nat.mul_le_mul hbs_ge hge1
    have hmul2 : b ^ s * a0 < k := by rw [Nat.mul_comm]; exact hlt_s
    have hmul3 : bPart b k * ((bPart b k - 1) * (k / bPart b k)) =
        (bPart b k - 1) * k := by
      have e : bPart b k * ((bPart b k - 1) * (k / bPart b k)) =
          (bPart b k - 1) * (bPart b k * (k / bPart b k)) := by ring
      rw [e, hmul]
    -- (B-1)*k ≤ b^s*a0 < k 只在 B-1 < 1 时可能；B ≥ 2 给 B-1 ≥ 1，
    -- 等号 B=2 时 (B-1)*k = k 与 < k 矛盾；B≥3 时 ≥2k 矛盾
    have hBk : (bPart b k - 1) * k ≤ b ^ s * a0 := by rw [← hmul3]; exact hmul1
    have hBk2 : k ≤ (bPart b k - 1) * k := by
      have h1 : 1 ≤ bPart b k - 1 := by omega
      calc k = 1 * k := (Nat.one_mul k).symm
        _ ≤ (bPart b k - 1) * k := Nat.mul_le_mul_right k h1
    omega
  · exact hs0_contra hs0

/-- §3.4 `E_β` 互补（`nc_Ebeta_complement` 的 Aux 版，签名与 Base2 逐字相同）。
三支：β0 ≠ β* 时第一项为 1 取右支；β0 = β* 时由 `nc_c_eq_beta_star`（c = β*）
与 a0 分解逐支验：α0=0 给 a0 = c 条件量 1；B=2∧α0≥1 给 a0 = c+K0 条件量 1；
α0≥1∧B≥3 给第二项 1。 -/
lemma f2_Ebeta_complement (b k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k) :
    ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
      (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
        then 1 else 0) +
      (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then 1 else 0) : ℤ) = 1 ∨
      (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) = 1 := by
  obtain ⟨hB2, hBltb, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hceq : k / b = (k / bPart b k - 1) / (b / bPart b k) :=
    nc_c_eq_beta_star b k hb hk hbk hgcd hB
  by_cases hβne : β0 ≠ (k / bPart b k - 1) / (b / bPart b k)
  · right
    rw [if_pos hβne]
  · left
    have hβeq : β0 = (k / bPart b k - 1) / (b / bPart b k) := by omega
    rw [if_neg hβne]
    by_cases hα0ge : 1 ≤ α0
    · by_cases hBge : 3 ≤ bPart b k
      · rw [if_pos ⟨hβeq, hα0ge, hBge⟩]
        by_cases hcond : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)
        · -- hcond 在此支不可能：a0=c 需 α0=0（β 分解唯一），a0=c+K0 需 B=2
          exfalso
          rcases hcond with h1 | ⟨hB2c, -⟩
          · rw [ha0_eq, hβeq, ← hceq] at h1
            have hαeq : α0 * (k / bPart b k) = 0 := by omega
            have : α0 = 0 := by
              rcases Nat.eq_zero_or_pos α0 with h0 | hpos
              · exact h0
              · have := Nat.mul_pos hpos (by omega : 0 < k / bPart b k)
                omega
            omega
          · omega
        · rw [if_neg hcond]; norm_num
      · -- B = 2 ∧ α0 ≥ 1 ∧ β0 = β* = c：α0 < 2 给 α0 = 1，a0 = c + K0，条件量 1
        have hB2eq : bPart b k = 2 := by omega
        have hα1 : α0 = 1 := by omega
        have hcond : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) := by
          right
          refine ⟨hB2eq, ?_⟩
          rw [ha0_eq, hα1, hβeq, ← hceq]
          ring
        rw [if_neg (by rintro ⟨-, -, h3⟩; omega), if_pos hcond]
        norm_num
    · -- α0 = 0：a0 = β0 = β* = c，条件量 1
      have hα0eq : α0 = 0 := by omega
      have hcond : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) := by
        left
        rw [ha0_eq, hα0eq, zero_mul, zero_add, hβeq, ← hceq]
      rw [if_neg (by rintro ⟨-, h1, -⟩; omega), if_pos hcond]
      norm_num

/-- `ℓ = 0` 直读（命题 3.6 的 `ℓ=0` 结算底件）：空后缀下 transient 与主类的真值。 -/
lemma f2_ell0 (b M R k a0 res res2 x' : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hres2 : res2 < k) (hx' : x' < M) :
    (inT b 0 M R k a0 res ↔ (res = a0 ∧ R = 0)) ∧
      (inT b 0 M R k a0 (b ^ x' * k + res2) ↔ (res2 = a0 ∧ x' = R)) := by
  have hb0 : 0 < b := by omega
  constructor
  · have h1 : res * b ^ 0 + 0 = res := by simp
    rw [← h1, mem_transient_iff]
    simp only [pow_zero, Nat.mul_one, add_zero, Nat.mod_eq_of_lt hres,
      Nat.div_eq_of_lt hres, chi_zero]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  · have hmod : (b ^ x' * k + res2) % k = res2 := by
      rw [show b ^ x' * k + res2 = k * b ^ x' + res2 by ring, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hres2]
    have hdiv : (b ^ x' * k + res2) / k = b ^ x' := by
      rw [show b ^ x' * k + res2 = k * b ^ x' + res2 by ring, Nat.mul_add_div hk,
        Nat.div_eq_of_lt hres2, add_zero]
    unfold inT
    rw [hmod, hdiv, chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']

/-- 异候选短层直读（`ℓ₀ ≥ 1`、同 β、短层 `u = 0`）：伴随商 `u₂ = D = μ*u1*b^(ℓ₀-1)`，
`len_b(D) = ℓ₀`、`padz(D) = ℓ₀ - 1`（`A = μ*u1` 一位非零，`z(A) = 0`）。
商公式由 `nc_displacement` 与 `u = ⌊V/k⌋ = 0`、`V = k*0 + V%k` 分解得。 -/
lemma f2_short_u2 (b k res ℓ₀ e μ : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hres : res < k) (hℓ₀ : 1 ≤ ℓ₀) (hμ : 1 ≤ μ)
    (hμu1 : 1 ≤ μ * (b / bPart b k) ∧ μ * (b / bPart b k) < b)
    (hu0 : (res * b ^ ℓ₀ + e) / k = 0) :
    (res + μ * (k / bPart b k)) * b ^ ℓ₀ + e =
      (res * b ^ ℓ₀ + e) + (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) * k ∧
      ((res + μ * (k / bPart b k)) * b ^ ℓ₀ + e) / k = μ * (b / bPart b k) * b ^ (ℓ₀ - 1) ∧
      padz b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) = 0 ∧
      (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length = ℓ₀ := by
  have hb0 : 0 < b := by omega
  have hdisp := nc_displacement b k 0 ℓ₀ μ res e hb hk hbk hgcd hB (by omega)
  simp only [Nat.zero_add, Nat.sub_zero, pow_zero, Nat.mul_one] at hdisp
  refine ⟨hdisp, ?_, ?_, ?_⟩
  · -- 商：V₂ = V + D*k，V = k*0 + V%k，V%k < k ⇒ V₂/k = D
    rw [hdisp]
    have hdecomp : res * b ^ ℓ₀ + e = k * 0 + (res * b ^ ℓ₀ + e) % k := by
      have h := Nat.div_add_mod (res * b ^ ℓ₀ + e) k
      rw [hu0] at h
      omega
    have hmodlt : (res * b ^ ℓ₀ + e) % k < k := Nat.mod_lt _ hk
    rw [hdecomp]
    rw [show k * 0 + (res * b ^ ℓ₀ + e) % k +
        (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) * k =
        k * (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) + (res * b ^ ℓ₀ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  · -- padz(D)：D = A*b^(ℓ₀-1)+0，`nc_padz_block_aux` 给 padz = padz A + 0 - 0 = 0？
    -- A 一位非零 padz A = 0；D 的 digits 尾部 (ℓ₀-1) 个零不计入 padz 定义的 -len：
    -- len(D) = ℓ₀，count0(D) = ℓ₀-1 ⇒ padz = (ℓ₀-1)+1-ℓ₀ = 0。更正：下条 len 一并算。
    have hA1 : (1 : ℕ) ≤ μ * (b / bPart b k) := hμu1.1
    have hAlt : μ * (b / bPart b k) < b := hμu1.2
    have hpadzA : padz b (μ * (b / bPart b k)) = 0 := by
      unfold padz
      rw [Nat.digits_of_lt b _ (by omega) hAlt]
      simp [show μ * (b / bPart b k) ≠ 0 by omega]
    have h := nc_padz_block_aux b (μ * (b / bPart b k)) 0 (ℓ₀ - 1) hb hA1
      (by exact pow_pos hb0 _)
    rw [show μ * (b / bPart b k) * b ^ (ℓ₀ - 1) + 0 = μ * (b / bPart b k) * b ^ (ℓ₀ - 1) by ring] at h
    rw [h, hpadzA]
    -- count0(0)=0、len(0)=0：此处目标已由上步闭合为 padz A 形，余下直算
    have hlenD : (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length = ℓ₀ := by
      have h2 := len_block_eq b (μ * (b / bPart b k)) 0 (ℓ₀ - 1) hb hA1 (by exact pow_pos hb0 _)
      rw [show μ * (b / bPart b k) * b ^ (ℓ₀ - 1) + 0 =
          μ * (b / bPart b k) * b ^ (ℓ₀ - 1) by ring] at h2
      have hlenA : (Nat.digits b (μ * (b / bPart b k))).length = 1 := by
        have h1 : (Nat.digits b (μ * (b / bPart b k))).length ≤ 1 :=
          (Nat.digits_length_le_iff (by omega) _).mpr (by simpa using hAlt)
        have h2' : 1 ≤ (Nat.digits b (μ * (b / bPart b k))).length := by
          have hne : (Nat.digits b (μ * (b / bPart b k))).length ≠ 0 := by
            intro h0
            have hnil : Nat.digits b (μ * (b / bPart b k)) = [] :=
              List.length_eq_zero_iff.mp h0
            rw [Nat.digits_eq_nil_iff_eq_zero] at hnil
            omega
          omega
        omega
      rw [hlenA] at h2
      omega
    have hcountD : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).count 0 : ℤ) =
        (ℓ₀ : ℤ) - 1 := by
      have hdig := Nat.digits_append_zeroes_append_digits (b := b)
        (k := ℓ₀ - 1 - 0) (m := μ * (b / bPart b k)) (n := 0) (by omega) hA1
      simp only [Nat.digits_zero, List.length_nil, Nat.sub_zero] at hdig
      have hKA : μ * (b / bPart b k) * b ^ (ℓ₀ - 1) =
          0 + b ^ (ℓ₀ - 1) * (μ * (b / bPart b k)) := by ring
      have hdig' : Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) =
          List.replicate (ℓ₀ - 1) 0 ++ Nat.digits b (μ * (b / bPart b k)) := by
        rw [hKA]
        have h2 : ([] ++ List.replicate (ℓ₀ - 1) 0 ++
            Nat.digits b (μ * (b / bPart b k))) =
            Nat.digits b (0 + b ^ (0 + (ℓ₀ - 1)) * (μ * (b / bPart b k))) := hdig
        simp only [List.nil_append, Nat.zero_add] at h2
        have h3 : Nat.digits b (b ^ (ℓ₀ - 1) * (μ * (b / bPart b k))) =
            List.replicate (ℓ₀ - 1) 0 ++ Nat.digits b (μ * (b / bPart b k)) := h2.symm
        have h4 : (0 + b ^ (ℓ₀ - 1) * (μ * (b / bPart b k))) =
            b ^ (ℓ₀ - 1) * (μ * (b / bPart b k)) := by ring
        rw [h4]
        exact h3
      rw [hdig']
      simp only [List.count_append, List.count_replicate_self, List.length_append,
        List.length_replicate]
      have hcountA : (Nat.digits b (μ * (b / bPart b k))).count 0 = 0 := by
        rw [Nat.digits_of_lt b _ (by omega) hAlt]
        simp [show μ * (b / bPart b k) ≠ 0 by omega]
      rw [hcountA]
      simp only [Nat.cast_add, Nat.cast_zero, add_zero]
      have hcast : ((ℓ₀ - 1 : ℕ) : ℤ) = (ℓ₀ : ℤ) - 1 := by
        rw [Nat.cast_sub hℓ₀]
        simp
      rw [hcast]
    simp [Nat.digits_zero]
  · have hA1 : (1 : ℕ) ≤ μ * (b / bPart b k) := hμu1.1
    have hAlt : μ * (b / bPart b k) < b := hμu1.2
    have h2 := len_block_eq b (μ * (b / bPart b k)) 0 (ℓ₀ - 1) hb hA1 (by exact pow_pos hb0 _)
    rw [show μ * (b / bPart b k) * b ^ (ℓ₀ - 1) + 0 =
        μ * (b / bPart b k) * b ^ (ℓ₀ - 1) by ring] at h2
    have hlenA : (Nat.digits b (μ * (b / bPart b k))).length = 1 := by
      have h1 : (Nat.digits b (μ * (b / bPart b k))).length ≤ 1 :=
        (Nat.digits_length_le_iff (by omega) _).mpr (by simpa using hAlt)
      have h2' : 1 ≤ (Nat.digits b (μ * (b / bPart b k))).length := by
        have hne : (Nat.digits b (μ * (b / bPart b k))).length ≠ 0 := by
          intro h0
          have hnil : Nat.digits b (μ * (b / bPart b k)) = [] :=
            List.length_eq_zero_iff.mp h0
          rw [Nat.digits_eq_nil_iff_eq_zero] at hnil
          omega
        omega
      omega
    rw [hlenA] at h2
    omega

/-- ℤ 模差转换：`(a - R) % M = 0`、`0 ≤ R < M` 蕴 `a % M = R`（`a % M` 在 `[0,M)`）。
供同 res 判据必要性短层用，避免大证明内 nlinarith 超时。 -/
lemma f2_emod_sub_eq (a R M : ℤ) (hR : R < M) (hRge : 0 ≤ R) (hM : 0 < M)
    (h : (a - R) % M = 0) : a % M = R := by
  have hRmod : R % M = R := Int.emod_eq_of_lt hRge hR
  have h1 : (a % M - R) % M = 0 := by
    have h2 : (a - R) % M = ((a % M) - (R % M)) % M := Int.sub_emod a R M
    rw [hRmod] at h2
    rw [← h2]
    exact h
  have hlt1 : 0 ≤ a % M := Int.emod_nonneg _ (by omega)
  have hlt2 : a % M < M := Int.emod_lt_of_pos _ hM
  have hdvd : M ∣ (a % M - R) := Int.dvd_iff_emod_eq_zero.mpr h1
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcle : c ≤ -1 := by omega
      have hle : M * c ≤ -M := by nlinarith [hM]
      omega
    · have hcge : 1 ≤ c := by omega
      have hge : M ≤ M * c := by nlinarith [hM]
      omega
  rw [hc0] at hc
  simp at hc
  omega

/-- 同 res 层判据（`nc_merge_same_res` 的 Aux 版，签名与 Base2 逐字相同）。
长层 `ℓ > s` 由 `tier_block_exists` 块给出 `x ≡ -s` 必要性，
短层 `ℓ ≤ s` 由 `f2_short` 给阻挡判据；充分性长短层分别由 `f2_long`/`f2_short`。 -/
lemma f2_merge_same_res (b M R k a0 res x s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hx : x < M)
    (htier : (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1))
    (hL : 2 ≤ (Nat.digits b k).length) :
    (qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res) ↔
      ((x : ℤ) + (s : ℤ)) % (M : ℤ) = 0 ∧
        ¬ ∃ ℓ : ℕ, ℓ < s ∧ a0 / b ^ ℓ = res ∧
          ((if R = 0 then ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
            else ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ht1, ht2⟩ := htier
  have hchix : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  constructor
  · intro hq
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
    -- 长层必要性：tier_block 命中点 ρ=R 给 (x + s) % M = 0
    obtain ⟨ℓ, hℓs, -, -, hhit⟩ :=
      tier_block_exists b M R k a0 res s hb hM hR hk ha0 hres.2 ht1 ht2
    obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hhit R hR
    have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
      rw [mem_transient_iff]
      exact ⟨hmod, by rw [hdiv]; exact hchi⟩
    have hmem2 := (hall ℓ e he).mp hmem1
    rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres.2 (pow_pos hb0 x) he,
      hdiv, hlen, hchix, hchi, show ℓ - (ℓ - s) = s by omega] at hmem2
    obtain ⟨-, hacc⟩ := hmem2
    have hxsN : (x + s) % M = 0 := by
      have h1 : (x + R + s) % M = R := hacc
      have h2 := mod_eq_zero_of_add_eq hR h1
      exact h2
    have hxsZ : ((x : ℤ) + (s : ℤ)) % (M : ℤ) = 0 := by
      have h1 : (((x + s) % M : ℕ) : ℤ) = ((x : ℤ) + (s : ℤ)) % (M : ℤ) := by
        simp only [Int.natCast_mod, Nat.cast_add]
      rw [hxsN] at h1
      simpa using h1.symm
    refine ⟨hxsZ, ?_⟩
    rintro ⟨ℓ₀, hℓ₀s, hdivℓ₀, hblk⟩
    -- 短层 ℓ₀ < s：命中 e₀ = a0 - res*b^ℓ₀（V = a0，u = 0）
    have hle0 : res * b ^ ℓ₀ ≤ a0 := by
      rw [← hdivℓ₀]; exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
    have hlt0 : a0 < (res + 1) * b ^ ℓ₀ := by
      have h1 : a0 / b ^ ℓ₀ < res + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 ℓ₀)).mp h1
    have he0 : a0 - res * b ^ ℓ₀ < b ^ ℓ₀ := by
      have e : (res + 1) * b ^ ℓ₀ = res * b ^ ℓ₀ + b ^ ℓ₀ := by ring
      omega
    have hV : res * b ^ ℓ₀ + (a0 - res * b ^ ℓ₀) = a0 := by omega
    have hsh : (res + 1) * b ^ ℓ₀ ≤ k :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hℓ₀s.le)) ht1
    obtain ⟨hT, hMn⟩ := f2_short b M R k a0 res x ℓ₀ (a0 - res * b ^ ℓ₀)
      hb hk hres.2 hsh he0 hx
    have h3 := hall ℓ₀ _ he0
    rw [hT, hMn] at h3
    -- h3 : (V=a0 ∧ R=0) ↔ (V=a0 ∧ (ℓ₀+x)%M=R)，V=a0 成立
    have hiff : (R = 0 ↔ (ℓ₀ + x) % M = R) := by
      constructor
      · intro hR0
        exact (h3.mp ⟨hV, hR0⟩).2
      · intro h2
        exact (h3.mpr ⟨hV, h2⟩).2
    -- hxsZ 给 (ℓ₀+x)%M=R 的 ℤ⇔：(ℓ₀-s)%M 与 R 的关系（b2_shift_iff 型）
    have hshift : (((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) = (R : ℤ)) ↔ (ℓ₀ + x) % M = R := by
      have hxsN' : (x + s) % M = 0 := hxsN
      obtain ⟨c, hc⟩ : M ∣ x + s := Nat.dvd_of_mod_eq_zero hxsN'
      have h1 : ((ℓ₀ + x : ℕ) : ℤ) = ((ℓ₀ : ℤ) - (s : ℤ)) + (M : ℤ) * (c : ℤ) := by
        have h0 : ((x + s : ℕ) : ℤ) = ((M * c : ℕ) : ℤ) := by rw [hc]
        push_cast at h0 ⊢
        linarith
      have h2 : (((ℓ₀ + x) % M : ℕ) : ℤ) = ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) := by
        rw [Int.natCast_mod, h1, Int.add_mul_emod_self_left]
      constructor
      · intro h
        have h3' : (((ℓ₀ + x) % M : ℕ) : ℤ) = (R : ℤ) := by rw [h2, h]
        exact_mod_cast h3'
      · intro h
        have h3' : (((ℓ₀ + x) % M : ℕ) : ℤ) = (R : ℤ) := by exact_mod_cast h
        rw [h2] at h3'
        exact h3'
    by_cases hR0 : R = 0
    · subst hR0
      simp only [↓reduceIte] at hblk
      have h2 : (ℓ₀ + x) % M = 0 := (hiff.mp rfl)
      have h3 : ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) = (0 : ℤ) := hshift.mpr h2
      exact hblk h3
    · simp only [hR0, ↓reduceIte] at hblk
      have h1 : (ℓ₀ + x) % M ≠ R := by
        intro h2
        have h3 : R = 0 := (hiff.mpr h2)
        exact hR0 h3
      have hblk2 : ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) = (R : ℤ) :=
        f2_emod_sub_eq ((ℓ₀ : ℤ) - (s : ℤ)) (R : ℤ) (M : ℤ)
          (by exact_mod_cast hR) (by exact_mod_cast Nat.zero_le R)
          (by exact_mod_cast (by omega : 0 < M)) hblk
      exact h1 (hshift.mp hblk2)
  · rintro ⟨hxsZ, hnoblk⟩
    have hxsN : (x + s) % M = 0 := by
      have h1 : (((x + s) % M : ℕ) : ℤ) = ((x : ℤ) + (s : ℤ)) % (M : ℤ) := by
        rw [Int.natCast_mod]
        push_cast
        ring_nf
      rw [hxsZ] at h1
      have h2 : ((0 : ℤ)) = (((x + s) % M : ℕ) : ℤ) := h1.symm
      have h3 : ((x + s) % M : ℕ) = 0 := by exact_mod_cast h2.symm
      exact h3
    rw [qT_eq_iff b 0 M R k a0 _ _ hb]
    intro ℓ e he
    rcases Nat.lt_or_ge s ℓ with hlong | hshort
    · exact f2_long b M R k a0 res s x ℓ e hb hM0 hk ha0 hres.2 ht1 ht2 hxsN hx hlong he
    · have hsh : (res + 1) * b ^ ℓ ≤ k :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hshort)) ht1
      obtain ⟨hT, hMn⟩ := f2_short b M R k a0 res x ℓ e hb hk hres.2 hsh he hx
      rw [hT, hMn]
      by_cases hℓeq : ℓ = s
      · subst hℓeq
        have hRL : (R = 0 ↔ (ℓ + x) % M = R) := by
          rw [Nat.add_comm ℓ x, hxsN]
          constructor
          · intro hR0; rw [hR0]
          · intro h2
            have h3 : (0 : ℕ) = R := h2
            omega
        constructor
        · rintro ⟨hV, hR0⟩
          exact ⟨hV, (hRL.mp hR0)⟩
        · rintro ⟨hV, h2⟩
          exact ⟨hV, (hRL.mpr h2)⟩
      · have hℓs : ℓ < s := by omega
        have hkey : res * b ^ ℓ + e = a0 → (R = 0 ↔ (ℓ + x) % M = R) := by
          intro hV
          have hdivℓ : a0 / b ^ ℓ = res := by
            have hpos : 0 < b ^ ℓ := pow_pos hb0 ℓ
            rw [← hV, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
              Nat.div_eq_of_lt he, Nat.zero_add]
          by_contra hne
          apply hnoblk
          refine ⟨ℓ, hℓs, hdivℓ, ?_⟩
          have hshift : (((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) = (R : ℤ)) ↔ (ℓ + x) % M = R := by
            obtain ⟨c, hc⟩ : M ∣ x + s := Nat.dvd_of_mod_eq_zero hxsN
            have h1 : ((ℓ + x : ℕ) : ℤ) = ((ℓ : ℤ) - (s : ℤ)) + (M : ℤ) * (c : ℤ) := by
              have h0 : ((x + s : ℕ) : ℤ) = ((M * c : ℕ) : ℤ) := by rw [hc]
              push_cast at h0 ⊢
              linarith
            have h2 : (((ℓ + x) % M : ℕ) : ℤ) = ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) := by
              rw [Int.natCast_mod, h1, Int.add_mul_emod_self_left]
            constructor
            · intro h
              have h3' : (((ℓ + x) % M : ℕ) : ℤ) = (R : ℤ) := by rw [h2, h]
              exact_mod_cast h3'
            · intro h
              have h3' : (((ℓ + x) % M : ℕ) : ℤ) = (R : ℤ) := by exact_mod_cast h
              rw [h2] at h3'
              exact h3'
          by_cases hR0 : R = 0
          · subst hR0
            simp only [↓reduceIte]
            intro heq
            have h2 : (ℓ + x) % M = 0 := hshift.mp (by exact_mod_cast heq)
            exact hne ⟨fun _ => h2, fun _ => rfl⟩
          · simp only [hR0, ↓reduceIte]
            have h2 : (ℓ + x) % M = R := by
              by_contra hh
              exact hne ⟨fun h => (hR0 h).elim, fun h2' => (hh h2').elim⟩
            have hmodeq : ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) = (R : ℤ) := hshift.mpr h2
            have hsub : ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0 := by
              rw [Int.sub_emod, hmodeq]
              simp
            exact hsub
        constructor
        · rintro ⟨hV, hR0⟩
          exact ⟨hV, (hkey hV).mp hR0⟩
        · rintro ⟨hV, h2⟩
          exact ⟨hV, (hkey hV).mpr h2⟩

/-- 无档同 res 不可兼（`nc_no_tier_same_res_ne` 的 Aux 版，签名与 Base2 逐字相同）。
由 `stairH_none_iff_prefix` 得 `res = k/b^t0`，`eKLow_spec` 给两带端点
`res*b^t0 < k < (res+1)*b^t0`，`pp_band_exists` 两带命中点分别给
`(x + t0) % M = 0` 与 `(x + t0 - 1) % M = 0`，两式不可兼（M ≥ 2）。 -/
lemma f2_no_tier_same_res_ne (b M R k a0 res x : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hx : x < M)
    (hstair : stairH b res k = none) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x * k + res) := by
  intro hq
  have hb0 : 0 < b := by omega
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  obtain ⟨t, ht1, htL, hreq⟩ :=
    (stairH_none_iff_prefix b k res hb hbk hres.1 hres.2).mp hstair
  set t0 := eKLow b k res with ht0def
  obtain ⟨hlo, hhi⟩ := eKLow_spec b k res hb hres.1 hres.2
  -- t0 = t（前缀指数唯一）：res = k/b^t 给 bracket res*b^t ≤ k < (res+1)*b^t
  -- 与 hlo/hhi 的 res*b^t0 < k ≤ res*b^(t0+1) 比，只需 res*b^t < k 的严格端：
  -- res*b^t = (k/b^t)*b^t ≤ k 且等号蕴 b^t ∣ k，与 ¬b∣k（t≥1）矛盾，故 res*b^t < k。
  have ht0eq : t0 = t := by
    have hpow1 : res * b ^ t ≤ k := by
      rw [hreq]; exact Nat.div_mul_le_self k (b ^ t)
    have hpow1lt : res * b ^ t < k := by
      rcases eq_or_lt_of_le hpow1 with heq | hlt
      · exfalso
        have hdvd : b ^ t ∣ k := by
          refine ⟨res, ?_⟩
          rw [← heq]
          ring
        have hb_dvd : b ∣ k := by
          obtain ⟨s', rfl⟩ : ∃ s', t = s' + 1 := ⟨t - 1, by omega⟩
          rw [pow_succ] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          exact ⟨q * b ^ s', by rw [hq]; ring⟩
        exact hbk hb_dvd
      · exact hlt
    have hpow2 : k ≤ res * b ^ (t + 1) := by
      have h1 : k < (res + 1) * b ^ t := by
        rw [hreq]
        exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 t)).mp (Nat.lt_succ_self _)
      have h2 : (res + 1) * b ^ t = res * b ^ t + b ^ t := by ring
      have h3 : res * b ^ (t + 1) = res * b ^ t * b := by rw [pow_succ]; ring
      have hres1 : 1 ≤ res := hres.1
      -- (res+1)*b^t ≤ res*b^(t+1) ⟺ b^t ≤ res*b^t*(b-1)，res≥1、b≥2 成立
      have h4 : (res + 1) * b ^ t ≤ res * b ^ (t + 1) := by
        rw [h2, h3]
        have h5 : b ^ t ≤ res * b ^ t := by
          calc b ^ t = 1 * b ^ t := (Nat.one_mul _).symm
            _ ≤ res * b ^ t := Nat.mul_le_mul_right _ hres1
        have h6 : res * b ^ t + b ^ t ≤ res * b ^ t + res * b ^ t := by omega
        have h7 : res * b ^ t + res * b ^ t ≤ res * b ^ t * b := by
          have e : res * b ^ t + res * b ^ t = 2 * (res * b ^ t) := by ring
          rw [e]
          have hb2 : (res * b ^ t) * 2 ≤ (res * b ^ t) * b :=
            Nat.mul_le_mul_left _ hb
          have e2 : (res * b ^ t) * 2 = 2 * (res * b ^ t) := by ring
          omega
        omega
      omega
    exact (aux_eKLow_eq_of_spec b k res t hb hres.1 hres.2 hpow1lt hpow2).symm
  have hchix : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have hplt : k < (res + 1) * b ^ t0 := by
    rw [ht0eq, hreq]
    exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 t)).mp (Nat.lt_succ_self _)
  obtain ⟨ℓ, hℓt, -, -, hA, hB⟩ :=
    pp_band_exists b M k a0 res t0 hb hM hk ha0 hres.2 hres.1 hlo hplt
  by_cases hxt : (x + t0) % M = 0
  · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hB R hR
    have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
      rw [mem_transient_iff]
      exact ⟨hmod, by rw [hdiv]; exact hchi⟩
    have hmem2 := (hall ℓ e he).mp hmem1
    rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres.2 (pow_pos hb0 x) he,
      hdiv, hlen, hchix, hchi] at hmem2
    obtain ⟨-, hacc⟩ := hmem2
    rw [show ℓ - (ℓ - t0 + 1) = t0 - 1 by omega] at hacc
    have ht0pos : 1 ≤ t0 := by omega
    obtain ⟨c, hc⟩ : M ∣ x + t0 := Nat.dvd_of_mod_eq_zero hxt
    have hS : (x + R + t0) % M = R := by
      rw [show x + R + t0 = R + M * c by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hR]
    have hpred : (x + R + t0 - 1) % M ≠ R :=
      mod_pred_ne hM hR hS (by omega)
    apply hpred
    rw [show x + R + t0 - 1 = x + R + (t0 - 1) by omega]
    exact hacc
  · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hA R hR
    have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
      rw [mem_transient_iff]
      exact ⟨hmod, by rw [hdiv]; exact hchi⟩
    have hmem2 := (hall ℓ e he).mp hmem1
    rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres.2 (pow_pos hb0 x) he,
      hdiv, hlen, hchix, hchi] at hmem2
    obtain ⟨-, hacc⟩ := hmem2
    rw [show ℓ - (ℓ - t0) = t0 by omega] at hacc
    exact hxt (mod_eq_zero_of_add_eq hR hacc)

/-- 命题 3.3（`nc_fail_zero` 的 Aux 版）：`τ₀` 与同 β=0 主类可分。
同 β 主类 `res' = α*K0`（α = res'/K0）分两支：
α = 0（res' = 0）由全零后缀逐 ℓ 区分（GenM `b2_fail_zero_main` 型）；
α ≥ 1 由 `nc_beta_separate` 先排除 β≠0（此处 res'=0 故 α 分支内）；
余由 `f2_ell0` 与零后缀扫描。实际陈述只要求 res=0 支与 (0,x) 支，
经 `qT_eq_iff` + `mem_transient_iff`/`mem_main_iff` 在 ℓ 扫描下直读。 -/
lemma f2_fail_zero (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    ∀ N : ℕ, piZ b M k N ≠ (0, true, 0) ∨ True →
      qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ 0 * k + 0) ∧
      ∀ x : ℕ, x < M → qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ x * k + 0) := by
  intro N _
  have hb0 : 0 < b := by omega
  have hmain : ∀ x : ℕ, x < M → qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ x * k + 0) := by
    intro x hx hq
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
    have hT0 : (if R = 0 then 1 else R) < M := by split_ifs <;> omega
    obtain ⟨c, hc⟩ := exists_add_mod_eq M x (if R = 0 then 1 else R) hT0
    have hℓmod : (x + (c + M * (a0 + 1))) % M = (if R = 0 then 1 else R) := by
      rw [← Nat.add_assoc, Nat.add_mul_mod_self_left, hc]
    have hbig : a0 < b ^ (c + M * (a0 + 1)) := by
      have h1 : a0 < c + M * (a0 + 1) := by
        have h2 : a0 + 1 ≤ M * (a0 + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact lt_trans h1 (Nat.lt_pow_self (by omega))
    have h := hall (c + M * (a0 + 1)) a0 hbig
    rw [mem_main_iff b M R k a0 0 (b ^ x) _ a0 hb hk hk (pow_pos hb0 x) hbig] at h
    simp only [inT, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt ha0, Nat.div_eq_of_lt ha0,
      chi_zero, Nat.digits_zero, List.length_nil, Nat.sub_zero, Nat.add_zero,
      chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx, true_and] at h
    by_cases hR0 : R = 0
    · subst hR0
      simp only [ite_true] at hℓmod
      have h3 := h.mp rfl
      omega
    · simp only [hR0, ite_false] at hℓmod
      exact hR0 (h.mpr hℓmod).symm
  exact ⟨hmain 0 (by omega), hmain⟩

/-- ℤ 桥：`chi u + (ℓ - len u)` 的模 M 与 `padz_{ℓ}(u) = count0(u) + ℓ - len(u)` 模 M 同。
供命题 3.6 长层差分把 ℕ 成员条件译到 ℤ padz 差分。 -/
lemma f2_chi_padz (b M ℓ u : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hu : u < b ^ ℓ) :
    (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) := by
  have hlenle : (Nat.digits b u).length ≤ ℓ :=
    (Nat.digits_length_le_iff (by omega) u).mpr hu
  have hsub : (((ℓ - (Nat.digits b u).length) : ℕ) : ℤ) =
      (ℓ : ℤ) - ((Nat.digits b u).length : ℤ) := Nat.cast_sub hlenle
  have hcast0 : ((chi b 0 M u : ℕ) : ℤ) = ((Nat.digits b u).count 0 : ℤ) % (M : ℤ) := by
    unfold chi
    rw [Int.natCast_mod]
  have hleft : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) : ℕ) : ℤ) % (M : ℤ) := by
    rw [Int.natCast_mod]
  rw [hleft]
  push_cast [hsub, hcast0]
  have hcong : (((Nat.digits b u).count 0 : ℤ) % (M : ℤ) +
        ((ℓ : ℤ) - ((Nat.digits b u).length : ℤ))) % (M : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) := by
    have h1 : (((Nat.digits b u).count 0 : ℤ) % (M : ℤ)) ≡
        ((Nat.digits b u).count 0 : ℤ) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨((Nat.digits b u).count 0 : ℤ) / (M : ℤ), by
        have h : (M : ℤ) * (((Nat.digits b u).count 0 : ℤ) / (M : ℤ)) +
            ((Nat.digits b u).count 0 : ℤ) % (M : ℤ) =
            ((Nat.digits b u).count 0 : ℤ) := Int.mul_ediv_add_emod _ _
        omega⟩
    have h2 := Int.ModEq.add h1 (Int.ModEq.refl ((ℓ : ℤ) - ((Nat.digits b u).length : ℤ)))
    show (((Nat.digits b u).count 0 : ℤ) % (M : ℤ) +
          ((ℓ : ℤ) - ((Nat.digits b u).length : ℤ))) % (M : ℤ) =
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ)
    rw [Int.ModEq] at h2
    have e : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
        (((Nat.digits b u).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b u).length : ℤ))) := by ring
    rw [e]
    exact h2
  exact hcong

/-- 同 β 异候选的商位移（`h = 0` 特化 `nc_displacement`）：
`res2 = res + μ*K0`、`ℓ ≥ 1` 时 `V₂ = V + D*k`，`D = μ*u1*b^(ℓ-1)`，
命中时 `u₂ = u + D`（同余数分解无取整余项）。 -/
lemma f2_disp_div (b k res ℓ e μ : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hℓ : 1 ≤ ℓ) :
    (res + μ * (k / bPart b k)) * b ^ ℓ + e =
      (res * b ^ ℓ + e) + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k := by
  have h := nc_displacement b k 0 ℓ μ res e hb hk hbk hgcd hB (by omega)
  simpa using h

/-- `padz` 单步差分（`μ*u1` 一位非零、前导零支）：`u < b^(ℓ-1)` 时
`padz(u + A*b^(ℓ-1)) - padz(u) = z(A) - len_b(A) = -1`（`A` 一位非零）。
由 `nc_padz_shift` 直算（`A` 一位数 `count0 = 0`、`len = 1`）。 -/
lemma f2_padz_diff_one (b u ℓ A : ℕ) (hb : 2 ≤ b) (hA1 : 1 ≤ A) (hAlt : A < b)
    (hu : u < b ^ (ℓ - 1)) :
    padz b (u + A * b ^ (ℓ - 1)) - padz b u = (-1 : ℤ) := by
  have h := nc_padz_shift b u (ℓ - 1) A hb hu hA1
  rw [Nat.digits_of_lt b A (by omega) hAlt] at h
  simp only [List.count_cons, List.length_cons, List.count_nil] at h
  have hne : A ≠ 0 := by omega
  simp [hne] at h
  exact h

/-- 一位数 padz 为 0（`1 ≤ A < b`）：`padz A = 0`。 -/
lemma f2_padz_one_digit (b A : ℕ) (hb : 2 ≤ b) (hA1 : 1 ≤ A) (hAlt : A < b) :
    padz b A = 0 := by
  unfold padz
  rw [Nat.digits_of_lt b A (by omega) hAlt]
  simp [show A ≠ 0 by omega]

/-- `padz_ℓ` 的 ℤ 差分恒等式：`padz(u+A*b^(ℓ-1)) + ℓ - len(u+A*b^(ℓ-1))`
减去 `padz(u) + ℓ - len(u)` 等于 `(count0 A - len A) + (len(u) - len(u2))` 形；
前导零支 `len(u2) - len(u) = len A + (ℓ-1) - len(u)`（`len_block_eq`），
故差分 `= count0 A - len A - (len A + ℓ - 1 - len u) + (ℓ - len u)` 的无进位值
由调用方按带定位代入。本条只交 `nc_padz_shift` 形与 `len_block_eq` 形。 -/
lemma f2_padz_shift_len (b u ℓ A : ℕ) (hb : 2 ≤ b) (hA1 : 1 ≤ A)
    (hu : u < b ^ (ℓ - 1)) :
    (Nat.digits b (u + A * b ^ (ℓ - 1))).length = (Nat.digits b A).length + (ℓ - 1) := by
  have h := len_block_eq b A u (ℓ - 1) hb hA1 hu
  rwa [show A * b ^ (ℓ - 1) + u = u + A * b ^ (ℓ - 1) by ring] at h

/-- 有档 `s≥1`、向上 μ 的长层位移差（命题 3.6(a)/(b) 支长层）：`res₂=res+μ*K0`
（`1≤μ<B`、`res₂<k`），`τ_res` 与 `(res₂,x')` 同类 ⟹ `x'≡1-s [MOD M]`（ℤ 形）。
tier_block 命中点 `ρ=R` 处 `τ` 侧真、主类侧成员条件经 `f2_chi_padz` 化 ℤ，
`f2_padz_diff_one` 给 `δ=-1`（`u<b^(ℓ-1)` 前导零支）、`d=s`。 -/
lemma f2_disp_sge1_long (b M R k a0 res res2 x' s μ : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht1 : (res + 1) * b ^ s ≤ k) (ht2 : k ≤ res * b ^ (s + 1)) (hs1 : 1 ≤ s)
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k)
    (hq : qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) :
    ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0 := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ℓ, hℓs, -, -,
    hhit⟩ := tier_block_exists b M R k a0 res s hb hM hR hk ha0 hres ht1 ht2
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hhit R hR
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
    rw [mem_transient_iff]
    exact ⟨hmod, by rw [hdiv]; exact hchi⟩
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  -- 同余数：f2_mod_same 给 (res₂*b^ℓ+e)%k = (res*b^ℓ+e)%k = a0
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
    f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB (by omega) hcong
  -- 商位移：u₂ = u + D（f2_disp_div + 同余数分解）
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hℓ1 : 1 ≤ ℓ := by omega
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      rw [← hdiv]; exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  -- u < b^(ℓ-1)：len u = ℓ-s ≤ ℓ-1 ⇒ u < b^(ℓ-1)（digits_length_le_iff，s≥1）
  have hult : u < b ^ (ℓ - 1) := by
    have hlenle : (Nat.digits b u).length ≤ ℓ - 1 := by omega
    exact (Nat.digits_length_le_iff (show 1 < b by omega) u).mp hlenle
  -- μ*u1 一位非零：1 ≤ μ*u1 < b（μ<B、u1=b/B）
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) := by
      apply Nat.mul_lt_mul_right (by omega : 0 < b / bPart b k) |>.mpr hμB
    omega
  -- 主类侧成员条件化 ℤ：chi(b^x') + padz_ℓ(u₂) ≡ R；τ 侧 chi(u)=R
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hu2lt : u2 < b ^ ℓ := by
    rw [hu2def, Nat.div_lt_iff_lt_mul hk]
    have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
      have e : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
      rw [Nat.mul_comm (b ^ ℓ) k]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- ℤ 化：hacc2 的 ℕ 式 ((x' + chi u2 + (ℓ-len u2))%M = R) 转 padz_ℓ(u₂) 形
  have hult2 : u < b ^ ℓ := lt_trans hult (Nat.pow_lt_pow_right hb (by omega))
  have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u2 hb hM0 hu2lt
  have hacc2Z : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
    rw [hchix'] at hacc2
    have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc2
    rw [Int.natCast_mod] at hcast
    push_cast at hcast
    have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
    have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
      rw [hchiZ, Int.emod_emod]
    have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
        ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
          (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
        Int.add_emod]
      congr 2
      rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
    rw [hsplit, hx'mod, hmod_emod] at hcast
    rw [Int.add_emod, hx'mod]
    exact hcast
  -- τ 侧：chi u = R 给 padz_ℓ(u) ≡ R（mod M）
  have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u hb hM0 hult2
  -- τ 侧 ℤ 化：count0(u)+ℓ-len(u) ≡ chi(u) + s = R + s
  have htauZ : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u).length : ℤ)) % (M : ℤ) = ((R : ℤ) + (s : ℤ)) % (M : ℤ) := by
    rw [← hchiZ1]
    have hd : ℓ - (Nat.digits b u).length = s := by omega
    rw [hchi, hd, Int.natCast_mod]
    push_cast
    ring_nf
  -- δ：padz(u₂) - padz(u) = -1（f2_padz_diff_one，前导零支 u<b^(ℓ-1)）
  have hδ : padz b u2 - padz b u = (-1 : ℤ) := by
    rw [hu2eq]
    exact f2_padz_diff_one b u ℓ (μ * (b / bPart b k)) hb hA1 hAlt hult
  -- padz 展开：(count0(u₂)-count0(u)) - (len u₂-len u) = δ
  have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = (-1 : ℤ) := by
    unfold padz at hδ
    linarith [hδ]
  -- 合并：hacc2Z 与 htauZ 模 M 相减给 (x'+s-1)%M = 0
  have hMne : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM0
  -- ModEq 三行收尾：X ≡ R、Y ≡ R+s、X-Y = x'-1 ⟹ x'-1 ≡ -s ⟹ x'+s-1 ≡ 0
  have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have h1 : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact hacc2Z
  have h2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u).length : ℤ)) ≡ ((R : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] := htauZ
  have h3 := Int.ModEq.sub h1 h2
  have heq : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
      (x' : ℤ) - 1 := by linarith [hδ']
  rw [heq] at h3
  have h4 := Int.ModEq.add_right ((s : ℤ)) h3
  have e5 : (R : ℤ) - ((R : ℤ) + (s : ℤ)) + (s : ℤ) = 0 := by ring
  rw [e5] at h4
  have e6 : ((x' : ℤ) - 1) + (s : ℤ) = ((x' : ℤ) + (s : ℤ) - 1) := by ring
  rw [e6] at h4
  exact h4

/-- 最高位支 padz 差（命题 3.6 s=0 向上长层）：`u = q*b^(ℓ-1)+w`（`q` 一位非零、
`w<b^(ℓ-1)`）、`u₂=u+A*b^(ℓ-1)`（`A` 一位、`q+A<b` 无进位）时 `padz(u₂)-padz(u)=0`
（`nc_padz_block_aux` 两次，`padz(q)=padz(q+A)=0` 一位非零）。 -/
lemma f2_padz_top_zero (b u ℓ A q w : ℕ) (hb : 2 ≤ b) (hℓ : 1 ≤ ℓ)
    (hu : u = q * b ^ (ℓ - 1) + w) (hw : w < b ^ (ℓ - 1))
    (hq1 : 1 ≤ q) (hqA : q + A < b) (hA1 : 1 ≤ A) :
    padz b (u + A * b ^ (ℓ - 1)) - padz b u = 0 := by
  have hu2 : u + A * b ^ (ℓ - 1) = (q + A) * b ^ (ℓ - 1) + w := by
    rw [hu]; ring
  rw [hu2, hu]
  rw [nc_padz_block_aux b (q + A) w (ℓ - 1) hb (by omega) hw,
    nc_padz_block_aux b q w (ℓ - 1) hb hq1 hw]
  have hp1 : padz b (q + A) = 0 := by
    unfold padz
    rw [Nat.digits_of_lt b _ (by omega) hqA]
    have hne : q + A ≠ 0 := by omega
    rw [List.count_singleton]
    simp only [beq_iff_eq, hne, ↓reduceIte]
    simp
  have hp2 : padz b q = 0 := by
    unfold padz
    have hqlt : q < b := by omega
    rw [Nat.digits_of_lt b _ (by omega) hqlt]
    have hne : q ≠ 0 := by omega
    rw [List.count_singleton]
    simp only [beq_iff_eq, hne, ↓reduceIte]
    simp
  rw [hp1, hp2]
  simp

/-- 有档 `s=0`、向上 μ 的长层位移差（命题 3.6(a) 支 s=0 段）：`τ_res` 与 `(res₂,x')`
同类 ⟹ `(x':ℤ)%(M:ℤ) = 0`（即 x'≡0）。`δ=0`（最高位支 `f2_padz_top_zero`）、`d=0`。
s=0 时 tier_block 给 `len u = ℓ`，`u₂<u<b^ℓ` 型上界由 `(res₂*b^ℓ+e)/k < b^ℓ` 给无进位：
`q = u/b^(ℓ-1) ≥ 1`（len=ℓ）、`q+A < b`（u₂<b^ℓ ⟹ 最高位 q+A ≤ b-1）。 -/
lemma f2_disp_s0_up_long (b M R k a0 res res2 x' μ : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht1 : (res + 1) * b ^ 0 ≤ k) (ht2 : k ≤ res * b ^ (0 + 1))
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k)
    (hq : qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) :
    (x' : ℤ) % (M : ℤ) = 0 := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ℓ, hℓs, -, -,
    hhit⟩ := tier_block_exists b M R k a0 res 0 hb hM hR hk ha0 hres ht1 ht2
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hhit R hR
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
    rw [mem_transient_iff]
    exact ⟨hmod, by rw [hdiv]; exact hchi⟩
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hℓ1 : 1 ≤ ℓ := by omega
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      rw [← hdiv]; exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) := by
      exact Nat.mul_lt_mul_right hu1pos |>.mpr hμB
    omega
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hu2lt : u2 < b ^ ℓ := by
    rw [hu2def, Nat.div_lt_iff_lt_mul hk]
    have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
      have e : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
      rw [Nat.mul_comm (b ^ ℓ) k]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- 最高位分解：q = u / b^(ℓ-1) ∈ [1,b)，w = u % b^(ℓ-1)，u₂ 最高位 q+A < b（u₂<b^ℓ）
  set q := u / b ^ (ℓ - 1) with hqdef
  set w := u % b ^ (ℓ - 1) with hwdef
  have hpowpos : 0 < b ^ (ℓ - 1) := pow_pos hb0 _
  have hudecomp : u = q * b ^ (ℓ - 1) + w := by
    have h := (Nat.div_add_mod u (b ^ (ℓ - 1))).symm
    rw [Nat.mul_comm] at h
    exact h
  have hwlt : w < b ^ (ℓ - 1) := Nat.mod_lt _ hpowpos
  have hq1 : 1 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le hpowpos]
    have h1 : b ^ (ℓ - 1) ≤ u := by
      have h2 : (Nat.digits b u).length = ℓ := by simpa using hlen
      have h4 : b ^ (ℓ - 1) ≤ u := by
        by_contra hc
        push_neg at hc
        have h5 : u < b ^ (ℓ - 1) := hc
        have h6 : (Nat.digits b u).length ≤ ℓ - 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr h5
        omega
      exact h4
    calc 1 * b ^ (ℓ - 1) = b ^ (ℓ - 1) := Nat.one_mul _
      _ ≤ u := h1
  have hqA : q + μ * (b / bPart b k) < b := by
    have h1 : u2 = (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) + w := by
      rw [hu2eq, hudecomp]; ring
    have h2 : (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) ≤ u2 := by
      rw [h1]; exact Nat.le_add_right _ _
    by_contra hc
    push_neg at hc
    have h3 : b * b ^ (ℓ - 1) ≤ (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) :=
      Nat.mul_le_mul_right _ hc
    have hpow : b * b ^ (ℓ - 1) = b ^ ℓ := by
      cases ℓ with
      | zero => omega
      | succ n => rw [pow_succ']; simp
    omega
  have hδ : padz b u2 - padz b u = 0 := by
    rw [hu2eq]
    exact f2_padz_top_zero b u ℓ (μ * (b / bPart b k)) q w hb hℓ1 hudecomp hwlt hq1 hqA hA1
  have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = 0 := by
    unfold padz at hδ
    linarith [hδ]
  -- ℤ 化同段一（hacc2Z/htauZ），δ=0 给 x'≡0
  have hult2 : u < b ^ ℓ := by
    have h1 : (Nat.digits b u).length = ℓ := by simpa using hlen
    exact (Nat.digits_length_le_iff (show 1 < b by omega) u).mp (by omega)
  have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u2 hb hM0 hu2lt
  have hacc2Z : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
    rw [hchix'] at hacc2
    have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc2
    rw [Int.natCast_mod] at hcast
    push_cast at hcast
    have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
    have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
      rw [hchiZ, Int.emod_emod]
    have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
        ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
          (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
        Int.add_emod]
      congr 2
      rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
    rw [hsplit, hx'mod, hmod_emod] at hcast
    rw [Int.add_emod, hx'mod]
    exact hcast
  have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u hb hM0 hult2
  have htauZ : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u).length : ℤ)) % (M : ℤ) = (R : ℤ) := by
    rw [← hchiZ1]
    have hd : ℓ - (Nat.digits b u).length = 0 := by
      have h1 : (Nat.digits b u).length = ℓ := by simpa using hlen
      omega
    rw [hchi, hd, Int.natCast_mod]
    push_cast
    simp only [add_zero]
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have h1 : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact hacc2Z
  have h2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact htauZ
  have h3 := Int.ModEq.sub h1 h2
  have heq : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
      (x' : ℤ) := by linarith [hδ']
  rw [heq] at h3
  have e5 : (R : ℤ) - (R : ℤ) = 0 := by ring
  rw [e5] at h3
  exact h3

/-- `res=c` 命中点带定位（命题 3.6(c) 支长层）：`c=k/b`（地板除，`b<k`）、`ℓ≥2`、
命中 `(c*b^ℓ+e)%k=a0`、商 `u=(c*b^ℓ+e)/k` 时 `len_b(u) ∈ {ℓ-1, ℓ}` 且上带 `u<2*b^(ℓ-1)`
（最高位数字为 1）。量级：`c*b^ℓ ≤ k*u+a0 < (c+1)*b^ℓ`，左 `u ≥ c*b^ℓ/k - 1 ≥ b^(ℓ-1)` 型、
右 `u < (c+1)*b^ℓ/k`，`c+1 ≤ k/b+1` 给 `u < b^ℓ/k + b^ℓ/k`…实际用：
`k*u+a0 < (c+1)*b^ℓ` 与 `c*b = b*(k/b) ≤ k` 给 `(c+1)*b^ℓ ≤ k*b^(ℓ-1) + b^ℓ`，
`b^ℓ/k < b^(ℓ-1)`（b<k）型合并给 `u < 2*b^(ℓ-1)`。 -/
lemma f2_c_len_band (b k a0 ℓ e : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : k < b → False)
    (hℓ : 2 ≤ ℓ) (he : e < b ^ ℓ) (hmod : (k / b * b ^ ℓ + e) % k = a0)
    (ha0 : a0 < k) :
    (Nat.digits b ((k / b * b ^ ℓ + e) / k)).length = ℓ - 1 ∨
      (Nat.digits b ((k / b * b ^ ℓ + e) / k)).length = ℓ ∧
        (k / b * b ^ ℓ + e) / k < 2 * b ^ (ℓ - 1) := by
  have hb0 : 0 < b := by omega
  set c := k / b with hcdef
  set u := (c * b ^ ℓ + e) / k with hudef
  have hdecomp : c * b ^ ℓ + e = k * u + a0 := by
    have h := Nat.div_add_mod (c * b ^ ℓ + e) k
    rw [hmod] at h
    exact h.symm
  have hcb : c * b ≤ k := Nat.div_mul_le_self k b
  have hbk' : b ≤ k := by
    by_contra hc
    push_neg at hc
    exact hbk hc
  -- 下界：u ≥ b^(ℓ-1)：k*u + k > c*b^ℓ + e ≥ c*b^ℓ ≥ ?；用 c ≥ 1 与 c*b^ℓ ≥ b^ℓ/b * b^ℓ 型
  -- c*b > k - b（div 余数）：k < (c+1)*b，c*b^ℓ ≥ (k-b+1)*b^(ℓ-1)
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    exact Nat.one_le_div_iff (by omega) |>.mpr (by omega)
  have hkle : k < (c + 1) * b := by
    have h := Nat.div_add_mod k b
    rw [← hcdef] at h
    have hlt : k % b < b := Nat.mod_lt k hb0
    have e : (c + 1) * b = b * c + b := by ring
    rw [e]
    omega
  have hlo : c * b ^ ℓ ≤ k * u + a0 := by omega
  have hhi : k * u + a0 < (c + 1) * b ^ ℓ := by
    have h1 : c * b ^ ℓ + e < (c + 1) * b ^ ℓ := by
      have e2 : (c + 1) * b ^ ℓ = c * b ^ ℓ + b ^ ℓ := by ring
      omega
    omega
  -- u ≥ b^(ℓ-1)：反设 u < b^(ℓ-1) 给 k*u+a0 < k*b^(ℓ-1)+k ≤ c*b^ℓ+b^ℓ 型——用整数：
  -- c ≥ 1、k < (c+1)*b 给 c*b^ℓ ≥ b^ℓ ≥ b^(ℓ-1)*b > b^(ℓ-1)；而 k*u+a0 < k*b^(ℓ-1)+k
  -- 与 k*u+a0 ≥ c*b^ℓ：c*b^ℓ ≥ b^ℓ = b*b^(ℓ-1) ≥ 2*b^(ℓ-1)，不够直接。
  -- 用两式：k*u ≥ c*b^ℓ - a0 ≥ c*b^ℓ - k + 1；u < b^(ℓ-1) 给 k*u < k*b^(ℓ-1)，
  -- 故 c*b^ℓ < k*b^(ℓ-1) + k，约 b^(ℓ-1)：c*b < k + k/b^(ℓ-1) ≤ k + k/b < k + c + 1，
  -- 与 k < (c+1)*b、c*b ≤ k 不矛盾——需更细：c*b^ℓ ≤ k*u+a0 < k*b^(ℓ-1)+k ≤ k*b^(ℓ-1)+c*b^(ℓ-1)*b?
  -- 正确下界走 len：u ≥ b^(ℓ-1) ⟺ (∀) 由 (c*b^ℓ+e)/k ≥ c*b^ℓ/k > b^(ℓ-1)：
  -- c*b^ℓ/k ≥ b^(ℓ-1) ⟺ c*b ≥ k——假（c*b ≤ k - (k%b) < k）。下界实际为 len ≥ ℓ-1：
  -- u < b^(ℓ-1) 给 c*b^ℓ+e < k*b^(ℓ-1)+a0+k ≤ k*b^(ℓ-1)+2k-1；
  -- 且 c*b^ℓ ≥ (k/b-1)*b^ℓ…取整：c = ⌊k/b⌋ ≥ k/b - 1，(k/b-1)*b^ℓ ≥ b^(ℓ-1)*b*(k/b)/b…
  -- 两边同乘 b：b*c*b^ℓ ≥ (k-b)*b^ℓ 给 c*b^ℓ ≥ b^(ℓ-1)*(k-b)*b/b = (k-b)*b^(ℓ-1)，
  -- 与 u<b^(ℓ-1) 的 k*u+a0 < k*b^(ℓ-1) 比较：(k-b)*b^(ℓ-1) ≤ k*u+a0 < k*b^(ℓ-1)+k，
  -- 不矛盾。len 下界 ℓ-1 的真实来源是下带非空性（命中区间下端 Lℓ < b^(ℓ-1)），
  -- 逐点 len 可以是 ℓ-1 或更小？u 的量级：u ≈ c*b^ℓ/k ∈ [b^(ℓ-1)*(1-1/b), b^(ℓ-1))·b^?
  -- c*b^ℓ/k 的量级是 b^(ℓ-1)（c≈k/b），u 落在 [b^(ℓ-1)/2, 2b^(ℓ-1)] 型，len ∈ {ℓ-1}（下带）
  -- 或 {ℓ}（上带 u ≥ b^(ℓ-1) 时 u<2b^(ℓ-1) 仍 len=ℓ-1 或 ℓ 按定义：len=ℓ ⟺ u≥b^(ℓ-1)）。
  -- 故正确陈述：len u = ℓ-1（u<b^(ℓ-1) 支）或 len u = ℓ ∧ u<2*b^(ℓ-1)（上带，u≥b^(ℓ-1)）。
  -- 下界 u ≥ b^(ℓ-2)（ℓ≥2）：c*b^ℓ ≥ b^(ℓ-1)（c≥1、b^ℓ=b*b^(ℓ-1)≥2*b^(ℓ-1)>b^(ℓ-1)），
  -- k*u+a0 ≥ c*b^ℓ ≥ b^ℓ，k*u ≥ b^ℓ-k，u ≥ b^(ℓ-1) - k/k = b^(ℓ-1)-1…u ≥ b^(ℓ-1)-1 给 len ≥ ℓ-1 的
  -- 弱化：u < b^(ℓ-2) 时 k*u+a0 < k*b^(ℓ-2)+k ≤ b^ℓ/b + k < b^ℓ ≤ c*b^ℓ（c≥1、2≤b），矛盾。
  have hpow2 : b ^ ℓ = b ^ 2 * b ^ (ℓ - 2) := by
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
    rw [pow_add, show ℓ' + 2 - 2 = ℓ' by omega]
    ring
  have hkcb : k ≤ c * b ^ 2 := by
    have h1 : (c + 1) * b ≤ c * b ^ 2 := by
      rw [pow_two]
      have h2 : c + 1 ≤ 2 * c := by omega
      have h3 : (c + 1) * b ≤ (2 * c) * b := Nat.mul_le_mul_right b h2
      have h4 : 2 * c * b ≤ c * (b * b) := by
        have e : 2 * c * b = c * (2 * b) := by ring
        rw [e]
        exact Nat.mul_le_mul_left c (Nat.mul_le_mul_right b hb)
      omega
    omega
  have hge : b ^ (ℓ - 2) ≤ u := by
    by_contra hc
    push_neg at hc
    have hle : u ≤ b ^ (ℓ - 2) - 1 := by omega
    have hpowpos : 1 ≤ b ^ (ℓ - 2) := Nat.one_le_pow _ _ hb0
    have h1 : k * u + a0 ≤ k * b ^ (ℓ - 2) - 1 := by
      have h2 : k * u ≤ k * (b ^ (ℓ - 2) - 1) := Nat.mul_le_mul_left k hle
      have h3 : k * (b ^ (ℓ - 2) - 1) = k * b ^ (ℓ - 2) - k := by
        rw [Nat.mul_sub, Nat.mul_one]
      have hpos2 : 0 < k * b ^ (ℓ - 2) := Nat.mul_pos hk (by omega)
      have hkge : k ≤ k * b ^ (ℓ - 2) := Nat.le_mul_of_pos_right k (by omega)
      omega
    have h2 : k * b ^ (ℓ - 2) ≤ c * b ^ ℓ := by
      rw [hpow2]
      have h3 : k * b ^ (ℓ - 2) ≤ (c * b ^ 2) * b ^ (ℓ - 2) :=
        Nat.mul_le_mul_right _ hkcb
      have e : c * (b ^ 2 * b ^ (ℓ - 2)) = (c * b ^ 2) * b ^ (ℓ - 2) := by ring
      omega
    have hchain : k * u + a0 < c * b ^ ℓ :=
      lt_of_le_of_lt h1
        (lt_of_lt_of_le (Nat.sub_one_lt
          (Nat.mul_pos hk (Nat.one_le_pow _ _ hb0)).ne') h2)
    exact absurd hlo (Nat.not_le_of_gt hchain)
  have hlt2 : u < 2 * b ^ (ℓ - 1) := by
    by_contra hc
    push_neg at hc
    have h1 : 2 * k * b ^ (ℓ - 1) ≤ k * u + a0 := by
      have h2 : k * (2 * b ^ (ℓ - 1)) ≤ k * u := Nat.mul_le_mul_left k hc
      have e : k * (2 * b ^ (ℓ - 1)) = 2 * k * b ^ (ℓ - 1) := by ring
      omega
    have hpow1 : b ^ ℓ = b * b ^ (ℓ - 1) := by
      obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      rw [pow_succ']
      simp
    have h3 : (c + 1) * b ^ ℓ ≤ 2 * k * b ^ (ℓ - 1) := by
      rw [hpow1]
      have h4 : (c + 1) * b ≤ 2 * k := by
        have e : (c + 1) * b = c * b + b := by ring
        omega
      have h6 : (c + 1) * (b * b ^ (ℓ - 1)) ≤ (2 * k) * b ^ (ℓ - 1) := by
        have e : (c + 1) * (b * b ^ (ℓ - 1)) = ((c + 1) * b) * b ^ (ℓ - 1) := by ring
        rw [e]
        exact Nat.mul_le_mul_right _ h4
      have e2 : 2 * k * b ^ (ℓ - 1) = (2 * k) * b ^ (ℓ - 1) := by ring
      omega
    omega
  rcases lt_or_ge u (b ^ (ℓ - 1)) with hlt | hge1
  · left
    have hle1 : (Nat.digits b u).length ≤ ℓ - 1 :=
      (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr hlt
    have hgt : ℓ - 2 < (Nat.digits b u).length := by
      rw [Nat.lt_digits_length_iff (by omega)]
      exact hge
    omega
  · right
    refine ⟨?_, hlt2⟩
    have hge_len : ℓ ≤ (Nat.digits b u).length := by
      have h1 : ℓ - 1 < (Nat.digits b u).length := by
        rw [Nat.lt_digits_length_iff (by omega)]
        exact hge1
      omega
    have hle_len : (Nat.digits b u).length ≤ ℓ := by
      apply (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr
      have h1 : 2 * b ^ (ℓ - 1) ≤ b ^ ℓ := by
        have hpow1 : b ^ ℓ = b * b ^ (ℓ - 1) := by
          obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
          rw [pow_succ']
          simp
        rw [hpow1]
        exact Nat.mul_le_mul_right _ hb
      omega
    omega


/-- `res=c` 长层两带全等（命题 3.6(c) 支，ℓ≥2 充分性）：`c=k/b`、`res₂=c+μ*K0`
（`1≤μ<B`、`res₂<k`）、`ℓ≥2`、`x'=0` 时逐 (ℓ,e) 成员等同。下带（`len=ℓ-1`、前导零）
`δ=-1` 与 `d=1` 和为 0；上带（`len=ℓ`、最高位 1）`δ=0`、`d=0`。不命中两侧同假。 -/
lemma f2_disp_c_long_suff (b M R k a0 μ ℓ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length)
    (hμ1 : 1 ≤ μ) (hμB : μ < bPart b k) (hres2lt : k / b + μ * (k / bPart b k) < k)
    (hℓ : 2 ≤ ℓ) (he : e < b ^ ℓ) :
    inT b 0 M R k a0 (k / b * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ 0 * k + (k / b + μ * (k / bPart b k))) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  set c := k / b with hcdef
  set res2 := c + μ * (k / bPart b k) with hres2def
  have hreslt : c < k := by
    rw [hcdef]
    exact Nat.div_lt_self hk (by omega)
  have hcong : res2 % (k / bPart b k) = c % (k / bPart b k) := by
    rw [hres2def, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hℓ1 : 1 ≤ ℓ := by omega
  have hmods : (res2 * b ^ ℓ + e) % k = (c * b ^ ℓ + e) % k :=
    f2_mod_same b k c res2 ℓ e hb hk hbk hgcd hB hℓ1 hcong
  rw [show b ^ (0 : ℕ) * k + res2 = 1 * k + res2 by simp]
  rw [mem_transient_iff,
    mem_main_iff b M R k a0 res2 1 ℓ e hb hk hres2lt (by simp) he]
  have hchiy : chi b 0 M 1 = 0 := by
    have h2 := chi_pow_digit b M 0 hb
    simpa using h2
  rw [hchiy, Nat.zero_add]
  by_cases hmod : (c * b ^ ℓ + e) % k = a0
  · have hmod2 : (res2 * b ^ ℓ + e) % k = a0 := by rw [hmods]; exact hmod
    simp only [hmod2, true_and]
    -- 商位移：u₂ = u + D（f2_disp_div）
    set u := (c * b ^ ℓ + e) / k with hudef
    set u2 := (res2 * b ^ ℓ + e) / k with hu2def
    have hdisp := f2_disp_div b k c ℓ e μ hb hk hbk hgcd hB hℓ1
    rw [← hres2def] at hdisp
    have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
      have hdecomp : c * b ^ ℓ + e = k * u + (c * b ^ ℓ + e) % k := by
        exact (Nat.div_add_mod _ _).symm
      have hmodlt : (c * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
      rw [hu2def, hdisp, hdecomp]
      rw [show k * u + (c * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
          k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (c * b ^ ℓ + e) % k by ring,
        Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
    have hu1pos : 1 ≤ b / bPart b k :=
      Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
        obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
        omega)
    have hA1 : 1 ≤ μ * (b / bPart b k) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hAlt : μ * (b / bPart b k) < b := by
      have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
      have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
        Nat.mul_lt_mul_right hu1pos |>.mpr hμB
      omega
    have hu2lt : u2 < b ^ ℓ := by
      rw [hu2def, Nat.div_lt_iff_lt_mul hk]
      have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
        have e2 : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
        rw [Nat.mul_comm (b ^ ℓ) k]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hult : u < b ^ ℓ := by
      rw [hudef, Nat.div_lt_iff_lt_mul hk]
      have h1 : c * b ^ ℓ + e < (c + 1) * b ^ ℓ := by
        have e2 : (c + 1) * b ^ ℓ = c * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h2 : (c + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
        rw [Nat.mul_comm (b ^ ℓ) k]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    -- 1+μ*u1 < b（等号子情形 ⟹ u1=1、B=b、b∣k，与 ¬b∣k 矛盾）
    have h1A_lt : 1 + μ * (b / bPart b k) < b := by
      by_contra hc
      push_neg at hc
      have heq : 1 + μ * (b / bPart b k) = b := by omega
      have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
      have hu1eq : b / bPart b k = 1 := by
        have hle1 : (μ + 1) * (b / bPart b k) ≤ bPart b k * (b / bPart b k) :=
          Nat.mul_le_mul_right _ (by omega)
        have e1 : (μ + 1) * (b / bPart b k) = μ * (b / bPart b k) + (b / bPart b k) := by ring
        omega
      have hBeq : bPart b k = b := by
        rw [hu1eq, Nat.mul_one] at hBu1
        exact hBu1
      obtain ⟨hB2', hBlt', hBleK', hK0ge', hmul'⟩ :=
        bPart_basic b k hb hk hbk hgcd hB
      have hbdvd : b ∣ k := by
        rw [← hBeq]
        exact ⟨k / bPart b k, hmul'.symm⟩
      exact hbk hbdvd
    -- ℤ 化两侧（同段一、二法）：成员条件化为 count0+ℓ-len 模
    have key : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
          (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) ∧
        (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
          (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
      ⟨f2_chi_padz b M ℓ u2 hb hM0 hu2lt, f2_chi_padz b M ℓ u hb hM0 hult⟩
    -- 带定位：len u = ℓ-1（下带）或 len u = ℓ ∧ u < 2*b^(ℓ-1)（上带）
    have hkb_false : ¬ (k < b) := by
      have hlen2 := hL
      by_contra hc
      have h1 : (Nat.digits b k).length ≤ 1 :=
        (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hc)
      omega
    have hband := f2_c_len_band b k a0 ℓ e hb hk (fun h => hkb_false h) hℓ he hmod ha0
    simp only [← hcdef, ← hudef] at hband
    -- δ+d=0（合成形）：count0(u₂)+ℓ-len(u₂) = count0(u)（下带 δ=-1、d=1；上带 δ=0、d=0）
    have hδ : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) =
        ((Nat.digits b u).count 0 : ℤ) := by
      rcases hband with hlenlow | ⟨hlenup, hup⟩
      · -- 下带：len u = ℓ-1 ⇒ u < b^(ℓ-1)（前导零支），δ_padz = -1、len(u₂) = len(u)+1
        have hult1 : u < b ^ (ℓ - 1) :=
          (Nat.digits_length_le_iff (show 1 < b by omega) u).mp (by omega)
        have hδp : padz b u2 - padz b u = (-1 : ℤ) := by
          rw [hu2eq]
          exact f2_padz_diff_one b u ℓ (μ * (b / bPart b k)) hb hA1 hAlt hult1
        have hlen2 : (Nat.digits b u2).length = (Nat.digits b u).length + 1 := by
          rw [hu2eq, f2_padz_shift_len b u ℓ (μ * (b / bPart b k)) hb hA1 hult1]
          have hlenA : (Nat.digits b (μ * (b / bPart b k))).length = 1 := by
            have h1 : (Nat.digits b (μ * (b / bPart b k))).length ≤ 1 :=
              (Nat.digits_length_le_iff (by omega) _).mpr (by simpa using hAlt)
            have h2 : 1 ≤ (Nat.digits b (μ * (b / bPart b k))).length := by
              by_contra hc0
              push_neg at hc0
              have hnil : Nat.digits b (μ * (b / bPart b k)) = [] :=
                List.length_eq_zero_iff.mp (by omega)
              rw [Nat.digits_eq_nil_iff_eq_zero] at hnil
              omega
            omega
          rw [hlenA]
          omega
        unfold padz at hδp
        rw [hlen2] at hδp
        push_cast at hδp
        have hlen_val : ((Nat.digits b u).length : ℤ) = (ℓ : ℤ) - 1 := by
          rw [hlenlow]
          have hcast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
            rw [Nat.cast_sub hℓ1]
            simp
          rw [hcast]
        rw [hlen_val] at hδp
        linarith [hδp]
      · -- 上带：len u = ℓ ⇒ q=1（u<2*b^(ℓ-1)），δ_padz = 0（f2_padz_top_zero）
        have hq1 : 1 ≤ u / b ^ (ℓ - 1) := by
          rw [Nat.le_div_iff_mul_le (pow_pos hb0 _)]
          have h1 : b ^ (ℓ - 1) ≤ u := by
            have h2 : (Nat.digits b u).length = ℓ := hlenup
            by_contra hc
            push_neg at hc
            have h3 : (Nat.digits b u).length ≤ ℓ - 1 :=
              (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr hc
            omega
          calc 1 * b ^ (ℓ - 1) = b ^ (ℓ - 1) := Nat.one_mul _
            _ ≤ u := h1
        have hq0 : u / b ^ (ℓ - 1) = 1 := by
          have h1 : u / b ^ (ℓ - 1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 _)]
            calc u < 2 * b ^ (ℓ - 1) := hup
              _ = 2 * b ^ (ℓ - 1) := rfl
          omega
        have hδp : padz b u2 - padz b u = 0 := by
          rw [hu2eq]
          exact f2_padz_top_zero b u ℓ (μ * (b / bPart b k)) 1 (u % b ^ (ℓ - 1)) hb hℓ1
            (by
              have hdecomp : u = (u / b ^ (ℓ - 1)) * b ^ (ℓ - 1) + u % b ^ (ℓ - 1) := by
                rw [Nat.mul_comm]
                exact (Nat.div_add_mod u _).symm
              rw [hq0] at hdecomp
              exact hdecomp)
            (Nat.mod_lt _ (pow_pos hb0 _)) (le_refl 1) h1A_lt hA1
        have hlen2up : (Nat.digits b u2).length = (Nat.digits b u).length := by
          rw [hu2eq]
          have hdecompu : u = 1 * b ^ (ℓ - 1) + u % b ^ (ℓ - 1) := by
            have h := (Nat.div_add_mod u (b ^ (ℓ - 1))).symm
            rw [hq0] at h
            rw [Nat.mul_comm] at h
            exact h
          have h1 := len_block_eq b 1 (u % b ^ (ℓ - 1)) (ℓ - 1) hb (by simp) (Nat.mod_lt _ (pow_pos hb0 _))
          have h2 := len_block_eq b (1 + μ * (b / bPart b k)) (u % b ^ (ℓ - 1)) (ℓ - 1) hb
            (by omega) (Nat.mod_lt _ (pow_pos hb0 _))
          have e1 : u + μ * (b / bPart b k) * b ^ (ℓ - 1) =
              (1 + μ * (b / bPart b k)) * b ^ (ℓ - 1) + u % b ^ (ℓ - 1) := by
            nth_rewrite 1 [hdecompu]
            ring
          have hlenA1 : (Nat.digits b 1).length = 1 := by
            rw [Nat.digits_of_lt b 1 (by omega) hb]
            simp
          have hlenA2 : (Nat.digits b (1 + μ * (b / bPart b k))).length = 1 := by
            have h1le : (Nat.digits b (1 + μ * (b / bPart b k))).length ≤ 1 :=
              (Nat.digits_length_le_iff (by omega) _).mpr (by simpa using h1A_lt)
            have h2ge : 1 ≤ (Nat.digits b (1 + μ * (b / bPart b k))).length := by
              by_contra hc0
              push_neg at hc0
              have hnil : Nat.digits b (1 + μ * (b / bPart b k)) = [] :=
                List.length_eq_zero_iff.mp (by omega)
              rw [Nat.digits_eq_nil_iff_eq_zero] at hnil
              omega
            omega
          rw [e1, h2, hlenA2, hdecompu, h1, hlenA1]
        unfold padz at hδp
        rw [hlen2up] at hδp
        push_cast at hδp
        have hlen_val : ((Nat.digits b u).length : ℤ) = (ℓ : ℤ) := by
          rw [hlenup]
        rw [hlen_val] at hδp
        linarith [hδp]
    -- τ 侧桥：chi u = R ⟺ count0(u) % M = R（ℤ 化后 (count0:ℤ)%M = R）
    have htauZ : (chi b 0 M u = R) ↔ (((Nat.digits b u).count 0 : ℤ)) % (M : ℤ) = (R : ℤ) := by
      have hcast : ((chi b 0 M u : ℕ) : ℤ) = ((Nat.digits b u).count 0 : ℤ) % (M : ℤ) := by
        unfold chi
        rw [Int.natCast_mod]
      have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
      constructor
      · intro h
        have h2 : ((chi b 0 M u : ℕ) : ℤ) = (R : ℤ) := by exact_mod_cast h
        rw [hcast] at h2
        exact h2
      · intro h
        have h2 : ((chi b 0 M u : ℕ) : ℤ) = (R : ℤ) := by
          rw [hcast]
          exact h
        exact_mod_cast h2
    -- 主类侧桥：(chi u₂ + (ℓ-len u₂))%M = R ⟺ count0(u₂)+ℓ-len(u₂) ≡ R（key.1）
    have hmainZ : ((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M = R) ↔
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) =
          (R : ℤ) := by
      constructor
      · intro h
        have h2 : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
          exact_mod_cast h
        rw [key.1] at h2
        exact h2
      · intro h
        have h2 : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
          rw [key.1]
          exact h
        exact_mod_cast h2
    -- 合并：hδ 给 count_ℓ(u₂) = count0(u)，两侧桥等同
    simp only [hmod, hmod2, true_and]
    rw [htauZ, hmainZ, hδ]
  · -- 不命中：余数同（hmods），两侧同假
    have hmod2 : ¬ ((res2 * b ^ ℓ + e) % k = a0) := by
      rw [hmods]
      exact hmod
    simp only [hmod, hmod2, false_and, and_false, iff_true_intro]

/-- 有档 `s≥1` 长层成员等同（命题 3.6(a)/(b) 长层充分性）：`res₂=res+μ*K0`（`1≤μ<B`）、
`ℓ>s`、`x'≡1-s [MOD M]`（ℤ 形）时逐点成员等同。长层 `len u=ℓ-s`（`len_eq_tier` 型定位，
此处用命中点的 `u<b^(ℓ-1)`：由 `len u=ℓ-s≤ℓ-1`），`δ=-1`（前导零支）、`d=s`。 -/
lemma f2_sge1_long_eq (b M R k a0 res res2 x' s μ ℓ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht1 : (res + 1) * b ^ s ≤ k) (ht2 : k ≤ res * b ^ (s + 1)) (hs1 : 1 ≤ s)
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k) (hℓ : s < ℓ) (he : e < b ^ ℓ)
    (hx'cond : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ x' * k + res2) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hℓ1 : 1 ≤ ℓ := by omega
  have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
    f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB hℓ1 hcong
  rw [mem_transient_iff,
    mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he]
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hchix']
  set u := (res * b ^ ℓ + e) / k with hudef
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
      Nat.mul_lt_mul_right hu1pos |>.mpr hμB
    omega
  -- 命中点量级：len u = ℓ-s（len_eq_tier），故 u < b^(ℓ-1)（s≥1）且 u2 < b^ℓ、u < b^ℓ
  have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
    exact (Nat.div_add_mod _ _).symm
  by_cases hmod : (res * b ^ ℓ + e) % k = a0
  · have hmod2 : (res2 * b ^ ℓ + e) % k = a0 := by rw [hmods]; exact hmod
    simp only [hmod, hmod2, true_and]
    have hlo : res * b ^ ℓ ≤ k * u + a0 := by omega
    have hhi2 : k * u + a0 < (res + 1) * b ^ ℓ := by
      have e2 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      omega
    have hlen : (Nat.digits b u).length = ℓ - s :=
      len_eq_tier b k a0 res s ℓ u hb hk ha0 ht1 ht2 hℓ hlo hhi2
    have hult1 : u < b ^ (ℓ - 1) :=
      (Nat.digits_length_le_iff (show 1 < b by omega) u).mp (by omega)
    have hu2lt : u2 < b ^ ℓ := by
      rw [hu2def, Nat.div_lt_iff_lt_mul hk]
      have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
        have e2 : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
        rw [Nat.mul_comm (b ^ ℓ) k]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hult : u < b ^ ℓ :=
      lt_trans hult1 (Nat.pow_lt_pow_right hb (by omega))
    -- δ：padz 差 -1（前导零支）
    have hδp : padz b u2 - padz b u = (-1 : ℤ) := by
      rw [hu2eq]
      exact f2_padz_diff_one b u ℓ (μ * (b / bPart b k)) hb hA1 hAlt hult1
    have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = (-1 : ℤ) := by
      unfold padz at hδp
      linarith [hδp]
    -- ℤ 化两侧并合并（τ：count0(u)+ℓ-len(u) ≡ chi(u)+s；主：x'+count_ℓ(u₂)）
    have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
      f2_chi_padz b M ℓ u2 hb hM0 hu2lt
    have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
      f2_chi_padz b M ℓ u hb hM0 hult
    have hd : ℓ - (Nat.digits b u).length = s := by omega
    -- τ 侧条件化：count_ℓ(u) ≡ R + s ⟺ chi(u) = R（由 hchiZ1 与 hd）
    have htauZ : (chi b 0 M u = R) ↔
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) =
          ((R : ℤ) + (s : ℤ)) % (M : ℤ) := by
      rw [← hchiZ1, hd]
      constructor
      · intro h
        have h2 : (((chi b 0 M u + s) % M : ℕ) : ℤ) = ((R : ℤ) + (s : ℤ)) % (M : ℤ) := by
          rw [h, Int.natCast_mod]
          push_cast
          ring_nf
        exact h2
      · intro h
        have h2 : (((chi b 0 M u + s) % M : ℕ) : ℤ) = ((R : ℤ) + (s : ℤ)) % (M : ℤ) := h
        have hmodeq : ((chi b 0 M u : ℤ) + (s : ℤ)) ≡ ((R : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] := by
          show ((chi b 0 M u : ℤ) + (s : ℤ)) % (M : ℤ) = ((R : ℤ) + (s : ℤ)) % (M : ℤ)
          rw [Int.natCast_mod] at h2
          push_cast at h2
          exact h2
        have hcancel : (chi b 0 M u : ℤ) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
          have h := Int.ModEq.sub hmodeq (Int.ModEq.refl ((s : ℤ)))
          have e1 : ((chi b 0 M u : ℤ) + (s : ℤ)) - (s : ℤ) = (chi b 0 M u : ℤ) := by ring
          have e2 : ((R : ℤ) + (s : ℤ)) - (s : ℤ) = (R : ℤ) := by ring
          rw [e1, e2] at h
          exact h
        have hchiR : (chi b 0 M u : ℤ) % (M : ℤ) = (R : ℤ) % (M : ℤ) := hcancel
        have hchil : chi b 0 M u < M := chi_lt b 0 M hM0 u
        have e1 : ((chi b 0 M u : ℤ)) % (M : ℤ) = (chi b 0 M u : ℤ) :=
          Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast hchil)
        have e2 : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
        rw [e1, e2] at hchiR
        exact_mod_cast hchiR
    -- 主类侧桥（段一 hacc2Z 法：hsplit 三行版）
    have hmainZ : ((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M = R) ↔
        (((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
          ((Nat.digits b u2).length : ℤ))) % (M : ℤ)) = (R : ℤ) := by
      have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
      have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
          (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
        rw [hchiZ, Int.emod_emod]
      have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
          ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
        rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
            (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
          Int.add_emod]
        congr 2
        rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
      constructor
      · intro h
        have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
          exact_mod_cast h
        rw [Int.natCast_mod] at hcast
        push_cast at hcast
        rw [hsplit, hx'mod, hmod_emod] at hcast
        rw [Int.add_emod, hx'mod]
        exact hcast
      · intro h
        have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
          rw [Int.natCast_mod]
          push_cast
          rw [hsplit, hx'mod, hmod_emod, Int.add_emod, hx'mod, Int.emod_emod]
          rw [Int.add_emod, hx'mod] at h
          exact h
        exact_mod_cast hcast
    -- 合并：hδ' 与 hx'cond 给 count_ℓ(u₂) 形与 τ 侧等同
    rw [htauZ, hmainZ]
    constructor
    · intro hτ
      -- count_ℓ(u₂) = count_ℓ(u) - 1（hδ'），count_ℓ(u) ≡ R+s ⟹ x'+count_ℓ(u₂) ≡ R
      have hδ'mod : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) ≡
          ((((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) - 1)
          [ZMOD (M : ℤ)] := by
        have e : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) =
            (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) - 1 := by
          linarith [hδ']
        show (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) =
          ((((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) - 1) % (M : ℤ)
        rw [e]
      have hsum : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
            ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
        have h2 := Int.ModEq.add_left ((x' : ℤ)) hδ'mod
        have h3 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) ≡
            ((R : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] := hτ
        have h4 := Int.ModEq.add_left ((x' : ℤ)) (Int.ModEq.sub_right (1 : ℤ) h3)
        have h5 : ((x' : ℤ) + ((((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u).length : ℤ)) - 1)) ≡
            ((x' : ℤ) + (((R : ℤ) + (s : ℤ)) - 1)) [ZMOD (M : ℤ)] := h4
        have e2 : (x' : ℤ) + ((((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u).length : ℤ)) - 1) =
            (x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u2).length : ℤ)) := by linarith [hδ']
        rw [e2] at h5
        have hx'c : ((x' : ℤ) + (((R : ℤ) + (s : ℤ)) - 1)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
          have h7 : ((x' : ℤ) + (((R : ℤ) + (s : ℤ)) - 1)) =
              (R : ℤ) + (((x' : ℤ) + (s : ℤ) - 1)) := by ring
          show (((x' : ℤ) + (((R : ℤ) + (s : ℤ)) - 1)) % (M : ℤ)) = (R : ℤ) % (M : ℤ)
          rw [h7, Int.add_emod, hx'cond, add_zero, Int.emod_emod]
        exact h5.trans hx'c
      have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
      have hsum' : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
          ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
        rw [← hRmodZ]
        exact hsum
      exact hsum'
    · intro hm
      have hδ'mod : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) ≡
          ((((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) + 1)
          [ZMOD (M : ℤ)] := by
        have e : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
            (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) + 1 := by
          linarith [hδ']
        show (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) =
          ((((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) + 1) % (M : ℤ)
        rw [e]
      have hsum : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
            ((Nat.digits b u).length : ℤ)) ≡ ((R : ℤ) + (s : ℤ)) [ZMOD (M : ℤ)] := by
        have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
        have hm' : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
          show ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) % (M : ℤ)
          rw [hRmodZ]
          exact hm
        have h2 := Int.ModEq.add_left ((x' : ℤ)) hδ'mod
        have h3 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) ≡
            (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) + 1
            [ZMOD (M : ℤ)] := hδ'mod
        have hm'' : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u2).length : ℤ)) + 1) ≡ ((R : ℤ) + 1) [ZMOD (M : ℤ)] :=
          Int.ModEq.add hm' (Int.ModEq.refl (1 : ℤ))
        have hm''2 : ((x' : ℤ) + ((((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u2).length : ℤ)) + 1)) ≡ ((R : ℤ) + 1) [ZMOD (M : ℤ)] := by
          have e : (x' : ℤ) + ((((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
                ((Nat.digits b u2).length : ℤ)) + 1) =
              (((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
                ((Nat.digits b u2).length : ℤ))) + 1) := by ring
          rw [e]
          exact hm''
        have h5 : ((x' : ℤ) + (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u).length : ℤ))) ≡ ((R : ℤ) + 1) [ZMOD (M : ℤ)] :=
          (Int.ModEq.add_left ((x' : ℤ)) h3).trans hm''2
        -- x' ≡ 1-s（由 hx'cond），h5 减 x' 给 count(u) ≡ R+s
        have hx'mod' : (x' : ℤ) ≡ (1 - (s : ℤ)) [ZMOD (M : ℤ)] := by
          have h0 : ((x' : ℤ) + (s : ℤ) - 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hx'cond
          have h1 := Int.ModEq.sub_right ((s : ℤ) - 1) h0
          have e : ((x' : ℤ) + (s : ℤ) - 1) - ((s : ℤ) - 1) = (x' : ℤ) := by ring
          rw [e] at h1
          have e2 : (0 : ℤ) - ((s : ℤ) - 1) = 1 - (s : ℤ) := by ring
          rw [e2] at h1
          exact h1
        have h2 := Int.ModEq.sub h5 hx'mod'
        have e : ((x' : ℤ) + (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b u).length : ℤ))) - (x' : ℤ) =
            (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) := by ring
        rw [e] at h2
        have e2 : ((R : ℤ) + 1) - (1 - (s : ℤ)) = (R : ℤ) + (s : ℤ) := by ring
        rw [e2] at h2
        exact h2
      exact hsum
  · have hmod2 : ¬ ((res2 * b ^ ℓ + e) % k = a0) := by
      rw [hmods]
      exact hmod
    simp only [hmod, hmod2, false_and, and_false, iff_true_intro]

/-- 有档 `s≥1` 短层成员等同（命题 3.6 短层结算，ℓ≤s）：`res₂=res+μ*K0`、`x'≡1-s`、
无短层阻挡（`ℓ∈[1,s)`、`a0/b^ℓ=res` 时阻挡条件不成立）且 ℓ=0 两侧一致（传入假设）时逐点等同。
短层主类侧按伴随自身层方程重算：`u₂=D=μ*u1*b^(ℓ-1)`（`f2_short_u2`），`padz_ℓ(D)=ℓ-1` 数值经 ℤ 桥给 `(x'+ℓ-1)%M`。 -/
lemma f2_sge1_short_eq (b M R k a0 res res2 x' s μ ℓ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht1 : (res + 1) * b ^ s ≤ k) (hs1 : 1 ≤ s)
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k) (hℓs : ℓ ≤ s) (he : e < b ^ ℓ)
    (hx'cond : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0)
    (hnoblk : ∀ ℓ₀ : ℕ, 1 ≤ ℓ₀ → ℓ₀ < s → a0 / b ^ ℓ₀ = res →
      ¬ (if R = 0 then ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
        else ((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hell0 : ℓ = 0 → ((res = a0 ∧ R = 0) ↔ (res2 = a0 ∧ x' = R))) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ x' * k + res2) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
  · subst hℓ0
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [pow_zero, Nat.mul_one, Nat.add_zero]
    obtain ⟨hT, hMn⟩ := f2_ell0 b M R k a0 res res2 x' hb hk hres hres2 hx'
    rw [hT, hMn]
    exact hell0 rfl
  · -- ℓ ≥ 1 短层：(res+1)*b^ℓ ≤ k（档左式单调）
    have hsh : (res + 1) * b ^ ℓ ≤ k :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hℓs)) ht1
    obtain ⟨hT, _⟩ := f2_short b M R k a0 res x' ℓ e hb hk hres hsh he hx'
    rw [hT, mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he, hchix']
    by_cases hV : res * b ^ ℓ + e = a0
    · -- 命中：u=0（短层），u₂=D，成员条件化为 (x'+ℓ-1)%M=R 之读法
      have hu0 : (res * b ^ ℓ + e) / k = 0 := Nat.div_eq_of_lt (by
        have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
        omega)
      have hu1pos : 1 ≤ b / bPart b k :=
        Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
          obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
          omega)
      have hμu1 : 1 ≤ μ * (b / bPart b k) ∧ μ * (b / bPart b k) < b := by
        refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
        have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
          Nat.mul_lt_mul_right hu1pos |>.mpr hμB
        omega
      obtain ⟨_, hu2eq, hpadzD, hlenD⟩ :=
        f2_short_u2 b k res ℓ e μ hb hk hbk hgcd hB hres hℓpos hμ1 hμu1 hu0
      -- 主类侧余数：(res₂*b^ℓ+e)%k = (res*b^ℓ+e)%k = a0（f2_mod_same）
      have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
        f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB hℓpos hcong
      have hmod2 : (res2 * b ^ ℓ + e) % k = a0 := by
        have h1 : (res * b ^ ℓ + e) % k = res * b ^ ℓ + e := by
          have hlt' : res * b ^ ℓ + e < k := by
            have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
            omega
          exact Nat.mod_eq_of_lt hlt'
        rw [hmods, h1, hV]
      simp only [hmod2, true_and, hV, true_and]
      -- 主条件：(x' + chi(D) + (ℓ-len D))%M = R；ℤ 桥给 (x' + ℓ - 1)%M = R
      have hDlt : μ * (b / bPart b k) * b ^ (ℓ - 1) < b ^ ℓ := by
        have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
          obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
          rw [pow_succ']
          simp [Nat.add_sub_cancel]
        rw [hpow]
        calc μ * (b / bPart b k) * b ^ (ℓ - 1) < b * b ^ (ℓ - 1) :=
              Nat.mul_lt_mul_right (pow_pos hb0 _) |>.mpr hμu1.2
          _ = b * b ^ (ℓ - 1) := rfl
      have hbridge := f2_chi_padz b M ℓ (μ * (b / bPart b k) * b ^ (ℓ - 1)) hb hM0 hDlt
      -- count_ℓ(D) = ℓ-1（padz(D)=0 给 count0(D)+1-len(D)=0、len(D)=ℓ）
      have hcountD : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) =
          (ℓ : ℤ) - 1 := by
        unfold padz at hpadzD
        rw [hlenD] at hpadzD
        have hcast : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℤ) = (ℓ : ℤ) := by
          rw [hlenD]
        omega
      have hmainZ : ((x' + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M = R) ↔
          ((x' : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ) := by
        have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
        have hsplit : ((x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
            ((x' : ℤ) % (M : ℤ) + (((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
              (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
          rw [show (x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
              ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ) =
              (x' : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
                ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) from by ring,
            Int.add_emod]
          congr 2
          rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
        have hmod_emod : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
            (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
            ((ℓ : ℤ) - 1) % (M : ℤ) := by
          have h1 : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
              (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
              (((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) + (ℓ : ℤ) -
                ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℤ)) % (M : ℤ) := by
            rw [hbridge, Int.emod_emod]
          rw [h1, hcountD, hlenD]
          congr 1
          ring
        constructor
        · intro h
          have hcast : (((x' + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
              (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
            exact_mod_cast h
          rw [Int.natCast_mod] at hcast
          push_cast at hcast
          rw [hsplit, hx'mod, hmod_emod] at hcast
          rw [show ((x' : ℤ) + (ℓ : ℤ) - 1) = ((x' : ℤ) + ((ℓ : ℤ) - 1)) from by ring,
            Int.add_emod, hx'mod]
          exact hcast
        · intro h
          have hcast : (((x' + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
              (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
            rw [Int.natCast_mod]
            push_cast
            rw [hsplit, hx'mod, hmod_emod, Int.add_emod, hx'mod, Int.emod_emod]
            rw [show ((x' : ℤ) + (ℓ : ℤ) - 1) = ((x' : ℤ) + ((ℓ : ℤ) - 1)) from by ring,
              Int.add_emod, hx'mod] at h
            exact h
          exact_mod_cast hcast
      -- 合并：(x'+ℓ-1)%M=R ⟺ (ℓ-s-R)%M 之读法（两支）
      rw [hres2eq, hu2eq, hmainZ]
      by_cases hR0 : R = 0
      · subst hR0
        constructor
        · intro _
          have h2 : ((x' : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (0 : ℤ) := by
            have h := hx'cond
            have e : ((x' : ℤ) + (ℓ : ℤ) - 1) = (((x' : ℤ) + (s : ℤ) - 1) + ((ℓ : ℤ) - (s : ℤ))) := by ring
            rw [e, Int.add_emod, h, zero_add]
            -- (ℓ-s)%M = 0 由 hnoblk（ℓ<s 时阻挡条件 (ℓ-s)%M≠0 不成立）或 ℓ=s 时 ℓ-s=0
            rcases eq_or_lt_of_le hℓs with heq | hlt
            · subst heq
              simp
            · have hnb := hnoblk ℓ (by omega) hlt (by
                have h1 : a0 / b ^ ℓ = res := by
                  have hpos : 0 < b ^ ℓ := pow_pos hb0 ℓ
                  rw [← hV, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
                    Nat.div_eq_of_lt he, Nat.zero_add]
                exact h1)
              simp only [↓reduceIte] at hnb
              have h3 : ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) = (0 : ℤ) := by
                by_contra hc
                exact hnb hc
              rw [h3]
              simp
          exact h2
        · intro _
          rfl
      · -- R ≠ 0：τ 假（hT 给 [V=a0∧R=0] = False）；主假 ⟺ (x'+ℓ-1)%M≠R ⟺ (ℓ-s-R)%M≠0
        constructor
        · intro hτ
          exact (hR0 hτ).elim
        · intro hmain
          -- (x'+ℓ-1)%M = R 与 hx'cond 给 (ℓ-s-R)%M = 0；ℓ<s 时与 hnoblk 矛盾 ⇒ ℓ=s 之下 R=0
          have hℓeq : ℓ = s := by
            by_contra hne
            have hlt : ℓ < s := by omega
            have hnb := hnoblk ℓ (by omega) hlt (by
              have hpos : 0 < b ^ ℓ := pow_pos hb0 ℓ
              rw [← hV, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
                Nat.div_eq_of_lt he, Nat.zero_add])
            simp only [hR0, ↓reduceIte] at hnb
            apply hnb
            have hmn : ((x' : ℤ) + (ℓ : ℤ) - 1) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
              show (((x' : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ)) = (R : ℤ) % (M : ℤ)
              rw [Int.emod_eq_of_lt (Int.natCast_nonneg R) (by exact_mod_cast hR)]
              exact hmain
            have hxz : ((x' : ℤ) + (s : ℤ) - 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
              show (((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ)) = (0 : ℤ) % (M : ℤ)
              rw [Int.zero_emod]
              exact hx'cond
            have hsub := Int.ModEq.sub hmn hxz
            have e1 : ((x' : ℤ) + (ℓ : ℤ) - 1) - ((x' : ℤ) + (s : ℤ) - 1) =
                ((ℓ : ℤ) - (s : ℤ)) := by ring
            rw [e1] at hsub
            have e2 : (R : ℤ) - 0 = (R : ℤ) := by ring
            rw [e2] at hsub
            have hsub' : (((ℓ : ℤ) - (s : ℤ)) % (M : ℤ)) = (R : ℤ) % (M : ℤ) := hsub
            show (((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ)) = 0
            have e3 : ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) =
                ((ℓ : ℤ) - (s : ℤ)) - (R : ℤ) := by ring
            rw [e3, Int.sub_emod, hsub']
            simp
          subst hℓeq
          have h1 : ((x' : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ) := hmain
          rw [hx'cond] at h1
          have h2 : (R : ℤ) = 0 := by exact_mod_cast h1.symm
          exact_mod_cast h2
    · -- 不命中：两侧同假
      have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
        f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB hℓpos hcong
      have hmod2 : ¬ ((res2 * b ^ ℓ + e) % k = a0) := by
        have h1 : (res * b ^ ℓ + e) % k = res * b ^ ℓ + e := by
          have hlt' : res * b ^ ℓ + e < k := by
            have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
            omega
          exact Nat.mod_eq_of_lt hlt'
        rw [hmods, h1]
        intro h
        exact hV h
      simp only [hV, hmod2, false_and, and_false, iff_true_intro]

/-- 有档 `s=0` 长层成员等同（命题 3.6(a)/(b) s=0 段充分性）：`res₂=res+μ*K0`（`1≤μ<B`）、
`ℓ>0`、`x'=0`（取 `%M` 表示 0：x' 满足 (x':ℤ)%M=0）时逐点成员等同。最高位支
`δ=0`（`f2_padz_top_zero`，q=最高位、w 低位）、`d=0`。 -/
lemma f2_s0_up_long_eq (b M R k a0 res res2 x' μ ℓ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht1 : (res + 1) * b ^ 0 ≤ k) (ht2 : k ≤ res * b ^ (0 + 1))
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k) (hℓ : 0 < ℓ) (he : e < b ^ ℓ)
    (hx'cond : (x' : ℤ) % (M : ℤ) = 0) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ x' * k + res2) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hℓ1 : 1 ≤ ℓ := by omega
  have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
    f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB hℓ1 hcong
  rw [mem_transient_iff,
    mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he]
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hchix']
  set u := (res * b ^ ℓ + e) / k with hudef
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
      Nat.mul_lt_mul_right hu1pos |>.mpr hμB
    omega
  by_cases hmod : (res * b ^ ℓ + e) % k = a0
  · have hmod2 : (res2 * b ^ ℓ + e) % k = a0 := by rw [hmods]; exact hmod
    simp only [hmod, hmod2, true_and]
    have hlo : res * b ^ ℓ ≤ k * u + a0 := by
      have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
        exact (Nat.div_add_mod _ _).symm
      omega
    have hhi2 : k * u + a0 < (res + 1) * b ^ ℓ := by
      have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
        exact (Nat.div_add_mod _ _).symm
      have e2 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      omega
    have hlen : (Nat.digits b u).length = ℓ - 0 :=
      len_eq_tier b k a0 res 0 ℓ u hb hk ha0 ht1 ht2 hℓ hlo hhi2
    have hult : u < b ^ ℓ := by
      rw [hudef, Nat.div_lt_iff_lt_mul hk]
      have h1 : res * b ^ ℓ + e < (res + 1) * b ^ ℓ := by
        have e2 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h2 : (res + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
        rw [Nat.mul_comm (b ^ ℓ) k]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hu2lt : u2 < b ^ ℓ := by
      rw [hu2def, Nat.div_lt_iff_lt_mul hk]
      have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
        have e2 : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
        rw [Nat.mul_comm (b ^ ℓ) k]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    -- 最高位分解：q = u / b^(ℓ-1) ≥ 1（len=ℓ）、w = u % b^(ℓ-1)，q+A < b（u₂<b^ℓ）
    set q := u / b ^ (ℓ - 1) with hqdef
    set w := u % b ^ (ℓ - 1) with hwdef
    have hpowpos : 0 < b ^ (ℓ - 1) := pow_pos hb0 _
    have hudecomp : u = q * b ^ (ℓ - 1) + w := by
      have h := (Nat.div_add_mod u (b ^ (ℓ - 1))).symm
      rw [Nat.mul_comm] at h
      exact h
    have hwlt : w < b ^ (ℓ - 1) := Nat.mod_lt _ hpowpos
    have hq1 : 1 ≤ q := by
      rw [hqdef, Nat.le_div_iff_mul_le hpowpos]
      have h1 : b ^ (ℓ - 1) ≤ u := by
        by_contra hc
        push_neg at hc
        have h2 : (Nat.digits b u).length ≤ ℓ - 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr hc
        omega
      calc 1 * b ^ (ℓ - 1) = b ^ (ℓ - 1) := Nat.one_mul _
        _ ≤ u := h1
    have hqA : q + μ * (b / bPart b k) < b := by
      have h1 : u2 = (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) + w := by
        rw [hu2eq, hudecomp]; ring
      have h2 : (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) ≤ u2 := by
        rw [h1]; exact Nat.le_add_right _ _
      by_contra hc
      push_neg at hc
      have h3 : b * b ^ (ℓ - 1) ≤ (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) :=
        Nat.mul_le_mul_right _ hc
      have hpow : b * b ^ (ℓ - 1) = b ^ ℓ := by
        obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
        rw [pow_succ']
        simp [Nat.add_sub_cancel]
      omega
    have hδp : padz b u2 - padz b u = 0 := by
      rw [hu2eq]
      exact f2_padz_top_zero b u ℓ (μ * (b / bPart b k)) q w hb hℓ1 hudecomp hwlt hq1 hqA hA1
    have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = 0 := by
      unfold padz at hδp
      linarith [hδp]
    have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
      f2_chi_padz b M ℓ u2 hb hM0 hu2lt
    have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
      f2_chi_padz b M ℓ u hb hM0 hult
    have hd : ℓ - (Nat.digits b u).length = 0 := by omega
    -- τ 侧：count_ℓ(u) ≡ chi(u)（d=0）；主侧：x'+count_ℓ(u₂)，δ'=0 给等同（x'≡0）
    have htauZ : (chi b 0 M u = R) ↔
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) =
          (R : ℤ) % (M : ℤ) := by
      rw [← hchiZ1, hd]
      simp only [Nat.add_zero]
      constructor
      · intro h
        rw [h]
        simp
      · intro h
        have h2 : (((chi b 0 M u + 0) % M : ℕ) : ℤ) = (R : ℤ) % (M : ℤ) := h
        have h3 : ((chi b 0 M u % M : ℕ) : ℤ) = (R : ℤ) % (M : ℤ) := by
          have e : ((chi b 0 M u + 0) % M : ℕ) = chi b 0 M u % M := by simp
          rw [e] at h2
          exact h2
        have hchil : chi b 0 M u < M := chi_lt b 0 M hM0 u
        have e1 : (((chi b 0 M u % M : ℕ) : ℤ)) = (chi b 0 M u : ℤ) := by
          rw [Nat.mod_eq_of_lt hchil]
        rw [e1] at h3
        have e2 : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg R) (by exact_mod_cast hR)
        rw [e2] at h3
        exact_mod_cast h3
    have hmainZ : ((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M = R) ↔
        (((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
          ((Nat.digits b u2).length : ℤ))) % (M : ℤ)) = (R : ℤ) % (M : ℤ) := by
      have hx'mod : (x' : ℤ) % (M : ℤ) = (0 : ℤ) := hx'cond
      have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
          (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
        rw [hchiZ, Int.emod_emod]
      have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
          ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
        rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
            (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
          Int.add_emod]
        congr 2
        rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
      constructor
      · intro h
        have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
            (R : ℤ) % (M : ℤ) := by
          have h2 : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
            exact_mod_cast h
          rw [h2]
          exact (Int.emod_eq_of_lt (Int.natCast_nonneg R) (by exact_mod_cast hR)).symm
        rw [Int.natCast_mod] at hcast
        push_cast at hcast
        rw [hsplit, hmod_emod] at hcast
        rw [Int.add_emod]
        exact hcast
      · intro h
        have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
            (R : ℤ) % (M : ℤ) := by
          rw [Int.natCast_mod]
          push_cast
          rw [hsplit, hmod_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          exact h
        have h2 : (x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M = R := by
          have h3 : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
            rw [hcast, Int.emod_eq_of_lt (Int.natCast_nonneg R) (by exact_mod_cast hR)]
          exact_mod_cast h3
        exact h2
    rw [htauZ, hmainZ]
    have e : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) =
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) := by
      linarith [hδ']
    rw [e]
    have hgoal : (((x' : ℤ) + (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
          ((Nat.digits b u).length : ℤ))) % (M : ℤ)) =
        ((((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ)) := by
      rw [Int.add_emod, hx'cond, zero_add, Int.emod_emod]
    rw [hgoal]
  · have hmod2 : ¬ ((res2 * b ^ ℓ + e) % k = a0) := by
      rw [hmods]
      exact hmod
    simp only [hmod, hmod2, false_and, and_false, iff_true_intro]

/-- (b) 支同类（s≥1）：`R≠0`、唯一阻挡在 ℓ₀=0（`res=a0`、档 s、(-s-R)%M=0）、无 ℓ≥1 阻挡、
`res+K0<k` 时 τ_res 与伴随 (res+K0, x'≡1-s) 同类。逐层：长层 `f2_sge1_long_eq`、短层（含 ℓ=s）
`f2_sge1_short_eq`、ℓ=0 两侧同假。 -/
lemma f2_companion_sge1 (b M R k a0 res x' s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hx' : x' < M)
    (hx'cond : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0)
    (hres_a0 : res = a0)
    (htier : (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1)) (hs1 : 1 ≤ s)
    (hR0 : R ≠ 0) (hblock0 : ((-(s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hnoblk : ∀ ℓ₀ : ℕ, 1 ≤ ℓ₀ → ℓ₀ < s → a0 / b ^ ℓ₀ = res →
      ¬ (((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hL : 2 ≤ (Nat.digits b k).length) :
    qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + (res + (k / bPart b k))) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ht1, ht2⟩ := htier
  have hcomp : res + (k / bPart b k) < k := by
    have h1 : (a0 + 1) * b ^ s ≤ k ∧ k ≤ a0 * b ^ (s + 1) := by
      rw [← hres_a0]
      exact ⟨ht1, ht2⟩
    have h2 := f2_companion_exists b M R k a0 s hb hM hR hk hbk hgcd hB ha0 (by omega) h1
      hblock0 hR0
    rw [hres_a0]
    exact h2
  rw [qT_eq_iff b 0 M R k a0 _ _ hb]
  intro ℓ e he
  rcases Nat.lt_or_ge s ℓ with hlong | hshort
  · exact f2_sge1_long_eq b M R k a0 res (res + (k / bPart b k)) x' s 1 ℓ e
      hb hM hR hk hbk hgcd hB ha0 hres.2 hcomp hx' ht1 ht2 hs1
      (by ring) (by simp) (by
        obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
        omega) hlong he hx'cond
  · -- 短层（含 ℓ=0 一致性：两侧同假，R≠0 且 res₂≠a0）
    have hell0 : ℓ = 0 → ((res = a0 ∧ R = 0) ↔ (res + (k / bPart b k) = a0 ∧ x' = R)) := by
      intro _
      constructor
      · rintro ⟨-, hRz⟩
        exact absurd hRz hR0
      · rintro ⟨h2, -⟩
        have hK0pos : 0 < k / bPart b k := by
          obtain ⟨hB2, -, -, hK0ge, -⟩ := bPart_basic b k hb hk hbk hgcd hB
          omega
        omega
    have hnoblk' : ∀ ℓ₀ : ℕ, 1 ≤ ℓ₀ → ℓ₀ < s → a0 / b ^ ℓ₀ = res →
        ¬ (if R = 0 then ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
          else ((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0) := by
      intro ℓ₀ hℓ₀1 hℓ₀s hdiv
      simp only [hR0, ↓reduceIte]
      exact hnoblk ℓ₀ hℓ₀1 hℓ₀s hdiv
    exact f2_sge1_short_eq b M R k a0 res (res + (k / bPart b k)) x' s 1 ℓ e
      hb hM hR hk hbk hgcd hB ha0 hres.2 hcomp hx' ht1 hs1
      (by ring) (by simp) (by
        obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
        omega) hshort he hx'cond hnoblk' hell0

/-- 正向有档段（命题 3.6 的 (a)/(b) 支）：`¬ncFailPf res`、`stairH b res k = some s` ⟹
合并（同 res ∃x 或异 res₂ 同 β ∃）。`s≥1` 有 ℓ₀=0 唯一阻挡时走 (b) 伴随件；
其余走 (a) 同 res 判据。`ncFailPf` 的第三析取排除 ℓ≥1 阻挡层（Rn≠0）与 R=0 阻挡层。 -/
lemma f2_merge_tiered_pos (b M R k a0 res s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k)
    (hL : 2 ≤ (Nat.digits b k).length)
    (htier : (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1))
    (hnfail : ¬ ncFailPf b M R k a0 res) :
    (∃ x : ℕ, x < M ∧ qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res)) ∨
    (∃ res2 x' : ℕ, res2 < k ∧ x' < M ∧ res2 % (k / bPart b k) = res % (k / bPart b k) ∧
      qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) := by
  obtain ⟨ht1, ht2⟩ := htier
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  -- 同 res 判据的字面无阻挡条件
  set P : Prop := ¬ ∃ ℓ : ℕ, ℓ < s ∧ a0 / b ^ ℓ = res ∧
      ((if R = 0 then ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
        else ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)) with hPdef
  by_cases hP : P
  · -- (a) 支：取 x = (-s) mod M 的表示
    obtain ⟨x0, hx0⟩ := exists_add_mod_eq M s 0 hM0
    set x := x0 % M with hxdef
    have hxM : x < M := Nat.mod_lt _ hM0
    have hxcond : (x + s) % M = 0 := by
      have h1 : (x0 + s) % M = 0 := by
        rw [Nat.add_comm]
        exact hx0
      have h2 : (x + s) % M = (x0 + s) % M := by
        rw [hxdef, Nat.mod_add_mod]
      rw [h2, h1]
    have hxcondZ : ((x : ℤ) + (s : ℤ)) % (M : ℤ) = 0 := by
      have h1 : (((x + s) % M : ℕ) : ℤ) = ((x : ℤ) + (s : ℤ)) % (M : ℤ) := by
        rw [Int.natCast_mod]
        push_cast
        ring_nf
      rw [hxcond] at h1
      simpa using h1.symm
    left
    exact ⟨x, hxM, (f2_merge_same_res b M R k a0 res x s hb hM hR hk hbk hgcd hB ha0 hres hxM ⟨ht1, ht2⟩ hL).mpr
      ⟨hxcondZ, hP⟩⟩
  · -- 有阻挡层：逐支排除至 (b) 件
    rw [hPdef] at hP
    push_neg at hP
    obtain ⟨ℓ₀, hℓ₀s, hdivℓ₀, hblk⟩ := hP
    have hsL : s < (Nat.digits b k).length := by
      have h1 : b ^ s < b ^ (Nat.digits b k).length := by
        have h3 : k < b ^ (Nat.digits b k).length := lt_pow_len hb k
        have h4 : 2 * b ^ s ≤ (res + 1) * b ^ s :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp h1
    have hsk : s ≤ k := by
      have h1 : (2 : ℕ) * b ^ s ≤ k := le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ res + 1)) ht1
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      have h3 : 2 ^ s ≤ b ^ s := Nat.pow_le_pow_left hb s
      omega
    by_cases hR0 : R = 0
    · -- R=0 阻挡层 ⟹ ncFailPf 第三析取（ℓ₀<s≤…，ℓ₀≤L-1？需 ℓ₀≤L-2：档 s 的层 ℓ₀ 给 ℓ₀≤s-1，
      -- 顶端层 s≤L-1 型由档位量级给？本件的阻挡层 ℓ₀<s 且档位存在 ⟹ ℓ₀≤L-2 由
      -- res_ℓ₀ 有档给 a0/b^ℓ₀ ≥1 与 ℓ₀≤s-1≤L-2…用 g4_ell_lt_len 型：需证。
      exfalso
      apply hnfail
      right; right; left
      refine ⟨ℓ₀, ⟨Nat.zero_le _, by omega⟩, hdivℓ₀, ⟨?_, s, hsk, ?_, ?_, ?_⟩,
        fun h => absurd hR0 h⟩
      · rw [hdivℓ₀]
        exact hres.1
      · rw [hdivℓ₀]
        exact ht1
      · rw [hdivℓ₀]
        exact ht2
      · rw [if_pos hR0] at hblk ⊢
        exact hblk
    · -- R≠0：ℓ₀≥1 时第三析取排除；ℓ₀=0 时走 (b) 件（唯一阻挡由 ¬failP 的第三析取否定给）
      by_cases hℓ₀pos : 1 ≤ ℓ₀
      · exfalso
        apply hnfail
        right; right; left
        refine ⟨ℓ₀, ⟨Nat.zero_le _, by omega⟩, hdivℓ₀, ⟨?_, s, hsk, ?_, ?_, ?_⟩,
          fun _ => hℓ₀pos⟩
        · rw [hdivℓ₀]
          exact hres.1
        · rw [hdivℓ₀]
          exact ht1
        · rw [hdivℓ₀]
          exact ht2
        · rw [if_neg hR0] at hblk ⊢
          exact hblk
      · have hℓ₀0 : ℓ₀ = 0 := by omega
        -- res = a0/b^0 = a0；无 ℓ≥1 阻挡（¬failP 第三析取的否定）；走 (b)
        have hres_a0 : res = a0 := by
          have h1 : a0 / b ^ 0 = res := by
            rw [← hℓ₀0]
            exact hdivℓ₀
          simp at h1
          exact h1.symm
        have hblock0 : ((-(s : ℤ) - (R : ℤ)) % (M : ℤ) = 0) := by
          rw [if_neg hR0] at hblk
          subst hℓ₀0
          simp only [Nat.cast_zero, zero_sub] at hblk
          exact hblk
        have hs1 : 1 ≤ s := by
          by_contra hc
          have hs0 : s = 0 := by omega
          subst hs0
          simp only [Nat.cast_zero, neg_zero, zero_sub] at hblock0
          have h1 : (-(R : ℤ)) % (M : ℤ) = (M : ℤ) - (R : ℤ) := by
            have hRltZ : (R : ℤ) < (M : ℤ) := by exact_mod_cast hR
            have hRposZ : (0 : ℤ) < (R : ℤ) := by exact_mod_cast (by omega : 0 < R)
            have h2 : (R : ℤ) % (M : ℤ) = (R : ℤ) := Int.emod_eq_of_lt (by omega) hRltZ
            have hne : ¬ (M : ℤ) ∣ (R : ℤ) := by
              intro hd
              obtain ⟨c, hc⟩ := hd
              have hcpos : 0 < c := by
                by_contra hc0
                have hle : (M : ℤ) * c ≤ 0 := by
                  have : c ≤ 0 := by omega
                  nlinarith [show (0:ℤ) < (M:ℤ) by exact_mod_cast hM0]
                omega
              have hge : (M : ℤ) ≤ (R : ℤ) := by
                calc (M : ℤ) = (M : ℤ) * 1 := by ring
                  _ ≤ (M : ℤ) * c := by
                      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le M)
                      exact_mod_cast hcpos
                  _ = (R : ℤ) := by rw [← hc]
              omega
            rw [Int.neg_emod, if_neg hne, h2]
            simp
          rw [h1] at hblock0
          omega
        -- 无 ℓ≥1 阻挡（¬failP 第三析取的否定）
        have hnoblk : ∀ ℓ₀ : ℕ, 1 ≤ ℓ₀ → ℓ₀ < s → a0 / b ^ ℓ₀ = res →
            ¬ (((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0) := by
          intro ℓ₀ hℓ₀1 hℓ₀s hdiv hmod
          apply hnfail
          right; right; left
          refine ⟨ℓ₀, ⟨Nat.zero_le _, by omega⟩, hdiv, ⟨?_, s, hsk, ?_, ?_, ?_⟩,
            fun _ => hℓ₀1⟩
          · rw [hdiv]
            exact hres.1
          · rw [hdiv]
            exact ht1
          · rw [hdiv]
            exact ht2
          · rw [if_neg hR0]
            exact hmod
        -- x' 取法：(x' + s - 1) ≡ 0
        obtain ⟨x0, hx0⟩ := exists_add_mod_eq M (s - 1) 0 hM0
        set x' := x0 % M with hx'def
        have hx'M : x' < M := Nat.mod_lt _ hM0
        have hx'cond : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0 := by
          have h1 : (x' + (s - 1)) % M = 0 := by
            have h2 : (x0 + (s - 1)) % M = 0 := by
              rw [Nat.add_comm]
              exact hx0
            have h3 : (x' + (s - 1)) % M = (x0 + (s - 1)) % M := by
              rw [hx'def, Nat.mod_add_mod]
            rw [h3, h2]
          have h4 : (((x' + (s - 1)) % M : ℕ) : ℤ) = ((x' : ℤ) + ((s - 1 : ℕ) : ℤ)) % (M : ℤ) := by
            rw [Int.natCast_mod]
            push_cast
            ring_nf
          rw [h1] at h4
          have hcast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by
            rw [Nat.cast_sub hs1]
            simp
          rw [hcast] at h4
          have e : ((x' : ℤ) + ((s : ℤ) - 1)) = ((x' : ℤ) + (s : ℤ) - 1) := by ring
          rw [e] at h4
          simpa using h4.symm
        have hcomp_lt : res + (k / bPart b k) < k := by
          have h1 : (a0 + 1) * b ^ s ≤ k ∧ k ≤ a0 * b ^ (s + 1) := by
            rw [← hres_a0]
            exact ⟨ht1, ht2⟩
          have h2 := f2_companion_exists b M R k a0 s hb hM hR hk hbk hgcd hB ha0 (by omega) h1
            hblock0 hR0
          rw [hres_a0]
          exact h2
        right
        refine ⟨res + (k / bPart b k), x', hcomp_lt, hx'M, ?_, ?_⟩
        · rw [show res + (k / bPart b k) = res + (k / bPart b k) * 1 by ring,
            Nat.add_mul_mod_self_left]
        · exact f2_companion_sge1 b M R k a0 res x' s hb hM hR hk hbk hgcd hB ha0 hres hx'M
            hx'cond hres_a0 ⟨ht1, ht2⟩ hs1 hR0 hblock0 hnoblk hL

/-- `res=c` 的 ℓ=1 两支（命题 3.6(c) 支 ℓ=1 验算）：命中 u∈{0,1}，伴随成员性同 τ。
u=0 支：u₂=μ*u1 一位（padz₁=0，含 =b 子情形 padz₁(b)=0）；u=1 支：u₂=1+μ*u1（<b 一位或 =b，
padz₁ 均 0）。逐点直读：mem 两侧化简为 chi 值比较。 -/
lemma f2_c_ell1_eq (b M R k a0 μ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length)
    (hμ1 : 1 ≤ μ) (hμB : μ < bPart b k) (hres2lt : k / b + μ * (k / bPart b k) < k)
    (he : e < b) :
    inT b 0 M R k a0 (k / b * b ^ 1 + e) ↔
      inT b 0 M R k a0 ((b ^ 0 * k + (k / b + μ * (k / bPart b k))) * b ^ 1 + e) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  set c := k / b with hcdef
  set res2 := c + μ * (k / bPart b k) with hres2def
  have hreslt : c < k := by
    rw [hcdef]
    exact Nat.div_lt_self hk (by omega)
  have hcong : res2 % (k / bPart b k) = c % (k / bPart b k) := by
    rw [hres2def, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hmods : (res2 * b ^ 1 + e) % k = (c * b ^ 1 + e) % k :=
    f2_mod_same b k c res2 1 e hb hk hbk hgcd hB (by omega) hcong
  rw [show b ^ (0 : ℕ) * k + res2 = 1 * k + res2 by simp,
    mem_transient_iff,
    mem_main_iff b M R k a0 res2 1 1 e hb hk hres2lt (by simp) (by simpa using he)]
  have hchiy : chi b 0 M 1 = 0 := by
    have h2 := chi_pow_digit b M 0 hb
    simpa using h2
  rw [hchiy, Nat.zero_add]
  by_cases hmod : (c * b ^ 1 + e) % k = a0
  · have hmod2 : (res2 * b ^ 1 + e) % k = a0 := by rw [hmods]; exact hmod
    simp only [hmod, hmod2, true_and]
    -- u ∈ {0,1}：u=0 当 c*b+e<k；u=1 当 ≥k
    set u := (c * b ^ 1 + e) / k with hudef
    set u2 := (res2 * b ^ 1 + e) / k with hu2def
    have hu1pos : 1 ≤ b / bPart b k :=
      Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
        obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
        omega)
    have hA1 : 1 ≤ μ * (b / bPart b k) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hAlt : μ * (b / bPart b k) < b := by
      have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
      have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
        Nat.mul_lt_mul_right hu1pos |>.mpr hμB
      omega
    have hdisp := f2_disp_div b k c 1 e μ hb hk hbk hgcd hB (by omega)
    rw [← hres2def] at hdisp
    have hu2eq : u2 = u + μ * (b / bPart b k) := by
      have hdecomp : c * b ^ 1 + e = k * u + (c * b ^ 1 + e) % k := by
        exact (Nat.div_add_mod _ _).symm
      have hmodlt : (c * b ^ 1 + e) % k < k := Nat.mod_lt _ hk
      rw [hu2def, hdisp, hdecomp]
      rw [show k * u + (c * b ^ 1 + e) % k + (μ * (b / bPart b k) * b ^ (1 - 1)) * k =
          k * (u + μ * (b / bPart b k)) + (c * b ^ 1 + e) % k by simp; ring,
        Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
    -- u 的值：c*b ≤ k < (c+1)*b 给 u∈{0,1}
    have hu01 : u = 0 ∨ u = 1 := by
      have h1 : c * b ≤ k := Nat.div_mul_le_self k b
      have h2 : k < (c + 1) * b := by
        have h := Nat.div_add_mod k b
        rw [← hcdef] at h
        have hlt : k % b < b := Nat.mod_lt k hb0
        have e2 : (c + 1) * b = b * c + b := by ring
        rw [e2]
        omega
      have hdecomp : c * b ^ 1 + e = k * u + (c * b ^ 1 + e) % k := by
        exact (Nat.div_add_mod _ _).symm
      by_cases hu0 : c * b ^ 1 + e < k
      · left
        rw [hudef]
        exact Nat.div_eq_of_lt hu0
      · right
        have h3 : u ≥ 1 := by
          show 1 ≤ u
          rw [hudef, Nat.one_le_div_iff hk]
          simp only [pow_one] at hu0 ⊢
          omega
        have h4 : u ≤ 1 := by
          by_contra hc
          push_neg at hc
          have h5 : 2 * k ≤ c * b ^ 1 + e := by
            calc 2 * k = k * 2 := by ring
              _ ≤ k * u := Nat.mul_le_mul_left k hc
              _ ≤ k * u + (c * b ^ 1 + e) % k := Nat.le_add_right _ _
              _ = c * b ^ 1 + e := hdecomp.symm
          simp only [pow_one] at h5 ⊢
          have h7 : c * b + e < (c + 1) * b := by
            have e2 : (c + 1) * b = c * b + b := by ring
            omega
          have hbk_lt : b < k := by
            by_contra hc
            push_neg at hc
            rcases eq_or_lt_of_le hc with heq | hlt
            · exact hbk ⟨1, by rw [heq]; simp⟩
            · have hle1 : (Nat.digits b k).length ≤ 1 :=
                (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hlt)
              omega
          omega
        omega
    -- chi(u) 与 chi(u₂)+(1-len u₂) 的值：u∈{0,1} 给 chi=0；padz₁(u₂)=0 给主条件为 0（两侧均 [R=0]）
    have hchiu : chi b 0 M u = 0 := by
      rcases hu01 with hu0 | hu1
      · rw [hu0]
        simp [chi_zero]
      · rw [hu1]
        have h2 := chi_pow_digit b M 0 hb
        simpa using h2
    have hpadz1 : padz b u2 = 0 := by
      rw [hu2eq]
      rcases hu01 with hu0 | hu1
      · rw [hu0, Nat.zero_add]
        exact f2_padz_one_digit b _ hb hA1 hAlt
      · rw [hu1]
        have hlt : 1 + μ * (b / bPart b k) < b ∨ 1 + μ * (b / bPart b k) = b := by
          have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
          have h5' : (μ + 1) * (b / bPart b k) ≤ b := by
            calc (μ + 1) * (b / bPart b k) ≤ bPart b k * (b / bPart b k) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = b := hBu1
          have e : (μ + 1) * (b / bPart b k) = μ * (b / bPart b k) + (b / bPart b k) := by ring
          have hle : μ * (b / bPart b k) + 1 ≤ b := by omega
          omega
        rcases hlt with hlt | heq
        · have h1 : 1 ≤ 1 + μ * (b / bPart b k) := by omega
          exact f2_padz_one_digit b _ hb h1 hlt
        · rw [heq]
          unfold padz
          have hd : Nat.digits b b = [0, 1] := by
            rw [Nat.digits_def' (show 1 < b by omega) (by omega : 0 < b),
              show b % b = 0 by simp,
              show b / b = 1 by exact Nat.div_self (by omega),
              Nat.digits_of_lt b 1 (by omega) hb]
          rw [hd]
          simp
    -- 主条件化：(chi u₂ + (1-len u₂))%M = R ⟺ padz₁(u₂) ≡ R ⟺ R=0；τ 条件 chi u=0=R
    have hbridge : (((chi b 0 M u2 + (1 - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (1 : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
      have hult2 : u2 < b ^ 1 := by
        rw [hu2def, Nat.div_lt_iff_lt_mul hk]
        have h1 : res2 * b ^ 1 + e < (res2 + 1) * b ^ 1 := by
          have e2 : (res2 + 1) * b ^ 1 = res2 * b ^ 1 + b ^ 1 := by ring
          have he1 : e < b ^ 1 := by simpa using he
          omega
        have h2 : (res2 + 1) * b ^ 1 ≤ b ^ 1 * k := by
          rw [Nat.mul_comm (b ^ 1) k]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      exact f2_chi_padz b M 1 u2 hb hM0 hult2
    have hmainZ : ((chi b 0 M u2 + (1 - (Nat.digits b u2).length)) % M = R) ↔ R = 0 := by
      have hpadz_exp : ((Nat.digits b u2).count 0 : ℤ) + (1 : ℤ) -
          ((Nat.digits b u2).length : ℤ) = 0 := by
        have h := hpadz1
        unfold padz at h
        linarith [h]
      constructor
      · intro h
        have h2 : (((chi b 0 M u2 + (1 - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
          exact_mod_cast h
        rw [hbridge, hpadz_exp] at h2
        simp only [Int.zero_emod] at h2
        exact_mod_cast h2.symm
      · intro h
        subst h
        have h2 : (((chi b 0 M u2 + (1 - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (0 : ℤ) := by
          rw [hbridge, hpadz_exp]
          simp
        exact_mod_cast h2
    rw [hmainZ, hchiu]
    constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm
  · have hmod2 : ¬ ((res2 * b ^ 1 + e) % k = a0) := by
      rw [hmods]
      exact hmod
    simp only [hmod, hmod2, false_and, and_false, iff_true_intro]

/-- 正向 c 支（命题 3.6(c)）：`res=c=k/b`、`¬ncFailPf`（非例外：¬(R=0∧(a0=c ∨ (B=2∧a0=c+K0)))) ⟹
伴随 (c+μK0, 0) 合并（μ=1 一般，R=0∧B≥3∧a0=c+K0 时 μ=2）。逐层：ℓ≥2 `f2_disp_c_long_suff`、
ℓ=1 `f2_c_ell1_eq`、ℓ=0 非例外结算（`f2_ell0`）。 -/
lemma f2_merge_c_pos (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length)
    (hnfail : ¬ ncFailPf b M R k a0 (k / b)) :
    ∃ res2 x' : ℕ, res2 < k ∧ x' < M ∧ res2 % (k / bPart b k) = (k / b) % (k / bPart b k) ∧
      qT b 0 M R k a0 (k / b) = qT b 0 M R k a0 (b ^ x' * k + res2) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  set c := k / b with hcdef
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    have hbk_lt : b < k := by
      by_contra hc
      push_neg at hc
      rcases eq_or_lt_of_le hc with heq | hlt
      · exact hbk ⟨1, by rw [heq]; simp⟩
      · have hle1 : (Nat.digits b k).length ≤ 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hlt)
        omega
    exact Nat.one_le_div_iff (by omega) |>.mpr hbk_lt.le
  have hreslt : c < k := by
    rw [hcdef]
    exact Nat.div_lt_self hk (by omega)
  -- 基本量
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hcK0 : c < k / bPart b k := by
    have hcb : c * b ≤ k := Nat.div_mul_le_self k b
    have hlt : c * bPart b k < c * b := (Nat.mul_lt_mul_left (by omega : 0 < c)).mpr hBlt
    have h1 : c * bPart b k < k := lt_of_lt_of_le hlt hcb
    have h2 : c * bPart b k < (k / bPart b k) * bPart b k := by
      rw [Nat.mul_comm (k / bPart b k) (bPart b k), hmul]
      exact h1
    exact (Nat.mul_lt_mul_right hBpos).mp h2
  -- 例外条件排除：¬(R=0 ∧ (a0=c ∨ (B=2∧a0=c+K0)))
  have hnexc : ¬ (R = 0 ∧ (a0 = c ∨ (bPart b k = 2 ∧ a0 = c + (k / bPart b k)))) := by
    intro h
    apply hnfail
    right; right; right
    exact ⟨h.1, rfl, h.2⟩
  -- 统一逐层件（任意 μ）
  have hlayer : ∀ μ : ℕ, 1 ≤ μ → μ < bPart b k → c + μ * (k / bPart b k) < k →
      ((c = a0 ∧ R = 0) ↔ (c + μ * (k / bPart b k) = a0 ∧ (0 : ℕ) = R)) →
      qT b 0 M R k a0 c = qT b 0 M R k a0 (b ^ 0 * k + (c + μ * (k / bPart b k))) := by
    intro μ hμ1 hμB hres2lt hell0
    rw [qT_eq_iff b 0 M R k a0 _ _ hb]
    intro ℓ e he
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with rfl | rfl | hlong
    · have he0 : e = 0 := by simpa using he
      subst he0
      simp only [pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero]
      obtain ⟨hT, hMn⟩ := f2_ell0 b M R k a0 c (c + μ * (k / bPart b k)) 0 hb hk hreslt hres2lt (by omega)
      simp only [pow_zero, Nat.one_mul] at hMn
      rw [hT, hMn]
      exact hell0
    · exact f2_c_ell1_eq b M R k a0 μ e hb hM hR hk hbk hgcd hB ha0 hL hμ1 hμB hres2lt (by simpa using he)
    · exact f2_disp_c_long_suff b M R k a0 μ ℓ e hb hM hR hk hbk hgcd hB ha0 hL hμ1 hμB hres2lt hlong he
  -- μ 的选择
  by_cases hspec : R = 0 ∧ bPart b k ≥ 3 ∧ a0 = c + (k / bPart b k)
  · obtain ⟨hRz, hBge3, ha0eq⟩ := hspec
    have hres2lt : c + 2 * (k / bPart b k) < k := by
      have h1 : c + 2 * (k / bPart b k) < 3 * (k / bPart b k) := by omega
      have h2 : 3 * (k / bPart b k) ≤ bPart b k * (k / bPart b k) :=
        Nat.mul_le_mul_right _ hBge3
      omega
    refine ⟨c + 2 * (k / bPart b k), 0, hres2lt, by omega, ?_, ?_⟩
    · rw [show c + 2 * (k / bPart b k) = c + (k / bPart b k) * 2 by ring,
        Nat.add_mul_mod_self_left]
    · apply hlayer 2 (by omega) (by omega) hres2lt
      constructor
      · rintro ⟨h1, -⟩
        have h2 : a0 ≠ c := by
          intro hc0
          exact hnexc ⟨hRz, Or.inl hc0⟩
        exact absurd h1.symm h2
      · rintro ⟨h1, -⟩
        have hK0pos : 0 < k / bPart b k := by omega
        rw [ha0eq] at h1
        omega
  · have hres2lt : c + (k / bPart b k) < k := by
      have h1 : c + (k / bPart b k) < 2 * (k / bPart b k) := by omega
      have h2 : 2 * (k / bPart b k) ≤ bPart b k * (k / bPart b k) :=
        Nat.mul_le_mul_right _ hB2
      omega
    refine ⟨c + (k / bPart b k), 0, hres2lt, by omega, ?_, ?_⟩
    · rw [show c + (k / bPart b k) = c + (k / bPart b k) * 1 by ring,
        Nat.add_mul_mod_self_left]
    · rw [show c + (k / bPart b k) = c + 1 * (k / bPart b k) by ring]
      apply hlayer 1 (by omega) hB2 (by simpa using hres2lt)
      by_cases hRz : R = 0
      · subst hRz
        constructor
        · rintro ⟨h1, -⟩
          have h2 : c ≠ a0 := by
            intro hc0
            exact hnexc ⟨rfl, Or.inl hc0.symm⟩
          exact absurd h1 h2
        · rintro ⟨h1, -⟩
          simp only [Nat.one_mul] at h1
          have hK0pos : 0 < k / bPart b k := by omega
          have h2 : a0 ≠ c + (k / bPart b k) := by
            intro hc0
            by_cases hB2eq : bPart b k = 2
            · exact hnexc ⟨rfl, Or.inr ⟨hB2eq, hc0⟩⟩
            · exact hspec ⟨rfl, by omega, hc0⟩
          exact (h2 h1.symm).elim
      · constructor
        · rintro ⟨-, hRz2⟩
          exact absurd hRz2 hRz
        · rintro ⟨h1, h2eq⟩
          exact absurd h2eq.symm hRz

/-- `nc_fail_card` 的 ℤ 展开核（L≥2 支）：`baseH` 的 ℤ 形由 `baseH_Lge2_int` 给出，
此处只交计数恒等式的算术形：`M*(K0+1) + L + E - [R≠0 且 Spec]` 与
`M*(K0+1) + E_β + (L-1) + E_R^{≥1}` 的差为 `ε0 - [Spec] + 1 - E_β`，
其中 `E_R = E_R^{≥1} + ε0`（eps0 = ℓ=0 计入项）。算术直算，供 `f2_fail_card` 调用。 -/
lemma f2_count_arith (M K0 L Eβ Ege eps0 spec : ℕ) (hL1 : 1 ≤ L) :
    (M * (K0 + 1) + L + Ege + eps0 : ℤ) - (spec : ℤ) =
      (M * (K0 + 1) + Eβ + (L - 1) + Ege : ℤ) +
        ((eps0 : ℤ) - (spec : ℤ) + 1 - (Eβ : ℤ)) := by
  have hL : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by
    rw [Nat.cast_sub hL1]
    simp
  push_cast [hL]
  ring

/-- L=1 窗口常值（`nc_main_count_L1` 底件）：`k < b` 时 `β* = 0`，`g ∈ layerI b k β`
只含 g 值满足界（`β*b/k ≤ g ≤ (β*b+b-1)/k`），
`α*(b/B)+g` 一位数（`g` 界给 `α*u1+g < b` 且 `≥1` 当 `α≥1`）：
`padz = 0`（α≥1 或 g≥1），`α=0∧g=0` 时 `padz 0 = 1`。
界由 `layerI` 定义 `Icc` 给出（GenM_G4Aux `g4_ell_lt_len` 的层值界同型）。
L=1 时 `b^1=b>k`，`(β*b+b-1)/k ≤ (β+1)*b/k < (β+1)` 型界需 α*u1+g<b：
`α ≤ B-1`，`α*u1 ≤ (B-1)u1 = b-u1 < b`，`g ≤ β` 给 `α*u1+g ≤ (B-1)u1+β`；
由 `β < K0` 与 `k = B*K0 ≥ b` 型…实际用 `β*b/k ≤ g` 与 `g ≤ (β*b+b-1)/k` 两个
`Nat.div` 界：`g*k ≤ β*b+b-1` 与 `β*b ≤ g*k + k - 1`，结合 `k ≥ B*K0 ≥ 2*K0` 与
`α*u1*K0 + g*K0` 量级给一位。下面直算 `α*u1+g < b`：由 `g ≤ (β*b+b-1)/k`，
`g ≤ β`（`b-1 < k` 故 `(β*b+b-1)/k ≤ (β*b + k)/k ≤ β + (b/k) ≤ β`，用 `b≤k`？L=1 给 k<b，
此处用更强：`β < K0`、`K0 ≤ k/B`，`β*b ≤ (K0-1)*b < K0*b = k*u1`，故 `g ≤ u1` 型；
`α*u1+g ≤ (B-1)*u1 + u1 = b`，等号支 `α*u1+g=b` 时 `padz b = 0`（digits [0,1] count0=1,len=2⇒0+1-2=-1？
实为 `nc_padz_one_digit_diff` 的 `q+1=b` 支 padz=0，两位 [0,1] 给 1+1-2=0 对）。
`padz` 值 0 的三支分别验：一位非零数（count0=0,len=1⇒0）、值 b（[0,1]⇒0）、
α*u1+g=0 时 padz 0 = 1（`nc_padz_zero`）。 -/
lemma f2_L1_window_const (b k B K0 u1 α β g : ℕ) (hb : 2 ≤ b) (hBpos : 0 < B) (hK0 : k = B * K0)
    (hbB : b = B * u1) (hα : α < B) (hβ : β < K0) (hu1 : 1 ≤ u1)
    (hg_lo : β * b / k ≤ g) (hg_hi : g ≤ (β * b + b - 1) / k) :
    padz b (α * u1 + g) = (if α = 0 ∧ g = 0 then (1 : ℤ) else 0) := by
  -- α*u1+g 的上界：g ≤ (β*b+b-1)/k ≤ u1（β<K0：β*b ≤ (K0-1)*b = k*u1 - b，
  -- 故 β*b+b-1 ≤ k*u1-1 < k*u1，(β*b+b-1)/k ≤ u1）
  have hkpos : 0 < k := by rw [hK0]; exact Nat.mul_pos hBpos (by omega)
  have hβb : β * b + b - 1 ≤ k * u1 - 1 := by
    have hKu : K0 * b = k * u1 := by rw [hK0, hbB]; ring
    have h1 : (β + 1) * b ≤ K0 * b := Nat.mul_le_mul_right b (by omega)
    have h2 : β * b + b ≤ K0 * b := by
      have e : β * b + b = (β + 1) * b := by ring
      omega
    omega
  have hg_le : g ≤ u1 := by
    have h2 : (β * b + b - 1) / k ≤ u1 :=
      Nat.div_le_of_le_mul (le_trans hβb (Nat.sub_le _ _))
    omega
  -- α*u1+g ≤ b：(B-1)*u1+u1 = b 给 α*u1 ≤ (B-1)*u1，g ≤ u1 配对得 ≤ b
  have hαu : α * u1 ≤ (B - 1) * u1 := Nat.mul_le_mul_right u1 (by omega)
  have hBle : (B - 1) * u1 + u1 = b := by
    calc (B - 1) * u1 + u1 = ((B - 1) + 1) * u1 := by ring
      _ = B * u1 := by rw [Nat.sub_add_cancel hBpos]
      _ = b := hbB.symm
  have hle : α * u1 + g ≤ b := by omega
  by_cases hzero : α = 0 ∧ g = 0
  · have hz := hzero
    obtain ⟨hα0, hg0⟩ := hzero
    rw [if_pos hz, hα0, hg0]
    simp [nc_padz_zero b hb]
  · rw [if_neg hzero]
    have hpos : 1 ≤ α * u1 + g := by
      rcases Nat.eq_zero_or_pos (α * u1 + g) with h0 | hpos
      · exfalso
        apply hzero
        constructor
        · have h1 : α * u1 = 0 := by omega
          rcases Nat.mul_eq_zero.mp h1 with hα0 | hu0
          · exact hα0
          · omega
        · omega
      · exact hpos
    rcases eq_or_lt_of_le hle with heq | hlt
    · -- α*u1+g = b：padz b = 0（digits [0,1]，count0=1,len=2⇒1+1-2=0）
      rw [heq]
      unfold padz
      have hd : Nat.digits b b = [0, 1] := by
        rw [Nat.digits_def' (show 1 < b by omega) (by omega : 0 < b),
          show b % b = 0 by simp,
          show b / b = 1 by exact Nat.div_self (by omega),
          Nat.digits_of_lt b 1 (by omega) hb]
      rw [hd]
      simp
    · unfold padz
      rw [Nat.digits_of_lt b _ (by omega) hlt]
      have hne : α * u1 + g ≠ 0 := by omega
      have hcount : List.count 0 [α * u1 + g] = 0 := by
        rw [List.count_singleton]
        simp only [beq_iff_eq, hne, ↓reduceIte]
      rw [hcount]
      simp

/-- L=1 失败集单点（`nc_fail_L1` 的 Aux 版，签名与 Base2 逐字相同，再附主类侧声明）：
`τ₀` 与 `(0,0)` 主类可分（`f2_fail_zero` 的 L1 版，hL 去掉、直接用 ℓ 扫描）；
`a0 ≠ 0` 时 `τ_{a0}` 与 `(a0,0)` 主类同类（窗口常值 + ℓ=0 两侧同真：
`τ_{a0}` ℓ=0 真 ⟺ R=0，`(a0,0)` ℓ=0 真 ⟺ R=0，一致；ℓ≥1 窗口：
α0≥1（a0≠0∧β0<K0∧a0=α0K0+β0 给 α0≥1 或 β0=a0——两支都走 `f2_L1_window_const`
的 `padz` 值：主类侧 `padz(α0*u1+g)`、τ 侧 `padz(0*u1+g)`…τ_{a0} 侧 q 用
`nc_mem_of_window_aux` 的窗口形需 `res'=a0` 的窗口；
τ 侧 `y=0` 时 chi 侧为 `chi 0 = 0`，与主类 `chi (b^0) = 0` 同，窗口比较即
`padz(α0*u1+g)` 与 `padz(g)`：`f2_L1_window_const` 给主类侧常值（α0≥1 时 0），
τ 侧 `padz(g)`：g∈layerI 给 g 一位数（g≤u1<b 支）：g≥1 时 padz=0，g=0 时 padz=1。
主类侧 α0≥1 时恒 0，τ 侧 g=0 时为 1——此时需看 `wβ` 型：`nc_mem_of_window_aux`
只覆盖主类 vs 主类。τ vs 主类走 `mem_transient_iff`/`mem_main_iff` 直读：
ℓ≥1、命中 e 时 u = α0*u1*b^(ℓ-1)+wβ（`nc_floor_pow_aux`），两次成员性化为
窗口条件 `[chi(wβ) + padz_{ℓ}(α0*u1*b^(ℓ-1)+wβ) ≡ …]` 与主类同型，
g=0 子带 `wβ<b^(ℓ-1)` 时 `padz_ℓ(α0*u1*b^(ℓ-1)+wβ)` 由 `nc_padz_block_aux` 给
`padz(α0*u1) + count0(wβ) - len(wβ) = count0(wβ)-len(wβ)`（α0*u1 一位非零），
τ 侧 `padz_ℓ(wβ) = count0(wβ) + ℓ - len(wβ)`，差 ℓ——不对！
`nc_mem_of_window_aux` 的 `hfloor`：u = α*u1*b^(ℓ-1)+wβ，主类成员条件
`(chi y + chi u + (ℓ-len u))%M = R`；`chi u + ℓ - len u ≡ padz_ℓ(u)`（f2_chi_padz）。
`padz_ℓ(A*b^(ℓ-1)+w) = padz(A) + count0(w) - len(w)`（两条不同 ℓ 同形：τ 侧
`padz_ℓ(wβ)` 的 w 空间是 ℓ 位（`chi wβ + ℓ - len wβ`），主类侧是
`count0(wβ)-len(wβ) + padz(A)`——差 `ℓ`。
所以 τ_{a0} 与 (a0,0) 同类的窗口条件在 `nc_mem_of_window_aux` 框架里是
`y=0` 与 `y=1` 的比较：τ 侧形 `(0 + chi u + ℓ - len u)`（`mem_transient_iff` 以
`u` 为 `(res*b^ℓ+e)/k`），主类侧 `(0 + chi u' + ℓ - len u')`（`mem_main_iff` 的 y=1）。
两式同一 u（res=res'=a0）！故成员性逐点等同，不需要窗口差分。
ℓ=0 两侧同读（`f2_ell0`）：τ_{a0} 真 ⟺ a0=a0 ∧ R=0；主类 (a0,0) 真 ⟺ a0=a0 ∧ 0=R。
ℓ≥1 两侧式同（y=1 的 chi=0）。故直接 `qT_eq_iff` 逐 ℓ 等同两式。 -/
lemma f2_fail_L1 (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL1 : (Nat.digits b k).length = 1) :
    qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ 0 * k + 0) ∧
      (a0 ≠ 0 → qT b 0 M R k a0 a0 = qT b 0 M R k a0 (b ^ 0 * k + a0)) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  constructor
  · -- τ₀ 与 (0,0) 可分：ℓ 扫描（ℓ=0 直读 f2_ell0；ℓ≥1 同 f2_fail_zero 的零后缀扫描）
    intro hq
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
    have htab : k < b := by
      have h1 : (Nat.digits b k).length ≤ 1 := by rw [hL1]
      have hklt : k < b ^ 1 := by
        by_contra hc
        push_neg at hc
        have h2 : 2 ≤ (Nat.digits b k).length := by
          by_contra hh
          push_neg at hh
          have hle : (Nat.digits b k).length ≤ 1 := by omega
          have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
          simp at hlt
          simp only [pow_one] at hc
          omega
        omega
      simpa using hklt
    have hT0 : (if R = 0 then 1 else R) < M := by split_ifs <;> omega
    obtain ⟨c, hc⟩ := exists_add_mod_eq M 0 (if R = 0 then 1 else R) hT0
    have hℓmod : (c + M * (a0 + 1)) % M = (if R = 0 then 1 else R) := by
      have e : (c + M * (a0 + 1)) % M = c % M := by
        rw [Nat.add_mul_mod_self_left]
      simp only [Nat.zero_add] at hc
      rw [e, hc]
    have hbig : a0 < b ^ (c + M * (a0 + 1)) := by
      have h1 : a0 < c + M * (a0 + 1) := by
        have h2 : a0 + 1 ≤ M * (a0 + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact lt_trans h1 (Nat.lt_pow_self (by omega))
    have h := hall (c + M * (a0 + 1)) a0 hbig
    have hchi1 : chi b 0 M 1 = 0 := by
      have h2 := chi_pow_digit b M 0 hb
      simpa using h2
    rw [mem_main_iff b M R k a0 0 (b ^ 0) _ a0 hb hk hk (by simp) hbig] at h
    simp only [inT, Nat.zero_mul, Nat.zero_add, pow_zero, Nat.one_mul, Nat.mod_eq_of_lt ha0,
      Nat.div_eq_of_lt ha0, chi_zero, Nat.digits_zero, List.length_nil, Nat.sub_zero,
      Nat.add_zero, chi_pow_digit b M 0 hb, hchi1, Nat.mod_eq_of_lt (by omega : 0 < M),
      true_and] at h
    by_cases hR0 : R = 0
    · subst hR0
      simp only [ite_true] at hℓmod
      have h3 := h.mp rfl
      omega
    · simp only [hR0, ite_false] at hℓmod
      exact hR0 (h.mpr hℓmod).symm
  · intro ha0ne
    -- a0 档位 s=0：(a0+1)*b^0 ≤ k（k<b 且 a0<k 不直接给；用 stairH：a0≥1 有档
    -- ⟺ (a0+1)b^s ≤ k ∧ k ≤ a0*b^(s+1)：s=0 ⟺ (a0+1) ≤ k ∧ k ≤ a0*b。
    -- a0 的档位在 L=1 下必为 0：(a0+1)*b^1 ≤ k 与 k<b、a0≥1 矛盾（b^s≥b>k），
    -- 故 s=0 且 (a0+1) ≤ k、k ≤ a0*b（stairH_eq_some_iff 的 s=0 支）。
    -- ℓ>s 用 f2_long（x=0，s=0：(0+0)%M=0）；ℓ≤s 即 ℓ=0 用 f2_ell0。
    have ha01 : 1 ≤ a0 := by omega
    have hstair : stairH b a0 k = some 0 := by
      have hsome : stairH b a0 k ≠ none := by
        intro hn
        obtain ⟨t, ht1, htL, hreq⟩ :=
          (stairH_none_iff_prefix b k a0 hb hbk ha01 ha0).mp hn
        rw [hL1] at htL
        omega
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsome
      obtain ⟨hl, hr⟩ := (stairH_eq_some_iff b a0 k s hb ha01 ha0).mp hs
      have hs0 : s = 0 := by
        by_contra hsne
        have hs1 : 1 ≤ s := by omega
        have hbs : b ≤ b ^ s := by
          calc b = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ s := Nat.pow_le_pow_right hb0 hs1
        have h1 : 2 * b ≤ (a0 + 1) * b ^ s := by
          calc 2 * b ≤ (a0 + 1) * b := Nat.mul_le_mul_right b (by omega)
            _ ≤ (a0 + 1) * b ^ s := Nat.mul_le_mul_left _ hbs
        have hkb : k < b := by
          have hle1 : (Nat.digits b k).length ≤ 1 := by rw [hL1]
          by_contra hc
          push_neg at hc
          have h2 : 2 ≤ (Nat.digits b k).length := by
            by_contra hh
            push_neg at hh
            have hle : (Nat.digits b k).length ≤ 1 := by omega
            have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
            simp at hlt
            omega
          omega
        omega
      rw [hs0] at hs
      exact hs
    obtain ⟨ht1, ht2⟩ := (stairH_eq_some_iff b a0 k 0 hb ha01 ha0).mp hstair
    rw [qT_eq_iff b 0 M R k a0 _ _ hb]
    intro ℓ e he
    rcases Nat.lt_or_ge 0 ℓ with hlong | hshort
    · exact f2_long b M R k a0 a0 0 0 ℓ e hb hM0 hk ha0 ha0 ht1 ht2 (by simp) (by omega) hlong he
    · have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      have he0 : e = 0 := by simpa using he
      subst he0
      simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.one_mul]
      obtain ⟨hT, hMn⟩ := f2_ell0 b M R k a0 a0 a0 0 hb hk ha0 ha0 (by omega)
      simp only [pow_zero, Nat.one_mul] at hMn
      rw [hT, hMn]
      constructor
      · rintro ⟨-, hR⟩
        exact ⟨trivial, hR.symm⟩
      · rintro ⟨-, hR⟩
        exact ⟨rfl, hR.symm⟩

/-- 前缀无档点两带必要式（命题 3.6 反向 t≥2 段）：`res` 命中带 `ℓ-len(u)=d`
（下带 `d=t0`、上带 `d=t0-1`）且 `u<b^(ℓ-1)`（前导零支，两带 δ 同为 `−1`）
时，τ 与向上候选 `(res₂,x')` 同类 ⟹ `(x'+d-1)%M=0`。两带必要式差 1
giving `(1)%M=0` 与 `M≥2` 矛盾。命中源 `pp_band_exists`。 -/
lemma f2_prefix_band_cond (b M R k a0 res res2 x' t0 d μ : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (hres1 : 1 ≤ res) (ht02 : 2 ≤ t0)
    (h1 : res * b ^ t0 < k) (h2 : k < (res + 1) * b ^ t0)
    (hd : d = t0 ∨ d = t0 - 1)
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k)
    (hq : qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) :
    ((x' : ℤ) + (d : ℤ) - 1) % (M : ℤ) = 0 := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ℓ, hℓt, -, -, hlo, hup⟩ := pp_band_exists b M k a0 res t0 hb hM hk ha0 hres hres1 h1 h2
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen, hge⟩ :
      ∃ e u : ℕ, e < b ^ ℓ ∧ (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
        chi b 0 M u = R ∧ ℓ - (Nat.digits b u).length = d ∧ (Nat.digits b u).length ≤ ℓ - 1 := by
    rcases hd with rfl | rfl
    · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hlo R hR
      exact ⟨e, u, he, hmod, hdiv, hchi, by omega, by omega⟩
    · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hup R hR
      exact ⟨e, u, he, hmod, hdiv, hchi, by omega, by omega⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
    rw [mem_transient_iff]
    exact ⟨hmod, by rw [hdiv]; exact hchi⟩
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  have hmods : (res2 * b ^ ℓ + e) % k = (res * b ^ ℓ + e) % k :=
    f2_mod_same b k res res2 ℓ e hb hk hbk hgcd hB hℓ1 hcong
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      rw [← hdiv]; exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hult : u < b ^ (ℓ - 1) :=
    (Nat.digits_length_le_iff (show 1 < b by omega) u).mp hge
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) := by
      apply Nat.mul_lt_mul_right (by omega : 0 < b / bPart b k) |>.mpr hμB
    omega
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hu2lt : u2 < b ^ ℓ := by
    rw [hu2def, Nat.div_lt_iff_lt_mul hk]
    have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
      have e : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
      rw [Nat.mul_comm (b ^ ℓ) k]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hult2 : u < b ^ ℓ := lt_trans hult (Nat.pow_lt_pow_right hb (by omega))
  have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u2 hb hM0 hu2lt
  have hacc2Z : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
    rw [hchix'] at hacc2
    have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc2
    rw [Int.natCast_mod] at hcast
    push_cast at hcast
    have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
    have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
      rw [hchiZ, Int.emod_emod]
    have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
        ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
          (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
        Int.add_emod]
      congr 2
      rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
    rw [hsplit, hx'mod, hmod_emod] at hcast
    rw [Int.add_emod, hx'mod]
    exact hcast
  have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u hb hM0 hult2
  have htauZ : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u).length : ℤ)) % (M : ℤ) = ((R : ℤ) + (d : ℤ)) % (M : ℤ) := by
    rw [← hchiZ1]
    rw [hchi, hlen, Int.natCast_mod]
    push_cast
    ring_nf
  have hδ : padz b u2 - padz b u = (-1 : ℤ) := by
    rw [hu2eq]
    exact f2_padz_diff_one b u ℓ (μ * (b / bPart b k)) hb hA1 hAlt hult
  have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = (-1 : ℤ) := by
    unfold padz at hδ
    linarith [hδ]
  have hMne : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM0
  have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have h1 : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact hacc2Z
  have h2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u).length : ℤ)) ≡ ((R : ℤ) + (d : ℤ)) [ZMOD (M : ℤ)] := htauZ
  have h3 := Int.ModEq.sub h1 h2
  have heq : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
      (x' : ℤ) - 1 := by linarith [hδ']
  rw [heq] at h3
  have h4 := Int.ModEq.add_right ((d : ℤ)) h3
  have e5 : (R : ℤ) - ((R : ℤ) + (d : ℤ)) + (d : ℤ) = 0 := by ring
  rw [e5] at h4
  have e6 : ((x' : ℤ) - 1) + (d : ℤ) = ((x' : ℤ) + (d : ℤ) - 1) := by ring
  rw [e6] at h4
  exact h4

/-- 命题 3.6 反向 t≥2 前缀段（N1）：`res = k/b^t`（`2≤t<L`）的 τ 与任何主三元组异类。
同 β 异候选由 `f2_prefix_band_cond` 两带必要式差 1 排除；同 res 由
`f2_no_tier_same_res_ne`（`stairH_prefix_none`）；异 β 由 `nc_beta_separate`。
`α(res)=0`（`res≤k/b^2<K0`）使向下消失、候选写 `res+μK0`、`μ<B`。 -/
lemma f2_prefix_ge2_ne (b M R k a0 res res2 x' t : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (ht2 : 2 ≤ t) (htL : t < (Nat.digits b k).length) (hreseq : res = k / b ^ t) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x' * k + res2) := by
  intro hq
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  -- res ≥ 1、res < k、α(res)=0
  have hres1 : 1 ≤ res := by
    rw [hreseq]
    have h1 : b ^ t ≤ k := by
      have hlog : Nat.log b k + 1 = (Nat.digits b k).length :=
        (Nat.length_digits b k (by omega) hk.ne').symm
      have hle1 : b ^ (Nat.log b k) ≤ k := Nat.pow_log_le_self b hk.ne'
      have hle2 : b ^ t ≤ b ^ (Nat.log b k) := by
        apply Nat.pow_le_pow_right hb0
        omega
      exact le_trans hle2 hle1
    exact Nat.one_le_div_iff (pow_pos hb0 t) |>.mpr h1
  have hresK0 : res < k / bPart b k := by
    rw [hreseq]
    have h1 : k / b ^ t ≤ k / b ^ 2 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right hb0 ht2) (pow_pos hb0 2)
    have h2 : k / b ^ 2 < k / bPart b k := by
      have hble : bPart b k ≤ b := Nat.le_of_dvd hb0 hB
      have hlt : bPart b k < b ^ 2 := by
        have e : b ^ 2 = b * b := by ring
        have hbb : b < b * b := by
          have h : 1 * b < b * b := (Nat.mul_lt_mul_right hb0).mpr (by omega)
          simpa using h
        omega
      rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 2)]
      have hK0pos : 0 < k / bPart b k := by omega
      have h1 : (k / bPart b k) * bPart b k < (k / bPart b k) * b ^ 2 :=
        (Nat.mul_lt_mul_left hK0pos).mpr hlt
      have h2 : (k / bPart b k) * bPart b k = k := by
        rw [Nat.mul_comm]; exact hmul
      omega
    exact lt_of_le_of_lt h1 h2
  -- 候选分类：β 同异
  by_cases hβ : res2 % (k / bPart b k) = res % (k / bPart b k)
  · -- 写 res2 = res + μ*K0（μ = res2/K0，res<K0）
    set μ := res2 / (k / bPart b k) with hμdef
    have hres2eq : res2 = res + μ * (k / bPart b k) := by
      have e1 : (k / bPart b k) * (res2 / (k / bPart b k)) + res2 % (k / bPart b k) = res2 :=
        Nat.div_add_mod res2 _
      have e2 : res % (k / bPart b k) = res := Nat.mod_eq_of_lt hresK0
      rw [hβ, e2] at e1
      rw [← e1, hμdef]
      ring
    have hμB : μ < bPart b k := by
      have h1 : μ * (k / bPart b k) ≤ res2 := by
        rw [hres2eq]; omega
      have h2 : (k / bPart b k) * bPart b k = k := by
        rw [Nat.mul_comm]; exact hmul
      by_contra hc
      push_neg at hc
      have h3 : bPart b k * (k / bPart b k) ≤ μ * (k / bPart b k) :=
        Nat.mul_le_mul_right _ hc
      omega
    rcases Nat.eq_zero_or_pos μ with hμ0 | hμpos
    · rw [hμ0] at hres2eq
      simp only [zero_mul, add_zero] at hres2eq
      rw [hres2eq] at hq
      have hstair : stairH b res k = none := by
        rw [hreseq]
        exact stairH_prefix_none b k t hb hbk (by omega) htL (by rw [← hreseq]; exact hres1)
      exact f2_no_tier_same_res_ne b M R k a0 res x' hb hM hR hk hbk hgcd hB ha0
        ⟨hres1, hres⟩ hx' hstair hq
    · -- 两带必要式：(x'+t-1)%M=0 与 (x'+t-2)%M=0 差 1
      have hpp1 : res * b ^ t < k := by
        rw [hreseq]
        have hne : (k / b ^ t) * b ^ t < k := by
          have hle := Nat.div_mul_le_self k (b ^ t)
          have hne' : k / b ^ t * b ^ t ≠ k := by
            intro he
            have hdvd : b ^ t ∣ k := ⟨k / b ^ t, by rw [mul_comm]; exact he.symm⟩
            have : b ∣ k := by
              obtain ⟨c, hc⟩ := hdvd
              exact ⟨b ^ (t - 1) * c, by
                have ht1 : 1 ≤ t := by omega
                have e : b ^ t = b * b ^ (t - 1) := by
                  rw [← pow_succ']
                  congr 1
                  omega
                rw [hc, e]; ring⟩
            exact hbk this
          omega
        exact hne
      have hpp2 : k < (res + 1) * b ^ t := by
        rw [hreseq]
        have h := Nat.div_add_mod k (b ^ t)
        have hm : k % b ^ t < b ^ t := Nat.mod_lt _ (pow_pos hb0 t)
        have e : (k / b ^ t + 1) * b ^ t = b ^ t * (k / b ^ t) + b ^ t := by ring
        omega
      have hc1 := f2_prefix_band_cond b M R k a0 res res2 x' t t μ hb hM hR hk hbk hgcd hB
        ha0 hres hres2 hx' hres1 ht2 hpp1 hpp2 (Or.inl rfl) hres2eq hμpos hμB hq
      have hc2 := f2_prefix_band_cond b M R k a0 res res2 x' t (t - 1) μ hb hM hR hk hbk hgcd hB
        ha0 hres hres2 hx' hres1 ht2 hpp1 hpp2 (Or.inr rfl) hres2eq hμpos hμB hq
      -- 两式相减：(x'+t-1) ≡ (x'+t-2) ⟹ 1 ≡ 0 [MOD M]，M≥2 矛盾
      have hcast1 : ((x' : ℤ) + (t : ℤ) - 1) % (M : ℤ) = 0 := hc1
      have hcast2 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t)]
        simp
      rw [hcast2] at hc2
      -- hc1: (x'+t-1)%M=0，hc2: (x'+(t-1)-1)%M=0；差 1
      have g1 : (((x' : ℤ) + (t : ℤ) - 1) - ((x' : ℤ) + ((t : ℤ) - 1) - 1)) % (M : ℤ) = 0 := by
        rw [Int.sub_emod, hcast1, hc2]
        simp
      have g2 : ((x' : ℤ) + (t : ℤ) - 1) - ((x' : ℤ) + ((t : ℤ) - 1) - 1) = (1 : ℤ) := by ring
      rw [g2] at g1
      have hM2 : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have : (1 : ℤ) % (M : ℤ) = 1 :=
        Int.emod_eq_of_lt (by norm_num) (by omega)
      omega
  · exact (nc_beta_separate b M R k a0 res res2 hb hM hR hk hbk hgcd hB ha0 hres hres2
      (fun h => hβ h.symm)).2.1 x' hx' hq

/-- 命题 3.6 反向有档阻挡段（N2）：`res` 有档 `s`、阻挡层 `ℓ₀`
（`a0/b^ℓ₀=res` 且字面阻挡模条件；`R≠0` 时 `1≤ℓ₀`）时 τ 与任何主三元组异类。
先量级证 `ℓ₀<s`（`res·b^ℓ₀≤a0<k≤res·b^{s+1}` 给 `ℓ₀≤s`，`ℓ₀=s` 时模条件假）。
同 res 由 `f2_merge_same_res`（阻挡在字面 ∃ℓ\<s 内）；异 β 由分离；
同 β 向上 `μ≥1`：长层 `f2_disp_sge1_long` 给 `x'≡1-s`，短层 `ℓ₀` 直读
（`e₀=a0-res·b^ℓ₀` 命中、τ 侧 `R=0` 判、候选侧 `(x'+ℓ₀-1)%M=R`（`ℓ₀≥1`，
`f2_short_u2`+`f2_chi_padz`）或 `ℓ₀` 直读（`ℓ₀=0`））与阻挡相异。 -/
lemma f2_tiered_blocked_ne (b M R k a0 res res2 x' s ℓ₀ : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hres2 : res2 < k) (hx' : x' < M)
    (hresK0 : res < k / bPart b k)
    (ht1 : (res + 1) * b ^ s ≤ k) (ht2 : k ≤ res * b ^ (s + 1))
    (ha0div : a0 / b ^ ℓ₀ = res)
    (hblock : (if R = 0 then ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
      else ((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hℓ₀ge1 : R ≠ 0 → 1 ≤ ℓ₀)
    (hL : 2 ≤ (Nat.digits b k).length) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x' * k + res2) := by
  intro hq
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  -- 量级：res*b^ℓ₀ ≤ a0 < k ≤ res*b^(s+1) ⟹ ℓ₀ ≤ s；ℓ₀=s 时阻挡假
  have hℓ₀les : ℓ₀ ≤ s := by
    have h1 : res * b ^ ℓ₀ ≤ a0 := by
      have h := Nat.div_mul_le_self a0 (b ^ ℓ₀)
      rw [ha0div] at h
      exact h
    by_contra hc
    push_neg at hc
    have h2 : b ^ ℓ₀ ≤ b ^ (s + 1) := by
      have hle : res * b ^ ℓ₀ ≤ res * b ^ (s + 1) := le_trans h1 (le_trans ha0.le ht2)
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    have h3 : ℓ₀ ≤ s + 1 := by
      by_contra hc2
      push_neg at hc2
      have h4 : b ^ (s + 1) < b ^ ℓ₀ := Nat.pow_lt_pow_right hb hc2
      omega
    have h4 : ℓ₀ = s + 1 := by omega
    subst h4
    have h5 : res * b ^ (s + 1) ≤ a0 := h1
    omega
  have hℓ₀eq : ℓ₀ ≠ s := by
    intro heq
    subst heq
    by_cases hR0 : R = 0
    · rw [if_pos hR0] at hblock
      simp only [sub_self, Int.zero_emod] at hblock
      exact hblock rfl
    · rw [if_neg hR0] at hblock
      simp only [sub_self, zero_sub] at hblock
      -- (-R)%M = 0 与 0<R<M 矛盾
      have hRpos : (0 : ℤ) < (R : ℤ) := by exact_mod_cast (by omega : 0 < R)
      have hRlt : (R : ℤ) < (M : ℤ) := by exact_mod_cast hR
      have h1 : (-(R : ℤ)) % (M : ℤ) = (M : ℤ) - (R : ℤ) := by
        have h2 : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (by omega) hRlt
        have hne : ¬ (M : ℤ) ∣ (R : ℤ) := by
          intro hd
          obtain ⟨c, hc⟩ := hd
          have hcpos : 0 < c := by
            by_contra hc0
            have hle : c ≤ 0 := by omega
            have : (M : ℤ) * c ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast Nat.zero_le M) hle
            omega
          have hge : (M : ℤ) ≤ (R : ℤ) := by
            calc (M : ℤ) = (M : ℤ) * 1 := by ring
              _ ≤ (M : ℤ) * c :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hcpos) (by omega)
              _ = (R : ℤ) := by rw [← hc]
          omega
        rw [Int.neg_emod, if_neg hne, h2]
        simp
      rw [h1] at hblock
      omega
  have hℓ₀lts : ℓ₀ < s := by omega
  have hs1 : 1 ≤ s := by omega
  -- 候选分类
  by_cases hβ : res2 % (k / bPart b k) = res % (k / bPart b k)
  · set μ := res2 / (k / bPart b k) with hμdef
    have hres2eq : res2 = res + μ * (k / bPart b k) := by
      have e1 : (k / bPart b k) * (res2 / (k / bPart b k)) + res2 % (k / bPart b k) = res2 :=
        Nat.div_add_mod res2 _
      have e2 : res % (k / bPart b k) = res := Nat.mod_eq_of_lt hresK0
      rw [hβ, e2] at e1
      rw [← e1, hμdef]
      ring
    have hμB : μ < bPart b k ∨ μ = 0 := by
      by_cases hμ0 : μ = 0
      · exact Or.inr hμ0
      · left
        have h1 : μ * (k / bPart b k) ≤ res2 := by rw [hres2eq]; omega
        have h2 : (k / bPart b k) * bPart b k = k := by
          rw [Nat.mul_comm]; exact hmul
        by_contra hc
        push_neg at hc
        have h3 : bPart b k * (k / bPart b k) ≤ μ * (k / bPart b k) :=
          Nat.mul_le_mul_right _ hc
        omega
    rcases Nat.eq_zero_or_pos μ with hμ0 | hμpos
    · rw [hμ0] at hres2eq
      simp only [zero_mul, add_zero] at hres2eq
      rw [hres2eq] at hq
      have hmerge := (f2_merge_same_res b M R k a0 res x' s hb hM hR hk hbk hgcd hB ha0
        hres hx' ⟨ht1, ht2⟩ hL).mp hq
      exact hmerge.2 ⟨ℓ₀, hℓ₀lts, ha0div, hblock⟩
    · have hμB : μ < bPart b k := hμB.resolve_right (by omega)
      -- 长层必要式
      have hx'cond : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0 :=
        f2_disp_sge1_long b M R k a0 res res2 x' s μ hb hM hR hk hbk hgcd hB ha0 hres.2 hres2
          hx' ht1 ht2 hs1 hres2eq hμpos hμB hq
      -- 短层命中 e₀ = a0 - res*b^ℓ₀
      set e₀ := a0 - res * b ^ ℓ₀ with he₀def
      have hle1 : res * b ^ ℓ₀ ≤ a0 := by
        have h := Nat.div_mul_le_self a0 (b ^ ℓ₀)
        rw [ha0div] at h
        exact h
      have hlt1 : a0 < (res + 1) * b ^ ℓ₀ := by
        have h := Nat.div_add_mod a0 (b ^ ℓ₀)
        have hm : a0 % b ^ ℓ₀ < b ^ ℓ₀ := Nat.mod_lt _ (pow_pos hb0 ℓ₀)
        rw [ha0div] at h
        have e : (res + 1) * b ^ ℓ₀ = b ^ ℓ₀ * res + b ^ ℓ₀ := by ring
        omega
      have he₀lt : e₀ < b ^ ℓ₀ := by
        have e : (res + 1) * b ^ ℓ₀ = res * b ^ ℓ₀ + b ^ ℓ₀ := by ring
        omega
      have hV : res * b ^ ℓ₀ + e₀ = a0 := by omega
      have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
      have hsh : (res + 1) * b ^ ℓ₀ ≤ k :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hℓ₀lts.le)) ht1
      -- τ 侧短层读出：u=0、V=a0 ⟹ 成员 ⟺ R=0
      have hu0 : (res * b ^ ℓ₀ + e₀) / k = 0 := by
        rw [Nat.div_eq_of_lt]
        have e : (res + 1) * b ^ ℓ₀ = res * b ^ ℓ₀ + b ^ ℓ₀ := by ring
        omega
      have htau : inT b 0 M R k a0 (res * b ^ ℓ₀ + e₀) ↔ R = 0 := by
        rw [mem_transient_iff, hu0, hV, Nat.mod_eq_of_lt ha0, chi_zero]
        exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
      -- 候选侧短层读出
      have hmain : inT b 0 M R k a0 ((b ^ x' * k + res2) * b ^ ℓ₀ + e₀) ↔
          ((x' : ℤ) + (ℓ₀ : ℤ) - 1) % (M : ℤ) = (R : ℤ) := by
        rcases Nat.eq_zero_or_pos ℓ₀ with hℓ₀z | hℓ₀pos
        · subst hℓ₀z
          have hres_a0 : res = a0 := by
            have h2 : a0 / b ^ 0 = res := ha0div
            simp only [pow_zero, Nat.mul_one, Nat.div_one] at h2
            omega
          have he00 : e₀ = 0 := by
            have h : res * b ^ 0 + e₀ = a0 := hV
            simp only [pow_zero, Nat.mul_one] at h
            omega
          have hR0 : R = 0 := by
            by_contra hc
            have := hℓ₀ge1 hc
            omega
          have hres2a0 : res2 ≠ a0 := by
            rw [hres2eq]
            have h1 : 0 < μ * (k / bPart b k) := Nat.mul_pos hμpos (by omega)
            omega
          rw [he00] at hV ⊢
          obtain ⟨-, hMn⟩ := f2_ell0 b M R k a0 res res2 x' hb hk hres.2 hres2 hx'
          simp only [pow_zero, Nat.mul_one, Nat.add_zero, Nat.cast_zero, zero_sub] at hMn ⊢
          rw [hMn]
          subst hR0
          simp only [Nat.cast_zero] at *
          rw [if_true] at hblock
          constructor
          · rintro ⟨h1, -⟩
            exact absurd h1 hres2a0
          · intro h1
            have h2 : ((x' : ℤ) - 1) % (M : ℤ) = 0 := by
              have hh := h1
              rw [show ((x' : ℤ) + (0 : ℤ) - 1) = ((x' : ℤ) - 1) by ring] at hh
              exact hh
            have h3 : ((x' : ℤ) + (s : ℤ) - 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hx'cond
            have h4 : ((x' : ℤ) - 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := h2
            have h5 := Int.ModEq.sub h3 h4
            have e1 : ((x' : ℤ) + (s : ℤ) - 1) - ((x' : ℤ) - 1) = (s : ℤ) := by ring
            rw [e1] at h5
            exfalso
            apply hblock
            have h6 : ((0 : ℤ) - (s : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
              have h7 := Int.ModEq.neg h5
              simpa using h7
            exact h6
        · -- ℓ₀ ≥ 1：f2_short_u2 给 u₂=D、padz=0、len=ℓ₀
          have hchix' : chi b 0 M (b ^ x') = x' := by
            rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
          have hu1pos : 1 ≤ b / bPart b k :=
            Nat.div_pos (Nat.le_of_dvd hb0 hB) (by omega)
          have hμu1 : 1 ≤ μ * (b / bPart b k) ∧ μ * (b / bPart b k) < b := by
            refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
            have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
            have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
              Nat.mul_lt_mul_right hu1pos |>.mpr hμB
            omega
          obtain ⟨-, hu2eq, hpadzD, hlenD⟩ :=
            f2_short_u2 b k res ℓ₀ e₀ μ hb hk hbk hgcd hB hres.2 hℓ₀pos hμpos hμu1 hu0
          rw [← hres2eq] at hu2eq
          have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := hβ
          have hmods : (res2 * b ^ ℓ₀ + e₀) % k = (res * b ^ ℓ₀ + e₀) % k :=
            f2_mod_same b k res res2 ℓ₀ e₀ hb hk hbk hgcd hB hℓ₀pos hcong
          have hmod2 : (res2 * b ^ ℓ₀ + e₀) % k = a0 := by
            rw [hmods, hV, Nat.mod_eq_of_lt ha0]
          rw [mem_main_iff b M R k a0 res2 (b ^ x') ℓ₀ e₀ hb hk hres2 (pow_pos hb0 x') he₀lt,
            hchix', hu2eq, hmod2]
          simp only [true_and]
          -- ℤ 桥：(x' + chi(D) + (ℓ₀-len D))%M = R ⟺ (x'+ℓ₀-1)%M = R
          have hDlt : μ * (b / bPart b k) * b ^ (ℓ₀ - 1) < b ^ ℓ₀ := by
            have hpow : b ^ ℓ₀ = b * b ^ (ℓ₀ - 1) := by
              obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ₀ = ℓ' + 1 := ⟨ℓ₀ - 1, by omega⟩
              rw [pow_succ']
              simp [Nat.add_sub_cancel]
            rw [hpow]
            exact Nat.mul_lt_mul_right (pow_pos hb0 _) |>.mpr hμu1.2
          have hbridge := f2_chi_padz b M ℓ₀ (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) hb hM0 hDlt
          have hcountD : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).count 0 : ℤ) =
              (ℓ₀ : ℤ) - 1 := by
            unfold padz at hpadzD
            rw [hlenD] at hpadzD
            omega
          have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
          have hmod_emod : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) +
              (ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
              ((ℓ₀ : ℤ) - 1) % (M : ℤ) := by
            have h1 : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) +
                (ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
                (((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).count 0 : ℤ) + (ℓ₀ : ℤ) -
                  ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℤ)) % (M : ℤ) := by
              rw [hbridge, Int.emod_emod]
            rw [h1, hcountD, hlenD]
            congr 1
            ring
          constructor
          · intro hacc
            have hcc : (((x' + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) +
                (ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length)) % M : ℕ) : ℤ) =
                (R : ℤ) := by exact_mod_cast hacc
            rw [Int.natCast_mod] at hcc
            push_cast at hcc
            have hsplit : ((x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
                ((x' : ℤ) % (M : ℤ) + (((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) +
                  (ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
              rw [show (x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                  ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ) =
                  (x' : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                    ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ)) from by ring,
                Int.add_emod]
              congr 2
              rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
            rw [hsplit, hx'mod, hmod_emod] at hcc
            rw [show ((x' : ℤ) + (ℓ₀ : ℤ) - 1) = (x' : ℤ) + ((ℓ₀ : ℤ) - 1) by ring,
              Int.add_emod, hx'mod]
            exact hcc
          · intro hcc
            have hsplit : ((x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
                (R : ℤ) := by
              rw [show (x' : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                  ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ) =
                  (x' : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                    ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ)) from by ring,
                Int.add_emod, hx'mod]
              have h2 : ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) : ℤ) +
                  ((ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
                  ((ℓ₀ : ℤ) - 1) % (M : ℤ) := by
                have hh := hmod_emod
                rw [Int.natCast_mod, Int.emod_emod] at hh
                push_cast at hh
                exact hh
              rw [h2]
              have h3 : ((x' : ℤ) + ((ℓ₀ : ℤ) - 1)) % (M : ℤ) = (R : ℤ) := by
                have := hcc
                rwa [show (x' : ℤ) + (ℓ₀ : ℤ) - 1 = (x' : ℤ) + ((ℓ₀ : ℤ) - 1) by ring] at this
              nth_rewrite 1 [← hx'mod]
              rw [← Int.add_emod]
              exact h3
            have hcast : (((x' + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ₀ - 1)) +
                (ℓ₀ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ₀ - 1))).length)) % M : ℕ) : ℤ) =
                (R : ℤ) := by
              rw [Int.natCast_mod]
              push_cast
              exact hsplit
            exact_mod_cast hcast
      -- 两侧成员性相异：τ ⟺ R=0；候选 ⟺ (x'+ℓ₀-1)%M=R；长层 + 阻挡联立
      have hmem := hall ℓ₀ e₀ he₀lt
      rw [htau] at hmem
      by_cases hR0 : R = 0
      · subst hR0
        have hτT : inT b 0 M 0 k a0 (res * b ^ ℓ₀ + e₀) := htau.mpr rfl
        have hMT := hmem.mp rfl
        rw [hmain] at hMT
        -- hMT: (x'+ℓ₀-1)%M = 0；hx'cond: (x'+s-1)%M=0 ⟹ (ℓ₀-s)%M=0 与阻挡矛盾
        rw [if_pos rfl] at hblock
        have hMne : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM0
        have h1 : ((x' : ℤ) + (s : ℤ) - 1) ≡ ((x' : ℤ) + (ℓ₀ : ℤ) - 1) [ZMOD (M : ℤ)] := by
          have e1 : ((x' : ℤ) + (s : ℤ) - 1) % (M : ℤ) = 0 := hx'cond
          have e2 : ((x' : ℤ) + (ℓ₀ : ℤ) - 1) % (M : ℤ) = 0 := hMT
          rw [Int.ModEq, e1, e2]
        have h2 := Int.ModEq.add_right ((-(x' : ℤ) + 1)) h1
        have e3 : ((x' : ℤ) + (s : ℤ) - 1) + (-(x' : ℤ) + 1) = (s : ℤ) := by ring
        have e4 : ((x' : ℤ) + (ℓ₀ : ℤ) - 1) + (-(x' : ℤ) + 1) = (ℓ₀ : ℤ) := by ring
        rw [e3, e4] at h2
        have h5 : ((ℓ₀ : ℤ) - (s : ℤ)) % (M : ℤ) = 0 := by
          have h6 := Int.ModEq.add_right (-(s : ℤ)) h2
          have h8 := h6.symm
          have h9 : ((ℓ₀ : ℤ) - (s : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := by
            simpa [sub_eq_add_neg] using h8
          exact h9
        exact hblock h5
      · have hτF : ¬ inT b 0 M R k a0 (res * b ^ ℓ₀ + e₀) := by
          rw [htau]; exact hR0
        have hMF : ¬ inT b 0 M R k a0 ((b ^ x' * k + res2) * b ^ ℓ₀ + e₀) :=
          fun h => hR0 ((hmem).mpr h)
        rw [hmain] at hMF
        apply hMF
        -- 阻挡 + 长层 ⟹ (x'+ℓ₀-1)%M = R
        rw [if_neg hR0] at hblock
        have h1 : ((x' : ℤ) + (ℓ₀ : ℤ) - 1) ≡ ((ℓ₀ : ℤ) - (s : ℤ)) [ZMOD (M : ℤ)] := by
          have h2 : ((x' : ℤ) + (s : ℤ) - 1) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hx'cond
          have h3 := Int.ModEq.add_right ((ℓ₀ : ℤ) - (s : ℤ)) h2
          have e1 : ((x' : ℤ) + (s : ℤ) - 1) + ((ℓ₀ : ℤ) - (s : ℤ)) =
              (x' : ℤ) + (ℓ₀ : ℤ) - 1 := by ring
          rw [e1, zero_add] at h3
          exact h3
        have h2 : ((ℓ₀ : ℤ) - (s : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
          have h3 : ((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0 := hblock
          have h4 := Int.ModEq.add_right ((R : ℤ)) (show ((ℓ₀ : ℤ) - (s : ℤ) - (R : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] from h3)
          simpa using h4
        have h3 := Int.ModEq.trans h1 h2
        have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
        rw [Int.ModEq, hRmodZ] at h3
        exact h3
  · exact (nc_beta_separate b M R k a0 res res2 hb hM hR hk hbk hgcd hB ha0 hres.2 hres2
      (fun h => hβ h.symm)).2.1 x' hx' hq

/-- c 支长层必要式（命题 3.6(c) 反向例外段）：res=c=k/b、向上候选同类则 x' 模 M 为 0。
上带命中（pp_band_exists t0=1 上带 len=ℓ）加 f2_padz_top_zero（δ=0、d=0）。
仿 f2_disp_s0_up_long 证明体。 -/
lemma f2_disp_c_long_nec (b M R k a0 res res2 x' μ : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres2 : res2 < k) (hx' : x' < M)
    (hres1 : 1 ≤ res)
    (hpp1 : res * b ^ 1 < k) (hpp2 : k < (res + 1) * b ^ 1)
    (hres2eq : res2 = res + μ * (k / bPart b k)) (hμ1 : 1 ≤ μ)
    (hμB : μ < bPart b k)
    (hq : qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) :
    (x' : ℤ) % (M : ℤ) = 0 := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨ℓ, hℓt, -, -, -, hup⟩ := pp_band_exists b M k a0 res 1 hb hM hk ha0 hres hres1 hpp1 hpp2
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hup R hR
  have hlenℓ : (Nat.digits b u).length = ℓ := by omega
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
    rw [mem_transient_iff]
    exact ⟨hmod, by rw [hdiv]; exact hchi⟩
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res2 (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  have hcong : res2 % (k / bPart b k) = res % (k / bPart b k) := by
    rw [hres2eq, mul_comm μ (k / bPart b k), Nat.add_mul_mod_self_left]
  set u2 := (res2 * b ^ ℓ + e) / k with hu2def
  have hℓ1 : 1 ≤ ℓ := by omega
  have hdisp := f2_disp_div b k res ℓ e μ hb hk hbk hgcd hB hℓ1
  rw [← hres2eq] at hdisp
  have hu2eq : u2 = u + μ * (b / bPart b k) * b ^ (ℓ - 1) := by
    have hdecomp : res * b ^ ℓ + e = k * u + (res * b ^ ℓ + e) % k := by
      rw [← hdiv]; exact (Nat.div_add_mod _ _).symm
    have hmodlt : (res * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
    rw [hu2def, hdisp, hdecomp]
    rw [show k * u + (res * b ^ ℓ + e) % k + (μ * (b / bPart b k) * b ^ (ℓ - 1)) * k =
        k * (u + μ * (b / bPart b k) * b ^ (ℓ - 1)) + (res * b ^ ℓ + e) % k by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by
      obtain ⟨hB2, -, -, -, -⟩ := bPart_basic b k hb hk hbk hgcd hB
      omega)
  have hA1 : 1 ≤ μ * (b / bPart b k) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hAlt : μ * (b / bPart b k) < b := by
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) := by
      exact Nat.mul_lt_mul_right hu1pos |>.mpr hμB
    omega
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hu2lt : u2 < b ^ ℓ := by
    rw [hu2def, Nat.div_lt_iff_lt_mul hk]
    have h1 : res2 * b ^ ℓ + e < (res2 + 1) * b ^ ℓ := by
      have e : (res2 + 1) * b ^ ℓ = res2 * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h2 : (res2 + 1) * b ^ ℓ ≤ b ^ ℓ * k := by
      rw [Nat.mul_comm (b ^ ℓ) k]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- 最高位分解：q = u / b^(ℓ-1) ∈ [1,b)，w = u % b^(ℓ-1)，u₂ 最高位 q+A < b（u₂<b^ℓ）
  set q := u / b ^ (ℓ - 1) with hqdef
  set w := u % b ^ (ℓ - 1) with hwdef
  have hpowpos : 0 < b ^ (ℓ - 1) := pow_pos hb0 _
  have hudecomp : u = q * b ^ (ℓ - 1) + w := by
    have h := (Nat.div_add_mod u (b ^ (ℓ - 1))).symm
    rw [Nat.mul_comm] at h
    exact h
  have hwlt : w < b ^ (ℓ - 1) := Nat.mod_lt _ hpowpos
  have hq1 : 1 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le hpowpos]
    have h1 : b ^ (ℓ - 1) ≤ u := by
      have h2 : (Nat.digits b u).length = ℓ := hlenℓ
      have h4 : b ^ (ℓ - 1) ≤ u := by
        by_contra hc
        push_neg at hc
        have h5 : u < b ^ (ℓ - 1) := hc
        have h6 : (Nat.digits b u).length ≤ ℓ - 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) u).mpr h5
        omega
      exact h4
    calc 1 * b ^ (ℓ - 1) = b ^ (ℓ - 1) := Nat.one_mul _
      _ ≤ u := h1
  have hqA : q + μ * (b / bPart b k) < b := by
    have h1 : u2 = (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) + w := by
      rw [hu2eq, hudecomp]; ring
    have h2 : (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) ≤ u2 := by
      rw [h1]; exact Nat.le_add_right _ _
    by_contra hc
    push_neg at hc
    have h3 : b * b ^ (ℓ - 1) ≤ (q + μ * (b / bPart b k)) * b ^ (ℓ - 1) :=
      Nat.mul_le_mul_right _ hc
    have hpow : b * b ^ (ℓ - 1) = b ^ ℓ := by
      cases ℓ with
      | zero => omega
      | succ n => rw [pow_succ']; simp
    omega
  have hδ : padz b u2 - padz b u = 0 := by
    rw [hu2eq]
    exact f2_padz_top_zero b u ℓ (μ * (b / bPart b k)) q w hb hℓ1 hudecomp hwlt hq1 hqA hA1
  have hδ' : (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) = 0 := by
    unfold padz at hδ
    linarith [hδ]
  -- ℤ 化同段一（hacc2Z/htauZ），δ=0 给 x'≡0
  have hult2 : u < b ^ ℓ := by
    have h1 : (Nat.digits b u).length = ℓ := hlenℓ
    exact (Nat.digits_length_le_iff (show 1 < b by omega) u).mp (by omega)
  have hchiZ : (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u2 hb hM0 hu2lt
  have hacc2Z : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u2).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
    rw [hchix'] at hacc2
    have hcast : (((x' + chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc2
    rw [Int.natCast_mod] at hcast
    push_cast at hcast
    have hx'mod : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
    have hmod_emod : ((((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
        (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u2).length : ℤ)) % (M : ℤ) := by
      rw [hchiZ, Int.emod_emod]
    have hsplit : ((x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) % (M : ℤ) =
        ((x' : ℤ) % (M : ℤ) + (((chi b 0 M u2 + (ℓ - (Nat.digits b u2).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [show (x' : ℤ) + (chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ) =
          (x' : ℤ) + ((chi b 0 M u2 : ℤ) + ((ℓ - (Nat.digits b u2).length : ℕ) : ℤ)) from by ring,
        Int.add_emod]
      congr 2
      rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
    rw [hsplit, hx'mod, hmod_emod] at hcast
    rw [Int.add_emod, hx'mod]
    exact hcast
  have hchiZ1 : (((chi b 0 M u + (ℓ - (Nat.digits b u).length)) % M : ℕ) : ℤ) =
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) % (M : ℤ) :=
    f2_chi_padz b M ℓ u hb hM0 hult2
  have htauZ : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b u).length : ℤ)) % (M : ℤ) = (R : ℤ) := by
    rw [← hchiZ1]
    have hd : ℓ - (Nat.digits b u).length = 0 := by
      have h1 : (Nat.digits b u).length = ℓ := hlenℓ
      omega
    rw [hchi, hd, Int.natCast_mod]
    push_cast
    simp only [add_zero]
    exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
    Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
  have h1 : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact hacc2Z
  have h2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, hRmodZ]
    exact htauZ
  have h3 := Int.ModEq.sub h1 h2
  have heq : ((x' : ℤ) + (((Nat.digits b u2).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b u2).length : ℤ))) -
      (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
      (x' : ℤ) := by linarith [hδ']
  rw [heq] at h3
  have e5 : (R : ℤ) - (R : ℤ) = 0 := by ring
  rw [e5] at h3
  exact h3


/-- 命题 3.6(c) 反向例外段：R=0、res=c、(a0=c 或 (B=2 且 a0=c+K0)) 时 τ_c 与任何主三元组异类。
同 res 由无档段；异 β 由分离；μ≥1 由 ℓ=0 直读（a0=c 支 τ 真候选假；
B=2 支 μ=1（μ<B=2）长层定 x'=0 后 ℓ=0 候选真 τ 假）。 -/
lemma f2_c_exc_ne (b M R k a0 res2 x' : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres2 : res2 < k) (hx' : x' < M)
    (hL : 2 ≤ (Nat.digits b k).length)
    (hexc : a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k))
    (hR0 : R = 0) :
    qT b 0 M R k a0 (k / b) ≠ qT b 0 M R k a0 (b ^ x' * k + res2) := by
  intro hq
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  set c := k / b with hcdef
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hc1 : 1 ≤ c := by
    rw [hcdef]
    have hbk_lt : b < k := by
      by_contra hc
      push_neg at hc
      rcases eq_or_lt_of_le hc with heq | hlt
      · exact hbk ⟨1, by rw [heq]; simp⟩
      · have hle1 : (Nat.digits b k).length ≤ 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hlt)
        omega
    exact Nat.one_le_div_iff (by omega) |>.mpr hbk_lt.le
  have hclt : c < k := by
    rw [hcdef]
    exact Nat.div_lt_self hk (by omega)
  have hcK0 : c < k / bPart b k := by
    have hcb : c * b ≤ k := Nat.div_mul_le_self k b
    have hlt : c * bPart b k < c * b := (Nat.mul_lt_mul_left (by omega : 0 < c)).mpr hBlt
    have h1 : c * bPart b k < k := lt_of_lt_of_le hlt hcb
    have h2 : c * bPart b k < (k / bPart b k) * bPart b k := by
      rw [Nat.mul_comm (k / bPart b k) (bPart b k), hmul]
      exact h1
    exact (Nat.mul_lt_mul_right hBpos).mp h2
  by_cases hβ : res2 % (k / bPart b k) = c % (k / bPart b k)
  · set μ := res2 / (k / bPart b k) with hμdef
    have hres2eq : res2 = c + μ * (k / bPart b k) := by
      have e1 : (k / bPart b k) * (res2 / (k / bPart b k)) + res2 % (k / bPart b k) = res2 :=
        Nat.div_add_mod res2 _
      have e2 : c % (k / bPart b k) = c := Nat.mod_eq_of_lt hcK0
      rw [hβ, e2] at e1
      rw [← e1, hμdef]
      ring
    rcases Nat.eq_zero_or_pos μ with hμ0 | hμpos
    · rw [hμ0] at hres2eq
      simp only [zero_mul, add_zero] at hres2eq
      rw [hres2eq] at hq
      have hstair : stairH b c k = none := by
        rw [hcdef]
        have hpos : 1 ≤ k / b ^ 1 := by simpa using hc1
        have h := stairH_prefix_none b k 1 hb hbk (by omega) (by omega) hpos
        simpa using h
      exact f2_no_tier_same_res_ne b M R k a0 c x' hb hM hR hk hbk hgcd hB ha0
        ⟨hc1, hclt⟩ hx' hstair hq
    · have hμB : μ < bPart b k := by
        have h1 : μ * (k / bPart b k) ≤ res2 := by rw [hres2eq]; omega
        have h2 : (k / bPart b k) * bPart b k = k := by
          rw [Nat.mul_comm]; exact hmul
        by_contra hc
        push_neg at hc
        have h3 : bPart b k * (k / bPart b k) ≤ μ * (k / bPart b k) :=
          Nat.mul_le_mul_right _ hc
        omega
      obtain ⟨hT, hMn⟩ := f2_ell0 b M R k a0 c res2 x' hb hk hclt hres2 hx'
      have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
      have h00 := hall 0 0 (by simp)
      simp only [pow_zero, Nat.mul_one, Nat.add_zero] at h00
      rw [hT, hMn] at h00
      rcases hexc with h1 | ⟨hB2eq, h1⟩
      · -- a0=c：τ 真（c=a0∧R=0）、候选假（res2≠a0）
        have hres2a0 : res2 ≠ a0 := by
          rw [hres2eq, ← h1]
          have hpos : 0 < μ * (k / bPart b k) := Nat.mul_pos hμpos (by omega)
          omega
        have hτT : (c = a0 ∧ R = 0) := ⟨h1.symm, hR0⟩
        have hMT := h00.mp hτT
        exact hres2a0 hMT.1
      · -- B=2∧a0=c+K0：μ=1、长层 x'=0，ℓ=0 候选真 τ 假
        have hμ1 : μ = 1 := by omega
        rw [hμ1] at hres2eq
        have hres2a0 : res2 = a0 := by
          rw [hres2eq]
          simp only [one_mul]
          exact h1.symm
        have hpp1 : c * b ^ 1 < k := by
          have hle : c * b ≤ k := Nat.div_mul_le_self k b
          have hne : c * b ≠ k := by
            intro he
            exact hbk ⟨c, by rw [mul_comm]; exact he.symm⟩
          simp only [pow_one]
          omega
        have hpp2 : k < (c + 1) * b ^ 1 := by
          have h := Nat.div_add_mod k b
          have hm : k % b < b := Nat.mod_lt _ hb0
          simp only [pow_one]
          have e : (c + 1) * b = b * c + b := by ring
          have h2 : b * c = b * (k / b) := by rw [hcdef]
          omega
        have hx'0 : x' = 0 := by
          have hnec := f2_disp_c_long_nec b M R k a0 c res2 x' 1 hb hM hR hk hbk hgcd hB ha0
            hclt hres2 hx' hc1 hpp1 hpp2 hres2eq (by omega) (by omega) hq
          have h2 : (x' : ℤ) % (M : ℤ) = (x' : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx')
          rw [h2] at hnec
          exact_mod_cast hnec
        have hMT : (res2 = a0 ∧ x' = R) := ⟨hres2a0, by rw [hx'0, hR0]⟩
        have hτT := h00.mpr hMT
        have hca0 : c ≠ a0 := by
          have hK0pos : 0 < k / bPart b k := by omega
          omega
        exact hca0 hτT.1
  · exact (nc_beta_separate b M R k a0 c res2 hb hM hR hk hbk hgcd hB ha0 hclt hres2
      (fun h => hβ h.symm)).2.1 x' hx' hq

/-- 命题 3.6 组装（Aux 版，签名与 Base2 nc_merge_iff 同，BlkPf/ncFailPf 字面）：
正向：有档 f2_merge_tiered_pos；无档 t=1（c）f2_merge_c_pos，t≥2 由 ¬ncFailPf 第二项排除。
反向：四析取项各由 f2_prefix_ge2_ne（t≥2）/f2_tiered_blocked_ne（Blk）/f2_c_exc_ne（c 例外）排除。 -/
lemma f2_merge_iff (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    (∃ x : ℕ, x < M ∧ qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res)) ∨
    (∃ res2 x' : ℕ, res2 < k ∧ x' < M ∧ res2 % (k / bPart b k) = res % (k / bPart b k) ∧
      qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) ↔
      ¬ ncFailPf b M R k a0 res := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  constructor
  · -- 合并 ⟹ ¬fail
    rintro (⟨x, hx, hq⟩ | ⟨res2, x', hres2, hx', -, hq⟩)
    · -- 同 res 候选：统一成 (res2:=res, x':=x) 形处理
      intro hf
      rcases hf with h0 | ⟨t, ht2, htL, hreq⟩ |
        ⟨ℓ₀, -, ha0div, hblk, hℓ₀ge1⟩ | ⟨hR0, hresc, hexc⟩
      · omega
      · exact f2_prefix_ge2_ne b M R k a0 res res x t hb hM hR hk hbk hgcd hB ha0
          hres.2 hres.2 hx ht2 htL hreq hq
      · obtain ⟨-, s, -, ht1l, ht2r, hblock⟩ := hblk
        rw [ha0div] at ht1l ht2r
        have hresK0 : res < k / bPart b k := by
          have hBle : bPart b k ≤ b := Nat.le_of_dvd hb0 hB
          have hrb : res * b < k := by
            by_cases hR0 : R = 0
            · by_cases hℓ0 : ℓ₀ = 0
              · subst hℓ0
                rw [if_pos hR0] at hblock
                have hs1 : 1 ≤ s := by
                  by_contra hc
                  have hs0 : s = 0 := by omega
                  subst hs0
                  simp only [Nat.cast_zero, sub_zero, Int.zero_emod] at hblock
                  exact hblock rfl
                have h1 : (res + 1) * b ≤ (res + 1) * b ^ s :=
                  Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hs1)
                have e : (res + 1) * b = res * b + b := by ring
                omega
              · have hℓ1 : 1 ≤ ℓ₀ := by omega
                have h1 : res * b ≤ res * b ^ ℓ₀ :=
                  Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
                have h2 : res * b ^ ℓ₀ ≤ a0 := by
                  rw [← ha0div]
                  exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
                omega
            · have hℓ1 : 1 ≤ ℓ₀ := hℓ₀ge1 hR0
              have h1 : res * b ≤ res * b ^ ℓ₀ :=
                Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
              have h2 : res * b ^ ℓ₀ ≤ a0 := by
                rw [← ha0div]
                exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
              omega
          have h3 : res * bPart b k < (k / bPart b k) * bPart b k := by
            have h4 : res * bPart b k ≤ res * b := Nat.mul_le_mul_left res hBle
            have h5 : (k / bPart b k) * bPart b k = k := by
              rw [Nat.mul_comm]; exact hmul
            omega
          exact (Nat.mul_lt_mul_right hBpos).mp h3
        exact f2_tiered_blocked_ne b M R k a0 res res x s ℓ₀ hb hM hR hk hbk hgcd hB ha0
          hres hres.2 hx hresK0 ht1l ht2r ha0div hblock hℓ₀ge1 hL hq
      · subst hresc
        exact f2_c_exc_ne b M R k a0 (k / b) x hb hM hR hk hbk hgcd hB ha0 hres.2 hx hL hexc hR0 hq
    · intro hf
      rcases hf with h0 | ⟨t, ht2, htL, hreq⟩ |
        ⟨ℓ₀, -, ha0div, hblk, hℓ₀ge1⟩ | ⟨hR0, hresc, hexc⟩
      · omega
      · exact f2_prefix_ge2_ne b M R k a0 res res2 x' t hb hM hR hk hbk hgcd hB ha0
          hres.2 hres2 hx' ht2 htL hreq hq
      · obtain ⟨-, s, -, ht1l, ht2r, hblock⟩ := hblk
        rw [ha0div] at ht1l ht2r
        have hresK0 : res < k / bPart b k := by
          have hBle : bPart b k ≤ b := Nat.le_of_dvd hb0 hB
          have hrb : res * b < k := by
            by_cases hR0 : R = 0
            · by_cases hℓ0 : ℓ₀ = 0
              · subst hℓ0
                rw [if_pos hR0] at hblock
                have hs1 : 1 ≤ s := by
                  by_contra hc
                  have hs0 : s = 0 := by omega
                  subst hs0
                  simp only [Nat.cast_zero, sub_zero, Int.zero_emod] at hblock
                  exact hblock rfl
                have h1 : (res + 1) * b ≤ (res + 1) * b ^ s :=
                  Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hs1)
                have e : (res + 1) * b = res * b + b := by ring
                omega
              · have hℓ1 : 1 ≤ ℓ₀ := by omega
                have h1 : res * b ≤ res * b ^ ℓ₀ :=
                  Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
                have h2 : res * b ^ ℓ₀ ≤ a0 := by
                  rw [← ha0div]
                  exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
                omega
            · have hℓ1 : 1 ≤ ℓ₀ := hℓ₀ge1 hR0
              have h1 : res * b ≤ res * b ^ ℓ₀ :=
                Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
              have h2 : res * b ^ ℓ₀ ≤ a0 := by
                rw [← ha0div]
                exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
              omega
          have h3 : res * bPart b k < (k / bPart b k) * bPart b k := by
            have h4 : res * bPart b k ≤ res * b := Nat.mul_le_mul_left res hBle
            have h5 : (k / bPart b k) * bPart b k = k := by
              rw [Nat.mul_comm]; exact hmul
            omega
          exact (Nat.mul_lt_mul_right hBpos).mp h3
        exact f2_tiered_blocked_ne b M R k a0 res res2 x' s ℓ₀ hb hM hR hk hbk hgcd hB ha0
          hres hres2 hx' hresK0 ht1l ht2r ha0div hblock hℓ₀ge1 hL hq
      · subst hresc
        exact f2_c_exc_ne b M R k a0 res2 x' hb hM hR hk hbk hgcd hB ha0 hres2 hx' hL hexc hR0 hq
  · -- ¬fail ⟹ 合并
    intro hnfail
    by_cases hst : stairH b res k = none
    · obtain ⟨t, ht1, htL, hreq⟩ :=
        (stairH_none_iff_prefix b k res hb hbk hres.1 hres.2).mp hst
      rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
      · -- res = c
        have hresc : res = k / b := by
          rw [hreq]
          simp
        subst hresc
        right
        exact f2_merge_c_pos b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL hnfail
      · exfalso
        exact hnfail (Or.inr (Or.inl ⟨t, ht2, htL, hreq⟩))
    · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hst
      have htier : (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1) :=
        (stairH_eq_some_iff b res k s hb hres.1 hres.2).mp hs
      exact f2_merge_tiered_pos b M R k a0 res s hb hM hR hk hbk hgcd hB ha0 hres hL htier hnfail

/-- 命题 3.3 补段（res=0、res2=μK0）：τ₀ 与 (μK0,x) 异类。
e=a0 命中（ℓ 大）：τ 侧 u=0 成员 ⟺ R=0；候选侧 u₂=D 成员 ⟺ (x+ℓ-1)%M=R（ℤ 桥）。
选 ℓ 使 (x+ℓ)%M = U（U=R≠0 时、U=0 时 R=0），ℓ=T+M·(a0+1) 借 exists_add_mod_eq，
两侧成员性不等（仿 f2_fail_zero 扫描）。 -/
lemma f2_fail_zero_mu (b M R k a0 res2 x : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres2 : res2 < k) (hx : x < M)
    (hL : 2 ≤ (Nat.digits b k).length)
    (hβ0 : res2 % (k / bPart b k) = 0)
    (hq : qT b 0 M R k a0 0 = qT b 0 M R k a0 (b ^ x * k + res2)) : False := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  set μ := res2 / (k / bPart b k) with hμdef
  have hres2eq : res2 = 0 + μ * (k / bPart b k) := by
    have e1 : (k / bPart b k) * (res2 / (k / bPart b k)) + res2 % (k / bPart b k) = res2 :=
      Nat.div_add_mod res2 _
    rw [hβ0] at e1
    rw [← e1, hμdef]
    ring
  have hμpos : 1 ≤ μ := by
    by_contra hc
    have hμ0 : μ = 0 := Nat.eq_zero_of_not_pos hc
    rw [hμ0] at hres2eq
    simp only [zero_mul, add_zero] at hres2eq
    exact (f2_fail_zero b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL 0 (Or.inr trivial)).2 x hx
      (by rwa [hres2eq] at hq)
  have hμB : μ < bPart b k := by
    have h1 : μ * (k / bPart b k) ≤ res2 := by rw [hres2eq]; omega
    have h2 : (k / bPart b k) * bPart b k = k := by
      rw [Nat.mul_comm]; exact hmul
    by_contra hc
    push_neg at hc
    have h3 : bPart b k * (k / bPart b k) ≤ μ * (k / bPart b k) :=
      Nat.mul_le_mul_right _ hc
    omega
  have hu1pos : 1 ≤ b / bPart b k :=
    Nat.div_pos (Nat.le_of_dvd hb0 hB) (by omega)
  have hμu1 : 1 ≤ μ * (b / bPart b k) ∧ μ * (b / bPart b k) < b := by
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
    have h1 : μ * (b / bPart b k) < bPart b k * (b / bPart b k) :=
      Nat.mul_lt_mul_right hu1pos |>.mpr hμB
    omega
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hchix : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  -- 候选侧桥：∀ ℓ≥1, a0<b^ℓ ⟹ (inT 候选 ↔ ((x:ℤ)+(ℓ:ℤ)-1)%M = R)
  have hbridge : ∀ ℓ : ℕ, 1 ≤ ℓ → a0 < b ^ ℓ →
      (inT b 0 M R k a0 ((b ^ x * k + res2) * b ^ ℓ + a0) ↔
        ((x : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ)) := by
    intro ℓ hℓ1 hlt
    have hu0 : (0 * b ^ ℓ + a0) / k = 0 := by
      simp only [zero_mul, zero_add]
      exact Nat.div_eq_of_lt ha0
    obtain ⟨-, hu2eq, hpadzD, hlenD⟩ :=
      f2_short_u2 b k 0 ℓ a0 μ hb hk hbk hgcd hB hk hℓ1 hμpos hμu1 hu0
    rw [← hres2eq] at hu2eq
    have hcong : res2 % (k / bPart b k) = 0 % (k / bPart b k) := by
      rw [hβ0, Nat.zero_mod]
    have hmods : (res2 * b ^ ℓ + a0) % k = a0 := by
      have h3 := f2_mod_same b k 0 res2 ℓ a0 hb hk hbk hgcd hB hℓ1 hcong
      rw [h3]
      simp [Nat.mod_eq_of_lt ha0]
    rw [mem_main_iff b M R k a0 res2 (b ^ x) ℓ a0 hb hk hres2 (pow_pos hb0 x) hlt,
      hchix, hu2eq, hmods]
    simp only [true_and]
    have hDlt : μ * (b / bPart b k) * b ^ (ℓ - 1) < b ^ ℓ := by
      have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
        obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
        rw [hn, pow_succ']
        simp
      rw [hpow]
      exact Nat.mul_lt_mul_right (pow_pos hb0 _) |>.mpr hμu1.2
    have hbr := f2_chi_padz b M ℓ (μ * (b / bPart b k) * b ^ (ℓ - 1)) hb hM0 hDlt
    have hcountD : ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) =
        (ℓ : ℤ) - 1 := by
      unfold padz at hpadzD
      rw [hlenD] at hpadzD
      omega
    have hx'mod : (x : ℤ) % (M : ℤ) = (x : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)
    have hmod_emod : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
        (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
        ((ℓ : ℤ) - 1) % (M : ℤ) := by
      have h1 : ((((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
          (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ)) % (M : ℤ) =
          (((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).count 0 : ℤ) + (ℓ : ℤ) -
            ((Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℤ)) % (M : ℤ) := by
        rw [hbr, Int.emod_emod]
      rw [h1, hcountD, hlenD]
      congr 1
      ring
    have hsplit : ((x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
        ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
        ((x : ℤ) % (M : ℤ) + (((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
          (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [show (x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
          ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ) =
          (x : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) from by ring,
        Int.add_emod]
      congr 2
      rw [Int.natCast_mod, Int.natCast_add, Int.emod_emod]
    constructor
    · intro hacc
      have hcc : (((x + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
          (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) =
          (R : ℤ) := by exact_mod_cast hacc
      rw [Int.natCast_mod] at hcc
      push_cast at hcc
      rw [hsplit, hx'mod, hmod_emod] at hcc
      rw [show ((x : ℤ) + (ℓ : ℤ) - 1) = (x : ℤ) + ((ℓ : ℤ) - 1) by ring,
        Int.add_emod, hx'mod]
      exact hcc
    · intro hcc
      have hsp : ((x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
          ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
          (R : ℤ) := by
        rw [show (x : ℤ) + (chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ) =
            (x : ℤ) + ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
              ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) from by ring,
          Int.add_emod, hx'mod]
        have h2 : ((chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) : ℤ) +
            ((ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length : ℕ) : ℤ)) % (M : ℤ) =
            ((ℓ : ℤ) - 1) % (M : ℤ) := by
          have hh := hmod_emod
          rw [Int.natCast_mod, Int.emod_emod] at hh
          push_cast at hh
          exact hh
        rw [h2]
        have h3 : ((x : ℤ) + ((ℓ : ℤ) - 1)) % (M : ℤ) = (R : ℤ) := by
          have hh := hcc
          rwa [show (x : ℤ) + (ℓ : ℤ) - 1 = (x : ℤ) + ((ℓ : ℤ) - 1) by ring] at hh
        nth_rewrite 1 [← hx'mod]
        rw [← Int.add_emod]
        exact h3
      have hcast : (((x + chi b 0 M (μ * (b / bPart b k) * b ^ (ℓ - 1)) +
          (ℓ - (Nat.digits b (μ * (b / bPart b k) * b ^ (ℓ - 1))).length)) % M : ℕ) : ℤ) =
          (R : ℤ) := by
        rw [Int.natCast_mod]
        push_cast
        exact hsp
      exact_mod_cast hcast
  -- τ 侧成员 ⟺ R=0（e=a0、u=0）
  have htau : ∀ ℓ : ℕ, a0 < b ^ ℓ →
      (inT b 0 M R k a0 (0 * b ^ ℓ + a0) ↔ R = 0) := by
    intro ℓ hlt
    rw [mem_transient_iff]
    simp only [zero_mul, zero_add, Nat.mod_eq_of_lt ha0, Nat.div_eq_of_lt ha0, chi_zero]
    exact ⟨fun h => h.2.symm, fun h => by simp [h]⟩
  -- 选 ℓ
  have hT0 : (if R = 0 then 0 else (R + 1) % M) < M := by
    split_ifs with hRz
    · omega
    · exact Nat.mod_lt _ hM0
  obtain ⟨T, hT⟩ := exists_add_mod_eq M x (if R = 0 then 0 else (R + 1) % M) hT0
  set ℓ := T + M * (a0 + 1) with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    have h1 : 0 < M * (a0 + 1) := Nat.mul_pos hM0 (by omega)
    omega
  have hbig : a0 < b ^ ℓ := by
    have h1 : a0 + 1 ≤ M * (a0 + 1) := Nat.le_mul_of_pos_left _ hM0
    have h2 : ℓ < a0 + 1 + M * (a0 + 1) ∨ a0 + 1 ≤ ℓ := by omega
    have h3 : (2:ℕ) ^ (a0 + 1) ≤ b ^ (a0 + 1) := Nat.pow_le_pow_left hb _
    have h4 : a0 + 1 < 2 ^ (a0 + 1) := Nat.lt_two_pow_self
    have h5 : b ^ (a0 + 1) ≤ b ^ ℓ := Nat.pow_le_pow_right hb0 (by omega)
    omega
  have hℓmod : (x + ℓ) % M = (if R = 0 then 0 else (R + 1) % M) := by
    rw [hℓdef, ← Nat.add_assoc, Nat.add_mul_mod_self_left, hT]
  have hmem := hall ℓ a0 hbig
  rw [htau ℓ hbig, hbridge ℓ hℓ1 hbig] at hmem
  by_cases hR0 : R = 0
  · subst hR0
    simp only [ite_true] at hℓmod
    have hMT := hmem.mp rfl
    -- hMT: ((x:ℤ)+(ℓ:ℤ)-1)%M = 0；hℓmod: (x+ℓ)%M=0 ⟹ -1 ≡ 0 ⟹ 1 ≡ 0 [ZMOD M]，M≥2 矛盾
    have h1 : (((x : ℤ) + (ℓ : ℤ) - 1)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hMT
    have hcast : ((x : ℤ) + (ℓ : ℤ)) % (M : ℤ) = (0 : ℤ) := by
      have h1n : (((x + ℓ : ℕ) : ℤ)) % (M : ℤ) = 0 := by
        rw [← Int.natCast_mod, hℓmod]
        simp
      push_cast at h1n
      exact h1n
    have h2 : ((x : ℤ) + (ℓ : ℤ)) ≡ (0 : ℤ) [ZMOD (M : ℤ)] := hcast
    have h3 := Int.ModEq.sub h2 h1
    have e : ((x : ℤ) + (ℓ : ℤ)) - ((x : ℤ) + (ℓ : ℤ) - 1) = (1 : ℤ) := by ring
    rw [e] at h3
    have h4 : ((1 : ℤ)) % (M : ℤ) = (0 : ℤ) := h3
    have h5 : (1 : ℤ) % (M : ℤ) = 1 :=
      Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < M))
    omega
  · simp only [hR0, ↓reduceIte] at hℓmod
    have hτF : ¬ (R = 0) := hR0
    have hMF : ¬ (((x : ℤ) + (ℓ : ℤ) - 1) % (M : ℤ) = (R : ℤ)) :=
      fun h => hτF (hmem.mpr h)
    apply hMF
    -- (x+ℓ)%M=(R+1)%M ⟹ (x+ℓ)≡R+1 ⟹ (x+ℓ-1)≡R
    have hcast : ((x : ℤ) + (ℓ : ℤ)) ≡ ((R : ℤ) + 1) [ZMOD (M : ℤ)] := by
      have h1n : ((x + ℓ : ℕ) : ℤ) % (M : ℤ) = (((R + 1) % M : ℕ) : ℤ) := by
        rw [← Int.natCast_mod, hℓmod]
      show (((x : ℤ) + (ℓ : ℤ)) % (M : ℤ)) = (((R : ℤ) + 1) % (M : ℤ))
      rw [← Nat.cast_add, h1n, Int.natCast_mod, Int.natCast_add, Int.natCast_one]
    have h2 := Int.ModEq.sub_right (1 : ℤ) hcast
    have e : ((x : ℤ) + (ℓ : ℤ)) - 1 ≡ ((R : ℤ) + 1) - 1 [ZMOD (M : ℤ)] := h2
    have e2 : ((R : ℤ) + 1) - 1 = (R : ℤ) := by ring
    rw [e2] at e
    have hRmodZ : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
      Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le R) (by exact_mod_cast hR)
    rw [Int.ModEq, hRmodZ] at e
    have e3 : ((x : ℤ) + (ℓ : ℤ) - 1) = ((x : ℤ) + (ℓ : ℤ)) - 1 := by ring
    rw [e3]
    exact e

/-- 命题 3.7（Aux 版，签名与 Base2 nc_fail_set_iff 同）：
失败刻画 ⟺ ncFailPf。正向：¬fail 时 f2_merge_iff 给候选（res=0 支 ncFailPf 第一项直给）。
反向：四项各由 f2_fail_zero/f2_prefix_ge2_ne/f2_tiered_blocked_ne/f2_c_exc_ne 排除，
N 经 piZ=qT_eq_of_piZ_eq 转回 res。 -/
lemma f2_fail_set_iff (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    (∀ N : ℕ, piZ b M k N = (res, true, 0) →
      ∀ res2 x : ℕ, res2 < k → x < M →
        qT b 0 M R k a0 N ≠ qT b 0 M R k a0 (b ^ x * k + res2)) ↔
      ncFailPf b M R k a0 res := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hpi : piZ b M k res = (res, true, 0) := by
    unfold piZ
    rw [Nat.mod_eq_of_lt hres, Nat.div_eq_of_lt hres, chi_zero]
    simp [hres]
  constructor
  · intro hfail
    by_cases h0 : res = 0
    · exact Or.inl h0
    · have hres1 : 1 ≤ res := by omega
      by_contra hnf
      have hmerge := (f2_merge_iff b M R k a0 res hb hM hR hk hbk hgcd hB ha0
        ⟨hres1, hres⟩ hL).mpr hnf
      rcases hmerge with ⟨x, hx, hq⟩ | ⟨res2, x', hres2, hx', -, hq⟩
      · exact hfail res hpi res x hres hx hq
      · exact hfail res hpi res2 x' hres2 hx' hq
  · intro hf N hpiN res2 x hres2 hx hq
    have hqN : qT b 0 M R k a0 N = qT b 0 M R k a0 res :=
      qT_eq_of_piZ_eq b M R k a0 N res hb hk ha0 (by rw [hpiN, hpi])
    rw [hqN] at hq
    rcases hf with h0 | ⟨t, ht2, htL, hreq⟩ |
      ⟨ℓ₀, -, ha0div, hblk, hℓ₀ge1⟩ | ⟨hR0, hresc, hexc⟩
    · subst h0
      by_cases hβ0 : res2 % (k / bPart b k) = 0
      · exact f2_fail_zero_mu b M R k a0 res2 x hb hM hR hk hbk hgcd hB ha0 hres2 hx hL hβ0 hq
      · exact (nc_beta_separate b M R k a0 0 res2 hb hM hR hk hbk hgcd hB ha0 hres hres2
          (by rw [Nat.zero_mod]; exact fun h => hβ0 h.symm)).2.1 x hx hq
    · exact f2_prefix_ge2_ne b M R k a0 res res2 x t hb hM hR hk hbk hgcd hB ha0
        hres hres2 hx ht2 htL hreq hq
    · obtain ⟨hres1ge, s, -, ht1l, ht2r, hblock⟩ := hblk
      rw [ha0div] at ht1l ht2r
      have hres1 : 1 ≤ res := by omega
      have hresK0 : res < k / bPart b k := by
        have hBle : bPart b k ≤ b := Nat.le_of_dvd hb0 hB
        have hrb : res * b < k := by
          by_cases hR0b : R = 0
          · by_cases hℓ0 : ℓ₀ = 0
            · subst hℓ0
              rw [if_pos hR0b] at hblock
              have hs1 : 1 ≤ s := by
                by_contra hc
                have hs0 : s = 0 := by omega
                subst hs0
                simp only [Nat.cast_zero, sub_zero, Int.zero_emod] at hblock
                exact hblock rfl
              have h1 : (res + 1) * b ≤ (res + 1) * b ^ s :=
                Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hs1)
              have e : (res + 1) * b = res * b + b := by ring
              omega
            · have hℓ1 : 1 ≤ ℓ₀ := by omega
              have h1 : res * b ≤ res * b ^ ℓ₀ :=
                Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
              have h2 : res * b ^ ℓ₀ ≤ a0 := by
                rw [← ha0div]
                exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
              omega
          · have hℓ1 : 1 ≤ ℓ₀ := hℓ₀ge1 hR0b
            have h1 : res * b ≤ res * b ^ ℓ₀ :=
              Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
            have h2 : res * b ^ ℓ₀ ≤ a0 := by
              rw [← ha0div]
              exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
            omega
        have h3 : res * bPart b k < (k / bPart b k) * bPart b k := by
          have h4 : res * bPart b k ≤ res * b := Nat.mul_le_mul_left res hBle
          have h5 : (k / bPart b k) * bPart b k = k := by
            rw [Nat.mul_comm]; exact hmul
          omega
        exact (Nat.mul_lt_mul_right hBpos).mp h3
      exact f2_tiered_blocked_ne b M R k a0 res res2 x s ℓ₀ hb hM hR hk hbk hgcd hB ha0
        ⟨hres1, hres⟩ hres2 hx hresK0 ht1l ht2r ha0div hblock hℓ₀ge1 hL hq
    · subst hresc
      exact f2_c_exc_ne b M R k a0 res2 x hb hM hR hk hbk hgcd hB ha0 hres2 hx hL hexc hR0 hq

/-- 失败集基数 ℤ 恒等式（Aux 版，签名与 Base2 nc_fail_card 同）：baseH_Lge2_int 的 if 支展开。 -/
lemma f2_fail_card (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    (baseH b M R k a0 : ℤ) =
      (M : ℤ) * ((k / bPart b k : ℕ) + 1) + (Nat.digits b k).length +
        (eCountH b M R k a0 : ℤ) -
        (if R = 0 then 0
         else (if (decide (a0 = k / b) ||
                    (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
                      decide (a0 = k / b + k / bPart b k)) ||
                    decide (1 ≤ eCountH b M R k a0)) then 1 else 0)) := by
  have h := baseH_Lge2_int b M R k a0 hb hM hk hbk hgcd hB (by omega)
  rw [h]
  by_cases hR0 : R = 0
  · simp only [hR0, ↓reduceIte]
    push_cast
    ring
  · simp only [hR0, ↓reduceIte]

/-- 窗口 padz 值表（L≥2，上界计数用）：β≠β* 时 padz(α·u1+g)=0，
除 β<β*∧α=0∧g=0 给 1 的单点支（Iβ={0}）；β=β*、g∈{0,1} 时同形两线值。 -/
lemma f2_padz_table (b k β α g : ℕ)
    (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hbk_le : b ≤ k)
    (hβ : β < k / bPart b k) (hα : α < bPart b k)
    (hg : g ∈ layerI b k β) :
    padz b (α * (b / bPart b k) + g) =
      if (α = 0 ∧ g = 0 ∧ β ≤ (k / bPart b k - 1) / (b / bPart b k)) then 1 else 0 := by
  have hb0 : 0 < b := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd hb0 hB) hBpos
  have hg_lo : β * b / k ≤ g := (Finset.mem_Icc.mp hg).1
  have hg_hi : g ≤ (β * b + b - 1) / k := (Finset.mem_Icc.mp hg).2
  set βs := (k / bPart b k - 1) / (b / bPart b k) with hβsdef
  by_cases hβs : β = βs
  · subst hβs
    -- Iβs = {0,1}：g ≤ 1（layer_star_eq_one）
    have hhi : (βs * b + b - 1) / k = 1 := layer_star_eq_one b k hb hk hbk hgcd hB hbk_le
    have hg01 : g = 0 ∨ g = 1 := by omega
    rcases hg01 with rfl | rfl
    · by_cases hα0 : α = 0
      · subst hα0
        simp only [zero_mul, zero_add, ↓reduceIte, eq_self_iff_true, true_and, le_refl]
        exact nc_padz_zero b hb
      · simp only [hα0, ↓reduceIte, false_and]
        have h1 : α * (b / bPart b k) < b := by
          have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
          have h2 : α * (b / bPart b k) < bPart b k * (b / bPart b k) :=
            (Nat.mul_lt_mul_right hu1).mpr hα
          omega
        have h3 : 1 ≤ α * (b / bPart b k) := Nat.mul_pos (by omega) hu1
        exact f2_padz_one_digit b _ hb h3 h1
    · have hdiff := nc_padz_one_digit_diff b (bPart b k) (b / bPart b k) α hb hα
        (Nat.mul_div_cancel' hB) hu1
      by_cases hα0 : α = 0
      · subst hα0
        simp only [zero_mul, zero_add, ↓reduceIte] at hdiff ⊢
        have h1 : padz b 1 = 0 := by
          unfold padz
          rw [Nat.digits_of_lt b 1 (by omega) hb]
          simp
        rw [h1, nc_padz_zero b hb] at hdiff
        simp [h1]
      · simp only [hα0, ↓reduceIte, false_and] at hdiff ⊢
        have h1 : α * (b / bPart b k) < b := by
          have hBu1 : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
          have h2 : α * (b / bPart b k) < bPart b k * (b / bPart b k) :=
            (Nat.mul_lt_mul_right hu1).mpr hα
          omega
        have h3 : 1 ≤ α * (b / bPart b k) := Nat.mul_pos (by omega) hu1
        have hp1 : padz b (α * (b / bPart b k)) = 0 := f2_padz_one_digit b _ hb h3 h1
        rw [hp1] at hdiff
        simpa using hdiff
  · -- β ≠ βs：nc_padz_layer_const 给 0，除单点支（β<βs、α=0、g=0）经 nc_padz_zero
    by_cases hcond : α = 0 ∧ g = 0 ∧ β ≤ βs
    · obtain ⟨rfl, rfl, hβle⟩ := hcond
      have hβlt : β < βs := by omega
      simp only [↓reduceIte, zero_mul, zero_add, eq_self_iff_true, true_and]
      rw [if_pos hβle]
      exact nc_padz_zero b hb
    · simp only [hcond, ↓reduceIte]
      have hβlt_imp : β < βs → 1 ≤ α := by
        intro hlt
        by_contra hc
        have hα0 : α = 0 := by omega
        have hg0 : g = 0 := by
          have hup : (β * b + b - 1) / k = 0 :=
            layer_below_eq_zero b k β hb hk hbk hgcd hB hlt
          omega
        exact hcond ⟨hα0, hg0, by omega⟩
      exact nc_padz_layer_const b k β α g hb hk hbk hgcd hB hβlt_imp hβs hβ hα hg_lo hg_hi

/-- 主像上界（L≥2，Ψ 满射）：主三元组像基数 ≤ M*(K0+1)+Eβ。
标签 T=(Fin K0×Fin M)⊕Fin M⊕(Unit|PEmpty)（cond=Eβ>0 的接受标签）满射到主像：
F1 支 (β,v)↦(arep(β)·K0+β, v-padz(arep·u1+gβ))、FS 支 v↦(astar·K0+βs,v)、acc 支↦(a0,R)。
覆盖经 nc_window_eq_iff（win 由 f2_padz_table 定）与 nc_beta_separate。 -/
lemma f2_main_count_le (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    Nat.card (Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) ≤
    M * (k / bPart b k + 1) +
        (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
          then 1 else 0) := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]; exact Nat.le_mul_of_pos_left K0 hBpos
  have hbk_le : b ≤ k := by
    by_cases hle : b ≤ k
    · exact hle
    · exfalso
      have hlen1 : (Nat.digits b k).length ≤ 1 :=
        (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simp; omega)
      omega
  have hβsK0 : βs < K0 := by
    have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  -- arep 与 res1
  set arep : ℕ → ℕ := fun β => if β = βs then 0 else if β = β0 then α1 else 1 with harepdef
  have harepB : ∀ β, β < K0 → arep β < B := by
    intro β hβ
    rw [harepdef]; simp only
    split_ifs <;> omega
  set res1 : Fin K0 × Fin M → ℕ := fun p => arep p.1.val * K0 + p.1.val with hres1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    exact hres_lt _ _ (harepB _ p.1.isLt) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    exact hres_mod _ _ p.1.isLt
  -- Ψ 标签与满射
  classical
  set cond : Prop := β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B) with hconddef
  set gβ : ℕ → ℕ := fun β => β * b / k with hgβdef
  have hgβ_mem : ∀ β : ℕ, β < K0 → gβ β ∈ layerI b k β := by
    intro β hβ
    rw [layerI, Finset.mem_Icc]
    constructor
    · exact le_refl _
    · apply Nat.div_le_div_right
      omega
  set xv : Fin K0 × Fin M → ℕ := fun p =>
    (p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) % M with hxvdef
  have hxvlt : ∀ p : Fin K0 × Fin M, xv p < M := fun p => Nat.mod_lt _ hM0
  set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
  have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
  have hresS_mod : ∀ v : Fin M, (resS v) % K0 = βs := fun v => hres_mod astar βs hβsK0
  -- Smain 与 Ψ
  set Smain : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSdef
  set T := (Fin K0 × Fin M) ⊕ Fin M ⊕ (if cond then Unit else PEmpty) with hTdef
  haveI : Fintype T := by
    rw [hTdef]
    split_ifs <;> infer_instance
  set Ψv : (Fin K0 × Fin M) → ℕ := fun p => b ^ (xv p) * k + res1 p with hΨ1def
  set Ψ : T → Smain := fun t => match t with
    | Sum.inl p => ⟨qT b 0 M R k a0 (Ψv p),
        ⟨(⟨res1 p, hres1_lt p⟩, ⟨xv p, hxvlt p⟩), by rw [hΨ1def]⟩⟩
    | Sum.inr (Sum.inl v) => ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v),
        ⟨(⟨resS v, hresS_lt v⟩, ⟨v.val, v.isLt⟩), rfl⟩⟩
    | Sum.inr (Sum.inr u) => if h : cond then
        ⟨qT b 0 M R k a0 (b ^ R * k + a0),
          ⟨(⟨a0, ha0⟩, ⟨R, hR⟩), rfl⟩⟩
      else (by rw [if_neg h] at u; exact PEmpty.elim u) with hΨdef
  -- win 值表在本件的实例
  have hu1ge : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hwin_hi : ∀ (β α' g : ℕ), βs < β → β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = 0 := by
    intro β α' g hgt hβ hα' hg
    have h := f2_padz_table b k β α' g hb hk hbk hgcd hB hbk_le hβ hα' hg
    rw [← hβs_eq] at h
    simp only [show ¬ (α' = 0 ∧ g = 0 ∧ β ≤ βs) by omega, ↓reduceIte] at h
    exact h
  have hwin_star : ∀ (α' g : ℕ), α' < B → g ∈ layerI b k βs →
      padz b (α' * u1 + g) = if (α' = 0 ∧ g = 0) then 1 else 0 := by
    intro α' g hα' hg
    have h := f2_padz_table b k βs α' g hb hk hbk hgcd hB hbk_le hβsK0 hα' hg
    rw [← hβs_eq] at h
    simp only [le_refl, and_true] at h
    exact h
  have hI_lo : ∀ β : ℕ, β < βs → ∀ g ∈ layerI b k β, g = 0 := by
    intro β hβlt g hg
    have hup : (β * b + b - 1) / k = 0 :=
      layer_below_eq_zero b k β hb hk hbk hgcd hB hβlt
    have h1 : g ≤ (β * b + b - 1) / k := (Finset.mem_Icc.mp hg).2
    omega
  have hgβ_star : gβ βs = 0 := by
    rw [hgβdef]
    simp only
    apply Nat.div_eq_of_lt
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs * b ≤ βs * u1 * B := by
      have hBu1 : B * u1 = b := Nat.mul_div_cancel' hB
      have e : βs * b = (βs * u1) * B := by rw [← hBu1]; ring
      rw [e]
    have h3 : βs * b < k := by
      have h4 : βs * u1 * B < K0 * B := by
        apply Nat.mul_lt_mul_right hBpos |>.mpr
        omega
      have h5 : K0 * B = k := by rw [Nat.mul_comm]; exact hmul
      omega
    exact h3
  -- xv 首分量：(xv + padz(arep·u1+gβ))%M = v
  have hxv_win : ∀ p : Fin K0 × Fin M,
      (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        (p.2.val : ℤ) := by
    intro p
    have htab := f2_padz_table b k p.1.val (arep p.1.val) (gβ p.1.val) hb hk hbk hgcd hB hbk_le
      p.1.isLt (harepB _ p.1.isLt) (hgβ_mem _ p.1.isLt)
    rw [← hβs_eq] at htab
    have hpad01 : padz b (arep p.1.val * u1 + gβ p.1.val) = 0 ∨
        padz b (arep p.1.val * u1 + gβ p.1.val) = 1 := by
      by_cases hc : arep p.1.val = 0 ∧ gβ p.1.val = 0 ∧ p.1.val ≤ βs
      · rw [htab, if_pos hc]; exact Or.inr rfl
      · rw [htab, if_neg hc]; exact Or.inl rfl
    have htcast : ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) =
        padz b (arep p.1.val * u1 + gβ p.1.val) := by
      rcases hpad01 with h | h <;> rw [h] <;> simp
    have hxvlt' : xv p < M := hxvlt p
    have h1 : (((xv p : ℕ) : ℤ)) % (M : ℤ) = ((p.2.val : ℤ) + 2 * (M : ℤ) -
        padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      simp only [hxvdef]
      rw [Int.natCast_mod]
      have h2 : (((p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) : ℕ) : ℤ) =
          (p.2.val : ℤ) + 2 * (M : ℤ) - ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) := by
        have hle : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ p.2.val + 2 * M := by
          rw [← htcast]
          have h3 : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ 1 := by
            rcases hpad01 with h | h <;> rw [h] <;> simp
          omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h2, htcast, Int.emod_emod]
    have h2 : ((xv p : ℤ)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [h1]
      have h3 : (2 * (M : ℤ)) % (M : ℤ) = 0 := by simp
      have h4 : ((p.2.val : ℤ) + 2 * (M : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) =
          ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) + 2 * (M : ℤ) := by ring
      rw [h4, Int.add_emod, h3]
      simp
    have h3 : (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
          padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [Int.add_emod, h2, ← Int.add_emod]
    have h4 : (p.2.val : ℤ) % (M : ℤ) = (p.2.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2.isLt)
    rw [h3]
    have h5 : (p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
        padz b (arep p.1.val * u1 + gβ p.1.val) = (p.2.val : ℤ) := by ring
    rw [h5, h4]
  -- xv 的 ℕ 模算：padz=1 支 ((v+2M-1)%M) 的值
  have hxv_eq : ∀ (v t : ℕ), t ≤ 1 → v < M →
      ((v + 2 * M - t) % M) = (v + M - t) % M := by
    intro v t ht hv
    rw [show v + 2 * M - t = (v + M - t) + M by omega, Nat.add_mod_right]
  -- 满射
  have hsurj : ∀ y : Smain, ∃ t, Ψ t = y := by
    rintro ⟨y, ⟨⟨rres, hresr⟩, ⟨xr, hxr⟩⟩, rfl⟩
    -- Ψval 解包需要res/xr形：y = qT (b^xr·k+rres)
    by_cases hacc : rres = a0 ∧ xr = R
    · obtain ⟨hr0, hx0⟩ := hacc
      simp only [hr0, hx0]
      by_cases hcond : cond
      · refine ⟨Sum.inr (Sum.inr (if_pos hcond ▸ ())), ?_⟩
        apply Subtype.ext
        simp only [hΨdef, hcond, ↓reduceIte]
        rfl
      · -- ¬cond：α0=0∧β0=βs 或 (α0≥1∧B=2∧β0=βs)
        rw [hconddef] at hcond
        push Not at hcond
        obtain ⟨hβ0eq, hαB⟩ := hcond
        by_cases hα00 : α0 = 0
        · subst hα00
          have hβ0s : β0 = βs := hβ0eq
          subst hβ0s
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = R := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((R + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((R + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : R + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show R + 1 + M - 1 = (R + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hR]
            · have hReq : R + 1 = M := by omega
              have h3 : (R + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = R := by omega
              rw [e, Nat.mod_eq_of_lt (by omega)]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p, ha0_eq]
          simp
        · -- α0≥1、B=2、β0=βs、astar=1=α0
          have hα01ge : 1 ≤ α0 := by omega
          have hB2 : B = 2 := by omega
          have hα01 : α0 = 1 := by omega
          have hβ0s : β0 = βs := by omega
          subst hα01
          subst hβ0s
          refine ⟨Sum.inr (Sum.inl ⟨R, hR⟩), ?_⟩
          apply Subtype.ext
          show qT b 0 M R k a0 (b ^ R * k + resS ⟨R, hR⟩) =
            qT b 0 M R k a0 (b ^ R * k + a0)
          simp only [hresSdef, hastardef]
          rw [if_neg (by omega : ¬ (True ∧ 3 ≤ B))]
          simp [ha0_eq]
    · -- 非 acc
      set β := rres % K0 with hβdef
      set α := rres / K0 with hαdef
      have hK0eq : (k / bPart b k) = K0 := rfl
      have hrres : rres = α * K0 + β := by
        have h := (Nat.div_add_mod rres K0).symm
        rw [Nat.mul_comm] at h
        exact h
      have hβlt : β < K0 := Nat.mod_lt _ hK0pos
      have hαB : α < B := by
        have h1 : α * K0 ≤ rres := by rw [hrres]; omega
        have h2 : K0 * B = k := by
          rw [Nat.mul_comm]
          exact hmul
        by_contra hc
        push Not at hc
        have h3 : B * K0 ≤ α * K0 := Nat.mul_le_mul_right _ hc
        omega
      by_cases hβs : β = βs
      · rw [hβs] at hrres
        by_cases hα0 : α = 0
        · rw [hα0] at hrres
          -- F1 (βs, (x+1)%M)
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = xr := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((xr + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((xr + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : xr + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show xr + 1 + M - 1 = (xr + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hxr]
            · have hReq : xr + 1 = M := by omega
              have h3 : (xr + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = xr := by omega
              rw [e, Nat.mod_eq_of_lt hxr]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p]
          rw [hrres]
          simp
        · -- FS (xr)
          have hα1' : 1 ≤ α := Nat.pos_of_ne_zero hα0
          refine ⟨Sum.inr (Sum.inl ⟨xr, hxr⟩), ?_⟩
          apply Subtype.ext
          simp only [hΨdef, hresSdef]
          -- 目标 qT 等：经 nc_window_eq_iff（win 两分量 padz=0、acc 同假或同元）
          rw [nc_window_eq_iff_qT_eq_main b M R k a0 (astar * K0 + βs) rres xr xr astar α βs βs
            hb hM hR hk hbk hgcd hB ha0 (hres_lt astar βs (Nat.lt_of_succ_le hastarB) hβsK0) hresr hxr hxr
            rfl hrres hβsK0 hβsK0 (Nat.lt_of_succ_le hastarB) hαB]
          refine ⟨rfl, ?_, ?_⟩
          · intro g hg
            rw [hwin_star astar g (Nat.lt_of_succ_le hastarB) hg, hwin_star α g hαB hg,
              if_neg (by rw [hastardef]; split_ifs <;> simp : ¬ (astar = 0 ∧ g = 0)),
              if_neg (by omega : ¬ (α = 0 ∧ g = 0))]
          · -- acc 同：目标非 acc；Ψ 元 astar·K0+βs：=a0 仅当不可达支
            constructor
            · rintro ⟨h1, h2⟩
              exfalso
              apply hacc
              have h3 : β0 = βs := by
                have h4 : (astar * K0 + βs) % K0 = a0 % K0 := by rw [h1]
                rw [hres_mod astar βs hβsK0, ha0_eq, hres_mod α0 β0 hβ0] at h4
                exact h4.symm
              have h5 : astar = α0 := by
                have h6 : astar * K0 = α0 * K0 := by
                  have e1 : a0 = α0 * K0 + βs := by rw [ha0_eq, h3]
                  omega
                exact Nat.mul_right_cancel hK0pos h6
              have hB2ge : 2 ≤ B := hB2
              have hα01 : α0 = 1 := by
                rw [hastardef] at h5
                split_ifs at h5 with hc
                · exact hc.1
                · omega
              have hB2 : B = 2 := by
                by_cases hc : α0 = 1 ∧ 3 ≤ B
                · exfalso
                  rw [hastardef, if_pos hc] at h5
                  have hα01' : α0 = 1 := hc.1
                  omega
                · have hα01 : α0 = 1 := by
                    rw [hastardef, if_neg hc] at h5
                    exact h5.symm
                  have hB3 : B < 3 := by
                    by_contra hc3
                    exact hc ⟨hα01, by omega⟩
                  omega
              have hα2 : α < 2 := by
                rw [hB2] at hαB
                exact hαB
              have hα1 : α = 1 := by omega
              have hαeq : α = α0 := hα1.trans hα01.symm
              refine ⟨?_, h2⟩
              rw [hrres, ha0_eq, hαeq, ← h3]
            · rintro ⟨h1, h2⟩
              exact absurd ⟨h1, h2⟩ hacc
      · -- β ≠ βs：F1 (β, v)
        set v := (xr + (padz b (α * u1 + gβ β)).toNat) % M with hvdef
        have hvlt : v < M := Nat.mod_lt _ hM0
        refine ⟨Sum.inl (⟨β, hβlt⟩, ⟨v, hvlt⟩), ?_⟩
        have hres1p : res1 (⟨β, hβlt⟩, ⟨v, hvlt⟩) = arep β * K0 + β := rfl
        apply Subtype.ext
        simp only [hΨdef, hΨ1def, hres1p]
        rw [nc_window_eq_iff_qT_eq_main b M R k a0 (arep β * K0 + β) rres
          (xv (⟨β, hβlt⟩, ⟨v, hvlt⟩)) xr (arep β) α β β
          hb hM hR hk hbk hgcd hB ha0 (hres_lt _ _ (harepB _ hβlt) hβlt) hresr
          (hxvlt _) hxr rfl hrres hβlt hβlt (harepB _ hβlt) hαB]
        refine ⟨rfl, ?_, ?_⟩
        · intro g hg
          -- ((xv:ℤ)+padz(arep·u1+g))%M = ((xr:ℤ)+padz(α·u1+g))%M 分 β>βs / β<βs
          rcases lt_or_gt_of_ne hβs with hlt | hgt
          · have hg0 : g = 0 := hI_lo β hlt g hg
            subst hg0
            have hgβ0 : gβ β = 0 := by
              have h1 : gβ β = 0 := by
                show β * b / k = 0
                have hup : (β * b + b - 1) / k = 0 :=
                  layer_below_eq_zero b k β hb hk hbk hgcd hB hlt
                have hle : β * b / k ≤ (β * b + b - 1) / k := Nat.div_le_div_right (by
                  rw [Nat.add_sub_assoc (by omega : (1:ℕ) ≤ b)]
                  exact Nat.le_add_right _ _)
                rw [hup] at hle
                exact Nat.eq_zero_of_le_zero hle
              exact h1
            have h1 := hxv_win (⟨β, hβlt⟩, ⟨v, hvlt⟩)
            -- h1: (xv+padz(arep·u1+gβ))%M = ↑v；目标：(xv+padz(arep·u1+0))%M=((xr)+padz(α·u1+0))%M
            rw [hgβ0] at h1
            have h2 : ((xr : ℤ) + padz b (α * u1 + 0)) % (M : ℤ) = (v : ℤ) := by
              have ht0 : ((padz b (α * u1 + gβ β)).toNat : ℤ) =
                  padz b (α * u1 + gβ β) := by
                have h3 := f2_padz_table b k β α (gβ β) hb hk hbk hgcd hB hbk_le hβlt hαB (hgβ_mem β hβlt)
                rw [← hβs_eq] at h3
                by_cases hc : α = 0 ∧ gβ β = 0 ∧ β ≤ βs
                · rw [h3, if_pos hc]; simp
                · rw [h3, if_neg hc]; simp
              have hcast : (v : ℤ) = ((xr : ℤ) + padz b (α * u1 + gβ β)) % (M : ℤ) := by
                show (((xr + (padz b (α * u1 + gβ β)).toNat) % M : ℕ) : ℤ) = _
                rw [Int.natCast_mod, Nat.cast_add, ht0]
              rw [hgβ0] at hcast
              exact hcast.symm
            rw [h1, h2]
          · -- β > βs：padz 全 0
            rw [hwin_hi β (arep β) g hgt hβlt (harepB _ hβlt) hg,
              hwin_hi β α g hgt hβlt hαB hg]
            simp only [add_zero]
            have h1 := hxv_win (⟨β, hβlt⟩, ⟨v, hvlt⟩)
            rw [hwin_hi β (arep β) (gβ β) hgt hβlt (harepB _ hβlt) (hgβ_mem β hβlt)] at h1
            simp only [add_zero] at h1
            have h2 : ((xr : ℤ)) = (v : ℤ) := by
              have hvxr : v = xr := by
                rw [hvdef, hwin_hi β α (gβ β) hgt hβlt hαB (hgβ_mem β hβlt)]
                simp [Nat.mod_eq_of_lt hxr]
              rw [hvxr]
            rw [h1, h2, Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le v)
              (by exact_mod_cast hvlt)]
        · -- acc 同假
          constructor
          · rintro ⟨h1, h2⟩
            exfalso
            apply hacc
            have h3 : β0 = β := by
              have h4 : (arep β * K0 + β) % K0 = a0 % K0 := by rw [h1]
              rw [hres_mod (arep β) β hβlt, ha0_eq, hres_mod α0 β0 hβ0] at h4
              exact h4.symm
            have h4 : arep β = α0 := by
              have h5 : (arep β * K0 + β) = α0 * K0 + β0 := by rw [h1, ha0_eq, h3]
              rw [h3] at h5
              exact Nat.mul_right_cancel hK0pos (Nat.add_right_cancel h5)
            have h6 : arep β ≠ α0 ∨ β ≠ β0 := by
              by_cases hbe : β = β0
              · subst hbe
                left
                rw [harepdef]
                simp only []
                rw [if_neg hβs, if_true]
                exact hα1ne
              · right
                exact hbe
            rcases h6 with hne | hne
            · exact absurd h4 hne
            · exact absurd h3.symm hne
          · rintro ⟨h1, h2⟩
            exact absurd ⟨h1, h2⟩ hacc
  -- 基数
  have hcard : Nat.card Smain ≤ Nat.card T :=
    Nat.card_le_card_of_surjective Ψ hsurj
  have hK0e : k / bPart b k = K0 := rfl
  have hTcard : Nat.card T = M * (k / bPart b k + 1) +
        (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
          then 1 else 0) := by
    rw [Nat.card_eq_fintype_card]
    simp only [hTdef, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← hβs_eq, hK0e, ← hu1def, ← hBdef, ← hK0def, ← hβsdef]
    by_cases hcond : cond
    · simp only [hcond, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
      by_cases h1 : β0 ≠ βs
      · rw [if_pos h1, if_neg (by omega : ¬ (β0 = βs ∧ 1 ≤ α0 ∧ 3 ≤ B))]
        ring
      · have hβ0s : β0 = βs := by omega
        have h3 : 1 ≤ α0 ∧ 3 ≤ B := (hconddef ▸ hcond).resolve_left (by omega)
        rw [if_neg h1, if_pos ⟨hβ0s, h3.1, h3.2⟩]
        ring
    · simp only [hcond, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_empty]
      simp
      have h1 : β0 = βs := by
        by_contra hc
        exact hcond (Or.inl hc)
      have h2 : ¬ (1 ≤ α0 ∧ 3 ≤ B) := by
        intro hc
        exact hcond (Or.inr hc)
      rw [if_pos h1, if_neg (by omega : ¬ (β0 = βs ∧ 1 ≤ α0 ∧ 3 ≤ B))]
      ring
  rw [hTcard] at hcard
  exact hcard


/-- 层值严格递减（`res ≥ 1` 时）：`a0 / b^(ℓ+1) < a0 / b^ℓ`。 -/
lemma f2_layer_decr (b a0 ℓ : ℕ) (hb : 2 ≤ b) (hpos : 1 ≤ a0 / b ^ ℓ) :
    a0 / b ^ (ℓ + 1) < a0 / b ^ ℓ := by
  have h1 : a0 / b ^ (ℓ + 1) = (a0 / b ^ ℓ) / b := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1]
  exact Nat.div_lt_self hpos (by omega)

/-- 层值严格单调（`t₁ < t₂`、末点值 `≥ 1`）：`a0 / b^t₂ < a0 / b^t₁`。 -/
lemma f2_layer_strict (b a0 t₁ t₂ : ℕ) (hb : 2 ≤ b) (hpos : 1 ≤ a0 / b ^ t₂)
    (hlt : t₁ < t₂) :
    a0 / b ^ t₂ < a0 / b ^ t₁ := by
  have hmono : ∀ j, a0 / b ^ (j + 1) ≤ a0 / b ^ j := fun j => by
    have h1 : a0 / b ^ (j + 1) = (a0 / b ^ j) / b := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h1]
    exact Nat.div_le_self _ _
  induction t₂, hlt using Nat.le_induction with
  | base =>
      have hpos1 : 1 ≤ a0 / b ^ t₁ := le_trans hpos (hmono t₁)
      exact f2_layer_decr b a0 t₁ hb hpos1
  | succ m hm ih =>
      have hposm : 1 ≤ a0 / b ^ m := le_trans hpos (hmono m)
      have hstep : a0 / b ^ (m + 1) < a0 / b ^ m := f2_layer_decr b a0 m hb hposm
      have hlt2 : a0 / b ^ m < a0 / b ^ t₁ := ih hposm
      omega


attribute [local instance] Classical.propDecidable

/-- 失败集 Finset 基数（L≥2）：`F = {res < k | ncFailPf res}` 分解为
base（`0` 与 `k/b^t, 2≤t<L`）∪ Blk 层值 ∪ c 支单点的互不交并。
计数：`|F| = (L-1) + |{ℓ < L-1 : BlkPf ℓ ∧ (R≠0 → 1≤ℓ)}| + (if R=0 ∧ Spec then 1 else 0)`。 -/
lemma f2_fail_cardset (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    ((Finset.range k).filter (fun res => ncFailPf b M R k a0 res)).card =
      ((Nat.digits b k).length - 1) +
        ((Finset.range ((Nat.digits b k).length - 1)).filter (fun ℓ =>
          BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ))).card +
        (if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0) := by
  classical
  have hb0 : 0 < b := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  set L := (Nat.digits b k).length with hLdef
  -- 层集与值集
  set blkL : Finset ℕ := (Finset.range (L - 1)).filter (fun ℓ =>
    BlkPf b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ)) with hblkLdef
  set blkVals : Finset ℕ := blkL.image (fun ℓ => a0 / b ^ ℓ) with hblkVdef
  set baseVals : Finset ℕ := insert 0 ((Finset.Ico 2 L).image (fun t => k / b ^ t)) with hbaseVdef
  set cSpec : Prop := R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) with hcSpecdef
  set cSet : Finset ℕ := if cSpec then {k / b} else ∅ with hcSetdef
  -- F 的分解
  have hF : (Finset.range k).filter (fun res => ncFailPf b M R k a0 res) =
      baseVals ∪ blkVals ∪ cSet := by
    ext res
    rw [hbaseVdef, hblkVdef, hcSetdef]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, Finset.mem_Ico, Finset.mem_singleton, false_or]
    constructor
    · rintro ⟨hresk, hf⟩
      rcases hf with rfl | ⟨t, ht2, htL, rfl⟩ |
        ⟨ℓ, hℓrange, hℓeq, hblk, hℓge⟩ | ⟨hR0, rfl, hexc⟩
      · left; left; left; rfl
      · left; left; right; exact ⟨t, ⟨ht2, htL⟩, rfl⟩
      · left; right
        refine ⟨ℓ, ?_, hℓeq⟩
        simp only [hblkLdef, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hblk, hℓge⟩
        omega
      · right
        rw [if_pos (show cSpec from ⟨hR0, hexc⟩)]
        simp
    · rintro (((rfl | ⟨t, ⟨ht2, htL⟩, rfl⟩) | ⟨ℓ, hℓmem, hℓeq⟩) | hc)
      · exact ⟨hk, Or.inl rfl⟩
      · refine ⟨?_, Or.inr (Or.inl ⟨t, ht2, htL, rfl⟩)⟩
        have h1 : 1 ≤ k / b ^ t := by
          have h2 : b ^ t ≤ k := by
            by_contra hc
            push_neg at hc
            have h3 : (Nat.digits b k).length ≤ t :=
              (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr hc
            omega
          exact Nat.div_pos h2 (pow_pos hb0 t)
        have h5 : k / b ^ t < k := by
          apply Nat.div_lt_self hk
          have : 0 < b ^ t := pow_pos hb0 t
          have h6 : 1 < b ^ t := by
            rcases t with _ | t
            · omega
            · calc 1 < b ^ 1 := by simp; omega
              _ ≤ b ^ (t + 1) := Nat.pow_le_pow_right hb0 (by omega)
          omega
        exact h5
      · rw [hblkLdef] at hℓmem
        obtain ⟨hℓrange, hblk, hℓge⟩ := Finset.mem_filter.mp hℓmem
        rw [Finset.mem_range] at hℓrange
        refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨ℓ, ⟨by omega, by omega⟩, hℓeq, hblk, hℓge⟩))⟩
        have h1 : 1 ≤ a0 / b ^ ℓ := hblk.1
        have h2 : a0 / b ^ ℓ < k := lt_of_le_of_lt (Nat.div_le_self _ _) ha0
        rw [hℓeq] at h2
        exact h2
      · by_cases hcs : cSpec
        · rw [if_pos hcs] at hc
          simp only [Finset.mem_singleton] at hc
          obtain ⟨hR0, hexc⟩ := hcs
          refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨hR0, hc, hexc⟩))⟩
          have h1 : k / b < k := Nat.div_lt_self hk (by omega)
          rw [hc]; exact h1
        · rw [if_neg hcs] at hc
          exact absurd hc (Finset.notMem_empty res)
  -- baseVals 基数 = L-1：t ↦ k/b^t 在 Ico 2 L 上单射（值 ≥1 由 t < L），0 不在像中
  have hbpos_of : ∀ t : ℕ, t < L → 1 ≤ k / b ^ t := by
    intro t htL
    have h2 : b ^ t ≤ k := by
      by_contra hc
      push_neg at hc
      have h3 : (Nat.digits b k).length ≤ t :=
        (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr hc
      omega
    exact Nat.div_pos h2 (pow_pos hb0 t)
  have hbase_inj : Set.InjOn (fun t => k / b ^ t) (Finset.Ico 2 L : Finset ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · have hlt := f2_layer_strict b k t₁ t₂ hb (hbpos_of t₂ ht₂.2) h
      rw [heq] at hlt
      omega
    · exact h
    · have hlt := f2_layer_strict b k t₂ t₁ hb (hbpos_of t₁ ht₁.2) h
      rw [← heq] at hlt
      omega
  have hbase_card : baseVals.card = L - 1 := by
    rw [hbaseVdef]
    have h0not : (0 : ℕ) ∉ (Finset.Ico 2 L).image (fun t => k / b ^ t) := by
      rw [Finset.mem_image]
      rintro ⟨t, ht, heq⟩
      rw [Finset.mem_Ico] at ht
      have h1 := hbpos_of t ht.2
      omega
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn hbase_inj,
      Nat.card_Ico]
    omega
  -- blkVals 基数 = blkL 基数：ℓ ↦ a0/b^ℓ 单射（Blk 给值 ≥1）
  have hblk_inj : Set.InjOn (fun ℓ => a0 / b ^ ℓ) (blkL : Finset ℕ) := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, hblkLdef, Finset.mem_filter] at h₁ h₂
    have hpos1 : 1 ≤ a0 / b ^ ℓ₁ := h₁.2.1.1
    have hpos2 : 1 ≤ a0 / b ^ ℓ₂ := h₂.2.1.1
    rcases lt_trichotomy ℓ₁ ℓ₂ with h | h | h
    · have hlt := f2_layer_strict b a0 ℓ₁ ℓ₂ hb hpos2 h
      rw [heq] at hlt
      omega
    · exact h
    · have hlt := f2_layer_strict b a0 ℓ₂ ℓ₁ hb hpos1 h
      rw [← heq] at hlt
      omega
  have hblk_card : blkVals.card = blkL.card := by
    rw [hblkVdef, Finset.card_image_of_injOn hblk_inj]
  -- 不交：baseVals ∩ blkVals = ∅（无档 vs 有档）；cSet ∩ (base∪blk) = ∅
  have htier_of_some : ∀ (r s : ℕ), (r + 1) * b ^ s ≤ k → k ≤ r * b ^ (s + 1) → 1 ≤ r → r < k →
      stairH b r k = some s := by
    intro r s hl hr hr1 hrk
    exact (stairH_eq_some_iff b r k s hb hr1 hrk).mpr ⟨hl, hr⟩
  have hnotier_blk : ∀ ℓ ∈ blkL, stairH b (a0 / b ^ ℓ) k ≠ none := by
    intro ℓ hℓ
    rw [hblkLdef, Finset.mem_filter] at hℓ
    obtain ⟨-, ⟨hpos, s, -, hl, hr, -⟩, -⟩ := hℓ
    have hrk : a0 / b ^ ℓ < k := lt_of_le_of_lt (Nat.div_le_self _ _) ha0
    have hsome := htier_of_some _ s hl hr hpos hrk
    rw [hsome]
    simp
  have hdisj_base_blk : Disjoint baseVals blkVals := by
    rw [Finset.disjoint_iff_ne]
    intro r hr1 r2 hr2 hrreq
    rw [hbaseVdef] at hr1
    rw [hblkVdef, Finset.mem_image] at hr2
    obtain ⟨ℓ, hℓ, hℓeq⟩ := hr2
    have hblkne := hnotier_blk ℓ hℓ
    subst hrreq
    rw [Finset.mem_insert] at hr1
    rcases hr1 with h0 | himg
    · rw [hℓeq, h0] at hblkne
      rw [hblkLdef, Finset.mem_filter] at hℓ
      have hpos : 1 ≤ a0 / b ^ ℓ := hℓ.2.1.1
      omega
    · rw [Finset.mem_image] at himg
      obtain ⟨t, ht, hteq⟩ := himg
      rw [Finset.mem_Ico] at ht
      rw [hℓeq, ← hteq] at hblkne
      have hnone := stairH_prefix_none b k t hb hbk (by omega) ht.2 (hbpos_of t ht.2)
      rw [hnone] at hblkne
      exact hblkne rfl
  have hdisj_c_base : Disjoint cSet baseVals := by
    rw [Finset.disjoint_iff_ne, hcSetdef]
    by_cases hcs : cSpec
    · rw [if_pos hcs]
      intro r hr1 r2 hr2 hrreq
      rw [Finset.mem_singleton] at hr1
      subst hr1
      subst hrreq
      rw [hbaseVdef, Finset.mem_insert] at hr2
      rcases hr2 with h0 | himg
      · have hkb : b ≤ k := by
          by_contra hc
          push_neg at hc
          have h3 : (Nat.digits b k).length ≤ 1 :=
            (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hc)
          omega
        have hcpos : 1 ≤ k / b := Nat.div_pos hkb hb0
        omega
      · rw [Finset.mem_image] at himg
        obtain ⟨t, ht, hteq⟩ := himg
        rw [Finset.mem_Ico] at ht
        have hkb1 : b ≤ k := by
          by_contra hc
          push_neg at hc
          have h3 : (Nat.digits b k).length ≤ 1 :=
            (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hc)
          omega
        have hnone1 : stairH b (k / b) k = none := by
          have h := stairH_prefix_none b k 1 hb hbk (by omega) (by omega)
            (by rw [pow_one]; exact Nat.div_pos hkb1 hb0)
          simpa using h
        have hlt1 : k / b ^ t < k / b ^ 1 :=
          f2_layer_strict b k 1 t hb (hbpos_of t ht.2) (by omega)
        rw [pow_one, hteq] at hlt1
        exact absurd hlt1 (lt_irrefl _)
    · rw [if_neg hcs]
      intro r hr1
      simp at hr1
  have hdisj_c_blk : Disjoint cSet blkVals := by
    rw [Finset.disjoint_iff_ne, hcSetdef]
    by_cases hcs : cSpec
    · rw [if_pos hcs]
      intro r hr1 r2 hr2 hrreq
      rw [Finset.mem_singleton] at hr1
      subst hr1
      subst hrreq
      rw [hblkVdef, Finset.mem_image] at hr2
      obtain ⟨ℓ, hℓ, hℓeq⟩ := hr2
      have hblkne := hnotier_blk ℓ hℓ
      rw [hℓeq] at hblkne
      have hkb1 : b ≤ k := by
        by_contra hc
        push_neg at hc
        have h3 : (Nat.digits b k).length ≤ 1 :=
          (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simpa using hc)
        omega
      have hnone1 : stairH b (k / b) k = none := by
        have h := stairH_prefix_none b k 1 hb hbk (by omega) (by omega)
          (by rw [pow_one]; exact Nat.div_pos hkb1 hb0)
        simpa using h
      rw [hnone1] at hblkne
      exact hblkne rfl
    · rw [if_neg hcs]
      intro r hr1
      simp at hr1
  have hc_card : cSet.card =
      (if R = 0 ∧ (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)) then 1 else 0) := by
    rw [hcSetdef]
    by_cases hcs : cSpec
    · rw [if_pos hcs, if_pos hcs]
      simp
    · rw [if_neg hcs, if_neg hcs]
      simp
  -- 汇合
  have hdisj_union_c : Disjoint (baseVals ∪ blkVals) cSet := by
    rw [Finset.disjoint_left]
    intro r hr
    rw [Finset.mem_union] at hr
    rcases hr with hr | hr
    · exact Finset.disjoint_left.mp hdisj_c_base.symm hr
    · exact Finset.disjoint_left.mp hdisj_c_blk.symm hr
  rw [hF]
  have step1 : (baseVals ∪ blkVals ∪ cSet).card =
      (baseVals ∪ blkVals).card + cSet.card :=
    Finset.card_union_of_disjoint hdisj_union_c
  have step2 : (baseVals ∪ blkVals).card = baseVals.card + blkVals.card :=
    Finset.card_union_of_disjoint hdisj_base_blk
  rw [step1, step2, hbase_card, hblk_card, hc_card, hblkLdef, hLdef]


/-- 失败 `res` 满足 `res < K0`（`α(res) = 0`）：四支逐一。 -/
lemma f2_fail_lt_K0 (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hL : 2 ≤ (Nat.digits b k).length)
    (hf : ncFailPf b M R k a0 res) :
    res < k / bPart b k := by
  have hb0 : 0 < b := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < bPart b k := by omega
  have hBle : bPart b k ≤ b := Nat.le_of_dvd hb0 hB
  have hK0eq : (k / bPart b k) * bPart b k = k := by rw [Nat.mul_comm]; exact hmul
  have hof : ∀ r : ℕ, r * b < k → r < k / bPart b k := by
    intro r hrb
    have h3 : r * bPart b k < (k / bPart b k) * bPart b k := by
      have h4 : r * bPart b k ≤ r * b := Nat.mul_le_mul_left r hBle
      omega
    exact (Nat.mul_lt_mul_right hBpos).mp h3
  rcases hf with h0 | ⟨t, ht2, htL, hreq⟩ |
    ⟨ℓ₀, -, ha0div, hblk, hℓ₀ge1⟩ | ⟨hR0, hresc, -⟩
  · rw [h0]; omega
  · rw [hreq]
    apply hof
    have hle1 : k / b ^ t ≤ k / b ^ 2 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right hb0 ht2) (pow_pos hb0 2)
    have hle2 : (k / b ^ 2) * b ≤ k / b := by
      have e1 : k / b ^ 2 = (k / b) / b := by
        rw [pow_two, Nat.div_div_eq_div_mul]
      rw [e1]
      have h4 : (k / b) / b * b ≤ k / b := Nat.div_mul_le_self _ _
      exact h4
    have hlt : k / b < k := Nat.div_lt_self hk (by omega)
    have hmul1 : k / b ^ t * b ≤ (k / b ^ 2) * b := Nat.mul_le_mul_right b hle1
    omega
  · obtain ⟨hres1ge, s, -, ht1l, ht2r, hblock⟩ := hblk
    rw [ha0div] at ht1l ht2r
    apply hof
    by_cases hR0b : R = 0
    · by_cases hℓ0 : ℓ₀ = 0
      · subst hℓ0
        rw [if_pos hR0b] at hblock
        have hs1 : 1 ≤ s := by
          by_contra hc
          have hs0 : s = 0 := by omega
          subst hs0
          simp only [Nat.cast_zero, sub_zero, Int.zero_emod] at hblock
          exact hblock rfl
        have h1 : (res + 1) * b ≤ (res + 1) * b ^ s :=
          Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hs1)
        have e : (res + 1) * b = res * b + b := by ring
        omega
      · have hℓ1 : 1 ≤ ℓ₀ := by omega
        have h1 : res * b ≤ res * b ^ ℓ₀ :=
          Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
        have h2 : res * b ^ ℓ₀ ≤ a0 := by
          rw [← ha0div]
          exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
        omega
    · have hℓ1 : 1 ≤ ℓ₀ := hℓ₀ge1 hR0b
      have h1 : res * b ≤ res * b ^ ℓ₀ :=
        Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hb0 hℓ1)
      have h2 : res * b ^ ℓ₀ ≤ a0 := by
        rw [← ha0div]
        exact Nat.div_mul_le_self a0 (b ^ ℓ₀)
      omega
  · rw [hresc]
    obtain ⟨u1, hb_eq⟩ := hB
    have hu1 : 1 ≤ u1 := by
      rcases Nat.eq_zero_or_pos u1 with h0 | hpos
      · rw [h0, Nat.mul_zero] at hb_eq; omega
      · exact hpos
    have hq1 : (k / b) * bPart b k ≤ (k / b) * b := Nat.mul_le_mul_left _ hBle
    have hq2 : (k / b) * b ≤ k := Nat.div_mul_le_self k b
    have hq3 : (k / b) * bPart b k ≠ k := by
      intro he
      have h4 : (k / b) * b = (k / b) * bPart b k * u1 := by
        have hcc := congrArg (fun x => (k / b) * x) hb_eq
        simpa [mul_assoc] using hcc
      rw [he] at h4
      have h5 : u1 = 1 := by
        have h6 : k * u1 ≤ k * 1 := by
          have h8 : (k / b) * b ≤ k := hq2
          rw [h4] at h8
          omega
        have h9 : u1 ≤ 1 := Nat.le_of_mul_le_mul_left h6 hk
        omega
      have hu1eq : u1 = 1 := h5
      rw [hu1eq] at hb_eq
      simp only [Nat.mul_one] at hb_eq
      have hBltb : bPart b k < b := hBlt
      omega
    have hlt : (k / b) * bPart b k < (k / bPart b k) * bPart b k := by
      have h10 : (k / bPart b k) * bPart b k = k := hK0eq
      have h11 : (k / b) * bPart b k ≤ k := le_trans hq1 hq2
      have h12 : (k / b) * bPart b k ≠ (k / bPart b k) * bPart b k := by
        rw [h10]; exact hq3
      omega
    exact (Nat.mul_lt_mul_right hBpos).mp hlt

/-- 失败 τ 两两异类：`ncFailPf` 两 res 均 `< K0`，故 `%K0` 即本身，
不同 ⟹ β 不同 ⟹ nc_beta_separate 第三分量。 -/
lemma f2_fail_separate (b M R k a0 res res' : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k)
    (hL : 2 ≤ (Nat.digits b k).length)
    (hf : ncFailPf b M R k a0 res) (hf' : ncFailPf b M R k a0 res') :
    res ≠ res' → qT b 0 M R k a0 res ≠ qT b 0 M R k a0 res' := by
  intro hne
  have h1 : res < k / bPart b k := f2_fail_lt_K0 b M R k a0 res hb hM hR hk hbk hgcd hB ha0 hres hL hf
  have h2 : res' < k / bPart b k := f2_fail_lt_K0 b M R k a0 res' hb hM hR hk hbk hgcd hB ha0 hres' hL hf'
  have hβne : res % (k / bPart b k) ≠ res' % (k / bPart b k) := by
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    exact hne
  exact (nc_beta_separate b M R k a0 res res' hb hM hR hk hbk hgcd hB ha0 hres hres' hβne).2.2


/-- 失败像基数（L≥2）：`Ffail = qT '' {res | ncFailPf res}` 的 `Nat.card` 等于
失败集 Finset 基数（τ 两两异类，`f2_fail_separate`）。 -/
lemma f2_fail_image_card (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    Nat.card (qT b 0 M R k a0 '' {res | res < k ∧ ncFailPf b M R k a0 res}) =
      ((Finset.range k).filter (fun res => ncFailPf b M R k a0 res)).card := by
  classical
  have hsub : {res | res < k ∧ ncFailPf b M R k a0 res} =
      ↑((Finset.range k).filter (fun res => ncFailPf b M R k a0 res)) := by
    ext res
    simp [Finset.mem_filter]
  rw [hsub, ← Finset.coe_image, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
  by_contra hne
  exact f2_fail_separate b M R k a0 x y hb hM hR hk hbk hgcd hB ha0 hx.1 hy.1 hL hx.2 hy.2 hne hxy

lemma f2_main_L1_le (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL1 : (Nat.digits b k).length = 1) :
    Nat.card (Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) ≤
    M * (k / bPart b k + 1) + 1 := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]; exact Nat.le_mul_of_pos_left K0 hBpos
  have hbk_le : ¬ b ≤ k := by
    intro hle
    have h1 : k < b ^ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ≤ (Nat.digits b k).length := by
        by_contra hh
        push_neg at hh
        have hlen : (Nat.digits b k).length ≤ 1 := by omega
        have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hlen
        simp at hlt
        simp only [pow_one] at hc
        omega
      omega
    simp at h1
    omega
  have hk_lt_b : k < b := by
    have h1 : k < b ^ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ≤ (Nat.digits b k).length := by
        by_contra hh
        push_neg at hh
        have hle : (Nat.digits b k).length ≤ 1 := by omega
        have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
        simp at hlt
        simp only [pow_one] at hc
        omega
      omega
    simpa using h1
  have hK0_lt_u1 : K0 < u1 := by
    have h1 : B * K0 < B * u1 := by
      have hb_eq2 : b = B * u1 := (Nat.mul_div_cancel' hB).symm
      omega
    exact (Nat.mul_lt_mul_left hBpos).mp h1
  have hβs0 : βs = 0 := by
    rw [hβsdef]
    exact Nat.div_eq_of_lt (by omega)
  have hβsK0 : βs < K0 := by
    have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  -- arep 与 res1
  set arep : ℕ → ℕ := fun β => if β = βs then 0 else if β = β0 then α1 else 1 with harepdef
  have harepB : ∀ β, β < K0 → arep β < B := by
    intro β hβ
    rw [harepdef]; simp only
    split_ifs <;> omega
  set res1 : Fin K0 × Fin M → ℕ := fun p => arep p.1.val * K0 + p.1.val with hres1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    exact hres_lt _ _ (harepB _ p.1.isLt) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    exact hres_mod _ _ p.1.isLt
  -- Ψ 标签与满射
  classical
  set cond : Prop := β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B) with hconddef
  set gβ : ℕ → ℕ := fun β => β * b / k with hgβdef
  have hgβ_mem : ∀ β : ℕ, β < K0 → gβ β ∈ layerI b k β := by
    intro β hβ
    rw [layerI, Finset.mem_Icc]
    constructor
    · exact le_refl _
    · apply Nat.div_le_div_right
      omega
  set xv : Fin K0 × Fin M → ℕ := fun p =>
    (p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) % M with hxvdef
  have hxvlt : ∀ p : Fin K0 × Fin M, xv p < M := fun p => Nat.mod_lt _ hM0
  set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
  have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
  have hresS_mod : ∀ v : Fin M, (resS v) % K0 = βs := fun v => hres_mod astar βs hβsK0
  -- Smain 与 Ψ
  set Smain : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSdef
  set T := (Fin K0 × Fin M) ⊕ Fin M ⊕ (if cond then Unit else PEmpty) with hTdef
  haveI : Fintype T := by
    rw [hTdef]
    split_ifs <;> infer_instance
  set Ψv : (Fin K0 × Fin M) → ℕ := fun p => b ^ (xv p) * k + res1 p with hΨ1def
  set Ψ : T → Smain := fun t => match t with
    | Sum.inl p => ⟨qT b 0 M R k a0 (Ψv p),
        ⟨(⟨res1 p, hres1_lt p⟩, ⟨xv p, hxvlt p⟩), by rw [hΨ1def]⟩⟩
    | Sum.inr (Sum.inl v) => ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v),
        ⟨(⟨resS v, hresS_lt v⟩, ⟨v.val, v.isLt⟩), rfl⟩⟩
    | Sum.inr (Sum.inr u) => if h : cond then
        ⟨qT b 0 M R k a0 (b ^ R * k + a0),
          ⟨(⟨a0, ha0⟩, ⟨R, hR⟩), rfl⟩⟩
      else (by rw [if_neg h] at u; exact PEmpty.elim u) with hΨdef
  -- win 值表在本件的实例
  have hu1ge : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hwin_L1 : ∀ (β α' g : ℕ), β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = (if α' = 0 ∧ g = 0 then (1 : ℤ) else 0) := by
    intro β α' g hβ hα' hg
    obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg
    exact f2_L1_window_const b k B K0 u1 α' β g hb hBpos hk_eq hb_eq hα' hβ hu1ge hg_lo hg_hi
  have hwin_hi : ∀ (β α' g : ℕ), βs < β → β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = 0 := by
    intro β α' g hgt hβ hα' hg
    have h := hwin_L1 β α' g hβ hα' hg
    have hg1 : 1 ≤ g := by
      have h1 : β * b / k ≤ g := (Finset.mem_Icc.mp hg).1
      have h2 : 1 ≤ β * b / k := by
        rw [hβs0] at hgt
        have h3 : k ≤ β * b := by
          calc k ≤ b := hk_lt_b.le
            _ = 1 * b := (Nat.one_mul b).symm
            _ ≤ β * b := Nat.mul_le_mul_right b (by omega)
        exact Nat.div_pos h3 hk
      omega
    simp only [show ¬ (α' = 0 ∧ g = 0) by omega, ↓reduceIte] at h
    exact h
  have hwin_star : ∀ (α' g : ℕ), α' < B → g ∈ layerI b k βs →
      padz b (α' * u1 + g) = if (α' = 0 ∧ g = 0) then 1 else 0 := by
    intro α' g hα' hg
    exact hwin_L1 βs α' g hβsK0 hα' hg
  have hI_lo : ∀ β : ℕ, β < βs → ∀ g ∈ layerI b k β, g = 0 := by
    intro β hβlt g hg
    rw [hβs0] at hβlt
    omega
  have hgβ_star : gβ βs = 0 := by
    rw [hgβdef]
    simp only
    apply Nat.div_eq_of_lt
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs * b ≤ βs * u1 * B := by
      have hBu1 : B * u1 = b := Nat.mul_div_cancel' hB
      have e : βs * b = (βs * u1) * B := by rw [← hBu1]; ring
      rw [e]
    have h3 : βs * b < k := by
      rw [hβs0]
      simp [hk]
    exact h3
  -- xv 首分量：(xv + padz(arep·u1+gβ))%M = v
  have hxv_win : ∀ p : Fin K0 × Fin M,
      (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        (p.2.val : ℤ) := by
    intro p
    have htab := hwin_L1 p.1.val (arep p.1.val) (gβ p.1.val) p.1.isLt (harepB _ p.1.isLt) (hgβ_mem _ p.1.isLt)
    have hpad01 : padz b (arep p.1.val * u1 + gβ p.1.val) = 0 ∨
        padz b (arep p.1.val * u1 + gβ p.1.val) = 1 := by
      by_cases hc : arep p.1.val = 0 ∧ gβ p.1.val = 0
      · rw [htab, if_pos hc]; exact Or.inr rfl
      · rw [htab, if_neg hc]; exact Or.inl rfl
    have htcast : ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) =
        padz b (arep p.1.val * u1 + gβ p.1.val) := by
      rcases hpad01 with h | h <;> rw [h] <;> simp
    have hxvlt' : xv p < M := hxvlt p
    have h1 : (((xv p : ℕ) : ℤ)) % (M : ℤ) = ((p.2.val : ℤ) + 2 * (M : ℤ) -
        padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      simp only [hxvdef]
      rw [Int.natCast_mod]
      have h2 : (((p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) : ℕ) : ℤ) =
          (p.2.val : ℤ) + 2 * (M : ℤ) - ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) := by
        have hle : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ p.2.val + 2 * M := by
          rw [← htcast]
          have h3 : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ 1 := by
            rcases hpad01 with h | h <;> rw [h] <;> simp
          omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h2, htcast, Int.emod_emod]
    have h2 : ((xv p : ℤ)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [h1]
      have h3 : (2 * (M : ℤ)) % (M : ℤ) = 0 := by simp
      have h4 : ((p.2.val : ℤ) + 2 * (M : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) =
          ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) + 2 * (M : ℤ) := by ring
      rw [h4, Int.add_emod, h3]
      simp
    have h3 : (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
          padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [Int.add_emod, h2, ← Int.add_emod]
    have h4 : (p.2.val : ℤ) % (M : ℤ) = (p.2.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2.isLt)
    rw [h3]
    have h5 : (p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
        padz b (arep p.1.val * u1 + gβ p.1.val) = (p.2.val : ℤ) := by ring
    rw [h5, h4]
  -- xv 的 ℕ 模算：padz=1 支 ((v+2M-1)%M) 的值
  have hxv_eq : ∀ (v t : ℕ), t ≤ 1 → v < M →
      ((v + 2 * M - t) % M) = (v + M - t) % M := by
    intro v t ht hv
    rw [show v + 2 * M - t = (v + M - t) + M by omega, Nat.add_mod_right]
  -- 满射
  have hsurj : ∀ y : Smain, ∃ t, Ψ t = y := by
    rintro ⟨y, ⟨⟨rres, hresr⟩, ⟨xr, hxr⟩⟩, rfl⟩
    -- Ψval 解包需要res/xr形：y = qT (b^xr·k+rres)
    by_cases hacc : rres = a0 ∧ xr = R
    · obtain ⟨hr0, hx0⟩ := hacc
      simp only [hr0, hx0]
      by_cases hcond : cond
      · refine ⟨Sum.inr (Sum.inr (if_pos hcond ▸ ())), ?_⟩
        apply Subtype.ext
        simp only [hΨdef, hcond, ↓reduceIte]
        rfl
      · -- ¬cond：α0=0∧β0=βs 或 (α0≥1∧B=2∧β0=βs)
        rw [hconddef] at hcond
        push Not at hcond
        obtain ⟨hβ0eq, hαB⟩ := hcond
        by_cases hα00 : α0 = 0
        · subst hα00
          have hβ0s : β0 = βs := hβ0eq
          subst hβ0s
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = R := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((R + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((R + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : R + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show R + 1 + M - 1 = (R + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hR]
            · have hReq : R + 1 = M := by omega
              have h3 : (R + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = R := by omega
              rw [e, Nat.mod_eq_of_lt (by omega)]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(R + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p, ha0_eq]
          simp
        · -- α0≥1、B=2、β0=βs、astar=1=α0
          have hα01ge : 1 ≤ α0 := by omega
          have hB2 : B = 2 := by omega
          have hα01 : α0 = 1 := by omega
          have hβ0s : β0 = βs := by omega
          subst hα01
          subst hβ0s
          refine ⟨Sum.inr (Sum.inl ⟨R, hR⟩), ?_⟩
          apply Subtype.ext
          show qT b 0 M R k a0 (b ^ R * k + resS ⟨R, hR⟩) =
            qT b 0 M R k a0 (b ^ R * k + a0)
          simp only [hresSdef, hastardef]
          rw [if_neg (by omega : ¬ (True ∧ 3 ≤ B))]
          simp [ha0_eq]
    · -- 非 acc
      set β := rres % K0 with hβdef
      set α := rres / K0 with hαdef
      have hK0eq : (k / bPart b k) = K0 := rfl
      have hrres : rres = α * K0 + β := by
        have h := (Nat.div_add_mod rres K0).symm
        rw [Nat.mul_comm] at h
        exact h
      have hβlt : β < K0 := Nat.mod_lt _ hK0pos
      have hαB : α < B := by
        have h1 : α * K0 ≤ rres := by rw [hrres]; omega
        have h2 : K0 * B = k := by
          rw [Nat.mul_comm]
          exact hmul
        by_contra hc
        push Not at hc
        have h3 : B * K0 ≤ α * K0 := Nat.mul_le_mul_right _ hc
        omega
      by_cases hβs : β = βs
      · rw [hβs] at hrres
        by_cases hα0 : α = 0
        · rw [hα0] at hrres
          -- F1 (βs, (x+1)%M)
          refine ⟨Sum.inl (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩), ?_⟩
          have hxvp : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = xr := by
            have h1 : xv (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) =
                ((xr + 1) % M + 2 * M - 1) % M := by
              rw [hxvdef]
              simp only [hgβ_star, harepdef, ↓reduceIte, zero_mul, zero_add, nc_padz_zero b hb]
              simp
            rw [h1, hxv_eq ((xr + 1) % M) 1 (by omega) (Nat.mod_lt _ hM0)]
            by_cases hlt : xr + 1 < M
            · rw [Nat.mod_eq_of_lt hlt,
                show xr + 1 + M - 1 = (xr + 1 - 1) + M by omega,
                Nat.add_mod_right, Nat.add_sub_cancel, Nat.mod_eq_of_lt hxr]
            · have hReq : xr + 1 = M := by omega
              have h3 : (xr + 1) % M = 0 := by rw [hReq, Nat.mod_self]
              rw [h3]
              have e : 0 + M - 1 = xr := by omega
              rw [e, Nat.mod_eq_of_lt hxr]
          have hres1p : res1 (⟨βs, hβsK0⟩, ⟨(xr + 1) % M, Nat.mod_lt _ hM0⟩) = βs := by
            simp [hres1def, harepdef]
          apply Subtype.ext
          simp only [hΨdef, hΨ1def, hxvp, hres1p]
          rw [hrres]
          simp
        · -- FS (xr)
          have hα1' : 1 ≤ α := Nat.pos_of_ne_zero hα0
          refine ⟨Sum.inr (Sum.inl ⟨xr, hxr⟩), ?_⟩
          apply Subtype.ext
          simp only [hΨdef, hresSdef]
          -- 目标 qT 等：经 nc_window_eq_iff（win 两分量 padz=0、acc 同假或同元）
          rw [nc_window_eq_iff_qT_eq_main b M R k a0 (astar * K0 + βs) rres xr xr astar α βs βs
            hb hM hR hk hbk hgcd hB ha0 (hres_lt astar βs (Nat.lt_of_succ_le hastarB) hβsK0) hresr hxr hxr
            rfl hrres hβsK0 hβsK0 (Nat.lt_of_succ_le hastarB) hαB]
          refine ⟨rfl, ?_, ?_⟩
          · intro g hg
            rw [hwin_star astar g (Nat.lt_of_succ_le hastarB) hg, hwin_star α g hαB hg,
              if_neg (by rw [hastardef]; split_ifs <;> simp : ¬ (astar = 0 ∧ g = 0)),
              if_neg (by omega : ¬ (α = 0 ∧ g = 0))]
          · -- acc 同：目标非 acc；Ψ 元 astar·K0+βs：=a0 仅当不可达支
            constructor
            · rintro ⟨h1, h2⟩
              exfalso
              apply hacc
              have h3 : β0 = βs := by
                have h4 : (astar * K0 + βs) % K0 = a0 % K0 := by rw [h1]
                rw [hres_mod astar βs hβsK0, ha0_eq, hres_mod α0 β0 hβ0] at h4
                exact h4.symm
              have h5 : astar = α0 := by
                have h6 : astar * K0 = α0 * K0 := by
                  have e1 : a0 = α0 * K0 + βs := by rw [ha0_eq, h3]
                  omega
                exact Nat.mul_right_cancel hK0pos h6
              have hB2ge : 2 ≤ B := hB2
              have hα01 : α0 = 1 := by
                rw [hastardef] at h5
                split_ifs at h5 with hc
                · exact hc.1
                · omega
              have hB2 : B = 2 := by
                by_cases hc : α0 = 1 ∧ 3 ≤ B
                · exfalso
                  rw [hastardef, if_pos hc] at h5
                  have hα01' : α0 = 1 := hc.1
                  omega
                · have hα01 : α0 = 1 := by
                    rw [hastardef, if_neg hc] at h5
                    exact h5.symm
                  have hB3 : B < 3 := by
                    by_contra hc3
                    exact hc ⟨hα01, by omega⟩
                  omega
              have hα2 : α < 2 := by
                rw [hB2] at hαB
                exact hαB
              have hα1 : α = 1 := by omega
              have hαeq : α = α0 := hα1.trans hα01.symm
              refine ⟨?_, h2⟩
              rw [hrres, ha0_eq, hαeq, ← h3]
            · rintro ⟨h1, h2⟩
              exact absurd ⟨h1, h2⟩ hacc
      · -- β ≠ βs：F1 (β, v)
        set v := (xr + (padz b (α * u1 + gβ β)).toNat) % M with hvdef
        have hvlt : v < M := Nat.mod_lt _ hM0
        refine ⟨Sum.inl (⟨β, hβlt⟩, ⟨v, hvlt⟩), ?_⟩
        have hres1p : res1 (⟨β, hβlt⟩, ⟨v, hvlt⟩) = arep β * K0 + β := rfl
        apply Subtype.ext
        simp only [hΨdef, hΨ1def, hres1p]
        rw [nc_window_eq_iff_qT_eq_main b M R k a0 (arep β * K0 + β) rres
          (xv (⟨β, hβlt⟩, ⟨v, hvlt⟩)) xr (arep β) α β β
          hb hM hR hk hbk hgcd hB ha0 (hres_lt _ _ (harepB _ hβlt) hβlt) hresr
          (hxvlt _) hxr rfl hrres hβlt hβlt (harepB _ hβlt) hαB]
        refine ⟨rfl, ?_, ?_⟩
        · intro g hg
          -- ((xv:ℤ)+padz(arep·u1+g))%M = ((xr:ℤ)+padz(α·u1+g))%M 分 β>βs / β<βs
          rcases lt_or_gt_of_ne hβs with hlt | hgt
          · rw [hβs0] at hlt
            omega
          · -- β > βs：padz 全 0
            rw [hwin_hi β (arep β) g hgt hβlt (harepB _ hβlt) hg,
              hwin_hi β α g hgt hβlt hαB hg]
            simp only [add_zero]
            have h1 := hxv_win (⟨β, hβlt⟩, ⟨v, hvlt⟩)
            rw [hwin_hi β (arep β) (gβ β) hgt hβlt (harepB _ hβlt) (hgβ_mem β hβlt)] at h1
            simp only [add_zero] at h1
            have h2 : ((xr : ℤ)) = (v : ℤ) := by
              have hvxr : v = xr := by
                rw [hvdef, hwin_hi β α (gβ β) hgt hβlt hαB (hgβ_mem β hβlt)]
                simp [Nat.mod_eq_of_lt hxr]
              rw [hvxr]
            rw [h1, h2, Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le v)
              (by exact_mod_cast hvlt)]
        · -- acc 同假
          constructor
          · rintro ⟨h1, h2⟩
            exfalso
            apply hacc
            have h3 : β0 = β := by
              have h4 : (arep β * K0 + β) % K0 = a0 % K0 := by rw [h1]
              rw [hres_mod (arep β) β hβlt, ha0_eq, hres_mod α0 β0 hβ0] at h4
              exact h4.symm
            have h4 : arep β = α0 := by
              have h5 : (arep β * K0 + β) = α0 * K0 + β0 := by rw [h1, ha0_eq, h3]
              rw [h3] at h5
              exact Nat.mul_right_cancel hK0pos (Nat.add_right_cancel h5)
            have h6 : arep β ≠ α0 ∨ β ≠ β0 := by
              by_cases hbe : β = β0
              · subst hbe
                left
                rw [harepdef]
                simp only []
                rw [if_neg hβs, if_true]
                exact hα1ne
              · right
                exact hbe
            rcases h6 with hne | hne
            · exact absurd h4 hne
            · exact absurd h3.symm hne
          · rintro ⟨h1, h2⟩
            exact absurd ⟨h1, h2⟩ hacc
  -- 基数
  have hcard : Nat.card Smain ≤ Nat.card T :=
    Nat.card_le_card_of_surjective Ψ hsurj
  have hK0e : k / bPart b k = K0 := rfl
  have hTcard : Nat.card T ≤ M * (k / bPart b k + 1) + 1 := by
    have hK0e' : k / bPart b k = K0 := rfl
    rw [hK0e']
    have hcardT : Nat.card T = K0 * M + M + (if cond then 1 else 0) := by
      rw [Nat.card_eq_fintype_card]
      by_cases hc : cond
      · simp only [hTdef, hc, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
        ring
      · simp only [hTdef, hc, ↓reduceIte, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_empty]
        simp [if_neg hc]
    rw [hcardT]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [e]
    split_ifs <;> omega
  exact le_trans hcard hTcard



/-- L=1 主像下界（标签单射）：`M*(K0+1) + [a0∉{0,中点}] ≤ |主像|`。
F1 标签 `(β,v) ↦ (arep β·K0+β, xv)`（win 首分量 `= v`）、
FS 标签 `w ↦ (astar·K0, w)`、acc 标签（cond 时）两两异类。
`β* = 0`；星层两线分离用窗口首分量（g=0：`D_{-1}` 首分量高 1）；
非星层 padz 用 `f2_L1_window_const`。 -/
lemma f2_main_L1_ge (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL1 : (Nat.digits b k).length = 1) :
    M * (k / bPart b k + 1) +
        (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) ≤
      Nat.card (Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hk_lt_b : k < b := by
    have h1 : k < b ^ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : 2 ≤ (Nat.digits b k).length := by
        by_contra hh
        push_neg at hh
        have hle : (Nat.digits b k).length ≤ 1 := by omega
        have hlt : k < b ^ 1 := (Nat.digits_length_le_iff (show 1 < b by omega) k).mp hle
        simp at hlt
        simp only [pow_one] at hc
        omega
      omega
    simpa using h1
  have hu1ge : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hK0_lt_u1 : K0 < u1 := by
    have h1 : B * K0 < B * u1 := by omega
    exact (Nat.mul_lt_mul_left hBpos).mp h1
  have hβs0 : βs = 0 := by
    rw [hβsdef]
    exact Nat.div_eq_of_lt (by omega)
  have hβsK0 : βs < K0 := by rw [hβs0]; exact hK0pos
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  set arep : ℕ → ℕ := fun β => if β = βs then 0 else if β = β0 then α1 else 1 with harepdef
  have harepB : ∀ β, β < K0 → arep β < B := by
    intro β hβ
    rw [harepdef]; simp only
    split_ifs <;> omega
  set res1 : Fin K0 × Fin M → ℕ := fun p => arep p.1.val * K0 + p.1.val with hres1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    exact hres_lt _ _ (harepB _ p.1.isLt) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    exact hres_mod _ _ p.1.isLt
  classical
  set gβ : ℕ → ℕ := fun β => β * b / k with hgβdef
  have hgβ_mem : ∀ β : ℕ, β < K0 → gβ β ∈ layerI b k β := by
    intro β hβ
    rw [layerI, Finset.mem_Icc]
    constructor
    · exact le_refl _
    · apply Nat.div_le_div_right
      omega
  set xv : Fin K0 × Fin M → ℕ := fun p =>
    (p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) % M with hxvdef
  have hxvlt : ∀ p : Fin K0 × Fin M, xv p < M := fun p => Nat.mod_lt _ hM0
  set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
  have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
  have hresS_mod : ∀ v : Fin M, (resS v) % K0 = βs := fun v => hres_mod astar βs hβsK0
  set Smain : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSdef
  set Ψv : (Fin K0 × Fin M) → ℕ := fun p => b ^ (xv p) * k + res1 p with hΨ1def
  set F1 : Fin K0 × Fin M → Smain := fun p =>
    ⟨qT b 0 M R k a0 (Ψv p), ⟨(⟨res1 p, hres1_lt p⟩, ⟨xv p, hxvlt p⟩), by rw [hΨ1def]⟩⟩ with hF1def
  set FS : Fin M → Smain := fun v =>
    ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v),
      ⟨(⟨resS v, hresS_lt v⟩, ⟨v.val, v.isLt⟩), rfl⟩⟩ with hFSdef
  -- padz 表（L1 版）
  have hwin_L1 : ∀ (β α' g : ℕ), β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = (if α' = 0 ∧ g = 0 then (1 : ℤ) else 0) := by
    intro β α' g hβ hα' hg
    obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg
    exact f2_L1_window_const b k B K0 u1 α' β g hb hBpos hk_eq hb_eq hα' hβ hu1ge hg_lo hg_hi
  have hwin_star : ∀ (α' g : ℕ), α' < B → g ∈ layerI b k βs →
      padz b (α' * u1 + g) = if (α' = 0 ∧ g = 0) then 1 else 0 := by
    intro α' g hα' hg
    exact hwin_L1 βs α' g hβsK0 hα' hg
  have hgβ_star : gβ βs = 0 := by
    rw [hgβdef]
    simp only [hβs0]
    simp
  -- xv 首分量（同上界件证法，padz 表换 hwin_L1）
  have hxv_win : ∀ p : Fin K0 × Fin M,
      (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        (p.2.val : ℤ) := by
    intro p
    have htab := hwin_L1 p.1.val (arep p.1.val) (gβ p.1.val) p.1.isLt (harepB _ p.1.isLt) (hgβ_mem _ p.1.isLt)
    have hpad01 : padz b (arep p.1.val * u1 + gβ p.1.val) = 0 ∨
        padz b (arep p.1.val * u1 + gβ p.1.val) = 1 := by
      by_cases hc : arep p.1.val = 0 ∧ gβ p.1.val = 0
      · rw [htab, if_pos hc]; exact Or.inr rfl
      · rw [htab, if_neg hc]; exact Or.inl rfl
    have htcast : ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) =
        padz b (arep p.1.val * u1 + gβ p.1.val) := by
      rcases hpad01 with h | h <;> rw [h] <;> simp
    have h1 : (((xv p : ℕ) : ℤ)) % (M : ℤ) = ((p.2.val : ℤ) + 2 * (M : ℤ) -
        padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      simp only [hxvdef]
      rw [Int.natCast_mod]
      have h2 : (((p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) : ℕ) : ℤ) =
          (p.2.val : ℤ) + 2 * (M : ℤ) - ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) := by
        have hle : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ p.2.val + 2 * M := by
          rw [← htcast]
          have h3 : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ 1 := by
            rcases hpad01 with h | h <;> rw [h] <;> simp
          omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h2, htcast, Int.emod_emod]
    have h2 : ((xv p : ℤ)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [h1]
      have h3 : (2 * (M : ℤ)) % (M : ℤ) = 0 := by simp
      have h4 : ((p.2.val : ℤ) + 2 * (M : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) =
          ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) + 2 * (M : ℤ) := by ring
      rw [h4, Int.add_emod, h3]
      simp
    have h3 : (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
          padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [Int.add_emod, h2, ← Int.add_emod]
    have h4 : (p.2.val : ℤ) % (M : ℤ) = (p.2.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2.isLt)
    rw [h3]
    have h5 : (p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
        padz b (arep p.1.val * u1 + gβ p.1.val) = (p.2.val : ℤ) := by ring
    rw [h5, h4]
  -- F1 单射
  have hF1inj : Function.Injective F1 := by
    intro p p' hpp
    have heq : qT b 0 M R k a0 (Ψv p) = qT b 0 M R k a0 (Ψv p') := congrArg Subtype.val hpp
    by_contra hne
    have hβeq : p.1.val = p'.1.val := by
      by_contra hβne
      have hmodne : (res1 p) % (k / bPart b k) ≠ (res1 p') % (k / bPart b k) := by
        have e1 : (res1 p) % (k / bPart b k) = p.1.val := hres1_mod p
        have e2 : (res1 p') % (k / bPart b k) = p'.1.val := hres1_mod p'
        rw [e1, e2]; exact hβne
      exact (nc_beta_separate b M R k a0 (res1 p) (res1 p') hb hM hR hk hbk hgcd hB ha0
        (hres1_lt p) (hres1_lt p') hmodne).1 (xv p) (xv p') (hxvlt p) (hxvlt p') heq
    have hveq : p.2.val = p'.2.val := by
      by_contra hvne
      have hwin := (nc_window_eq_iff_qT_eq_main b M R k a0 (res1 p) (res1 p') (xv p) (xv p')
        (arep p.1.val) (arep p'.1.val) p.1.val p'.1.val
        hb hM hR hk hbk hgcd hB ha0 (hres1_lt p) (hres1_lt p') (hxvlt p) (hxvlt p')
        rfl rfl p.1.isLt p'.1.isLt (harepB _ p.1.isLt) (harepB _ p'.1.isLt)).mp heq
      obtain ⟨-, hwin0, -⟩ := hwin
      have hg0 : gβ p.1.val ∈ layerI b k p.1.val := hgβ_mem _ p.1.isLt
      have h1 := hwin0 (gβ p.1.val) hg0
      have e1 := hxv_win p
      have e2 := hxv_win p'
      have hu1eq : (b / bPart b k) = u1 := rfl
      rw [hu1eq] at h1
      rw [← hβeq] at e2
      rw [h1] at e1
      rw [← hβeq] at e1
      rw [e1] at e2
      have h4 : (p.2.val : ℤ) = (p'.2.val : ℤ) := e2
      exact hvne (by exact_mod_cast h4)
    exact hne (Prod.ext (Fin.ext hβeq) (Fin.ext hveq))
  -- FS 单射
  have hFSinj : Function.Injective FS := by
    intro v v' hvv
    have heq : qT b 0 M R k a0 (b ^ v.val * k + resS v) =
        qT b 0 M R k a0 (b ^ v'.val * k + resS v') := congrArg Subtype.val hvv
    by_contra hne
    have hvne : v.val ≠ v'.val := fun he => hne (Fin.ext he)
    exact nc_ne_sameres_aux b M R k a0 (resS v') v.val v'.val hb hM hR hk ha0
      (hresS_lt v') v.isLt v'.isLt hvne heq
  -- F1 × FS 跨层分离
  have hcross : ∀ (p : Fin K0 × Fin M) (v : Fin M),
      qT b 0 M R k a0 (Ψv p) ≠ qT b 0 M R k a0 (b ^ v.val * k + resS v) := by
    intro p v heq
    by_cases hpβ : p.1.val = βs
    · have hwin := (nc_window_eq_iff_qT_eq_main b M R k a0 (res1 p) (resS v) (xv p) v.val
        (arep p.1.val) astar p.1.val βs
        hb hM hR hk hbk hgcd hB ha0 (hres1_lt p) (hresS_lt v) (hxvlt p) v.isLt
        rfl rfl p.1.isLt hβsK0 (harepB _ p.1.isLt) (by omega)).mp heq
      obtain ⟨-, hwin0, -⟩ := hwin
      have hg0 : (0 : ℕ) ∈ layerI b k p.1.val := by
        rw [hpβ, layerI, Finset.mem_Icc]
        simp only [hβs0]
        constructor
        · simp
        · have h1 : (b - 1) / k ≥ 0 := Nat.zero_le _
          simp only [zero_mul, Nat.zero_add] at *
          exact h1
      have h1 := hwin0 0 hg0
      rw [hpβ] at h1
      have hu1eq2 : (b / bPart b k) = u1 := rfl
      rw [hu1eq2] at h1
      have hwin1 : ((xv p : ℤ) + padz b (arep βs * u1 + 0)) % (M : ℤ) =
          ((v.val : ℤ) + padz b (astar * u1 + 0)) % (M : ℤ) := h1
      have hpadL : padz b (arep βs * u1 + 0) = 1 := by
        have hg0s : (0 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg0
        have h2 := hwin_star (arep βs) 0 (harepB _ hβsK0) hg0s
        have h3 : arep βs = 0 := by
          rw [harepdef]
          simp only []
          simp
        rw [h3] at h2
        simpa [h3] using h2
      have hpadR : padz b (astar * u1 + 0) = 0 := by
        have hg0s : (0 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg0
        have h2 := hwin_star astar 0 (by omega) hg0s
        have h3 : ¬ (astar = 0 ∧ (0 : ℕ) = 0) := by
          rw [hastardef]
          split_ifs <;> simp
        rw [if_neg h3] at h2
        exact h2
      rw [hpadL, hpadR] at hwin1
      have hg1mem : (1 : ℕ) ∈ layerI b k p.1.val := by
        rw [hpβ, layerI, Finset.mem_Icc]
        simp only [hβs0]
        constructor
        · simp
        · have h1 : (b - 1) / k ≥ 1 := Nat.div_pos (by omega) hk
          simp only [zero_mul, Nat.zero_add] at *
          exact h1
      have h2w := hwin0 1 hg1mem
      rw [hpβ] at h2w
      have hpadL1 : padz b (arep βs * u1 + 1) = 0 := by
        have hg1s : (1 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg1mem
        have h3 : arep βs = 0 := by
          rw [harepdef]
          simp only []
          simp
        have h4 := hwin_star (arep βs) 1 (harepB _ hβsK0) hg1s
        have h5 : ¬ (arep βs = 0 ∧ (1 : ℕ) = 0) := by simp
        rw [if_neg h5] at h4
        exact h4
      have hpadR1 : padz b (astar * u1 + 1) = 0 := by
        have hg1s : (1 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg1mem
        have h3 := hwin_star astar 1 (by omega) hg1s
        have h4 : ¬ (astar = 0 ∧ (1 : ℕ) = 0) := by simp
        rw [if_neg h4] at h3
        exact h3
      have hu1eq3 : (b / bPart b k) = u1 := rfl
      rw [hu1eq3] at h2w
      rw [hpadL1, hpadR1] at h2w
      simp only [add_zero] at h2w
      have hxvmod : ((xv p : ℤ)) % (M : ℤ) = (v.val : ℤ) := by
        have e2 : ((v.val : ℤ)) % (M : ℤ) = (v.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
        rw [h2w, e2]
      have hxv1mod : (((xv p : ℕ) : ℤ) + 1) % (M : ℤ) = (v.val : ℤ) := by
        rw [hwin1]
        simp only [add_zero]
        exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
      have hcontra : (1 : ℤ) % (M : ℤ) = 0 := by
        have hmodeq : ((xv p : ℤ) + 1) ≡ (xv p : ℤ) [ZMOD (M : ℤ)] := by
          show (((xv p : ℤ) + 1) % (M : ℤ)) = ((xv p : ℤ) % (M : ℤ))
          rw [hxv1mod, hxvmod]
        have hsub : ((xv p : ℤ) + 1) - (xv p : ℤ) ≡ (xv p : ℤ) - (xv p : ℤ) [ZMOD (M : ℤ)] :=
          Int.ModEq.sub hmodeq (Int.ModEq.refl _)
        have e : ((xv p : ℤ) + 1) - (xv p : ℤ) = 1 := by ring
        have e2 : (xv p : ℤ) - (xv p : ℤ) = 0 := by ring
        rw [e, e2] at hsub
        exact hsub
      have hM2 : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have h1lt : (1 : ℤ) % (M : ℤ) = 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hcontra] at h1lt
      omega
    · have hmodne : (res1 p) % (k / bPart b k) ≠ (resS v) % (k / bPart b k) := by
        have e1 : (res1 p) % (k / bPart b k) = p.1.val := hres1_mod p
        have e2 : (resS v) % (k / bPart b k) = βs := hresS_mod v
        rw [e1, e2]; exact hpβ
      exact (nc_beta_separate b M R k a0 (res1 p) (resS v) hb hM hR hk hbk hgcd hB ha0
        (hres1_lt p) (hresS_lt v) hmodne).1 (xv p) v.val (hxvlt p) v.isLt heq
  -- G = F1 ⊕ FS 单射
  set G : (Fin K0 × Fin M) ⊕ Fin M → Smain := fun q => Sum.elim F1 FS q with hGdef
  have hGinj : Function.Injective G := by
    intro q q' hqq
    have heq : G q = G q' := hqq
    cases q with
    | inl p =>
      cases q' with
      | inl p' =>
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl] at h
        have hp : F1 p = F1 p' := Subtype.ext h
        simp [hF1inj hp]
      | inr v =>
        exfalso
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
        exact hcross p v h
    | inr v =>
      cases q' with
      | inl p =>
        exfalso
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
        exact hcross p v h.symm
      | inr v' =>
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inr, hFSdef] at h
        have hp : FS v = FS v' := Subtype.ext h
        simp [hFSinj hp]
  -- acc 标签（cond 时）：cond = β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B)
  classical
  set cond : Prop := β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B) with hconddef
  have ha0_eq' : a0 = α0 * K0 + β0 := ha0_eq
  have haccres : a0 % K0 = β0 := by rw [ha0_eq', hres_mod α0 β0 hβ0]
  have hnotacc1 : cond → ∀ p : Fin K0 × Fin M, ¬ (res1 p = a0 ∧ xv p = R) := by
    intro hcond p hcontra
    obtain ⟨hreq, -⟩ := hcontra
    have hmodeq : (res1 p) % K0 = a0 % K0 := by rw [hreq]
    rw [hres1_mod p, haccres] at hmodeq
    by_cases hpβ : p.1.val = βs
    · -- 星层：res1 p = βs（arep βs = 0）。cond 两支均给 β0≠βs 不可能（hmodeq: βs=β0）
      -- 或 α0≥1∧β0=βs 给 a0 = α0*K0+βs > βs。
      have hres1p : res1 p = βs := by
        show arep p.1.val * K0 + p.1.val = βs
        rw [harepdef]
        simp only []
        rw [if_pos hpβ, hpβ]
        simp
      rw [hres1p, ha0_eq'] at hreq
      have hβ0s : β0 = βs := hmodeq.symm.trans hpβ
      rcases hcond with hne | ⟨hα0ge, -⟩
      · exact hne hβ0s
      · rw [hβ0s] at hreq
        have hpos1 : 0 < α0 * K0 := Nat.mul_pos hα0ge hK0pos
        omega
    · by_cases hp0 : p.1.val = β0
      · have hres1p : res1 p = α1 * K0 + β0 := by
          show arep p.1.val * K0 + p.1.val = α1 * K0 + β0
          rw [harepdef]
          simp only []
          rw [if_neg hpβ, if_pos hp0, hp0]
        rw [hres1p, ha0_eq'] at hreq
        have hαeq : α1 = α0 := by
          have h1 : α1 * K0 = α0 * K0 := by omega
          exact Nat.eq_of_mul_eq_mul_right hK0pos h1
        exact hα1ne hαeq
      · rw [hmodeq] at hp0
        exact hp0 rfl
  have hnotaccS : cond → ∀ v : Fin M, ¬ (resS v = a0 ∧ v.val = R) := by
    intro hcond v hcontra
    obtain ⟨hreq, -⟩ := hcontra
    have hmodeq : (resS v) % K0 = a0 % K0 := by rw [hreq]
    rw [hresS_mod v, haccres] at hmodeq
    have hane : astar ≠ α0 ∨ βs ≠ β0 := by
      by_cases hc : β0 = βs
      · left
        have hcond2 : (1 ≤ α0 ∧ 3 ≤ B) := by
          rcases hcond with hne | hge
          · exact absurd hc hne
          · exact hge
        rw [hastardef]
        by_cases hc2 : α0 = 1 ∧ 3 ≤ B
        · rw [if_pos hc2]
          intro he
          have hα0ge : 1 ≤ α0 := hcond2.1
          omega
        · rw [if_neg hc2]
          intro he
          apply hc2
          exact ⟨he.symm, hcond2.2⟩
      · right
        exact fun h => hc h.symm
    simp only [hresSdef] at hreq
    rw [ha0_eq'] at hreq
    have hαeq : astar = α0 := by
      have h1 : astar * K0 = α0 * K0 := by omega
      exact Nat.eq_of_mul_eq_mul_right hK0pos h1
    rcases hane with hne | hne2
    · exact hne hαeq
    · exact hne2 hmodeq
  -- G2 = G ⊕ acc（cond 时）单射与基数
  by_cases hcond : cond
  · set G2 : ((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit → Smain := fun q =>
      Sum.elim G (fun _ => ⟨qT b 0 M R k a0 (b ^ R * k + a0),
        ⟨(⟨a0, ha0⟩, ⟨R, hR⟩), rfl⟩⟩) q with hG2def
    have hG2inj : Function.Injective G2 := by
      intro q q' hqq
      cases q with
      | inr u =>
        cases q' with
        | inr u' => simp
        | inl q0 =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def, hΨ1def] at h
            exact nc_ne_acc_aux b M R k a0 a0 (res1 p) R (xv p) hb hk ha0 (hres1_lt p) hR (hxvlt p)
              ⟨rfl, rfl⟩ (hnotacc1 hcond p) h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef, hresSdef] at h
            exact nc_ne_acc_aux b M R k a0 a0 (astar * K0 + βs) R v.val hb hk ha0
              (hres_lt astar βs (by omega) hβsK0) hR v.isLt
              ⟨rfl, rfl⟩ (hnotaccS hcond v) h
      | inl q0 =>
        cases q' with
        | inl q0' =>
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl] at h
          have hGeq : G q0 = G q0' := Subtype.ext h
          simp [hGinj hGeq]
        | inr u =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def, hΨ1def] at h
            exact nc_ne_acc_aux' b M R k a0 (res1 p) a0 (xv p) R hb hk (hres1_lt p) ha0 (hxvlt p) hR
              (hnotacc1 hcond p) ⟨rfl, rfl⟩ h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef, hresSdef] at h
            exact nc_ne_acc_aux' b M R k a0 (astar * K0 + βs) a0 v.val R hb hk
              (hres_lt astar βs (by omega) hβsK0) ha0 v.isLt hR
              (hnotaccS hcond v) ⟨rfl, rfl⟩ h
    have hcard : Nat.card (((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit) ≤ Nat.card Smain :=
      Nat.card_le_card_of_injective G2 hG2inj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_punit] at hcard
    have hgoal : (if a0 = 0 then (0 : ℕ) else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) = 1 := by
      have hne0 : a0 ≠ 0 := by
        intro h0
        have hβ0K : β0 < K0 := hβ0
        have hα0eq : α0 = 0 := by
          have h1 : α0 * K0 + β0 = 0 := by rw [← ha0_eq']; exact h0
          have h2 : α0 * K0 = 0 := by omega
          rcases Nat.mul_eq_zero.mp h2 with h | h
          · exact h
          · omega
        have hβ0eq : β0 = 0 := by omega
        rcases hcond with hne | ⟨hα0ge, -⟩
        · rw [hβs0] at hne
          exact hne hβ0eq
        · omega
      have hnmid : ¬ (bPart b k = 2 ∧ 2 * a0 = k) := by
        rintro ⟨hB2eq, hmid⟩
        have hB2' : B = 2 := hB2eq
        have hk2 : k = 2 * K0 := by rw [hk_eq, hB2']
        have hβ0K : β0 < K0 := hβ0
        have h1 : 2 * (α0 * K0 + β0) = 2 * K0 := by omega
        have hα0lt : α0 < 2 := by
          have h2 : α0 * K0 + β0 < 2 * K0 := by omega
          have h4 : α0 * K0 < 2 * K0 := by omega
          have h5 : α0 * K0 < 2 * K0 := h4
          by_contra hc
          push_neg at hc
          have h6 : 2 * K0 ≤ α0 * K0 := Nat.mul_le_mul_right K0 hc
          omega
        have hβ0eq : β0 = 0 := by
          by_cases hα : α0 = 0
          · rw [hα] at h1
            simp at h1
            omega
          · have hα1 : α0 = 1 := by omega
            rw [hα1] at h1
            omega
        rcases hcond with hne | ⟨hα0ge, hBge⟩
        · exact hne (by rw [hβ0eq, hβs0])
        · omega
      rw [if_neg hne0, if_neg hnmid]
    rw [hgoal]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [e, Nat.card_eq_fintype_card]
    exact hcard
  · -- ¬cond：只数 G；目标指示 = 0
    have hcard : Nat.card ((Fin K0 × Fin M) ⊕ Fin M) ≤ Nat.card Smain :=
      Nat.card_le_card_of_injective G hGinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
    have hgoal : (if a0 = 0 then (0 : ℕ) else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) = 0 := by
      rw [hconddef] at hcond
      push Not at hcond
      obtain ⟨hβ0eq, hαB⟩ := hcond
      by_cases h0 : a0 = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have hmid : bPart b k = 2 ∧ 2 * a0 = k := by
          have hβ0s : β0 = βs := hβ0eq
          have hα0ge : 1 ≤ α0 := by
            have hβ0z : β0 = 0 := by rw [hβ0eq]; exact hβs0
            by_contra hc
            have hα0eq : α0 = 0 := by omega
            rw [ha0_eq', hα0eq, hβ0z] at h0
            simp at h0
          have hB2eq : bPart b k = 2 := by
            have hBge : ¬ (3 ≤ B) := by
              intro h3
              have h4 : B < 3 := hαB hα0ge
              omega
            omega
          refine ⟨hB2eq, ?_⟩
          have hα01 : α0 = 1 := by
            have h1 : α0 < bPart b k := hα0
            omega
          have hB2' : B = 2 := hB2eq
          have hβ0z : β0 = 0 := by rw [hβ0s]; exact hβs0
          have hk2 : k = 2 * K0 := by rw [hk_eq, hB2']
          rw [ha0_eq', hα01, hβ0z]
          omega
        rw [if_pos hmid]
    rw [hgoal]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [e, Nat.card_eq_fintype_card]
    omega





/-- L=1 双界（Aux 版，签名与 Base2 nc_main_count_L1 同）：下界由 `f2_main_L1_ge`，
上界由全范围分解（主像 + transient 像）与 `f2_main_L1_le`。 -/
lemma f2_main_count_L1 (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL1 : (Nat.digits b k).length = 1) :
    M * (k / bPart b k + 1) +
        (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) ≤
      Nat.card (Set.range (qT b 0 M R k a0)) ∧
      Nat.card (Set.range (qT b 0 M R k a0)) ≤
        M * (k / bPart b k + 1) + 1 +
          (Nat.card {t : ℕ | ∃ res : ℕ, res < k ∧ piZ b M k t = (res, true, 0)}) := by
  have hb0 : 0 < b := by omega
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  -- 全范围分解
  have hsub : Set.range (qT b 0 M R k a0) ⊆
      Set.range (fun i : Fin k => qT b 0 M R k a0 i.val) ∪
        Set.range (fun p : Fin k × Fin M => qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) := by
    rintro _ ⟨N, rfl⟩
    rcases nc_piZ_cases b M k N hk (by omega) with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
    · right
      refine ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, ?_⟩
      exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
        (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
    · left
      refine ⟨⟨res, hres⟩, ?_⟩
      have hpi2 : piZ b M k res = (res, true, 0) :=
        (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
      exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi2, hpi])
  have hfin_main : Finite (Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := Set.finite_range _
  haveI : Finite (Set.range (qT b 0 M R k a0)) :=
    ((Set.finite_range _).union (Set.finite_range _)).subset hsub
  have hcard_main_le := f2_main_L1_le b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0 hα0 hL1
  have hcard_main_ge := f2_main_L1_ge b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0 hα0 hL1
  -- transient 像基数 ≤ 目标集基数：t ↦ qT t 在 {t | ∃res<k, piZ t=(res,true,0)} 上满射
  set Tset : Set ℕ := {t : ℕ | ∃ res : ℕ, res < k ∧ piZ b M k t = (res, true, 0)} with hTsetdef
  set Strans : Set (Set (List (Fin b))) :=
    Set.range (fun i : Fin k => qT b 0 M R k a0 i.val) with hStransdef
  haveI : Finite Tset := by
    have hsub2 : Tset ⊆ Set.range (fun i : Fin k => (i.val : ℕ)) := by
      rintro t ⟨res, hres, hpi⟩
      have hpi2 : piZ b M k res = (res, true, 0) :=
        (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
      have ht : t = res := by
        have hlt : t < k := by
          have hh : piZ b M k t = (res, true, 0) := hpi
          unfold piZ at hh
          have h3 : decide (t < k) = true := by
            have := congrArg (fun p => p.2.1) hh
            simpa using this
          exact of_decide_eq_true h3
        have h1 : t % k = res := by
          unfold piZ at hpi
          have h23 := congrArg Prod.fst hpi
          simp only [Prod.fst] at h23
          exact h23
        rw [Nat.mod_eq_of_lt hlt] at h1
        exact h1
      exact ⟨⟨res, hres⟩, ht.symm⟩
    exact (Set.finite_range _).subset hsub2
  set Ψt : Tset → Strans := fun t =>
    if ht : (t.val : ℕ) < k then
      ⟨qT b 0 M R k a0 t.val, ⟨⟨t.val, ht⟩, rfl⟩⟩
    else Classical.choice (⟨⟨qT b 0 M R k a0 0, ⟨⟨0, hk⟩, rfl⟩⟩⟩ : Nonempty Strans) with hΨtdef
  have hΨt_surj : ∀ y : Strans, ∃ t, Ψt t = y := by
    rintro ⟨y, ⟨i, rfl⟩⟩
    have hpi : piZ b M k i.val = (i.val, true, 0) :=
      (bp_piZ_reachable b M k i.val 0 hb hk i.isLt (by omega)).2
    refine ⟨⟨i.val, ⟨i.val, i.isLt, hpi⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [hΨtdef]
    rw [dif_pos i.isLt]
  have htrans_card_le : Nat.card Strans ≤ Nat.card Tset :=
    Nat.card_le_card_of_surjective Ψt hΨt_surj
  have hcard_union_le : Nat.card (Set.range (qT b 0 M R k a0)) ≤
      Nat.card Strans + Nat.card (Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := by
    set Smain2 : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSmain2def
    haveI : Fintype Strans := Set.fintypeRange _
    haveI : Fintype Smain2 := Set.fintypeRange _
    haveI : Finite (Set.range (qT b 0 M R k a0)) :=
      ((Set.finite_range _).union (Set.finite_range _)).subset hsub
    set Ψu : Strans ⊕ Smain2 → Set.range (qT b 0 M R k a0) := fun q =>
      match q with
      | Sum.inl i =>
        ⟨i.val, by
          obtain ⟨j, hy⟩ := i.2
          exact ⟨j.val, hy⟩⟩
      | Sum.inr p =>
        ⟨p.val, by
          obtain ⟨y, hy⟩ := p.2
          exact ⟨b ^ y.2.val * k + y.1.val, hy⟩⟩ with hΨudef
    have hΨu_surj : ∀ y : Set.range (qT b 0 M R k a0), ∃ q, Ψu q = y := by
      rintro ⟨y, ⟨N, rfl⟩⟩
      rcases nc_piZ_cases b M k N hk (by omega) with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
      · refine ⟨Sum.inr ⟨qT b 0 M R k a0 (b ^ x * k + res), ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        simp only [hΨudef]
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
          (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
      · refine ⟨Sum.inl ⟨qT b 0 M R k a0 res, ⟨⟨res, hres⟩, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        simp only [hΨudef]
        have hpi2 : piZ b M k res = (res, true, 0) :=
          (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi2, hpi])
    have hle := Nat.card_le_card_of_surjective Ψu hΨu_surj
    rw [Nat.card_sum] at hle
    have h1 : Nat.card Strans ≤ Nat.card Strans := le_refl _
    have h2 : Nat.card Smain2 ≤ Nat.card Smain2 := le_refl _
    exact hle
  have hsub_main : Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) ⊆ Set.range (qT b 0 M R k a0) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨b ^ p.2.val * k + p.1.val, rfl⟩
  constructor
  · exact le_trans hcard_main_ge (Nat.card_mono (((Set.finite_range _).union (Set.finite_range _)).subset hsub) hsub_main)
  · calc Nat.card (Set.range (qT b 0 M R k a0))
        ≤ Nat.card Strans + Nat.card (Set.range (fun p : Fin k × Fin M =>
          qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := hcard_union_le
      _ ≤ Nat.card Tset + (M * (k / bPart b k + 1) + 1) := by omega
      _ = M * (k / bPart b k + 1) + 1 + Nat.card Tset := by ring


/-- 范围分解（L≥2）：全范围 `Set.range (qT b 0 M R k a0)` 是主像与失败像的不交并。
失败像 = `qT '' {res | res < k ∧ ncFailPf res}`。任意 N 的 piZ 或为主类（入主像）
或为主类经合并候选入主像（f2_merge_iff）、或 transient 且 `ncFailPf`（入失败像）。 -/
lemma f2_range_split (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    Set.range (qT b 0 M R k a0) =
      Set.range (fun p : Fin k × Fin M => qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) ∪
        qT b 0 M R k a0 '' {res | res < k ∧ ncFailPf b M R k a0 res} := by
  have hb0 : 0 < b := by omega
  haveI : Union (Set (Set (List (Fin b)))) := ⟨Set.union⟩
  ext y
  constructor
  · rintro ⟨N, rfl⟩
    rcases nc_piZ_cases b M k N hk (by omega) with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
    · left
      refine ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, ?_⟩
      exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
        (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
    · have hpi2 : piZ b M k res = (res, true, 0) :=
        (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
      have hq : qT b 0 M R k a0 N = qT b 0 M R k a0 res :=
        qT_eq_of_piZ_eq b M R k a0 N res hb hk ha0 (by rw [hpi, hpi2])
      by_cases hf : ncFailPf b M R k a0 res
      · right
        rw [hq]
        exact ⟨res, ⟨hres, hf⟩, rfl⟩
      · left
        have hres1 : 1 ≤ res := by
          by_contra hc
          have h0 : res = 0 := by omega
          exact hf (Or.inl h0)
        have hmerge := (f2_merge_iff b M R k a0 res hb hM hR hk hbk hgcd hB ha0
          ⟨hres1, hres⟩ hL).mpr hf
        rcases hmerge with ⟨x', hx', hq2⟩ | ⟨res2, x'', hres2, hx'', -, hq2⟩
        · refine ⟨⟨⟨res, hres⟩, ⟨x', hx'⟩⟩, ?_⟩
          rw [hq]; exact hq2.symm
        · refine ⟨⟨⟨res2, hres2⟩, ⟨x'', hx''⟩⟩, ?_⟩
          rw [hq]; exact hq2.symm
  · rintro (⟨p, rfl⟩ | ⟨res, ⟨hres, -⟩, rfl⟩)
    · exact ⟨b ^ p.2.val * k + p.1.val, rfl⟩
    · exact ⟨res, rfl⟩


/-- 不交性（L≥2）：主像与失败像不交。失败像元 `qT res`（ncFailPf）与任意主像元
`qT (b^x k + res2)` 不同（`f2_fail_set_iff` 的失败刻画给 τ 与主类全异）。 -/
lemma f2_main_fail_disjoint (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    Disjoint (Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)))
      (qT b 0 M R k a0 '' {res | res < k ∧ ncFailPf b M R k a0 res}) := by
  haveI : Union (Set (Set (List (Fin b)))) := ⟨Set.union⟩
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨⟨p, hp⟩, ⟨res, ⟨hres, hf⟩, hres'⟩⟩
  have hfail := (f2_fail_set_iff b M R k a0 res hb hM hR hk hbk hgcd hB ha0 hres hL).mpr hf
  have hpi : piZ b M k res = (res, true, 0) := by
    unfold piZ
    rw [Nat.mod_eq_of_lt hres, Nat.div_eq_of_lt hres, chi_zero]
    simp [hres]
  rw [← hres'] at hp
  exact hfail res hpi p.1.val p.2.val p.1.isLt p.2.isLt hp.symm

/-- 基数分解（L≥2）：`|全范围| = |主像| + |失败像|`。 -/
lemma f2_range_card (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    Nat.card (Set.range (qT b 0 M R k a0)) =
      Nat.card (Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) +
        Nat.card (qT b 0 M R k a0 '' {res | res < k ∧ ncFailPf b M R k a0 res}) := by
  haveI : Union (Set (Set (List (Fin b)))) := ⟨Set.union⟩
  have hfin1 : Finite (Set.range (fun p : Fin k × Fin M =>
      qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := Set.finite_range _
  have hfin2 : Finite (qT b 0 M R k a0 '' {res | res < k ∧ ncFailPf b M R k a0 res}) := by
    have hsub : {res | res < k ∧ ncFailPf b M R k a0 res} ⊆ Set.Iio k := by
      intro res hres; exact hres.1
    exact ((Set.finite_Iio k).image _).subset (Set.image_mono hsub)
  haveI : Finite (Set.range (qT b 0 M R k a0)) := by
    have h1 := f2_range_split b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL
    rw [h1]
    exact Set.Finite.union hfin1 hfin2
  rw [f2_range_split b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rw [← Set.ncard_union_eq (f2_main_fail_disjoint b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL)]

lemma f2_main_Lge (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    M * (k / bPart b k + 1) +
        (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
          then 1 else 0) ≤
      Nat.card (Set.range (fun p : Fin k × Fin M =>
        qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val))) := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hM0 : 0 < M := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  have hbk_le : b ≤ k := by
    by_cases hle : b ≤ k
    · exact hle
    · exfalso
      have hlen1 : (Nat.digits b k).length ≤ 1 :=
        (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simp; omega)
      omega
  have hβsK0 : βs < K0 := by
    have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  set arep : ℕ → ℕ := fun β => if β = βs then 0 else if β = β0 then α1 else 1 with harepdef
  have harepB : ∀ β, β < K0 → arep β < B := by
    intro β hβ
    rw [harepdef]; simp only
    split_ifs <;> omega
  set res1 : Fin K0 × Fin M → ℕ := fun p => arep p.1.val * K0 + p.1.val with hres1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    exact hres_lt _ _ (harepB _ p.1.isLt) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    exact hres_mod _ _ p.1.isLt
  classical
  set gβ : ℕ → ℕ := fun β => β * b / k with hgβdef
  have hgβ_mem : ∀ β : ℕ, β < K0 → gβ β ∈ layerI b k β := by
    intro β hβ
    rw [layerI, Finset.mem_Icc]
    constructor
    · exact le_refl _
    · apply Nat.div_le_div_right
      omega
  set xv : Fin K0 × Fin M → ℕ := fun p =>
    (p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) % M with hxvdef
  have hxvlt : ∀ p : Fin K0 × Fin M, xv p < M := fun p => Nat.mod_lt _ hM0
  set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
  have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
  have hresS_mod : ∀ v : Fin M, (resS v) % K0 = βs := fun v => hres_mod astar βs hβsK0
  set Smain : Set (Set (List (Fin b))) := Set.range (fun p : Fin k × Fin M =>
    qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) with hSdef
  set Ψv : (Fin K0 × Fin M) → ℕ := fun p => b ^ (xv p) * k + res1 p with hΨ1def
  set F1 : Fin K0 × Fin M → Smain := fun p =>
    ⟨qT b 0 M R k a0 (Ψv p), ⟨(⟨res1 p, hres1_lt p⟩, ⟨xv p, hxvlt p⟩), by rw [hΨ1def]⟩⟩ with hF1def
  set FS : Fin M → Smain := fun v =>
    ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v),
      ⟨(⟨resS v, hresS_lt v⟩, ⟨v.val, v.isLt⟩), rfl⟩⟩ with hFSdef
  -- padz 表（L≥2 版，同上界件）
  have hwin_hi : ∀ (β α' g : ℕ), βs < β → β < K0 → α' < B → g ∈ layerI b k β →
      padz b (α' * u1 + g) = 0 := by
    intro β α' g hgt hβ hα' hg
    have h := f2_padz_table b k β α' g hb hk hbk hgcd hB hbk_le hβ hα' hg
    rw [← hβs_eq] at h
    simp only [show ¬ (α' = 0 ∧ g = 0 ∧ β ≤ βs) by omega, ↓reduceIte] at h
    exact h
  have hwin_star : ∀ (α' g : ℕ), α' < B → g ∈ layerI b k βs →
      padz b (α' * u1 + g) = if (α' = 0 ∧ g = 0) then 1 else 0 := by
    intro α' g hα' hg
    have h := f2_padz_table b k βs α' g hb hk hbk hgcd hB hbk_le hβsK0 hα' hg
    rw [← hβs_eq] at h
    simp only [le_refl, and_true] at h
    exact h
  have hgβ_star : gβ βs = 0 := by
    rw [hgβdef]
    simp only
    apply Nat.div_eq_of_lt
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs * b ≤ βs * u1 * B := by
      have hBu1 : B * u1 = b := Nat.mul_div_cancel' hB
      have e : βs * b = (βs * u1) * B := by rw [← hBu1]; ring
      rw [e]
    have h3 : βs * b < k := by
      have h4 : βs * u1 * B < K0 * B := by
        apply Nat.mul_lt_mul_right hBpos |>.mpr
        omega
      have h5 : K0 * B = k := by rw [Nat.mul_comm]; exact hmul
      omega
    exact h3
  -- xv 首分量（同上界件证法，padz 表换 hwin_L1）
  have hxv_win : ∀ p : Fin K0 × Fin M,
      (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        (p.2.val : ℤ) := by
    intro p
    have htab := f2_padz_table b k p.1.val (arep p.1.val) (gβ p.1.val) hb hk hbk hgcd hB hbk_le
      p.1.isLt (harepB _ p.1.isLt) (hgβ_mem _ p.1.isLt)
    rw [← hβs_eq] at htab
    have hpad01 : padz b (arep p.1.val * u1 + gβ p.1.val) = 0 ∨
        padz b (arep p.1.val * u1 + gβ p.1.val) = 1 := by
      by_cases hc : arep p.1.val = 0 ∧ gβ p.1.val = 0 ∧ p.1.val ≤ βs
      · rw [htab, if_pos hc]; exact Or.inr rfl
      · rw [htab, if_neg hc]; exact Or.inl rfl
    have htcast : ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) =
        padz b (arep p.1.val * u1 + gβ p.1.val) := by
      rcases hpad01 with h | h <;> rw [h] <;> simp
    have h1 : (((xv p : ℕ) : ℤ)) % (M : ℤ) = ((p.2.val : ℤ) + 2 * (M : ℤ) -
        padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      simp only [hxvdef]
      rw [Int.natCast_mod]
      have h2 : (((p.2.val + 2 * M - (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat) : ℕ) : ℤ) =
          (p.2.val : ℤ) + 2 * (M : ℤ) - ((padz b (arep p.1.val * u1 + gβ p.1.val)).toNat : ℤ) := by
        have hle : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ p.2.val + 2 * M := by
          rw [← htcast]
          have h3 : (padz b (arep p.1.val * u1 + gβ p.1.val)).toNat ≤ 1 := by
            rcases hpad01 with h | h <;> rw [h] <;> simp
          omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [h2, htcast, Int.emod_emod]
    have h2 : ((xv p : ℤ)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [h1]
      have h3 : (2 * (M : ℤ)) % (M : ℤ) = 0 := by simp
      have h4 : ((p.2.val : ℤ) + 2 * (M : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) =
          ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val)) + 2 * (M : ℤ) := by ring
      rw [h4, Int.add_emod, h3]
      simp
    have h3 : (((xv p : ℕ) : ℤ) + padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) =
        ((p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
          padz b (arep p.1.val * u1 + gβ p.1.val)) % (M : ℤ) := by
      rw [Int.add_emod, h2, ← Int.add_emod]
    have h4 : (p.2.val : ℤ) % (M : ℤ) = (p.2.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast p.2.isLt)
    rw [h3]
    have h5 : (p.2.val : ℤ) - padz b (arep p.1.val * u1 + gβ p.1.val) +
        padz b (arep p.1.val * u1 + gβ p.1.val) = (p.2.val : ℤ) := by ring
    rw [h5, h4]
  -- F1 单射
  have hF1inj : Function.Injective F1 := by
    intro p p' hpp
    have heq : qT b 0 M R k a0 (Ψv p) = qT b 0 M R k a0 (Ψv p') := congrArg Subtype.val hpp
    by_contra hne
    have hβeq : p.1.val = p'.1.val := by
      by_contra hβne
      have hmodne : (res1 p) % (k / bPart b k) ≠ (res1 p') % (k / bPart b k) := by
        have e1 : (res1 p) % (k / bPart b k) = p.1.val := hres1_mod p
        have e2 : (res1 p') % (k / bPart b k) = p'.1.val := hres1_mod p'
        rw [e1, e2]; exact hβne
      exact (nc_beta_separate b M R k a0 (res1 p) (res1 p') hb hM hR hk hbk hgcd hB ha0
        (hres1_lt p) (hres1_lt p') hmodne).1 (xv p) (xv p') (hxvlt p) (hxvlt p') heq
    have hveq : p.2.val = p'.2.val := by
      by_contra hvne
      have hwin := (nc_window_eq_iff_qT_eq_main b M R k a0 (res1 p) (res1 p') (xv p) (xv p')
        (arep p.1.val) (arep p'.1.val) p.1.val p'.1.val
        hb hM hR hk hbk hgcd hB ha0 (hres1_lt p) (hres1_lt p') (hxvlt p) (hxvlt p')
        rfl rfl p.1.isLt p'.1.isLt (harepB _ p.1.isLt) (harepB _ p'.1.isLt)).mp heq
      obtain ⟨-, hwin0, -⟩ := hwin
      have hg0 : gβ p.1.val ∈ layerI b k p.1.val := hgβ_mem _ p.1.isLt
      have h1 := hwin0 (gβ p.1.val) hg0
      have e1 := hxv_win p
      have e2 := hxv_win p'
      have hu1eq : (b / bPart b k) = u1 := rfl
      rw [hu1eq] at h1
      rw [← hβeq] at e2
      rw [h1] at e1
      rw [← hβeq] at e1
      rw [e1] at e2
      have h4 : (p.2.val : ℤ) = (p'.2.val : ℤ) := e2
      exact hvne (by exact_mod_cast h4)
    exact hne (Prod.ext (Fin.ext hβeq) (Fin.ext hveq))
  -- FS 单射
  have hFSinj : Function.Injective FS := by
    intro v v' hvv
    have heq : qT b 0 M R k a0 (b ^ v.val * k + resS v) =
        qT b 0 M R k a0 (b ^ v'.val * k + resS v') := congrArg Subtype.val hvv
    by_contra hne
    have hvne : v.val ≠ v'.val := fun he => hne (Fin.ext he)
    exact nc_ne_sameres_aux b M R k a0 (resS v') v.val v'.val hb hM hR hk ha0
      (hresS_lt v') v.isLt v'.isLt hvne heq
  -- F1 × FS 跨层分离
  have hcross : ∀ (p : Fin K0 × Fin M) (v : Fin M),
      qT b 0 M R k a0 (Ψv p) ≠ qT b 0 M R k a0 (b ^ v.val * k + resS v) := by
    intro p v heq
    by_cases hpβ : p.1.val = βs
    · have hwin := (nc_window_eq_iff_qT_eq_main b M R k a0 (res1 p) (resS v) (xv p) v.val
        (arep p.1.val) astar p.1.val βs
        hb hM hR hk hbk hgcd hB ha0 (hres1_lt p) (hresS_lt v) (hxvlt p) v.isLt
        rfl rfl p.1.isLt hβsK0 (harepB _ p.1.isLt) (by omega)).mp heq
      obtain ⟨-, hwin0, -⟩ := hwin
      have hg0 : (0 : ℕ) ∈ layerI b k p.1.val := by
        rw [hpβ, layerI, Finset.mem_Icc]
        constructor
        · have h0 : βs * b / k = 0 := hgβ_star
          rw [h0]
        · exact Nat.zero_le _
      have h1 := hwin0 0 hg0
      rw [hpβ] at h1
      have hu1eq2 : (b / bPart b k) = u1 := rfl
      rw [hu1eq2] at h1
      have hwin1 : ((xv p : ℤ) + padz b (arep βs * u1 + 0)) % (M : ℤ) =
          ((v.val : ℤ) + padz b (astar * u1 + 0)) % (M : ℤ) := h1
      have hpadL : padz b (arep βs * u1 + 0) = 1 := by
        have hg0s : (0 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg0
        have h2 := hwin_star (arep βs) 0 (harepB _ hβsK0) hg0s
        have h3 : arep βs = 0 := by
          rw [harepdef]
          simp only []
          simp
        rw [h3] at h2
        simpa [h3] using h2
      have hpadR : padz b (astar * u1 + 0) = 0 := by
        have hg0s : (0 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg0
        have h2 := hwin_star astar 0 (by omega) hg0s
        have h3 : ¬ (astar = 0 ∧ (0 : ℕ) = 0) := by
          rw [hastardef]
          split_ifs <;> simp
        rw [if_neg h3] at h2
        exact h2
      rw [hpadL, hpadR] at hwin1
      have hg1mem : (1 : ℕ) ∈ layerI b k p.1.val := by
        rw [hpβ, layerI, Finset.mem_Icc]
        have hhi : (βs * b + b - 1) / k = 1 := by
          have h := layer_star_eq_one b k hb hk hbk hgcd hB hbk_le
          rwa [← hβs_eq] at h
        constructor
        · have h0 : βs * b / k = 0 := hgβ_star
          rw [h0]
          exact Nat.zero_le 1
        · rw [hhi]
      have h2w := hwin0 1 hg1mem
      rw [hpβ] at h2w
      have hpadL1 : padz b (arep βs * u1 + 1) = 0 := by
        have hg1s : (1 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg1mem
        have h3 : arep βs = 0 := by
          rw [harepdef]
          simp only []
          simp
        have h4 := hwin_star (arep βs) 1 (harepB _ hβsK0) hg1s
        have h5 : ¬ (arep βs = 0 ∧ (1 : ℕ) = 0) := by simp
        rw [if_neg h5] at h4
        exact h4
      have hpadR1 : padz b (astar * u1 + 1) = 0 := by
        have hg1s : (1 : ℕ) ∈ layerI b k βs := by rw [← hpβ]; exact hg1mem
        have h3 := hwin_star astar 1 (by omega) hg1s
        have h4 : ¬ (astar = 0 ∧ (1 : ℕ) = 0) := by simp
        rw [if_neg h4] at h3
        exact h3
      have hu1eq3 : (b / bPart b k) = u1 := rfl
      rw [hu1eq3] at h2w
      rw [hpadL1, hpadR1] at h2w
      simp only [add_zero] at h2w
      have hxvmod : ((xv p : ℤ)) % (M : ℤ) = (v.val : ℤ) := by
        have e2 : ((v.val : ℤ)) % (M : ℤ) = (v.val : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
        rw [h2w, e2]
      have hxv1mod : (((xv p : ℕ) : ℤ) + 1) % (M : ℤ) = (v.val : ℤ) := by
        rw [hwin1]
        simp only [add_zero]
        exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
      have hcontra : (1 : ℤ) % (M : ℤ) = 0 := by
        have hmodeq : ((xv p : ℤ) + 1) ≡ (xv p : ℤ) [ZMOD (M : ℤ)] := by
          show (((xv p : ℤ) + 1) % (M : ℤ)) = ((xv p : ℤ) % (M : ℤ))
          rw [hxv1mod, hxvmod]
        have hsub : ((xv p : ℤ) + 1) - (xv p : ℤ) ≡ (xv p : ℤ) - (xv p : ℤ) [ZMOD (M : ℤ)] :=
          Int.ModEq.sub hmodeq (Int.ModEq.refl _)
        have e : ((xv p : ℤ) + 1) - (xv p : ℤ) = 1 := by ring
        have e2 : (xv p : ℤ) - (xv p : ℤ) = 0 := by ring
        rw [e, e2] at hsub
        exact hsub
      have hM2 : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have h1lt : (1 : ℤ) % (M : ℤ) = 1 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hcontra] at h1lt
      omega
    · have hmodne : (res1 p) % (k / bPart b k) ≠ (resS v) % (k / bPart b k) := by
        have e1 : (res1 p) % (k / bPart b k) = p.1.val := hres1_mod p
        have e2 : (resS v) % (k / bPart b k) = βs := hresS_mod v
        rw [e1, e2]; exact hpβ
      exact (nc_beta_separate b M R k a0 (res1 p) (resS v) hb hM hR hk hbk hgcd hB ha0
        (hres1_lt p) (hresS_lt v) hmodne).1 (xv p) v.val (hxvlt p) v.isLt heq
  -- G = F1 ⊕ FS 单射
  set G : (Fin K0 × Fin M) ⊕ Fin M → Smain := fun q => Sum.elim F1 FS q with hGdef
  have hGinj : Function.Injective G := by
    intro q q' hqq
    have heq : G q = G q' := hqq
    cases q with
    | inl p =>
      cases q' with
      | inl p' =>
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl] at h
        have hp : F1 p = F1 p' := Subtype.ext h
        simp [hF1inj hp]
      | inr v =>
        exfalso
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
        exact hcross p v h
    | inr v =>
      cases q' with
      | inl p =>
        exfalso
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
        exact hcross p v h.symm
      | inr v' =>
        have h := congrArg Subtype.val heq
        simp only [hGdef, Sum.elim_inr, hFSdef] at h
        have hp : FS v = FS v' := Subtype.ext h
        simp [hFSinj hp]
  -- acc 标签（cond 时）：cond = β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B)
  classical
  set cond : Prop := β0 ≠ βs ∨ (1 ≤ α0 ∧ 3 ≤ B) with hconddef
  have ha0_eq' : a0 = α0 * K0 + β0 := ha0_eq
  have haccres : a0 % K0 = β0 := by rw [ha0_eq', hres_mod α0 β0 hβ0]
  have hnotacc1 : cond → ∀ p : Fin K0 × Fin M, ¬ (res1 p = a0 ∧ xv p = R) := by
    intro hcond p hcontra
    obtain ⟨hreq, -⟩ := hcontra
    have hmodeq : (res1 p) % K0 = a0 % K0 := by rw [hreq]
    rw [hres1_mod p, haccres] at hmodeq
    by_cases hpβ : p.1.val = βs
    · -- 星层：res1 p = βs（arep βs = 0）。cond 两支均给 β0≠βs 不可能（hmodeq: βs=β0）
      -- 或 α0≥1∧β0=βs 给 a0 = α0*K0+βs > βs。
      have hres1p : res1 p = βs := by
        show arep p.1.val * K0 + p.1.val = βs
        rw [harepdef]
        simp only []
        rw [if_pos hpβ, hpβ]
        simp
      rw [hres1p, ha0_eq'] at hreq
      have hβ0s : β0 = βs := hmodeq.symm.trans hpβ
      rcases hcond with hne | ⟨hα0ge, -⟩
      · exact hne hβ0s
      · rw [hβ0s] at hreq
        have hpos1 : 0 < α0 * K0 := Nat.mul_pos hα0ge hK0pos
        omega
    · by_cases hp0 : p.1.val = β0
      · have hres1p : res1 p = α1 * K0 + β0 := by
          show arep p.1.val * K0 + p.1.val = α1 * K0 + β0
          rw [harepdef]
          simp only []
          rw [if_neg hpβ, if_pos hp0, hp0]
        rw [hres1p, ha0_eq'] at hreq
        have hαeq : α1 = α0 := by
          have h1 : α1 * K0 = α0 * K0 := by omega
          exact Nat.eq_of_mul_eq_mul_right hK0pos h1
        exact hα1ne hαeq
      · rw [hmodeq] at hp0
        exact hp0 rfl
  have hnotaccS : cond → ∀ v : Fin M, ¬ (resS v = a0 ∧ v.val = R) := by
    intro hcond v hcontra
    obtain ⟨hreq, -⟩ := hcontra
    have hmodeq : (resS v) % K0 = a0 % K0 := by rw [hreq]
    rw [hresS_mod v, haccres] at hmodeq
    have hane : astar ≠ α0 ∨ βs ≠ β0 := by
      by_cases hc : β0 = βs
      · left
        have hcond2 : (1 ≤ α0 ∧ 3 ≤ B) := by
          rcases hcond with hne | hge
          · exact absurd hc hne
          · exact hge
        rw [hastardef]
        by_cases hc2 : α0 = 1 ∧ 3 ≤ B
        · rw [if_pos hc2]
          intro he
          have hα0ge : 1 ≤ α0 := hcond2.1
          omega
        · rw [if_neg hc2]
          intro he
          apply hc2
          exact ⟨he.symm, hcond2.2⟩
      · right
        exact fun h => hc h.symm
    simp only [hresSdef] at hreq
    rw [ha0_eq'] at hreq
    have hαeq : astar = α0 := by
      have h1 : astar * K0 = α0 * K0 := by omega
      exact Nat.eq_of_mul_eq_mul_right hK0pos h1
    rcases hane with hne | hne2
    · exact hne hαeq
    · exact hne2 hmodeq
  -- G2 = G ⊕ acc（cond 时）单射与基数
  by_cases hcond : cond
  · set G2 : ((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit → Smain := fun q =>
      Sum.elim G (fun _ => ⟨qT b 0 M R k a0 (b ^ R * k + a0),
        ⟨(⟨a0, ha0⟩, ⟨R, hR⟩), rfl⟩⟩) q with hG2def
    have hG2inj : Function.Injective G2 := by
      intro q q' hqq
      cases q with
      | inr u =>
        cases q' with
        | inr u' => simp
        | inl q0 =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def, hΨ1def] at h
            exact nc_ne_acc_aux b M R k a0 a0 (res1 p) R (xv p) hb hk ha0 (hres1_lt p) hR (hxvlt p)
              ⟨rfl, rfl⟩ (hnotacc1 hcond p) h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef, hresSdef] at h
            exact nc_ne_acc_aux b M R k a0 a0 (astar * K0 + βs) R v.val hb hk ha0
              (hres_lt astar βs (by omega) hβsK0) hR v.isLt
              ⟨rfl, rfl⟩ (hnotaccS hcond v) h
      | inl q0 =>
        cases q' with
        | inl q0' =>
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl] at h
          have hGeq : G q0 = G q0' := Subtype.ext h
          simp [hGinj hGeq]
        | inr u =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def, hΨ1def] at h
            exact nc_ne_acc_aux' b M R k a0 (res1 p) a0 (xv p) R hb hk (hres1_lt p) ha0 (hxvlt p) hR
              (hnotacc1 hcond p) ⟨rfl, rfl⟩ h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef, hresSdef] at h
            exact nc_ne_acc_aux' b M R k a0 (astar * K0 + βs) a0 v.val R hb hk
              (hres_lt astar βs (by omega) hβsK0) ha0 v.isLt hR
              (hnotaccS hcond v) ⟨rfl, rfl⟩ h
    have hcard : Nat.card (((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit) ≤ Nat.card Smain :=
      Nat.card_le_card_of_injective G2 hG2inj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_punit] at hcard
    have hgoal : (if β0 ≠ βs then (1 : ℕ) else 0) +
        (if β0 = βs ∧ 1 ≤ α0 ∧ 3 ≤ B then 1 else 0) = 1 := by
      have h1 : β0 ≠ βs ∨ (β0 = βs ∧ 1 ≤ α0 ∧ 3 ≤ B) := by
        by_cases hc : β0 = βs
        · right
          have hcond2 : (1 ≤ α0 ∧ 3 ≤ B) := by
            rcases hcond with hne | hge
            · exact absurd hc hne
            · exact hge
          exact ⟨hc, hcond2.1, hcond2.2⟩
        · left
          exact hc
      rcases h1 with hne | ⟨heq, hα0ge, hBge⟩
      · rw [if_pos hne, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos ⟨heq, hα0ge, hBge⟩]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [Nat.card_eq_fintype_card]
    omega
  · -- ¬cond：只数 G；目标指示 = 0
    have hcard : Nat.card ((Fin K0 × Fin M) ⊕ Fin M) ≤ Nat.card Smain :=
      Nat.card_le_card_of_injective G hGinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
    have hgoal : (if β0 ≠ βs then (1 : ℕ) else 0) +
        (if β0 = βs ∧ 1 ≤ α0 ∧ 3 ≤ B then 1 else 0) = 0 := by
      rw [hconddef] at hcond
      push Not at hcond
      obtain ⟨hβ0eq, hαB⟩ := hcond
      have h2 : ¬ (1 ≤ α0 ∧ 3 ≤ B) := by
        intro hc
        have h4 : B < 3 := hαB hc.1
        omega
      rw [if_neg (by omega : ¬ β0 ≠ βs),
        if_neg (by rintro ⟨-, hα0ge, hBge⟩; exact h2 ⟨hα0ge, hBge⟩)]
    have e : M * (K0 + 1) = K0 * M + M := by ring
    rw [Nat.card_eq_fintype_card]
    omega







end EJC28P12
