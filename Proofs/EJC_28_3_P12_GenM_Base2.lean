import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_GenM_G2Aux2
import Proofs.EJC_28_3_P12_GenM_Base1
import Proofs.EJC_28_3_P12_GenM_G4Aux
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M6b
import Proofs.EJC_28_3_P12_Long_M7a
import Proofs.EJC_28_3_P12_Long_M2
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod

/-!
# r30 GenM 底块 §3.2–3.3（j = 0）：失败 transient 与底块计数

主会话 12-11 接手重写（G2 监工工具次数耗尽）。只有 `bp_base_sc` 被 `_Main` 引用，
其余引理是本文件内部件：
- `b2_long` / `b2_short`：有档 `res` 的长层与短层成员性（proof.md §3.2）；
- `b2_merge`：未失败的 transient 与某个同 `res` 主类合并（命题 3.2 的 ⇐）；
- `b2_fail_zero_main`（命题 3.4）、`b2_fail_pp_main`（命题 3.5）、
  `b2_fail_blocked_main`（命题 3.2 的 ⇒）：失败 transient 与同 `res` 主类可分；
- `b2_other_res`：与异 `res` 的任何前缀值可分（命题 3.6，用 `Coprime k b`）；
- `b2_fail_singleton`：失败 transient 的左商类单点；
- `bp_base_sc`：代表元集合 = 失败 transient ∪ 主类代表，`qT` 在其上单射，
  计数由 `G4_fail_card` 给出（§3.3.1）。
-/

namespace EJC28P12

/-- 失败 transient 判据，与 `G4_fail_card` 的过滤谓词逐字相同。 -/
abbrev failP (b M R k a0 res : ℕ) : Prop :=
  res = 0 ∨ isProperPrefix b k res = true ∨
    ∃ t0 ℓ : ℕ, (res + 1) * b ^ t0 ≤ k ∧ k ≤ res * b ^ (t0 + 1) ∧
      ℓ < t0 ∧ a0 / b ^ ℓ = res ∧
      (((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0)

/-- `(x + t0) % M = 0` 时，ℤ 括号 `(ℓ - t0) % M = R` 与 ℕ 形 `(ℓ + x) % M = R` 等价。 -/
lemma b2_shift_iff {M R x t0 ℓ : ℕ} (hM : 0 < M) (hxt : (x + t0) % M = 0) :
    (((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ↔ (ℓ + x) % M = R := by
  have _ := hM
  obtain ⟨c, hc⟩ : M ∣ x + t0 := Nat.dvd_of_mod_eq_zero hxt
  have h1 : ((ℓ + x : ℕ) : ℤ) = ((ℓ : ℤ) - (t0 : ℤ)) + (M : ℤ) * (c : ℤ) := by
    have h0 : ((x + t0 : ℕ) : ℤ) = ((M * c : ℕ) : ℤ) := by rw [hc]
    push_cast at h0 ⊢
    linarith
  have h2 : (((ℓ + x) % M : ℕ) : ℤ) = ((ℓ : ℤ) - (t0 : ℤ)) % (M : ℤ) := by
    rw [Int.natCast_mod, h1, Int.add_mul_emod_self_left]
  rw [← h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `N * b^ℓ + e` 模 `k` 只依赖 `N % k`。 -/
lemma b2_mod_shift (b N k ℓ e : ℕ) :
    (N * b ^ ℓ + e) % k = ((N % k) * b ^ ℓ + e) % k := by
  have h : N * b ^ ℓ + e = (N % k) * b ^ ℓ + e + k * ((N / k) * b ^ ℓ) := by
    conv_lhs => rw [← Nat.div_add_mod N k]
    ring
  rw [h, Nat.add_mul_mod_self_left]

/-- `res * B + e = a0`、`e < B` 时 `a0 / B = res`。 -/
lemma b2_div_eq (a0 res B e : ℕ) (hB : 0 < B) (hV : res * B + e = a0) (he : e < B) :
    a0 / B = res := by
  rw [← hV, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt he, Nat.zero_add]

/-- 长层（有档 `t0 < ℓ`）：`(x + t0) % M = 0` 时 transient 与主类 `(res, x)` 成员性相同。 -/
lemma b2_long (b M R k a0 res t0 x ℓ e : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hk : 0 < k)
    (ha0 : a0 < k) (hres : res < k)
    (ht1 : (res + 1) * b ^ t0 ≤ k) (ht2 : k ≤ res * b ^ (t0 + 1))
    (hxt : (x + t0) % M = 0) (hx : x < M) (hℓ : t0 < ℓ) (he : e < b ^ ℓ) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + e) := by
  have hb0 : 0 < b := by omega
  rw [mem_transient_iff, mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he]
  by_cases hmod : (res * b ^ ℓ + e) % k = a0
  · have hV := Nat.div_add_mod (res * b ^ ℓ + e) k
    rw [hmod] at hV
    have hlo : res * b ^ ℓ ≤ k * ((res * b ^ ℓ + e) / k) + a0 := by omega
    have hhi : k * ((res * b ^ ℓ + e) / k) + a0 < (res + 1) * b ^ ℓ := by
      have h3 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      omega
    have hlen := len_eq_tier b k a0 res t0 ℓ ((res * b ^ ℓ + e) / k) hb hk ha0 ht1 ht2 hℓ hlo hhi
    rw [hlen, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx, show ℓ - (ℓ - t0) = t0 by omega]
    have hc : chi b 0 M ((res * b ^ ℓ + e) / k) < M := chi_lt b 0 M hM _
    obtain ⟨c, hc'⟩ : M ∣ x + t0 := Nat.dvd_of_mod_eq_zero hxt
    have key : (x + chi b 0 M ((res * b ^ ℓ + e) / k) + t0) % M =
        chi b 0 M ((res * b ^ ℓ + e) / k) := by
      rw [show x + chi b 0 M ((res * b ^ ℓ + e) / k) + t0 =
          chi b 0 M ((res * b ^ ℓ + e) / k) + M * c by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [key]
  · exact ⟨fun h => absurd h.1 hmod, fun h => absurd h.1 hmod⟩

/-- 短层（`(res + 1) * b^ℓ ≤ k`）：终值 `< k`、商为 `0`。 -/
lemma b2_short (b M R k a0 res x ℓ e : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hres : res < k)
    (hsh : (res + 1) * b ^ ℓ ≤ k) (he : e < b ^ ℓ) (hx : x < M) :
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
  · rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he, hdiv, hmod,
      chi_zero, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx, Nat.digits_zero, List.length_nil,
      Nat.sub_zero, Nat.add_zero, Nat.add_comm x ℓ]

/-- 命题 3.2 的 ⇐：未失败的 `res` 与某个同 `res` 主类合并。 -/
lemma b2_merge (b M R k a0 res : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) (hres : res < k)
    (hnf : ¬ failP b M R k a0 res) :
    ∃ x, x < M ∧ qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res) := by
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  have h0 : res ≠ 0 := fun h => hnf (Or.inl h)
  have hpp : ¬ isProperPrefix b k res = true := fun h => hnf (Or.inr (Or.inl h))
  have hblk := fun h => hnf (Or.inr (Or.inr h))
  have hres1 : 1 ≤ res := by omega
  obtain ⟨t0, ht1', ht2'⟩ := (bp_exists_tier_iff b k 0 res hb hk hkb hres1 (by simpa using hres)).mpr
    (by simpa using hpp)
  have ht1 : (res + 1) * b ^ t0 ≤ k := by simpa using ht1'
  have ht2 : k ≤ res * b ^ (t0 + 1) := by simpa using ht2'
  obtain ⟨c, hc⟩ := exists_add_mod_eq M t0 0 hM0
  have hx : c % M < M := Nat.mod_lt _ hM0
  have hxt : (c % M + t0) % M = 0 := by
    rw [Nat.add_comm, Nat.add_mod_mod, hc]
  refine ⟨c % M, hx, ?_⟩
  rw [qT_eq_iff b 0 M R k a0 _ _ hb]
  intro ℓ e he
  rcases Nat.lt_or_ge t0 ℓ with hlong | hshort
  · exact b2_long b M R k a0 res t0 (c % M) ℓ e hb hM0 hk ha0 hres ht1 ht2 hxt hx hlong he
  · have hsh : (res + 1) * b ^ ℓ ≤ k :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hshort)) ht1
    obtain ⟨hT, hMn⟩ := b2_short b M R k a0 res (c % M) ℓ e hb hk hres hsh he hx
    rw [hT, hMn]
    have hxt' : (t0 + c % M) % M = 0 := by rw [Nat.add_comm]; exact hxt
    -- 关键：V = a0 时 (R = 0 ↔ (ℓ + x) % M = R)
    have hkey : res * b ^ ℓ + e = a0 → (R = 0 ↔ (ℓ + c % M) % M = R) := by
      intro hV
      rcases eq_or_lt_of_le hshort with heq | hlt
      · subst heq
        rw [hxt']
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · have hdivℓ : a0 / b ^ ℓ = res := b2_div_eq a0 res (b ^ ℓ) e (pow_pos hb0 ℓ) hV he
        by_contra hne
        apply hblk
        refine ⟨t0, ℓ, ht1, ht2, hlt, hdivℓ, ?_⟩
        intro hpe
        apply hne
        have hsh' := b2_shift_iff (R := R) (ℓ := ℓ) hM0 hxt
        constructor
        · intro hR0
          have hQ : ((R : ℤ) = 0) := by exact_mod_cast hR0
          rw [← hpe] at hQ
          exact hsh'.mp hQ
        · intro h2
          have hP := hsh'.mpr h2
          rw [hpe] at hP
          exact_mod_cast hP
    constructor
    · rintro ⟨hV, hR0⟩
      exact ⟨hV, (hkey hV).mp hR0⟩
    · rintro ⟨hV, h2⟩
      exact ⟨hV, (hkey hV).mpr h2⟩

/-- 命题 3.4：`res = 0` 的 transient 与任何主类 `(0, x)` 可分（零填充后缀）。 -/
lemma b2_fail_zero_main (b M R k a0 x : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (ha0 : a0 < k) (hx : x < M) :
    qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ x * k + 0) := by
  intro hq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hb0 : 0 < b := by omega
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

/-- 命题 3.5：真前缀 transient 与任何同 `res` 主类可分（长层两带）。 -/
lemma b2_fail_pp_main (b M R k a0 res x : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (ha0 : a0 < k) (hres : res < k) (hpp : isProperPrefix b k res = true)
    (hx : x < M) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x * k + res) := by
  intro hq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hb0 : 0 < b := by omega
  unfold isProperPrefix at hpp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
  obtain ⟨⟨hres1, -⟩, hk2⟩ := hpp
  have hspec := eKLow_spec b k res hb hres1 hres
  have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have ht0pos : 1 ≤ eKLow b k res := by
    by_contra h0
    have h00 : eKLow b k res = 0 := by omega
    rw [h00] at hspec hk2
    simp only [pow_zero, Nat.mul_one] at hspec hk2
    omega
  obtain ⟨ℓ, hℓt, -, -, hA, hB⟩ :=
    pp_band_exists b M k a0 res (eKLow b k res) hb hM hk ha0 hres hres1 hspec.1 hk2
  by_cases hxt : (x + eKLow b k res) % M = 0
  · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hB R hR
    have h := hall ℓ e he
    rw [mem_transient_iff, mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he,
      hdiv, hlen, hchix, hchi] at h
    have h2 := (h.mp ⟨hmod, rfl⟩).2
    rw [show ℓ - (ℓ - eKLow b k res + 1) = eKLow b k res - 1 by omega] at h2
    obtain ⟨c, hc⟩ : M ∣ x + eKLow b k res := Nat.dvd_of_mod_eq_zero hxt
    have hS : (x + R + eKLow b k res) % M = R := by
      rw [show x + R + eKLow b k res = R + M * c by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hR]
    apply mod_pred_ne hM hR hS (by omega)
    rw [show x + R + eKLow b k res - 1 = x + R + (eKLow b k res - 1) by omega]
    exact h2
  · obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hA R hR
    have h := hall ℓ e he
    rw [mem_transient_iff, mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he,
      hdiv, hlen, hchix, hchi] at h
    have h2 := (h.mp ⟨hmod, rfl⟩).2
    rw [show ℓ - (ℓ - eKLow b k res) = eKLow b k res by omega] at h2
    exact hxt (mod_eq_zero_of_add_eq hR h2)

/-- 命题 3.2 的 ⇒：被阻挡的有档 `res` 与任何同 `res` 主类可分。 -/
lemma b2_fail_blocked_main (b M R k a0 res x t0 ℓ0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (ha0 : a0 < k) (hres : res < k)
    (ht1 : (res + 1) * b ^ t0 ≤ k) (ht2 : k ≤ res * b ^ (t0 + 1))
    (hℓ0 : ℓ0 < t0) (hdiv0 : a0 / b ^ ℓ0 = res)
    (hbr : (((ℓ0 : ℤ) - (t0 : ℤ)) % (M : ℤ) = (R : ℤ)) ≠ ((R : ℤ) = 0)) (hx : x < M) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x * k + res) := by
  intro hq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  obtain ⟨ℓ, hℓt, -, -, hhit⟩ :=
    tier_block_exists b M R k a0 res t0 hb hM hR hk ha0 hres ht1 ht2
  obtain ⟨e, u, he, hmod, hdiv, hchi, hlen⟩ := hhit R hR
  have h := hall ℓ e he
  rw [mem_transient_iff, mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he,
    hdiv, hlen, hchix, hchi] at h
  have h2 := (h.mp ⟨hmod, rfl⟩).2
  rw [show ℓ - (ℓ - t0) = t0 by omega] at h2
  have hxt : (x + t0) % M = 0 := mod_eq_zero_of_add_eq hR h2
  have hle : res * b ^ ℓ0 ≤ a0 := by
    rw [← hdiv0]; exact Nat.div_mul_le_self a0 (b ^ ℓ0)
  have hlt : a0 < (res + 1) * b ^ ℓ0 := by
    have h3 : a0 / b ^ ℓ0 < res + 1 := by omega
    exact (Nat.div_lt_iff_lt_mul (pow_pos hb0 ℓ0)).mp h3
  have he0 : a0 - res * b ^ ℓ0 < b ^ ℓ0 := by
    have h3 : (res + 1) * b ^ ℓ0 = res * b ^ ℓ0 + b ^ ℓ0 := by ring
    omega
  have hsh : (res + 1) * b ^ ℓ0 ≤ k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb0 hℓ0.le)) ht1
  obtain ⟨hT, hMn⟩ := b2_short b M R k a0 res x ℓ0 (a0 - res * b ^ ℓ0) hb hk hres hsh he0 hx
  have hV : res * b ^ ℓ0 + (a0 - res * b ^ ℓ0) = a0 := by omega
  have h3 := hall ℓ0 _ he0
  rw [hT, hMn] at h3
  apply hbr
  apply propext
  rw [b2_shift_iff hM0 hxt]
  constructor
  · intro h4
    have h5 := (h3.mpr ⟨hV, h4⟩).2
    exact_mod_cast h5
  · intro h4
    have h5 : R = 0 := by exact_mod_cast h4
    exact (h3.mp ⟨hV, h5⟩).2

/-- 命题 3.6：与异 `res` 的任何前缀值可分（余数不合，用 `Coprime k b`）。 -/
lemma b2_other_res (b M R k a0 res N : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) (hres : res < k)
    (hN : N % k ≠ res) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 N := by
  intro hq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hq
  obtain ⟨ℓ, e, u, he, hmod, hdiv, hchi⟩ :=
    transient_hit_exists b M R k a0 res hb hM hR hk ha0 hres
  have hin : inT b 0 M R k a0 (res * b ^ ℓ + e) :=
    (mem_transient_iff b M R k a0 res ℓ e).mpr ⟨hmod, by rw [hdiv]; exact hchi⟩
  obtain ⟨hmodN, -⟩ := (hall ℓ e he).mp hin
  rw [b2_mod_shift b N k ℓ e] at hmodN
  exact mod_ne_of_res_ne b k res (N % k) ℓ e a0 hb hk hkb hres (Nat.mod_lt _ hk)
    (Ne.symm hN) ha0 hmod hmodN

/-- 失败 transient 的左商类单点：与任何其他前缀值可分。 -/
lemma b2_fail_singleton (b M R k a0 res N : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) (hres : res < k)
    (hf : failP b M R k a0 res) (hN : N ≠ res) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 N := by
  by_cases hNr : N % k = res
  · have hNk : k ≤ N := by
      by_contra h
      push_neg at h
      exact hN (by rw [← hNr, Nat.mod_eq_of_lt h])
    have hx : chi b 0 M (N / k) < M := chi_lt b 0 M (by omega) _
    have hpi : piZ b M k N = piZ b M k (b ^ chi b 0 M (N / k) * k + res) := by
      rw [piZ_main_rep b M k res _ hb hk hres hx]
      unfold piZ
      rw [hNr, decide_eq_false (Nat.not_lt.mpr hNk)]
    rw [qT_eq_of_piZ_eq b M R k a0 N _ hb hk ha0 hpi]
    rcases hf with h0 | hpp | ⟨t0, ℓ0, ht1, ht2, hℓ0, hdiv0, hbr⟩
    · subst h0
      exact b2_fail_zero_main b M R k a0 _ hb hM hR hk ha0 hx
    · exact b2_fail_pp_main b M R k a0 res _ hb hM hR hk ha0 hres hpp hx
    · exact b2_fail_blocked_main b M R k a0 res _ t0 ℓ0 hb hM hR hk ha0 hres ht1 ht2 hℓ0
        hdiv0 hbr hx
  · exact b2_other_res b M R k a0 res N hb hM hR hk hkb ha0 hres hNr

/-- 主类代表 `b^x * k + r` 的左商相等推出 `(r, x)` 相等（Base1 的两两可分）。 -/
lemma b2_main_inj (b M R k a0 r r' x x' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) (hr : r < k) (hr' : r' < k)
    (hx : x < M) (hx' : x' < M)
    (heq : qT b 0 M R k a0 (b ^ x * k + r) = qT b 0 M R k a0 (b ^ x' * k + r')) :
    r = r' ∧ x = x' := by
  by_contra hne
  have hne' : (r, x) ≠ (r', x') := by
    intro h
    exact hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨N, N', hpi, hpi', hne2⟩ :=
    bp_main_qT_injective b M R k a0 r r' x x' hb hM hR hk hkb ha0 hr hr' hx hx' hne'
  have h1 := qT_eq_of_piZ_eq b M R k a0 N (b ^ x * k + r) hb hk ha0
    (by rw [hpi, piZ_main_rep b M k r x hb hk hr hx])
  have h2 := qT_eq_of_piZ_eq b M R k a0 N' (b ^ x' * k + r') hb hk ha0
    (by rw [hpi', piZ_main_rep b M k r' x' hb hk hr' hx'])
  exact hne2 (h1.trans (heq.trans h2.symm))

/-- 底块计数装配：`sc = k * M + len_b(k) + extraG 0`。纸面：proof.md §3.3.1。 -/
lemma bp_base_sc (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkb : Nat.Coprime k b) (ha0 : a0 < k) :
    sc (L b 0 M R k a0) =
      k * M + (Nat.digits b k).length + extraG b M R k 0 a0 := by
  classical
  have hb0 : 0 < b := by omega
  have hM0 : 0 < M := by omega
  set F := (Finset.range k).filter (fun res => failP b M R k a0 res) with hF
  set P := (Finset.range k ×ˢ Finset.range M).image (fun p : ℕ × ℕ => b ^ p.2 * k + p.1)
    with hP
  have memP : ∀ N, N ∈ P ↔ ∃ r x, r < k ∧ x < M ∧ b ^ x * k + r = N := by
    intro N
    rw [hP, Finset.mem_image]
    constructor
    · rintro ⟨⟨r, x⟩, hrx, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrx
      exact ⟨r, x, hrx.1, hrx.2, rfl⟩
    · rintro ⟨r, x, hr, hx, rfl⟩
      exact ⟨(r, x), by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨hr, hx⟩,
        rfl⟩
  have memF : ∀ N, N ∈ F ↔ N < k ∧ failP b M R k a0 N := by
    intro N
    rw [hF, Finset.mem_filter, Finset.mem_range]
  -- 值域 = 代表元的像
  have hrange : Set.range (qT b 0 M R k a0) = qT b 0 M R k a0 '' ((F ∪ P : Finset ℕ) : Set ℕ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨N, rfl⟩
      rcases bp_piZ_cases b M k N hk hM0 with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
      · refine ⟨b ^ x * k + res, ?_, ?_⟩
        · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
          exact Or.inr ((memP _).mpr ⟨res, x, hres, hx, rfl⟩)
        · exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
            (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
      · have hNres : N = res := by
          have h1 : N % k = res := congrArg Prod.fst hpi
          have h2 : decide (N < k) = true := congrArg (fun p => p.2.1) hpi
          have h3 : N < k := of_decide_eq_true h2
          rw [← h1, Nat.mod_eq_of_lt h3]
        subst hNres
        by_cases hf : failP b M R k a0 N
        · refine ⟨N, ?_, rfl⟩
          rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
          exact Or.inl ((memF N).mpr ⟨hres, hf⟩)
        · obtain ⟨x, hx, hqe⟩ := b2_merge b M R k a0 N hb hM hk hkb ha0 hres hf
          refine ⟨b ^ x * k + N, ?_, hqe.symm⟩
          rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
          exact Or.inr ((memP _).mpr ⟨N, x, hres, hx, rfl⟩)
    · exact Set.image_subset_range _ _
  -- 代表元上单射
  have hinj : Set.InjOn (qT b 0 M R k a0) ((F ∪ P : Finset ℕ) : Set ℕ) := by
    intro N1 h1 N2 h2 heq
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at h1 h2
    by_contra hne
    rcases h1 with h1F | h1P
    · obtain ⟨h1k, h1f⟩ := (memF N1).mp h1F
      exact b2_fail_singleton b M R k a0 N1 N2 hb hM hR hk hkb ha0 h1k h1f (Ne.symm hne) heq
    · rcases h2 with h2F | h2P
      · obtain ⟨h2k, h2f⟩ := (memF N2).mp h2F
        exact b2_fail_singleton b M R k a0 N2 N1 hb hM hR hk hkb ha0 h2k h2f hne heq.symm
      · obtain ⟨r, x, hr, hx, rfl⟩ := (memP N1).mp h1P
        obtain ⟨r', x', hr', hx', rfl⟩ := (memP N2).mp h2P
        obtain ⟨rfl, rfl⟩ := b2_main_inj b M R k a0 r r' x x' hb hM hR hk hkb ha0 hr hr' hx hx' heq
        exact hne rfl
  -- 计数
  have hdisj : Disjoint F P := by
    rw [Finset.disjoint_left]
    intro N hNF hNP
    obtain ⟨hNk, -⟩ := (memF N).mp hNF
    obtain ⟨r, x, -, -, rfl⟩ := (memP N).mp hNP
    have : k ≤ b ^ x * k := Nat.le_mul_of_pos_left k (pow_pos hb0 x)
    omega
  have hPcard : P.card = k * M := by
    rw [hP, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    rintro ⟨r, x⟩ hrx ⟨r', x'⟩ hrx' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hrx hrx'
    simp only at heq
    have hr : r = r' := by
      have e1 : (b ^ x * k + r) % k = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrx.1]
      have e2 : (b ^ x' * k + r') % k = r' := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrx'.1]
      rw [← e1, ← e2, heq]
    subst hr
    have hpow : b ^ x = b ^ x' := by
      have h3 : b ^ x * k = b ^ x' * k := by omega
      exact Nat.eq_of_mul_eq_mul_right hk h3
    have hxx : x = x' := Nat.pow_right_injective hb hpow
    rw [hxx]
  have hFcard : F.card = (Nat.digits b k).length + extraG b M R k 0 a0 := by
    have h := G4_fail_card b M R k a0 hb hM hR hk hkb ha0
    rw [hF]
    convert h
  rw [sc_eq_card_qT b 0 M R k a0 hb hk ha0, hrange, Nat.card_coe_set_eq,
    hinj.ncard_image, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisj, hPcard, hFcard]
  ring

end EJC28P12
