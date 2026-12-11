import Proofs.EJC_28_3_P12_GenM_Bridge

/-!
# r30 GenM：桥引理接口（`bp_` 前缀）

Bridge 模块（`EJC_28_3_P12_GenM_Bridge`，第一阶段交付）已完成并构建通过，
本文件只保留骨架下游实际引用的接口名：能被 Bridge 引理覆盖的 `bp_`
引理直接转发；Bridge 未覆盖的四条（`bp_eK_eq_of_mem`、`bp_exists_tier_iff`、
`bp_tier_eq`、`bp_top_term_zero`）已在本文件内补证（无需改 Bridge）。
对应关系见每条 docstring 与 `.scratch/r30-general-m/lean/blueprint.md`。
纸面出处：`.scratch/r30-general-m/proof.md`。
-/

namespace EJC28P12

/-- `eKHigh` 的 ℕ 规格（`s ≥ k` 支）：`1 ≤ e ∧ k * b^(e-1) ≤ s < k * b^e`。
Bridge 的 `eKHigh_spec`（TASK-phase1 (a)）直接给出。纸面：proof.md §1
`e_k(s)` 定义。 -/
lemma bp_eKHigh_spec (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hks : k ≤ s) :
    1 ≤ eKHigh b k s ∧ k * b ^ (eKHigh b k s - 1) ≤ s ∧
      s < k * b ^ eKHigh b k s :=
  eKHigh_spec b k s hb hk hks

/-- `eKLow` 的 ℕ 规格（`1 ≤ s < k` 支）：`s * b^t < k ≤ s * b^(t+1)`，
其中 `t = eKLow`、`eK = -t`。由 Bridge 的 `eKLow_spec` 与
`eK_eq_neg_eKLow` 拼装。纸面：proof.md §1、引理 2.1/2.2 的档号
`s = -e_k(res)`。 -/
lemma bp_eKLow_spec (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hs1 : 1 ≤ s) (hsk : s < k) :
    s * b ^ eKLow b k s < k ∧ k ≤ s * b ^ (eKLow b k s + 1) ∧
      eK b k s = -(eKLow b k s : ℤ) :=
  ⟨(eKLow_spec b k s hb hs1 hsk).1, (eKLow_spec b k s hb hs1 hsk).2,
    eK_eq_neg_eKLow b k s hs1 hsk⟩

/-- 高支唯一性：满足 `k * b^(e-1) ≤ s < k * b^e` 的正整数 `e` 等于
`eKHigh`，此即 `eK`。由 Bridge 的 `eq_eK_of_eKBracket`（取 `e ≥ 1`
支）导出。纸面：proof.md §1 `e_k` 唯一性。 -/
lemma bp_eK_eq_of_high (b k s e : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hks : k ≤ s) (he : 1 ≤ e)
    (hlo : k * b ^ (e - 1) ≤ s) (hhi : s < k * b ^ e) :
    eK b k s = (e : ℤ) := by
  have hs1 : 1 ≤ s := by omega
  have hbr : eKBracket b k s (e : ℤ) := by
    unfold eKBracket
    have hge : (1 : ℤ) ≤ (e : ℤ) := by omega
    simp only [hge, ↓reduceIte]
    have g1 : ((e : ℤ) - 1).toNat = e - 1 := by omega
    have g2 : ((e : ℤ)).toNat = e := by omega
    rw [g1, g2]
    exact ⟨hlo, hhi⟩
  exact (eq_eK_of_eKBracket b k s hb hk hs1 (e : ℤ) hbr).symm

/-- 低支唯一性：满足 `s * b^t < k ≤ s * b^(t+1)` 的 `t` 等于 `eKLow`，
此即 `eK = -t`。由 Bridge 的 `eq_eK_of_eKBracket`（取非正支）导出。
纸面：proof.md §1、系 2.3。 -/
lemma bp_eK_eq_of_low (b k s t : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hs1 : 1 ≤ s) (hsk : s < k)
    (hlo : s * b ^ t < k) (hhi : k ≤ s * b ^ (t + 1)) :
    eK b k s = -(t : ℤ) := by
  have hbr : eKBracket b k s (-(t : ℤ)) := by
    unfold eKBracket
    have hle : ¬ ((1 : ℤ) ≤ -(t : ℤ)) := by omega
    simp only [hle, ↓reduceIte]
    have g1 : (-(-(t : ℤ))).toNat = t := by omega
    rw [g1]
    exact ⟨hlo, hhi⟩
  exact (eq_eK_of_eKBracket b k s hb hk hs1 (-(t : ℤ)) hbr).symm

/-- `isProperPrefix` 的 floor 刻画（需互素）。Bridge 的
`isProperPrefix_iff`（TASK-phase1 (d)）直接给出。纸面：proof.md 引理 2.1。 -/
lemma bp_isProperPrefix_iff (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkb : Nat.Coprime k b) :
    isProperPrefix b k s = true ↔
      1 ≤ s ∧ ∃ t, 1 ≤ t ∧ t < (Nat.digits b k).length ∧ s = k / b ^ t :=
  isProperPrefix_iff b k s hb hk hkb

/-- `phiCondG` 的 Prop 刻画（ℤ 取模形）。由 Bridge 的 `phiCondG_iff`
（TASK-phase1 (e)，`Int.ModEq`/整除形）转换：`¬ M ∣ x ↔ x % M ≠ 0`，
`x ≡ R [ZMOD M] ↔ x % M = R`（用 `R < M`）。纸面：proof.md §1 `Φ_R`。 -/
lemma bp_phiCondG_iff (b M R k j d s : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    phiCondG b M R k j d s = true ↔
      (if R = 0 then ((j : ℤ) - (d : ℤ) - eK b k s) % (M : ℤ) ≠ 0
       else ((d : ℤ) - (j : ℤ) + eK b k s) % (M : ℤ) = (R : ℤ)) := by
  rw [phiCondG_iff b M R k j d s hM hR]
  by_cases hR0 : R = 0
  · subst hR0
    simp only [↓reduceIte, Int.dvd_iff_emod_eq_zero, ne_eq]
  · simp only [hR0, ↓reduceIte]
    have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    change ((d : ℤ) - (j : ℤ) + eK b k s) % (M : ℤ) = (R : ℤ) % (M : ℤ) ↔ _
    rw [hRmod]

/-- `extraG` 转 Finset 计数。谓词已改写为 Bridge `extraG_eq_card`
（TASK-phase1 (f)）的 Prop 形（`¬∃t` 真前缀否定、整除/`Int.ModEq`
形 `Φ_R`）；与 `extraG` 定义的 Bool 形逐点等价，转换在 Bridge 内部
完成。纸面：proof.md §1 定理 G 的求和。 -/
lemma bp_extraG_eq_card (b M R k j r : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) :
    extraG b M R k j r =
      ((Finset.range (Nat.digits b (k * b ^ j)).length).filter (fun d =>
        (if R = 0 then 0 else j) ≤ d ∧
        1 ≤ r / b ^ d ∧
        (¬ ∃ t < (Nat.digits b k).length, 1 ≤ t ∧ r / b ^ d = k / b ^ t) ∧
        (if R = 0 then ¬ (M : ℤ) ∣ ((j : ℤ) - (d : ℤ) - eK b k (r / b ^ d))
         else (d : ℤ) - (j : ℤ) + eK b k (r / b ^ d) ≡
           (R : ℤ) [ZMOD (M : ℤ)]))).card :=
  extraG_eq_card b M R k j r hb hM hR hk hkb

/-- `len_b(k * b^j) = len_b(k) + j`。Bridge 的 `digits_length_mul_pow`
（TASK-phase1 (g)）直接给出。纸面：proof.md §1。 -/
lemma bp_digits_length_mul_pow (b k j : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    (Nat.digits b (k * b ^ j)).length = (Nat.digits b k).length + j :=
  digits_length_mul_pow b k j hb hk

/-- 档内 `eK` 的值：`k * b^j ≤ s < k * b^(j+1)` 时 `eK b k s = j + 1`。
由 Bridge 的 `eq_eK_of_eKBracket`（取 `e = j + 1`）导出（Bridge 未单列
此条）。纸面：proof.md §5.4 末。 -/
lemma bp_eK_eq_of_mem (b k j s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hlo : k * b ^ j ≤ s) (hhi : s < k * b ^ (j + 1)) :
    eK b k s = (j : ℤ) + 1 := by
  have h1 : 0 < k * b ^ j := Nat.mul_pos hk (pow_pos (by omega) j)
  have hs1 : 1 ≤ s := by omega
  have hbr : eKBracket b k s ((j : ℤ) + 1) := by
    unfold eKBracket
    have hge : (1 : ℤ) ≤ (j : ℤ) + 1 := by omega
    simp only [hge, ↓reduceIte]
    have g1 : (((j : ℤ) + 1) - 1).toNat = j := by omega
    have g2 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    rw [g1, g2]
    exact ⟨hlo, hhi⟩
  exact (eq_eK_of_eKBracket b k s hb hk hs1 ((j : ℤ) + 1) hbr).symm

/-- 辅助：低支 `eKLow` 唯一性。 -/
lemma aux_eKLow_eq_of_spec (b k rp t : ℕ) (hb : 2 ≤ b) (hrp1 : 1 ≤ rp)
    (hrpk : rp < k) (hlo : rp * b ^ t < k) (hhi : k ≤ rp * b ^ (t + 1)) :
    t = eKLow b k rp := by
  obtain ⟨glo, ghi⟩ := eKLow_spec b k rp hb hrp1 hrpk
  have hb0 : 0 < b := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : t + 1 ≤ eKLow b k rp := by omega
    have hp := Nat.pow_le_pow_right hb0 hle
    have hm := Nat.mul_le_mul_left rp hp
    omega
  · have hle : eKLow b k rp + 1 ≤ t := by omega
    have hp := Nat.pow_le_pow_right hb0 hle
    have hm := Nat.mul_le_mul_left rp hp
    omega

/-- 辅助：同一模数下档指数唯一。 -/
lemma aux_tier_unique (b k h rp s s' : ℕ) (hb : 2 ≤ b)
    (hs1 : (rp + 1) * b ^ s ≤ k * b ^ h) (hs2 : k * b ^ h ≤ rp * b ^ (s + 1))
    (hs1' : (rp + 1) * b ^ s' ≤ k * b ^ h) (hs2' : k * b ^ h ≤ rp * b ^ (s' + 1)) :
    s = s' := by
  have hb0 : 0 < b := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : s + 1 ≤ s' := by omega
    have hp : b ^ (s + 1) ≤ b ^ s' := Nat.pow_le_pow_right hb0 hle
    have h3 : (rp + 1) * b ^ s' ≤ rp * b ^ (s + 1) := le_trans hs1' hs2
    have h4 : rp * b ^ (s + 1) < (rp + 1) * b ^ (s + 1) :=
      (Nat.mul_lt_mul_right (pow_pos hb0 (s + 1))).mpr (by omega)
    have h5 : (rp + 1) * b ^ (s + 1) ≤ (rp + 1) * b ^ s' := Nat.mul_le_mul_left _ hp
    omega
  · have hle : s' + 1 ≤ s := by omega
    have hp : b ^ (s' + 1) ≤ b ^ s := Nat.pow_le_pow_right hb0 hle
    have h3 : (rp + 1) * b ^ s ≤ rp * b ^ (s' + 1) := le_trans hs1 hs2'
    have h4 : rp * b ^ (s' + 1) < (rp + 1) * b ^ (s' + 1) :=
      (Nat.mul_lt_mul_right (pow_pos hb0 (s' + 1))).mpr (by omega)
    have h5 : (rp + 1) * b ^ (s' + 1) ≤ (rp + 1) * b ^ s := Nat.mul_le_mul_left _ hp
    omega

/-- 辅助：有档 `s` 给出 `eK b k rp = h - s`（ℤ）。纸面：桥引理 2.4。 -/
lemma aux_tier_eK (b k h rp s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hrp1 : 1 ≤ rp) (hrp : rp < k * b ^ h)
    (hs1 : (rp + 1) * b ^ s ≤ k * b ^ h) (hs2 : k * b ^ h ≤ rp * b ^ (s + 1)) :
    eK b k rp = (h : ℤ) - (s : ℤ) := by
  have hb0 : 0 < b := by omega
  have h1lt : rp * b ^ s < k * b ^ h := by
    have hm : rp * b ^ s < (rp + 1) * b ^ s := by
      have heq : (rp + 1) * b ^ s = rp * b ^ s + b ^ s := Nat.succ_mul rp (b ^ s)
      have hpos : 0 < b ^ s := pow_pos hb0 s
      omega
    exact lt_of_lt_of_le hm hs1
  by_cases hge : k ≤ rp
  · -- 高支：档指数即 `h - eKHigh`
    obtain ⟨he1, hlo, hhi⟩ := eKHigh_spec b k rp hb hk hge
    have hle : eKHigh b k rp ≤ h := by
      by_contra hcon
      have h1 : k * b ^ h ≤ k * b ^ (eKHigh b k rp - 1) :=
        Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb0 (by omega))
      omega
    have hs1' : (rp + 1) * b ^ (h - eKHigh b k rp) ≤ k * b ^ h := by
      have h1 : rp + 1 ≤ k * b ^ eKHigh b k rp := by omega
      have h2 : (rp + 1) * b ^ (h - eKHigh b k rp) ≤
          (k * b ^ eKHigh b k rp) * b ^ (h - eKHigh b k rp) :=
        Nat.mul_le_mul_right _ h1
      have h3 : b ^ eKHigh b k rp * b ^ (h - eKHigh b k rp) = b ^ h := by
        rw [← pow_add]; congr 1; omega
      calc (rp + 1) * b ^ (h - eKHigh b k rp)
          ≤ (k * b ^ eKHigh b k rp) * b ^ (h - eKHigh b k rp) := h2
        _ = k * (b ^ eKHigh b k rp * b ^ (h - eKHigh b k rp)) := by ring
        _ = k * b ^ h := by rw [h3]
    have hs2' : k * b ^ h ≤ rp * b ^ (h - eKHigh b k rp + 1) := by
      have h2 : k * b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1)
          ≤ rp * b ^ (h - eKHigh b k rp + 1) :=
        Nat.mul_le_mul_right _ hlo
      have h3 : b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1) = b ^ h := by
        rw [← pow_add]; congr 1; omega
      calc k * b ^ h
          = k * (b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1)) := by rw [← h3]
        _ = k * b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1) := by ring
        _ ≤ rp * b ^ (h - eKHigh b k rp + 1) := h2
    have hs_eq : s = h - eKHigh b k rp :=
      aux_tier_unique b k h rp s (h - eKHigh b k rp) hb hs1 hs2 hs1' hs2'
    have heK : eK b k rp = (eKHigh b k rp : ℤ) := eK_eq_eKHigh b k rp hge hrp1
    rw [heK, hs_eq]
    omega
  · -- 低支：档指数即 `h + eKLow`
    have hrpk : rp < k := by omega
    have hhs : h ≤ s := by
      by_contra hcon
      have hle : s + 1 ≤ h := by omega
      have hp : b ^ (s + 1) ≤ b ^ h := Nat.pow_le_pow_right hb0 hle
      have h1 : rp * b ^ (s + 1) ≤ rp * b ^ h := Nat.mul_le_mul_left rp hp
      have h2 : rp * b ^ h < k * b ^ h :=
        (Nat.mul_lt_mul_right (pow_pos hb0 h)).mpr hrpk
      omega
    set t := s - h
    have hseq : s = h + t := by omega
    have hlo : rp * b ^ t < k := by
      have h2 : rp * b ^ t * b ^ h = rp * b ^ s := by
        have hsum : t + h = s := by omega
        rw [mul_assoc, ← pow_add, hsum]
      have h3 : rp * b ^ t * b ^ h < k * b ^ h := by rw [h2]; exact h1lt
      exact Nat.lt_of_mul_lt_mul_right h3
    have hhi : k ≤ rp * b ^ (t + 1) := by
      have h2 : rp * b ^ (t + 1) * b ^ h = rp * b ^ (s + 1) := by
        have hsum : t + 1 + h = s + 1 := by omega
        rw [mul_assoc, ← pow_add, hsum]
      have h3 : k * b ^ h ≤ rp * b ^ (t + 1) * b ^ h := by rw [h2]; exact hs2
      exact Nat.le_of_mul_le_mul_right h3 (pow_pos hb0 h)
    have hteq : t = eKLow b k rp := aux_eKLow_eq_of_spec b k rp t hb hrp1 hrpk hlo hhi
    have heK : eK b k rp = -(eKLow b k rp : ℤ) := eK_eq_neg_eKLow b k rp hrp1 hrpk
    rw [heK, ← hteq, hseq]
    push_cast
    omega

/-- 档存在当且仅当非真前缀（桥引理 2.4 的存在性半边）。 -/
lemma bp_exists_tier_iff (b k h rp : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hrp1 : 1 ≤ rp) (hrp : rp < k * b ^ h) :
    (∃ s : ℕ, (rp + 1) * b ^ s ≤ k * b ^ h ∧ k * b ^ h ≤ rp * b ^ (s + 1)) ↔
      isProperPrefix b k rp = false := by
  have hb0 : 0 < b := by omega
  have hnotpp : isProperPrefix b k rp = false ↔ ¬ isProperPrefix b k rp = true := by
    constructor
    · intro h h2; rw [h] at h2; cases h2
    · intro h
      cases hh : isProperPrefix b k rp with
      | false => rfl
      | true => exact absurd hh h
  rw [hnotpp]
  constructor
  · rintro ⟨s, hs1, hs2⟩ hpptrue
    unfold isProperPrefix at hpptrue
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hpptrue
    obtain ⟨⟨-, hlt⟩, hcrit⟩ := hpptrue
    have hrpk : rp < k := of_decide_eq_true hlt
    have hkcrit : k < (rp + 1) * b ^ eKLow b k rp := of_decide_eq_true hcrit
    have heK := aux_tier_eK b k h rp s hb hk hrp1 hrp hs1 hs2
    rw [eK_eq_neg_eKLow b k rp hrp1 hrpk] at heK
    have hseq : s = h + eKLow b k rp := by omega
    have hle : (rp + 1) * b ^ eKLow b k rp ≤ k := by
      have h1 : (rp + 1) * b ^ (h + eKLow b k rp) ≤ k * b ^ h := by
        rw [← hseq]; exact hs1
      have h2 : (rp + 1) * b ^ (h + eKLow b k rp)
          = (rp + 1) * b ^ eKLow b k rp * b ^ h := by
        rw [pow_add]; ring
      rw [h2] at h1
      exact Nat.le_of_mul_le_mul_right h1 (pow_pos hb0 h)
    omega
  · intro hnp
    by_cases hge : k ≤ rp
    · -- 高支：取 `s = h - eKHigh`
      obtain ⟨he1, hlo, hhi⟩ := eKHigh_spec b k rp hb hk hge
      have hle : eKHigh b k rp ≤ h := by
        by_contra hcon
        have h1 : k * b ^ h ≤ k * b ^ (eKHigh b k rp - 1) :=
          Nat.mul_le_mul_left k (Nat.pow_le_pow_right hb0 (by omega))
        omega
      refine ⟨h - eKHigh b k rp, ?_, ?_⟩
      · have h1 : rp + 1 ≤ k * b ^ eKHigh b k rp := by omega
        have h2 : (rp + 1) * b ^ (h - eKHigh b k rp) ≤
            (k * b ^ eKHigh b k rp) * b ^ (h - eKHigh b k rp) :=
          Nat.mul_le_mul_right _ h1
        have h3 : b ^ eKHigh b k rp * b ^ (h - eKHigh b k rp) = b ^ h := by
          rw [← pow_add]; congr 1; omega
        calc (rp + 1) * b ^ (h - eKHigh b k rp)
            ≤ (k * b ^ eKHigh b k rp) * b ^ (h - eKHigh b k rp) := h2
          _ = k * (b ^ eKHigh b k rp * b ^ (h - eKHigh b k rp)) := by ring
          _ = k * b ^ h := by rw [h3]
      · have h2 : k * b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1)
            ≤ rp * b ^ (h - eKHigh b k rp + 1) :=
          Nat.mul_le_mul_right _ hlo
        have h3 : b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1) = b ^ h := by
          rw [← pow_add]; congr 1; omega
        calc k * b ^ h
            = k * (b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1)) := by rw [← h3]
          _ = k * b ^ (eKHigh b k rp - 1) * b ^ (h - eKHigh b k rp + 1) := by ring
          _ ≤ rp * b ^ (h - eKHigh b k rp + 1) := h2
    · -- 低支：取 `s = h + eKLow`
      have hrpk : rp < k := by omega
      obtain ⟨glo, ghi⟩ := eKLow_spec b k rp hb hrp1 hrpk
      have hcrit : ¬ k < (rp + 1) * b ^ eKLow b k rp := by
        intro hc
        apply hnp
        unfold isProperPrefix
        rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
        exact ⟨⟨decide_eq_true hrp1, decide_eq_true hrpk⟩, decide_eq_true hc⟩
      have hlecrit : (rp + 1) * b ^ eKLow b k rp ≤ k := Nat.le_of_not_gt hcrit
      refine ⟨h + eKLow b k rp, ?_, ?_⟩
      · have h2 : (rp + 1) * b ^ (h + eKLow b k rp)
            = (rp + 1) * b ^ eKLow b k rp * b ^ h := by
          rw [pow_add]; ring
        have h3 : (rp + 1) * b ^ eKLow b k rp * b ^ h ≤ k * b ^ h :=
          Nat.mul_le_mul_right _ hlecrit
        rw [← h2] at h3
        exact h3
      · have h3 : rp * b ^ (eKLow b k rp + 1) * b ^ h = rp * b ^ (h + eKLow b k rp + 1) := by
          have hsum : eKLow b k rp + 1 + h = h + eKLow b k rp + 1 := by omega
          rw [mul_assoc, ← pow_add, hsum]
        have h4 : k * b ^ h ≤ rp * b ^ (eKLow b k rp + 1) * b ^ h :=
          Nat.mul_le_mul_right _ ghi
        rw [h3] at h4
        exact h4

/-- 档号与 `eK` 的关系（桥引理 2.4、系 2.3）。 -/
lemma bp_tier_eq (b k h rp s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hrp1 : 1 ≤ rp) (hrp : rp < k * b ^ h)
    (hs1 : (rp + 1) * b ^ s ≤ k * b ^ h) (hs2 : k * b ^ h ≤ rp * b ^ (s + 1)) :
    (s : ℤ) = (h : ℤ) - eK b k rp := by
  have _ := hkb
  have h := aux_tier_eK b k h rp s hb hk hrp1 hrp hs1 hs2
  omega

/-- 对齐块引理：长度 `> 3 * b^s` 的区间含完整对齐块，块内零计数取
`s + 1` 个连续值。由 Bridge 的 `aligned_block_exists`（TASK-phase1 (h)）
导出（`count + s - i = count + (s - i)`，用 `i ≤ s`）。
纸面：proof.md §3「对齐块引理」。 -/
lemma bp_aligned_block (b X Len s : ℕ) (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hlen : 3 * b ^ s < Len) :
    ∃ A : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      ∀ i : ℕ, i ≤ s →
        (Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 =
          (Nat.digits b A).count 0 + (s - i) := by
  obtain ⟨A, hA, h1, h2, h3⟩ := aligned_block_exists b s X Len hb hs hlen
  refine ⟨A, hA, h1, h2, fun i hi => ?_⟩
  rw [h3 i hi]
  omega

/-- 对齐块推论：`s + 1 ≥ M` 时块内每个模 `M` 剩余都被 `chi` 命中。
由 Bridge 的 `aligned_block_hits_all_residues`（TASK-phase1 (h)）
导出。纸面：proof.md §3 对齐块引理的推论。 -/
lemma bp_exists_chi_eq_in_block (b M X Len s ρ : ℕ) (hb : 2 ≤ b)
    (hM : 2 ≤ M) (hs : 1 ≤ s) (hm : M ≤ s + 1) (hlen : 3 * b ^ s < Len)
    (hρ : ρ < M) :
    ∃ A v : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      v < b ^ s ∧ chi b 0 M (A * b ^ s + v) = ρ := by
  obtain ⟨A, hA, h1, h2, h3⟩ :=
    aligned_block_hits_all_residues b M s X Len hb hM hs hm hlen
  obtain ⟨v, hv, hchi⟩ := h3 ρ hρ
  exact ⟨A, v, hA, h1, h2, hv, hchi⟩

/-- 可达性引理：长度 `ℓ` 的后缀里，余数命中 `a0` 且商为 `u0` 的 `e`
存在当且仅当 `u0 * m0 + a0 - res * b^ℓ ∈ [0, b^ℓ)`。Bridge 的
`reachability_iff`（TASK-phase1 (i)）直接给出。纸面：proof.md §3
「可达性引理」。 -/
lemma bp_reachability_iff (b m0 res a0 ℓ u0 : ℕ) (hm0 : 0 < m0)
    (ha0 : a0 < m0) :
    (∃ e : ℕ, e < b ^ ℓ ∧ (res * b ^ ℓ + e) % m0 = a0 ∧
        (res * b ^ ℓ + e) / m0 = u0) ↔
      (0 : ℤ) ≤ (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ ∧
        (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ <
          (b : ℤ) ^ ℓ :=
  reachability_iff b m0 res a0 ℓ u0 hm0 ha0

/-- 顶端项恒零（引理 6.1）。 -/
lemma bp_top_term_zero (b M R k j r d : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ j)
    (hd : d = (Nat.digits b (k * b ^ j)).length - 1) :
    ¬ ((if R = 0 then 0 else j) ≤ d ∧ 1 ≤ r / b ^ d ∧
        isProperPrefix b k (r / b ^ d) = false ∧
        phiCondG b M R k j d (r / b ^ d) = true) := by
  have hb0 : 0 < b := by omega
  intro hcon
  obtain ⟨-, hs1, hppf, hphi⟩ := hcon
  set L := (Nat.digits b k).length
  have hLpos : 0 < L := len_pos hb hk
  have hd_eq : d = L + j - 1 := by
    rw [hd, digits_length_mul_pow b k j hb hk]
  set sd := r / b ^ d
  have hs1' : 1 ≤ sd := hs1
  have hppf' : isProperPrefix b k sd = false := hppf
  have hsd_mul : sd * b ^ d ≤ r := Nat.div_mul_le_self r (b ^ d)
  have hd_ge_j : j ≤ d := by omega
  have hsd_lt_k : sd < k := by
    have h2 : b ^ j ≤ b ^ d := Nat.pow_le_pow_right hb0 hd_ge_j
    have h3 : k * b ^ j ≤ k * b ^ d := Nat.mul_le_mul_left k h2
    have h4 : sd * b ^ d < k * b ^ d := lt_of_le_of_lt hsd_mul (lt_of_lt_of_le hr h3)
    exact Nat.lt_of_mul_lt_mul_right h4
  have hphi' := (phiCondG_iff b M R k j d sd hM hR).mp hphi
  by_cases hL1 : L = 1
  · -- `k < b`：`eK = 0`，两支 `Φ` 均假
    have hdj : d = j := by omega
    have hkltb : k < b := by
      have h2 : k < b ^ L := lt_pow_len hb k
      rwa [hL1, pow_one] at h2
    have heK : eK b k sd = 0 := by
      have hteq : eKLow b k sd = 0 := by
        have h0 := aux_eKLow_eq_of_spec b k sd 0 hb hs1' hsd_lt_k
          (by simpa using hsd_lt_k) ?_
        · exact h0.symm
        · have hb_le : b ≤ sd * b := by
            calc b = 1 * b := (one_mul b).symm
              _ ≤ sd * b := Nat.mul_le_mul_right b hs1'
          simpa using le_trans hkltb.le hb_le
      rw [eK_eq_neg_eKLow b k sd hs1' hsd_lt_k, hteq]
      simp
    rw [heK, hdj] at hphi'
    by_cases hR0 : R = 0
    · rw [if_pos hR0] at hphi'
      have hz : ((j : ℤ) - (j : ℤ) - (0 : ℤ)) = 0 := by ring
      rw [hz] at hphi'
      exact hphi' (dvd_zero (M : ℤ))
    · rw [if_neg hR0] at hphi'
      have hz : ((j : ℤ) - (j : ℤ) + (0 : ℤ)) = 0 := by ring
      rw [hz] at hphi'
      unfold Int.ModEq at hphi'
      have h0 : (0 : ℤ) % (M : ℤ) = 0 := Int.zero_emod _
      have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [h0, hRmod] at hphi'
      omega
  · -- `L ≥ 2`：首位 `a = k / b^(L-1)`
    have hL2 : 2 ≤ L := by omega
    set a := k / b ^ (L - 1)
    have hppos : 0 < b ^ (L - 1) := pow_pos hb0 _
    have ha1 : 1 ≤ a := (Nat.one_le_div_iff hppos).mpr (pow_len_pred_le hb hk)
    have hklt : k < (a + 1) * b ^ (L - 1) := by
      have hlt : k / b ^ (L - 1) < a + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul hppos).mp hlt
    have haa : a + 1 ≤ a * b := by
      calc a + 1 ≤ a + a := by omega
        _ = 2 * a := by ring
        _ ≤ b * a := Nat.mul_le_mul_right a hb
        _ = a * b := by ring
    have ha_lt : a * b ^ (L - 1) < k := by
      have hle : a * b ^ (L - 1) ≤ k := (Nat.le_div_iff_mul_le hppos).mp le_rfl
      by_contra hcon
      have heq : a * b ^ (L - 1) = k := by omega
      have hdvd : b ^ (L - 1) ∣ k := ⟨a, by rw [← heq]; ring⟩
      have hbdvd : b ∣ b ^ (L - 1) := by
        obtain ⟨n, hn⟩ : ∃ n, L - 1 = n + 1 := ⟨L - 2, by omega⟩
        exact ⟨b ^ n, by rw [hn, pow_succ]; ring⟩
      have hb_dvd : b ∣ k := hbdvd.trans hdvd
      have hgcd : b ∣ Nat.gcd k b := Nat.dvd_gcd hb_dvd (Nat.dvd_refl b)
      rw [hkb] at hgcd
      have hle1 : b ≤ 1 := Nat.le_of_dvd (by omega) hgcd
      omega
    have hsd_le_a : sd ≤ a := by
      have hd_split : d = j + (L - 1) := by omega
      have hdiv : r / b ^ j / b ^ (L - 1) = sd := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show j + (L - 1) = d by omega]
      have hr_div : r / b ^ j ≤ k := by
        have h : r / b ^ j < k + 1 :=
          (Nat.div_lt_iff_lt_mul (pow_pos hb0 j)).mpr (by
            have h1 : k * b ^ j ≤ (k + 1) * b ^ j := Nat.mul_le_mul_right _ (by omega)
            omega)
        omega
      calc sd = r / b ^ j / b ^ (L - 1) := hdiv.symm
        _ ≤ k / b ^ (L - 1) := Nat.div_le_div_right hr_div
        _ = a := rfl
    by_cases hpa : sd = a
    · -- `sd = a`：真前缀
      have heKLow : eKLow b k sd = L - 1 := by
        have h0 := aux_eKLow_eq_of_spec b k sd (L - 1) hb hs1' hsd_lt_k ?_ ?_
        · exact h0.symm
        · rw [hpa]; exact ha_lt
        · have h1 : (a + 1) * b ^ (L - 1) ≤ sd * b ^ (L - 1 + 1) := by
            calc (a + 1) * b ^ (L - 1) ≤ (a * b) * b ^ (L - 1) :=
                Nat.mul_le_mul_right _ haa
              _ = a * b ^ (L - 1 + 1) := by rw [pow_succ']; ring
              _ = sd * b ^ (L - 1 + 1) := by rw [hpa]
          exact le_trans hklt.le h1
      have hpp_true : isProperPrefix b k sd = true := by
        unfold isProperPrefix
        rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
        refine ⟨⟨decide_eq_true hs1', decide_eq_true hsd_lt_k⟩, decide_eq_true ?_⟩
        show k < (sd + 1) * b ^ eKLow b k sd
        rw [heKLow, hpa]
        exact hklt
      rw [hpp_true] at hppf'
      cases hppf'
    · -- `sd < a`：`eK = -(L-1)`，两支 `Φ` 均假
      have hsd_lt_a : sd < a := by omega
      have heKLow : eKLow b k sd = L - 1 := by
        have h0 := aux_eKLow_eq_of_spec b k sd (L - 1) hb hs1' hsd_lt_k ?_ ?_
        · exact h0.symm
        · have h1 : sd * b ^ (L - 1) < a * b ^ (L - 1) :=
            Nat.mul_lt_mul_of_pos_right hsd_lt_a hppos
          exact lt_trans h1 ha_lt
        · have hk : k < b ^ L := lt_pow_len hb k
          have hp : b ^ L = b ^ (L - 1 + 1) := by congr 1; omega
          rw [← hp]
          calc k ≤ b ^ L := hk.le
            _ = 1 * b ^ L := (one_mul _).symm
            _ ≤ sd * b ^ L := Nat.mul_le_mul_right _ hs1'
      have heK : eK b k sd = -((L : ℤ) - 1) := by
        rw [eK_eq_neg_eKLow b k sd hs1' hsd_lt_k, heKLow]
        rw [Nat.cast_sub (show 1 ≤ L by omega)]
        ring
      have hdZ : (d : ℤ) = (L : ℤ) + (j : ℤ) - 1 := by
        have h1 : d + 1 = L + j := by omega
        have h2 : ((d + 1 : ℕ) : ℤ) = ((L + j : ℕ) : ℤ) := by rw [h1]
        push_cast at h2
        omega
      rw [heK] at hphi'
      by_cases hR0 : R = 0
      · rw [if_pos hR0] at hphi'
        have hz : ((j : ℤ) - (d : ℤ) - (-((L : ℤ) - 1))) = 0 := by omega
        rw [hz] at hphi'
        exact hphi' (dvd_zero (M : ℤ))
      · rw [if_neg hR0] at hphi'
        have hz : ((d : ℤ) - (j : ℤ) + (-((L : ℤ) - 1))) = 0 := by omega
        rw [hz] at hphi'
        unfold Int.ModEq at hphi'
        have h0 : (0 : ℤ) % (M : ℤ) = 0 := Int.zero_emod _
        have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [h0, hRmod] at hphi'
        omega


end EJC28P12
