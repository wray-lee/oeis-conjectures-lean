import Proofs.EJC_28_3_P12_GenM_Defs
import Mathlib.Data.Int.ModEq

/-!
# r30 GenM 桥引理与纯算术引理（第一阶段）

纸面出处：`.scratch/r30-general-m/proof.md` 第 1–3 节（`e_k(s)` 定义、引理 2.1 真前缀刻画、
对齐块引理、可达性引理）。冻结定义在 `EJC_28_3_P12_GenM_Defs` 中原样给出。
-/

namespace EJC28P12

/-! ### (a) `eKHighAux` 不变量与 `eKHigh_spec` -/

/-- (a) `eKHighAux` 的 fuel 不变量：当 `s < k * b ^ fuel` 且 `k ≤ s` 时，
递归返回的 `e ≥ 1` 满足 `k * b ^ (e - 1) ≤ s < k * b ^ e`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义（正分支）。 -/
lemma eKHighAux_spec (b s : ℕ) (hb : 2 ≤ b) :
    ∀ (fuel k : ℕ), s < k * b ^ fuel → k ≤ s →
      1 ≤ eKHighAux b k s fuel ∧
        k * b ^ (eKHighAux b k s fuel - 1) ≤ s ∧ s < k * b ^ (eKHighAux b k s fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hkfuel hk
    rw [pow_zero, Nat.mul_one] at hkfuel
    omega
  | succ fuel ih =>
    intro k hkfuel hk
    have heq : eKHighAux b k s (fuel + 1) =
        (if k * b ≤ s then eKHighAux b (k * b) s fuel + 1 else 1) := rfl
    by_cases hstep : k * b ≤ s
    · rw [heq]
      simp only [hstep, ↓reduceIte]
      have hkfuel' : s < (k * b) * b ^ fuel := by
        have h1 : k * b ^ (fuel + 1) = (k * b) * b ^ fuel := by rw [pow_succ]; ring
        rwa [h1] at hkfuel
      obtain ⟨h1, h2, h3⟩ := ih (k * b) hkfuel' hstep
      set e' := eKHighAux b (k * b) s fuel
      refine ⟨by omega, ?_, ?_⟩
      · have he1 : e' + 1 - 1 = e' := by omega
        rw [he1]
        have heq2 : k * b ^ e' = (k * b) * b ^ (e' - 1) := by
          obtain ⟨m, hm⟩ : ∃ m, e' = m + 1 := ⟨e' - 1, by omega⟩
          rw [hm, pow_succ]
          simp only [Nat.add_sub_cancel]
          ring
        rw [heq2]
        exact h2
      · have heq2 : k * b ^ (e' + 1) = (k * b) * b ^ e' := by rw [pow_succ]; ring
        rw [heq2]
        exact h3
    · rw [heq]
      simp only [hstep, ↓reduceIte]
      refine ⟨le_rfl, ?_, ?_⟩
      · simp only [Nat.sub_self, pow_zero, Nat.mul_one]
        exact hk
      · rw [pow_one]
        omega

/-- (a) `eKHigh` 规格：`2 ≤ b`、`0 < k`、`k ≤ s` 时，
`1 ≤ eKHigh b k s` 且 `k * b ^ (eKHigh b k s - 1) ≤ s < k * b ^ eKHigh b k s`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义（正分支）。 -/
lemma eKHigh_spec (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hks : k ≤ s) :
    1 ≤ eKHigh b k s ∧ k * b ^ (eKHigh b k s - 1) ≤ s ∧ s < k * b ^ eKHigh b k s := by
  unfold eKHigh
  apply eKHighAux_spec b s hb s k _ hks
  have hpow : 2 ^ s ≤ b ^ s := Nat.pow_le_pow_left hb s
  have hlt : s < 2 ^ s := Nat.lt_two_pow_self
  have h1 : 1 * b ^ s ≤ k * b ^ s := Nat.mul_le_mul_right _ hk
  simp only [one_mul] at h1
  omega

/-- (a') `eKHigh` 闭式：`eKHigh b k s = (Nat.digits b (s / k)).length`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)`（`s ≥ k` 时 `b^(e-1) ≤ ⌊s/k⌋ < b^e`）。 -/
lemma eKHigh_eq_digits_length (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hks : k ≤ s) :
    eKHigh b k s = (Nat.digits b (s / k)).length := by
  obtain ⟨h1, h2, h3⟩ := eKHigh_spec b k s hb hk hks
  have hb1 : 1 < b := by omega
  apply le_antisymm
  · have hlt : eKHigh b k s - 1 < (Nat.digits b (s / k)).length := by
      rw [Nat.lt_digits_length_iff hb1, Nat.le_div_iff_mul_le hk]
      calc b ^ (eKHigh b k s - 1) * k = k * b ^ (eKHigh b k s - 1) := by ring
        _ ≤ s := h2
    omega
  · rw [Nat.digits_length_le_iff hb1, Nat.div_lt_iff_lt_mul hk]
    calc s < k * b ^ (eKHigh b k s) := h3
      _ = b ^ (eKHigh b k s) * k := by ring

/-! ### (b) `eKLowAux` 不变量与 `eKLow_spec` -/

/-- (b) `eKLowAux` 的 fuel 不变量：当 `k ≤ s0 * b ^ fuel` 且 `0 < s0 < k` 时，
递归返回的 `t0` 满足 `s0 * b ^ t0 < k ≤ s0 * b ^ (t0 + 1)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义（负分支）。 -/
lemma eKLowAux_spec (b k : ℕ) (hb : 2 ≤ b) :
    ∀ (fuel s0 : ℕ), k ≤ s0 * b ^ fuel → 0 < s0 → s0 < k →
      s0 * b ^ (eKLowAux b k s0 fuel) < k ∧ k ≤ s0 * b ^ (eKLowAux b k s0 fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s0 hge _ hs0k
    rw [pow_zero, Nat.mul_one] at hge
    omega
  | succ fuel ih =>
    intro s0 hge hs0pos hs0k
    have heq : eKLowAux b k s0 (fuel + 1) =
        (if s0 * b < k then eKLowAux b k (s0 * b) fuel + 1 else 0) := rfl
    by_cases hstep : s0 * b < k
    · rw [heq]
      simp only [hstep, ↓reduceIte]
      have hge' : k ≤ (s0 * b) * b ^ fuel := by
        have h1 : s0 * b ^ (fuel + 1) = (s0 * b) * b ^ fuel := by rw [pow_succ]; ring
        rwa [h1] at hge
      have hs0bpos : 0 < s0 * b := Nat.mul_pos hs0pos (by omega)
      obtain ⟨h1, h2⟩ := ih (s0 * b) hge' hs0bpos hstep
      set t' := eKLowAux b k (s0 * b) fuel
      refine ⟨?_, ?_⟩
      · have heq2 : s0 * b ^ (t' + 1) = (s0 * b) * b ^ t' := by rw [pow_succ]; ring
        rw [heq2]
        exact h1
      · have heq3 : s0 * b ^ (t' + 1 + 1) = (s0 * b) * b ^ (t' + 1) := by
          rw [show t' + 1 + 1 = (t' + 1) + 1 from rfl, pow_succ]; ring
        rw [heq3]
        exact h2
    · rw [heq]
      simp only [hstep, ↓reduceIte]
      constructor
      · simp only [pow_zero, Nat.mul_one]
        exact hs0k
      · rw [pow_one]
        omega

/-- (b) `eKLow` 规格：`2 ≤ b`、`1 ≤ s < k` 时，
`s * b ^ eKLow b k s < k ≤ s * b ^ (eKLow b k s + 1)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义（负分支）。 -/
lemma eKLow_spec (b k s : ℕ) (hb : 2 ≤ b) (hs0 : 1 ≤ s) (hsk : s < k) :
    s * b ^ (eKLow b k s) < k ∧ k ≤ s * b ^ (eKLow b k s + 1) := by
  unfold eKLow
  apply eKLowAux_spec b k hb k s _ hs0 hsk
  have hpow : 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb k
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : 1 * b ^ k ≤ s * b ^ k := Nat.mul_le_mul_right _ hs0
  simp only [one_mul] at h1
  omega

/-! ### (c) `eK` 的唯一性刻画 -/

/-- (c) 整数 `e` 满足 `k * b^(e-1) ≤ s < k * b^e` 的分枝谓词（无负指数）：
`e ≥ 1` 时为 `k * b^(e-1) ≤ s < k * b^e`；`e ≤ 0`（记 `t = -e ≥ 0`）时为 `s * b^t < k ≤ s * b^(t+1)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义。 -/
def eKBracket (b k s : ℕ) (e : ℤ) : Prop :=
  if 1 ≤ e then
    k * b ^ (e - 1).toNat ≤ s ∧ s < k * b ^ e.toNat
  else
    s * b ^ (-e).toNat < k ∧ k ≤ s * b ^ ((-e).toNat + 1)

/-- (c) 当 `k ≤ s` 时，`eK b k s = (eKHigh b k s : ℤ)` 且 `1 ≤ eK b k s`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节（`s ≥ k` 时 `e_k(s) ≥ 1`）。 -/
lemma eK_eq_eKHigh (b k s : ℕ) (hks : k ≤ s) (hs : 1 ≤ s) :
    eK b k s = (eKHigh b k s : ℤ) := by
  unfold eK
  have hs0 : s ≠ 0 := by omega
  simp only [hs0, hks, ↓reduceIte]

/-- (c) 当 `s < k` 且 `1 ≤ s` 时，`eK b k s = -(eKLow b k s : ℤ)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节（`1 ≤ s < k` 时 `e_k(s) ≤ 0`）。 -/
lemma eK_eq_neg_eKLow (b k s : ℕ) (hs : 1 ≤ s) (hsk : s < k) :
    eK b k s = -(eKLow b k s : ℤ) := by
  unfold eK
  have hs0 : s ≠ 0 := by omega
  have hnks : ¬ k ≤ s := by omega
  simp only [hs0, hnks, ↓reduceIte]

/-- (c) 存在性：`2 ≤ b`、`0 < k`、`1 ≤ s` 时，`eK b k s` 满足 `eKBracket b k s (eK b k s)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的定义。 -/
lemma eKBracket_eK (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hs : 1 ≤ s) :
    eKBracket b k s (eK b k s) := by
  unfold eKBracket
  by_cases hks : k ≤ s
  · rw [eK_eq_eKHigh b k s hks hs]
    obtain ⟨h1, h2, h3⟩ := eKHigh_spec b k s hb hk hks
    have hge : (1 : ℤ) ≤ (eKHigh b k s : ℤ) := by omega
    simp only [hge, ↓reduceIte]
    have hto1 : ((eKHigh b k s : ℤ) - 1).toNat = eKHigh b k s - 1 := by omega
    have hto2 : ((eKHigh b k s : ℤ)).toNat = eKHigh b k s := by omega
    rw [hto1, hto2]
    exact ⟨h2, h3⟩
  · have hsk : s < k := by omega
    rw [eK_eq_neg_eKLow b k s hs hsk]
    have hle : ¬ ((1 : ℤ) ≤ -(eKLow b k s : ℤ)) := by omega
    simp only [hle, ↓reduceIte]
    have hto : (-(-(eKLow b k s : ℤ))).toNat = eKLow b k s := by omega
    rw [hto]
    exact eKLow_spec b k s hb hs hsk

/-- (c) 唯一性：任何满足 `eKBracket b k s e` 的整数 `e` 必等于 `eK b k s`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节（`e_k(s)` 是满足 `k b^{e-1} ≤ s < k b^e` 的唯一整数）。 -/
lemma eq_eK_of_eKBracket (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hs : 1 ≤ s)
    (e : ℤ) (he : eKBracket b k s e) :
    e = eK b k s := by
  have he0 := eKBracket_eK b k s hb hk hs
  set e0 := eK b k s
  have hbpos : 0 < b := by omega
  unfold eKBracket at he he0
  by_cases h1 : (1 : ℤ) ≤ e <;> by_cases h2 : (1 : ℤ) ≤ e0
  · simp only [h1, ↓reduceIte] at he
    simp only [h2, ↓reduceIte] at he0
    have haeq : e.toNat = e0.toNat := by
      have hesub : (e - 1).toNat = e.toNat - 1 := by omega
      have he0sub : (e0 - 1).toNat = e0.toNat - 1 := by omega
      rw [hesub] at he
      rw [he0sub] at he0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : e.toNat ≤ e0.toNat - 1 := by omega
        have hpow : b ^ e.toNat ≤ b ^ (e0.toNat - 1) := Nat.pow_le_pow_right hbpos hle
        have hmul : k * b ^ e.toNat ≤ k * b ^ (e0.toNat - 1) := Nat.mul_le_mul_left k hpow
        omega
      · have hle : e0.toNat ≤ e.toNat - 1 := by omega
        have hpow : b ^ e0.toNat ≤ b ^ (e.toNat - 1) := Nat.pow_le_pow_right hbpos hle
        have hmul : k * b ^ e0.toNat ≤ k * b ^ (e.toNat - 1) := Nat.mul_le_mul_left k hpow
        omega
    omega
  · simp only [h1, ↓reduceIte] at he
    simp only [h2, ↓reduceIte] at he0
    have hpow1 : 1 ≤ b ^ (e - 1).toNat := Nat.one_le_pow _ _ hbpos
    have hpow2 : 1 ≤ b ^ (-e0).toNat := Nat.one_le_pow _ _ hbpos
    have hk_le_s : k ≤ s := by
      have := Nat.mul_le_mul_left k hpow1
      omega
    have hs_lt_k : s < k := by
      have := Nat.mul_le_mul_left s hpow2
      omega
    omega
  · simp only [h1, ↓reduceIte] at he
    simp only [h2, ↓reduceIte] at he0
    have hpow1 : 1 ≤ b ^ (-e).toNat := Nat.one_le_pow _ _ hbpos
    have hpow2 : 1 ≤ b ^ (e0 - 1).toNat := Nat.one_le_pow _ _ hbpos
    have hs_lt_k : s < k := by
      have := Nat.mul_le_mul_left s hpow1
      omega
    have hk_le_s : k ≤ s := by
      have := Nat.mul_le_mul_left k hpow2
      omega
    omega
  · simp only [h1, ↓reduceIte] at he
    simp only [h2, ↓reduceIte] at he0
    have hteq : (-e).toNat = (-e0).toNat := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (-e).toNat + 1 ≤ (-e0).toNat := by omega
        have hpow : b ^ ((-e).toNat + 1) ≤ b ^ (-e0).toNat := Nat.pow_le_pow_right hbpos hle
        have hmul : s * b ^ ((-e).toNat + 1) ≤ s * b ^ (-e0).toNat := Nat.mul_le_mul_left s hpow
        omega
      · have hle : (-e0).toNat + 1 ≤ (-e).toNat := by omega
        have hpow : b ^ ((-e0).toNat + 1) ≤ b ^ (-e).toNat := Nat.pow_le_pow_right hbpos hle
        have hmul : s * b ^ ((-e0).toNat + 1) ≤ s * b ^ (-e).toNat := Nat.mul_le_mul_left s hpow
        omega
    omega

/-- (c) 完整等价刻画：`eKBracket b k s e ↔ e = eK b k s`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `e_k(s)` 的唯一性定义。 -/
lemma eKBracket_iff_eq_eK (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hs : 1 ≤ s) (e : ℤ) :
    eKBracket b k s e ↔ e = eK b k s :=
  ⟨eq_eK_of_eKBracket b k s hb hk hs e, fun h => h ▸ eKBracket_eK b k s hb hk hs⟩

/-! ### (g) `k * b ^ j` 的位数公式 -/

/-- (g) `0 < k`、`2 ≤ b` 时 `(Nat.digits b (k * b ^ j)).length = (Nat.digits b k).length + j`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节（`len_b(m) = L + j`，其中 `m = k * b^j`）。 -/
lemma digits_length_mul_pow (b k j : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    (Nat.digits b (k * b ^ j)).length = (Nat.digits b k).length + j := by
  rw [Nat.mul_comm k (b ^ j), Nat.digits_base_pow_mul (by omega) hk,
    List.length_append, List.length_replicate, Nat.add_comm]

/-! ### (d) 真非零前缀等价刻画 -/

/-- (d) `Nat.Coprime k b`、`2 ≤ b`、`0 < k` 时，`isProperPrefix b k s = true` 当且仅当
`1 ≤ s` 且存在 `1 ≤ t < (Nat.digits b k).length` 使 `s = k / b ^ t`。
纸面出处：`.scratch/r30-general-m/proof.md` 引理 2.1（真前缀的两种刻画等价）。 -/
lemma isProperPrefix_iff (b k s : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkb : Nat.Coprime k b) :
    isProperPrefix b k s = true ↔
      1 ≤ s ∧ ∃ t, 1 ≤ t ∧ t < (Nat.digits b k).length ∧ s = k / b ^ t := by
  have hbpos : 0 < b := by omega
  constructor
  · intro hbool
    unfold isProperPrefix at hbool
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hbool
    obtain ⟨⟨h1s, hslt⟩, hcrit⟩ := hbool
    have h1s' : 1 ≤ s := of_decide_eq_true h1s
    have hslt' : s < k := of_decide_eq_true hslt
    have hcrit' : k < (s + 1) * b ^ (eKLow b k s) := of_decide_eq_true hcrit
    obtain ⟨hlow, _⟩ := eKLow_spec b k s hb h1s' hslt'
    set t0 := eKLow b k s
    refine ⟨h1s', t0, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t0 with ht00 | ht0pos
      · rw [ht00, pow_zero, Nat.mul_one] at hcrit'
        omega
      · exact ht0pos
    · by_contra hge
      have h1 : (Nat.digits b k).length ≤ t0 := by omega
      have h2 : k < b ^ (Nat.digits b k).length := lt_pow_len hb k
      have h3 : b ^ (Nat.digits b k).length ≤ b ^ t0 := Nat.pow_le_pow_right hbpos h1
      have h4 : 1 * b ^ t0 ≤ s * b ^ t0 := Nat.mul_le_mul_right _ h1s'
      simp only [one_mul] at h4
      omega
    · have hle : s ≤ k / b ^ t0 := by
        rw [Nat.le_div_iff_mul_le (pow_pos hbpos t0)]
        omega
      have hlt : k / b ^ t0 < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hbpos t0)]
        omega
      omega
  · rintro ⟨h1s, t, ht1, _, hseq⟩
    have hslt : s < k := by
      rw [hseq]
      have hbt : b ≤ b ^ t := by
        calc b = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ t := Nat.pow_le_pow_right hbpos ht1
      exact Nat.div_lt_self hk (by omega)
    have hne : s * b ^ t ≠ k := by
      intro heq
      have hb_dvd_k : b ∣ k := by
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        refine ⟨b ^ t' * s, ?_⟩
        calc k = s * b ^ (t' + 1) := heq.symm
          _ = s * (b ^ t' * b) := by rw [pow_succ]
          _ = b * (b ^ t' * s) := by ring
      have hgcd : b ∣ Nat.gcd k b := Nat.dvd_gcd hb_dvd_k (Nat.dvd_refl b)
      have hcop1 : Nat.gcd k b = 1 := hkb
      rw [hcop1] at hgcd
      have := Nat.le_of_dvd zero_lt_one hgcd
      omega
    have hsb : s * b ^ t ≤ k := by
      have h1 : s ≤ k / b ^ t := by rw [hseq]
      exact (Nat.le_div_iff_mul_le (pow_pos hbpos t)).mp h1
    have hsblt : s * b ^ t < k := lt_of_le_of_ne hsb hne
    obtain ⟨_, hhigh⟩ := eKLow_spec b k s hb h1s hslt
    set t0 := eKLow b k s
    have ht_le_t0 : t ≤ t0 := by
      by_contra hcon
      have h1 : s * b ^ (t0 + 1) ≤ s * b ^ t :=
        Nat.mul_le_mul_left s (Nat.pow_le_pow_right hbpos (by omega))
      omega
    have hcrit_t : k < (s + 1) * b ^ t := by
      have h1 : k / b ^ t < s + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (pow_pos hbpos t)).mp h1
    have hcrit : k < (s + 1) * b ^ t0 := by
      have hmono : (s + 1) * b ^ t ≤ (s + 1) * b ^ t0 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbpos ht_le_t0)
      omega
    unfold isProperPrefix
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
    exact ⟨⟨decide_eq_true h1s, decide_eq_true hslt⟩, decide_eq_true hcrit⟩

/-! ### (e) `phiCondG` 的 Prop 刻画 -/

/-- (e) `phiCondG` 的 `R = 0` 分支 Prop 刻画：`¬ (M : ℤ) ∣ (j : ℤ) - d - eK b k s`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `Φ_R(d, s)` 的定义。 -/
lemma phiCondG_iff_zero (b M k j d s : ℕ) :
    phiCondG b M 0 k j d s = true ↔
      ¬ (M : ℤ) ∣ ((j : ℤ) - (d : ℤ) - eK b k s) := by
  unfold phiCondG
  simp only [ite_true, decide_eq_true_eq, ne_eq, Int.dvd_iff_emod_eq_zero]

/-- (e) `phiCondG` 的 `R ≠ 0` 分支 Prop 刻画（`R < M`）：
`(d : ℤ) - j + eK b k s ≡ R [ZMOD M]`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `Φ_R(d, s)` 的定义。 -/
lemma phiCondG_iff_nonzero (b M R k j d s : ℕ) (hR : R < M) (hR0 : R ≠ 0) :
    phiCondG b M R k j d s = true ↔
      (d : ℤ) - (j : ℤ) + eK b k s ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
  unfold phiCondG
  simp only [hR0, ↓reduceIte, decide_eq_true_eq]
  unfold Int.ModEq
  have hRmod : (R : ℤ) % (M : ℤ) = (R : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hRmod]

/-- (e) `phiCondG` 统一 Prop 刻画（`2 ≤ M`、`R < M`）。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `Φ_R(d, s)` 的定义。 -/
lemma phiCondG_iff (b M R k j d s : ℕ) (hM : 2 ≤ M) (hR : R < M) :
    phiCondG b M R k j d s = true ↔
      (if R = 0 then ¬ (M : ℤ) ∣ ((j : ℤ) - (d : ℤ) - eK b k s)
       else (d : ℤ) - (j : ℤ) + eK b k s ≡ (R : ℤ) [ZMOD (M : ℤ)]) := by
  have _ := hM
  by_cases hR0 : R = 0
  · subst hR0
    simp [phiCondG_iff_zero]
  · simp only [hR0, ↓reduceIte]
    exact phiCondG_iff_nonzero b M R k j d s hR hR0

/-! ### (f) `extraG` 转为 `Finset.range` 过滤基数 -/

/-- 辅助桥：`((List.range n).filter p).length = ((Finset.range n).filter P).card`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `extraG` 集合计数定义。 -/
lemma list_range_filter_length_eq_card (n : ℕ) (p : ℕ → Bool) (P : ℕ → Prop)
    [DecidablePred P] (hp : ∀ d, p d = true ↔ P d) :
    ((List.range n).filter p).length = ((Finset.range n).filter P).card := by
  have hp' : p = fun d => decide (P d) := by
    funext d
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hp d
  rw [hp']
  have hnodup : ((List.range n).filter (fun d => decide (P d))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup, List.toFinset_filter]
  congr 1
  ext x
  simp [List.mem_toFinset, List.mem_range]

/-- (f) `extraG b M R k j r` 等于 `((Finset.range lm).filter P).card`，
其中 `P d` 为经过 `isProperPrefix_iff` 与 `phiCondG_iff` 改写后的 Prop 谓词。
纸面出处：`.scratch/r30-general-m/proof.md` 第 1 节 `extraG` 定义（对应 `f_reduce.py` 计数循环）。 -/
lemma extraG_eq_card (b M R k j r : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hkb : Nat.Coprime k b) :
    extraG b M R k j r =
      ((Finset.range (Nat.digits b (k * b ^ j)).length).filter (fun d =>
        (if R = 0 then 0 else j) ≤ d ∧
        1 ≤ r / b ^ d ∧
        (¬ ∃ t < (Nat.digits b k).length, 1 ≤ t ∧ r / b ^ d = k / b ^ t) ∧
        (if R = 0 then ¬ (M : ℤ) ∣ ((j : ℤ) - (d : ℤ) - eK b k (r / b ^ d))
         else (d : ℤ) - (j : ℤ) + eK b k (r / b ^ d) ≡ (R : ℤ) [ZMOD (M : ℤ)]))).card := by
  unfold extraG
  apply list_range_filter_length_eq_card
  intro d
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.and_eq_true_iff,
    decide_eq_true_iff, decide_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    isProperPrefix_iff b k (r / b ^ d) hb hk hkb,
    phiCondG_iff b M R k j d (r / b ^ d) hM hR]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hnp⟩, hphi⟩
    refine ⟨hd, hs, ?_, hphi⟩
    rintro ⟨t, htlen, ht1, hseq⟩
    exact hnp ⟨hs, t, ht1, htlen, hseq⟩
  · rintro ⟨hd, hs, hnp, hphi⟩
    refine ⟨⟨⟨hd, hs⟩, ?_⟩, hphi⟩
    rintro ⟨_, t, ht1, htlen, hseq⟩
    exact hnp ⟨t, htlen, ht1, hseq⟩

/-! ### (h) 对齐块引理 -/

/-- 辅助：`2 ≤ b` 时 `b ^ i - 1` 的 base-`b` 展开为 `i` 个 `b - 1`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「对齐块引理」（`v_i = b^i - 1` 的展开）。 -/
lemma digits_pow_sub_one (b i : ℕ) (hb : 2 ≤ b) :
    Nat.digits b (b ^ i - 1) = List.replicate i (b - 1) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    have hpow : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    have hb_le : b ≤ b ^ i * b := by simpa using Nat.mul_le_mul_right b hpow
    have heq : b ^ (i + 1) - 1 = (b ^ i - 1) * b + (b - 1) := by
      rw [pow_succ, Nat.sub_mul, one_mul]
      omega
    rw [heq, digits_mul_base_add b (b ^ i - 1) (b - 1) hb (by omega) (by omega),
      ih, List.replicate_succ]

/-- (h) 对齐块零计数恒等式：`2 ≤ b`、`1 ≤ A`、`i ≤ s` 时，
`(Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 = (Nat.digits b A).count 0 + s - i`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「对齐块引理」（`z(A b^s + v_i) = z(A) + s - i`）。 -/
lemma count0_aligned_block_pred_pow (b A s i : ℕ) (hb : 2 ≤ b) (hA : 1 ≤ A) (his : i ≤ s) :
    (Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 =
      (Nat.digits b A).count 0 + s - i := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp only [pow_zero, Nat.sub_self, Nat.add_zero, Nat.sub_zero]
    rw [Nat.mul_comm A (b ^ s), Nat.digits_base_pow_mul (by omega) hA,
      List.count_append, List.count_replicate, Nat.add_comm]
    rfl
  · have hdig := digits_pow_sub_one b i hb
    have hlen : (Nat.digits b (b ^ i - 1)).length = i := by
      rw [hdig, List.length_replicate]
    have hne0 : (b - 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hcnt : (Nat.digits b (b ^ i - 1)).count 0 = 0 := by
      rw [hdig, List.count_replicate, hne0]
      rfl
    have hd := Nat.digits_append_zeroes_append_digits
        (b := b) (k := s - i) (m := A) (n := b ^ i - 1) (by omega) hA
    rw [hlen, show i + (s - i) = s by omega, Nat.add_comm (b ^ i - 1), Nat.mul_comm (b ^ s)] at hd
    rw [← hd, List.count_append, List.count_append, hcnt, List.count_replicate,
      show (if (0 == 0) = true then s - i else 0) = s - i from rfl,
      Nat.zero_add, Nat.add_comm (s - i)]
    omega

/-- (h) 对齐块引理：`2 ≤ b`、`1 ≤ s` 且 `3 * b ^ s < Len` 时，存在 `A ≥ 1` 使得
`[A * b ^ s, (A + 1) * b ^ s) ⊆ [X, X + Len)`，且对所有 `0 ≤ i ≤ s` 有
`(Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 = (Nat.digits b A).count 0 + s - i`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「对齐块引理」。 -/
lemma aligned_block_exists (b s X Len : ℕ) (hb : 2 ≤ b) (_hs : 1 ≤ s) (hLen : 3 * b ^ s < Len) :
    ∃ A : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      ∀ i ≤ s, (Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 =
        (Nat.digits b A).count 0 + s - i := by
  have hbs_pos : 0 < b ^ s := pow_pos (by omega) s
  let X' := max X (b ^ s)
  have hA1 : 1 ≤ X' / b ^ s + 1 := Nat.le_add_left 1 (X' / b ^ s)
  refine ⟨X' / b ^ s + 1, hA1, ?_, ?_, fun i hi => count0_aligned_block_pred_pow b _ s i hb hA1 hi⟩
  · have hmod := Nat.div_add_mod X' (b ^ s)
    have hrem : X' % b ^ s < b ^ s := Nat.mod_lt X' hbs_pos
    have hX : X ≤ X' := le_max_left X (b ^ s)
    have hmul : (X' / b ^ s + 1) * b ^ s = b ^ s * (X' / b ^ s) + b ^ s := by ring
    omega
  · have hmod : b ^ s * (X' / b ^ s) ≤ X' := Nat.mul_div_le X' (b ^ s)
    have hX'_le : X' ≤ X + b ^ s :=
      Nat.max_le.mpr ⟨Nat.le_add_right X (b ^ s), Nat.le_add_left (b ^ s) X⟩
    calc (X' / b ^ s + 1 + 1) * b ^ s
        = b ^ s * (X' / b ^ s) + 2 * b ^ s := by ring
      _ ≤ X' + 2 * b ^ s := Nat.add_le_add_right hmod _
      _ ≤ (X + b ^ s) + 2 * b ^ s := Nat.add_le_add_right hX'_le _
      _ = X + 3 * b ^ s := by ring
      _ ≤ X + Len := by omega

/-- (h) 对齐块推论：`2 ≤ b`、`2 ≤ M`、`1 ≤ s`、`s + 1 ≥ M`、`3 * b ^ s < Len` 时，
存在 `A ≥ 1` 使块 `[A * b ^ s, (A + 1) * b ^ s) ⊆ [X, X + Len)`，且对每个剩余 `ρ < M`
都存在块内偏移 `v < b ^ s` 使 `chi b 0 M (A * b ^ s + v) = ρ`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「对齐块引理」推论（命中每个模 `M` 剩余）。 -/
lemma aligned_block_hits_all_residues (b M s X Len : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hs : 1 ≤ s) (hMs : M ≤ s + 1) (hLen : 3 * b ^ s < Len) :
    ∃ A : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      ∀ ρ < M, ∃ v < b ^ s, chi b 0 M (A * b ^ s + v) = ρ := by
  obtain ⟨A, hA, hlo, hhi, hcnt⟩ := aligned_block_exists b s X Len hb hs hLen
  refine ⟨A, hA, hlo, hhi, fun ρ hρ => ?_⟩
  set z0 := (Nat.digits b A).count 0
  obtain ⟨k, hk⟩ := exists_add_mod_eq M z0 ρ hρ
  let r0 := k % M
  have hr0_lt : r0 < M := Nat.mod_lt k (by omega)
  have hr0_le : r0 ≤ s := by omega
  set i := s - r0
  have hi_le : i ≤ s := Nat.sub_le s r0
  refine ⟨b ^ i - 1, ?_, ?_⟩
  · have hpow_le : b ^ i ≤ b ^ s := Nat.pow_le_pow_right (by omega) hi_le
    have hpow_pos : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    omega
  · rw [chi_def, hcnt i hi_le]
    have hsub : z0 + s - i = z0 + r0 := by omega
    rw [hsub]
    dsimp only [r0]
    rw [Nat.add_mod_mod]
    exact hk

/-! ### (i) 可达性引理 -/

/-- (i) 可达性引理（存在性等价刻画，对任意模数 `m0 ≥ 1`，无需互素）：
给定 `res`、`a0 < m0`、`ℓ`、`u0`，存在 `e < b ^ ℓ` 使 `(res * b ^ ℓ + e) % m0 = a0` 且
`(res * b ^ ℓ + e) / m0 = u0`，当且仅当 `(u0 : ℤ) * m0 + a0 - res * (b : ℤ) ^ ℓ ∈ [0, (b : ℤ) ^ ℓ)`。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「可达性引理」。 -/
lemma reachability_iff (b m0 res a0 ℓ u0 : ℕ) (hm0 : 1 ≤ m0) (ha0 : a0 < m0) :
    (∃ e < b ^ ℓ, (res * b ^ ℓ + e) % m0 = a0 ∧ (res * b ^ ℓ + e) / m0 = u0) ↔
      ((0 : ℤ) ≤ (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ ∧
       (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ < (b : ℤ) ^ ℓ) := by
  constructor
  · rintro ⟨e, he, hmod, hdiv⟩
    have hdm := Nat.div_add_mod (res * b ^ ℓ + e) m0
    rw [hdiv, hmod] at hdm
    have hdmz : ((m0 * u0 + a0 : ℕ) : ℤ) = ((res * b ^ ℓ + e : ℕ) : ℤ) := congrArg Nat.cast hdm
    push_cast at hdmz
    have hcomm : (u0 : ℤ) * (m0 : ℤ) = (m0 : ℤ) * (u0 : ℤ) := mul_comm _ _
    have hez : (e : ℤ) < (b : ℤ) ^ ℓ := by exact_mod_cast he
    omega
  · rintro ⟨hlo, hhi⟩
    have hlo' : res * b ^ ℓ ≤ u0 * m0 + a0 := by
      exact_mod_cast (show (res : ℤ) * (b : ℤ) ^ ℓ ≤ (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) by omega)
    have hhi' : u0 * m0 + a0 < res * b ^ ℓ + b ^ ℓ := by
      exact_mod_cast
        (show (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) < (res : ℤ) * (b : ℤ) ^ ℓ + (b : ℤ) ^ ℓ by omega)
    refine ⟨(u0 * m0 + a0) - res * b ^ ℓ, by omega, ?_, ?_⟩
    · have heq : res * b ^ ℓ + ((u0 * m0 + a0) - res * b ^ ℓ) = a0 + m0 * u0 := by ring_nf; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
    · have heq : res * b ^ ℓ + ((u0 * m0 + a0) - res * b ^ ℓ) = a0 + m0 * u0 := by ring_nf; omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha0, Nat.zero_add]

/-- (i) 可达性引理（唯一性）：满足 `(res * b ^ ℓ + e) % m0 = a0` 且
`(res * b ^ ℓ + e) / m0 = u0` 的 `e` 唯一。
纸面出处：`.scratch/r30-general-m/proof.md` 第 3.1 节「可达性引理」。 -/
lemma reachability_unique (b m0 res a0 ℓ u0 e₁ e₂ : ℕ)
    (hmod₁ : (res * b ^ ℓ + e₁) % m0 = a0) (hdiv₁ : (res * b ^ ℓ + e₁) / m0 = u0)
    (hmod₂ : (res * b ^ ℓ + e₂) % m0 = a0) (hdiv₂ : (res * b ^ ℓ + e₂) / m0 = u0) :
    e₁ = e₂ := by
  have h1 := Nat.div_add_mod (res * b ^ ℓ + e₁) m0
  have h2 := Nat.div_add_mod (res * b ^ ℓ + e₂) m0
  rw [hdiv₁, hmod₁] at h1
  rw [hdiv₂, hmod₂] at h2
  omega

end EJC28P12
