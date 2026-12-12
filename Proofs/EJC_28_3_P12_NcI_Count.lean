import Proofs.EJC_28_3_P12_NcI_Bridge
import Proofs.PPGen_Window
import Proofs.PPGen_Count
import Mathlib.Tactic
import Proofs.EJC_28_3_P12_NcI_CountAux

/-!
# r32 NcI 计数：`genGW` 逐层展开（proof.md §3–§5）

主体路线（proof.md §108–112 的 `ψ` 表示式）：
`genPsi` 在数字 presenter 下满足
`genPsi b k β W α (δI ..) t = fun g => t + ([α = c1] * [W.L + g = c0] : ZMod M)`
（`c0 = c % Q1`、`c1 = c / Q1`、`Q1 = b / B`；`α * Q1 + W.L + g < b` 故为一位数字）。
逐层 `genNBeta` 由 `genLabels` 的 cardinality 直接计数：
- β 非接受层：`β ∈ D` 时 `2M`，否则 `M`（§3）；
- 接受层 `βr`：`βr ∉ D` 时 `M + 1`，`βr ∈ D` 时 `2M` 或 `2M + 1`（§4）。

D 的刻画（§5）与 `epsI` 增量（§4）拆为下列引理；计数链最终组装为
`count_genGW`。各引理转调 `EJC_28_3_P12_NcI_CountAux` 中的证明。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EJC28P12

open PermSC
open PPSpec
open scoped Pointwise

open GroupSC

/-- 窗口函数 `ψ` 的一位表示（§2–§3 起点，proof.md L108–112）：
`α * Q1 + (W.L + g.val) < b` 时 `genPsi .. g = t + [α=c1]·[W.L+g=c0]`。
难度 M。纸面 §2 L108–112。 -/
lemma psi_eq_add (b c M k β α : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b)
    (hβ : β < K1 k b) (hα : α < A1 k b) (t : ZMod M)
    (W : PPSpec.Window b k β) (hW : W.Complete)
    (g : Fin (W.U - W.L)) (hglt : α * PPSpec.Q1 k b + (W.L + g.val) < b)
    (hgQ : W.L + g.val < b / bPart b k) :
    genPsi b k β W α (δI b c M) t g =
      t + (if α = c / (b / bPart b k) ∧ W.L + g.val = c % (b / bPart b k)
        then (1 : ZMod M) else 0) :=
  psi_eq_add_aux b c M k β α hb hk hB t W g hglt hgQ

/-- 非接受层计数：`β ≠ a0 % K0` 时 `genNBeta = if β ∈ D then 2M else M`。
纸面 §3 (L165–167)。难度 M（枚举 ψ 两族、不带接受位）。 -/
lemma nbeta_nonacc (b c M R k r β : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hB : bPart b k ∣ b) (hB2 : 2 ≤ bPart b k)
    [NeZero M] (hr : r < k) (hβ : β < k / bPart b k) (hne : β ≠ r % (k / bPart b k)) :
    genNBeta b k β (by omega : 0 < b) (δI b c M) {(R : ZMod M)} r =
      if β ∈ dSetI b c k then 2 * M else M :=
  nbeta_nonacc_aux b c M R k r β hb hc hM hk hB hB2 hβ hne

/-- D 非空且 `|D| ≤ 2`（c0 端点三支，§5 L299–327）。难度 L。 -/
lemma dSetI_card_le_two (b c k : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    (dSetI b c k).card ≤ 2 ∧ (dSetI b c k).Nonempty :=
  dSetI_card_le_two_aux b c k hb hc0 hc hk hbk hgcd hB

/-- 接受层 `βr ∈ D`、`B ≥ 3`、`αr ≠ c1` 时多 1（§4 L207–209）。难度 M。 -/
lemma nbeta_acc_D_ge3 (b c M R k r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hB : bPart b k ∣ b)
    [NeZero M] (hr : r < k) (hβrD : r % (k / bPart b k) ∈ dSetI b c k)
    (hB3 : 3 ≤ bPart b k) (hne1 : r / (k / bPart b k) ≠ c / (b / bPart b k)) :
    genNBeta b k (r % (k / bPart b k)) (by omega : 0 < b) (δI b c M)
      {(R : ZMod M)} r = 2 * M + 1 := by
  have hB2 : 2 ≤ bPart b k := by omega
  rw [acc_total_card b c M R k r hb hc hM hk hB hB2 hr, if_pos hβrD,
    if_pos ⟨hB3, hne1⟩]

/-- 接受层其余两支（统一形）：`βr ∉ D` 时 `M + 1`；`βr ∈ D` 且非
`B ≥ 3 ∧ αr ≠ c1` 支时 `2M`（§4 L224–226）。与 `nbeta_acc_D_ge3` 合起来即
`(if βr ∈ D then 2M else M) + epsI b c k r`；本条只断前二支。
难度 M。 -/
lemma nbeta_acc_rest (b c M R k r : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hB : bPart b k ∣ b) (hB2 : 2 ≤ bPart b k)
    [NeZero M] (hr : r < k)
    (hnotge3 : ¬ (r % (k / bPart b k) ∈ dSetI b c k ∧ 3 ≤ bPart b k ∧
      r / (k / bPart b k) ≠ c / (b / bPart b k))) :
    genNBeta b k (r % (k / bPart b k)) (by omega : 0 < b) (δI b c M)
        {(R : ZMod M)} r =
      if r % (k / bPart b k) ∈ dSetI b c k then 2 * M else M + 1 := by
  rw [acc_total_card b c M R k r hb hc hM hk hB hB2 hr]
  by_cases hDin : r % (k / bPart b k) ∈ dSetI b c k
  · rw [if_pos hDin, if_pos hDin, if_neg (fun hh => hnotge3 ⟨hDin, hh.1, hh.2⟩)]
  · rw [if_neg hDin, if_neg hDin]

/-- `genGW` 计数总装：`genGW b k _ (δI ..) F a0 = M * (K0 + |D|) + epsI b c k a0`。
纸面 §4 求和段（L228–234）+ §3 非接受层。难度 L（`Finset.sum` 分拆 + 上三支）。
注：`epsI` 的两条件析取即 §4 汇总：`βr ∉ D` 恒 +1 支与
`βr ∈ D ∧ B ≥ 3 ∧ αr ≠ c1` 支在右端折叠为 `epsI`。 -/
lemma count_genGW (b c M R k a0 : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) [NeZero M] (ha0 : a0 < k) :
    genGW b k (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0 =
      M * (k / bPart b k + (dSetI b c k).card) + epsI b c k a0 := by
  classical
  have hB2 : 2 ≤ bPart b k := one_lt_bPart_of_gcd b k hb hk hgcd
  have hK1 : K1 k b = k / bPart b k := K1_eq b k hb hk hB
  set K0 := k / bPart b k with hK0def
  set βr := a0 % K0 with hβrdef
  have hK0pos : 0 < K0 := by
    obtain ⟨-, -, -, -, -, -, -, hpos⟩ := ncI_params b k hb hk hB
    exact hpos
  have hβrlt : βr < K0 := Nat.mod_lt a0 hK0pos
  -- genGW = ∑ β∈range K1, nβ；拆 βr 项，其余用 nbeta_nonacc
  have hacc : genNBeta b k βr (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0 =
      if βr ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ a0 / K0 ≠ c / (b / bPart b k) then 2 * M + 1 else 2 * M)
      else M + 1 :=
    acc_total_card b c M R k a0 hb hc hM hk hB hB2 ha0
  have hsum : genGW b k (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0 =
      (∑ β ∈ Finset.range K0, if β ∈ dSetI b c k then 2 * M else M) - (if βr ∈ dSetI b c k then 2 * M else M) +
        genNBeta b k βr (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0 := by
    unfold genGW
    rw [hK1]
    have hsplit : ∀ β ∈ Finset.range K0, β ≠ βr →
        genNBeta b k β (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0 =
          if β ∈ dSetI b c k then 2 * M else M := by
      intro β hβmem hne
      have hβlt : β < K0 := Finset.mem_range.mp hβmem
      exact nbeta_nonacc_aux b c M R k a0 β hb hc hM hk hB hB2 hβlt hne
    have hsplit_sum := Finset.add_sum_erase (Finset.range K0)
      (fun β => genNBeta b k β (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0)
      (Finset.mem_range.mpr hβrlt)
    rw [← hsplit_sum, ← Finset.sdiff_singleton_eq_erase]
    have hdiff : (∑ β ∈ Finset.range K0 \ {βr},
          genNBeta b k β (by omega : 0 < b) (δI b c M) {(R : ZMod M)} a0) =
        ∑ β ∈ Finset.range K0 \ {βr}, (if β ∈ dSetI b c k then 2 * M else M) := by
      apply Finset.sum_congr rfl
      intro β hβmem
      obtain ⟨hmem, hneβ⟩ := Finset.mem_sdiff.mp hβmem
      exact hsplit β hmem (by simpa using hneβ)
    rw [hdiff]
    have hfull : (∑ β ∈ Finset.range K0, (if β ∈ dSetI b c k then 2 * M else M)) =
        (∑ β ∈ Finset.range K0 \ {βr}, (if β ∈ dSetI b c k then 2 * M else M)) +
          (if βr ∈ dSetI b c k then 2 * M else M) := by
      have h2 := Finset.add_sum_erase (Finset.range K0)
        (fun β => if β ∈ dSetI b c k then 2 * M else M) (Finset.mem_range.mpr hβrlt)
      have h2' : (if βr ∈ dSetI b c k then 2 * M else M) +
          (∑ β ∈ (Finset.range K0).erase βr, if β ∈ dSetI b c k then 2 * M else M) =
          ∑ β ∈ Finset.range K0, (if β ∈ dSetI b c k then 2 * M else M) := h2
      rw [Finset.sdiff_singleton_eq_erase]
      omega
    omega
  rw [hsum, hacc]
  have hsumD : (∑ β ∈ Finset.range K0, (if β ∈ dSetI b c k then 2 * M else M)) =
      M * K0 + M * (dSetI b c k).card := by
    rw [Finset.sum_ite]
    have hsub : dSetI b c k ⊆ Finset.range K0 := by
      intro β hβmem
      have hβlt : β < K0 := ((mem_dSetI_iff b c k β).mp hβmem).1
      exact Finset.mem_range.mpr hβlt
    rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hfil1 : (Finset.range K0).filter (fun β => β ∈ dSetI b c k) = dSetI b c k := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · intro h2
        exact ⟨Finset.mem_range.mp (hsub h2), h2⟩
    have hfil2 : (Finset.range K0).filter (fun β => β ∉ dSetI b c k) =
        Finset.range K0 \ dSetI b c k := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    rw [hfil1, hfil2, Finset.card_sdiff, Finset.card_range,
      Finset.inter_eq_left.mpr hsub]
    have hcardle : (dSetI b c k).card ≤ K0 := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    have hexp : (dSetI b c k).card * (2 * M) = (dSetI b c k).card * M + (dSetI b c k).card * M := by ring
    have hexp2 : (K0 - (dSetI b c k).card) * M + (dSetI b c k).card * M = K0 * M := by
      rw [Nat.sub_mul]
      have h1 : (dSetI b c k).card * M ≤ K0 * M := Nat.mul_le_mul_right M hcardle
      omega
    have hcomm : M * K0 = K0 * M := by ring
    have hcomm2 : M * (dSetI b c k).card = (dSetI b c k).card * M := by ring
    omega
  rw [hsumD]
  -- epsI 展开三支与 hacc 折叠
  have heps : epsI b c k a0 =
      if a0 % (k / bPart b k) ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 1 else 0)
      else 1 := by
    unfold epsI
    by_cases hDin : a0 % (k / bPart b k) ∈ dSetI b c k
    · rw [if_pos hDin]
      by_cases hge : 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k)
      · rw [if_pos hge, if_pos (Or.inr ⟨hge.2, hge.1⟩)]
      · rw [if_neg hge, if_neg (fun hh => by
          rcases hh with h1 | ⟨h2, h3⟩
          · exact h1 hDin
          · exact hge ⟨h3, h2⟩)]
    · rw [if_neg hDin, if_pos (Or.inl hDin)]
  rw [heps]
  have hexpRHS : M * (k / bPart b k + (dSetI b c k).card) = M * K0 + M * (dSetI b c k).card := by ring
  have hexpRHS2 : M * (K0 + (dSetI b c k).card) = M * K0 + M * (dSetI b c k).card := by ring
  have hK0eq2 : K0 = k / bPart b k := rfl
  have hMpos : 0 < M := by omega
  by_cases hDin : a0 % (k / bPart b k) ∈ dSetI b c k
  · have hDin' : βr ∈ dSetI b c k := hDin
    have hw : (if βr ∈ dSetI b c k then 2 * M else M) = 2 * M := if_pos hDin'
    rw [hw]
    by_cases hge : 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k)
    · have haccr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
          (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 2 * M + 1 else 2 * M) else M + 1) = 2 * M + 1 := by
        rw [if_pos hDin, if_pos hge]
      have hepsr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
          (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 1 else 0) else 1) = 1 := by
        rw [if_pos hDin, if_pos hge]
      rw [haccr, hepsr]
      have hcardpos : 0 < (dSetI b c k).card := Finset.card_pos.mpr ⟨βr, hDin'⟩
      have hS : 2 * M ≤ M * K0 + M * (dSetI b c k).card := by
        have e1 : M * 1 ≤ M * K0 := Nat.mul_le_mul_left M hK0pos
        have e2 : M * 1 ≤ M * (dSetI b c k).card := Nat.mul_le_mul_left M hcardpos
        omega
      omega
    · have haccr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
          (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 2 * M + 1 else 2 * M) else M + 1) = 2 * M := by
        rw [if_pos hDin, if_neg hge]
      have hepsr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
          (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 1 else 0) else 1) = 0 := by
        rw [if_pos hDin, if_neg hge]
      rw [haccr, hepsr]
      have hcardpos : 0 < (dSetI b c k).card := Finset.card_pos.mpr ⟨βr, hDin'⟩
      have hS : 2 * M ≤ M * K0 + M * (dSetI b c k).card := by
        have e1 : M * 1 ≤ M * K0 := Nat.mul_le_mul_left M hK0pos
        have e2 : M * 1 ≤ M * (dSetI b c k).card := Nat.mul_le_mul_left M hcardpos
        omega
      omega
  · have hDin' : βr ∉ dSetI b c k := hDin
    have hw : (if βr ∈ dSetI b c k then 2 * M else M) = M := if_neg hDin'
    rw [hw]
    have haccr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 2 * M + 1 else 2 * M) else M + 1) = M + 1 := if_neg hDin
    have hepsr : (if a0 % (k / bPart b k) ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ a0 / (k / bPart b k) ≠ c / (b / bPart b k) then 1 else 0) else 1) = 1 := if_neg hDin
    rw [haccr, hepsr]
    have hS : M ≤ M * K0 + M * (dSetI b c k).card := by
      have e1 : M * 1 ≤ M * K0 := Nat.mul_le_mul_left M hK0pos
      omega
    omega

end EJC28P12
