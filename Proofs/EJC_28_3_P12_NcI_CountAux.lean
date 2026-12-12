import Proofs.EJC_28_3_P12_NcI_Bridge
import Proofs.PPGen_Window
import Proofs.PPGen_Count
import Mathlib.Tactic

/-!
# NcI_Count 的辅助引理

为 `EJC_28_3_P12_NcI_Count` 的六条引理提供中间件：
窗口端点、ψ 的闭式、层标签集的显式描述与基数计数。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EJC28P12

open PermSC
open PPSpec
open GroupSC
open scoped Pointwise

/-! ## 参数系 -/

/-- 参数系打包：`B = bPart b k` 时 `A1 = B`、`K1 = K0`、`Q1 = b / B`，
`b = Q1 * B`、`k = K0 * B`、`gcd(K0, b) = 1`（与 `Q1PSpec` 的商同名消歧）。 -/
lemma ncI_params (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    A1 k b = bPart b k ∧ K1 k b = k / bPart b k ∧ PPSpec.Q1 k b = b / bPart b k ∧
      b = (b / bPart b k) * bPart b k ∧ k = (k / bPart b k) * bPart b k ∧
      Nat.Coprime (k / bPart b k) b ∧ 0 < bPart b k ∧ 0 < k / bPart b k := by
  obtain ⟨hBdvd, hBcop, -⟩ := bPart_spec b k hb hk
  have hBpos : 0 < bPart b k := by
    rcases Nat.eq_zero_or_pos (bPart b k) with h0 | hpos
    · obtain ⟨m, hm⟩ := hBdvd
      rw [h0, zero_mul] at hm
      exact absurd hm.symm (Ne.symm hk.ne')
    · exact hpos
  refine ⟨A1_eq_bPart b k hb hk hB, K1_eq b k hb hk hB, Q1PSpec_eq b k hb hk hB,
    (Nat.div_mul_cancel hB).symm,
    by rw [mul_comm]; exact (Nat.mul_div_cancel' hBdvd).symm, hBcop, hBpos,
    Nat.div_pos (Nat.le_of_dvd hk hBdvd) hBpos⟩

/-! ## 窗口端点 -/

/-- `gd b k β 0 = β * b / k`（定义展开）。 -/
lemma gd_zero (b k β : ℕ) : gd b k β 0 = β * b / k := by
  unfold gd; simp

/-- `gd b k β (b-1) = (β * b + b - 1) / k`（`b ≥ 1`）。 -/
lemma gd_last (b k β : ℕ) (hb : 0 < b) :
    gd b k β (b - 1) = (β * b + b - 1) / k := by
  unfold gd; congr 1; omega

/-- `genWindowL = β * b / k`。 -/
lemma genWindowL_eq (b k β : ℕ) (hb : 0 < b) (hk : 0 < k) :
    genWindowL b k β hb = β * b / k := by
  have h0mem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.2 hb
  apply le_antisymm
  · have h := Finset.inf'_le (fun d => gd b k β d) h0mem
    rwa [gd_zero] at h
  · unfold genWindowL
    obtain ⟨dmin, hdmin, hdeq⟩ :=
      Finset.exists_mem_eq_inf' (s := Finset.range b) ⟨0, h0mem⟩ (fun d => gd b k β d)
    rw [hdeq]
    have hmono : gd b k β 0 ≤ gd b k β dmin :=
      gd_mono (Nat.zero_le dmin)
    rwa [gd_zero] at hmono

/-- `genWindowU = (β * b + b - 1) / k + 1`。 -/
lemma genWindowU_eq (b k β : ℕ) (hb : 0 < b) :
    genWindowU b k β hb = (β * b + b - 1) / k + 1 := by
  unfold genWindowU
  have hsup : (Finset.range b).sup' ⟨0, Finset.mem_range.2 hb⟩ (fun d => gd b k β d)
      = gd b k β (b - 1) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro d hd
      exact gd_mono (by have := Finset.mem_range.1 hd; omega)
    · exact Finset.le_sup' _ (Finset.mem_range.2 (by omega))
  rw [hsup, gd_last b k β hb]

/-! ## ψ 的闭式 -/

/-- `α * Q1 + n = c`（`n < Q1`）当且仅当 `α = c / Q1 ∧ n = c % Q1`。 -/
lemma digit_eq_iff {Q1 α n c : ℕ} (hQ : 0 < Q1) (hn : n < Q1) :
    α * Q1 + n = c ↔ α = c / Q1 ∧ n = c % Q1 := by
  constructor
  · intro h
    have h1 : α = c / Q1 := by
      have hd := congrArg (· / Q1) h
      have he : α * Q1 + n = Q1 * α + n := by ring
      rw [he, Nat.mul_add_div hQ, Nat.div_eq_of_lt hn, add_zero] at hd
      exact hd
    have h2 : n = c % Q1 := by
      have hm := congrArg (· % Q1) h
      rw [show α * Q1 + n = α * Q1 + n from rfl,
        Nat.mul_add_mod_of_lt hn] at hm
      exact hm
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    conv_rhs => rw [← Nat.div_add_mod c Q1]
    rw [← h1, ← h2, mul_comm]

/-- `psi_eq_add`：窗口函数 ψ 的一位闭式（`α * Q1 + (L + g) < b` 时一位数字判断）。 -/
lemma psi_eq_add_aux (b c M k β α : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b)
    (t : ZMod M) (W : PPSpec.Window b k β) (g : Fin (W.U - W.L))
    (hglt : α * PPSpec.Q1 k b + (W.L + g.val) < b)
    (hgQ : W.L + g.val < b / bPart b k) :
    genPsi b k β W α (δI b c M) t g =
      t + (if α = c / (b / bPart b k) ∧ W.L + g.val = c % (b / bPart b k)
        then (1 : ZMod M) else 0) := by
  have hQpos : 0 < b / bPart b k := by
    obtain ⟨-, -, -, -, -, -, hBpos, -⟩ := ncI_params b k hb hk hB
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hQ1eq : PPSpec.Q1 k b = b / bPart b k := Q1PSpec_eq b k hb hk hB
  unfold genPsi windowOffset
  rw [δI_apply, hQ1eq]
  congr 1
  have harg : α * (b / bPart b k) + W.L + g.val = α * (b / bPart b k) + (W.L + g.val) := by ring
  rw [harg]
  by_cases h : α * (b / bPart b k) + (W.L + g.val) = c
  · have hiff := (digit_eq_iff hQpos hgQ).mp h
    rw [if_pos h, if_pos hiff]
  · rw [if_neg h]
    by_cases hcond : α = c / (b / bPart b k) ∧ W.L + g.val = c % (b / bPart b k)
    · exact (h ((digit_eq_iff hQpos hgQ).mpr hcond)).elim
    · rw [if_neg hcond]

/-! ## 窗口与 dSetI 的接口 -/

/-- `β ∈ dSetI b c k` 的刻画：`β < K0`、`c0 ∈ [L, U)` 且窗口宽 `≥ 2`
（即 `genWindow` 下 `L < U - 1`）。 -/
lemma mem_dSetI_iff (b c k β : ℕ) :
    β ∈ dSetI b c k ↔ β < k / bPart b k ∧
      β * b / k ≤ c % (b / bPart b k) ∧ c % (b / bPart b k) ≤ (β * b + b - 1) / k ∧
      β * b / k < (β * b + b - 1) / k := by
  unfold dSetI
  simp only [Finset.mem_filter, Finset.mem_range]

/-- 窗口端点（`genWindow` 的 `L/U` 展开）。 -/
lemma genWindow_LU (b k β : ℕ) (hb : 0 < b) (hk : 0 < k) :
    (genWindow b k β hb).L = β * b / k ∧
      (genWindow b k β hb).U = (β * b + b - 1) / k + 1 :=
  ⟨genWindowL_eq b k β hb hk, genWindowU_eq b k β hb⟩

/-- 窗口内任一点 `< Q1PSpec`（`β < K1` 时；`gd_lt_genWindow` + Complete）。 -/
lemma window_lt_Q1 (b k β : ℕ) (hb : 0 < b) (hk : 0 < k) (hβ : β < K1 k b)
    (g : Fin ((genWindow b k β hb).U - (genWindow b k β hb).L)) :
    (genWindow b k β hb).L + g.val < PPSpec.Q1 k b := by
  have hmem : (genWindow b k β hb).L + g.val ∈
      Finset.Ico (genWindow b k β hb).L (genWindow b k β hb).U := by
    rw [Finset.mem_Ico]
    have hg := g.isLt
    omega
  obtain ⟨d, hd, hgd⟩ := (genWindow_complete (β := β) hb hk _).mp hmem
  have hlt : gd b k β d < PPSpec.Q1 k b :=
    gd_lt_genWindow hk hβ hd
  rw [hgd] at hlt
  exact hlt

/-- `α * Q1 + (W.L + g.val) < b`（`α < A1`、`β < K1`、`W = genWindow`）。 -/
lemma digit_lt_b (b k β α : ℕ) (hb : 0 < b) (hk : 0 < k)
    (hβ : β < K1 k b) (hα : α < A1 k b)
    (g : Fin ((genWindow b k β hb).U - (genWindow b k β hb).L)) :
    α * PPSpec.Q1 k b + ((genWindow b k β hb).L + g.val) < b := by
  have hdvd_b : A1 k b ∣ b := Nat.gcd_dvd_right k b
  have hb_eq : b = PPSpec.Q1 k b * A1 k b := (Nat.div_mul_cancel hdvd_b).symm
  have hltQ : (genWindow b k β hb).L + g.val < PPSpec.Q1 k b :=
    window_lt_Q1 b k β hb hk hβ g
  have h1 : α * PPSpec.Q1 k b + ((genWindow b k β hb).L + g.val)
      < (α + 1) * PPSpec.Q1 k b := by
    rw [add_mul, one_mul]; omega
  have h2 : (α + 1) * PPSpec.Q1 k b ≤ A1 k b * PPSpec.Q1 k b :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : A1 k b * PPSpec.Q1 k b = b := by rw [mul_comm]; exact hb_eq.symm
  omega

/-! ## ψ 的两种形态 -/

/-- ψ 的两种形态函数：`s = false` 时常值，`s = true` 时在 `c0` 处跳 +1。 -/
def psiFun {b k β : ℕ} (W : PPSpec.Window b k β) (c0 : ℕ) (t : ZMod M) (s : Bool) :
    Fin (W.U - W.L) → ZMod M :=
  fun g => t + (if s = true ∧ W.L + g.val = c0 then (1 : ZMod M) else 0)

/-- `s = false` 的 ψ 是常值函数。 -/
lemma psiFun_false {b k β M c0 : ℕ} (W : PPSpec.Window b k β) (t : ZMod M) :
    psiFun W c0 t false = fun _ => t := by
  funext g
  simp [psiFun]

/-- `s = true`、`c0 ∈ [L, U)`、`M ≥ 2` 时 ψ 是跳跃函数（非常值）。 -/
lemma psiFun_true_ne_const {b k β M c0 : ℕ} (hM : 2 ≤ M) (W : PPSpec.Window b k β)
    (t : ZMod M) (hc0 : W.L ≤ c0 ∧ c0 < W.U) :
    psiFun W c0 t true ≠ fun _ => t := by
  intro h
  obtain ⟨hc0L, hc0U⟩ := hc0
  have hlt : c0 - W.L < W.U - W.L := by omega
  set hg : Fin (W.U - W.L) := ⟨c0 - W.L, hlt⟩ with hgdef
  have hgeq : W.L + hg.val = c0 := by
    have hv : hg.val = c0 - W.L := rfl
    rw [hv]
    exact Nat.add_sub_cancel' hc0L
  have h2 := congrFun h hg
  simp only [psiFun] at h2
  have hcond : True ∧ W.L + hg.val = c0 := ⟨trivial, hgeq⟩
  rw [if_pos hcond] at h2
  have h1 : (1 : ZMod M) ≠ 0 := by
    haveI : NeZero M := ⟨by omega⟩
    intro hh
    have hcast : ((1 : ℕ) : ZMod M) = ((0 : ℕ) : ZMod M) := by simpa using hh
    have hmod : (1 : ℕ) % M = (0 : ℕ) % M :=
      (ZMod.natCast_eq_natCast_iff' 1 0 M).mp hcast
    have h1m : (1 : ℕ) % M = 1 := Nat.mod_eq_of_lt (by omega)
    have h0m : (0 : ℕ) % M = 0 := Nat.zero_mod M
    omega
  exact h1 (by simpa using h2)

/-- 常值函数相等推出高度相等。 -/
lemma constFun_inj {b k β M : ℕ} (W : PPSpec.Window b k β) {t t' : ZMod M}
    (h : (fun _ : Fin (W.U - W.L) => t) = (fun _ : Fin (W.U - W.L) => t')) : t = t' := by
  have h0 : (0 : ℕ) < W.U - W.L := Nat.sub_pos_of_lt W.L_lt_U
  exact congrFun h ⟨0, h0⟩

/-! ## 层标签集刻画 -/

/-- `genPsi` 的闭式：`genPsi .. α t = psiFun W c0 t (decide (α = c1))`。 -/
lemma genPsi_eq_psiFun (b c M k β α : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b)
    (hβ : β < K1 k b) (hα : α < A1 k b) (t : ZMod M) :
    genPsi b k β (genWindow b k β (by omega : 0 < b)) α (δI b c M) t =
      psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) t
        (decide (α = c / (b / bPart b k))) := by
  funext g
  have hlt : α * PPSpec.Q1 k b +
      ((genWindow b k β (by omega : 0 < b)).L + g.val) < b :=
    digit_lt_b b k β α (by omega) hk hβ hα g
  have hQ : (genWindow b k β (by omega : 0 < b)).L + g.val < b / bPart b k := by
    have h := window_lt_Q1 b k β (by omega) hk hβ g
    rwa [Q1PSpec_eq b k hb hk hB] at h
  rw [psi_eq_add_aux b c M k β α hb hk hB t _ g hlt hQ]
  simp only [psiFun]
  by_cases hαc : α = c / (b / bPart b k)
  · have hdec : decide (α = c / (b / bPart b k)) = true := by simp [hαc]
    rw [hdec]
    by_cases hgc : (genWindow b k β (by omega : 0 < b)).L + g.val = c % (b / bPart b k)
    · rw [if_pos ⟨hαc, hgc⟩, if_pos ⟨hdec.symm ▸ rfl, hgc⟩]
    · rw [if_neg (fun h => hgc h.2), if_neg (fun h => hgc h.2)]
  · have hdec : decide (α = c / (b / bPart b k)) = false := by simp [hαc]
    rw [hdec]
    have h1 : ¬ (α = c / (b / bPart b k) ∧ (genWindow b k β (by omega : 0 < b)).L + g.val = c % (b / bPart b k)) :=
      fun h => hαc h.1
    have h2 : ¬ ((false : Bool) = true ∧ (genWindow b k β (by omega : 0 < b)).L + g.val = c % (b / bPart b k)) :=
      fun h => by simp at h
    by_cases hgc : (genWindow b k β (by omega : 0 < b)).L + g.val = c % (b / bPart b k)
    · rw [if_neg h1, if_neg h2]
    · rw [if_neg h1, if_neg (fun h => hgc h.2)]

/-- 接受位真值：`genAcceptBit .. = decide (α * K1 + β = r ∧ t = R)`。 -/
lemma genAcceptBit_eq (b M k β α r : ℕ) (R : ℕ) (t : ZMod M) :
    genAcceptBit k b r β α {(R : ZMod M)} t =
      decide (α * K1 k b + β = r ∧ t = (R : ZMod M)) := by
  unfold genAcceptBit
  congr 1

/-- 非接受层 `β ≠ r % K1` 时所有标签接受位为 `false`。 -/
lemma genLabels_bit_false (b c M R k r β : ℕ) [NeZero M] (hb : 0 < b) (hk : 0 < k)
    (hB : bPart b k ∣ b) (hβ : β < K1 k b) (hne : β ≠ r % K1 k b) :
    ∀ l ∈ genLabels b k β (genWindow b k β hb) (δI b c M) {(R : ZMod M)} r,
      l.2 = false := by
  classical
  intro l hl
  simp only [genLabels, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and] at hl
  obtain ⟨⟨α, t⟩, hα, rfl⟩ := hl
  rw [genAcceptBit_eq]
  simp only [decide_eq_false_iff_not]
  rintro ⟨hacc, -⟩
  apply hne
  have hmod := congrArg (· % K1 k b) hacc
  have hmul : (α * K1 k b + β) % K1 k b = β := by
    rw [mul_comm α (K1 k b), add_comm (K1 k b * α) β, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hβ]
  rw [hmul] at hmod
  exact hmod

/-! ## 计数核心 -/

/-- `psiFun .. true ≠ psiFun .. false`（M ≥ 2、c0 在窗内、窗宽 ≥ 2 时）。 -/
lemma psiFun_true_ne_false {b k β M c0 : ℕ} (hM : 2 ≤ M) (W : PPSpec.Window b k β)
    (t t' : ZMod M) (hc0 : W.L ≤ c0 ∧ c0 < W.U) (hwid : 2 ≤ W.U - W.L) :
    psiFun W c0 t true ≠ psiFun W c0 t' false := by
  intro h
  rw [psiFun_false] at h
  obtain ⟨hc0L, hc0U⟩ := hc0
  have hne0 : (1 : ZMod M) ≠ 0 := by
    haveI : NeZero M := ⟨by omega⟩
    intro hh
    have hcast : ((1 : ℕ) : ZMod M) = ((0 : ℕ) : ZMod M) := by simpa using hh
    have hmod : (1 : ℕ) % M = (0 : ℕ) % M :=
      (ZMod.natCast_eq_natCast_iff' 1 0 M).mp hcast
    have h1m : (1 : ℕ) % M = 1 := Nat.mod_eq_of_lt (by omega)
    have h0m : (0 : ℕ) % M = 0 := Nat.zero_mod M
    omega
  have hlt1 : c0 - W.L < W.U - W.L := by omega
  set g1 : Fin (W.U - W.L) := ⟨c0 - W.L, hlt1⟩ with hg1
  have hv1 : g1.val = c0 - W.L := rfl
  have h1 : W.L + g1.val = c0 := by rw [hv1]; exact Nat.add_sub_cancel' hc0L
  have hex : ∃ j : ℕ, j < W.U - W.L ∧ W.L + j ≠ c0 := by
    by_cases hL : W.L = c0
    · exact ⟨W.U - 1 - W.L, by omega, by omega⟩
    · exact ⟨0, by omega, by simp [hL]⟩
  obtain ⟨j, hj, hjne⟩ := hex
  set g2 : Fin (W.U - W.L) := ⟨j, hj⟩ with hg2
  have ha := congrFun h g1
  have hb := congrFun h g2
  simp only [psiFun] at ha hb
  have hp : (True ∧ W.L + g1.val = c0) := ⟨trivial, h1⟩
  have hn : ¬ (True ∧ W.L + g2.val = c0) := fun hh => hjne hh.2
  rw [if_pos hp] at ha
  rw [if_neg hn] at hb
  simp only [add_zero] at hb
  -- ha : t + 1 = t', hb : t = t'
  have hcontra : t + 1 = t := by rw [ha, hb]
  have h1z : (1 : ZMod M) = 0 := by
    have := add_left_cancel (a := t) (b := 1) (c := 0) (by rw [hcontra]; simp)
    exact this
  exact hne0 h1z

/-- 同形态等式推出高度等式（true 形态：取 c0 处与他点；需窗宽 ≥ 2）。 -/
lemma psiFun_true_inj {b k β M c0 : ℕ} (hM : 2 ≤ M) (W : PPSpec.Window b k β)
    (t t' : ZMod M) (hc0 : W.L ≤ c0 ∧ c0 < W.U) (hwid : 2 ≤ W.U - W.L)
    (h : psiFun W c0 t true = psiFun W c0 t' true) : t = t' := by
  obtain ⟨hc0L, hc0U⟩ := hc0
  have hlt1 : c0 - W.L < W.U - W.L := by omega
  set g1 : Fin (W.U - W.L) := ⟨c0 - W.L, hlt1⟩ with hg1
  have hv1 : g1.val = c0 - W.L := rfl
  have h1 : W.L + g1.val = c0 := by rw [hv1]; exact Nat.add_sub_cancel' hc0L
  have hex : ∃ j : ℕ, j < W.U - W.L ∧ W.L + j ≠ c0 := by
    by_cases hL : W.L = c0
    · exact ⟨W.U - 1 - W.L, by omega, by omega⟩
    · exact ⟨0, by omega, by simp [hL]⟩
  obtain ⟨j, hj, hjne⟩ := hex
  set g2 : Fin (W.U - W.L) := ⟨j, hj⟩ with hg2
  have ha := congrFun h g1
  have hb := congrFun h g2
  simp only [psiFun] at ha hb
  have hp : (True ∧ W.L + g1.val = c0) := ⟨trivial, h1⟩
  have hn : ¬ (True ∧ W.L + g2.val = c0) := fun hh => hjne hh.2
  rw [if_pos hp] at ha
  rw [if_neg hn] at hb
  simp only [add_zero] at hb
  exact hb

/--  在 t 上的单射（false 形态无条件，true 形态需宽与 c0）。 -/
lemma psiFun_false_inj {b k β M c0 : ℕ} (W : PPSpec.Window b k β) {t t' : ZMod M}
    (h : psiFun W c0 t false = psiFun W c0 t' false) : t = t' := by
  rw [psiFun_false, psiFun_false] at h
  exact constFun_inj W h

/-- 像基数核心：把 (t,s) 像拆为 false 族与 true 族两像之并，
按 β∈D 与否分别计数。 -/
lemma psi_image_card (b c M k β : ℕ) [NeZero M] (hb : 2 ≤ b) (hk : 0 < k)
    (hB : bPart b k ∣ b) (hβ : β < K1 k b) (hB2 : 2 ≤ bPart b k) (hM : 2 ≤ M)
    (hc : c < b) :
    (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
      (fun z : ZMod M × Bool =>
        psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) z.1 z.2)).card =
      if β ∈ dSetI b c k then 2 * M else M := by
  classical
  set W := genWindow b k β (by omega : 0 < b) with hWdef
  set c0 := c % (b / bPart b k) with hc0def
  have hWin : (genWindow b k β (by omega : 0 < b)).L = β * b / k ∧
      (genWindow b k β (by omega : 0 < b)).U = (β * b + b - 1) / k + 1 :=
    genWindow_LU b k β (by omega) hk
  have hc1lt : c / (b / bPart b k) < A1 k b := by
    obtain ⟨hA1, -, -, -, -, -, hBpos, -⟩ := ncI_params b k hb hk hB
    have hQpos : 0 < b / bPart b k :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    rw [hA1, Nat.div_lt_iff_lt_mul hQpos]
    have h3 : (b / bPart b k) * bPart b k = b := Nat.div_mul_cancel hB
    have hclt : c < b := hc
    have hmul : bPart b k * (b / bPart b k) = b := by rw [mul_comm]; exact h3
    omega
  -- false 族像 = 常值函数集，card = M
  have hfalse : (Finset.univ.image (fun t : ZMod M => (fun _ : Fin (W.U - W.L) => t))).card = M := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => constFun_inj W hxy), Finset.card_univ]
    simp [Nat.card_eq_fintype_card]
  by_cases hDin : β ∈ dSetI b c k
  · -- β ∈ D：c0 在窗内且宽 ≥ 2
    have hmem := (mem_dSetI_iff b c k β).mp hDin
    obtain ⟨hβlt, hlo, hhi, hlt⟩ := hmem
    have hc0in : W.L ≤ c0 ∧ c0 < W.U := by rw [hWin.1, hWin.2]; omega
    have hwid : 2 ≤ W.U - W.L := by rw [hWin.1, hWin.2]; omega
    rw [if_pos hDin]
    -- 全像 = false像 ∪ true像，交为空，card = M + M
    have hunion : ((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => psiFun W c0 z.1 z.2)
        = (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false)) ∪
          (Finset.univ.image (fun t : ZMod M => psiFun W c0 t true)) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨t, s⟩, -, rfl⟩
        rcases s with _ | _
        · exact Or.inl ⟨t, rfl⟩
        · exact Or.inr ⟨t, rfl⟩
      · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
        · exact ⟨(t, false), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨(t, true), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    rw [hunion]
    have hdisj : Disjoint (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false))
        (Finset.univ.image (fun t : ZMod M => psiFun W c0 t true)) := by
      rw [Finset.disjoint_left]
      intro f hf hg
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨t', -, hcontra⟩ := Finset.mem_image.mp hg
      exact psiFun_true_ne_false hM W t' t hc0in hwid hcontra
    rw [Finset.card_union_of_disjoint hdisj]
    have hfc : (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false)).card = M := by
      have : (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false))
          = Finset.univ.image (fun t : ZMod M => (fun _ : Fin (W.U - W.L) => t)) := by
        congr 1
        funext t
        rw [psiFun_false]
      rw [this]; exact hfalse
    have htc : (Finset.univ.image (fun t : ZMod M => psiFun W c0 t true)).card = M := by
      rw [Finset.card_image_of_injective _ (fun x y hxy => psiFun_true_inj hM W x y hc0in hwid hxy),
        Finset.card_univ]
      simp [Nat.card_eq_fintype_card]
    rw [hfc, htc]
    ring
  · -- β ∉ D：true 像 ⊆ false 像（或相等），全像 = false像，card = M
    rw [if_neg hDin]
    have hunion : ((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => psiFun W c0 z.1 z.2)
        = Finset.univ.image (fun t : ZMod M => psiFun W c0 t false) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨t, s⟩, -, rfl⟩
        rcases s with _ | _
        · exact ⟨t, rfl⟩
        · -- true 形态在 β∉D 时落回常值族：c0∉窗或窗宽1
          -- 由 hDin 与 mem_dSetI_iff：或 c0<W.L 或 W.U≤c0 或 L=U-1 且 c0=L
          have hnot := fun hh => hDin ((mem_dSetI_iff b c k β).mpr hh)
          -- 情形分析（β∉D 的三支）给对应高度 t' 使 psiFun true t = const t'
          by_cases hc0L : W.L ≤ c0 ∧ c0 < W.U
          · -- c0 在窗内但 β∉D ⇒ 窗宽 =1 且 c0 = L
            have hmem := (mem_dSetI_iff b c k β)
            obtain ⟨hLU1, hLU2⟩ := hWin
            have hwid1 : W.U - W.L = 1 := by
              by_contra hw
              apply hDin
              rw [mem_dSetI_iff]
              have hK : K1 k b = k / bPart b k := K1_eq b k hb hk hB
              have hβlt : β < k / bPart b k := by omega
              have hlo : β * b / k ≤ c % (b / bPart b k) := by
                have := hc0L.1
                rwa [hLU1] at this
              have hhi : c % (b / bPart b k) ≤ (β * b + b - 1) / k := by
                have := hc0L.2
                rw [hLU2] at this
                omega
              have hlt : β * b / k < (β * b + b - 1) / k := by
                have h1 : W.L = β * b / k := hLU1
                have h2 : W.U = (β * b + b - 1) / k + 1 := hLU2
                omega
              exact ⟨hβlt, hlo, hhi, hlt⟩
            refine ⟨t + 1, ?_⟩
            rw [psiFun_false]
            funext g
            simp only [psiFun]
            by_cases hg : W.L + g.val = c0
            · have hp : (True ∧ W.L + g.val = c0) := ⟨trivial, hg⟩
              rw [if_pos hp]
            · have hp : ¬ (True ∧ W.L + g.val = c0) := fun hh => hg hh.2
              rw [if_neg hp]
              -- 窗宽1 时 g.val=0, L+g=L=c0, 与 hg 矛盾
              have hgle : g.val < 1 := by omega
              have hg0 : g.val = 0 := by omega
              rw [hg0] at hg
              simp only [add_zero] at hg
              exfalso; apply hg
              -- c0 = L 由窗宽1与 hc0L
              omega
          · -- c0 不在窗内：true 形态 = const t
            refine ⟨t, ?_⟩
            rw [psiFun_false]
            funext g
            simp only [psiFun]
            have hn : ¬ (True ∧ W.L + g.val = c0) := by
              intro hh
              have hle : W.L ≤ c0 := by omega
              have hlt : c0 < W.U := by omega
              exact hc0L ⟨hle, hlt⟩
            rw [if_neg hn]
            simp
      · rintro ⟨t, -, rfl⟩
        exact ⟨(t, false), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    rw [hunion]
    have hfc : (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false)).card = M := by
      have heq : (Finset.univ.image (fun t : ZMod M => psiFun W c0 t false))
          = Finset.univ.image (fun t : ZMod M => (fun _ : Fin (W.U - W.L) => t)) := by
        congr 1
        funext t
        rw [psiFun_false]
      rw [heq]; exact hfalse
    exact hfc

/-! ## genNBeta 计数：非接受层与接受层 -/

/-- 非接受层标签集：`genLabels` 只含位 false 的 `(psiFun t s, false)`，
其中 `s = decide (α = c1)`，α 跑 `range A1`；向量化为 `(t, s)` 像。 -/
lemma genLabels_nonacc2 (b c M R k r β : ℕ) [NeZero M] (hb : 2 ≤ b) (hc : c < b) (hk : 0 < k)
    (hB : bPart b k ∣ b) (hβ : β < K1 k b) (hne : β ≠ r % K1 k b)
    (hB2 : 2 ≤ bPart b k) :
    genLabels b k β (genWindow b k β (by omega : 0 < b)) (δI b c M) {(R : ZMod M)} r =
      ((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool =>
          (psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) z.1 z.2, false)) := by
  classical
  ext l
  simp only [genLabels, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨α, t⟩, hα, rfl⟩
    have hα' : α < A1 k b := (Finset.mem_product.mp hα).1 |> Finset.mem_range.mp
    refine ⟨(t, decide (α = c / (b / bPart b k))), ?_, ?_⟩
    · apply Finset.mem_product.2
      exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [genPsi_eq_psiFun b c M k β α hb hk hB hβ hα' t]
      have hbit : genAcceptBit k b r β α {(R : ZMod M)} t = false := by
        rw [genAcceptBit_eq]
        simp only [decide_eq_false_iff_not]
        rintro ⟨hacc, -⟩
        apply hne
        have hmod := congrArg (· % K1 k b) hacc
        have hmul : (α * K1 k b + β) % K1 k b = β := by
          rw [mul_comm α (K1 k b), add_comm (K1 k b * α) β, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hβ]
        rw [hmul] at hmod
        exact hmod
      simp [hbit]
  · rintro ⟨⟨t, s⟩, -, rfl⟩
    obtain ⟨hA1, -, -, -, -, -, hBpos, -⟩ := ncI_params b k hb hk hB
    have hQpos : 0 < b / bPart b k :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have hcA : c / (b / bPart b k) < A1 k b := by
      rw [hA1, Nat.div_lt_iff_lt_mul hQpos]
      have h3 : (b / bPart b k) * bPart b k = b := Nat.div_mul_cancel hB
      have hmul : bPart b k * (b / bPart b k) = b := by rw [mul_comm]; exact h3
      have hclt : c < b := hc
      omega
    obtain ⟨α, hαlt, hαs⟩ : ∃ α, α < A1 k b ∧ decide (α = c / (b / bPart b k)) = s := by
      have hA1B : A1 k b = bPart b k := hA1
      rcases s with _ | _
      · by_cases hc1 : c / (b / bPart b k) = 0
        · refine ⟨1, by rw [hA1B]; omega, ?_⟩
          simp [hc1]
        · refine ⟨0, by rw [hA1B]; omega, ?_⟩
          rw [decide_eq_false_iff_not]
          exact fun hh => hc1 hh.symm
      · exact ⟨c / (b / bPart b k), hcA, by simp⟩
    refine ⟨(α, t), ?_, ?_⟩
    · have hmem : (α, t) ∈ (Finset.range (A1 k b)).product
          (@Finset.univ (ZMod M) (Fintype.ofFinite (ZMod M))) := by
        apply Finset.mem_product.2
        exact ⟨Finset.mem_range.2 hαlt, @Finset.mem_univ (ZMod M) (Fintype.ofFinite (ZMod M)) t⟩
      exact hmem
    rw [genPsi_eq_psiFun b c M k β α hb hk hB hβ hαlt t, hαs]
    have hbit : genAcceptBit k b r β α {(R : ZMod M)} t = false := by
      rw [genAcceptBit_eq]
      simp only [decide_eq_false_iff_not]
      rintro ⟨hacc, -⟩
      apply hne
      have hmod := congrArg (· % K1 k b) hacc
      have hmul : (α * K1 k b + β) % K1 k b = β := by
        rw [mul_comm α (K1 k b), add_comm (K1 k b * α) β, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hβ]
      rw [hmul] at hmod
      exact hmod
    simp [hbit]

/-- 非接受层计数 β∉D / β∈D。 -/
lemma nbeta_nonacc_aux (b c M R k r β : ℕ) [NeZero M] (hb : 2 ≤ b) (hc : c < b)
    (hM : 2 ≤ M) (hk : 0 < k) (hB : bPart b k ∣ b) (hB2 : 2 ≤ bPart b k)
    (hβ : β < k / bPart b k) (hne : β ≠ r % (k / bPart b k)) :
    genNBeta b k β (by omega : 0 < b) (δI b c M) {(R : ZMod M)} r =
      if β ∈ dSetI b c k then 2 * M else M := by
  classical
  have hK1 : K1 k b = k / bPart b k := K1_eq b k hb hk hB
  have hβK : β < K1 k b := by rw [hK1]; exact hβ
  have hneK : β ≠ r % K1 k b := by rw [hK1]; exact hne
  rw [genNBeta_eq_card_genLabels,
    genLabels_nonacc2 b c M R k r β hb hc hk hB hβK hneK hB2]
  -- card of image of (t,s) ↦ (psiFun t s, false) = card of psiFun image
  have hinj : Function.Injective (fun z : ZMod M × Bool =>
      (psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) z.1 z.2, false)) ∨ True := Or.inr trivial
  -- 用 Prod 像基数：|(psi, false)| = |psi 像|，以 image_image
  have heq : ((Finset.univ : Finset (ZMod M)).product Finset.univ).image
      (fun z : ZMod M × Bool =>
        (psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) z.1 z.2, false))
      = (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool =>
          psiFun (genWindow b k β (by omega : 0 < b)) (c % (b / bPart b k)) z.1 z.2)).image
        (fun f => (f, false)) := by
    rw [Finset.image_image]
    rfl
  rw [heq, Finset.card_image_of_injective]
  · exact psi_image_card b c M k β hb hk hB hβK hB2 hM hc
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1


/-! ## 接受层计数 -/

/-- 接受分解参数。 -/
lemma acc_params (b k r : ℕ) (hk : 0 < k) (hB : bPart b k ∣ b) (hb : 2 ≤ b)
    (hr : r < k) :
    r / (k / bPart b k) < bPart b k ∧ r % (k / bPart b k) < k / bPart b k ∧
      (r / (k / bPart b k)) * (k / bPart b k) + r % (k / bPart b k) = r := by
  obtain ⟨-, -, -, -, hkK, -, -, hK0pos⟩ := ncI_params b k hb hk hB
  have hdivmod : (r / (k / bPart b k)) * (k / bPart b k) + r % (k / bPart b k) = r := by
    have h := Nat.div_add_mod r (k / bPart b k)
    have hcomm : (k / bPart b k) * (r / (k / bPart b k)) = (r / (k / bPart b k)) * (k / bPart b k) := by ring
    omega
  refine ⟨?_, Nat.mod_lt r hK0pos, hdivmod⟩
  by_contra hge
  push Not at hge
  have h3 : (bPart b k) * (k / bPart b k) ≤ (r / (k / bPart b k)) * (k / bPart b k) :=
    Nat.mul_le_mul_right _ hge
  have hk2 : k = (k / bPart b k) * bPart b k := hkK
  have hcomm : (k / bPart b k) * bPart b k = bPart b k * (k / bPart b k) := by ring
  omega

/-- 接受位刻画。 -/
lemma acc_bit_iff (b M k r R βr αr α : ℕ) [NeZero M] (hK0pos : 0 < k / bPart b k)
    (hK1 : K1 k b = k / bPart b k)
    (hβr : βr = r % (k / bPart b k)) (hαr : αr = r / (k / bPart b k))
    (hdecomp : αr * (k / bPart b k) + βr = r) (t : ZMod M) :
    genAcceptBit k b r βr α {(R : ZMod M)} t = true ↔ α = αr ∧ t = (R : ZMod M) := by
  rw [genAcceptBit_eq, hK1, decide_eq_true_eq]
  constructor
  · rintro ⟨hacc, ht⟩
    have h2 : α * (k / bPart b k) = αr * (k / bPart b k) := by
      have e1 : α * (k / bPart b k) + βr = r := hacc
      omega
    exact ⟨Nat.mul_right_cancel hK0pos h2, ht⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hdecomp, rfl⟩


/-- 接受层标签集分解：`genLabels`（βr 层）= 位 0 像 ∪ {(ψacc, true)}，两部分不交。 -/
lemma acc_split (b c M R k r : ℕ) [NeZero M] (hb : 2 ≤ b) (hk : 0 < k)
    (hB : bPart b k ∣ b) (hr : r < k) :
    genLabels b k (r % (k / bPart b k))
        (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b)) (δI b c M) {(R : ZMod M)} r =
      ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = r / (k / bPart b k) ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (genPsi b k (r % (k / bPart b k))
          (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b)) z.1 (δI b c M) z.2, false))) ∪
      {(genPsi b k (r % (k / bPart b k))
          (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b))
          (r / (k / bPart b k)) (δI b c M) (R : ZMod M), true)} := by
  classical
  have hK1 : K1 k b = k / bPart b k := K1_eq b k hb hk hB
  obtain ⟨hαrltB, hβrltK0, hdecomp⟩ := acc_params b k r hk hB hb hr
  obtain ⟨hA1, -, -, -, -, -, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  have hβrlt : r % (k / bPart b k) < K1 k b := by rw [hK1]; exact hβrltK0
  have hαrlt : r / (k / bPart b k) < A1 k b := by rw [hA1]; exact hαrltB
  ext l
  simp only [genLabels, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨α, t⟩, hαmem, rfl⟩
    have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hαmem).1
    by_cases hacc : α = r / (k / bPart b k) ∧ t = (R : ZMod M)
    · right
      obtain ⟨rfl, rfl⟩ := hacc
      have hbit : genAcceptBit k b r (r % (k / bPart b k)) (r / (k / bPart b k))
          {(R : ZMod M)} (R : ZMod M) = true := by
        rw [acc_bit_iff b M k r R (r % (k / bPart b k)) (r / (k / bPart b k))
          (r / (k / bPart b k)) hK0pos hK1 rfl rfl hdecomp]
        exact ⟨rfl, rfl⟩
      rw [hbit]
    · left
      have hbit : genAcceptBit k b r (r % (k / bPart b k)) α {(R : ZMod M)} t = false := by
        rw [Bool.eq_false_iff]
        intro ht
        have hiff := (acc_bit_iff b M k r R (r % (k / bPart b k)) (r / (k / bPart b k)) α
          hK0pos hK1 rfl rfl hdecomp t).mp ht
        exact hacc hiff
      refine ⟨(α, t), Finset.mem_filter.2 ⟨?_, hacc⟩, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 hα, Finset.mem_univ _⟩
      · simp [hbit]
  · rintro (⟨⟨α, t⟩, hfilt, rfl⟩ | hpair)
    · obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hfilt
      have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      have hbit : genAcceptBit k b r (r % (k / bPart b k)) α {(R : ZMod M)} t = false := by
        rw [Bool.eq_false_iff]
        intro ht
        have hiff := (acc_bit_iff b M k r R (r % (k / bPart b k)) (r / (k / bPart b k)) α
          hK0pos hK1 rfl rfl hdecomp t).mp ht
        exact hnot hiff
      refine ⟨(α, t), Finset.mem_product.2 ⟨Finset.mem_range.2 hα,
        @Finset.mem_univ (ZMod M) (Fintype.ofFinite (ZMod M)) t⟩, ?_⟩
      simp [hbit]
    · have hl1 : l.1 = genPsi b k (r % (k / bPart b k))
          (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b))
          (r / (k / bPart b k)) (δI b c M) (R : ZMod M) := congrArg Prod.fst hpair
      have hl2 : l.2 = true := congrArg Prod.snd hpair
      refine ⟨(r / (k / bPart b k), (R : ZMod M)),
        Finset.mem_product.2 ⟨Finset.mem_range.2 hαrlt,
          @Finset.mem_univ (ZMod M) (Fintype.ofFinite (ZMod M)) ((R : ZMod M))⟩, ?_⟩
      have hbit : genAcceptBit k b r (r % (k / bPart b k)) (r / (k / bPart b k))
          {(R : ZMod M)} (R : ZMod M) = true := by
        rw [acc_bit_iff b M k r R (r % (k / bPart b k)) (r / (k / bPart b k))
          (r / (k / bPart b k)) hK0pos hK1 rfl rfl hdecomp]
        exact ⟨rfl, rfl⟩
      rw [hbit, ← hl1, ← hl2]

/-- 位 0 像与位 1 单点集不交。 -/
lemma acc_split_disjoint (b c M R k r : ℕ) [NeZero M] (hb : 2 ≤ b) :
    Disjoint
      ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = r / (k / bPart b k) ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (genPsi b k (r % (k / bPart b k))
          (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b)) z.1 (δI b c M) z.2, false)))
      ({(genPsi b k (r % (k / bPart b k))
          (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b))
          (r / (k / bPart b k)) (δI b c M) (R : ZMod M), true)} : Finset _) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  obtain ⟨z0, -, hzx⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_singleton] at hx2
  have hf : x.2 = false := by
    have hsnd := congrArg Prod.snd hzx
    simpa using hsnd
  rw [hx2] at hf
  simp at hf


/-- t 在窗内唯一的点处：若窗宽 = 1 且 c0 在窗内，则 true 形态是常值 R+1。 -/
lemma psiFun_true_width1 {b k β M c0 : ℕ} (W : PPSpec.Window b k β) (t : ZMod M)
    (hc0 : W.L ≤ c0 ∧ c0 < W.U) (hwid : W.U - W.L = 1) :
    psiFun W c0 t true = fun _ => t + 1 := by
  funext g
  have hg0 : g.val = 0 := by omega
  have hL : W.L + g.val = c0 := by
    have h1 : W.U = W.L + 1 := by omega
    omega
  simp only [psiFun]
  rw [if_pos ⟨trivial, hL⟩]

/-- c0 不在窗内时 true 形态退化为常值 t。 -/
lemma psiFun_true_out {b k β M c0 : ℕ} (W : PPSpec.Window b k β) (t : ZMod M)
    (hout : ¬ (W.L ≤ c0 ∧ c0 < W.U)) :
    psiFun W c0 t true = fun _ => t := by
  funext g
  have hn : ¬ (True ∧ W.L + g.val = c0) := by
    rintro ⟨-, hh⟩
    exact hout ⟨by omega, by omega⟩
  simp only [psiFun]
  rw [if_neg hn]
  simp

/-- 位 0 像基数：删接受点后 (genPsi,false) 像的 card。
按纸面 §4：βr∉D 时 M（位0集满 ψ 集）；βr∈D 且非 ge3 时 2M-1；
βr∈D 且 ge3 时 2M。 -/
lemma acc_bit0_card (b c M R k r : ℕ) [NeZero M] (hb : 2 ≤ b) (hc : c < b)
    (hM : 2 ≤ M) (hk : 0 < k) (hB : bPart b k ∣ b) (hB2 : 2 ≤ bPart b k)
    (hr : r < k) :
    ((((Finset.range (A1 k b)).product Finset.univ).filter
      (fun z : ℕ × ZMod M => ¬ (z.1 = r / (k / bPart b k) ∧ z.2 = (R : ZMod M)))).image
      (fun z : ℕ × ZMod M => (genPsi b k (r % (k / bPart b k))
        (genWindow b k (r % (k / bPart b k)) (by omega : 0 < b)) z.1 (δI b c M) z.2, false))).card =
      if r % (k / bPart b k) ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ r / (k / bPart b k) ≠ c / (b / bPart b k) then 2 * M else 2 * M - 1)
      else M := by
  classical
  -- 参数
  have hK1 : K1 k b = k / bPart b k := K1_eq b k hb hk hB
  obtain ⟨hαrltB, hβrltK0, hdecomp⟩ := acc_params b k r hk hB hb hr
  obtain ⟨hA1, -, -, -, -, -, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  set βr := r % (k / bPart b k) with hβrdef
  set αr := r / (k / bPart b k) with hαrdef
  set c1 := c / (b / bPart b k) with hc1def
  set W := genWindow b k βr (by omega : 0 < b) with hWdef
  set c0 := c % (b / bPart b k) with hc0def
  have hβrlt : βr < K1 k b := by rw [hK1]; exact hβrltK0
  have hαrlt : αr < A1 k b := by rw [hA1]; exact hαrltB
  have hc1lt : c1 < A1 k b := by
    rw [hA1, Nat.div_lt_iff_lt_mul (Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos)]
    have h3 : (b / bPart b k) * bPart b k = b := Nat.div_mul_cancel hB
    have hmul : bPart b k * (b / bPart b k) = b := by rw [mul_comm]; exact h3
    omega
  -- 位0像 = psiFun (t,s) 像去掉接受点对应 ψ 的位0版（用 genLabels_nonacc2 同法转换，接受点已删）
  -- 先把 genPsi 换成 psiFun
  have hconv : ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (genPsi b k βr W z.1 (δI b c M) z.2, false)))
      = ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨α, t⟩, ⟨hmem, hnot⟩, rfl⟩
      have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      refine ⟨(α, t), ⟨hmem, hnot⟩, ?_⟩
      rw [genPsi_eq_psiFun b c M k βr α hb hk hB hβrlt hα t]
    · rintro ⟨⟨α, t⟩, ⟨hmem, hnot⟩, rfl⟩
      have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      refine ⟨(α, t), ⟨hmem, hnot⟩, ?_⟩
      rw [genPsi_eq_psiFun b c M k βr α hb hk hB hβrlt hα t]
  rw [hconv]
  -- (α,t) ↦ psiFun t (decide(α=c1)) 的像 = (t,s) 像（s 两值可达，B≥2），删点只影响至多一个 (αr,R) 对应 ψ
  have hfull : ((Finset.range (A1 k b)).product Finset.univ).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))
      = (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨α, t⟩, hα, hfx⟩
      exact ⟨(t, decide (α = c1)), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hfx⟩
    · rintro ⟨⟨t, s⟩, -, hfx⟩
      obtain ⟨α, hαlt, hαs⟩ : ∃ α, α < A1 k b ∧ decide (α = c1) = s := by
        rcases s with _ | _
        · by_cases hc1z : c1 = 0
          · refine ⟨1, by rw [hA1]; omega, by simp [hc1z]⟩
          · refine ⟨0, by rw [hA1]; omega, by rw [decide_eq_false_iff_not]; exact fun hh => hc1z hh.symm⟩
        · exact ⟨c1, hc1lt, by simp⟩
      refine ⟨(α, t), Finset.mem_product.2 ⟨Finset.mem_range.2 hαlt, Finset.mem_univ _⟩, ?_⟩
      rw [← hfx, hαs]
  have hcard_full : (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))).card =
      if βr ∈ dSetI b c k then 2 * M else M := by
    have heq : (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
          (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false)))
        = ((((Finset.univ : Finset (ZMod M)).product Finset.univ).image
          (fun z : ZMod M × Bool => psiFun W c0 z.1 z.2)).image (fun f => (f, false))) := by
      rw [Finset.image_image]; rfl
    rw [heq, Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)]
    exact psi_image_card b c M k βr hb hk hB hβrlt hB2 hM hc
  -- 删点像 ⊆ 全像；差至多接受 ψ。按三支判定接受 ψ 是否有他点位0实现
  set ψacc : Fin (W.U - W.L) → ZMod M := psiFun W c0 (R : ZMod M) (decide (αr = c1)) with hψaccdef
  have hsub : ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false)))
      ⊆ (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) := by
    intro x hx
    obtain ⟨⟨α, t⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.2 ⟨(t, decide (α = c1)), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  have hmem_acc : (ψacc, false) ∈ (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) :=
    Finset.mem_image.2 ⟨((R : ZMod M), decide (αr = c1)), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  -- 关键：(ψacc,false) ∈ 位0像 ⟺ 存在 (α,t)≠(αr,R) 给同 ψ
  have hkey : (ψacc, false) ∈ ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false)))
      ↔ (βr ∉ dSetI b c k) ∨ (βr ∈ dSetI b c k ∧ 3 ≤ bPart b k ∧ αr ≠ c1) := by
    -- 窗口信息
    have hWin : W.L = βr * b / k ∧ W.U = (βr * b + b - 1) / k + 1 := genWindow_LU b k βr (by omega) hk
    have hc0in_iff : W.L ≤ c0 ∧ c0 < W.U ↔ βr * b / k ≤ c0 ∧ c0 ≤ (βr * b + b - 1) / k := by
      have e1 := hWin.1
      have e2 := hWin.2
      constructor
      · rintro ⟨h1, h2⟩
        rw [e1] at h1
        rw [e2] at h2
        omega
      · rintro ⟨h1, h2⟩
        rw [e1]
        rw [e2]
        omega
    have hwid_iff : ¬ (2 ≤ W.U - W.L) ↔ (βr * b + b - 1) / k = βr * b / k := by
      have e1 := hWin.1
      have e2 := hWin.2
      have hle : βr * b / k ≤ (βr * b + b - 1) / k :=
        Nat.div_le_div_right (by omega)
      constructor
      · intro hnot
        rw [e1, e2] at hnot
        omega
      · intro heq
        rw [e1, e2]
        omega
    -- ψacc 的两个形态高度：s_r = decide(αr=c1)
    -- (→) 有他点实现 ⇒ 同形态他高或异形态：逐支由 psiFun 单射推出
    constructor
    · intro hmem
      obtain ⟨⟨α, t⟩, hfilt, hfx⟩ := Finset.mem_image.mp hmem
      obtain ⟨hmemα, hnot⟩ := Finset.mem_filter.mp hfilt
      have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hmemα).1
      have hψeq : psiFun W c0 t (decide (α = c1)) = ψacc := by
        have := congrArg Prod.fst hfx
        simpa using this
      by_cases hDin2 : βr ∈ dSetI b c k
      · -- β∈D：c0 在窗内且宽≥2；两形态不交、同形态高度唯一 ⇒ α 形态须同、t=R ⇒ α=c1 且 αr=c1，或常值族第三α
        right
        obtain ⟨hβltD, hloD, hhiD, hltD⟩ := (mem_dSetI_iff b c k βr).mp hDin2
        have hc0in : W.L ≤ c0 ∧ c0 < W.U := by rw [hWin.1, hWin.2]; omega
        have hwid2 : 2 ≤ W.U - W.L := by rw [hWin.1, hWin.2]; omega
        -- 形态比较
        by_cases hαr_c1 : αr = c1
        · -- ψacc 是 true 形态 t=R；他点实现必 true 形态 t=R ⇒ α=c1=αr ∧ t=R，与 hnot 矛盾 ⇒ 此支不会发生，改为推出 False 后任意
          exfalso
          have hsαr : decide (αr = c1) = true := by simp [hαr_c1]
          have hsα : decide (α = c1) = true := by
            by_contra hne
            have hne2 : decide (α = c1) = false := by
              cases hdec : decide (α = c1) with
              | false => rfl
              | true => exact absurd hdec hne
            rw [hψaccdef, hsαr, hne2] at hψeq
            exact psiFun_true_ne_false hM W (R : ZMod M) t hc0in hwid2 hψeq.symm
          rw [hψaccdef, hsαr, hsα] at hψeq
          have htR : t = (R : ZMod M) := psiFun_true_inj hM W t (R : ZMod M) hc0in hwid2 hψeq
          have hαc1 : α = c1 := by simpa using hsα
          exact hnot ⟨by rw [hαc1, hαr_c1], htR⟩
        · -- αr≠c1：ψacc 常值 R；他点 α 须常值形态或（true 形态不可能）⇒ α≠c1；若 B=2 则 α 空间={c1,αr} 矛盾 ⇒ B≥3
          refine ⟨hDin2, ?_, hαr_c1⟩
          by_contra hBlt
          push Not at hBlt
          have hB2eq : bPart b k = 2 := by omega
          have hsαr : decide (αr = c1) = false := by simp [hαr_c1]
          have hsα : decide (α = c1) = false := by
            by_contra hne
            have hne2 : decide (α = c1) = true := by
              cases hdec : decide (α = c1) with
              | true => rfl
              | false => exact absurd hdec hne
            rw [hψaccdef, hsαr, hne2] at hψeq
            exact psiFun_true_ne_false hM W t (R : ZMod M) hc0in hwid2 hψeq
          have hαc1 : α ≠ c1 := by simpa using hsα
          have htR : t = (R : ZMod M) := by
            rw [hψaccdef, hsαr, hsα, psiFun_false, psiFun_false] at hψeq
            exact constFun_inj W hψeq
          -- α < A1 = B = 2，α≠c1，αr≠c1，c1<2，αr<2 ⇒ α=αr
          have hA1B : A1 k b = bPart b k := hA1
          have hαlt2 : α < 2 := by
            have e1 : A1 k b = 2 := by rw [hA1B]; exact hB2eq
            omega
          have hc1lt2 : c1 < 2 := by
            have e1 : A1 k b = 2 := by rw [hA1B]; exact hB2eq
            omega
          have hαrlt2 : αr < 2 := by
            have e1 : A1 k b = 2 := by rw [hA1B]; exact hB2eq
            omega
          have hαrne2 : αr ≠ c1 := by
            by_contra hh
            simp [hh] at hsαr
          have : α = αr := by
            have hαb : α < 2 := hαlt2
            have hαrb : αr < 2 := hαrlt2
            have hc1b : c1 < 2 := hc1lt2
            interval_cases α <;> interval_cases αr <;> interval_cases c1 <;> simp_all <;> omega
          exact hnot ⟨this, htR⟩
      · exact Or.inl hDin2
    · intro hbr
      rcases hbr with hnotin | ⟨hDin3, hB3, hαrne⟩
      · -- β∉D：取 α≠αr 的他点实现同 ψacc。分 αr=c1 与否。
        -- ψacc 形态退化：β∉D 时 psiFun true 在窗内至多常值。
        have hA1ge : 2 ≤ A1 k b := by rw [hA1]; exact hB2
        have hnotD : ¬ (βr * b / k ≤ c0 ∧ c0 ≤ (βr * b + b - 1) / k ∧ βr * b / k < (βr * b + b - 1) / k) := by
          intro hh
          apply hnotin
          rw [mem_dSetI_iff]
          exact ⟨hβrltK0, hh⟩
        by_cases hsαr : αr = c1
        · obtain ⟨αs, hαslt, hαss, hαsne⟩ : ∃ α, α < A1 k b ∧ decide (α = c1) = false ∧ α ≠ αr := by
            by_cases hαrz : αr = 0
            · refine ⟨1, by omega, ?_, by omega⟩
              rw [decide_eq_false_iff_not]
              intro hh
              omega
            · refine ⟨0, by omega, ?_, fun hh => hαrz hh.symm⟩
              rw [decide_eq_false_iff_not]
              intro hh
              apply hαrz
              rw [hsαr]
              exact hh.symm
          -- 高度：true R 在 β∉D 时 = 常值 (R + (c0 在窗内且宽1 ? 1 : 0))
          set hgt : ZMod M := (R : ZMod M) + (if W.L ≤ c0 ∧ c0 < W.U ∧ W.U - W.L = 1 then 1 else 0) with hhgtdef
          refine Finset.mem_image.2 ⟨(αs, hgt), ?_, ?_⟩
          · apply Finset.mem_filter.2
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hαslt, Finset.mem_univ _⟩, ?_⟩
            rintro ⟨h1, -⟩
            exact hαsne h1
          · have hψacc_eq : ψacc = fun _ => hgt := by
              rw [hψaccdef, hhgtdef]
              by_cases hin : W.L ≤ c0 ∧ c0 < W.U
              · have hw1 : W.U - W.L = 1 := by
                  by_contra hw
                  apply hnotD
                  have hin2 := hc0in_iff.mp hin
                  refine ⟨hin2.1, hin2.2, ?_⟩
                  have e1 := hWin.1
                  have e2 := hWin.2
                  omega
                rw [if_pos ⟨hin.1, hin.2, hw1⟩]
                have hdec : decide (αr = c1) = true := by simp [hsαr]
                rw [hdec]
                exact psiFun_true_width1 W (R : ZMod M) hin hw1
              · rw [if_neg (by intro hh; exact hin ⟨hh.1, hh.2.1⟩)]
                have hdec : decide (αr = c1) = true := by simp [hsαr]
                rw [hdec]
                rw [psiFun_true_out W (R : ZMod M) hin]
                simp
            rw [hψacc_eq, hαss, psiFun_false]
        · -- αr ≠ c1：ψacc 常值 R。取 αs≠αr；高度按 αs 形态调整（β∉D 时 true 形态退化为常值）。
          obtain ⟨αs, hαslt, hαsne⟩ : ∃ α, α < A1 k b ∧ α ≠ αr := by
            by_cases hαrz : αr = 0
            · exact ⟨1, by omega, by omega⟩
            · exact ⟨0, by omega, fun hh => hαrz hh.symm⟩
          have hψacc_const : ψacc = fun _ => (R : ZMod M) := by
            have hdec : decide (αr = c1) = false := by simp [hsαr]
            rw [hψaccdef, hdec, psiFun_false]
          -- 高度调整量：αs 为 true 形态且宽1在窗内时 true ts = const(ts+1)，余 const ts。
          set adj : ZMod M := (if decide (αs = c1) = true ∧ W.L ≤ c0 ∧ c0 < W.U ∧ W.U - W.L = 1 then 1 else 0) with hadjdef
          refine Finset.mem_image.2 ⟨(αs, (R : ZMod M) - adj), ?_, ?_⟩
          · apply Finset.mem_filter.2
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hαslt, Finset.mem_univ _⟩, ?_⟩
            rintro ⟨h1, -⟩
            exact hαsne h1
          · have hform : psiFun W c0 ((R : ZMod M) - adj) (decide (αs = c1)) = fun _ => (R : ZMod M) := by
              by_cases hsw : decide (αs = c1) = true ∧ W.L ≤ c0 ∧ c0 < W.U ∧ W.U - W.L = 1
              · have hadj : adj = 1 := by rw [hadjdef, if_pos hsw]
                rw [hadj, hsw.1]
                rw [psiFun_true_width1 W ((R : ZMod M) - 1) ⟨hsw.2.1, hsw.2.2.1⟩ hsw.2.2.2]
                funext g
                show (R : ZMod M) - 1 + 1 = (R : ZMod M)
                simp
              · by_cases hdec2 : decide (αs = c1) = false
                · rw [hdec2, psiFun_false]
                  have hadj : adj = 0 := by
                    rw [hadjdef, if_neg (by intro hh; rw [hdec2] at hh; exact Bool.false_ne_true hh.1)]
                  rw [hadj]
                  simp
                · have hdec2t : decide (αs = c1) = true := by
                    cases h : decide (αs = c1) with
                    | true => rfl
                    | false => exact absurd h hdec2
                  have hout : ¬ (W.L ≤ c0 ∧ c0 < W.U) ∨ ¬ (W.U - W.L = 1) := by
                    by_contra hh
                    push Not at hh
                    exact hsw ⟨hdec2t, hh.1.1, hh.1.2, hh.2⟩
                  have hadj : adj = 0 := by
                    rw [hadjdef, if_neg hsw]
                  rw [hadj, hdec2t]
                  simp only [sub_zero]
                  rcases hout with hout | hout
                  · rw [psiFun_true_out W (R : ZMod M) hout]
                  · -- 宽≠1 且 β∉D：c0 必不在窗内
                    have hnotD2 : ¬ (W.L ≤ c0 ∧ c0 < W.U) := by
                      intro hin
                      have hin2 := hc0in_iff.mp hin
                      have hle : βr * b / k ≤ (βr * b + b - 1) / k := Nat.div_le_div_right (by omega)
                      have hltD : βr * b / k < (βr * b + b - 1) / k := by
                        have e1 := hWin.1
                        have e2 := hWin.2
                        omega
                      exact hnotin ((mem_dSetI_iff b c k βr).mpr ⟨hβrltK0, hin2.1, hin2.2, hltD⟩)
                    rw [psiFun_true_out W (R : ZMod M) hnotD2]
            rw [hψacc_const, hform]
      · -- β∈D 且 B≥3 且 αr≠c1：取第三 α*∉{c1,αr}，高度 R，常值形态。
        obtain ⟨hβltD, hloD, hhiD, hltD⟩ : βr < k / bPart b k ∧ βr * b / k ≤ c0 ∧ c0 ≤ (βr * b + b - 1) / k ∧ βr * b / k < (βr * b + b - 1) / k :=
          (mem_dSetI_iff b c k βr).mp hDin3
        have hc0in : W.L ≤ c0 ∧ c0 < W.U := by
          have := hc0in_iff.mpr ⟨hloD, hhiD⟩
          exact this
        have hwid2 : 2 ≤ W.U - W.L := by
          have e1 := hWin.1
          have e2 := hWin.2
          omega
        obtain ⟨αs, hαslt, hαsne1, hαsne2, hαsdec⟩ : ∃ α, α < A1 k b ∧ α ≠ c1 ∧ α ≠ αr ∧ decide (α = c1) = false := by
          have hA1eqB : A1 k b = bPart b k := hA1
          have hc1B : c1 < bPart b k := by omega
          have hαrB : αr < bPart b k := hαrltB
          by_cases h0 : (0:ℕ) ≠ c1 ∧ (0:ℕ) ≠ αr
          · exact ⟨0, by omega, h0.1, h0.2, by rw [decide_eq_false_iff_not]; exact h0.1⟩
          · by_cases h1 : (1:ℕ) ≠ c1 ∧ (1:ℕ) ≠ αr
            · exact ⟨1, by omega, h1.1, h1.2, by rw [decide_eq_false_iff_not]; exact h1.1⟩
            · refine ⟨2, by omega, ?_, ?_, ?_⟩
              · omega
              · omega
              · rw [decide_eq_false_iff_not]
                omega
        refine Finset.mem_image.2 ⟨(αs, (R : ZMod M)), ?_, ?_⟩
        · apply Finset.mem_filter.2
          refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hαslt, Finset.mem_univ _⟩, ?_⟩
          rintro ⟨h1, -⟩
          exact hαsne2 h1
        · have hdec : decide (αr = c1) = false := by simp [hαrne]
          show (psiFun W c0 (R : ZMod M) (decide (αs = c1)), false) = (ψacc, false)
          simp only [hψaccdef, hdec, hαsdec, psiFun_false]
  -- 由 hkey 与 hsub/hmem_acc 得位0像 card：全像 card 减 (ψacc,false) 是否在位0像
  have hcard_eq : ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))).card =
      if (ψacc, false) ∈ ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false)))
      then (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))).card
      else (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
        (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))).card - 1 := by
    by_cases haccin : (ψacc, false) ∈ ((((Finset.range (A1 k b)).product Finset.univ).filter
        (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
        (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false)))
    · rw [if_pos haccin]
      -- 位0像 = 全像：任一 (t,s,false) 在全像中，均有 (α,t) 实现且 (α,t)≠(αr,R) 或同 ψ 他实现
      have hfull_eq : ((Finset.range (A1 k b)).product Finset.univ).image
            (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))
          = (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
            (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) := hfull
      have hsup : (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
            (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false)))
          ⊆ ((((Finset.range (A1 k b)).product Finset.univ).filter
            (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
            (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) := by
        rw [← hfull_eq]
        intro x hx
        obtain ⟨⟨α, t⟩, hαmem, rfl⟩ := Finset.mem_image.mp hx
        have hα : α < A1 k b := Finset.mem_range.mp (Finset.mem_product.mp hαmem).1
        by_cases hacc : α = αr ∧ t = (R : ZMod M)
        · obtain ⟨rfl, rfl⟩ := hacc
          exact haccin
        · exact Finset.mem_image.2 ⟨(α, t), Finset.mem_filter.2 ⟨hαmem, hacc⟩, rfl⟩
      have heq2 : ((((Finset.range (A1 k b)).product Finset.univ).filter (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) = (((Finset.univ : Finset (ZMod M)).product Finset.univ).image (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) := Finset.Subset.antisymm hsub hsup
      rw [heq2]
    · rw [if_neg haccin]
      -- 位0像 = 全像 \ {(ψacc,false)}
      have heq : ((((Finset.range (A1 k b)).product Finset.univ).filter
            (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
            (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false)))
          = (((Finset.univ : Finset (ZMod M)).product Finset.univ).image
            (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) \ {(ψacc, false)} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · intro hx
          exact ⟨hsub hx, fun hh => by rw [hh] at hx; exact haccin hx⟩
        · rintro ⟨hxfull, hxne⟩
          rw [← hfull] at hxfull
          obtain ⟨⟨α, t⟩, hαmem, rfl⟩ := Finset.mem_image.mp hxfull
          by_cases hacc : α = αr ∧ t = (R : ZMod M)
          · obtain ⟨rfl, rfl⟩ := hacc
            exfalso
            apply hxne
            rfl
          · exact Finset.mem_image.2 ⟨(α, t), Finset.mem_filter.2 ⟨hαmem, hacc⟩, rfl⟩
      rw [heq, Finset.card_sdiff]
      have hinter : ({(ψacc, false)} : Finset _) ∩ (((Finset.univ : Finset (ZMod M)).product Finset.univ).image (fun z : ZMod M × Bool => (psiFun W c0 z.1 z.2, false))) = {(ψacc, false)} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, -⟩; rfl
        · intro hh; rw [hh]; exact ⟨rfl, hmem_acc⟩
      rw [hinter, Finset.card_singleton]
  rw [hcard_eq, hcard_full]
  by_cases hDin3 : βr ∈ dSetI b c k
  · rw [if_pos hDin3, if_pos hDin3]
    by_cases hge3 : 3 ≤ bPart b k ∧ αr ≠ c1
    · rw [if_pos hge3]
      have haccin : (ψacc, false) ∈ ((((Finset.range (A1 k b)).product Finset.univ).filter
            (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
            (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) := by
        rw [hkey]
        exact Or.inr ⟨hDin3, hge3.1, hge3.2⟩
      rw [if_pos haccin]
    · rw [if_neg hge3]
      have haccin : (ψacc, false) ∉ ((((Finset.range (A1 k b)).product Finset.univ).filter
            (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
            (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) := by
        rw [hkey]
        rintro (h1 | ⟨-, hb3, hne3⟩)
        · exact h1 hDin3
        · exact hge3 ⟨hb3, hne3⟩
      rw [if_neg haccin]
  · rw [if_neg hDin3, if_neg hDin3]
    have haccin : (ψacc, false) ∈ ((((Finset.range (A1 k b)).product Finset.univ).filter
          (fun z : ℕ × ZMod M => ¬ (z.1 = αr ∧ z.2 = (R : ZMod M)))).image
          (fun z : ℕ × ZMod M => (psiFun W c0 z.2 (decide (z.1 = c1)), false))) := by
      rw [hkey]
      exact Or.inl hDin3
    rw [if_pos haccin]

/-- 接受层总计数：genNBeta βr = 位0像card + 1 = 三支值。 -/
lemma acc_total_card (b c M R k r : ℕ) [NeZero M] (hb : 2 ≤ b) (hc : c < b)
    (hM : 2 ≤ M) (hk : 0 < k) (hB : bPart b k ∣ b) (hB2 : 2 ≤ bPart b k)
    (hr : r < k) :
    genNBeta b k (r % (k / bPart b k)) (by omega : 0 < b) (δI b c M) {(R : ZMod M)} r =
      if r % (k / bPart b k) ∈ dSetI b c k then
        (if 3 ≤ bPart b k ∧ r / (k / bPart b k) ≠ c / (b / bPart b k) then 2 * M + 1 else 2 * M)
      else M + 1 := by
  classical
  have hsplit := acc_split b c M R k r hb hk hB hr
  have hdisj := acc_split_disjoint b c M R k r hb
  have hbit0 := acc_bit0_card b c M R k r hb hc hM hk hB hB2 hr
  unfold genNBeta
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hbit0]
  by_cases hDin : r % (k / bPart b k) ∈ dSetI b c k
  · rw [if_pos hDin, if_pos hDin]
    by_cases hge3 : 3 ≤ bPart b k ∧ r / (k / bPart b k) ≠ c / (b / bPart b k)
    · rw [if_pos hge3, if_pos hge3]
    · rw [if_neg hge3, if_neg hge3]
      have : 0 < M := by omega
      omega
  · rw [if_neg hDin, if_neg hDin]

/-- D 的整数不等式刻画：β∈D ⟺ β<K0 且 c0K0 < (β+1)Q1 且 βQ1 < (c0+1)K0 且 Lβ<Uβ。 -/
lemma mem_dSetI_int (b c k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    β ∈ dSetI b c k ↔ β < k / bPart b k ∧
      c % (b / bPart b k) * (k / bPart b k) < (β + 1) * (b / bPart b k) ∧
      β * (b / bPart b k) < (c % (b / bPart b k) + 1) * (k / bPart b k) ∧
      β * b / k < (β * b + b - 1) / k := by
  obtain ⟨-, -, -, hb_eq, hk_eq, hcopKb, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set Q1 := b / B with hQ1def
  set c0 := c % Q1 with hc0def
  have hBpos' : 0 < B := hBpos
  have hQ1pos : 0 < Q1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos'
  rw [mem_dSetI_iff]
  -- 乘以 B 的约分：(x)*B < (y)*B → x<y 用 Nat.lt_of_mul_lt_mul_right（无正性参数版）
  have hcancel : ∀ x y : ℕ, x * B < y * B → x < y := fun x y h => Nat.lt_of_mul_lt_mul_right h
  constructor
  · rintro ⟨hβ, hlo, hhi, hlt⟩
    refine ⟨hβ, ?_, ?_, hlt⟩
    · apply hcancel
      have e1 : (c0 * K0) * B = c0 * k := by rw [hk_eq]; ring
      have e2 : ((β + 1) * Q1) * B = (β + 1) * b := by rw [hb_eq]; ring
      rw [e1, e2]
      have h1 : c0 * k ≤ β * b + b - 1 := (Nat.le_div_iff_mul_le hk).mp hhi
      have hbb : 0 < b := by omega
      have hexp : (β + 1) * b = β * b + b := by ring
      omega
    · apply hcancel
      have e1 : (β * Q1) * B = β * b := by rw [hb_eq]; ring
      have e2 : ((c0 + 1) * K0) * B = (c0 + 1) * k := by rw [hk_eq]; ring
      rw [e1, e2]
      have h3 : β * b / k ≤ c0 := by
        have hc0eq : c0 = c % (b / bPart b k) := rfl
        rw [hc0eq]; exact hlo
      have h4 : β * b < (c0 + 1) * k := by
        have h5 := (Nat.div_le_iff_le_mul_add_pred hk).mp h3
        have hbb : 0 < b := by omega
        have hkk : 0 < k := hk
        have hexp : (c0 + 1) * k = c0 * k + k := by ring
        have hcomm : k * c0 = c0 * k := by ring
        omega
      exact h4
  · rintro ⟨hβ, hc1, hc2, hlt⟩
    refine ⟨hβ, ?_, ?_, hlt⟩
    · apply (Nat.div_le_iff_le_mul_add_pred hk).mpr
      have hc0eq : c0 = c % (b / bPart b k) := rfl
      rw [← hc0eq]
      have h1 : (β * Q1) * B < ((c0 + 1) * K0) * B :=
        Nat.mul_lt_mul_of_lt_of_le hc2 (le_refl _) hBpos'
      have e1 : (β * Q1) * B = β * b := by rw [hb_eq]; ring
      have e2 : ((c0 + 1) * K0) * B = (c0 + 1) * k := by rw [hk_eq]; ring
      rw [e1, e2] at h1
      have hexp : (c0 + 1) * k = c0 * k + k := by ring
      have hcomm : k * c0 = c0 * k := by ring
      omega
    · apply (Nat.le_div_iff_mul_le hk).mpr
      have hc0eq : c0 = c % (b / bPart b k) := rfl
      rw [← hc0eq]
      have h1 : (c0 * K0) * B < ((β + 1) * Q1) * B :=
        Nat.mul_lt_mul_of_lt_of_le hc1 (le_refl _) hBpos'
      have e1 : (c0 * K0) * B = c0 * k := by rw [hk_eq]; ring
      have e2 : ((β + 1) * Q1) * B = (β + 1) * b := by rw [hb_eq]; ring
      rw [e1, e2] at h1
      have hexp : (β + 1) * b = β * b + b := by ring
      have hbb : 0 < b := by omega
      omega

/-- 端点非整数性：Q1 ∤ m*K0 当 1≤m≤Q1-2（gcd(K0,Q1)=1）。 -/
lemma endpoint_not_dvd {K0 Q1 m : ℕ} (hcop : Nat.Coprime K0 Q1) (hQ1 : 2 ≤ Q1)
    (hm1 : 1 ≤ m) (hm2 : m ≤ Q1 - 2) (hQ0 : 0 < Q1) :
    ¬ Q1 ∣ m * K0 := by
  intro hdvd
  have h1 : Q1 ∣ m := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
  have h2 : m = 0 ∨ Q1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_of_dvd h h1)
  omega

/-- (β*b)/k = (β*Q1)/K0（约 B）。 -/
lemma div_bk_eq (b k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    β * b / k = (β * (b / bPart b k)) / (k / bPart b k) := by
  obtain ⟨-, -, -, hb_eq, hk_eq, -, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set Q1 := b / B with hQ1def
  have e1 : β * b = (β * Q1) * B := by rw [hb_eq]; ring
  have e2 : k = K0 * B := hk_eq
  rw [e1, e2, Nat.mul_div_mul_right _ _ hBpos]

/-- ((β*b+b-1)/k) = ((β+1)*Q1-1)/K0... 在 B≥1,b≥1 下：β*b+b-1=(β*Q1)*B + (B*Q1-1)，除以 K0*B。 -/
lemma div_bk_hi_eq (b k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    (β * b + b - 1) / k = ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) := by
  obtain ⟨-, -, -, hb_eq, hk_eq, -, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set Q1 := b / B with hQ1def
  have hQ1pos : 0 < Q1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have e1 : β * b + b - 1 = ((β + 1) * Q1 - 1) * B + (B - 1) := by
    have step1 : β * b + b - 1 = (β + 1) * b - 1 := by
      have hrw : (β + 1) * b = β * b + b := by ring
      omega
    have step2 : (β + 1) * b - 1 = ((β + 1) * Q1) * B - 1 := by
      have hrw : (β + 1) * b = ((β + 1) * Q1) * B := by rw [hb_eq]; ring
      rw [hrw]
    have step3 : ((β + 1) * Q1) * B - 1 = ((β + 1) * Q1 - 1) * B + (B - 1) := by
      have hX : B ≤ ((β + 1) * Q1) * B := Nat.le_mul_of_pos_left B (by positivity)
      rw [Nat.sub_mul, one_mul]
      omega
    omega
  have e2 : k = K0 * B := hk_eq
  set N := (β + 1) * Q1 - 1 with hNdef
  have hdm : K0 * (N / K0) + N % K0 = N := Nat.div_add_mod N K0
  have hr : N % K0 < K0 := Nat.mod_lt N hK0pos
  have hdecomp : N * B + (B - 1) = (K0 * B) * (N / K0) + (N % K0 * B + (B - 1)) := by
    have e3 : N * B = (K0 * (N / K0) + N % K0) * B := by rw [hdm]
    rw [e3]; ring
  have hrem_lt : N % K0 * B + (B - 1) < K0 * B := by
    have h1 : N % K0 * B ≤ (K0 - 1) * B := Nat.mul_le_mul_right B (by omega)
    have e4 : (K0 - 1) * B + (B - 1) = K0 * B - 1 := by
      have hle : B ≤ K0 * B := Nat.le_mul_of_pos_left B hK0pos
      have hsub : (K0 - 1) * B = K0 * B - B := by rw [Nat.sub_mul, one_mul]
      omega
    omega
  rw [e1, e2, hdecomp]
  rw [Nat.mul_add_div (by positivity : 0 < K0 * B), Nat.div_eq_of_lt hrem_lt]
  simp [Nat.mul_div_cancel_left]

/-- D 的 Q1/K0 刻画。 -/
lemma mem_dSetI_qk (b c k β : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b) :
    β ∈ dSetI b c k ↔ β < k / bPart b k ∧
      (β * (b / bPart b k)) / (k / bPart b k) ≤ c % (b / bPart b k) ∧
      c % (b / bPart b k) ≤ ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) ∧
      (β * (b / bPart b k)) / (k / bPart b k) < ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) := by
  rw [mem_dSetI_iff, div_bk_eq b k β hb hk hB, div_bk_hi_eq b k β hb hk hB]

/-- 分子恒等：β<Q1... 通用恒等 ((β+1)*Q1-1)/K0 = ((β+1)*Q1-1)/K0 形式经 div_add_mod 分解：
对任意 N,K0,Q1：((N*Q1)/K0) 与 (((N+1)*Q1-1)/K0) 的差由余数决定。 -/
lemma hi_eq_of {K0 Q1 β c0 : ℕ} (hK0 : 0 < K0)
    (h1 : β * Q1 < (c0 + 1) * K0) (h2 : c0 * K0 < (β + 1) * Q1) :
    (β * Q1) / K0 ≤ c0 ∧ c0 ≤ ((β + 1) * Q1 - 1) / K0 := by
  constructor
  · exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
      have hexp : (c0 + 1) * K0 = c0 * K0 + K0 := by ring
      have hcomm : K0 * c0 = c0 * K0 := by ring
      omega)
  · exact (Nat.le_div_iff_mul_le hK0).mpr (by
      have hexp : (β + 1) * Q1 = β * Q1 + Q1 := by ring
      omega)

/-- 中间层 L=c0 且 U=c0（1≤c0≤Q1-2，βlow<β<βhigh 时）。 -/
lemma middle_eq {K0 Q1 c0 β : ℕ} (hK0 : 0 < K0) (hQ1 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) (hc01 : 1 ≤ c0) (hc02 : c0 ≤ Q1 - 2)
    (hlo : (c0 * K0) / Q1 < β) (hhi : β < ((c0 + 1) * K0) / Q1) :
    (β * Q1) / K0 = c0 ∧ ((β + 1) * Q1 - 1) / K0 = c0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hend1 : ¬ Q1 ∣ c0 * K0 := endpoint_not_dvd hcop hQ1 hc01 hc02 hQ1pos
  have hend2 : ¬ Q1 ∣ (c0 + 1) * K0 := by
    intro hdvd
    have h1 : Q1 ∣ (c0 + 1) := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
    have hpos : 0 < c0 + 1 := by omega
    have hle : Q1 ≤ c0 + 1 := Nat.le_of_dvd hpos h1
    omega
  -- A: c0*K0 < (β+1)*Q1
  have hA : c0 * K0 < (β + 1) * Q1 := by
    have h1 : (c0 * K0) / Q1 + 1 ≤ β := by omega
    have hdm := Nat.div_add_mod (c0 * K0) Q1
    have hr := Nat.mod_lt (c0 * K0) hQ1pos
    have hne : (c0 * K0) % Q1 ≠ 0 := by
      intro hh
      apply hend1
      exact ⟨(c0 * K0) / Q1, by
        have hcomm : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
        omega⟩
    have hcomm : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
    have hexp : (β + 1) * Q1 = β * Q1 + Q1 := by ring
    have hβQ : ((c0 * K0) / Q1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
    have hrpos : 0 < (c0 * K0) % Q1 := Nat.pos_of_ne_zero hne
    omega
  -- B: β*Q1 < (c0+1)*K0
  have hB : β * Q1 < (c0 + 1) * K0 := by
    have h1 : β + 1 ≤ ((c0 + 1) * K0) / Q1 := by omega
    have hdm := Nat.div_add_mod ((c0 + 1) * K0) Q1
    have hr := Nat.mod_lt ((c0 + 1) * K0) hQ1pos
    have hcomm : Q1 * (((c0 + 1) * K0) / Q1) = (((c0 + 1) * K0) / Q1) * Q1 := by ring
    have hle : (β + 1) * Q1 ≤ (((c0 + 1) * K0) / Q1) * Q1 := Nat.mul_le_mul_right Q1 h1
    have hexp : (β + 1) * Q1 = β * Q1 + Q1 := by ring
    omega
  -- C: (β+1)*Q1 ≤ (c0+1)*K0
  have hC : (β + 1) * Q1 ≤ (c0 + 1) * K0 := by
    have h1 : β + 1 ≤ ((c0 + 1) * K0) / Q1 := by omega
    have hdm := Nat.div_add_mod ((c0 + 1) * K0) Q1
    have hcomm : Q1 * (((c0 + 1) * K0) / Q1) = (((c0 + 1) * K0) / Q1) * Q1 := by ring
    have hle : (β + 1) * Q1 ≤ (((c0 + 1) * K0) / Q1) * Q1 := Nat.mul_le_mul_right Q1 h1
    omega
  -- D: c0*K0 ≤ β*Q1
  have hD : c0 * K0 ≤ β * Q1 := by
    have h1 : c0 * K0 < (((c0 * K0) / Q1) + 1) * Q1 := by
      have hdm := Nat.div_add_mod (c0 * K0) Q1
      have hr := Nat.mod_lt (c0 * K0) hQ1pos
      have hcomm : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
      have hexp : (((c0 * K0) / Q1) + 1) * Q1 = ((c0 * K0) / Q1) * Q1 + Q1 := by ring
      omega
    have hle : (((c0 * K0) / Q1) + 1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
    omega
  constructor
  · apply le_antisymm
    · -- (β*Q1)/K0 ≤ c0
      by_contra hgt
      push Not at hgt
      have hge : (c0 + 1) * K0 ≤ β * Q1 := by
        have hgt2 : c0 + 1 ≤ β * Q1 / K0 := hgt
        have h1 := (Nat.le_div_iff_mul_le hK0).mp hgt2
        have hcomm : K0 * (c0 + 1) = (c0 + 1) * K0 := by ring
        omega
      omega
    · exact (Nat.le_div_iff_mul_le hK0).mpr (by
        have hcomm : K0 * c0 = c0 * K0 := by ring
        omega)
  · apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hge : (c0 + 1) * K0 ≤ (β + 1) * Q1 - 1 := by
        have hgt2 : c0 + 1 ≤ ((β + 1) * Q1 - 1) / K0 := hgt
        have h1 := (Nat.le_div_iff_mul_le hK0).mp hgt2
        have hcomm : K0 * (c0 + 1) = (c0 + 1) * K0 := by ring
        omega
      omega
    · exact (Nat.le_div_iff_mul_le hK0).mpr (by
        have hcomm : K0 * c0 = c0 * K0 := by ring
        omega)

/-- β∈D ⟹ β∈{βlow,βhigh}（1≤c0≤Q1-2 支；端点支见 dSetI_card_le_two_aux 内联）。
middle_eq 给出中间层 L=U=c0 与 mem_dSetI_qk 的严格不等式矛盾。 -/
lemma dSetI_subset_aux {b c k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hB : bPart b k ∣ b)
    (hQ1ge2 : 2 ≤ b / bPart b k) (hcop : Nat.Coprime (k / bPart b k) (b / bPart b k))
    (hc01 : 1 ≤ c % (b / bPart b k)) (hc02 : c % (b / bPart b k) ≤ b / bPart b k - 2) :
    dSetI b c k ⊆ {(c % (b / bPart b k) * (k / bPart b k)) / (b / bPart b k),
      ((c % (b / bPart b k) + 1) * (k / bPart b k)) / (b / bPart b k)} := by
  intro β hβmem
  have hK0pos : 0 < k / bPart b k := by
    obtain ⟨-, -, -, -, -, -, -, hpos⟩ := ncI_params b k hb hk hB
    exact hpos
  rw [mem_dSetI_qk b c k β hb hk hB] at hβmem
  obtain ⟨hβlt, hlo, hhi, hlt⟩ := hβmem
  set K0 := k / bPart b k with hK0def
  set Q1 := b / bPart b k with hQ1def
  set c0 := c % Q1 with hc0def
  have hQ1pos : 0 < Q1 := by omega
  -- βlow ≤ β：c0*K0 < (β+1)*Q1（由 hlo+hhi 经 hi_eq_of 反推？直接：(β*Q1)/K0 ≤ c0 ≤ ((β+1)*Q1-1)/K0 给两整数不等式）
  have hA : c0 * K0 < (β + 1) * Q1 := by
    have hhi2 : c0 ≤ ((β + 1) * Q1 - 1) / K0 := hhi
    have h1 : c0 * K0 ≤ (β + 1) * Q1 - 1 := (Nat.le_div_iff_mul_le hK0pos).mp hhi2
    have hcomm : K0 * c0 = c0 * K0 := by ring
    have hpos : 0 < (β + 1) * Q1 := by positivity
    omega
  have hB : β * Q1 < (c0 + 1) * K0 := by
    have hlo2 : (β * Q1) / K0 ≤ c0 := hlo
    have h2 : (β * Q1) / K0 < c0 + 1 := by omega
    exact (Nat.div_lt_iff_lt_mul hK0pos).mp h2
  have hle1 : (c0 * K0) / Q1 ≤ β := by
    by_contra hgt
    push Not at hgt
    have hdm := Nat.div_add_mod (c0 * K0) Q1
    have hr := Nat.mod_lt (c0 * K0) hQ1pos
    have hcomm : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
    have hexp : (β + 1) * Q1 = β * Q1 + Q1 := by ring
    have hle : (β + 1) * Q1 ≤ ((c0 * K0) / Q1) * Q1 := Nat.mul_le_mul_right Q1 (by omega)
    omega
  have hle2 : β ≤ ((c0 + 1) * K0) / Q1 := by
    by_contra hgt
    push Not at hgt
    have hdm := Nat.div_add_mod ((c0 + 1) * K0) Q1
    have hr := Nat.mod_lt ((c0 + 1) * K0) hQ1pos
    have hcomm : Q1 * (((c0 + 1) * K0) / Q1) = (((c0 + 1) * K0) / Q1) * Q1 := by ring
    have hle : (((c0 + 1) * K0) / Q1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
    have h3 : (c0 + 1) * K0 ≤ (((c0 + 1) * K0) / Q1) * Q1 + Q1 := by omega
    have h4 : (((c0 + 1) * K0) / Q1) * Q1 + Q1 ≤ β * Q1 := by
      have hexp : (((c0 + 1) * K0) / Q1) * Q1 + Q1 = ((((c0 + 1) * K0) / Q1) + 1) * Q1 := by ring
      have hle2 : ((((c0 + 1) * K0) / Q1) + 1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
      omega
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hnot
  have hstr1 : (c0 * K0) / Q1 < β := lt_of_le_of_ne hle1 (fun hh => hnot (Or.inl hh.symm))
  have hstr2 : β < ((c0 + 1) * K0) / Q1 := lt_of_le_of_ne hle2 (fun hh => hnot (Or.inr hh))
  have hmid := middle_eq hK0pos hQ1ge2 hcop hc01 hc02 hstr1 hstr2
  omega

/-- βlow∈D（1≤c0≤Q1-2）：Lβlow<c0≤Uβlow 且 L<U。 -/
lemma beta_low_mem {K0 Q1 c0 : ℕ} (hK0 : 0 < K0) (hQ1 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) (hc01 : 1 ≤ c0) (hc02 : c0 ≤ Q1 - 2) :
    ((c0 * K0) / Q1 * Q1) / K0 ≤ c0 ∧ c0 ≤ (((c0 * K0) / Q1 + 1) * Q1 - 1) / K0 ∧
    ((c0 * K0) / Q1 * Q1) / K0 < (((c0 * K0) / Q1 + 1) * Q1 - 1) / K0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hend1 : ¬ Q1 ∣ c0 * K0 := endpoint_not_dvd hcop hQ1 hc01 hc02 hQ1pos
  have hdm := Nat.div_add_mod (c0 * K0) Q1
  have hr := Nat.mod_lt (c0 * K0) hQ1pos
  have hne : (c0 * K0) % Q1 ≠ 0 := by
    intro hh
    apply hend1
    exact ⟨(c0 * K0) / Q1, by
      have hcomm : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
      omega⟩
  have hrpos : 0 < (c0 * K0) % Q1 := Nat.pos_of_ne_zero hne
  have hcomm1 : Q1 * ((c0 * K0) / Q1) = ((c0 * K0) / Q1) * Q1 := by ring
  have hA : c0 * K0 < (((c0 * K0) / Q1) + 1) * Q1 := by
    have hexp : (((c0 * K0) / Q1) + 1) * Q1 = ((c0 * K0) / Q1) * Q1 + Q1 := by ring
    omega
  have hC : ((c0 * K0) / Q1) * Q1 < c0 * K0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
      have hexp : (c0 + 1) * K0 = c0 * K0 + K0 := by ring
      have hcomm2 : K0 * c0 = c0 * K0 := by ring
      omega)
  · exact (Nat.le_div_iff_mul_le hK0).mpr (by
      have hcomm2 : K0 * c0 = c0 * K0 := by ring
      omega)
  · have hLlt : (((c0 * K0) / Q1) * Q1) / K0 < c0 := by
      by_contra hgt
      push Not at hgt
      have h1 : c0 * K0 ≤ ((c0 * K0) / Q1) * Q1 := by
        have h2 := (Nat.le_div_iff_mul_le hK0).mp hgt
        have hcomm2 : K0 * c0 = c0 * K0 := by ring
        omega
      omega
    have hUge : c0 ≤ ((((c0 * K0) / Q1) + 1) * Q1 - 1) / K0 := by
      exact (Nat.le_div_iff_mul_le hK0).mpr (by
        have hcomm2 : K0 * c0 = c0 * K0 := by ring
        omega)
    omega

/-- βlow,βhigh < K0（c0<Q1，gcd 时 βhigh 严格）：经端点非整。 -/
lemma beta_bounds {K0 Q1 c0 : ℕ} (hK0 : 0 < K0) (hQ1ge2 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) (hc0lt : c0 < Q1) (hc0le : c0 ≤ Q1 - 2) :
    (c0 * K0) / Q1 < K0 ∧ ((c0 + 1) * K0) / Q1 < K0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hend2 : ¬ Q1 ∣ (c0 + 1) * K0 := by
    intro hdvd
    have h1 : Q1 ∣ (c0 + 1) := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
    have hpos : 0 < c0 + 1 := by omega
    have hle : Q1 ≤ c0 + 1 := Nat.le_of_dvd hpos h1
    omega
  constructor
  · rw [Nat.div_lt_iff_lt_mul hQ1pos]
    have h1 : c0 * K0 < Q1 * K0 := Nat.mul_lt_mul_of_pos_right hc0lt hK0
    have hcomm : K0 * Q1 = Q1 * K0 := by ring
    omega
  · rw [Nat.div_lt_iff_lt_mul hQ1pos]
    have hle : (c0 + 1) * K0 ≤ Q1 * K0 := Nat.mul_le_mul_right K0 (by omega)
    have hne : (c0 + 1) * K0 ≠ Q1 * K0 := by
      intro hh
      apply hend2
      rw [hh]
      exact ⟨K0, by ring⟩
    have hcomm : K0 * Q1 = Q1 * K0 := by ring
    omega

/-- βhigh∈D（1≤c0≤Q1-2）v7：镜像 beta_low_mem 结构（hA/hB/hC + refine 三条 + hUgt）。 -/
lemma beta_high_mem {K0 Q1 c0 : ℕ} (hK0 : 0 < K0) (hQ1 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) (hc01 : 1 ≤ c0) (hc02 : c0 ≤ Q1 - 2) :
    (((c0 + 1) * K0) / Q1 * Q1) / K0 ≤ c0 ∧ c0 ≤ ((((c0 + 1) * K0) / Q1 + 1) * Q1 - 1) / K0 ∧
    (((c0 + 1) * K0) / Q1 * Q1) / K0 < ((((c0 + 1) * K0) / Q1 + 1) * Q1 - 1) / K0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hend2 : ¬ Q1 ∣ (c0 + 1) * K0 := by
    intro hdvd
    have h1 : Q1 ∣ (c0 + 1) := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
    have hpos : 0 < c0 + 1 := by omega
    have hle : Q1 ≤ c0 + 1 := Nat.le_of_dvd hpos h1
    omega
  have hdm := Nat.div_add_mod ((c0 + 1) * K0) Q1
  have hr := Nat.mod_lt ((c0 + 1) * K0) hQ1pos
  have hne : ((c0 + 1) * K0) % Q1 ≠ 0 := by
    intro hh
    apply hend2
    exact ⟨((c0 + 1) * K0) / Q1, by
      have hcomm : Q1 * (((c0 + 1) * K0) / Q1) = (((c0 + 1) * K0) / Q1) * Q1 := by ring
      omega⟩
  have hrpos : 0 < ((c0 + 1) * K0) % Q1 := Nat.pos_of_ne_zero hne
  have hcomm1 : Q1 * (((c0 + 1) * K0) / Q1) = (((c0 + 1) * K0) / Q1) * Q1 := by ring
  have hA : (c0 + 1) * K0 < ((((c0 + 1) * K0) / Q1) + 1) * Q1 := by
    have hexp : ((((c0 + 1) * K0) / Q1) + 1) * Q1 = (((c0 + 1) * K0) / Q1) * Q1 + Q1 := by ring
    omega
  have hC : (((c0 + 1) * K0) / Q1) * Q1 < (c0 + 1) * K0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
      have hexp : (c0 + 1) * K0 = c0 * K0 + K0 := by ring
      have hcomm2 : K0 * c0 = c0 * K0 := by ring
      omega)
  · exact (Nat.le_div_iff_mul_le hK0).mpr (by
      have hexp : (c0 + 1) * K0 = c0 * K0 + K0 := by ring
      have hcomm2 : K0 * c0 = c0 * K0 := by ring
      omega)
  · have hUgt : c0 < ((((c0 + 1) * K0) / Q1 + 1) * Q1 - 1) / K0 := by
      by_contra hgt
      push Not at hgt
      have h1 : ((((c0 + 1) * K0) / Q1 + 1) * Q1 - 1) < (c0 + 1) * K0 := by
        have hle2 : ((((c0 + 1) * K0) / Q1 + 1) * Q1 - 1) / K0 < c0 + 1 := by omega
        have h2 := (Nat.div_lt_iff_lt_mul hK0).mp hle2
        have hcomm2 : K0 * (c0 + 1) = (c0 + 1) * K0 := by ring
        omega
      omega
    have hLle : (((c0 + 1) * K0) / Q1 * Q1) / K0 ≤ c0 := by
      exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
        have hexp : (c0 + 1) * K0 = c0 * K0 + K0 := by ring
        have hcomm2 : K0 * c0 = c0 * K0 := by ring
        omega)
    omega


/-- 端点支 c0=0（g_β 形三条件版）：只有 β*=K0/Q1 满足，且它满足。 -/
lemma dSetI_c0_zero {K0 Q1 : ℕ} (hK0 : 0 < K0) (hQ1 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) :
    (∀ β : ℕ, (β * Q1) / K0 ≤ 0 ∧ 0 ≤ ((β + 1) * Q1 - 1) / K0 ∧
        (β * Q1) / K0 < ((β + 1) * Q1 - 1) / K0 → β = K0 / Q1) ∧
    ((K0 / Q1 * Q1) / K0 ≤ 0 ∧ 0 ≤ ((K0 / Q1 + 1) * Q1 - 1) / K0 ∧
        (K0 / Q1 * Q1) / K0 < ((K0 / Q1 + 1) * Q1 - 1) / K0) ∧
    K0 / Q1 < K0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hKmod : K0 % Q1 ≠ 0 := by
    intro hh
    have hdvd : Q1 ∣ K0 := Nat.dvd_of_mod_eq_zero hh
    have h1 : Q1 ∣ Nat.gcd K0 Q1 := Nat.dvd_gcd hdvd (dvd_refl Q1)
    have hg1 : Nat.gcd K0 Q1 = 1 := hcop
    rw [hg1] at h1
    have hle := Nat.le_of_dvd (by norm_num : (0:ℕ) < 1) h1
    omega
  have hKrpos : 0 < K0 % Q1 := Nat.pos_of_ne_zero hKmod
  have hdmK := Nat.div_add_mod K0 Q1
  have hrK := Nat.mod_lt K0 hQ1pos
  have hcommK : Q1 * (K0 / Q1) = (K0 / Q1) * Q1 := by ring
  have hltK0 : (K0 / Q1) * Q1 < K0 := by omega
  have hA : K0 < (K0 / Q1 + 1) * Q1 := by
    have hexp : (K0 / Q1 + 1) * Q1 = (K0 / Q1) * Q1 + Q1 := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨hL0, hU0, hlt⟩ := hβ
    have hLle : β * Q1 < K0 := by
      have h2 : (β * Q1) / K0 < 1 := by omega
      have h3 := (Nat.div_lt_iff_lt_mul hK0).mp h2
      have hcomm1 : (1:ℕ) * K0 = K0 := by ring
      omega
    have hUge : K0 ≤ (β + 1) * Q1 - 1 := by
      have hUpos : 0 < ((β + 1) * Q1 - 1) / K0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hU2 := (Nat.le_div_iff_mul_le hK0).mp hUpos
      have hcomm : (0 + 1) * K0 = K0 := by ring
      omega
    have hge : K0 / Q1 ≤ β := by
      by_contra hgt
      push Not at hgt
      have h1 : (β + 1) * Q1 ≤ (K0 / Q1) * Q1 := Nat.mul_le_mul_right Q1 (by omega)
      have hpos1 : 1 ≤ (β + 1) * Q1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hle : β ≤ K0 / Q1 := by
      by_contra hgt
      push Not at hgt
      have h1 : (K0 / Q1 + 1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
      omega
    exact le_antisymm hle hge
  · have hL : (K0 / Q1 * Q1) / K0 ≤ 0 := by
      exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
        have hcomm : K0 * (0 + 1) = K0 * 0 + K0 := by ring
        have hcomm2 : K0 * 0 = 0 := by ring
        omega)
    refine ⟨hL, Nat.zero_le _, ?_⟩
    have hU : K0 ≤ (K0 / Q1 + 1) * Q1 - 1 := by
      have hexp : (K0 / Q1 + 1) * Q1 = (K0 / Q1) * Q1 + Q1 := by ring
      omega
    have hUdiv : 0 < ((K0 / Q1 + 1) * Q1 - 1) / K0 := by
      exact (Nat.le_div_iff_mul_le hK0).mpr (by
        have hcomm : K0 * 1 = K0 := by ring
        omega)
    omega
  · by_contra hgt
    push Not at hgt
    have h3 : K0 * Q1 ≤ (K0 / Q1) * Q1 := Nat.mul_le_mul_right Q1 hgt
    have hle : K0 ≤ Q1 * K0 := Nat.le_mul_of_pos_left K0 hQ1pos
    have hcomm : K0 * Q1 = Q1 * K0 := by ring
    omega

/-- 端点支 c0=Q1-1（g_β 形三条件版）：只有 β*=((Q1-1)*K0)/Q1 满足，且它满足。
收口：β≤β* 由 β≥β*+1 时 L=U=Q1-1（β<K0 由 hB'+乘法单调）；β≥β* 由 (Q1-1)K0<(β+1)Q1。 -/
lemma dSetI_c0_top {K0 Q1 : ℕ} (hK0 : 0 < K0) (hQ1 : 2 ≤ Q1)
    (hcop : Nat.Coprime K0 Q1) :
    (∀ β : ℕ, (β * Q1) / K0 ≤ Q1 - 1 ∧ Q1 - 1 ≤ ((β + 1) * Q1 - 1) / K0 ∧
        (β * Q1) / K0 < ((β + 1) * Q1 - 1) / K0 → β = ((Q1 - 1) * K0) / Q1) ∧
    ((((Q1 - 1) * K0) / Q1 * Q1) / K0 ≤ Q1 - 1 ∧ Q1 - 1 ≤ ((((Q1 - 1) * K0) / Q1 + 1) * Q1 - 1) / K0 ∧
        (((Q1 - 1) * K0) / Q1 * Q1) / K0 < ((((Q1 - 1) * K0) / Q1 + 1) * Q1 - 1) / K0) ∧
    ((Q1 - 1) * K0) / Q1 < K0 := by
  have hQ1pos : 0 < Q1 := by omega
  have hmod : ((Q1 - 1) * K0) % Q1 ≠ 0 := by
    intro hh
    have hdvd : Q1 ∣ (Q1 - 1) * K0 := Nat.dvd_of_mod_eq_zero hh
    have hgcd : Nat.gcd Q1 ((Q1 - 1) * K0) = 1 := by
      have h1 : Nat.gcd Q1 (Q1 - 1) = 1 := by
        have hstep : Nat.gcd Q1 (Q1 - 1) = Nat.gcd (Q1 - 1) (Q1 % (Q1 - 1)) := by
          rw [Nat.gcd_comm Q1 (Q1 - 1), Nat.gcd_rec (Q1 - 1) Q1, Nat.gcd_comm]
        rw [hstep]
        by_cases hQ2 : Q1 = 2
        · subst hQ2
          simp
        · have hpos : 0 < Q1 - 1 := by omega
          have hdm1 := Nat.div_add_mod Q1 (Q1 - 1)
          have hdiv1 : Q1 / (Q1 - 1) = 1 := by
            have hle1 : 1 * (Q1 - 1) ≤ Q1 := by omega
            have hlt2 : Q1 < (1 + 1) * (Q1 - 1) := by
              have hexp : (1 + 1) * (Q1 - 1) = (Q1 - 1) + (Q1 - 1) := by ring
              omega
            exact Nat.div_eq_of_lt_le hle1 hlt2
          rw [hdiv1] at hdm1
          have hmod1 : Q1 % (Q1 - 1) = 1 := by omega
          rw [hmod1]
          simp
      have hcop1 : Nat.Coprime Q1 (Q1 - 1) := h1
      have hcop2 : Nat.Coprime Q1 K0 := hcop.symm
      exact Nat.Coprime.mul_right hcop1 hcop2
    have hdvd1 : Q1 ∣ Nat.gcd Q1 ((Q1 - 1) * K0) := Nat.dvd_gcd (dvd_refl Q1) hdvd
    rw [hgcd] at hdvd1
    have hle := Nat.le_of_dvd (by norm_num : (0:ℕ) < 1) hdvd1
    omega
  have hrpos : 0 < ((Q1 - 1) * K0) % Q1 := Nat.pos_of_ne_zero hmod
  have hdm := Nat.div_add_mod ((Q1 - 1) * K0) Q1
  have hr := Nat.mod_lt ((Q1 - 1) * K0) hQ1pos
  have hcomm1 : Q1 * (((Q1 - 1) * K0) / Q1) = (((Q1 - 1) * K0) / Q1) * Q1 := by ring
  have hA : ((Q1 - 1) * K0) < ((((Q1 - 1) * K0) / Q1) + 1) * Q1 := by
    have hexp : ((((Q1 - 1) * K0) / Q1) + 1) * Q1 = (((Q1 - 1) * K0) / Q1) * Q1 + Q1 := by ring
    omega
  have hC : (((Q1 - 1) * K0) / Q1) * Q1 < (Q1 - 1) * K0 := by omega
  have hltK0 : ((Q1 - 1) * K0) / Q1 < K0 := by
    rw [Nat.div_lt_iff_lt_mul hQ1pos]
    have hle : Q1 - 1 < Q1 := by omega
    have h1 : (Q1 - 1) * K0 < Q1 * K0 := Nat.mul_lt_mul_of_pos_right hle hK0
    have hcomm : K0 * Q1 = Q1 * K0 := by ring
    omega
  refine ⟨?_, ?_, hltK0⟩
  · intro β hβ
    obtain ⟨hLle, hUge, hlt⟩ := hβ
    have hA' : (Q1 - 1) * K0 < (β + 1) * Q1 := by
      have h1 : (Q1 - 1) * K0 ≤ (β + 1) * Q1 - 1 := by
        have h2 := (Nat.le_div_iff_mul_le hK0).mp hUge
        have hcomm : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
        omega
      have hpos : 0 < (β + 1) * Q1 := by positivity
      omega
    have hB' : β * Q1 < Q1 * K0 := by
      have h2 : (β * Q1) / K0 < Q1 := by omega
      have h3 := (Nat.div_lt_iff_lt_mul hK0).mp h2
      have hcomm : K0 * Q1 = Q1 * K0 := by ring
      omega
    have hβltK0 : β < K0 := by
      by_contra hgt
      push Not at hgt
      have h1 : K0 * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 hgt
      have hcomm : K0 * Q1 = Q1 * K0 := by ring
      omega
    have hge : ((Q1 - 1) * K0) / Q1 ≤ β := by
      by_contra hgt
      push Not at hgt
      have h1 : (β + 1) * Q1 ≤ ((((Q1 - 1) * K0) / Q1)) * Q1 := Nat.mul_le_mul_right Q1 (by omega)
      omega
    have hle : β ≤ ((Q1 - 1) * K0) / Q1 := by
      by_contra hgt
      push Not at hgt
      have hβge : ((((Q1 - 1) * K0) / Q1) + 1) * Q1 ≤ β * Q1 := Nat.mul_le_mul_right Q1 (by omega)
      have hLeq : (β * Q1) / K0 = Q1 - 1 := by
        apply le_antisymm hLle
        exact (Nat.le_div_iff_mul_le hK0).mpr (by
          have hcomm : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
          omega)
      have hUle : ((β + 1) * Q1 - 1) / K0 ≤ Q1 - 1 := by
        have h1 : (β + 1) * Q1 ≤ K0 * Q1 := Nat.mul_le_mul_right Q1 (by omega)
        have h2 : ((β + 1) * Q1 - 1) / K0 < Q1 := by
          rw [Nat.div_lt_iff_lt_mul hK0]
          have hcomm : K0 * Q1 = Q1 * K0 := by ring
          omega
        omega
      have hUeq : ((β + 1) * Q1 - 1) / K0 = Q1 - 1 := le_antisymm hUle hUge
      omega
    exact le_antisymm hle hge
  · refine ⟨?_, ?_, ?_⟩
    · exact (Nat.div_le_iff_le_mul_add_pred hK0).mpr (by
        have hexp : (Q1 - 1 + 1) * K0 = (Q1 - 1) * K0 + K0 := by ring
        have hcomm2 : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
        omega)
    · exact (Nat.le_div_iff_mul_le hK0).mpr (by
        have hcomm : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
        have hpos : 0 < ((((Q1 - 1) * K0) / Q1 + 1) * Q1) := by positivity
        omega)
    · have hLlt : ((((Q1 - 1) * K0) / Q1) * Q1) / K0 < Q1 - 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : (Q1 - 1) * K0 ≤ (((Q1 - 1) * K0) / Q1) * Q1 := by
          have h2 := (Nat.le_div_iff_mul_le hK0).mp hgt
          have hcomm : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
          omega
        omega
      have hUge : Q1 - 1 ≤ ((((Q1 - 1) * K0) / Q1 + 1) * Q1 - 1) / K0 := by
        exact (Nat.le_div_iff_mul_le hK0).mpr (by
          have hcomm : K0 * (Q1 - 1) = (Q1 - 1) * K0 := by ring
          have hpos : 0 < ((((Q1 - 1) * K0) / Q1 + 1) * Q1) := by positivity
          omega)
      omega


/-- D 的基数与非空性组装（对 Count.dSetI_card_le_two 的转调层）。
三支：1≤c0≤Q1-2（subset_aux + beta_low_mem + beta_bounds）、c0=0（dSetI_c0_zero）、
c0=Q1-1（dSetI_c0_top）。coprime K0 Q1 由 Coprime K0 b 约分得；Q1≥2 由 b∤k 得。 -/
lemma dSetI_card_le_two_aux (b c k : ℕ) (hb : 2 ≤ b) (hc0 : 0 < c) (hc : c < b)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    (dSetI b c k).card ≤ 2 ∧ (dSetI b c k).Nonempty := by
  obtain ⟨-, -, -, hb_eq, hk_eq, hcopKb, hBpos, hK0pos⟩ := ncI_params b k hb hk hB
  set K0 := k / bPart b k with hK0def
  set Q1 := b / bPart b k with hQ1def
  set c0 := c % Q1 with hc0def
  have hQ1pos : 0 < Q1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hc0lt : c0 < Q1 := Nat.mod_lt c hQ1pos
  have hdvdQ1b : Q1 ∣ b := ⟨bPart b k, hb_eq⟩
  have hcop : Nat.Coprime K0 Q1 := by
    apply Nat.dvd_one.mp
    have hg1 : Nat.gcd K0 Q1 ∣ Nat.gcd K0 b :=
      Nat.dvd_gcd (Nat.gcd_dvd_left K0 Q1) (dvd_trans (Nat.gcd_dvd_right K0 Q1) hdvdQ1b)
    rwa [hcopKb] at hg1
  have hQ1ge2 : 2 ≤ Q1 := by
    by_contra hlt
    push Not at hlt
    have hQ1one : Q1 = 1 := by omega
    have hBeq : bPart b k = b := by rw [hQ1one] at hb_eq; omega
    apply hbk
    exact ⟨K0, by rw [hk_eq, hBeq]; ring⟩
  by_cases hc00 : c0 = 0
  · -- c0=0 支
    obtain ⟨huniq, hmem, hltK0⟩ := dSetI_c0_zero hK0pos hQ1ge2 hcop
    have hsubset : dSetI b c k ⊆ {K0 / Q1} := by
      intro β hβmem
      have hβlt : β < K0 := ((mem_dSetI_iff b c k β).mp hβmem).1
      obtain ⟨-, hlo, hhi, hlt⟩ := (mem_dSetI_qk b c k β hb hk hB).mp hβmem
      have hL : (β * Q1) / K0 ≤ 0 := by
        have e1 : (β * (b / bPart b k)) / (k / bPart b k) = (β * Q1) / K0 := rfl
        have hc0z : c % (b / bPart b k) = 0 := hc00
        omega
      have hU : 0 ≤ ((β + 1) * Q1 - 1) / K0 := Nat.zero_le _
      have hlt' : (β * Q1) / K0 < ((β + 1) * Q1 - 1) / K0 := by
        have e1 : (β * (b / bPart b k)) / (k / bPart b k) = (β * Q1) / K0 := rfl
        have e2 : ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) = ((β + 1) * Q1 - 1) / K0 := rfl
        omega
      simp only [Finset.mem_singleton]
      exact huniq β ⟨hL, hU, hlt'⟩
    refine ⟨?_, ?_⟩
    · have hcle := Finset.card_le_card hsubset
      simp at hcle ⊢
      omega
    · obtain ⟨hL, -, hltU⟩ := hmem
      refine ⟨K0 / Q1, (mem_dSetI_qk b c k (K0 / Q1) hb hk hB).mpr ⟨hltK0, ?_, ?_, hltU⟩⟩
      · have hc0z : c % (b / bPart b k) = 0 := hc00
        have e1 : ((K0 / Q1) * (b / bPart b k)) / (k / bPart b k) = ((K0 / Q1) * Q1) / K0 := rfl
        omega
      · have hc0z : c % (b / bPart b k) = 0 := hc00
        rw [hc0z]
        exact Nat.zero_le _
  · by_cases hc0top : c0 = Q1 - 1
    · -- c0=Q1-1 支
      obtain ⟨huniq, hmem, hltK0⟩ := dSetI_c0_top hK0pos hQ1ge2 hcop
      have hsubset : dSetI b c k ⊆ {((Q1 - 1) * K0) / Q1} := by
        intro β hβmem
        obtain ⟨-, hlo, hhi, hlt⟩ := (mem_dSetI_qk b c k β hb hk hB).mp hβmem
        have hct : c % (b / bPart b k) = Q1 - 1 := hc0top
        have hL : (β * Q1) / K0 ≤ Q1 - 1 := by
          have e1 : (β * (b / bPart b k)) / (k / bPart b k) = (β * Q1) / K0 := rfl
          omega
        have hU : Q1 - 1 ≤ ((β + 1) * Q1 - 1) / K0 := by
          have e1 : ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) = ((β + 1) * Q1 - 1) / K0 := rfl
          omega
        have hlt' : (β * Q1) / K0 < ((β + 1) * Q1 - 1) / K0 := by
          have e1 : (β * (b / bPart b k)) / (k / bPart b k) = (β * Q1) / K0 := rfl
          have e2 : ((β + 1) * (b / bPart b k) - 1) / (k / bPart b k) = ((β + 1) * Q1 - 1) / K0 := rfl
          omega
        simp only [Finset.mem_singleton]
        exact huniq β ⟨hL, hU, hlt'⟩
      refine ⟨?_, ?_⟩
      · have hcle := Finset.card_le_card hsubset
        simp at hcle ⊢
        omega
      · obtain ⟨hL, hU, hltU⟩ := hmem
        refine ⟨((Q1 - 1) * K0) / Q1,
          (mem_dSetI_qk b c k (((Q1 - 1) * K0) / Q1) hb hk hB).mpr ⟨hltK0, ?_, ?_, hltU⟩⟩
        · have hct : c % (b / bPart b k) = Q1 - 1 := hc0top
          have e1 : ((((Q1 - 1) * K0) / Q1) * (b / bPart b k)) / (k / bPart b k) = ((((Q1 - 1) * K0) / Q1) * Q1) / K0 := rfl
          omega
        · have hct : c % (b / bPart b k) = Q1 - 1 := hc0top
          have e1 : ((((Q1 - 1) * K0) / Q1 + 1) * (b / bPart b k) - 1) / (k / bPart b k) = ((((Q1 - 1) * K0) / Q1 + 1) * Q1 - 1) / K0 := rfl
          omega
    · -- 中间支 1≤c0≤Q1-2
      have hc01 : 1 ≤ c0 := by omega
      have hc02 : c0 ≤ Q1 - 2 := by omega
      have hc01' : 1 ≤ c % (b / bPart b k) := hc01
      have hc02' : c % (b / bPart b k) ≤ b / bPart b k - 2 := hc02
      have hsubset := dSetI_subset_aux hb hk hB hQ1ge2 hcop hc01' hc02'
      obtain ⟨hL, hU, hltU⟩ := beta_low_mem hK0pos hQ1ge2 hcop hc01 hc02
      have hbounds := beta_bounds hK0pos hQ1ge2 hcop hc0lt hc02
      refine ⟨?_, ?_⟩
      · have hcle := Finset.card_le_card hsubset
        have hcard2 : ({(c % (b / bPart b k) * (k / bPart b k)) / (b / bPart b k),
            ((c % (b / bPart b k) + 1) * (k / bPart b k)) / (b / bPart b k)} : Finset ℕ).card ≤ 2 := by
          have h1 := Finset.card_insert_le
            ((c % (b / bPart b k) * (k / bPart b k)) / (b / bPart b k))
            ({((c % (b / bPart b k) + 1) * (k / bPart b k)) / (b / bPart b k)} : Finset ℕ)
          simp at h1 ⊢
          omega
        omega
      · refine ⟨(c0 * K0) / Q1, (mem_dSetI_qk b c k ((c0 * K0) / Q1) hb hk hB).mpr
          ⟨hbounds.1, ?_, ?_, hltU⟩⟩
        · have e1 : (((c0 * K0) / Q1) * (b / bPart b k)) / (k / bPart b k) = (((c0 * K0) / Q1) * Q1) / K0 := rfl
          have hc0eq : c % (b / bPart b k) = c0 := rfl
          omega
        · have e1 : ((((c0 * K0) / Q1) + 1) * (b / bPart b k) - 1) / (k / bPart b k) = ((((c0 * K0) / Q1) + 1) * Q1 - 1) / K0 := rfl
          have hc0eq : c % (b / bPart b k) = c0 := rfl
          omega

end EJC28P12










