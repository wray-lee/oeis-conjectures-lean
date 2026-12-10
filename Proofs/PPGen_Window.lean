import Proofs.PP_Window

/-!
# r25 genm 阶段 1A：一般底窗口（冻结定义 + W2/W4/W5 泛化）

定义（`A1`、`K1`、`Q1`、`GenHyp`、`windowOffset`、`genWindowL/U`、`genWindow`、
`genPsi`、`genAcceptBit`、`genLabels`、`genNBeta`、`genGW`）逐字照搬冻结稿
`GenM-stmt-frozen.lean`，不改任何定义与陈述。窗口结构 `Window` 与 `gd` 复用
`PP_Window`/`EJC28P12`。本模块补：参数系（`gen_params`）、值有界
（`gd_lt_genWindow`，直接界 `Nat.div_lt_iff_lt_mul`，不走 `EJC28P12.gd_lt`
的 `2 ≤ qs` 前提）、完整值域窗口（`genWindow_complete`，骨架同 W4）、
`Q1 = 1` 单点窗口（`genWindow_singleton_of_Q1_eq_one`，骨架同 W5）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12

variable {σ : Type*}

/-! ## 算术分解：`A1`、`K1`、`Q1` 与等价假设 -/

/-- `A1 = gcd(m0, b)`：纸面 `A_1`。 -/
def A1 (m0 b : ℕ) : ℕ := Nat.gcd m0 b

/-- `K1 = m0 / A1`：纸面层数（在假设下等于真层模数 `K0`）。 -/
def K1 (m0 b : ℕ) : ℕ := m0 / Nat.gcd m0 b

/-- `Q1 = b / A1`：纸面 `Q_1`。 -/
def Q1 (m0 b : ℕ) : ℕ := b / Nat.gcd m0 b

/-- 定理 A 的算术假设（等价写法）：`Nat.Coprime (m0 / Nat.gcd m0 b) b`，
等价于 `B_b(m0) ∣ b`（对每个素数 `p ∣ b` 有 `v_p(m0) ≤ v_p(b)`）。 -/
def GenHyp (m0 b : ℕ) : Prop :=
  Nat.Coprime (m0 / Nat.gcd m0 b) b

/-- `GenHyp` 的可判定实例（`decide` sanity 用）：`Nat.Coprime` 定义为 `gcd = 1`，直接取等式判定。 -/
instance (m0 b : ℕ) : Decidable (GenHyp m0 b) :=
  inferInstanceAs (Decidable (Nat.gcd (m0 / Nat.gcd m0 b) b = 1))

/-- 窗口中第二坐标先作用的数字偏移 `α * Q1`。 -/
def windowOffset (m0 b α : ℕ) : ℕ := α * Q1 m0 b

/-! ## 窗口、窗口函数与标签（一般底版） -/

/-- 窗口下端点 `L_β = min_{0 ≤ d < b} g_β(d)`，`g_β(d) = ⌊(β*b+d)/m0⌋`。 -/
def genWindowL (b m0 β : ℕ) (hb : 0 < b) : ℕ :=
  (Finset.range b).inf' ⟨0, Finset.mem_range.2 hb⟩ (fun d => gd b m0 β d)

/-- 窗口上端点 `U_β = 1 + max_{0 ≤ d < b} g_β(d)`。 -/
def genWindowU (b m0 β : ℕ) (hb : 0 < b) : ℕ :=
  (Finset.range b).sup' ⟨0, Finset.mem_range.2 hb⟩ (fun d => gd b m0 β d) + 1

/-- 完整值域窗口 `[genWindowL, genWindowU)`。 -/
def genWindow (b m0 β : ℕ) (hb : 0 < b) : Window b m0 β where
  L := genWindowL b m0 β hb
  U := genWindowU b m0 β hb
  L_lt_U := by
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.2 hb
    have hle1 : genWindowL b m0 β hb ≤ gd b m0 β 0 :=
      Finset.inf'_le _ h0
    have hle2 : gd b m0 β 0 ≤
        (Finset.range b).sup' ⟨0, h0⟩ (fun d => gd b m0 β d) :=
      Finset.le_sup' _ h0
    dsimp [genWindowU]
    omega

/-- 窗口函数 `ψ_{α,β}(t') = (Φ(α * Q1 + g)(t'))_{g ∈ I_β}`，纸面 (2.1) 的 `ψ`。 -/
def genPsi (b m0 β : ℕ) (W : Window b m0 β) (α : ℕ)
    (δ : ℕ → Equiv.Perm σ) (t : σ) : Fin (W.U - W.L) → σ :=
  fun g => δ (windowOffset m0 b α + W.L + g.val) t

/-- 接受位 `a_{α,β}(t') = [α * K1 + β = r0 ∧ t' ∈ F]`，纸面 (2.1) 的 `a`。 -/
noncomputable def genAcceptBit (m0 b r0 β α : ℕ) (F : Set σ) (t : σ) : Bool := by
  classical
  exact decide (α * K1 m0 b + β = r0 ∧ t ∈ F)

/-- 一层的全部标签 `(ψ, a)`：枚举 `α < A1`，状态由可达性覆盖全 `σ`。 -/
noncomputable def genLabels [Finite σ] (b m0 β : ℕ) (W : Window b m0 β)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r0 : ℕ) :
    Finset ((Fin (W.U - W.L) → σ) × Bool) := by
  classical
  letI := Fintype.ofFinite σ
  exact ((Finset.range (A1 m0 b)).product Finset.univ).image
    (fun z : ℕ × σ => (genPsi b m0 β W z.1 δ z.2,
      genAcceptBit m0 b r0 β z.1 F z.2))

/-- 第 `β` 层（`0 ≤ β < K1`）的标签数 `n_β`。 -/
noncomputable def genNBeta [Finite σ] (b m0 β : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r0 : ℕ) : ℕ :=
  (genLabels b m0 β (genWindow b m0 β hb) δ F r0).card

/-- GW 公式右端（不含乘底律的尾项 `t * accP`）：`∑_{β < K1} n_β`。 -/
noncomputable def genGW [Finite σ] (b m0 : ℕ) (hb : 0 < b)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (r0 : ℕ) : ℕ :=
  ∑ β ∈ Finset.range (K1 m0 b), genNBeta b m0 β hb δ F r0

section GenWindowLemmas

variable {b m0 β d : ℕ}

/-- 参数系：`¬ b ∣ m0` 给出 `A1 < b` 与 `Q1 ≥ 2`；`GenHyp` 即 `Coprime K1 b`。 -/
theorem gen_params (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hgen : GenHyp m0 b) :
    0 < A1 m0 b ∧ A1 m0 b < b ∧ A1 m0 b ∣ b ∧ b = Q1 m0 b * A1 m0 b ∧
      m0 = K1 m0 b * A1 m0 b ∧ Nat.Coprime (K1 m0 b) b ∧ 2 ≤ Q1 m0 b ∧
      0 < K1 m0 b := by
  have hA1pos : 0 < A1 m0 b := Nat.gcd_pos_of_pos_left b hm0
  have hdvd_b : A1 m0 b ∣ b := Nat.gcd_dvd_right m0 b
  have hdvd_m : A1 m0 b ∣ m0 := Nat.gcd_dvd_left m0 b
  have hb_eq : b = Q1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_b).symm
  have hm_eq : m0 = K1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_m).symm
  have hcop : Nat.Coprime (K1 m0 b) b := hgen
  have hAle : A1 m0 b ≤ b := Nat.le_of_dvd (by omega) hdvd_b
  have hAlt : A1 m0 b < b := by
    rcases lt_or_eq_of_le hAle with h | h
    · exact h
    · exfalso
      apply hbn0
      rw [← h]
      exact hdvd_m
  have hKpos : 0 < K1 m0 b := Nat.div_pos (Nat.le_of_dvd hm0 hdvd_m) hA1pos
  have hQ2 : 2 ≤ Q1 m0 b := by
    have hQpos : 0 < Q1 m0 b := Nat.div_pos hAle hA1pos
    by_contra hlt
    have hQ1 : Q1 m0 b = 1 := by omega
    apply hbn0
    rw [hb_eq, hQ1, one_mul]
    exact hdvd_m
  exact ⟨hA1pos, hAlt, hdvd_b, hb_eq, hm_eq, hcop, hQ2, hKpos⟩

/-- 值有界：`gd b m0 β d < Q1`（`β < K1`、`d < b`）。直接界：
`β*b+d < K1*b = m0*Q1`，除以 `m0` 即得；不依赖 `2 ≤ A1`。 -/
theorem gd_lt_genWindow (hm0 : 0 < m0) (hβ : β < K1 m0 b) (hd : d < b) :
    gd b m0 β d < Q1 m0 b := by
  have hdvd_b : A1 m0 b ∣ b := Nat.gcd_dvd_right m0 b
  have hdvd_m : A1 m0 b ∣ m0 := Nat.gcd_dvd_left m0 b
  have hb_eq : b = Q1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_b).symm
  have hm_eq : m0 = K1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_m).symm
  have hlt : β * b + d < K1 m0 b * b := by
    have h1 : (β + 1) * b ≤ K1 m0 b * b := Nat.mul_le_mul_right b (by omega)
    have h2 : β * b + d < (β + 1) * b := by
      rw [add_mul, one_mul]
      omega
    omega
  have heq : Q1 m0 b * m0 = K1 m0 b * b := by
    calc Q1 m0 b * m0 = Q1 m0 b * (K1 m0 b * A1 m0 b) :=
          congrArg (fun x => Q1 m0 b * x) hm_eq
      _ = K1 m0 b * (Q1 m0 b * A1 m0 b) := by ring
      _ = K1 m0 b * b := by rw [← hb_eq]
  unfold gd
  rw [Nat.div_lt_iff_lt_mul hm0, heq]
  exact hlt

/-- 完整值域窗口（W4 泛化）：只需 `0 < b` 与 `0 < m0`。 -/
theorem genWindow_complete (hb : 0 < b) (hm : 0 < m0) :
    (genWindow b m0 β hb).Complete := by
  intro g
  have hne : (Finset.range b).Nonempty := ⟨0, Finset.mem_range.2 hb⟩
  have h0mem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.2 hb
  have hLdef : (genWindow b m0 β hb).L = genWindowL b m0 β hb := rfl
  have hUdef : (genWindow b m0 β hb).U = genWindowU b m0 β hb := rfl
  have hL0 : genWindowL b m0 β hb = gd b m0 β 0 := by
    apply le_antisymm
    · exact Finset.inf'_le _ h0mem
    · obtain ⟨dmin, hdmin, hdeq⟩ :=
        Finset.exists_mem_eq_inf' (s := Finset.range b) hne (fun d => gd b m0 β d)
      unfold genWindowL
      rw [hdeq]
      exact gd_mono (Nat.zero_le dmin)
  have hSup : (Finset.range b).sup' ⟨0, h0mem⟩ (fun d => gd b m0 β d)
      = gd b m0 β (b - 1) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro d hd
      exact gd_mono (by have := Finset.mem_range.1 hd; omega)
    · have hmem : b - 1 ∈ Finset.range b := Finset.mem_range.2 (by omega)
      exact Finset.le_sup' _ hmem
  constructor
  · intro hg
    rw [Finset.mem_Ico, hLdef, hUdef] at hg
    obtain ⟨hLg, hgU⟩ := hg
    have hivt : ∀ d : ℕ, d < b → gd b m0 β 0 ≤ g →
        g ≤ gd b m0 β d → ∃ i : ℕ, i < b ∧ gd b m0 β i = g := by
      intro d
      induction d with
      | zero =>
          intro _ h0 h1
          exact ⟨0, hb, le_antisymm h0 h1⟩
      | succ n ih =>
          intro hn h0 h1
          by_cases hle : g ≤ gd b m0 β n
          · obtain ⟨i, hi, hgi⟩ := ih (by omega) h0 hle
            exact ⟨i, hi, hgi⟩
          · have hstep := gd_succ_le (b := b) (m := m0) (β := β) (d := n) hm
            exact ⟨n + 1, hn, by omega⟩
    apply hivt (b - 1) (by omega)
    · rw [← hL0]
      exact hLg
    · have hgU' : g < genWindowU b m0 β hb := hgU
      unfold genWindowU at hgU'
      rw [hSup] at hgU'
      omega
  · intro hg
    obtain ⟨d, hd, hgd⟩ := hg
    rw [Finset.mem_Ico, hLdef, hUdef]
    constructor
    · rw [← hgd]
      exact Finset.inf'_le _ (Finset.mem_range.2 hd)
    · rw [← hgd]
      have hmem : d ∈ Finset.range b := Finset.mem_range.2 hd
      have hle := Finset.le_sup' (fun d => gd b m0 β d) hmem
      unfold genWindowU
      omega

/-- `Q1 = 1`（即 `A1 = b`）单点窗口：`Finset.Ico L U = {0}`（W5 泛化）。 -/
theorem genWindow_singleton_of_Q1_eq_one (hb : 0 < b) (hβ : β < K1 m0 b)
    (hQ : Q1 m0 b = 1) :
    Finset.Ico (genWindow b m0 β hb).L (genWindow b m0 β hb).U = {0} := by
  have hdvd_b : A1 m0 b ∣ b := Nat.gcd_dvd_right m0 b
  have hdvd_m : A1 m0 b ∣ m0 := Nat.gcd_dvd_left m0 b
  have hb_eq : b = Q1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_b).symm
  have hm_eq : m0 = K1 m0 b * A1 m0 b := (Nat.div_mul_cancel hdvd_m).symm
  rw [hQ, one_mul] at hb_eq
  have hA1 : A1 m0 b = b := hb_eq.symm
  have hm0eq : m0 = K1 m0 b * b := by
    calc m0 = K1 m0 b * A1 m0 b := hm_eq
      _ = K1 m0 b * b := congrArg (fun x => K1 m0 b * x) hA1
  have hconst : ∀ d ∈ Finset.range b, gd b m0 β d = 0 := by
    intro d hdmem
    unfold gd
    rw [Nat.div_eq_of_lt]
    have hd : d < b := Finset.mem_range.1 hdmem
    rw [hm0eq]
    have h1 : (β + 1) * b ≤ K1 m0 b * b := Nat.mul_le_mul_right b (by omega)
    have h2 : β * b + d < (β + 1) * b := by
      rw [add_mul, one_mul]
      omega
    omega
  have hL : genWindowL b m0 β hb = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.2 hb
    exact (Finset.inf'_le _ h0).trans (by rw [hconst 0 h0])
  have hU : genWindowU b m0 β hb = 1 := by
    dsimp [genWindowU]
    have hsup : (Finset.range b).sup' ⟨0, Finset.mem_range.2 hb⟩
        (fun d => gd b m0 β d) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup'_le
      intro d hd
      rw [hconst d hd]
    omega
  have hL' : (genWindow b m0 β hb).L = 0 := hL
  have hU' : (genWindow b m0 β hb).U = 1 := hU
  rw [hL', hU']
  ext x
  simp only [Finset.mem_Ico, Finset.mem_singleton]
  omega

end GenWindowLemmas

#print axioms gen_params
#print axioms gd_lt_genWindow
#print axioms genWindow_complete
#print axioms genWindow_singleton_of_Q1_eq_one

end PPSpec
