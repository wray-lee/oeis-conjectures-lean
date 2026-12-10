import Proofs.EJC_28_3_P12_Long_M5c

/-!
# r24 pp 阶段 A：窗口 W1–W5

冻结定义（`Window`、`Window.Complete`、`windowL`、`windowU`、`window`）逐字照搬
`PP-stmt-frozen.lean`；端点（`L = windowL`、`U = windowU`）即冻结稿定义。
本模块补 `Window.Complete (window …)`（W4）与 `s = p` 单点窗口（W5），
以及参数正性（W1）、值有界（W2）、相邻差至多 1（W3）。`gd` 复用
`EJC28P12.gd`，不另起定义。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12

/-- 非空窗口的端点 `(L, U)`（仅含有序端点数据，不含 `sorry`）。 -/
structure Window (b m β : ℕ) where
  L : ℕ
  U : ℕ
  L_lt_U : L < U

/-- 窗口完整性谓词：半开区间 `[W.L, W.U)` 恰好等于 `{gd b m β d | d < b}`。 -/
def Window.Complete {b m β : ℕ} (W : Window b m β) : Prop :=
  ∀ g : ℕ, g ∈ Finset.Ico W.L W.U ↔ ∃ d : ℕ, d < b ∧ gd b m β d = g

/-- 窗口下端点 `L_β = min_{0 ≤ d < b} g_β(d)`（无 `sorry` 的可计算定义，需 `0 < b` 守卫）。 -/
def windowL (b q s k β : ℕ) (hb : 0 < b) : ℕ :=
  (Finset.range b).inf' ⟨0, Finset.mem_range.2 hb⟩ (fun d => gd b (k * q ^ s) β d)

/-- 窗口上端点 `U_β = 1 + max_{0 ≤ d < b} g_β(d)`（无 `sorry` 的可计算定义，需 `0 < b` 守卫）。 -/
def windowU (b q s k β : ℕ) (hb : 0 < b) : ℕ :=
  (Finset.range b).sup' ⟨0, Finset.mem_range.2 hb⟩ (fun d => gd b (k * q ^ s) β d) + 1

/-- 完整值域窗口 `[windowL, windowU)`，不能删去首坐标；单点窗口（`U - L = 1`）允许。
定义本身不含 `sorry`，只需 `0 < b` 守卫；在 `b = q^p` 且 `β < k` 下满足 `Window.Complete`。 -/
def window (b q s k β : ℕ) (hb : 0 < b) : Window b (k * q ^ s) β where
  L := windowL b q s k β hb
  U := windowU b q s k β hb
  L_lt_U := by
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.2 hb
    have hle1 : windowL b q s k β hb ≤ gd b (k * q ^ s) β 0 :=
      Finset.inf'_le _ h0
    have hle2 : gd b (k * q ^ s) β 0 ≤
        (Finset.range b).sup' ⟨0, h0⟩ (fun d => gd b (k * q ^ s) β d) :=
      Finset.le_sup' _ h0
    dsimp [windowU]
    omega

section WindowLemmas

variable {b q p s k β d m : ℕ}

/-- W1：参数正性（`s < p` 时两幂均至少为 2，且 `b` 可拆为两幂之积）。 -/
theorem pow_params (hq : 2 ≤ q) (hs : 1 ≤ s) (hsp : s < p) (hk : 0 < k) :
    2 ≤ q ^ s ∧ 2 ≤ q ^ (p - s) ∧ q ^ p = q ^ s * q ^ (p - s) ∧ 0 < k * q ^ s := by
  have hqs : 2 ≤ q ^ s := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ q ^ s := Nat.pow_le_pow_left (by omega) s
  have hqps : 2 ≤ q ^ (p - s) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (p - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ q ^ (p - s) := Nat.pow_le_pow_left (by omega) (p - s)
  refine ⟨hqs, hqps, ?_, Nat.mul_pos hk (by omega)⟩
  rw [← pow_add]
  congr 1
  omega

/-- W2：值有界，统一覆盖 `s < p` 与 `s = p`（后者取 `Q = 1, qs = b`，结论即 `gd < 1`）。
复用 `EJC28P12.gd_lt`，故 `gd ≤ q^(p-s) - 1` 由此直接得到。 -/
theorem gd_lt_window (hb : b = q ^ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hsp : s ≤ p)
    (hβ : β < k) (hd : d < b) :
    gd b (k * q ^ s) β d < q ^ (p - s) := by
  have hbQ : b = q ^ (p - s) * q ^ s := by
    rw [hb, ← pow_add]
    congr 1
    omega
  have hqs : 2 ≤ q ^ s := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ q ^ s := Nat.pow_le_pow_left (by omega) s
  exact gd_lt hbQ rfl hqs β d hβ hd

/-- `gd` 关于数字单调。 -/
theorem gd_mono : Monotone (fun d => gd b m β d) := by
  intro a c hac
  unfold gd
  exact Nat.div_le_div_right (by omega)

/-- W3：相邻差至多 1（`0 < m` 下对一切 `d` 成立，不需要 `β < k`）。 -/
theorem gd_succ_le (hm : 0 < m) :
    gd b m β (d + 1) ≤ gd b m β d + 1 := by
  unfold gd
  have hx : β * b + (d + 1) = β * b + d + 1 := by ring
  have h1 : (β * b + d + 1) / m ≤ (β * b + d + m) / m :=
    Nat.div_le_div_right (by omega)
  have h2 : (β * b + d + m) / m = (β * b + d) / m + 1 := by
    have h := Nat.add_mul_div_left (β * b + d) 1 hm
    simpa using h
  rw [hx]
  omega

/-- W4：完整值域窗口。端点由冻结定义即 `inf'`/`sup' + 1`；正向是端点界，
反向由单调性加相邻差 ≤ 1 的无洞覆盖（discrete IVT）。所需的只有
`0 < b` 与 `0 < k * q^s`，`β < k`、`s ≤ p` 等均非必需。 -/
theorem window_complete (hb : 0 < b) (hm : 0 < k * q ^ s) :
    (window b q s k β hb).Complete := by
  intro g
  have hne : (Finset.range b).Nonempty := ⟨0, Finset.mem_range.2 hb⟩
  have h0mem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.2 hb
  have hLdef : (window b q s k β hb).L = windowL b q s k β hb := rfl
  have hUdef : (window b q s k β hb).U = windowU b q s k β hb := rfl
  -- 单调性给出端点即首尾值
  have hL0 : windowL b q s k β hb = gd b (k * q ^ s) β 0 := by
    apply le_antisymm
    · exact Finset.inf'_le _ h0mem
    · obtain ⟨dmin, hdmin, hdeq⟩ :=
        Finset.exists_mem_eq_inf' (s := Finset.range b) hne (fun d => gd b (k * q ^ s) β d)
      unfold windowL
      rw [hdeq]
      exact gd_mono (Nat.zero_le dmin)
  have hSup : (Finset.range b).sup' ⟨0, h0mem⟩ (fun d => gd b (k * q ^ s) β d)
      = gd b (k * q ^ s) β (b - 1) := by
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
    have hivt : ∀ d : ℕ, d < b → gd b (k * q ^ s) β 0 ≤ g →
        g ≤ gd b (k * q ^ s) β d → ∃ i : ℕ, i < b ∧ gd b (k * q ^ s) β i = g := by
      intro d
      induction d with
      | zero =>
          intro _ h0 h1
          exact ⟨0, hb, le_antisymm h0 h1⟩
      | succ n ih =>
          intro hn h0 h1
          by_cases hle : g ≤ gd b (k * q ^ s) β n
          · obtain ⟨i, hi, hgi⟩ := ih (by omega) h0 hle
            exact ⟨i, hi, hgi⟩
          · have hstep := gd_succ_le (b := b) (m := k * q ^ s) (β := β) (d := n) hm
            exact ⟨n + 1, hn, by omega⟩
    apply hivt (b - 1) (by omega)
    · rw [← hL0]
      exact hLg
    · have hgU' : g < windowU b q s k β hb := hgU
      unfold windowU at hgU'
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
      have hle := Finset.le_sup' (fun d => gd b (k * q ^ s) β d) hmem
      unfold windowU
      omega

/-- W5：`s = p` 单点窗口：`Finset.Ico L U = {0}`。
路线同冻结稿 `sanity_window_aligned`：`q^(p-p) = 1`，故 `β*b+d < k*b`，
所有 `gd = 0`，从而 `windowL = 0`、`windowU = 1`。 -/
theorem window_aligned_singleton (hβ : β < k)
    (hb : 0 < q ^ p) :
    Finset.Ico (window (q ^ p) q p k β hb).L (window (q ^ p) q p k β hb).U = {0} := by
  have hconst : ∀ d ∈ Finset.range (q ^ p), gd (q ^ p) (k * q ^ p) β d = 0 := by
    intro d hd
    unfold gd
    rw [Nat.div_eq_of_lt]
    have hd' : d < q ^ p := Finset.mem_range.1 hd
    have h1 : β * q ^ p + d < β * q ^ p + q ^ p := by omega
    have h2 : β * q ^ p + q ^ p = (β + 1) * q ^ p := by ring
    have h3 : (β + 1) * q ^ p ≤ k * q ^ p :=
      Nat.mul_le_mul_right _ (by omega : β + 1 ≤ k)
    omega
  have hL : windowL (q ^ p) q p k β hb = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    have h0 : 0 ∈ Finset.range (q ^ p) := Finset.mem_range.2 hb
    exact (Finset.inf'_le _ h0).trans (by rw [hconst 0 h0])
  have hU : windowU (q ^ p) q p k β hb = 1 := by
    dsimp [windowU]
    have hsup : (Finset.range (q ^ p)).sup' ⟨0, Finset.mem_range.2 hb⟩
        (fun d => gd (q ^ p) (k * q ^ p) β d) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply Finset.sup'_le
      intro d hd
      rw [hconst d hd]
    omega
  have hL' : (window (q ^ p) q p k β hb).L = 0 := hL
  have hU' : (window (q ^ p) q p k β hb).U = 1 := hU
  rw [hL', hU']
  ext x
  simp only [Finset.mem_Ico, Finset.mem_singleton]
  omega

end WindowLemmas

end PPSpec
