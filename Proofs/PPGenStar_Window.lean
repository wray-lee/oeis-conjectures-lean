import Proofs.PPGenStar_Basic
import Proofs.PP_Coord

/-!
# r26 genstar 阶段 2：`ℓ*` 步窗口（纸面 §9 `g^*`、`I^*`、`Ψ^*`）

本模块是 `PPGen_Window` 的 `ℓ*` 步对应物（参数替换：一步数字 `d < b` 换成长度 `Ls`
的块 `E < b^Ls`，`gd b m0 β d = ⌊(βb+d)/m0⌋` 换成 `genGstar = ⌊(β b^Ls + E)/m0⌋`）。
最终在 `Ls = lstar b m0`、`Δ = genDelta b m0` 处实例化。

- `genGstar`：`g^*_{β^*}(E) = ⌊(β^* b^{ℓ*} + E)/m0⌋`；
- `GenStarWindow`：完整值域窗口 `[L^*, U^*)`，端点为 `genGstar` 在 `E < b^Ls` 上的
  最小值与最大值加一（照 `genWindow_complete` 证明完整性，只需 `0 < b^Ls`、`0 < m0`）；
- `genStarPsi`：纸面 `Ψ^*_{α^*,β^*}(t') = (Φ(α^*Δ^* + g)(t'))_{g ∈ I^*}`——
  `Φ(n)(t) = run b δ n t`，故坐标用 `run b δ (α*Δ + L + g) t`（不是一步的 `δ`）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-- `g^*_{β^*}(E) = ⌊(β^* * b^Ls + E) / m0⌋`（纸面 `g^*_{β^*}(E)`）。 -/
def genGstar (b m0 β Ls E : ℕ) : ℕ := (β * b ^ Ls + E) / m0

/-- 非空 `ℓ*` 步窗口端点 `(L, U)`。 -/
structure GenStarWindow (b m0 β Ls : ℕ) where
  L : ℕ
  U : ℕ
  L_lt_U : L < U

/-- 窗口完整性：`[W.L, W.U)` 恰好等于 `{genGstar β Ls E | E < b^Ls}`。 -/
def GenStarWindow.Complete {b m0 β Ls : ℕ} (W : GenStarWindow b m0 β Ls) : Prop :=
  ∀ g : ℕ, g ∈ Finset.Ico W.L W.U ↔ ∃ E : ℕ, E < b ^ Ls ∧ genGstar b m0 β Ls E = g

/-- 窗口下端点 `L^* = min_{0 ≤ E < b^Ls} g^*_{β^*}(E)`。 -/
def genStarWindowL (b m0 β Ls : ℕ) (hB : 0 < b ^ Ls) : ℕ :=
  (Finset.range (b ^ Ls)).inf' ⟨0, Finset.mem_range.2 hB⟩ (fun E => genGstar b m0 β Ls E)

/-- 窗口上端点 `U^* = 1 + max_{0 ≤ E < b^Ls} g^*_{β^*}(E)`。 -/
def genStarWindowU (b m0 β Ls : ℕ) (hB : 0 < b ^ Ls) : ℕ :=
  (Finset.range (b ^ Ls)).sup' ⟨0, Finset.mem_range.2 hB⟩ (fun E => genGstar b m0 β Ls E) + 1

/-- 完整值域窗口 `[genStarWindowL, genStarWindowU)`。 -/
def genStarWindow (b m0 β Ls : ℕ) (hB : 0 < b ^ Ls) : GenStarWindow b m0 β Ls where
  L := genStarWindowL b m0 β Ls hB
  U := genStarWindowU b m0 β Ls hB
  L_lt_U := by
    have h0 : 0 ∈ Finset.range (b ^ Ls) := Finset.mem_range.2 hB
    have hle1 : genStarWindowL b m0 β Ls hB ≤ genGstar b m0 β Ls 0 :=
      Finset.inf'_le _ h0
    have hle2 : genGstar b m0 β Ls 0 ≤
        (Finset.range (b ^ Ls)).sup' ⟨0, h0⟩ (fun E => genGstar b m0 β Ls E) :=
      Finset.le_sup' _ h0
    dsimp [genStarWindowU]
    omega

/-- 窗口函数 `Ψ^*_{α^*,β^*}(t') = (Φ(α^*Δ^* + g)(t'))_{g ∈ I^*}`；本模块参数化为
偏移步长 `Δ`（最终实例化 `Δ = genDelta b m0`），`Φ(n)(t) = run b δ n t`。 -/
def genStarPsi (b m0 β Ls : ℕ) (W : GenStarWindow b m0 β Ls) (Δ α : ℕ)
    (δ : ℕ → Equiv.Perm σ) (t : σ) : Fin (W.U - W.L) → σ :=
  fun g => run b δ (α * Δ + W.L + g.val) t

section GenStarWindowLemmas

variable {b m0 β E Ls : ℕ}

/-- `genGstar` 关于块值单调。 -/
lemma genGstar_mono : Monotone (fun E => genGstar b m0 β Ls E) := by
  intro a c hac
  unfold genGstar
  exact Nat.div_le_div_right (by omega)

/-- 相邻差至多 1（`0 < m0` 下对一切 `E` 成立）。 -/
lemma genGstar_succ_le (hm : 0 < m0) :
    genGstar b m0 β Ls (E + 1) ≤ genGstar b m0 β Ls E + 1 := by
  unfold genGstar
  have hx : β * b ^ Ls + (E + 1) = β * b ^ Ls + E + 1 := by ring
  have h1 : (β * b ^ Ls + E + 1) / m0 ≤ (β * b ^ Ls + E + m0) / m0 :=
    Nat.div_le_div_right (by omega)
  have h2 : (β * b ^ Ls + E + m0) / m0 = (β * b ^ Ls + E) / m0 + 1 := by
    have h := Nat.add_mul_div_left (β * b ^ Ls + E) 1 hm
    simpa using h
  rw [hx]
  omega

/-- 完整值域窗口：端点即首尾值，正向由单调性加相邻差 ≤ 1 的无洞覆盖（discrete IVT）。
骨架同 `genWindow_complete`，范围换成 `E < b^Ls`。 -/
theorem genStarWindow_complete (hB : 0 < b ^ Ls) (hm : 0 < m0) :
    (genStarWindow b m0 β Ls hB).Complete := by
  intro g
  have hne : (Finset.range (b ^ Ls)).Nonempty := ⟨0, Finset.mem_range.2 hB⟩
  have h0mem : (0 : ℕ) ∈ Finset.range (b ^ Ls) := Finset.mem_range.2 hB
  have hLdef : (genStarWindow b m0 β Ls hB).L = genStarWindowL b m0 β Ls hB := rfl
  have hUdef : (genStarWindow b m0 β Ls hB).U = genStarWindowU b m0 β Ls hB := rfl
  have hL0 : genStarWindowL b m0 β Ls hB = genGstar b m0 β Ls 0 := by
    apply le_antisymm
    · exact Finset.inf'_le _ h0mem
    · obtain ⟨Emin, hEmin, hdeq⟩ :=
        Finset.exists_mem_eq_inf' (s := Finset.range (b ^ Ls)) hne
          (fun E => genGstar b m0 β Ls E)
      unfold genStarWindowL
      rw [hdeq]
      exact genGstar_mono (Nat.zero_le Emin)
  have hSup : (Finset.range (b ^ Ls)).sup' ⟨0, h0mem⟩ (fun E => genGstar b m0 β Ls E)
      = genGstar b m0 β Ls (b ^ Ls - 1) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro E hE
      exact genGstar_mono (by have := Finset.mem_range.1 hE; omega)
    · have hmem : b ^ Ls - 1 ∈ Finset.range (b ^ Ls) := Finset.mem_range.2 (by omega)
      exact Finset.le_sup' _ hmem
  constructor
  · intro hg
    rw [Finset.mem_Ico, hLdef, hUdef] at hg
    obtain ⟨hLg, hgU⟩ := hg
    have hivt : ∀ E : ℕ, E < b ^ Ls → genGstar b m0 β Ls 0 ≤ g →
        g ≤ genGstar b m0 β Ls E → ∃ i : ℕ, i < b ^ Ls ∧ genGstar b m0 β Ls i = g := by
      intro E
      induction E with
      | zero =>
          intro _ h0 h1
          exact ⟨0, hB, le_antisymm h0 h1⟩
      | succ n ih =>
          intro hn h0 h1
          by_cases hle : g ≤ genGstar b m0 β Ls n
          · obtain ⟨i, hi, hgi⟩ := ih (by omega) h0 hle
            exact ⟨i, hi, hgi⟩
          · have hstep := genGstar_succ_le (b := b) (m0 := m0) (β := β) (Ls := Ls)
              (E := n) hm
            exact ⟨n + 1, hn, by omega⟩
    apply hivt (b ^ Ls - 1) (by omega)
    · rw [← hL0]
      exact hLg
    · have hgU' : g < genStarWindowU b m0 β Ls hB := hgU
      unfold genStarWindowU at hgU'
      rw [hSup] at hgU'
      omega
  · intro hg
    obtain ⟨E, hE, hgd⟩ := hg
    rw [Finset.mem_Ico, hLdef, hUdef]
    constructor
    · rw [← hgd]
      exact Finset.inf'_le _ (Finset.mem_range.2 hE)
    · rw [← hgd]
      have hmem : E ∈ Finset.range (b ^ Ls) := Finset.mem_range.2 hE
      have hle := Finset.le_sup' (fun E => genGstar b m0 β Ls E) hmem
      unfold genStarWindowU
      omega

end GenStarWindowLemmas

#print axioms genStarWindow_complete

end PPSpec
