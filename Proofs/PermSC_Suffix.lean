import Proofs.PermSC_Nerode

/-!
# PermSC M4：后缀实现（纸面证明引理 5，`GroupSC_Suffix` 的非交换版）

对应方案 plan.md 模块表 M4：

* `exists_suffix_C`（引理 5）：对充分大的 `ℓ`，给定 `C`、`p ∈ Pgrp`，存在 `e < b^ℓ`
  使 `D = C b^ℓ + e` 满足 `D % m = r` 且 `Phi (D / m) = p`。
  `GroupSC_Suffix.exists_suffix_C` 的重写，只把 `window_Phi` 换成 `PermSC` 的版本；
* `exists_suffix_run`：`p = Phi u` 时同一个后缀对所有状态同时有效：
  `∀ s, run (D / m) s = run u s`；
* `exists_suffix_sep`：`beh s ≠ beh s'` 时存在后缀，使 `D / m` 读出的整数恰好被
  `s`、`s'` 之一接受（命题 2 第 2、4 类、乘底律成员商两两不同；
  不需要稳定子，最小性直接给区分整数）；
* `exists_suffix_acc`：`beh s` 非空时存在后缀被 `s` 接受（命题 2 第 3 类）。

所有结论都是 `∃ ℓ0, ∀ ℓ ≥ ℓ0, …`，下游可再取 `max` 满足 `ℓ ≥ z` 之类的下界。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PermSC

open EJC28P12

variable {σ : Type*}

/-- 引理 5：`ℓ ≥ 2 m b^(|Pgrp|-1) + 2 m` 时（此时 `b^ℓ > 2 m Q + m + r`），
存在 `e < b^ℓ` 使 `D = C b^ℓ + e` 满足 `D % m = r` 且 `Phi (D / m) = p`。 -/
lemma exists_suffix_C [Finite σ] {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ} (hδ0 : δ 0 = 1)
    (m r C : ℕ) (p : Equiv.Perm σ) (hm : 0 < m) (hr : r < m) (hp : p ∈ Pgrp b δ) :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      Phi b δ ((C * b ^ ℓ + e) / m) = p := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = b ^ (Nat.card (Pgrp b δ) - 1) := ⟨_, rfl⟩
  refine ⟨2 * (m * Q) + 2 * m, fun ℓ hℓ => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ ℓ := ⟨_, rfl⟩
  have hlB : ℓ < B := by rw [hB]; exact Nat.lt_pow_self (by omega)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (C * B + (m - 1)) / m := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (C * B + (m - 1)) m
  have hml := Nat.mod_lt (C * B + (m - 1)) hm
  rw [← hlam] at hdm
  obtain ⟨q, hq1, hq2, hqPhi⟩ := window_Phi b δ hb hδ0 lam p hp
  rw [← hQ] at hq2
  have hle0 : m * lam ≤ m * q := Nat.mul_le_mul_left m hq1
  have hle1 : m * (q + 1) ≤ m * (lam + 2 * Q) := Nat.mul_le_mul_left m (by omega)
  have e1 : m * (q + 1) = m * q + m := by ring
  have e2 : m * (lam + 2 * Q) = m * lam + 2 * (m * Q) := by ring
  have hCB : C * B ≤ m * q + r := by omega
  have hlt : m * q + r < C * B + B := by omega
  have hsum : C * B + (m * q + r - C * B) = m * q + r := by omega
  refine ⟨m * q + r - C * B, by omega, ?_, ?_⟩
  · rw [← hB, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    exact hqPhi

/-- 给定整数 `u`，同一个后缀 `e` 使 `D / m` 在所有状态上的作用与 `u` 相同。 -/
lemma exists_suffix_run [Finite σ] {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ}
    (hδ0 : δ 0 = 1) (m r C : ℕ) (hm : 0 < m) (hr : r < m) (u : ℕ) :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      ∀ s : σ, run b δ ((C * b ^ ℓ + e) / m) s = run b δ u s := by
  obtain ⟨ℓ0, h⟩ := exists_suffix_C hb hδ0 m r C (Phi b δ u) hm hr (Phi_mem_Pgrp b δ u hb)
  refine ⟨ℓ0, fun ℓ hℓ => ?_⟩
  obtain ⟨e, he, hmod, hPhi⟩ := h ℓ hℓ
  exact ⟨e, he, hmod, fun s => by simp only [run_eq_Phi, hPhi]⟩

/-- 区分后缀：`beh s ≠ beh s'` 时存在 `e`，`D = C b^ℓ + e` 满足 `D % m = r`，
且 `D / m` 读出的整数恰被 `s`、`s'` 之一接受。 -/
lemma exists_suffix_sep [Finite σ] {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ}
    (hδ0 : δ 0 = 1) (F : Set σ) (m r C : ℕ) (hm : 0 < m) (hr : r < m) {s s' : σ}
    (h : beh b δ F s ≠ beh b δ F s') :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      (run b δ ((C * b ^ ℓ + e) / m) s ∈ F ↔ run b δ ((C * b ^ ℓ + e) / m) s' ∉ F) := by
  obtain ⟨u, hu⟩ : ∃ u, ¬ (u ∈ beh b δ F s ↔ u ∈ beh b δ F s') := by
    by_contra hcon
    push Not at hcon
    exact h (Set.ext hcon)
  obtain ⟨ℓ0, h0⟩ := exists_suffix_run hb hδ0 m r C hm hr u
  refine ⟨ℓ0, fun ℓ hℓ => ?_⟩
  obtain ⟨e, he, hmod, hrun⟩ := h0 ℓ hℓ
  refine ⟨e, he, hmod, ?_⟩
  rw [hrun s, hrun s']
  have hu' : ¬ (run b δ u s ∈ F ↔ run b δ u s' ∈ F) := hu
  tauto

/-- 接受后缀：`beh s` 非空时存在 `e`，`D = C b^ℓ + e` 满足 `D % m = r`，
且 `D / m` 读出的整数被 `s` 接受。 -/
lemma exists_suffix_acc [Finite σ] {b : ℕ} (hb : 2 ≤ b) {δ : ℕ → Equiv.Perm σ}
    (hδ0 : δ 0 = 1) (F : Set σ) (m r C : ℕ) (hm : 0 < m) (hr : r < m) {s : σ}
    (hs : (beh b δ F s).Nonempty) :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      run b δ ((C * b ^ ℓ + e) / m) s ∈ F := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨ℓ0, h0⟩ := exists_suffix_run hb hδ0 m r C hm hr u
  refine ⟨ℓ0, fun ℓ hℓ => ?_⟩
  obtain ⟨e, he, hmod, hrun⟩ := h0 ℓ hℓ
  exact ⟨e, he, hmod, by rw [hrun s]; exact hu⟩

end PermSC
