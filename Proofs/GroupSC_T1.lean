import Proofs.GroupSC_Upper
import Proofs.GroupSC_Lower

/-!
# GroupSC 第一阶段：定理 A（t = 1）

对应纸面稿定理 A 的 t = 1 形式与 §0 的陪集、单点特例。
`sc_LG_t1` 由上界（GroupSC_Upper）与下界（GroupSC_Lower）夹逼得到，
不引用已发表的 EJC28P12.sc_eq。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- 定理 A，`t = 1`。`U ≠ ∅` 由 `t = 1` 蕴含（`0 / |K| = 0`），不另设假设。
假设与纸面稿一致：`b ≥ 2`、`k ≥ 1`、`gcd(k, b) = 1`、`0 ≤ r < k b^z`、`φ 0 = 0`。
这几条都不能去掉：`φ 0 = 0` 见 `EJC28P12.counterexample_zero_digit`，`gcd(k, b) = 1` 见
`EJC28P12.counterexample_prime_power`，`r < k b^z` 见纸面稿 §6.1（22 ≠ 21）。 -/
theorem sc_LG_t1 (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (ht : tCnt b φ S = 1) :
    sc (LG b φ S (k * b ^ z) r) = k * cIdx b φ S + z := by
  obtain ⟨hfin, hup⟩ := famG_upper b φ S k z r hb hφ0 hk hr ht
  have hlow := famG_lower b φ S k z r hb hφ0 hk hkb hr ht hfin
  rw [sc_eq_card_famOf]
  have heq : k * cIdx b φ S + z = z + k * cIdx b φ S := by ring
  rw [heq]
  exact le_antisymm hup hlow

/-- 纸面稿 §0：`S ∩ H` 是某个子群 `K₀` 的单个陪集 `a + K₀` 时，`t = 1`、`K = K₀`，值为 `[H : K₀] k + z`。
`K₀ ≤ H` 由 `a ∈ U ⊆ H` 推出，不另设假设。`K₀ = H`（即 `H ⊆ S`）给出 `k + z`。 -/
theorem sc_LG_coset (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (K₀ : AddSubgroup G) (a : G)
    (hU : ∀ x, x ∈ Utar b φ S ↔ x - a ∈ K₀) :
    sc (LG b φ S (k * b ^ z) r) = k * K₀.relIndex (Hgen b φ) + z := by
  have haU : a ∈ Utar b φ S := (hU a).2 (by
    rw [sub_self]; exact K₀.zero_mem)
  have haH : a ∈ Hgen b φ := Utar_subset_Hgen b φ S haU
  have hK₀H : K₀ ≤ Hgen b φ := by
    intro x hx
    have e1 : a + x - a = x := by abel
    have h1 : a + x ∈ Utar b φ S := (hU (a + x)).2 (by rw [e1]; exact hx)
    have h2 : a + x ∈ Hgen b φ := Utar_subset_Hgen b φ S h1
    have e2 : x = a + x - a := by abel
    rw [e2]; exact (Hgen b φ).sub_mem h2 haH
  have hKeq : Kstab b φ S = K₀ := by
    apply le_antisymm
    · intro x hx
      have hx2 := ((mem_Kstab_iff b φ S x).1 hx).2 a
      have hxa : x + a ∈ Utar b φ S := hx2.mpr haU
      have h3 := (hU (x + a)).1 hxa
      have e : x + a - a = x := by abel
      rwa [e] at h3
    · intro x hx
      rw [mem_Kstab_iff]
      refine ⟨hK₀H hx, fun g => ?_⟩
      rw [hU (x + g), hU g]
      have e : x + g - a = x + (g - a) := by abel
      rw [e]
      constructor
      · intro h
        have h4 := K₀.sub_mem h hx
        have e2 : x + (g - a) - x = g - a := by abel
        rwa [e2] at h4
      · intro h; exact K₀.add_mem hx h
  have hUeq : Utar b φ S = a +ᵥ (Kstab b φ S : Set G) := by
    rw [hKeq]
    ext x
    rw [hU x]
    simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    constructor
    · intro hx
      exact ⟨x - a, hx, by abel⟩
    · rintro ⟨y, hy, hyx⟩
      have e : x - a = y := by rw [← hyx]; abel
      rw [e]; exact hy
  have ht1 : tCnt b φ S = 1 := (tCnt_eq_one_iff b φ S).2 ⟨a, hUeq⟩
  have h := sc_LG_t1 b φ S k z r hb hφ0 hk hkb hr ht1
  rw [h]
  unfold cIdx
  rw [hKeq]

/-- 纸面稿 §0：单点目标 `S = {s}`、`s ∈ H` 时 `K = 0`、`c = |H|`、`t = 1`。 -/
theorem sc_LG_singleton (b : ℕ) (φ : ℕ → G) (s : G) (k z r : ℕ)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hk : 0 < k) (hkb : Nat.Coprime k b)
    (hr : r < k * b ^ z) (hs : s ∈ Hgen b φ) :
    sc (LG b φ {s} (k * b ^ z) r) = Nat.card (Hgen b φ) * k + z := by
  have hU : ∀ x, x ∈ Utar b φ {s} ↔ x - s ∈ (⊥ : AddSubgroup G) := by
    intro x
    have hxU : x ∈ Utar b φ {s} ↔ x = s := by
      simp only [Utar, Set.mem_inter_iff, Set.mem_singleton_iff, SetLike.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hs⟩⟩
    rw [hxU, AddSubgroup.mem_bot]
    constructor
    · intro h; rw [h, sub_self]
    · intro h; exact sub_eq_zero.1 h
  have h := sc_LG_coset b φ {s} k z r hb hφ0 hk hkb hr ⊥ s hU
  rw [h, AddSubgroup.relIndex_bot_left, mul_comm]

end GroupSC
