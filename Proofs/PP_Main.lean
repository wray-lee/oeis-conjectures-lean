import Proofs.PP_Count
import Proofs.PermSC_Iter
import Proofs.PermSC_Nerode

/-!
# r24 pp 阶段 D：主定理组装

冻结陈述（`sc_LP_empty`、`sc_LP_window`、`sc_LP_window_aligned`）逐字照搬
`PP-stmt-frozen.lean`，不改动。证明路线：
- `sc_LP_empty`：阶段 D-Count 的 `sc_LP_empty_count`（`XP = ∅ → LP = ∅ → sc = 1`）；
- `sc_LP_window`：`sc_eq_card_range_layerKey`（阶段 C 的 L5b，经
  `sc_eq_card_qT` 与 `card_range_eq_of_ker`）接 `card_range_layerKey_eq_sum`
  （阶段 D-Count 的 N3）；
- `sc_LP_window_aligned`：`PermSC.sc_LP_aligned`（`z = 1`）+
  `sc_one_eq_card_Cmin` + `accP_eq_card_Acc`（plan §6.1 推论路线，不用窗口机械）。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

section Main

variable [Finite σ]

/-- 空语言退化。 -/
theorem sc_LP_empty (b k s r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F (k * b ^ s) r) = 1 :=
  sc_LP_empty_count b k s r δ c0 F hF

/-- 主定理：非空语言的完全幂窗口公式。最小 presenter 用可达性 + beh 单射表达。 -/
theorem sc_LP_window (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hp : 2 ≤ p) (hs : 1 ≤ s) (hsp : s < p)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F (k * q ^ s) r) =
      ∑ β ∈ Finset.range k,
        nBeta b q p s k β (by rw [hb]; exact pow_pos (by omega) p) δ F r := by
  have hm : 0 < k * q ^ s := Nat.mul_pos hk (pow_pos (by omega) s)
  have hb0 : 0 < b := by
    rw [hb]; exact pow_pos (by omega) p
  calc sc (LP b δ c0 F (k * q ^ s) r)
      = Nat.card (Set.range (layerKey b q p s k r hb0 hk δ c0 F)) :=
        sc_eq_card_range_layerKey b q p s k r hb hq hs hsp hk hkq hm hr
          δ c0 F hδ0 hmin hne hb0
    _ = ∑ β ∈ Finset.range k, nBeta b q p s k β hb0 δ F r :=
        card_range_layerKey_eq_sum b q p s k r hb0 hk hm δ c0 F hmin.reachable
    _ = ∑ β ∈ Finset.range k,
          nBeta b q p s k β (by rw [hb]; exact pow_pos (by omega) p) δ F r := rfl

end Main

section Aligned

variable [Finite σ]

/-- `s=p` 的一步窗口公式：由 `window` 在 `s=p` 时化为单坐标。
一般 `z` 由 `PermSC.sc_LP_mul_pow`/`sc_LP_aligned` 的迭代给出。 -/
theorem sc_LP_window_aligned (b q p k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hp : 0 < p) (hk : 0 < k)
    (hkq : Nat.Coprime k q) (hr : r < k * b)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F (k * b) r) =
      k * Nat.card (Cmin b δ c0 F) + Nat.card (Acc b δ c0 F) := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ q ^ p := by
        refine le_trans (Nat.pow_le_pow_right (by norm_num) hp) ?_
        exact Nat.pow_le_pow_left (by omega) p
  have hkb : Nat.Coprime k b := hb ▸ Nat.Coprime.pow_right p hkq
  have hacc : 0 < accP b δ c0 F := (accP_pos_iff hb2 hδ0 c0 F).2 hne
  have h := sc_LP_aligned b δ c0 F k 1 r hb2 hδ0 hk hkb (by simpa using hr) hacc
  rw [sc_one_eq_card_Cmin hb2 hδ0 c0 F, accP_eq_card_Acc hb2 hδ0 c0 F] at h
  simpa using h

end Aligned

#print axioms sc_LP_empty
#print axioms sc_LP_window
#print axioms sc_LP_window_aligned

end PPSpec
