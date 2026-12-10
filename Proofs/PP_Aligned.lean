import Proofs.PermSC_Iter
import Proofs.PermSC_Nerode
import Proofs.PermSC_ZLower

/-!
# r24 pp 阶段 E：对齐退化 `s = p`（一步）

冻结陈述见 `PPSpec.sc_LP_window_aligned`（`PP-stmt-frozen.lean`）。
方案 `plan.md` §6.1：不走窗口计数，由已发布的 `PermSC.sc_LP_aligned`
（`z = 1`）加 `sc_one_eq_card_Cmin`、`accP_eq_card_Acc` 十几行推出，
甚至不需要 `hmin` 与窗口机械。本模块只需复述 `MinimalPresenter`
的结构形状（可达 + `beh` 单射）作为冻结陈述的前提，
不另起 `sc`/`LP` 定义。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPAligned

open EJC28P12
open PermSC

variable {σ : Type*} [Finite σ]

/-- presenter 的最强可达条件：每个状态都由某个整数从初始态读到。
与冻结稿 `PPSpec.Reachable` 逐字一致（本阶段不证明，PP_Main 阶段统一）。 -/
def Reachable (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) : Prop :=
  ∀ t : σ, ∃ N : ℕ, run b δ N c0 = t

/-- 最小 DFA 前提的可操作形式：全可达，且不同状态有不同行为。
与冻结稿 `PPSpec.MinimalPresenter` 逐字一致。 -/
structure MinimalPresenter (b : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) : Prop where
  reachable : Reachable b δ c0
  beh_injective : Function.Injective (beh b δ F)

/-- `s=p` 的一步窗口公式（冻结陈述 `sc_LP_window_aligned`）：
由 `window` 在 `s=p` 时化为单坐标。一般 `z` 由 `PermSC.sc_LP_mul_pow` /
`sc_LP_aligned` 的迭代给出。证明在 `plan.md` §6.1 的推论路线：
`sc_LP_aligned`（`z=1`）+ `sc_one_eq_card_Cmin` + `accP_eq_card_Acc`，
不使用 `hmin`（全可达/`beh` 单射对此退化不需要）。 -/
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

end PPAligned
