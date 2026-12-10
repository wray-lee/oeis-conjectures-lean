import Proofs.PPGen_Count
import Proofs.PermSC_Iter
import Proofs.PermSC_Nerode

/-!
# r25 genm 阶段 2B：主定理组装（§3.5 + 冻结稿三定理逐字陈述）

三条定理（`sc_gen_empty`、`sc_gen_window`、`sc_gen_window_mul`）逐字照搬冻结稿
`GenM-stmt-frozen.lean` 的陈述（参数、假设次序、结论），证明路线：
- `sc_gen_empty`：阶段 2A 的 `sc_gen_empty_count`（`XP = ∅ → LP = ∅ → sc = 1`）；
- `sc_gen_window`：`gen_params` 给出参数系，`gen_sc_eq_card_range_layerKey`
  （阶段 1B 的 L5b）接 `gen_card_range_layerKey_eq_sum`（阶段 2A 的 N3）；
- `sc_gen_window_mul`：`PermSC.sc_LP_mul_pow` 把 `m` 降到 `m0 = m / b^t`
  （分解式 `hm_eq` 与 `r / b^t < m0` 由 `hr : r < m` 与 `hm_eq` 得），再接
  `sc_gen_window`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

section Main

variable [Finite σ]

/-- 空语言退化：`XP = ∅` 时对任意一般 `m` 有 `sc = 1`。 -/
theorem sc_gen_empty (b m r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F m r) = 1 :=
  sc_gen_empty_count b m r δ c0 F hF

/-- 定理 A（充分性，单步窗口公式）：对任意底 `b ≥ 2`，若 `GenHyp m0 b`
（即 `B_b(m0) ∣ b`）且 `b ∤ m0`，则单步 GW 公式成立。 -/
theorem sc_gen_window (b m0 r0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hgen : GenHyp m0 b) (hr0 : r0 < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F m0 r0) =
      genGW b m0 (by omega) δ F r0 := by
  obtain ⟨hA1pos, -, hdvd_b, hb_eq, hm_eq, hcop, -, hKpos⟩ :=
    gen_params hb hm0 hbn0 hgen
  have hb0 : 0 < b := by omega
  calc sc (LP b δ c0 F m0 r0)
      = Nat.card (Set.range (genLayerKey b m0 r0 hb0 hKpos δ c0 F)) :=
        gen_sc_eq_card_range_layerKey b m0 r0 hb hm0 hA1pos hb_eq hm_eq hcop hr0
          δ c0 F hδ0 hmin hne hb0 hKpos
    _ = ∑ β ∈ Finset.range (K1 m0 b), genNBeta b m0 β hb0 δ F r0 :=
        gen_card_range_layerKey_eq_sum b m0 r0 hb0 hKpos hm0 hm_eq
          δ c0 F hmin.reachable
    _ = genGW b m0 (by omega) δ F r0 := rfl

/-- 定理 A（一般 `m`）：用 `t = max {j : b^j ∣ m}` 剥离 `b^t`，
配合乘底律 `PermSC.sc_LP_mul_pow` 给出 `sc(mX + r) = GW + t * accP`。 -/
theorem sc_gen_window_mul (b m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t)
    (hbn0 : ¬ b ∣ m / b ^ t) (hgen : GenHyp (m / b ^ t) b) :
    sc (LP b δ c0 F m r) =
      genGW b (m / b ^ t) (by omega) δ F (r / b ^ t) + t * accP b δ c0 F := by
  have hbpos : 0 < b := by omega
  have hpowpos : 0 < b ^ t := pow_pos hbpos t
  have hm0 : 0 < m / b ^ t := by
    by_contra hzero
    push_neg at hzero
    have hz : m / b ^ t = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz, Nat.zero_mul] at hm_eq
    omega
  have hr0 : r / b ^ t < m / b ^ t := by
    rw [Nat.div_lt_iff_lt_mul hpowpos]
    calc r < m := hr
      _ = (m / b ^ t) * b ^ t := hm_eq
  have hmul := sc_LP_mul_pow b δ c0 F (m / b ^ t) t r hb hδ0 hm0 (by
    calc r < m := hr
      _ = (m / b ^ t) * b ^ t := hm_eq)
  rw [← hm_eq] at hmul
  rw [hmul, sc_gen_window b (m / b ^ t) (r / b ^ t) hb hm0 hbn0 hgen hr0
    δ c0 F hδ0 hmin hne]

/-! ## 与冻结稿逐字一致性（`example` + `rfl` 同名定理证明） -/

/-- 一致性：冻结稿 `sc_gen_empty` 陈述与本模块同名定理类型全等。 -/
example (b m r : ℕ) (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hF : XP b δ c0 F = ∅) :
    sc (LP b δ c0 F m r) = 1 := sc_gen_empty b m r δ c0 F hF

/-- 一致性：冻结稿 `sc_gen_window` 陈述与本模块同名定理类型全等。
（`genGW` 的 `0 < b` 证据项不进入类型，`rfl` 闭合。） -/
example (b m0 r0 : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m0) (hbn0 : ¬ b ∣ m0)
    (hgen : GenHyp m0 b) (hr0 : r0 < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty) :
    sc (LP b δ c0 F m0 r0) =
      genGW b m0 (by omega) δ F r0 :=
  sc_gen_window b m0 r0 hb hm0 hbn0 hgen hr0 δ c0 F hδ0 hmin hne

/-- 一致性：冻结稿 `sc_gen_window_mul` 陈述与本模块同名定理类型全等。 -/
example (b m r : ℕ)
    (hb : 2 ≤ b) (hm : 0 < m) (hr : r < m)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (t : ℕ) (hm_eq : m = (m / b ^ t) * b ^ t)
    (hbn0 : ¬ b ∣ m / b ^ t) (hgen : GenHyp (m / b ^ t) b) :
    sc (LP b δ c0 F m r) =
      genGW b (m / b ^ t) (by omega) δ F (r / b ^ t) + t * accP b δ c0 F :=
  sc_gen_window_mul b m r hb hm hr δ c0 F hδ0 hmin hne t hm_eq hbn0 hgen

end Main

#print axioms sc_gen_empty
#print axioms sc_gen_window
#print axioms sc_gen_window_mul

end PPSpec
