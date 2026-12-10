import Proofs.PPGen_Window
import Proofs.PP_Coord
import Proofs.PermSC_Suffix

/-!
# r25 genm 阶段 1B：分层与核心 iff（§3.3 改写清单）

窗口函数与接受位（`genPsi`、`genAcceptBit`）逐字照搬冻结稿 `GenM-stmt-frozen.lean`
（定义在 `PPGen_Window`）。本模块对应 r24 `PP_Layers` L1–L5：
- L1 唯一分层（`gen_layer_decomp`、`gen_layer_decomp_unique`）：`c < m0` 唯一分解为
  `c = α * K1 + β`（`α < A1`、`β < K1`）；
- L2 坐标分解（`gen_layer_div_eq`、`gen_layer_mod_eq`、`gen_step_layer`）：一步转移中商为
  `α * Q1 + gd b m0 β d`，余数为 `(β * b + d) % m0`（仅依赖 `β, d`）；
- L3 异层区分（`gen_coordLang_ne_of_layer_ne`，核心改写）：`β ≠ β'` 时两坐标的
  `CoordLang` 不同。整除消去走一般底路线：`b^ℓ = A1 * (b^ℓ / A1)`（`ℓ ≥ 1` 且 `A1 ∣ b`），
  ℤ 上消去 `(A1 : ℤ)`，再用 `GenHyp`（`Coprime K1 b`）得 `Coprime K1 (b^ℓ / A1)`；
- L4 同层标签刻画（`gen_coordLang_eq_iff_label`）：同层 `β` 下两坐标的 `CoordLang` 相等
  当且仅当窗口函数 `genPsi` 与接受位 `genAcceptBit` 均相等；
- L5 标签核等价（`gen_key_eq_iff_qT_eq`、`gen_sc_eq_card_range_layerKey`）：按层依赖键
  `genLayerKey` 的纤维核与 `qT` 完全一致，从而 `sc (LP … m0 r0) = Nat.card (Set.range genLayerKey)`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-! ### L1：唯一分层 `c = α * K1 + β` -/

section GenLayerDecomp

/-- L1a：小于 `m0` 的余数 `c` 可分解为 `α * K1 + β`，其中 `α < A1`、`β < K1`。 -/
theorem gen_layer_decomp {m0 b c : ℕ} (hK : 0 < K1 m0 b)
    (hm_eq : m0 = K1 m0 b * A1 m0 b) (hc : c < m0) :
    ∃ α < A1 m0 b, ∃ β < K1 m0 b, c = α * K1 m0 b + β := by
  refine ⟨c / K1 m0 b, ?_, c % K1 m0 b, Nat.mod_lt c hK, ?_⟩
  · rw [hm_eq] at hc
    exact Nat.div_lt_of_lt_mul hc
  · exact (Nat.div_add_mod' c (K1 m0 b)).symm

/-- L1b：`α * K1 + β`（`β < K1`）表示的唯一性。 -/
theorem gen_layer_decomp_unique {m0 b α β α' β' : ℕ}
    (hβ : β < K1 m0 b) (hβ' : β' < K1 m0 b)
    (heq : α * K1 m0 b + β = α' * K1 m0 b + β') :
    α = α' ∧ β = β' := by
  have hK : 0 < K1 m0 b := by omega
  have hm1 : (α * K1 m0 b + β) % K1 m0 b = β := by
    rw [Nat.mul_comm α (K1 m0 b), Nat.mul_add_mod, Nat.mod_eq_of_lt hβ]
  have hm2 : (α' * K1 m0 b + β') % K1 m0 b = β' := by
    rw [Nat.mul_comm α' (K1 m0 b), Nat.mul_add_mod, Nat.mod_eq_of_lt hβ']
  have hβeq : β = β' := by rw [← hm1, heq, hm2]
  have hd1 : (α * K1 m0 b + β) / K1 m0 b = α := by
    rw [Nat.mul_comm α (K1 m0 b), Nat.mul_add_div hK, Nat.div_eq_of_lt hβ, add_zero]
  have hd2 : (α' * K1 m0 b + β') / K1 m0 b = α' := by
    rw [Nat.mul_comm α' (K1 m0 b), Nat.mul_add_div hK, Nat.div_eq_of_lt hβ', add_zero]
  exact ⟨by rw [← hd1, heq, hd2], hβeq⟩

end GenLayerDecomp

/-! ### L2：坐标步进的商与余数分解 -/

section GenLayerStep

/-- L2a：商部分解 `((α * K1 + β) * b + d) / m0 = α * Q1 + gd b m0 β d`。 -/
theorem gen_layer_div_eq {b m0 : ℕ}
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hm : 0 < m0) (α β d : ℕ) :
    ((α * K1 m0 b + β) * b + d) / m0 =
      α * Q1 m0 b + gd b m0 β d := by
  have hlin : (α * K1 m0 b + β) * b + d =
      m0 * (α * Q1 m0 b) + (β * b + d) := by
    have hbb : ∀ x : ℕ, x * b + d = x * (Q1 m0 b * A1 m0 b) + d :=
      fun x => congrArg (fun y => x * y + d) hb_eq
    calc (α * K1 m0 b + β) * b + d =
          (α * K1 m0 b + β) * (Q1 m0 b * A1 m0 b) + d := hbb _
      _ = (K1 m0 b * A1 m0 b) * (α * Q1 m0 b) + (β * (Q1 m0 b * A1 m0 b) + d) := by ring
      _ = m0 * (α * Q1 m0 b) + (β * b + d) := by
          rw [← hm_eq, ← hb_eq]
  rw [hlin, Nat.mul_add_div hm]
  rfl

/-- L2b：余数部分解 `((α * K1 + β) * b + d) % m0 = (β * b + d) % m0`
（与层内索引 `α` 无关）。 -/
theorem gen_layer_mod_eq {b m0 : ℕ}
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (α β d : ℕ) :
    ((α * K1 m0 b + β) * b + d) % m0 = (β * b + d) % m0 := by
  have hlin : (α * K1 m0 b + β) * b + d =
      m0 * (α * Q1 m0 b) + (β * b + d) := by
    have hbb : ∀ x : ℕ, x * b + d = x * (Q1 m0 b * A1 m0 b) + d :=
      fun x => congrArg (fun y => x * y + d) hb_eq
    calc (α * K1 m0 b + β) * b + d =
          (α * K1 m0 b + β) * (Q1 m0 b * A1 m0 b) + d := hbb _
      _ = (K1 m0 b * A1 m0 b) * (α * Q1 m0 b) + (β * (Q1 m0 b * A1 m0 b) + d) := by ring
      _ = m0 * (α * Q1 m0 b) + (β * b + d) := by
          rw [← hm_eq, ← hb_eq]
  rw [hlin, Nat.mul_add_mod]

/-- L2c：约化自动机一步转移 `step` 的层坐标展开。 -/
theorem gen_step_layer {b m0 : ℕ}
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hm : 0 < m0)
    (δ : ℕ → Equiv.Perm σ) (α β : ℕ) (hc : α * K1 m0 b + β < m0)
    (t : σ) (d : Fin b) :
    step b m0 δ hm (⟨α * K1 m0 b + β, hc⟩, t) d =
      (⟨(β * b + d.val) % m0, Nat.mod_lt _ hm⟩,
        δ (α * Q1 m0 b + gd b m0 β d.val) t) := by
  unfold step
  simp only [gen_layer_mod_eq hb_eq hm_eq α β d.val,
    gen_layer_div_eq hb_eq hm_eq hm α β d.val]

end GenLayerStep

/-! ### L3：异层区分（`β ≠ β'` 时左商不同） -/

section GenLayerSep

/-- 小上下文整除引理：`|β' - β| < K1` 且 `β' - β = K1 * z` 蕴含 `β' = β`。
单独成引理避免主证明大上下文里 omega/nlinarith 超时（原样搬运 r24 私有辅助引理）。 -/
private lemma gen_eq_of_sub_eq_mul_of_abs_lt {k β β' z : ℤ} (hk : 0 < k)
    (hβ : 0 ≤ β) (hβk : β < k) (hβ' : 0 ≤ β') (hβ'k : β' < k)
    (hz : β' - β = k * z) : β' = β := by
  rcases lt_trichotomy z 0 with hneg | hzero | hpos
  · have hz1 : z ≤ -1 := by omega
    have hle : k * z ≤ k * (-1) := mul_le_mul_of_nonneg_left hz1 hk.le
    omega
  · subst hzero
    simp at hz
    omega
  · have hz1 : (1 : ℤ) ≤ z := hpos
    have hge : k * 1 ≤ k * z := mul_le_mul_of_nonneg_left hz1 hk.le
    omega

/-- L3：不同层指标 `β ≠ β'` 对应的坐标状态必有不同的 `CoordLang`。
路线：`hne` 经 `accP_pos_iff` + `beh_nonempty` + `exists_suffix_acc` 给出一侧接受后缀；
若另一侧也接受，则 `m0 ∣ ((α' - α)*K1 + (β' - β)) * b^ℓ`，由 `b^ℓ = A1 * (b^ℓ / A1)`
（`ℓ ≥ 1` 且 `A1 ∣ b`）在 ℤ 上消去 `A1`，得 `K1 ∣ (β' - β) * (b^ℓ / A1)`，
再由 `GenHyp`（`Coprime K1 b`，故 `Coprime K1 (b^ℓ / A1)`）与 `|β' - β| < K1` 导出矛盾。 -/
theorem gen_coordLang_ne_of_layer_ne [Finite σ]
    (b m0 r : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hA1 : 0 < A1 m0 b)
    (hdvd_b : A1 m0 b ∣ b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hcop : Nat.Coprime (K1 m0 b) b) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    {α β α' β' : ℕ} (hβ : β < K1 m0 b) (hβ' : β' < K1 m0 b) (hneβ : β ≠ β')
    (hc : α * K1 m0 b + β < m0) (hc' : α' * K1 m0 b + β' < m0)
    (t t' : σ) :
    CoordLang b m0 δ F r hm0 (⟨α * K1 m0 b + β, hc⟩, t) ≠
      CoordLang b m0 δ F r hm0 (⟨α' * K1 m0 b + β', hc'⟩, t') := by
  have hK : 0 < K1 m0 b := by omega
  have hacc : 0 < accP b δ c0 F := (accP_pos_iff hb2 hδ0 c0 F).2 hne
  obtain ⟨Nt, hNt⟩ := hmin.reachable t
  have hbeh_mem : beh b δ F t ∈ Cmin b δ c0 F := ⟨Nt, by simp only []; rw [hNt]⟩
  have hbeh_ne : (beh b δ F t).Nonempty := beh_nonempty hb2 hδ0 c0 F hacc hbeh_mem
  obtain ⟨ℓ0, hℓ0⟩ :=
    exists_suffix_acc hb2 hδ0 F m0 r (α * K1 m0 b + β) hm0 hr hbeh_ne
  let ℓ := max ℓ0 1
  have hℓ_ge0 : ℓ0 ≤ ℓ := le_max_left ℓ0 1
  have hℓ_pos : 1 ≤ ℓ := le_max_right ℓ0 1
  obtain ⟨e, he, hmod1, hF1⟩ := hℓ0 ℓ hℓ_ge0
  let v := wordOfLen hb2 ℓ e
  have hlen : v.length = ℓ := wordOfLen_length hb2 he
  have hval : val b v = e := val_wordOfLen hb2 ℓ e
  have hv1 : v ∈ CoordLang b m0 δ F r hm0 (⟨α * K1 m0 b + β, hc⟩, t) := by
    rw [mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0, hlen, hval]
    exact ⟨hmod1, hF1⟩
  intro hlang
  have hv2 : v ∈ CoordLang b m0 δ F r hm0 (⟨α' * K1 m0 b + β', hc'⟩, t') := by
    rwa [← hlang]
  have hmod2 : ((α' * K1 m0 b + β') * b ^ ℓ + e) % m0 = r := by
    have h := ((mem_coordLang_iff b m0 δ F r hb2 hδ0 hm0 v _).1 hv2).1
    rwa [hlen, hval] at h
  -- 在 ℤ 上做差并消去 A1
  have hdiv1 : (α * K1 m0 b + β) * b ^ ℓ + e =
      m0 * (((α * K1 m0 b + β) * b ^ ℓ + e) / m0) + r := by
    have h := Nat.div_add_mod ((α * K1 m0 b + β) * b ^ ℓ + e) m0
    omega
  have hdiv2 : (α' * K1 m0 b + β') * b ^ ℓ + e =
      m0 * (((α' * K1 m0 b + β') * b ^ ℓ + e) / m0) + r := by
    have h := Nat.div_add_mod ((α' * K1 m0 b + β') * b ^ ℓ + e) m0
    omega
  have hdiv1Z : (((α * K1 m0 b + β) * b ^ ℓ + e : ℕ) : ℤ) =
      ((m0 : ℕ) : ℤ) * ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ) + (r : ℤ) := by
    exact_mod_cast hdiv1
  have hdiv2Z : (((α' * K1 m0 b + β') * b ^ ℓ + e : ℕ) : ℤ) =
      ((m0 : ℕ) : ℤ) * ((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) + (r : ℤ) := by
    exact_mod_cast hdiv2
  have hsubZ : (((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) =
      ((m0 : ℕ) : ℤ) *
        (((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
          ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ)) := by
    have hcast : (((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) =
        (((α' * K1 m0 b + β') * b ^ ℓ + e : ℕ) : ℤ) -
          (((α * K1 m0 b + β) * b ^ ℓ + e : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, hdiv2Z, hdiv1Z]
    push_cast
    ring
  have hdvd_pow : A1 m0 b ∣ b ^ ℓ := by
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    have h1 : b ^ ℓ = b ^ ℓ' * b := by
      calc b ^ ℓ = b ^ (ℓ' + 1) := congrArg (fun y => b ^ y) hℓ'
        _ = b ^ ℓ' * b := pow_succ b ℓ'
    rw [h1]
    exact dvd_mul_of_dvd_right hdvd_b (b ^ ℓ')
  have hbpow : b ^ ℓ = A1 m0 b * (b ^ ℓ / A1 m0 b) :=
    (Nat.mul_div_cancel' hdvd_pow).symm
  have hbpowZ : (b : ℤ) ^ ℓ =
      ((A1 m0 b : ℕ) : ℤ) * (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)) := by
    exact_mod_cast hbpow
  have hm_eqZ : ((m0 : ℕ) : ℤ) =
      ((K1 m0 b : ℕ) : ℤ) * ((A1 m0 b : ℕ) : ℤ) := by
    exact_mod_cast hm_eq
  have hA1ne : ((A1 m0 b : ℕ) : ℤ) ≠ 0 := by
    have h1 : A1 m0 b ≠ 0 := by omega
    exact_mod_cast h1
  have hcancel : (((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) + ((β' : ℤ) - (β : ℤ))) *
      (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)) =
      ((K1 m0 b : ℕ) : ℤ) * (((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
        ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ)) := by
    apply mul_left_cancel₀ hA1ne
    calc ((A1 m0 b : ℕ) : ℤ) * ((((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) +
              ((β' : ℤ) - (β : ℤ))) * (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)))
        = (((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) + ((β' : ℤ) - (β : ℤ))) *
            (((A1 m0 b : ℕ) : ℤ) * (((b ^ ℓ / A1 m0 b : ℕ) : ℤ))) := by ring
      _ = (((α' : ℤ) - (α : ℤ)) * ((K1 m0 b : ℕ) : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) := by
            rw [← hbpowZ]
      _ = ((m0 : ℕ) : ℤ) *
            (((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
              ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ)) := hsubZ
      _ = ((A1 m0 b : ℕ) : ℤ) * (((K1 m0 b : ℕ) : ℤ) *
            (((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
              ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ))) := by
            rw [hm_eqZ]
            ring
  have hdvd_mul : ((K1 m0 b : ℕ) : ℤ) ∣ ((β' : ℤ) - (β : ℤ)) *
      (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)) := by
    refine ⟨((((α' * K1 m0 b + β') * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
        ((((α * K1 m0 b + β) * b ^ ℓ + e) / m0 : ℕ) : ℤ) -
        ((α' : ℤ) - (α : ℤ)) * (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)), ?_⟩
    linear_combination hcancel
  have hdivdvd : (b ^ ℓ / A1 m0 b) ∣ b ^ ℓ := by
    refine ⟨A1 m0 b, ?_⟩
    calc b ^ ℓ = A1 m0 b * (b ^ ℓ / A1 m0 b) := hbpow
      _ = (b ^ ℓ / A1 m0 b) * A1 m0 b := mul_comm _ _
  have hcop1 : Nat.Coprime (K1 m0 b) (b ^ ℓ / A1 m0 b) :=
    (Nat.Coprime.pow_right ℓ hcop).coprime_dvd_right hdivdvd
  have hcopZ : IsCoprime (((K1 m0 b : ℕ) : ℤ)) (((b ^ ℓ / A1 m0 b : ℕ) : ℤ)) := by
    exact_mod_cast Nat.isCoprime_iff_coprime.2 hcop1
  obtain ⟨z, hz⟩ := hcopZ.dvd_of_dvd_mul_right hdvd_mul
  have hβZ : (β : ℤ) < ((K1 m0 b : ℕ) : ℤ) := by exact_mod_cast hβ
  have hβ'Z : (β' : ℤ) < ((K1 m0 b : ℕ) : ℤ) := by exact_mod_cast hβ'
  have hneZ : (β : ℤ) ≠ (β' : ℤ) := by exact_mod_cast hneβ
  have hkZ : (0 : ℤ) < ((K1 m0 b : ℕ) : ℤ) := by exact_mod_cast hK
  have hβ0Z : (0 : ℤ) ≤ (β : ℤ) := by exact_mod_cast Nat.zero_le β
  have hβ'0Z : (0 : ℤ) ≤ (β' : ℤ) := by exact_mod_cast Nat.zero_le β'
  have hEq : (β' : ℤ) = (β : ℤ) :=
    gen_eq_of_sub_eq_mul_of_abs_lt hkZ hβ0Z hβZ hβ'0Z hβ'Z hz
  exact hneZ hEq.symm

end GenLayerSep

/-! ### L4：同层标签刻画（核心 iff） -/

section GenSameLayer

private lemma gen_acceptBit_eq_iff {m0 b r β α α' : ℕ} {F : Set σ} {t t' : σ} :
    genAcceptBit m0 b r β α F t = genAcceptBit m0 b r β α' F t' ↔
      ((α * K1 m0 b + β = r ∧ t ∈ F) ↔ (α' * K1 m0 b + β = r ∧ t' ∈ F)) := by
  unfold genAcceptBit
  exact decide_eq_decide

/-- L4：同一层 `β < K1` 下，两坐标的 `CoordLang` 相等当且仅当其窗口函数 `genPsi`
与接受位 `genAcceptBit` 均相等。 -/
theorem gen_coordLang_eq_iff_label [Finite σ]
    (b m0 r : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0)
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hbeh_inj : Function.Injective (beh b δ F))
    {β : ℕ} (W : Window b m0 β) (hW : W.Complete)
    {α α' : ℕ} (hc : α * K1 m0 b + β < m0) (hc' : α' * K1 m0 b + β < m0)
    (t t' : σ) :
    CoordLang b m0 δ F r hm0 (⟨α * K1 m0 b + β, hc⟩, t) =
      CoordLang b m0 δ F r hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') ↔
      genPsi b m0 β W α δ t = genPsi b m0 β W α' δ t' ∧
        genAcceptBit m0 b r β α F t = genAcceptBit m0 b r β α' F t' := by
  constructor
  · intro hlang
    refine ⟨?_, ?_⟩
    · funext g
      have hgIco : W.L + g.val ∈ Finset.Ico W.L W.U := by
        rw [Finset.mem_Ico]
        have hLU := W.L_lt_U
        have hg := g.isLt
        omega
      obtain ⟨d, hd, hgd⟩ := (hW (W.L + g.val)).1 hgIco
      let dfin : Fin b := ⟨d, hd⟩
      have hstep_lang :
          CoordLang b m0 δ F r hm0
            (step b m0 δ hm0 (⟨α * K1 m0 b + β, hc⟩, t) dfin) =
          CoordLang b m0 δ F r hm0
            (step b m0 δ hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') dfin) := by
        ext ds
        have hmem : dfin :: ds ∈ CoordLang b m0 δ F r hm0 (⟨α * K1 m0 b + β, hc⟩, t) ↔
            dfin :: ds ∈ CoordLang b m0 δ F r hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') := by
          rw [hlang]
        exact hmem
      rw [gen_step_layer hb_eq hm_eq hm0 δ α β hc t dfin,
        gen_step_layer hb_eq hm_eq hm0 δ α' β hc' t' dfin] at hstep_lang
      have hbeh : beh b δ F (δ (α * Q1 m0 b + gd b m0 β d) t) =
          beh b δ F (δ (α' * Q1 m0 b + gd b m0 β d) t') :=
        (coordLang_eq_iff_beh b m0 δ F r hb2 hδ0 hm0 hr
          (z := (⟨(β * b + d) % m0, Nat.mod_lt _ hm0⟩,
            δ (α * Q1 m0 b + gd b m0 β d) t))
          (z' := (⟨(β * b + d) % m0, Nat.mod_lt _ hm0⟩,
            δ (α' * Q1 m0 b + gd b m0 β d) t')) rfl).1 hstep_lang
      have hstate : δ (α * Q1 m0 b + gd b m0 β d) t =
          δ (α' * Q1 m0 b + gd b m0 β d) t' :=
        hbeh_inj hbeh
      dsimp only [genPsi, windowOffset]
      rw [add_assoc, add_assoc, ← hgd]
      exact hstate
    · rw [gen_acceptBit_eq_iff]
      have hnil : ([] : List (Fin b)) ∈ CoordLang b m0 δ F r hm0 (⟨α * K1 m0 b + β, hc⟩, t) ↔
          ([] : List (Fin b)) ∈ CoordLang b m0 δ F r hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') := by
        rw [hlang]
      exact hnil
  · rintro ⟨hpsi, hbit⟩
    have hstep_eq : ∀ dfin : Fin b,
        step b m0 δ hm0 (⟨α * K1 m0 b + β, hc⟩, t) dfin =
          step b m0 δ hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') dfin := by
      intro dfin
      rw [gen_step_layer hb_eq hm_eq hm0 δ α β hc t dfin,
        gen_step_layer hb_eq hm_eq hm0 δ α' β hc' t' dfin]
      refine Prod.ext rfl ?_
      have hgIco : gd b m0 β dfin.val ∈ Finset.Ico W.L W.U :=
        (hW (gd b m0 β dfin.val)).2 ⟨dfin.val, dfin.isLt, rfl⟩
      rw [Finset.mem_Ico] at hgIco
      let g : Fin (W.U - W.L) := ⟨gd b m0 β dfin.val - W.L, by omega⟩
      have hgval : W.L + g.val = gd b m0 β dfin.val := by
        dsimp [g]
        omega
      have hpg := congrFun hpsi g
      dsimp only [genPsi, windowOffset] at hpg
      rw [add_assoc, add_assoc, hgval] at hpg
      exact hpg
    ext v
    cases v with
    | nil =>
        exact gen_acceptBit_eq_iff.1 hbit
    | cons d ds =>
        change ds ∈ CoordLang b m0 δ F r hm0
            (step b m0 δ hm0 (⟨α * K1 m0 b + β, hc⟩, t) d) ↔
          ds ∈ CoordLang b m0 δ F r hm0
            (step b m0 δ hm0 (⟨α' * K1 m0 b + β, hc'⟩, t') d)
        rw [hstep_eq d]

end GenSameLayer

/-! ### L5：按层依赖键与左商核等价 -/

section GenLayerKey

/-- 第 `β` 层内由 `(α, t)` 生成的窗口标签 `(ψ_{α,β}(t), a_{α,β}(t))`。 -/
noncomputable def genLayerLabel (b m0 β r : ℕ) (W : Window b m0 β)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (α : ℕ) (t : σ) :
    (Fin (W.U - W.L) → σ) × Bool :=
  (genPsi b m0 β W α δ t, genAcceptBit m0 b r β α F t)

/-- 前缀 `N` 对应的按层依赖键 `⟨β(N), (ψ_{α(N), β(N)}(t(N)), a_{α(N), β(N)}(t(N)))⟩`，
其中 `β(N) = N % m0 % K1`、`α(N) = N % m0 / K1`、`t(N) = run b δ (N / m0) c0`。 -/
noncomputable def genLayerKey (b m0 r : ℕ) (hb0 : 0 < b) (hK : 0 < K1 m0 b)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (N : ℕ) :
    Σ β : Fin (K1 m0 b),
      (Fin ((genWindow b m0 β.val hb0).U - (genWindow b m0 β.val hb0).L) → σ) × Bool :=
  ⟨⟨N % m0 % K1 m0 b, Nat.mod_lt _ hK⟩,
    genLayerLabel b m0 (N % m0 % K1 m0 b) r (genWindow b m0 (N % m0 % K1 m0 b) hb0)
      δ F (N % m0 / K1 m0 b) (run b δ (N / m0) c0)⟩

private lemma gen_sigma_mk_eq_iff {α : Type*} {P : α → Type*} (a : α) (x y : P a) :
    (⟨a, x⟩ : Sigma P) = ⟨a, y⟩ ↔ x = y := by
  constructor
  · intro h
    have h2 := Sigma.mk.inj_iff.1 h
    exact eq_of_heq h2.2
  · intro h
    rw [h]

/-- L5a：核等价——两前缀有相同按层标签键当且仅当它们在 `m0` 下的左商相等。 -/
theorem gen_key_eq_iff_qT_eq [Finite σ]
    (b m0 r : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hA1 : 0 < A1 m0 b)
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hcop : Nat.Coprime (K1 m0 b) b) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb0 : 0 < b) (hK : 0 < K1 m0 b) (N N' : ℕ) :
    genLayerKey b m0 r hb0 hK δ c0 F N = genLayerKey b m0 r hb0 hK δ c0 F N' ↔
      qT b δ c0 F m0 r N = qT b δ c0 F m0 r N' := by
  set α := N % m0 / K1 m0 b
  set α' := N' % m0 / K1 m0 b
  set t := run b δ (N / m0) c0
  set t' := run b δ (N' / m0) c0
  generalize hβdef : N % m0 % K1 m0 b = β
  generalize hβ'def : N' % m0 % K1 m0 b = β'
  have hβ : β < K1 m0 b := by rw [← hβdef]; exact Nat.mod_lt _ hK
  have hβ' : β' < K1 m0 b := by rw [← hβ'def]; exact Nat.mod_lt _ hK
  have hc : α * K1 m0 b + β < m0 := by
    have h1 : α * K1 m0 b + β = N % m0 := by
      rw [← hβdef]
      exact Nat.div_add_mod' (N % m0) (K1 m0 b)
    rw [h1]
    exact Nat.mod_lt N hm0
  have hc' : α' * K1 m0 b + β' < m0 := by
    have h1 : α' * K1 m0 b + β' = N' % m0 := by
      rw [← hβ'def]
      exact Nat.div_add_mod' (N' % m0) (K1 m0 b)
    rw [h1]
    exact Nat.mod_lt N' hm0
  have hsig : sigma b m0 δ c0 hm0 N = (⟨α * K1 m0 b + β, hc⟩, t) := by
    unfold sigma
    refine Prod.ext (Fin.ext ?_) rfl
    show N % m0 = α * K1 m0 b + β
    rw [← hβdef]
    exact (Nat.div_add_mod' (N % m0) (K1 m0 b)).symm
  have hsig' : sigma b m0 δ c0 hm0 N' = (⟨α' * K1 m0 b + β', hc'⟩, t') := by
    unfold sigma
    refine Prod.ext (Fin.ext ?_) rfl
    show N' % m0 = α' * K1 m0 b + β'
    rw [← hβ'def]
    exact (Nat.div_add_mod' (N' % m0) (K1 m0 b)).symm
  rw [qT_eq_coordLang b m0 δ c0 F r hb2 hδ0 hm0 N,
    qT_eq_coordLang b m0 δ c0 F r hb2 hδ0 hm0 N', hsig, hsig']
  have hkeyL : genLayerKey b m0 r hb0 hK δ c0 F N =
      ⟨⟨β, hβ⟩, genLayerLabel b m0 β r (genWindow b m0 β hb0) δ F α t⟩ := by
    simp only [genLayerKey, α, t]
    cases hβdef
    rfl
  have hkeyR : genLayerKey b m0 r hb0 hK δ c0 F N' =
      ⟨⟨β', hβ'⟩, genLayerLabel b m0 β' r (genWindow b m0 β' hb0) δ F α' t'⟩ := by
    simp only [genLayerKey, α', t']
    cases hβ'def
    rfl
  rw [hkeyL, hkeyR]
  by_cases hβeq : β = β'
  · -- 同层：比较窗口标签
    subst hβeq
    rw [gen_sigma_mk_eq_iff, genLayerLabel, genLayerLabel, Prod.mk.injEq,
      ← gen_coordLang_eq_iff_label b m0 r hb2 hm0 hb_eq hm_eq hr δ F hδ0
        hmin.beh_injective (genWindow b m0 β hb0) (genWindow_complete hb0 hm0) hc hc' t t']
  · -- 异层：两侧均不相等
    constructor
    · intro hkey
      have h1 : β = β' := congrArg (fun x => x.1.val) hkey
      exact False.elim (hβeq h1)
    · intro hlang
      exact False.elim (gen_coordLang_ne_of_layer_ne b m0 r hb2 hm0 hA1
        (Nat.gcd_dvd_right m0 b) hm_eq hcop hr
        δ c0 F hδ0 hmin hne hβ hβ' hβeq hc hc' t t' hlang)

/-- L5b：由核等价立即得到 `sc (LP … m0 r) = Nat.card (Set.range genLayerKey)`。 -/
theorem gen_sc_eq_card_range_layerKey [Finite σ]
    (b m0 r : ℕ)
    (hb2 : 2 ≤ b) (hm0 : 0 < m0) (hA1 : 0 < A1 m0 b)
    (hb_eq : b = Q1 m0 b * A1 m0 b) (hm_eq : m0 = K1 m0 b * A1 m0 b)
    (hcop : Nat.Coprime (K1 m0 b) b) (hr : r < m0)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb0 : 0 < b) (hK : 0 < K1 m0 b) :
    sc (LP b δ c0 F m0 r) =
      Nat.card (Set.range (genLayerKey b m0 r hb0 hK δ c0 F)) := by
  rw [sc_eq_card_qT b δ c0 F m0 r hb2 hm0 hr]
  exact card_range_eq_of_ker _ _
    (fun N N' => (gen_key_eq_iff_qT_eq b m0 r hb2 hm0 hA1 hb_eq hm_eq hcop hr
      δ c0 F hδ0 hmin hne hb0 hK N N').symm)

end GenLayerKey

#print axioms gen_layer_decomp
#print axioms gen_layer_decomp_unique
#print axioms gen_layer_div_eq
#print axioms gen_layer_mod_eq
#print axioms gen_step_layer
#print axioms gen_coordLang_ne_of_layer_ne
#print axioms gen_coordLang_eq_iff_label
#print axioms gen_key_eq_iff_qT_eq
#print axioms gen_sc_eq_card_range_layerKey

end PPSpec
