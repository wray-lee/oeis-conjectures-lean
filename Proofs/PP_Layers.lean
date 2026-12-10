import Proofs.PP_Window
import Proofs.PP_Coord
import Proofs.PermSC_Suffix

/-!
# r24 pp 阶段 C：分层与核心 iff L1–L5

冻结定义（`psi`、`acceptBit`）逐字照搬 `PP-stmt-frozen.lean`。
本模块建立：
- L1 唯一分层（`layer_decomp`、`layer_decomp_unique`）：`c < k * q^s` 唯一分解为
  `c = α * k + β`（`α < q^s`、`β < k`）；
- L2 坐标分解（`layer_div_eq`、`layer_mod_eq`、`step_layer`）：一步转移中商为
  `α * q^(p - s) + gd b (k * q^s) β d`，余数为 `(β * b + d) % (k * q^s)`（仅依赖 `β, d`）；
- L3 异层区分（`coordLang_ne_of_layer_ne`）：`β ≠ β'` 时两坐标的 `CoordLang` 不同；
- L4 同层标签刻画（`coordLang_eq_iff_label`）：同层 `β` 下两坐标的 `CoordLang` 相等
  当且仅当窗口函数 `psi` 与接受位 `acceptBit` 均相等；
- L5 标签核等价（`key_eq_iff_qT_eq`、`sc_eq_card_range_layerKey`）：按层依赖键
  `layerKey` 的纤维核与 `qT` 完全一致，从而 `sc (LP …) = Nat.card (Set.range layerKey)`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PPSpec

open EJC28P12
open PermSC

variable {σ : Type*}

/-- 窗口函数：按 `g = L, …, U-1` 的完整顺序记录状态。 -/
def psi (b q p s k β : ℕ) (W : Window b (k * q ^ s) β) (α : ℕ)
    (δ : ℕ → Equiv.Perm σ) (t : σ) : Fin (W.U - W.L) → σ :=
  fun g => δ (α * q ^ (p - s) + W.L + g.val) t

/-- 接受位只在 `α*k+β=r` 且 `t∈F` 时为真。`F` 为任意 `Set σ`，故走 classical 非计算路径。 -/
noncomputable def acceptBit (k r β α : ℕ) (F : Set σ) (t : σ) : Bool := by
  classical
  exact decide (α * k + β = r ∧ t ∈ F)

/-! ### L1：唯一分层 `c = α * k + β` -/

section LayerDecomp

/-- L1a：小于 `k * q^s` 的余数 `c` 可分解为 `α * k + β`，其中 `α < q^s`、`β < k`。 -/
theorem layer_decomp {k q s c : ℕ} (hk : 0 < k) (hc : c < k * q ^ s) :
    ∃ α < q ^ s, ∃ β < k, c = α * k + β := by
  refine ⟨c / k, Nat.div_lt_of_lt_mul hc, c % k, Nat.mod_lt c hk, ?_⟩
  exact (Nat.div_add_mod' c k).symm

/-- L1b：`α * k + β`（`β < k`）表示的唯一性。 -/
theorem layer_decomp_unique {k α β α' β' : ℕ} (hβ : β < k) (hβ' : β' < k)
    (heq : α * k + β = α' * k + β') :
    α = α' ∧ β = β' := by
  have hk : 0 < k := by omega
  have hm1 : (α * k + β) % k = β := by
    rw [Nat.mul_comm α k, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ]
  have hm2 : (α' * k + β') % k = β' := by
    rw [Nat.mul_comm α' k, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ']
  have hβeq : β = β' := by rw [← hm1, heq, hm2]
  have hd1 : (α * k + β) / k = α := by
    rw [Nat.mul_comm α k, Nat.mul_add_div hk, Nat.div_eq_of_lt hβ, add_zero]
  have hd2 : (α' * k + β') / k = α' := by
    rw [Nat.mul_comm α' k, Nat.mul_add_div hk, Nat.div_eq_of_lt hβ', add_zero]
  exact ⟨by rw [← hd1, heq, hd2], hβeq⟩

end LayerDecomp

/-! ### L2：坐标步进的商与余数分解 -/

section LayerStep

/-- L2a：商部分解 `((α * k + β) * b + d) / (k * q^s) = α * q^(p - s) + gd b (k * q^s) β d`。 -/
theorem layer_div_eq {b q p s k : ℕ} (hb : b = q ^ p) (hsp : s ≤ p)
    (hk : 0 < k) (hq : 2 ≤ q) (α β d : ℕ) :
    ((α * k + β) * b + d) / (k * q ^ s) =
      α * q ^ (p - s) + gd b (k * q ^ s) β d := by
  have hm : 0 < k * q ^ s := Nat.mul_pos hk (pow_pos (by omega) s)
  have hbQ : b = q ^ (p - s) * q ^ s := by
    rw [hb, ← pow_add]
    congr 1
    omega
  have hlin : (α * k + β) * b + d =
      (k * q ^ s) * (α * q ^ (p - s)) + (β * b + d) := by
    rw [hbQ]
    ring
  rw [hlin, Nat.mul_add_div hm]
  rfl

/-- L2b：余数部分解 `((α * k + β) * b + d) % (k * q^s) = (β * b + d) % (k * q^s)`
（与层内索引 `α` 无关）。 -/
theorem layer_mod_eq {b q p s k : ℕ} (hb : b = q ^ p) (hsp : s ≤ p) (α β d : ℕ) :
    ((α * k + β) * b + d) % (k * q ^ s) = (β * b + d) % (k * q ^ s) := by
  have hbQ : b = q ^ (p - s) * q ^ s := by
    rw [hb, ← pow_add]
    congr 1
    omega
  have hlin : (α * k + β) * b + d =
      (k * q ^ s) * (α * q ^ (p - s)) + (β * b + d) := by
    rw [hbQ]
    ring
  rw [hlin, Nat.mul_add_mod]

/-- L2c：约化自动机一步转移 `step` 的层坐标展开。 -/
theorem step_layer {b q p s k : ℕ} (hb : b = q ^ p) (hsp : s ≤ p)
    (hk : 0 < k) (hq : 2 ≤ q) (hm : 0 < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (α β : ℕ) (hc : α * k + β < k * q ^ s)
    (t : σ) (d : Fin b) :
    step b (k * q ^ s) δ hm (⟨α * k + β, hc⟩, t) d =
      (⟨(β * b + d.val) % (k * q ^ s), Nat.mod_lt _ hm⟩,
        δ (α * q ^ (p - s) + gd b (k * q ^ s) β d.val) t) := by
  unfold step
  simp only [layer_mod_eq hb hsp α β d.val, layer_div_eq hb hsp hk hq α β d.val]

end LayerStep

/-! ### L3：异层区分（`β ≠ β'` 时左商不同） -/

section LayerSep

/-- 小上下文整除引理：`|β' - β| < k` 且 `β' - β = k * z` 蕴含 `β' = β`。
单独成引理避免主证明大上下文里 omega/nlinarith 超时。 -/
private lemma eq_of_sub_eq_mul_of_abs_lt {k β β' z : ℤ} (hk : 0 < k)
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
若另一侧也接受，则 `(k * q^s) ∣ ((α' - α)*k + (β' - β)) * q^(p*ℓ)`，消去 `q^s` 得
`k ∣ (β' - β) * q^(p*ℓ - s)`，再由 `Coprime k q` 与 `|β' - β| < k` 导出矛盾。 -/
theorem coordLang_ne_of_layer_ne [Finite σ]
    (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hsp : s < p)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hm : 0 < k * q ^ s) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    {α β α' β' : ℕ} (hβ : β < k) (hβ' : β' < k) (hneβ : β ≠ β')
    (hc : α * k + β < k * q ^ s) (hc' : α' * k + β' < k * q ^ s)
    (t t' : σ) :
    CoordLang b (k * q ^ s) δ F r hm (⟨α * k + β, hc⟩, t) ≠
      CoordLang b (k * q ^ s) δ F r hm (⟨α' * k + β', hc'⟩, t') := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ q ^ p := Nat.pow_le_pow_left (by omega) p
  have hacc : 0 < accP b δ c0 F := (accP_pos_iff hb2 hδ0 c0 F).2 hne
  obtain ⟨Nt, hNt⟩ := hmin.reachable t
  have hbeh_mem : beh b δ F t ∈ Cmin b δ c0 F := ⟨Nt, by simp only []; rw [hNt]⟩
  have hbeh_ne : (beh b δ F t).Nonempty := beh_nonempty hb2 hδ0 c0 F hacc hbeh_mem
  obtain ⟨ℓ0, hℓ0⟩ :=
    exists_suffix_acc hb2 hδ0 F (k * q ^ s) r (α * k + β) hm hr hbeh_ne
  let ℓ := max ℓ0 1
  have hℓ_ge0 : ℓ0 ≤ ℓ := le_max_left ℓ0 1
  have hℓ_pos : 1 ≤ ℓ := le_max_right ℓ0 1
  obtain ⟨e, he, hmod1, hF1⟩ := hℓ0 ℓ hℓ_ge0
  let v := wordOfLen hb2 ℓ e
  have hlen : v.length = ℓ := wordOfLen_length hb2 he
  have hval : val b v = e := val_wordOfLen hb2 ℓ e
  have hv1 : v ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α * k + β, hc⟩, t) := by
    rw [mem_coordLang_iff b (k * q ^ s) δ F r hb2 hδ0 hm, hlen, hval]
    exact ⟨hmod1, hF1⟩
  intro hlang
  have hv2 : v ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α' * k + β', hc'⟩, t') := by
    rwa [← hlang]
  have hmod2 : ((α' * k + β') * b ^ ℓ + e) % (k * q ^ s) = r := by
    have h := ((mem_coordLang_iff b (k * q ^ s) δ F r hb2 hδ0 hm v _).1 hv2).1
    rwa [hlen, hval] at h
  -- 在 ℤ 上做差并消去 q^s
  have hdiv1 : (α * k + β) * b ^ ℓ + e =
      (k * q ^ s) * (((α * k + β) * b ^ ℓ + e) / (k * q ^ s)) + r := by
    have h := Nat.div_add_mod ((α * k + β) * b ^ ℓ + e) (k * q ^ s)
    omega
  have hdiv2 : (α' * k + β') * b ^ ℓ + e =
      (k * q ^ s) * (((α' * k + β') * b ^ ℓ + e) / (k * q ^ s)) + r := by
    have h := Nat.div_add_mod ((α' * k + β') * b ^ ℓ + e) (k * q ^ s)
    omega
  have hdiv1Z : (((α * k + β) * b ^ ℓ + e : ℕ) : ℤ) =
      ((k * q ^ s : ℕ) : ℤ) * ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) + (r : ℤ) := by
    exact_mod_cast hdiv1
  have hdiv2Z : (((α' * k + β') * b ^ ℓ + e : ℕ) : ℤ) =
      ((k * q ^ s : ℕ) : ℤ) * ((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) + (r : ℤ) := by
    exact_mod_cast hdiv2
  have hsubZ : (((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) =
      ((k : ℤ) * ((q : ℤ) ^ s)) *
        (((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
          ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ)) := by
    have hcast : (((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) =
        (((α' * k + β') * b ^ ℓ + e : ℕ) : ℤ) -
          (((α * k + β) * b ^ ℓ + e : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcast, hdiv2Z, hdiv1Z]
    push_cast
    ring
  have hs_le_pl : s ≤ p * ℓ := by
    have h1 : p ≤ p * ℓ := by
      calc p = p * 1 := (mul_one p).symm
        _ ≤ p * ℓ := Nat.mul_le_mul_left p hℓ_pos
    exact le_trans hsp.le h1
  have hbpowZ : (b : ℤ) ^ ℓ = (q : ℤ) ^ s * (q : ℤ) ^ (p * ℓ - s) := by
    have hbpow : b ^ ℓ = q ^ s * q ^ (p * ℓ - s) := by
      rw [hb, ← pow_mul, ← pow_add]
      congr 1
      omega
    exact_mod_cast hbpow
  have hqs_ne : (q : ℤ) ^ s ≠ 0 := pow_ne_zero s (by omega)
  have hcancel : (((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) *
      (q : ℤ) ^ (p * ℓ - s) =
      (k : ℤ) * (((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
        ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ)) := by
    apply mul_left_cancel₀ hqs_ne
    calc (q : ℤ) ^ s * ((((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) *
            (q : ℤ) ^ (p * ℓ - s))
        = (((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) *
            ((q : ℤ) ^ s * (q : ℤ) ^ (p * ℓ - s)) := by ring
      _ = (((α' : ℤ) - (α : ℤ)) * (k : ℤ) + ((β' : ℤ) - (β : ℤ))) * ((b : ℤ) ^ ℓ) := by
            rw [← hbpowZ]
      _ = ((k : ℤ) * ((q : ℤ) ^ s)) *
            (((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
              ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ)) := hsubZ
      _ = (q : ℤ) ^ s * ((k : ℤ) * (((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
            ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ))) := by ring
  have hdvd_mul : (k : ℤ) ∣ ((β' : ℤ) - (β : ℤ)) * ((q : ℤ) ^ (p * ℓ - s)) := by
    refine ⟨((((α' * k + β') * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
        ((((α * k + β) * b ^ ℓ + e) / (k * q ^ s) : ℕ) : ℤ) -
        ((α' : ℤ) - (α : ℤ)) * (q : ℤ) ^ (p * ℓ - s), ?_⟩
    linear_combination hcancel
  have hcopZ : IsCoprime (k : ℤ) ((q : ℤ) ^ (p * ℓ - s)) := by
    exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right (p * ℓ - s) hkq)
  obtain ⟨z, hz⟩ := hcopZ.dvd_of_dvd_mul_right hdvd_mul
  have hβZ : (β : ℤ) < (k : ℤ) := Int.ofNat_lt.2 hβ
  have hβ'Z : (β' : ℤ) < (k : ℤ) := Int.ofNat_lt.2 hβ'
  have hneZ : (β : ℤ) ≠ (β' : ℤ) := by exact_mod_cast hneβ
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hβ0Z : (0 : ℤ) ≤ (β : ℤ) := by exact_mod_cast Nat.zero_le β
  have hβ'0Z : (0 : ℤ) ≤ (β' : ℤ) := by exact_mod_cast Nat.zero_le β'
  have hEq : (β' : ℤ) = (β : ℤ) :=
    eq_of_sub_eq_mul_of_abs_lt hkZ hβ0Z hβZ hβ'0Z hβ'Z hz
  exact hneZ hEq.symm

end LayerSep

/-! ### L4：同层标签刻画（核心 iff） -/

section SameLayer

private lemma acceptBit_eq_iff {k r β α α' : ℕ} {F : Set σ} {t t' : σ} :
    acceptBit k r β α F t = acceptBit k r β α' F t' ↔
      ((α * k + β = r ∧ t ∈ F) ↔ (α' * k + β = r ∧ t' ∈ F)) := by
  unfold acceptBit
  exact decide_eq_decide

/-- L4：同一层 `β < k` 下，两坐标的 `CoordLang` 相等当且仅当其窗口函数 `psi`
与接受位 `acceptBit` 均相等。 -/
theorem coordLang_eq_iff_label [Finite σ]
    (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hsp : s ≤ p) (hp : 0 < p)
    (hk : 0 < k) (hm : 0 < k * q ^ s) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hbeh_inj : Function.Injective (beh b δ F))
    {β : ℕ} (W : Window b (k * q ^ s) β) (hW : W.Complete)
    {α α' : ℕ} (hc : α * k + β < k * q ^ s) (hc' : α' * k + β < k * q ^ s)
    (t t' : σ) :
    CoordLang b (k * q ^ s) δ F r hm (⟨α * k + β, hc⟩, t) =
      CoordLang b (k * q ^ s) δ F r hm (⟨α' * k + β, hc'⟩, t') ↔
      psi b q p s k β W α δ t = psi b q p s k β W α' δ t' ∧
        acceptBit k r β α F t = acceptBit k r β α' F t' := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    have hp : 0 < p := by omega
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      _ ≤ q ^ p := Nat.pow_le_pow_left (by omega) p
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
          CoordLang b (k * q ^ s) δ F r hm
            (step b (k * q ^ s) δ hm (⟨α * k + β, hc⟩, t) dfin) =
          CoordLang b (k * q ^ s) δ F r hm
            (step b (k * q ^ s) δ hm (⟨α' * k + β, hc'⟩, t') dfin) := by
        ext ds
        have hmem : dfin :: ds ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α * k + β, hc⟩, t) ↔
            dfin :: ds ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α' * k + β, hc'⟩, t') := by
          rw [hlang]
        exact hmem
      rw [step_layer hb hsp hk hq hm δ α β hc t dfin,
        step_layer hb hsp hk hq hm δ α' β hc' t' dfin] at hstep_lang
      have hbeh : beh b δ F (δ (α * q ^ (p - s) + gd b (k * q ^ s) β d) t) =
          beh b δ F (δ (α' * q ^ (p - s) + gd b (k * q ^ s) β d) t') :=
        (coordLang_eq_iff_beh b (k * q ^ s) δ F r hb2 hδ0 hm hr
          (z := (⟨(β * b + d) % (k * q ^ s), Nat.mod_lt _ hm⟩,
            δ (α * q ^ (p - s) + gd b (k * q ^ s) β d) t))
          (z' := (⟨(β * b + d) % (k * q ^ s), Nat.mod_lt _ hm⟩,
            δ (α' * q ^ (p - s) + gd b (k * q ^ s) β d) t')) rfl).1 hstep_lang
      have hstate : δ (α * q ^ (p - s) + gd b (k * q ^ s) β d) t =
          δ (α' * q ^ (p - s) + gd b (k * q ^ s) β d) t' :=
        hbeh_inj hbeh
      dsimp [psi]
      rw [add_assoc, add_assoc, ← hgd]
      exact hstate
    · rw [acceptBit_eq_iff]
      have hnil : ([] : List (Fin b)) ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α * k + β, hc⟩, t) ↔
          ([] : List (Fin b)) ∈ CoordLang b (k * q ^ s) δ F r hm (⟨α' * k + β, hc'⟩, t') := by
        rw [hlang]
      exact hnil
  · rintro ⟨hpsi, hbit⟩
    have hstep_eq : ∀ dfin : Fin b,
        step b (k * q ^ s) δ hm (⟨α * k + β, hc⟩, t) dfin =
          step b (k * q ^ s) δ hm (⟨α' * k + β, hc'⟩, t') dfin := by
      intro dfin
      rw [step_layer hb hsp hk hq hm δ α β hc t dfin,
        step_layer hb hsp hk hq hm δ α' β hc' t' dfin]
      refine Prod.ext rfl ?_
      have hgIco : gd b (k * q ^ s) β dfin.val ∈ Finset.Ico W.L W.U :=
        (hW (gd b (k * q ^ s) β dfin.val)).2 ⟨dfin.val, dfin.isLt, rfl⟩
      rw [Finset.mem_Ico] at hgIco
      let g : Fin (W.U - W.L) := ⟨gd b (k * q ^ s) β dfin.val - W.L, by omega⟩
      have hgval : W.L + g.val = gd b (k * q ^ s) β dfin.val := by
        dsimp [g]
        omega
      have hpg := congrFun hpsi g
      dsimp [psi] at hpg
      rw [add_assoc, add_assoc, hgval] at hpg
      exact hpg
    ext v
    cases v with
    | nil =>
        exact acceptBit_eq_iff.1 hbit
    | cons d ds =>
        change ds ∈ CoordLang b (k * q ^ s) δ F r hm
            (step b (k * q ^ s) δ hm (⟨α * k + β, hc⟩, t) d) ↔
          ds ∈ CoordLang b (k * q ^ s) δ F r hm
            (step b (k * q ^ s) δ hm (⟨α' * k + β, hc'⟩, t') d)
        rw [hstep_eq d]

end SameLayer

/-! ### L5：按层依赖键与左商核等价 -/

section LayerKey

/-- 第 `β` 层内由 `(α, t)` 生成的窗口标签 `(ψ_{α,β}(t), a_{α,β}(t))`。 -/
noncomputable def layerLabel (b q p s k β r : ℕ) (W : Window b (k * q ^ s) β)
    (δ : ℕ → Equiv.Perm σ) (F : Set σ) (α : ℕ) (t : σ) :
    (Fin (W.U - W.L) → σ) × Bool :=
  (psi b q p s k β W α δ t, acceptBit k r β α F t)

/-- 前缀 `N` 对应的按层依赖键 `⟨β(N), (ψ_{α(N), β(N)}(t(N)), a_{α(N), β(N)}(t(N)))⟩`，
其中 `m = k * q^s`、`β(N) = N % m % k`、`α(N) = N % m / k`、`t(N) = run b δ (N / m) c0`。 -/
noncomputable def layerKey (b q p s k r : ℕ) (hb : 0 < b) (hk : 0 < k)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ) (N : ℕ) :
    Σ β : Fin k,
      (Fin ((window b q s k β.val hb).U - (window b q s k β.val hb).L) → σ) × Bool :=
  ⟨⟨N % (k * q ^ s) % k, Nat.mod_lt _ hk⟩,
    layerLabel b q p s k (N % (k * q ^ s) % k) r (window b q s k (N % (k * q ^ s) % k) hb)
      δ F (N % (k * q ^ s) / k) (run b δ (N / (k * q ^ s)) c0)⟩

private lemma sigma_mk_eq_iff {α : Type*} {P : α → Type*} (a : α) (x y : P a) :
    (⟨a, x⟩ : Sigma P) = ⟨a, y⟩ ↔ x = y := by
  constructor
  · intro h
    have h2 := Sigma.mk.inj_iff.1 h
    exact eq_of_heq h2.2
  · intro h
    rw [h]

/-- L5a：核等价——两前缀有相同按层标签键当且仅当它们在 `m = k * q^s` 下的左商相等。 -/
theorem key_eq_iff_qT_eq [Finite σ]
    (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hsp : s < p)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hm : 0 < k * q ^ s) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb0 : 0 < b) (N N' : ℕ) :
    layerKey b q p s k r hb0 hk δ c0 F N = layerKey b q p s k r hb0 hk δ c0 F N' ↔
      qT b δ c0 F (k * q ^ s) r N = qT b δ c0 F (k * q ^ s) r N' := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ q ^ p := Nat.pow_le_pow_left (by omega) p
  set m := k * q ^ s
  set α := N % m / k
  set α' := N' % m / k
  set t := run b δ (N / m) c0
  set t' := run b δ (N' / m) c0
  generalize hβdef : N % m % k = β
  generalize hβ'def : N' % m % k = β'
  have hβ : β < k := by rw [← hβdef]; exact Nat.mod_lt _ hk
  have hβ' : β' < k := by rw [← hβ'def]; exact Nat.mod_lt _ hk
  have hc : α * k + β < m := by
    have h1 : α * k + β = N % m := by
      rw [← hβdef]
      exact Nat.div_add_mod' (N % m) k
    rw [h1]
    exact Nat.mod_lt N hm
  have hc' : α' * k + β' < m := by
    have h1 : α' * k + β' = N' % m := by
      rw [← hβ'def]
      exact Nat.div_add_mod' (N' % m) k
    rw [h1]
    exact Nat.mod_lt N' hm
  have hsig : sigma b m δ c0 hm N = (⟨α * k + β, hc⟩, t) := by
    unfold sigma
    refine Prod.ext (Fin.ext ?_) rfl
    show N % m = α * k + β
    rw [← hβdef]
    exact (Nat.div_add_mod' (N % m) k).symm
  have hsig' : sigma b m δ c0 hm N' = (⟨α' * k + β', hc'⟩, t') := by
    unfold sigma
    refine Prod.ext (Fin.ext ?_) rfl
    show N' % m = α' * k + β'
    rw [← hβ'def]
    exact (Nat.div_add_mod' (N' % m) k).symm
  rw [qT_eq_coordLang b m δ c0 F r hb2 hδ0 hm N,
    qT_eq_coordLang b m δ c0 F r hb2 hδ0 hm N', hsig, hsig']
  have hkeyL : layerKey b q p s k r hb0 hk δ c0 F N =
      ⟨⟨β, hβ⟩, layerLabel b q p s k β r (window b q s k β hb0) δ F α t⟩ := by
    simp only [layerKey, m, α, t]
    cases hβdef
    rfl
  have hkeyR : layerKey b q p s k r hb0 hk δ c0 F N' =
      ⟨⟨β', hβ'⟩, layerLabel b q p s k β' r (window b q s k β' hb0) δ F α' t'⟩ := by
    simp only [layerKey, m, α', t']
    cases hβ'def
    rfl
  rw [hkeyL, hkeyR]
  by_cases hβeq : β = β'
  · -- 同层：比较窗口标签
    subst hβeq
    rw [sigma_mk_eq_iff, layerLabel, layerLabel, Prod.mk.injEq,
      ← coordLang_eq_iff_label b q p s k r hb hq hsp.le (by omega) hk hm hr δ F hδ0
        hmin.beh_injective (window b q s k β hb0) (window_complete hb0 hm) hc hc' t t']
  · -- 异层：两侧均不相等
    constructor
    · intro hkey
      have h1 : β = β' := congrArg (fun x => x.1.val) hkey
      exact False.elim (hβeq h1)
    · intro hlang
      exact False.elim (coordLang_ne_of_layer_ne b q p s k r hb hq hs hsp hk hkq hm hr
        δ c0 F hδ0 hmin hne hβ hβ' hβeq hc hc' t t' hlang)

/-- L5b：由核等价立即得到 `sc (LP … (k * q^s) r) = Nat.card (Set.range layerKey)`。 -/
theorem sc_eq_card_range_layerKey [Finite σ]
    (b q p s k r : ℕ)
    (hb : b = q ^ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hsp : s < p)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hm : 0 < k * q ^ s) (hr : r < k * q ^ s)
    (δ : ℕ → Equiv.Perm σ) (c0 : σ) (F : Set σ)
    (hδ0 : δ 0 = 1) (hmin : MinimalPresenter b δ c0 F)
    (hne : (XP b δ c0 F).Nonempty)
    (hb0 : 0 < b) :
    sc (LP b δ c0 F (k * q ^ s) r) =
      Nat.card (Set.range (layerKey b q p s k r hb0 hk δ c0 F)) := by
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ q ^ p := Nat.pow_le_pow_left (by omega) p
  rw [sc_eq_card_qT b δ c0 F (k * q ^ s) r hb2 hm hr]
  exact card_range_eq_of_ker _ _
    (fun N N' => (key_eq_iff_qT_eq b q p s k r hb hq hs hsp hk hkq hm hr
      δ c0 F hδ0 hmin hne hb0 N N').symm)

end LayerKey

end PPSpec
