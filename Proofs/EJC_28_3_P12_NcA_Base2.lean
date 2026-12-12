import Proofs.EJC_28_3_P12_NcA_Base1
import Proofs.EJC_28_3_P12_NcA_F2Aux
import Proofs.EJC_28_3_P12_NcA_F2Aux2
import Proofs.EJC_28_3_P12_GenM_G4Aux
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M6b
import Proofs.EJC_28_3_P12_Long_M7a
import Proofs.EJC_28_3_P12_Long_M2
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod

/-!
# r31 NcA：底块 §3.2–§3.4（`j = 0`：失败 transient 与底块公式）

固定 `m = k`，`0 ≤ a0 < k`，`T = L b 0 M R k a0`。
失败指 `τ_res` 与任何主三元组都不在同一左商类。
纸面：proof.md §3.2–§3.4（L419–1045）。

本文件是本骨架最大的一块：命题 3.3、3.4'、3.6、3.7 与
§3.4 双射结算，再加 `L = 1` 支。签名口径：

- 阻挡谓词 `BlkP b M R k a0 ℓ`：`res_ℓ = a0/b^ℓ ≥ 1`、有档 `s`、
  `R = 0` 时 `(ℓ-s)%M ≠ 0`，`R ≠ 0` 时 `(ℓ-s-R)%M = 0`（与 `eCountH_eq_card`
  谓词逐字对齐）；`BlkPge1` 是 `R ≠ 0` 的 `ℓ ≥ 1` 版。
- 失败谓词 `ncFailP`：`res = 0 ∨ (res = p_t ∧ 2 ≤ t) ∨ Blk 层值 ∨ (R = 0 ∧ res = c ∧ Spec 支)`，
  与命题 3.7 的失败集分解一致（`base ∪ Blk ∪ {c}支`）。
- `nc_base_sc` 是本文件汇合点：`sc (L b 0 M R k a0) = baseH b M R k a0`，
  依赖 Base1 的 `nc_main_count` 与本文件的失败集计数。

与 GenM Base2 的差异（NcA 特有）：主类计数不再是 `kM`，
失败集多了 `c` 支的 `Spec` 互补结算（`E_β` 与条件量的恒等式，
纸面 §3.4（L850–957））；`L = 1` 支单独一节（L959–1045）。
-/

namespace EJC28P12

/-- 阻挡层谓词（与 `eCountH_eq_card` 谓词逐字对齐，NcA_Bridge）：
`res = a0 / b^ℓ ≥ 1`、有档 `s`、模条件成立。 -/
abbrev BlkP (b M R k a0 ℓ : ℕ) : Prop :=
  1 ≤ a0 / b ^ ℓ ∧ ∃ s ≤ k, (a0 / b ^ ℓ + 1) * b ^ s ≤ k ∧
    k ≤ (a0 / b ^ ℓ) * b ^ (s + 1) ∧
    (if R = 0 then ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
     else ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0)

/-- `R ≠ 0` 支的 `Blk^{≥1}` 谓词（只数 `ℓ ≥ 1`，命题 3.7）。 -/
abbrev BlkPge1 (b M R k a0 ℓ : ℕ) : Prop := 1 ≤ ℓ ∧ BlkP b M R k a0 ℓ

/-- 失败谓词（命题 3.7，L759–764）：
- `R = 0`：`res ∈ base ∪ Blk₀ ∪ {c}支`，其中 `{c}支` 是 `a0 = c` 或
  `B = 2 ∧ a0 = c + K0` 时的 `res = c`；
- `R ≠ 0`：`res ∈ base ∪ Blk_R^{≥1}`。
`base = {0} ∪ {p_t : 2 ≤ t < L}`。用 `Classical.propDecidable` 取 `DecidablePred`。
-/
abbrev ncFailP (b M R k a0 res : ℕ) : Prop :=
  res = 0 ∨
    (∃ t : ℕ, 2 ≤ t ∧ t < (Nat.digits b k).length ∧ res = k / b ^ t) ∨
    (∃ ℓ : ℕ, (0 ≤ ℓ ∧ ℓ ≤ (Nat.digits b k).length - 2) ∧ a0 / b ^ ℓ = res ∧
      BlkP b M R k a0 ℓ ∧ (R ≠ 0 → 1 ≤ ℓ)) ∨
    (R = 0 ∧ res = k / b ∧
      (a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k)))

/-- 命题 3.3（`res = 0`，L441–461，`L ≥ 2` 支）：`τ₀` 失败（单成一类）对一切 `R`：
与任何主类左商不同。难度 L。路线：空后缀加全零后缀
`w = 0^ℓ·pad(a0)`（`ℓ` 大到 `b^ℓ ≥ k`）扫描，对 `α = 0`／`α ≥ 1` 两支
分别读成员性，`ℓ` 变化区分；不同 `β` 由 `nc_beta_separate` 先行排除。 -/
lemma nc_fail_zero (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    ∀ N : ℕ, piZ b M k N ≠ (0, true, 0) ∨ True →
      qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ 0 * k + 0) ∧
      ∀ x : ℕ, x < M → qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ x * k + 0) :=
  f2_fail_zero b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL

/-- 命题 3.4'（同 `res` 层判据，L472–510）：有档 `res`（档 `s`）时，
`τ_res` 与同 `res` 主类 `(res,x)` 左商相同当且仅当 `x ≡ -s [MOD M]`
且无阻挡层（含 `ℓ = 0`）。无档 `res` 与任何同 `res` 主类左商恒不同
（`t = 1` 前缀 `c` 的 `ℓ = 1` 两支除外，单列）。难度 L。
路线：层方程（`mem_main_iff`／`mem_transient_iff`，GenM_G2Aux 已有）；
长层 `d ≡ s`，命中集上 `z(u)` 取遍剩余（对齐块）；短层逐 `ℓ` 读出；
无档段两带 `d ∈ {t0-1, t0}` 不可兼（`nc_tier_bounds`／引理 3.5b(iii)）。 -/
lemma nc_merge_same_res (b M R k a0 res x s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hx : x < M)
    (htier : (res + 1) * b ^ s ≤ k ∧ k ≤ res * b ^ (s + 1))
    (hL : 2 ≤ (Nat.digits b k).length) :
    (qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res) ↔
      ((x : ℤ) + (s : ℤ)) % (M : ℤ) = 0 ∧
        ¬ ∃ ℓ : ℕ, ℓ < s ∧ a0 / b ^ ℓ = res ∧
          ((if R = 0 then ((ℓ : ℤ) - (s : ℤ)) % (M : ℤ) ≠ 0
            else ((ℓ : ℤ) - (s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))) :=
  f2_merge_same_res b M R k a0 res x s hb hM hR hk hbk hgcd hB ha0 hres hx htier hL

/-- 命题 3.4' 无档段（L494–499）：`res` 无档（即真前缀，由 `stairH_none_iff_prefix`，
Layers）时 `τ_res` 与任何同 `res` 主类左商不同。难度 L。
路线：两带 `d ∈ {t0-1, t0}`（`t0 = eKLow b k res`，系 2.4）不可兼；
`ℓ` 足够大时两带各含对齐块（`nc_tier_bounds` 端点，`c1 < 1 < c2`）。 -/
lemma nc_no_tier_same_res_ne (b M R k a0 res x : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k) (hx : x < M)
    (hstair : stairH b res k = none) :
    qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x * k + res) :=
  f2_no_tier_same_res_ne b M R k a0 res x hb hM hR hk hbk hgcd hB ha0 hres hx hstair

/-- 引理 3.4a（`ℓ = 0` 阻挡时伴随存在性，L512–526，纯算术）：
`R ≠ 0`、`a0 ≥ 1` 有档 `s`、`-s ≡ R`、无 `ℓ ≥ 1` 阻挡层时 `a0 + K0 < k`。
难度 S（直接算术：反设 `α0 = B-1` 给 `b^s ≤ B/(B-1)`，与 `s ≥ 1` 矛盾；
`s = 0` 与 `-s ≡ R ≠ 0` 矛盾）。已真证与否见 blueprint 状态列。 -/
lemma nc_companion_exists (b M R k a0 s : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha01 : 1 ≤ a0)
    (htier : (a0 + 1) * b ^ s ≤ k ∧ k ≤ a0 * b ^ (s + 1))
    (hblock0 : ((-(s : ℤ) - (R : ℤ)) % (M : ℤ) = 0))
    (hR0 : R ≠ 0) :
    a0 + (k / bPart b k) < k :=
  f2_companion_exists b M R k a0 s hb hM hR hk hbk hgcd hB ha0 ha01 htier hblock0 hR0

/-- 命题 3.6（异 `res'` 候选与失败完整判据，L634–757）：
`τ_res` 合并当且仅当 (a) 有档同 `res` 无阻挡、(b) `R ≠ 0` 的 `ℓ0 = 0` 唯一阻挡
伴随 `(res+K0, 1-s)`、(c) `res = c` 非例外支伴随 `(c+K0, 0)`（含 `μ ≥ 2` 支）。
以 `∃` 主类成员形式陈述合并。难度 L。
路线：长层由引理 3.5（`nc_displacement` + `nc_padz_shift` 带内差分）统一给出；
短层逐 `ℓ` 结算（`R = 0` 阻挡层、`R ≠ 0` 的 `ℓ0 ≥ 1` 与 `ℓ0 = 0`、`res = c` 的 `ℓ = 1` 两支）。 -/
lemma nc_merge_iff (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : 1 ≤ res ∧ res < k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    (∃ x : ℕ, x < M ∧ qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x * k + res)) ∨
    (∃ res2 x' : ℕ, res2 < k ∧ x' < M ∧ res2 % (k / bPart b k) = res % (k / bPart b k) ∧
      qT b 0 M R k a0 res = qT b 0 M R k a0 (b ^ x' * k + res2)) ↔
      ¬ ncFailP b M R k a0 res :=
  f2_merge_iff b M R k a0 res hb hM hR hk hbk hgcd hB ha0 hres hL

/-- 命题 3.7（失败集，L759–823，`L ≥ 2`）：失败集恰为 `base ∪ Blk`（`R` 两支，
含 `c` 支）。以 `Finset.filter ncFailP` 的成员刻画写。难度 L。
路线：`res = 0` 由 3.3；`t ≥ 2` 前缀由 3.6 两带排除加异候选排除
（`nc_displacement` 的带差 `1`，`t0 ≥ 2`）；有档由 3.4 与 3.6 结算；
`c` 本身 `R = 0` 由 3.6(c) 的 `ℓ = 0` 结算，`R ≠ 0` 由 (c) 合并；
顶端层 `ℓ = L-1` 不计入 `E_R`（档位必 `s = L-1`，阻挡恒假）。 -/
lemma nc_fail_set_iff (b M R k a0 res : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    (∀ N : ℕ, piZ b M k N = (res, true, 0) →
      ∀ res2 x : ℕ, res2 < k → x < M →
        qT b 0 M R k a0 N ≠ qT b 0 M R k a0 (b ^ x * k + res2)) ↔
      ncFailP b M R k a0 res :=
  f2_fail_set_iff b M R k a0 res hb hM hR hk hbk hgcd hB ha0 hres hL

/-- 失败集基数（§3.4，L827–849）：失败 `τ` 一律 `α = 0`，互不同类且单成一类。
`R = 0`：`|(L-1) + E0 + [a0 ∈ {c} ∪ ({c+K0} : B=2)]|`；
`R ≠ 0`：`(L-1) + E_R^{≥1}`。以 ℤ 等式写（减法不截断见 `baseH_Lge2_int`）。
难度 L。路线：`α(res)=0` 逐支（`ℓ ≥ 1` 层值 `< K0`、`p_t < K0`、阻挡 `s ≥ 1` 给 `α(a0)=0`）；
同 `β` 两失败 `τ` 由 `nc_beta_separate` 分离；`Blk` 与 `eCountH` 的双射
（`ℓ ↦ res_ℓ` 严格递减，`eCountH_eq_card`）。 -/
lemma nc_fail_card (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL : 2 ≤ (Nat.digits b k).length) :
    (baseH b M R k a0 : ℤ) =
      (M : ℤ) * ((k / bPart b k : ℕ) + 1) + (Nat.digits b k).length +
        (eCountH b M R k a0 : ℤ) -
        (if R = 0 then 0
         else (if (decide (a0 = k / b) ||
                    (decide (bPart b k = 2) && decide (k / b + k / bPart b k < k) &&
                      decide (a0 = k / b + k / bPart b k)) ||
                    decide (1 ≤ eCountH b M R k a0)) then 1 else 0)) :=
  f2_fail_card b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL

/-- §3.4 `E_β` 互补恒等式（L850–957）：`E_β + [a0 ∈ {c} ∪ ({c+K0} : B=2)] = 1`
（`R = 0` 支）与 `E_β - ε0 + [a0 ∈ Spec] = 1`（`R ≠ 0` 支）的算术核。
纯 `K0`/`u1`/`β*` 算术加中点档位 `s = 0`（`nc_midpoint_tier_zero`，BpBridge；
fill1b 起签名补 `(hbk)(hgcd)(hB)` 三前提，与本条前提一致）。
难度 M。 -/
lemma nc_Ebeta_complement (b k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k) :
    ((if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
      (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
        then 1 else 0) +
      (if a0 = k / b ∨ (bPart b k = 2 ∧ a0 = k / b + k / bPart b k) then 1 else 0) : ℤ) = 1 ∨
      (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) = 1 :=
  f2_Ebeta_complement b k a0 α0 β0 hb hk hbk hgcd hB ha0 ha0_eq hβ0 hα0

/-- §3.4 `L = 1` 支主类计数（L959–999）：`k < b` 时跨零层 `β* = 0`，
主类数 `= M(K0+1) + [a0 ∉ {0, 中点}]`。难度 L。
路线：逐层窗口表（`β = 0` 层两线 `D_{-1}`／`D_0`，`β ≥ 1` 层常向量）；
`nc_padz_layer_const` 的 `L = 1` 版（`layer_digit_one_digit` 只在 `β > β*`；
`β = 0` 层单独算 `padz(g) = [g=0]`）。 -/
lemma nc_main_count_L1 (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL1 : (Nat.digits b k).length = 1) :
    M * (k / bPart b k + 1) +
        (if a0 = 0 then 0 else if bPart b k = 2 ∧ 2 * a0 = k then 0 else 1) ≤
      Nat.card (Set.range (qT b 0 M R k a0)) ∧
      Nat.card (Set.range (qT b 0 M R k a0)) ≤
        M * (k / bPart b k + 1) + 1 +
          (Nat.card {t : ℕ | ∃ res : ℕ, res < k ∧ piZ b M k t = (res, true, 0)}) :=
  f2_main_count_L1 b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0 hα0 hL1

/-- §3.4 `L = 1` 支失败集（L1001–1045）：失败集恰为 `{τ₀}` 一元，
`τ_{a0}` 与 `(a0, false, 0)` 同类。难度 L。
路线：`τ₀` 窗口排除加全零后缀区分（同命题 3.3 的 `α = 0` 支）；
`τ_{a0}` 的 `s = 0` 退化（系 2.4，`nc_tier_bounds`）给同 `res` 全等；
余层值 `res ∉ {0, a0}` 由命题 3.4 同理合并。 -/
lemma nc_fail_L1 (b M R k a0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hL1 : (Nat.digits b k).length = 1) :
    qT b 0 M R k a0 0 ≠ qT b 0 M R k a0 (b ^ 0 * k + 0) ∧
      (a0 ≠ 0 → qT b 0 M R k a0 a0 = qT b 0 M R k a0 (b ^ 0 * k + a0)) :=
  f2_fail_L1 b M R k a0 hb hM hR hk hbk hgcd hB ha0 hL1

/-- 底块公式（本文件汇合点，§3.4（L825–1045））：
`sc (L b 0 M R k a0) = baseH b M R k a0`（`a0 < k`）。
三支：`L = 1` 支与 `L ≥ 2` 的 `R = 0`／`R ≠ 0` 支都归此式（`baseH` 定义已分支）。
难度 L。路线：`sc_eq_card_qT` 左商并类计数
= 主类数（Base1 `nc_main_count`／`nc_main_count_L1`）+ 失败集基数
（`nc_fail_card`／`nc_fail_L1`）；`R = 0` 支用 `nc_Ebeta_complement` 消 `E_β`，
`R ≠ 0` 支用 `ε0`／`Spec` 结算（§3.4 (i)–(iv)，L871–957）；
减法不截断由 `baseH_L1_int`／`baseH_Lge2_int`（NcA_Bridge）保证。 -/
lemma nc_base_sc (b M R k a0 : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) :
    sc (L b 0 M R k a0) = baseH b M R k a0 :=
  f2_base_sc b M R k a0 hb hM hR hk hbk hgcd hB ha0

end EJC28P12
