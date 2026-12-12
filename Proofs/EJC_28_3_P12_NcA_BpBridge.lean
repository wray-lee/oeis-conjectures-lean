import Proofs.EJC_28_3_P12_NcA_Layers
import Proofs.EJC_28_3_P12_GenM_Bridge
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Long_M6a
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.Group.Nat

/-!
# r31 NcA：桥接口层（`nc_` 前缀转发 + 本层算术件）

上层：`EJC_28_3_P12_NcA_Defs`（冻结定义）、`EJC_28_3_P12_NcA_Bridge`（26 条）、
`EJC_28_3_P12_NcA_Layers`（16 条）。本文件只放两类东西：
- 直接转发既有引理的 `nc_` 短名（证明体一行）；
- 纸面 §3 的纯算术小件：`padz`（ℤ 值量）、`gBeta`/`layerI`、逐层常值、
  一位差分、位移 `D`、档位三不等式（§5 两带定位）、`c = β*`、中点 `s = 0`。
其余重引理（窗口分类、命中带、主类计数、失败集）留在 Base1/Base2/Chain。

转发口径（typo 实测订正，见 blueprint §6）：
- `nc_chi_block_zero` = `chi_block_zero`（M6a L84，引理 0）；
- `nc_reachability` = GenM_Bridge `reachability_iff`；
- `nc_digits_length_mul_pow` / `nc_aligned_block_exists` 同理。
`scH_unfold`、`eCountH_eq_card`、`bPart_basic`、`stairH_eq_some_iff`、
`tier` 系列在 NcA_Bridge/Layers 中，下层直接用原名，不在此转发。
-/

namespace EJC28P12

/-- 引理 0（拼接计零）：`chi b 0 M (a * b^s + u) = chi b 0 M a + (s - len_b(u) + count0 u) % M`。
直接转发 `chi_block_zero`（M6a L84）。纸面：proof.md 引理 0（L15）。 -/
lemma nc_chi_block_zero (b M a u s : ℕ) (hb : 2 ≤ b) (ha : 0 < a) (hu : u < b ^ s) :
    chi b 0 M (a * b ^ s + u) =
      (chi b 0 M a + chi b 0 M u + (s - (Nat.digits b u).length)) % M :=
  chi_block_zero b M a u s hb ha hu

/-- 可达性引理：`∃ e < b^ℓ, (res*b^ℓ+e)%m0 = a0 ∧ (res*b^ℓ+e)/m0 = u0`
当且仅当 `0 ≤ u0*m0+a0 - res*b^ℓ < b^ℓ`（ℤ 形）。
直接转发 GenM_Bridge `reachability_iff`。纸面：§0／§3.1、定理 G §3.1。 -/
lemma nc_reachability (b m0 res a0 ℓ u0 : ℕ) (hm0 : 1 ≤ m0) (ha0 : a0 < m0) :
    (∃ e < b ^ ℓ, (res * b ^ ℓ + e) % m0 = a0 ∧ (res * b ^ ℓ + e) / m0 = u0) ↔
      ((0 : ℤ) ≤ (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ ∧
       (u0 : ℤ) * (m0 : ℤ) + (a0 : ℤ) - (res : ℤ) * (b : ℤ) ^ ℓ < (b : ℤ) ^ ℓ) :=
  reachability_iff b m0 res a0 ℓ u0 hm0 ha0

/-- `digits_length_mul_pow` 转发（GenM_Bridge）：`(Nat.digits b (k*b^j)).length = len + j`。
纸面：§1 `L` 与 `len_b(k*b^j)`。 -/
lemma nc_digits_length_mul_pow (b k j : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    (Nat.digits b (k * b ^ j)).length = (Nat.digits b k).length + j :=
  digits_length_mul_pow b k j hb hk

/-- 对齐块引理转发（GenM_Bridge `aligned_block_exists`）：命中区间长 `> 3*b^s`
时含整对齐块 `[A*b^s, (A+1)*b^s)`。纸面：§3.1、§3.1 分离段、§3.3。 -/
lemma nc_aligned_block_exists (b s X Len : ℕ) (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hLen : 3 * b ^ s < Len) :
    ∃ A : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      ∀ i ≤ s, (Nat.digits b (A * b ^ s + (b ^ i - 1))).count 0 =
        (Nat.digits b A).count 0 + s - i :=
  aligned_block_exists b s X Len hb hs hLen

/-- 对齐块剩余覆盖转发（GenM_Bridge `aligned_block_hits_all_residues`）：
块内每剩余 `ρ < M` 被 `chi` 命中。纸面：§3.1 筹码、命题 3.4' 长层、§5.1。 -/
lemma nc_aligned_block_hits (b M s X Len : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hs : 1 ≤ s) (hMs : M ≤ s + 1) (hLen : 3 * b ^ s < Len) :
    ∃ A : ℕ, 1 ≤ A ∧ X ≤ A * b ^ s ∧ (A + 1) * b ^ s ≤ X + Len ∧
      ∀ ρ < M, ∃ v < b ^ s, chi b 0 M (A * b ^ s + v) = ρ :=
  aligned_block_hits_all_residues b M s X Len hb hM hs hMs hLen

/-! ### padz 与层商（§3 纯算术） -/

/-- `padz b w = count0 w + 1 - len_b w`（ℤ 值）。纸面 §3.1 命题 3.1（L270）：
`padz(q) = z(q) + 1 - len_b(q)`，约定 `len_b 0 = 0`、`z 0 = 0`，故 `padz 0 = 1`。
ℤ 值量是因为 `padz` 在 `α = 0, g = 1` 处取 `-1`（引理 3.1a）。 -/
def padz (b w : ℕ) : ℤ :=
  ((Nat.digits b w).count 0 : ℤ) + 1 - ((Nat.digits b w).length : ℤ)

/-- `padz 0 = 1`。纸面：命题 3.1 定义约定（L270）。 -/
lemma nc_padz_zero (b : ℕ) (hb : 2 ≤ b) : padz b 0 = 1 := by
  unfold padz
  simp [Nat.digits_zero]

/-- `g_β(d) = (β*b + d) / k`（§2.3，L200）。`layerI b k β = I_β` 为闭区间 `[β*b/k, (β*b+b-1)/k]`。 -/
def gBeta (b k β d : ℕ) : ℕ := (β * b + d) / k

/-- §2.3 层区间 `I_β`：`gBeta b k β` 在 `d ∈ [0, b)` 的值域，
显式写成闭整数区间 `Finset.Icc (β*b/k) ((β*b+b-1)/k)`（Lemma 2.5(ii)）。 -/
def layerI (b k β : ℕ) : Finset ℕ :=
  Finset.Icc (β * b / k) ((β * b + b - 1) / k)

/-- `(†₁)` 一步商分解（§3.1，L260–262）：`res = α*K0 + β`（`β < K0`）时
`⌊(res*b + d)/k⌋ = α*u1 + g_β(d)`。证明只用 `k = B*K0`、`b = B*u1` 与 `α < B`，
`β` 层余数同：`(res*b+d) % k = (β*b+d) % k` 同本科。
纸面：命题 3.1 证明 (1)（L260–262）。难度 M。 -/
lemma nc_floor_step (b k B K0 u1 α β d : ℕ)
    (hBpos : 0 < B) (hK0 : k = B * K0) (hb1 : b = B * u1)
    (hα : α < B) (hβK0 : β < K0) (hd : d < b) :
    (α * K0 + β) * b + d = k * (α * u1 + gBeta b k β d) + ((β * b + d) % k) := by
  have hstep : (α * K0 + β) * b + d = α * u1 * k + (β * b + d) := by
    have e1 : α * K0 * b = α * u1 * k := by
      rw [hb1, hK0]; ring
    calc (α * K0 + β) * b + d = α * K0 * b + (β * b + d) := by ring
      _ = α * u1 * k + (β * b + d) := by rw [e1]
  have hgβ : gBeta b k β d = (β * b + d) / k := rfl
  have hkpos : 0 < k := by rw [hK0]; exact Nat.mul_pos hBpos (by omega)
  have hmodlt : (β * b + d) % k < k := Nat.mod_lt _ hkpos
  have e : β * b + d = k * ((β * b + d) / k) + (β * b + d) % k := (Nat.div_add_mod _ _).symm
  calc (α * K0 + β) * b + d = α * u1 * k + (β * b + d) := hstep
    _ = α * u1 * k + (k * ((β * b + d) / k) + (β * b + d) % k) := by conv_rhs => rw [← e]
    _ = k * (α * u1 + gBeta b k β d) + ((β * b + d) % k) := by rw [hgβ]; ring
/-- `(†₁)` 余数同本科版本：`(α*K0 + β)*b + d ≡ β*b + d [MOD k]`，即两端模 `k` 相等。
上条商公式的同伴件（命题 3.1 (1) 的余数只依赖 `(β, d)`）。纯算术，难度 S。 -/
lemma nc_floor_step_mod (b k B K0 α β d : ℕ) (hBpos : 0 < B) (hK0 : k = B * K0)
    (hK0pos : 0 < K0) (hβK0 : β < K0) (hbB : B ∣ b) :
    ((α * K0 + β) * b + d) % k = (β * b + d) % k := by
  obtain ⟨u1, hu1⟩ := hbB
  have e : (α * K0 + β) * b + d = k * (α * u1) + (β * b + d) := by
    rw [hu1, hK0]; ring
  rw [e, Nat.mul_add_mod]

/-- 引理 2.5(iv) 常值（§2.3，L209–236）：`β ≠ β*`、`α < B`、`g ∈ I_β` 时
`padz (α*u1 + g) = 0`（一位非零数 `1 ≤ α*u1+g < b`，`z = 0`、`len = 1`）。
纸面：命题 3.2 非跨零层计数（L391–395）。难度 M。 -/
lemma nc_padz_layer_const (b k β α g : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hβlt_imp : β < (k / bPart b k - 1) / (b / bPart b k) → 1 ≤ α)
    (hβne : β ≠ (k / bPart b k - 1) / (b / bPart b k))
    (hβK0 : β < k / bPart b k) (hα : α < bPart b k)
    (hg_lo : β * b / k ≤ g) (hg_hi : g ≤ (β * b + b - 1) / k) :
    padz b (α * (b / bPart b k) + g) = 0 := by
  obtain ⟨hB2le, -, -, -, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hone : 1 ≤ α * (b / bPart b k) + g ∧ α * (b / bPart b k) + g < b := by
    by_cases hβlt : β < (k / bPart b k - 1) / (b / bPart b k)
    · -- β < β*: g ≤ (β*b+b-1)/k = 0 (layer_below_eq_zero), g = 0; α ≥ 1 否则 α*u1+g = 0
      have hup : (β * b + b - 1) / k = 0 :=
        layer_below_eq_zero b k β hb hk hbk hgcd hB hβlt
      have hg0 : g = 0 := by omega
      have hα1 : 1 ≤ α := hβlt_imp hβlt
      have hu1 : 1 ≤ b / bPart b k := Nat.div_pos (Nat.le_of_dvd (by omega) hB) (by omega)
      have hbB : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
      have h1 : α * (b / bPart b k) ≤ (bPart b k - 1) * (b / bPart b k) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (bPart b k - 1) * (b / bPart b k) < b := by
        have e : (bPart b k - 1) * (b / bPart b k) + (b / bPart b k) = b := by
          have hBpos : 0 < bPart b k := by omega
          calc (bPart b k - 1) * (b / bPart b k) + (b / bPart b k)
              = (bPart b k) * (b / bPart b k) := by
                rw [show (bPart b k - 1) * (b / bPart b k) + (b / bPart b k) =
                  ((bPart b k - 1) + 1) * (b / bPart b k) by ring]
                congr 1; omega
            _ = b := hbB
        omega
      constructor
      · have hpos : 0 < α * (b / bPart b k) :=
          Nat.mul_pos (by omega) hu1
        omega
      · omega
    · have hβgt : (k / bPart b k - 1) / (b / bPart b k) < β := by omega
      exact layer_digit_one_digit b k β α g hb hk hbk hgcd hB hβgt hβK0 hα hg_lo hg_hi
  unfold padz
  rw [Nat.digits_of_lt b _ (by omega) hone.2]
  simp only [List.count_cons, List.length_cons, List.count_nil, beq_iff_eq, if_neg (show ¬ (α * (b / bPart b k) + g = 0) by omega)]
  simp

/-- 引理 3.1a（`padz` 一位差分，窄化版，L364–376）：
`d₀ = -1`，`α ≥ 1` 时 `d_α = 0`，即 `padz (α*u1+1) - padz (α*u1) = -1`（`α = 0`）
或 `0`（`α ≥ 1`）。纯一位数计算：`1 ≤ α*u1 < b`（`α < B`）时两位均为一位非零；
`q+1 = b` 支（`α*u1+1 = b`）`padz b = 0`。难度 M。 -/
lemma nc_padz_one_digit_diff (b B u1 α : ℕ) (hb : 2 ≤ b)
    (hα : α < B) (hBu1 : B * u1 = b) (hu1pos : 1 ≤ u1) :
    padz b (α * u1 + 1) - padz b (α * u1) =
      if α = 0 then (-1 : ℤ) else 0 := by
  by_cases hα0 : α = 0
  · subst hα0
    simp only [zero_mul, zero_add, ↓reduceIte]
    have h1 : padz b 1 = 0 := by
      unfold padz
      rw [Nat.digits_of_lt b 1 (by omega) hb]
      simp
    rw [h1, nc_padz_zero b hb]; simp
  · simp only [hα0, ↓reduceIte]
    have hq1 : 1 ≤ α * u1 := Nat.mul_pos (by omega) hu1pos
    have hq : α * u1 < b := by
      have h1 : α * u1 < B * u1 := (Nat.mul_lt_mul_right hu1pos).mpr hα
      omega
    have hq1' : α * u1 + 1 ≤ b := by
      have h1 : (α + 1) * u1 ≤ B * u1 := Nat.mul_le_mul_right u1 (by omega)
      have h2 : α * u1 < (α + 1) * u1 := by
        rw [add_mul, one_mul]; omega
      omega
    have hp1 : padz b (α * u1) = 0 := by
      unfold padz
      rw [Nat.digits_of_lt b _ (by omega) hq]
      simp [show α * u1 ≠ 0 by omega]
    by_cases hcase : α * u1 + 1 < b
    · have hp2 : padz b (α * u1 + 1) = 0 := by
        unfold padz
        rw [Nat.digits_of_lt b _ (by omega) hcase]
        simp [show α * u1 + 1 ≠ 0 by omega]
      rw [hp1, hp2]; simp
    · have heq : α * u1 + 1 = b := by omega
      have hp2 : padz b (α * u1 + 1) = 0 := by
        rw [heq]
        unfold padz
        have hd : Nat.digits b b = [0, 1] := by
          rw [Nat.digits_def' (show 1 < b by omega) (by omega : 0 < b),
            show b % b = 0 by simp,
            show b / b = 1 by exact Nat.div_self (by omega),
            Nat.digits_of_lt b 1 (by omega) hb]
        rw [hd]; simp
      rw [hp1, hp2]; simp

/-- 位移 `D_α` 无进位差分（引理 3.5(2) 前导零支一般形，L566–574）：
`u < b^s`、`A ≥ 1` 时 `padz (u + A*b^s) - padz u = count0 A - len_b A`（ℤ），
与 `u` 的形无关（两带 `δ` 相同）。证明走引理 0 拼接（`chi_block_zero` 的计数版本
`count0_append_digits`）。难度 M。 -/
-- `padz` 块拼接的正确形式（`nc_padz_block` 的陈述形为假，见下）：
-- `padz (A*b^s+u) = padz A + count0 u - len_b u`。
lemma nc_padz_block_aux (b A u s : ℕ) (hb : 2 ≤ b) (hA : 1 ≤ A) (hu : u < b ^ s) :
    padz b (A * b ^ s + u) =
      padz b A + ((Nat.digits b u).count 0 : ℤ) - ((Nat.digits b u).length : ℤ) := by
  have hlenle : (Nat.digits b u).length ≤ s :=
    (Nat.digits_length_le_iff (by omega) u).mpr hu
  have hd := Nat.digits_append_zeroes_append_digits (b := b)
    (k := s - (Nat.digits b u).length) (m := A) (n := u) (by omega) hA
  rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
  have hKA : A * b ^ s + u = u + b ^ s * A := by ring
  unfold padz
  rw [hKA, ← hd]
  simp only [List.count_append, List.length_append, List.count_replicate_self,
    List.length_replicate]
  push_cast [Nat.cast_sub hlenle]
  ring

lemma nc_padz_shift (b u s A : ℕ) (hb : 2 ≤ b) (hu : u < b ^ s) (hA : 1 ≤ A) :
    padz b (u + A * b ^ s) - padz b u =
      ((Nat.digits b A).count 0 : ℤ) - ((Nat.digits b A).length : ℤ) := by
  have h := nc_padz_block_aux b A u s hb hA hu
  rw [show u + A * b ^ s = A * b ^ s + u by ring, h]
  unfold padz
  ring
/-- `padz` 的块拼接版（引理 3.5 前导零支的计数源，L566–571）：`u < b^s` 时
`padz (A*b^s + u) = padz A + count0(u) - len_b(u)`（ℤ）。
签名变更（fill1b，主会话授权）：旧假陈述右端 `s - len_b(u)` 漏了 `count0(u)`
（stmtcheck 82302 例字面检查，最小反例 `b=2,A=1,s=1,u=0`；见 blueprint §4.1/§8）。
正确形与上方可真证的 `nc_padz_block_aux` 逐字相同，此处直接转发。 -/
lemma nc_padz_block (b A u s : ℕ) (hb : 2 ≤ b) (hA : 1 ≤ A) (hu : u < b ^ s) :
    padz b (A * b ^ s + u) =
      padz b A + ((Nat.digits b u).count 0 : ℤ) - ((Nat.digits b u).length : ℤ) :=
  nc_padz_block_aux b A u s hb hA hu

/-- 引理 3.5(1) 位移（L537）：同 `β` 候选、相对层 `ℓ' = ℓ - h ≥ 1` 时
`u₂ - u = α'*u1*b^(ℓ-h-1)`，其中 `u = ⌊(res*b^ℓ+e)/m0⌋`、`u₂ = ⌊(res₂*b^ℓ+e)/m0⌋`，
`res₂ = res + α'*K0`，`m0 = k*b^h`。纯算术：`α'*K0*b^ℓ = (α'*u1*b^(ℓ-h-1)) * m0`。
难度 S。 -/
lemma nc_displacement (b k h ℓ α' res e : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) (hℓ : h + 1 ≤ ℓ) :
    (res + α' * (k / bPart b k)) * b ^ ℓ + e =
      (res * b ^ ℓ + e) + (α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h) := by
  obtain ⟨hB2le, -, -, -, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hbB : bPart b k * (b / bPart b k) = b := Nat.mul_div_cancel' hB
  have hpow : b ^ (ℓ - h - 1) * b ^ h * b = b ^ ℓ := by
    have e1 : b ^ (ℓ - h - 1) * b ^ h = b ^ (ℓ - h - 1 + h) := (pow_add b _ _).symm
    have e : b ^ (ℓ - h - 1) * b ^ h * b = b ^ (ℓ - h - 1 + h + 1) := by
      rw [e1]
      have e2 : b ^ (ℓ - h - 1 + h) * b = b ^ (ℓ - h - 1 + h + 1) := by
        have h1 : b ^ (ℓ - h - 1 + h + 1) = b ^ (ℓ - h - 1 + h) * b := by
          rw [pow_succ]
        exact h1.symm
      exact e2
    rw [e]
    congr 1
    omega
  -- α'*K0*b^ℓ = (α'*u1*b^(ℓ-h-1)) * m0：两边同乘 B 后逐项消 B（B*K0=k, B*u1=b）
  have e1 : (bPart b k) * (α' * (k / bPart b k) * b ^ ℓ) =
      (bPart b k) * ((α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h)) := by
    have step1 : (bPart b k) * (α' * (k / bPart b k) * b ^ ℓ) = α' * k * b ^ ℓ := by
      rw [show (bPart b k) * (α' * (k / bPart b k) * b ^ ℓ) =
          α' * ((bPart b k) * (k / bPart b k)) * b ^ ℓ by ring, hmul]
    have step2 : (bPart b k) * ((α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h)) =
        α' * k * b ^ ℓ := by
      have e2 : (bPart b k) * ((α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h)) =
          α' * (((bPart b k) * (b / bPart b k)) * b ^ (ℓ - h - 1) * b ^ h) * k := by ring
      rw [e2, hbB]
      have e3 : b ^ (ℓ - h - 1) * b ^ h * b = b ^ ℓ := hpow
      calc α' * (b * b ^ (ℓ - h - 1) * b ^ h) * k
          = α' * (k * (b ^ (ℓ - h - 1) * b ^ h * b)) := by ring
        _ = α' * k * b ^ ℓ := by rw [e3]; ring
    rw [step1, step2]
  have h1 : α' * (k / bPart b k) * b ^ ℓ =
      (α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h) :=
    Nat.mul_left_cancel (by omega : 0 < bPart b k) e1
  calc (res + α' * (k / bPart b k)) * b ^ ℓ + e
      = (res * b ^ ℓ + e) + α' * (k / bPart b k) * b ^ ℓ := by ring
    _ = (res * b ^ ℓ + e) + (α' * (b / bPart b k) * b ^ (ℓ - h - 1)) * (k * b ^ h) := by
        rw [h1]

/-- 档位端点估计的中间不等式（`nc_tier_bounds` 的算术核，引理 3.5b(i)）：
`res` 在 `κ` 下有档 `s` 时 `b^(ℓ-s-1) * κ ≤ res*b^ℓ`（`s < ℓ`）与
`(res+1)*b^ℓ < κ`（`ℓ ≤ s`，`ℓ = s` 时 `(res+1)*b^ℓ ≤ κ` 只给上界）。
纯不等式，难度 S。 -/
lemma nc_tier_arith (b κ res s ℓ : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res)
    (hlow : (res + 1) * b ^ s ≤ κ) (hhigh : κ ≤ res * b ^ (s + 1)) :
    (ℓ ≤ s → (res + 1) * b ^ ℓ ≤ κ * (res + 1) / res) ∧
      (s < ℓ → b ^ (ℓ - s - 1) * κ ≤ res * b ^ ℓ ∧ (res + 1) * b ^ ℓ ≤ κ * b ^ (ℓ - s)) := by
  constructor
  · intro hℓs
    have h1 : (res + 1) * b ^ ℓ ≤ κ :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hℓs)) hlow
    have h2 : κ ≤ κ * (res + 1) / res := by
      rw [Nat.le_div_iff_mul_le hres]
      exact Nat.mul_le_mul_left κ (by omega)
    exact le_trans h1 h2
  · intro hsℓ
    constructor
    · have e : b ^ (ℓ - s - 1) * (res * b ^ (s + 1)) = res * b ^ ℓ := by
        calc b ^ (ℓ - s - 1) * (res * b ^ (s + 1))
            = res * (b ^ (ℓ - s - 1) * b ^ (s + 1)) := by ring
          _ = res * b ^ ℓ := by rw [← pow_add, show ℓ - s - 1 + (s + 1) = ℓ by omega]
      calc b ^ (ℓ - s - 1) * κ ≤ b ^ (ℓ - s - 1) * (res * b ^ (s + 1)) :=
            Nat.mul_le_mul_left _ hhigh
        _ = res * b ^ ℓ := e
    · have e2 : b ^ ℓ = b ^ s * b ^ (ℓ - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hsℓ.le]
      calc (res + 1) * b ^ ℓ = ((res + 1) * b ^ s) * b ^ (ℓ - s) := by rw [e2]; ring
        _ ≤ κ * b ^ (ℓ - s) := Nat.mul_le_mul_right _ hlow

/-- 档位三不等式（引理 3.5b(i) 端点估计，L598–602 ／ 引理 2.1）：
`res` 在 `κ` 下有档 `s`（两不等式）时，`ℓ ≥ s` 给出 `d = ℓ - len_b(u)` 的
定位不等式：`b^(ℓ-s-1) ≤ u < b^(ℓ-s)`（`ℓ > s`），`u = 0`（`ℓ = s`），
`u = 0`（`ℓ < s`，短层）。写成三条 ≤ 链。本条是纯不等式包装。难度 M。
纸面：命题 3.4' 证明（L486–488）、命题 5.1（L1073）。 -/
lemma nc_tier_bounds (b κ res s ℓ e : ℕ) (hb : 2 ≤ b) (hres : 1 ≤ res) (hκ : 0 < κ)
    (hlow : (res + 1) * b ^ s ≤ κ) (hhigh : κ ≤ res * b ^ (s + 1)) (he : e < b ^ ℓ) :
    (ℓ < s → (res * b ^ ℓ + e) / κ = 0) ∧ (ℓ = s → (res * b ^ ℓ + e) / κ = 0) ∧
      (s < ℓ → b ^ (ℓ - s - 1) ≤ (res * b ^ ℓ + e) / κ ∧ (res * b ^ ℓ + e) / κ < b ^ (ℓ - s)) := by
  obtain ⟨h_first, h_second⟩ := nc_tier_arith b κ res s ℓ hb hres hlow hhigh
  have hzero : ℓ ≤ s → (res * b ^ ℓ + e) / κ = 0 := by
    intro hℓs
    apply Nat.div_eq_of_lt
    have h1 : (res + 1) * b ^ ℓ ≤ κ :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hℓs)) hlow
    have e2 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
    omega
  refine ⟨fun h => hzero h.le, fun h => hzero h.le, fun hsℓ => ⟨?_, ?_⟩⟩
  · rw [Nat.le_div_iff_mul_le hκ]
    exact le_trans (h_second hsℓ).1 (Nat.le_add_right _ _)
  · rw [Nat.div_lt_iff_lt_mul hκ]
    have h1 : res * b ^ ℓ + e < (res + 1) * b ^ ℓ := by
      have e2 : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h2 : (res + 1) * b ^ ℓ ≤ κ * b ^ (ℓ - s) := (h_second hsℓ).2
    have h3 : κ * b ^ (ℓ - s) = b ^ (ℓ - s) * κ := by ring
    omega
/-- §3.4 `R = 0` 支 `c = β*`（L851–858）：`c = ⌊k/b⌋ = ⌊K0/u1⌋` 且
`c = β* = ⌊(K0-1)/u1⌋`，等价于 `¬ u1 ∣ K0`。定理假设下 `u1 ∤ K0`
（`u1 ∣ K0` 蕴 `u1 = 1` 蕴 `B = b` 蕴 `b ∣ k`，Layers `layer_cross_iff` 内已证同型）。难度 M。 -/
lemma nc_c_eq_beta_star (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    k / b = (k / bPart b k - 1) / (b / bPart b k) := by
  rw [← layer_cross_iff b k (k / b) hb hk hbk hgcd hB]
  have hmodpos : 0 < k % b := by
    rcases Nat.eq_zero_or_pos (k % b) with h0 | h0
    · exact (hbk (Nat.dvd_of_mod_eq_zero h0)).elim
    · exact h0
  have hmodlt : k % b < b := Nat.mod_lt k (by omega)
  have hdecomp : b * (k / b) + k % b = k := Nat.div_add_mod k b
  have e : (k / b) * b = b * (k / b) := by ring
  constructor <;> omega

/-- §3.4 中点档位 `s = 0`（L889–894、L907–919，`B = 2`、`a0 = c + K0`）：
两不等式 `(a0+1) ≤ k`、`k ≤ a0*b` 直接给 `s = 0`（引理 2.1 两式）。纯算术。难度 M。 -/
lemma nc_midpoint_tier_zero (b k a0 : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (hB2 : bPart b k = 2) (ha0 : a0 = k / b + k / bPart b k) :
    stairH b a0 k = some 0 := by
  have hb0 : 0 < b := by omega
  obtain ⟨hB2le, hBltb, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  rw [hB2] at hBltb hmul hK0ge
  -- 基本量：k = 2*(k/2)，1 ≤ k/2，b = 2*u1，u1 ≥ 2
  have hk2 : k = 2 * (k / 2) := hmul.symm
  have hK0ge' : 1 ≤ k / 2 := hK0ge
  obtain ⟨u1, hu1⟩ : ∃ u1 : ℕ, b = 2 * u1 := by
    refine ⟨b / 2, ?_⟩
    have hdvd : (2 : ℕ) ∣ b := by rw [← hB2]; exact hB
    exact (Nat.mul_div_cancel' hdvd).symm
  have hu1ge : 2 ≤ u1 := by omega
  have hb_eq : b = 2 * u1 := hu1
  -- c := k / b ≤ k/2 - 1：(k/b)*b + k%b = k，k%b ≥ 1，(k/b) ≥ 1 时 k/2 ≥ k/b + 1
  have hKb : b * (k / b) + k % b = k := Nat.div_add_mod k b
  have hmodpos : 1 ≤ k % b := by
    by_contra hlt
    push_neg at hlt
    have h0 : k % b = 0 := by omega
    exact hbk (Nat.dvd_of_mod_eq_zero h0)
  have hmodlt : k % b < b := Nat.mod_lt k hb0
  have hc_le : k / b ≤ k / 2 - 1 := by
    by_contra hle
    push_neg at hle
    have heq : k / b = k / 2 := by
      have h1 : k / b ≤ k / 2 := by
        apply Nat.div_le_div_left (by omega : 2 ≤ b)
        omega
      omega
    -- b*(k/b) = 2*u1*(k/2) ≥ 4*(k/2) = 2k > k - 1 ≥ (k/b)*b，矛盾
    have hge : (k / b) * b ≥ 4 * (k / 2) := by
      rw [heq, hb_eq]
      calc (k / 2) * (2 * u1) = ((k / 2) * 2) * u1 := by ring
        _ ≥ ((k / 2) * 2) * 2 := Nat.mul_le_mul_left _ hu1ge
        _ = 4 * (k / 2) := by ring
    have h3 : 4 * (k / 2) = 2 * k := by omega
    have hge' : 2 * k ≤ b * (k / b) := by
      have htmp := hge
      rw [Nat.mul_comm (k / b) b, h3] at htmp
      exact htmp
    exfalso
    have h1 : 2 * k + 1 ≤ b * (k / b) + k % b := Nat.add_le_add hge' hmodpos
    rw [hKb] at h1
    have h2 : k < 2 * k + 1 := by omega
    exact absurd h1 (Nat.not_le_of_gt h2)
  have ha0_eq2 : a0 = k / b + k / 2 := by rw [ha0, hB2]
  have ha0_lt : a0 < k := by omega
  have ha0_pos : 1 ≤ a0 := by
    rw [ha0_eq2]
    exact le_trans hK0ge' (Nat.le_add_left _ _)
  rw [stairH_eq_some_iff b a0 k 0 hb ha0_pos ha0_lt]
  constructor
  · show (a0 + 1) * b ^ 0 ≤ k
    rw [pow_zero, Nat.mul_one]
    omega
  · show k ≤ a0 * b ^ (0 + 1)
    rw [pow_one]
    have hge : k ≤ (k / 2) * b := by
      rw [hb_eq]
      have e1 : (k / 2) * (2 * u1) = k * u1 := by
        have e2 : (k / 2) * (2 * u1) = (2 * (k / 2)) * u1 := by ring
        rw [e2, ← hk2]
      rw [e1]
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * u1 := Nat.mul_le_mul_left k (by omega)
    have h1 : a0 * b = (k / b) * b + (k / 2) * b := by rw [ha0_eq2]; ring
    rw [h1]
    calc k ≤ (k / 2) * b := hge
      _ ≤ (k / b) * b + (k / 2) * b := Nat.le_add_left _ _

/-- 定理 H 假设下基本量包（`bPart_basic` 转发，含 `B ≥ 2`、`B < b`、`B ≤ k`、`K0 ≥ 1`、
`B*K0 = k`）。直接转发 NcA_Bridge `bPart_basic`。纸面：§1（L77–78）。 -/
lemma nc_bPart_basic (b k : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b) :
    2 ≤ bPart b k ∧ bPart b k < b ∧ bPart b k ≤ k ∧
      1 ≤ k / bPart b k ∧ bPart b k * (k / bPart b k) = k :=
  bPart_basic b k hb hk hbk hgcd hB

end EJC28P12
