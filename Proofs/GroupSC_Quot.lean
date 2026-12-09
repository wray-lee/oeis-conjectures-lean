import Proofs.GroupSC_Block

/-!
# GroupSC 第一阶段：商分类的算术引理（一般 t 版）

对应纸面稿 (1.1) 与 (2.1) 到 (2.5)。把已发表 `EJC_28_3_P12_General` 里的
`inT`、`mem_append_iff`、`inT_split`、`short_eq`、`long_iff`、`P`、`alpha_iff`、`modP`
从 `chi … % M = R` 改成 `Phi … ∈ S`。

一般 `t` 的关键：`long_iff` 与 `alpha_iff` 的右端写成 `∈ Utar`
（在 `H` 内与 `∈ S` 等价），再由 `mem_U_congr` 得到对 `K` 平移不变的版本
`long_congr`、`alpha_congr`（对应纸面稿 (2.3)、(2.4)、(2.5)）。本模块不需要 `Finite G`。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-! ### 成员关系的状态刻画（纸面稿 (1.1)） -/

/-- `N ∈ T = m X + r`（`r < m` 时）：`N % m = r` 且 `Φ(⌊N/m⌋) ∈ S`。 -/
def inTG (b : ℕ) (φ : ℕ → G) (S : Set G) (m r N : ℕ) : Prop :=
  N % m = r ∧ Phi b φ (N / m) ∈ S

lemma mem_LG_inTG (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (w : List (Fin b)) :
    w ∈ LG b φ S m r ↔ inTG b φ S m r (val b w) :=
  mem_LG_state b φ S m r hm hr w

lemma mem_append_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (w v : List (Fin b)) :
    w ++ v ∈ LG b φ S m r ↔
      inTG b φ S m r (val b w * b ^ v.length + val b v) := by
  rw [mem_LG_inTG b φ S m r hm hr, val_append]

/-- 在 `H` 内 `U = S ∩ H` 与 `S` 的成员关系一致。 -/
lemma mem_Utar_iff_of_mem_Hgen (b : ℕ) (φ : ℕ → G) (S : Set G) {x : G} (hx : x ∈ Hgen b φ) :
    x ∈ Utar b φ S ↔ x ∈ S :=
  ⟨fun h => h.1, fun h => Set.mem_inter h hx⟩

/-! ### 拆分引理 -/

/-- 引理 1 的应用：高位 `Y` 与低位 `D` 的状态相加。 -/
lemma inT_split (b : ℕ) (φ : ℕ → G) (S : Set G) (m r Y s D : ℕ) (hb : 2 ≤ b) (hφ0 : φ 0 = 0)
    (hm : 0 < m) (hD : D < m * b ^ s) :
    inTG b φ S m r (m * (Y * b ^ s) + D) ↔
      D % m = r ∧ Phi b φ Y + Phi b φ (D / m) ∈ S := by
  have hDm : D / m < b ^ s := (Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.mul_comm]; exact hD)
  unfold inTG
  rw [Nat.mul_add_mod, Nat.mul_add_div hm, Phi_add b φ hb hφ0 Y (D / m) s hDm]

/-- 纸面稿 (2.1)：长度 `≤ z` 的接受后缀必须是 `r % b^l`。 -/
lemma short_eq (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n l e : ℕ) (hl : l ≤ z) (he : e < b ^ l)
    (h : inTG b φ S (k * b ^ z) r (n * b ^ l + e)) : e = r % b ^ l := by
  have hdvd : b ^ l ∣ k * b ^ z := Dvd.dvd.mul_left (pow_dvd_pow b hl) k
  have h1 := Nat.mod_mod_of_dvd (n * b ^ l + e) hdvd
  rw [h.1] at h1
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

/-- 纸面稿 (2.2)：长后缀（长度 `l ≥ z`）由 `(n % k, Φ(n / k))` 决定。
右端写成 `∈ Utar`，对 `Φ(n / k)` 只依赖其模 `K` 的类（见 `long_congr`）。 -/
lemma long_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n l e : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hl : z ≤ l) (he : e < b ^ l) :
    inTG b φ S (k * b ^ z) r (n * b ^ l + e) ↔
      ((n % k) * b ^ l + e) % (k * b ^ z) = r ∧
      Phi b φ (n / k) + Phi b φ (((n % k) * b ^ l + e) / (k * b ^ z)) ∈ Utar b φ S := by
  have hpow : b ^ l = b ^ z * b ^ (l - z) := by rw [← pow_add, Nat.add_sub_cancel' hl]
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  have hj : n % k < k := Nat.mod_lt _ hk
  have hD : (n % k) * b ^ l + e < k * b ^ z * b ^ (l - z) := by
    have h1 : (n % k + 1) * b ^ l ≤ k * b ^ l := Nat.mul_le_mul_right _ hj
    have h2 : (n % k + 1) * b ^ l = n % k * b ^ l + b ^ l := by ring
    have h3 : k * b ^ z * b ^ (l - z) = k * b ^ l := by rw [hpow]; ring
    omega
  have hN : n * b ^ l + e = k * b ^ z * (n / k * b ^ (l - z)) + ((n % k) * b ^ l + e) := by
    have h0 : n * b ^ l = (k * (n / k) + n % k) * (b ^ z * b ^ (l - z)) := by
      rw [Nat.div_add_mod n k, ← hpow]
    rw [h0, hpow]; ring
  rw [hN, inT_split b φ S (k * b ^ z) r (n / k) (l - z) _ hb hφ0 hm hD]
  exact and_congr_right fun _ => (mem_Utar_iff_of_mem_Hgen b φ S
    ((Hgen b φ).add_mem (Phi_mem_Hgen b φ _ hb) (Phi_mem_Hgen b φ _ hb))).symm

/-- `long_iff` 的 `K` 平移不变版（纸面稿 (2.3)）：`n % k` 相同且
`Φ(n / k) - Φ(n' / k) ∈ K` 时，长后缀的接受性相同。 -/
lemma long_congr (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n n' l e : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hl : z ≤ l) (he : e < b ^ l)
    (h1 : n % k = n' % k) (h2 : Phi b φ (n / k) - Phi b φ (n' / k) ∈ Kstab b φ S) :
    inTG b φ S (k * b ^ z) r (n * b ^ l + e) ↔ inTG b φ S (k * b ^ z) r (n' * b ^ l + e) := by
  rw [long_iff b φ S k z r n l e hb hφ0 hk hl he, long_iff b φ S k z r n' l e hb hφ0 hk hl he, h1]
  exact and_congr_right fun _ => mem_U_congr b φ S h2

/-- `P N l`：长为 `l`、值为 `r % b^l` 的后缀在前缀 `N` 之后被接受（纸面稿 `P_ℓ(N)`）。 -/
def P (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r N l : ℕ) : Prop :=
  inTG b φ S (k * b ^ z) r (N * b ^ l + r % b ^ l)

/-- 长度 `l ≤ z` 的接受后缀迫使 `P n l`（由 `short_eq`）。 -/
lemma short_P (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n l e : ℕ) (hl : l ≤ z) (he : e < b ^ l)
    (h : inTG b φ S (k * b ^ z) r (n * b ^ l + e)) :
    P b φ S k z r n l := by
  unfold P
  rw [← short_eq b φ S k z r n l e hl he h]
  exact h

/-! ### 接受短词后的商类型 -/

/-- `P n α` 下的商：`n b^α + r % b^α = m Y + r`（纸面稿 (2.4) 的 `Y`）。 -/
def Yq (b k z r n α : ℕ) : ℕ := (n * b ^ α + r % b ^ α) / (k * b ^ z)

/-- `P n α` 蕴含 `Φ(Y) ∈ U`（纸面稿 (2.4)）。 -/
lemma Phi_Yq_mem (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n α : ℕ) (hb : 2 ≤ b)
    (hP : P b φ S k z r n α) : Phi b φ (Yq b k z r n α) ∈ Utar b φ S :=
  Set.mem_inter hP.2 (Phi_mem_Hgen b φ _ hb)

/-- 纸面稿 (2.5)：`P n α`（`α ≤ z`）之后，长度 `l ≥ α` 的后缀的接受性由 `Φ(Y)` 决定；
右端含 `Φ(Y)`（一般 `t` 版，`t = 1` 时再换成固定代表）。 -/
lemma alpha_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n α l e : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (hαz : α ≤ z) (hαl : α ≤ l)
    (he : e < b ^ l) (hP : P b φ S k z r n α) :
    inTG b φ S (k * b ^ z) r (n * b ^ l + e) ↔
      ((r / b ^ α) * b ^ l + e) % (k * b ^ z) = r ∧
      Phi b φ (Yq b k z r n α) +
        Phi b φ (((r / b ^ α) * b ^ l + e) / (k * b ^ z)) ∈ Utar b φ S := by
  have hm : 0 < k * b ^ z := Nat.mul_pos hk (pow_pos (by omega) z)
  obtain ⟨hP1, -⟩ := hP
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n * b ^ α + r % b ^ α) / (k * b ^ z) := ⟨_, rfl⟩
  have e1 : k * b ^ z * Y + r = n * b ^ α + r % b ^ α := by
    have := Nat.div_add_mod (n * b ^ α + r % b ^ α) (k * b ^ z)
    rw [hP1, ← hY] at this; exact this
  have e2 : b ^ α * (r / b ^ α) + r % b ^ α = r := Nat.div_add_mod r (b ^ α)
  have e3 : n * b ^ α = k * b ^ z * Y + r / b ^ α * b ^ α := by linarith
  have hpl : b ^ l = b ^ α * b ^ (l - α) := by rw [← pow_add, Nat.add_sub_cancel' hαl]
  have hz : b ^ z = b ^ (z - α) * b ^ α := by rw [← pow_add, Nat.sub_add_cancel hαz]
  have hN : n * b ^ l + e = k * b ^ z * (Y * b ^ (l - α)) + (r / b ^ α * b ^ l + e) := by
    have h0 : n * b ^ l = (k * b ^ z * Y + r / b ^ α * b ^ α) * b ^ (l - α) := by
      rw [← e3, hpl]; ring
    rw [h0, hpl]; ring
  have hq : r / b ^ α < k * b ^ (z - α) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) α)]
    calc r < k * b ^ z := hr
      _ = k * b ^ (z - α) * b ^ α := by rw [hz]; ring
  have hD : r / b ^ α * b ^ l + e < k * b ^ z * b ^ (l - α) := by
    have h1 : (r / b ^ α + 1) * b ^ l ≤ k * b ^ (z - α) * b ^ l := Nat.mul_le_mul_right _ hq
    have h2 : (r / b ^ α + 1) * b ^ l = r / b ^ α * b ^ l + b ^ l := by ring
    have h3 : k * b ^ (z - α) * b ^ l = k * b ^ z * b ^ (l - α) := by rw [hz, hpl]; ring
    omega
  have hYq : Yq b k z r n α = Y := hY.symm
  rw [hN, inT_split b φ S (k * b ^ z) r Y (l - α) _ hb hφ0 hm hD, hYq]
  exact and_congr_right fun _ => (mem_Utar_iff_of_mem_Hgen b φ S
    ((Hgen b φ).add_mem (Phi_mem_Hgen b φ _ hb) (Phi_mem_Hgen b φ _ hb))).symm

/-- `alpha_iff` 的 `K` 平移不变版（纸面稿 (2.4)、(2.5)）：同 `α` 且 `Φ(Y)` 同 `K` 类的两个前缀，
对长度 `l ≥ α` 的后缀接受性相同。 -/
lemma alpha_congr (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n n' α l e : ℕ) (hb : 2 ≤ b)
    (hφ0 : φ 0 = 0) (hk : 0 < k) (hr : r < k * b ^ z) (hαz : α ≤ z) (hαl : α ≤ l)
    (he : e < b ^ l) (hP : P b φ S k z r n α) (hP' : P b φ S k z r n' α)
    (hY : Phi b φ (Yq b k z r n α) - Phi b φ (Yq b k z r n' α) ∈ Kstab b φ S) :
    inTG b φ S (k * b ^ z) r (n * b ^ l + e) ↔ inTG b φ S (k * b ^ z) r (n' * b ^ l + e) := by
  rw [alpha_iff b φ S k z r n α l e hb hφ0 hk hr hαz hαl he hP,
    alpha_iff b φ S k z r n' α l e hb hφ0 hk hr hαz hαl he hP']
  exact and_congr_right fun _ => mem_U_congr b φ S hY

/-- `P n β` 把 `n` 钉在模 `k * b^(z - β)` 的 `r / b^β` 上（只用同余部分）。 -/
lemma modP (b : ℕ) (φ : ℕ → G) (S : Set G) (k z r n β : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hβ : β ≤ z) (hP : P b φ S k z r n β) :
    n % (k * b ^ (z - β)) = r / b ^ β := by
  have hz : b ^ z = b ^ (z - β) * b ^ β := by rw [← pow_add, Nat.sub_add_cancel hβ]
  have hB : 0 < b ^ β := pow_pos (by omega) β
  have hKpos : 0 < k * b ^ (z - β) := Nat.mul_pos hk (pow_pos (by omega) _)
  have hm : k * b ^ z = k * b ^ (z - β) * b ^ β := by rw [hz]; ring
  have hq : n % (k * b ^ (z - β)) < k * b ^ (z - β) := Nat.mod_lt _ hKpos
  have hrb : r % b ^ β < b ^ β := Nat.mod_lt _ hB
  have hD : n % (k * b ^ (z - β)) * b ^ β + r % b ^ β < k * b ^ (z - β) * b ^ β := by
    have h1 : (n % (k * b ^ (z - β)) + 1) * b ^ β ≤ k * b ^ (z - β) * b ^ β :=
      Nat.mul_le_mul_right _ hq
    have h2 : (n % (k * b ^ (z - β)) + 1) * b ^ β = n % (k * b ^ (z - β)) * b ^ β + b ^ β := by
      ring
    omega
  have hsplit : n * b ^ β + r % b ^ β = k * b ^ (z - β) * b ^ β * (n / (k * b ^ (z - β))) +
      (n % (k * b ^ (z - β)) * b ^ β + r % b ^ β) := by
    have h0 : n = k * b ^ (z - β) * (n / (k * b ^ (z - β))) + n % (k * b ^ (z - β)) :=
      (Nat.div_add_mod n _).symm
    conv_lhs => rw [h0]
    ring
  have h1 := hP.1
  rw [hm, hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hD] at h1
  have e2 : b ^ β * (r / b ^ β) + r % b ^ β = r := Nat.div_add_mod r (b ^ β)
  have h3 : n % (k * b ^ (z - β)) * b ^ β = r / b ^ β * b ^ β := by linarith
  exact Nat.eq_of_mul_eq_mul_right hB h3

end GroupSC
