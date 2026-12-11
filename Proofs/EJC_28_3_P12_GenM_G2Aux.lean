import Proofs.EJC_28_3_P12_GenM_BpBridge
import Proofs.EJC_28_3_P12_Long_M6b
import Proofs.EJC_28_3_P12_Long_M7a

/-!
# r30 GenM G2 辅助件（底块 §3）：成员公式、命中区间、对齐块打包

供 `EJC_28_3_P12_GenM_Base1` 与 `_Base2` 共用：主类/ transient 成员公式
（`mem_main_iff` / `mem_transient_iff`，源自 proof.md §3 开头展开）、
命中区间 `[X0, X0+Len0)`（可达性引理的区间形）、区间内的对齐块
`hit_block_usable`（块内 `chi` 命中任意剩余、块内位数恒定）、档位位数
（`len_eq_tier`，proof.md §3.2 长层）、余数不可达（`mod_ne_of_res_ne`，
`b^ℓ` 在 `ZMod k` 中可逆）。
-/

namespace EJC28P12

/-- 对齐块内数的位数：`A ≥ 1`、`u < b^s` 时 `len(A * b^s + u) = len(A) + s`。 -/
lemma len_block_eq (b A u s : ℕ) (hb : 2 ≤ b) (hA : 1 ≤ A) (hu : u < b ^ s) :
    (Nat.digits b (A * b ^ s + u)).length = (Nat.digits b A).length + s := by
  have hlenv : (Nat.digits b u).length ≤ s :=
    (Nat.digits_length_le_iff (by omega) u).mpr hu
  have hd := Nat.digits_append_zeroes_append_digits (b := b)
    (k := s - (Nat.digits b u).length) (m := A) (n := u) (by omega) hA
  rw [show (Nat.digits b u).length + (s - (Nat.digits b u).length) = s by omega] at hd
  rw [show A * b ^ s + u = u + b ^ s * A by ring, ← hd, List.length_append,
    List.length_append, List.length_replicate]
  omega

/-- 位数夹逼：`b^(n-1) ≤ u < b^n`（`n ≥ 1`）时 `len(u) = n`。 -/
lemma len_eq_of_bounds (b u n : ℕ) (hb : 2 ≤ b) (hn : 0 < n)
    (h1 : b ^ (n - 1) ≤ u) (h2 : u < b ^ n) :
    (Nat.digits b u).length = n := by
  apply le_antisymm
  · exact (Nat.digits_length_le_iff (by omega) u).mpr h2
  · have h : n - 1 < (Nat.digits b u).length := by
      rw [Nat.lt_digits_length_iff (by omega)]
      exact h1
    omega

/-- 档位长层位数（proof.md §3.2）：`(res+1) b^t0 ≤ k ≤ res b^(t0+1)`、`ℓ > t0`、
命中 `res b^ℓ ≤ k u + a0 < (res+1) b^ℓ` 时 `len(u) = ℓ - t0`。 -/
lemma len_eq_tier (b k a0 res t0 ℓ u : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (ha0 : a0 < k)
    (ht1 : (res + 1) * b ^ t0 ≤ k) (ht2 : k ≤ res * b ^ (t0 + 1)) (hℓ : t0 < ℓ)
    (hlo : res * b ^ ℓ ≤ k * u + a0) (hhi : k * u + a0 < (res + 1) * b ^ ℓ) :
    (Nat.digits b u).length = ℓ - t0 := by
  have hpow : b ^ ℓ = b ^ t0 * b ^ (ℓ - t0) := by
    rw [← pow_add, Nat.add_sub_cancel' hℓ.le]
  have hup : (res + 1) * b ^ ℓ ≤ k * b ^ (ℓ - t0) := by
    calc (res + 1) * b ^ ℓ = ((res + 1) * b ^ t0) * b ^ (ℓ - t0) := by rw [hpow]; ring
      _ ≤ k * b ^ (ℓ - t0) := Nat.mul_le_mul_right _ ht1
  have hpow2 : b ^ ℓ = b ^ (t0 + 1) * b ^ (ℓ - t0 - 1) := by
    rw [← pow_add, show t0 + 1 + (ℓ - t0 - 1) = ℓ by omega]
  have hlo2 : k * b ^ (ℓ - t0 - 1) ≤ res * b ^ ℓ := by
    calc k * b ^ (ℓ - t0 - 1) ≤ (res * b ^ (t0 + 1)) * b ^ (ℓ - t0 - 1) :=
          Nat.mul_le_mul_right _ ht2
      _ = res * b ^ ℓ := by rw [hpow2]; ring
  apply len_eq_of_bounds b u (ℓ - t0) hb (by omega)
  · -- (ℓ - t0) - 1 = ℓ - t0 - 1，下界由命中下界与档下界得到
    by_contra hlt
    push_neg at hlt
    have hkle : k * u + k ≤ k * b ^ (ℓ - t0 - 1) := by
      have h := Nat.mul_le_mul_left k (show u + 1 ≤ b ^ (ℓ - t0 - 1) by omega)
      rwa [mul_add, mul_one] at h
    omega
  · by_contra hge
    push_neg at hge
    have hkle : k * b ^ (ℓ - t0) ≤ k * u := Nat.mul_le_mul_left k hge
    omega

/-- 主类成员公式（proof.md §3 开头）：代表 `N = y * k + res`（`y ≥ 1`）读后缀
`(ℓ, e)` 后的成员性。`y` 的 `chi` 与局部商 `u` 的位数差分开写。 -/
lemma mem_main_iff (b M R k a0 res y ℓ e : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hy : 0 < y) (he : e < b ^ ℓ) :
    inT b 0 M R k a0 ((y * k + res) * b ^ ℓ + e) ↔
      ((res * b ^ ℓ + e) % k = a0 ∧
        (chi b 0 M y + chi b 0 M ((res * b ^ ℓ + e) / k) +
          (ℓ - (Nat.digits b ((res * b ^ ℓ + e) / k)).length)) % M = R) := by
  have hNmod : (y * k + res) % k = res := by
    rw [show y * k + res = k * y + res by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hres]
  have hNdiv : (y * k + res) / k = y := by
    rw [show y * k + res = k * y + res by ring, Nat.mul_add_div hk,
      Nat.div_eq_of_lt hres, add_zero]
  have hu : (res * b ^ ℓ + e) / k < b ^ ℓ := by
    rw [Nat.div_lt_iff_lt_mul hk]
    calc res * b ^ ℓ + e < res * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
      _ = (res + 1) * b ^ ℓ := by ring
      _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ ℓ * k := by ring
  have hsplit := split_mod_div (y * k + res) k (b ^ ℓ) e hk
  unfold inT
  rw [hsplit.1, hsplit.2, hNmod, hNdiv,
    chi_block_zero b M y ((res * b ^ ℓ + e) / k) ℓ hb hy hu]

/-- transient 成员公式：代表 `N = res` 读后缀 `(ℓ, e)` 后的成员性（`inT` 定义展开）。 -/
lemma mem_transient_iff (b M R k a0 res ℓ e : ℕ) :
    inT b 0 M R k a0 (res * b ^ ℓ + e) ↔
      ((res * b ^ ℓ + e) % k = a0 ∧ chi b 0 M ((res * b ^ ℓ + e) / k) = R) := by
  unfold inT
  exact Iff.rfl

/-- 主类代表元的三元组：`piZ (b^x * k + res) = (res, false, x)`（`x < M`、`res < k`）。 -/
lemma piZ_main_rep (b M k res x : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hx : x < M) :
    piZ b M k (b ^ x * k + res) = (res, false, x) := by
  have hmod : (b ^ x * k + res) % k = res := by
    rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hres]
  have hdiv : (b ^ x * k + res) / k = b ^ x := by
    rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_div hk,
      Nat.div_eq_of_lt hres, add_zero]
  have hge : ¬ b ^ x * k + res < k := by
    have h1 : k ≤ b ^ x * k := Nat.le_mul_of_pos_left k (pow_pos (by omega) x)
    omega
  unfold piZ
  rw [hmod, hdiv, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx,
    show decide (b ^ x * k + res < k) = false from by simp [hge]]

/-- 命中区间包含（可达性引理的区间形）：`u ∈ [X0, X0 + Len0)` 时
`res b^ℓ ≤ k u + a0 < (res+1) b^ℓ`，其中 `X0 = ⌈res b^ℓ / k⌉` 用
`(res b^ℓ + k - 1) / k` 表示、`Len0 = b^ℓ / k - 1`。 -/
lemma hit_interval_subset (k a0 res ℓ u : ℕ) (hk : 0 < k) (ha0 : a0 < k)
    (hkb : k ≤ b ^ ℓ)
    (hu1 : (res * b ^ ℓ + k - 1) / k ≤ u)
    (hu2 : u < (res * b ^ ℓ + k - 1) / k + (b ^ ℓ / k - 1)) :
    res * b ^ ℓ ≤ k * u + a0 ∧ k * u + a0 < (res + 1) * b ^ ℓ := by
  have hq1 : 1 ≤ b ^ ℓ / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkb)
  have hXlo : res * b ^ ℓ ≤ k * ((res * b ^ ℓ + k - 1) / k) := by
    have h := Nat.div_add_mod (res * b ^ ℓ + k - 1) k
    have hmod := Nat.mod_lt (res * b ^ ℓ + k - 1) hk
    omega
  have hXhi : k * ((res * b ^ ℓ + k - 1) / k) ≤ res * b ^ ℓ + k - 1 := Nat.mul_div_le _ _
  have hqhi : k * (b ^ ℓ / k) ≤ b ^ ℓ := Nat.mul_div_le _ _
  have hLeneq : k * (b ^ ℓ / k) = k * (b ^ ℓ / k - 1) + k := by
    conv_lhs => rw [← Nat.sub_add_cancel hq1]
    rw [Nat.mul_add, Nat.mul_one]
  have h1 : u + 1 ≤ (res * b ^ ℓ + k - 1) / k + (b ^ ℓ / k - 1) := by omega
  have h2 := Nat.mul_le_mul_left k h1
  have e1 : k * (u + 1) = k * u + k := by ring
  have e2 : k * ((res * b ^ ℓ + k - 1) / k + (b ^ ℓ / k - 1)) =
      k * ((res * b ^ ℓ + k - 1) / k) + k * (b ^ ℓ / k - 1) := by ring
  rw [e1, e2] at h2
  constructor
  · have h3 := Nat.mul_le_mul_left k hu1
    omega
  · have hsucc : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
    omega

/-- 区间内对齐块打包（四处命中论证共用）：区间 `[X, X+Len)`（长 `> 3 b^s`）
全部落入命中集时，存在对齐块基 `A ≥ 1`，使得每个剩余 `ρ < M` 都由块内
`u = A b^s + (b^i - 1)` 实现：`chi u = ρ`、`len u = len(A) + s` 恒定，
且 `u` 给出合法后缀 `e = k u + a0 - res b^ℓ`。 -/
lemma hit_block_usable (b M k a0 res ℓ s X Len : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M)
    (hk : 0 < k) (ha0 : a0 < k) (hs : 1 ≤ s) (hMs : M ≤ s + 1)
    (hLen : 3 * b ^ s < Len)
    (hsub : ∀ u : ℕ, X ≤ u → u < X + Len →
      res * b ^ ℓ ≤ k * u + a0 ∧ k * u + a0 < (res + 1) * b ^ ℓ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ ρ : ℕ, ρ < M → ∃ e u : ℕ, e < b ^ ℓ ∧
      (res * b ^ ℓ + e) % k = a0 ∧ (res * b ^ ℓ + e) / k = u ∧
      chi b 0 M u = ρ ∧ (Nat.digits b u).length = (Nat.digits b A).length + s ∧
      res * b ^ ℓ ≤ k * u + a0 ∧ k * u + a0 < (res + 1) * b ^ ℓ := by
  obtain ⟨A, hA, hX, hXLen, hcnt⟩ := aligned_block_exists b s X Len hb hs hLen
  refine ⟨A, hA, fun ρ hρ => ?_⟩
  obtain ⟨kk, hkk⟩ := exists_add_mod_eq M ((Nat.digits b A).count 0) ρ hρ
  set r0 := kk % M with hr0def
  have hr0_lt : r0 < M := Nat.mod_lt kk (by omega)
  have hr0_le : r0 ≤ s := by omega
  set i := s - r0 with hidef
  have hi_le : i ≤ s := Nat.sub_le s r0
  have hu_len : (Nat.digits b (A * b ^ s + (b ^ i - 1))).length =
      (Nat.digits b A).length + s := by
    apply len_block_eq b A (b ^ i - 1) s hb hA
    have hpow_le : b ^ i ≤ b ^ s := Nat.pow_le_pow_right (by omega) hi_le
    have hpow_pos : 1 ≤ b ^ s := Nat.one_le_pow s b (by omega)
    omega
  have hu_chi : chi b 0 M (A * b ^ s + (b ^ i - 1)) = ρ := by
    rw [chi_def, hcnt i hi_le]
    have hsub : (Nat.digits b A).count 0 + s - i = (Nat.digits b A).count 0 + r0 := by omega
    rw [hsub]
    dsimp only [r0]
    rw [Nat.add_mod_mod]
    exact hkk
  have hu_lo : X ≤ A * b ^ s + (b ^ i - 1) := le_trans hX (Nat.le_add_right _ _)
  have hu_hi : A * b ^ s + (b ^ i - 1) < X + Len := by
    have hpow_le : b ^ i ≤ b ^ s := Nat.pow_le_pow_right (by omega) hi_le
    have hpow_pos : 1 ≤ b ^ s := Nat.one_le_pow s b (by omega)
    have hlt : A * b ^ s + (b ^ i - 1) < (A + 1) * b ^ s := by
      have e1 : (A + 1) * b ^ s = A * b ^ s + b ^ s := by ring
      rw [e1]
      omega
    exact lt_of_lt_of_le hlt hXLen
  obtain ⟨hlo, hhi⟩ := hsub (A * b ^ s + (b ^ i - 1)) hu_lo hu_hi
  have hsucc : (res + 1) * b ^ ℓ = res * b ^ ℓ + b ^ ℓ := by ring
  refine ⟨k * (A * b ^ s + (b ^ i - 1)) + a0 - res * b ^ ℓ, A * b ^ s + (b ^ i - 1),
    by omega, ?_, ?_, hu_chi, hu_len, hlo, hhi⟩
  · have heq : res * b ^ ℓ + (k * (A * b ^ s + (b ^ i - 1)) + a0 - res * b ^ ℓ) =
        k * (A * b ^ s + (b ^ i - 1)) + a0 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]
  · have heq : res * b ^ ℓ + (k * (A * b ^ s + (b ^ i - 1)) + a0 - res * b ^ ℓ) =
        k * (A * b ^ s + (b ^ i - 1)) + a0 := by omega
    rw [heq, Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]

/-- `(x + R + t) % M = R`（`R < M`）推出 `(x + t) % M = 0`。 -/
lemma mod_eq_zero_of_add_eq {M x t R : ℕ} (hR : R < M) (h : (x + R + t) % M = R) :
    (x + t) % M = 0 := by
  have hM : 0 < M := by omega
  have h1 : (((x + t) % M) + R) % M = (0 + R) % M := by
    rw [show ((x + t) % M) + R = R + (x + t) % M by ring, Nat.add_mod_mod,
      show R + (x + t) = x + R + t by ring, h, Nat.zero_add, Nat.mod_eq_of_lt hR]
  exact eq_of_add_mod_eq (Nat.mod_lt _ hM) hM h1

/-- `S % M = R`、`1 ≤ S` 时 `(S - 1) % M ≠ R`（`2 ≤ M`、`R < M`）。 -/
lemma mod_pred_ne {M S R : ℕ} (hM : 2 ≤ M) (hR : R < M) (hS : S % M = R) (hS1 : 1 ≤ S) :
    (S - 1) % M ≠ R := by
  intro hcontra
  have hmodeq : S ≡ R + 1 [MOD M] := by
    have h1 : (S - 1) ≡ R [MOD M] := hcontra.trans (Nat.mod_eq_of_lt hR).symm
    have h2 := h1.add_right 1
    rwa [Nat.sub_add_cancel hS1] at h2
  have heq : S % M = (R + 1) % M := hmodeq
  rw [hS] at heq
  rcases Nat.lt_or_ge (R + 1) M with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hRM : R + 1 = M := by omega
    rw [hRM, Nat.mod_self] at heq
    omega

/-- ℤ 取模为零关于取负不变：`x % M = 0 ↔ (-x) % M = 0`。 -/
lemma int_emod_eq_zero_neg {M x : ℤ} : x % M = 0 ↔ (-x) % M = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, dvd_neg]

/-- 异余数命中不可达（`Coprime k b`，proof.md §3.1/命题 3.6）：`res ≠ res'`
时从 `res` 侧命中的后缀在 `res'` 侧余数不合。 -/
lemma mod_ne_of_res_ne (b k res res' ℓ e a0 : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hkb : Nat.Coprime k b) (hres : res < k) (hres' : res' < k)
    (hne : res ≠ res') (ha0 : a0 < k) (hhit : (res * b ^ ℓ + e) % k = a0) :
    (res' * b ^ ℓ + e) % k ≠ a0 := by
  intro hhit'
  rcases (by omega : k = 1 ∨ 1 < k) with hk1 | hk2
  · exact hne (by omega)
  · haveI : Fact (1 < k) := ⟨hk2⟩
    have h1 : ((res * b ^ ℓ + e : ℕ) : ZMod k) = (a0 : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hhit.trans (Nat.mod_eq_of_lt ha0).symm
    have h2 : ((res' * b ^ ℓ + e : ℕ) : ZMod k) = (a0 : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hhit'.trans (Nat.mod_eq_of_lt ha0).symm
    push_cast at h1 h2
    have heq : (res : ZMod k) * (b : ZMod k) ^ ℓ =
        (res' : ZMod k) * (b : ZMod k) ^ ℓ :=
      add_right_cancel (h1.trans h2.symm)
    set u := ZMod.unitOfCoprime b hkb.symm with hudef
    have huval : (u : ZMod k) = (b : ZMod k) := ZMod.coe_unitOfCoprime b hkb.symm
    have hpow_eq : (b : ZMod k) ^ ℓ = ((u ^ ℓ : (ZMod k)ˣ) : ZMod k) := by
      rw [← huval, Units.val_pow_eq_pow_val]
    rw [hpow_eq] at heq
    have hreseq : (res : ZMod k) = (res' : ZMod k) := by
      have hinv := congrArg (fun z : ZMod k => z * (((u ^ ℓ)⁻¹ : (ZMod k)ˣ) : ZMod k)) heq
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
        mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hinv
      exact hinv
    have hmodeq : res ≡ res' [MOD k] := (ZMod.natCast_eq_natCast_iff res res' k).mp hreseq
    exact hne (Nat.ModEq.eq_of_lt_of_lt hmodeq hres hres')

end EJC28P12
