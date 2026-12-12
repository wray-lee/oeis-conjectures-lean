import Proofs.EJC_28_3_P12_NcA_BpBridge
import Proofs.EJC_28_3_P12_GenM_G2Aux
import Proofs.EJC_28_3_P12_GenM_G2Aux2
import Proofs.EJC_28_3_P12_GenM_Base1
import Proofs.EJC_28_3_P12_Long_M6a
import Proofs.EJC_28_3_P12_Long_M2
import Proofs.EJC_28_3_P12_Long_M7a

/-!
# r31 NcA：底块 §3.1（可达性与主类 `padz` 窗口计数）

固定底块模数 `m = k`，`0 ≤ a0 < k`，`T = L b 0 M R k a0`。主类指
`(res, false, x)`，transient 指 `(res, true, 0)`（代表 `N = res`）。
纸面：proof.md §3.1（L240–417）。

- `nc_piZ_reachable` / `nc_piZ_cases`：可达性（GenM Base1 同款，互素无关，
  纸面 L256–257），直接转发 GenM 已证件（签名逐字相同，仅名换前缀）。
- `nc_window` / `nc_accept`：命题 3.1 的窗口标签
  `W_β(α,x) = (x + padz(α u1 + g))_{g ∈ I_β}` 与接受位，
  纸面 L266–270。窗口向量以 `Finset` 上的函数表示。
- `nc_window_eq_iff_qT_eq_main`：命题 3.1（主类两三元组同类当且仅当
  `β` 同、窗口同、接受位同）。难度 L，占位。
- `nc_beta_separate`：不同 `β` 的分离（主类/transient 四组合），
  纸面 L346–361。难度 L，占位。
- `nc_main_count`：命题 3.2 主类计数 `M(K0+1) + E_β`，
  其中 `E_β = [β0 ≠ β*] + [β0 = β* ∧ α0 ≥ 1 ∧ B ≥ 3]`（L382–417）。难度 L，占位。

分工：`nc_piZ_reachable`/`nc_piZ_cases` 可真证转发；其余三条是本组主料，
与 Base2 并行填写（只通过 `nc_main_count` 的计数与 Base2 汇合）。
-/

namespace EJC28P12

/-- §3.1 可达性。纸面：proof.md §3.1「可达性」（L256–257）。
直接转发 GenM `bp_piZ_reachable`（互素无关，`y = b^x`）。 -/
lemma nc_piZ_reachable (b M k res x : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hx : x < M) :
    (∃ y : ℕ, 0 < y ∧ chi b 0 M y = x ∧ piZ b M k (y * k + res) = (res, false, x)) ∧
      piZ b M k res = (res, true, 0) :=
  bp_piZ_reachable b M k res x hb hk hres hx

/-- §3.1 三元组分类：任一 `piZ` 非主即 transient `(res, true, 0)`。
直接转发 GenM `bp_piZ_cases`。纸面：§3.1（L243）。 -/
lemma nc_piZ_cases (b M k N : ℕ) (hk : 0 < k) (hM : 0 < M) :
    (∃ res x, res < k ∧ x < M ∧ piZ b M k N = (res, false, x)) ∨
      (∃ res, res < k ∧ piZ b M k N = (res, true, 0)) :=
  bp_piZ_cases b M k N hk hM

/-- 命题 3.1 窗口向量（L266–270）：`W_β(α,x) g = x + padz_b(α*u1 + g)`（ℤ 取模类用 ℕ 余数表示：
返回值 `ℕ` 为 `(x + padz) % M` 的 ℤ 提升口径不在此写，本条先以 ℤ 函数记录，
比较恒等式在 `nc_window_eq_iff_qT_eq_main` 内以 ℤ 模 `M` 表述）。
`k` 入参供 `layerI b k β` 与 `gBeta`。 -/
def ncWindow (b M k β α x : ℕ) (u1 : ℕ) : ℕ → ℤ :=
  fun g => (x : ℤ) + padz b (α * u1 + g)

/-- 命题 3.1 接受位（L269）：`[res = a0 ∧ x = R]`。 -/
def ncAccept (a0 R res x : ℕ) : Prop := res = a0 ∧ x = R

/-- 命题 3.1（主类分类，`padz` 窗口，L266–363）：
两个主三元组 `(res,x)`、`(res',x')` 同类（`qT` 相同）
当且仅当 `β = β'`、`W_β(α,x) = W_{β'}(α',x')`（在 `I_β` 上逐点 ℤ 模 `M` 相等：
`∀ g ∈ I_β, (W g : ℤ) % M = (W' g : ℤ) % M`）、接受位同。
写 `res = α K0 + β`，`K0 = k / B`、`u1 = b / B`、`B = bPart b k`。
难度 L。路线：(1) `ℓ = 1` 后缀读出（`nc_floor_step`）；(2) 长后缀 `padz_ℓ` 拼接
（`nc_padz_block`／`nc_padz_shift`）；(3) 一步转移归纳决定全部左商；
反向用分离段加对齐块覆盖（`nc_reachability` + `nc_aligned_block_exists`）。 -/
-- (Proposition 3.1 proof is after `nc_beta_separate` below; see `nc_window_eq_iff_qT_eq_main`.)

-- 分离段同余核心（`nc_beta_separate` 用）：两侧余数同命中 a0 时 β 层同余，
-- 由 gcd(K0,b)=1 消去 b^ℓ（Nat.ModEq.cancel_right_of_coprime）。
lemma nc_beta_cong_aux (b k res res' ℓ e a0 : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k)
    (hβne : res % (k / bPart b k) ≠ res' % (k / bPart b k))
    (h1 : (res * b ^ ℓ + e) % k = a0) (h2 : (res' * b ^ ℓ + e) % k = a0) :
    False := by
  obtain ⟨hBdvd, hcopK0, -⟩ := bPart_spec b k hb hk
  obtain ⟨hB2, hBlt, -, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  have hK0pos : 0 < K0 := by omega
  have hBpos : 0 < B := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hmeq : res * b ^ ℓ + e ≡ res' * b ^ ℓ + e [MOD k] := by
    show (res * b ^ ℓ + e) % k = (res' * b ^ ℓ + e) % k
    rw [h1, h2]
  have hmul_eq : res * b ^ ℓ ≡ res' * b ^ ℓ [MOD k] :=
    Nat.ModEq.add_right_cancel' e hmeq
  -- mod K0: reduce both sides mod K0 using k % K0 = 0? K0 ∣ k
  have hK0dvd : K0 ∣ k := ⟨B, by rw [hk_eq]; ring⟩
  have hmodK0 : res * b ^ ℓ ≡ res' * b ^ ℓ [MOD K0] := hmul_eq.of_dvd hK0dvd
  -- cancel b^ℓ mod K0 with gcd(K0,b)=1
  have hcop : Nat.Coprime K0 b := hcopK0
  have hmul_eq' : res ≡ res' [MOD K0] :=
    Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow_right ℓ hcop) hmodK0
  -- mod_eq_of_lt chain
  have hlt1 : res % K0 < K0 := Nat.mod_lt res hK0pos
  have hlt2 : res' % K0 < K0 := Nat.mod_lt res' hK0pos
  have heqmod : res % K0 = res' % K0 := hmul_eq'
  exact hβne heqmod


/-- Empty-suffix readout: `inT` at the rep itself is the accept bit. -/
lemma nc_empty_aux (b M R k a0 res x : ℕ) (hb : 2 ≤ b) (hk : 0 < k) (hres : res < k) (hx : x < M) :
    inT b 0 M R k a0 (b ^ x * k + res) ↔ (res = a0 ∧ x = R) := by
  have hb0 : 0 < b := by omega
  have hmod : (b ^ x * k + res) % k = res := by
    rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hres]
  have hdiv : (b ^ x * k + res) / k = b ^ x := by
    rw [show b ^ x * k + res = k * b ^ x + res by ring, Nat.mul_add_div hk,
      Nat.div_eq_of_lt hres, add_zero]
  unfold inT
  rw [hmod, hdiv, chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]

lemma nc_int_mod_aux (M : ℕ) (x y : ℕ) (h : x % M = y % M) :
    (x : ℤ) ≡ (y : ℤ) [ZMOD (M : ℤ)] := by
  show (x : ℤ) % (M : ℤ) = (y : ℤ) % (M : ℤ)
  rw [← Int.natCast_mod, ← Int.natCast_mod, h]

lemma nc_floor_pow_aux (b k B K0 u1 α β ℓ e : ℕ)
    (hBpos : 0 < B) (hK0 : k = B * K0) (hb1 : b = B * u1)
    (hα : α < B) (hβK0 : β < K0) (hℓ : 1 ≤ ℓ) (he : e < b ^ ℓ) :
    (α * K0 + β) * b ^ ℓ + e =
      k * (α * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k := by
  have hstep : (α * K0 + β) * b ^ ℓ + e = α * u1 * b ^ (ℓ - 1) * k + (β * b ^ ℓ + e) := by
    have e1 : α * K0 * b ^ ℓ = α * u1 * b ^ (ℓ - 1) * k := by
      have hpow : b ^ (ℓ - 1) * b = b ^ ℓ := by
        calc b ^ (ℓ - 1) * b = b ^ ((ℓ - 1) + 1) := by rw [pow_succ]
          _ = b ^ ℓ := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      calc α * K0 * b ^ ℓ = α * K0 * (b ^ (ℓ - 1) * b) := by rw [hpow]
        _ = α * u1 * b ^ (ℓ - 1) * k := by rw [hb1, hK0]; ring
    calc (α * K0 + β) * b ^ ℓ + e = α * K0 * b ^ ℓ + (β * b ^ ℓ + e) := by ring
      _ = α * u1 * b ^ (ℓ - 1) * k + (β * b ^ ℓ + e) := by rw [e1]
  have hdivmod : β * b ^ ℓ + e = k * ((β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k :=
    (Nat.div_add_mod (β * b ^ ℓ + e) k).symm
  have hmid : α * u1 * b ^ (ℓ - 1) * k + (β * b ^ ℓ + e) =
      α * u1 * b ^ (ℓ - 1) * k + (k * ((β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k) := by
    linear_combination hdivmod
  calc (α * K0 + β) * b ^ ℓ + e = α * u1 * b ^ (ℓ - 1) * k + (β * b ^ ℓ + e) := hstep
    _ = α * u1 * b ^ (ℓ - 1) * k + (k * ((β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k) := hmid
    _ = k * (α * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k := by ring

lemma nc_padz_ell_diff_aux (b q q' w ℓ : ℕ) (hb : 2 ≤ b) (hℓ : 1 ≤ ℓ) (hw : w < b ^ (ℓ - 1)) :
    (((Nat.digits b (q * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b (q * b ^ (ℓ - 1) + w)).length : ℤ)) -
      (((Nat.digits b (q' * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b (q' * b ^ (ℓ - 1) + w)).length : ℤ)) =
      padz b q - padz b q' := by
  have hD0 : ∀ v : ℕ, v < b ^ (ℓ - 1) →
      (((Nat.digits b v).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b v).length : ℤ)) =
        padz b v + (ℓ : ℤ) - 1 := by
    intro v hv
    unfold padz
    ring
  have hgen : ∀ q0 : ℕ, (((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).length : ℤ)) =
      padz b q0 + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
        ((Nat.digits b w).length : ℤ)) := by
    intro q0
    by_cases hq0 : q0 = 0
    · subst hq0
      simp only [Nat.zero_mul, Nat.zero_add]
      have hpadz0 : padz b 0 = 1 := nc_padz_zero b hb
      have hDw := hD0 w hw
      rw [hpadz0]
      linarith [hDw]
    · have hq0pos : 1 ≤ q0 := by omega
      have h := nc_padz_block_aux b q0 w (ℓ - 1) hb hq0pos hw
      have e1 : (((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
            ((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).length : ℤ)) =
          padz b (q0 * b ^ (ℓ - 1) + w) + (ℓ : ℤ) - 1 := by
        unfold padz
        ring
      rw [e1, h]
      unfold padz
      ring
  have hq := hgen q
  have hq' := hgen q'
  rw [hq, hq']
  ring

lemma nc_chi_of_padz_aux (b M ℓ yy v : ℕ) (hb : 2 ≤ b) (hlen : (Nat.digits b v).length ≤ ℓ) :
    (yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M =
      (((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ)).toNat := by
  have hcast : (((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M : ℕ) : ℤ) =
      ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ) := by
    rw [Int.natCast_mod]
    push_cast [Nat.cast_sub hlen]
    ring_nf
  have hMpos : (0 : ℤ) < (M : ℤ) ∨ M = 0 := by
    by_cases hM : M = 0
    · exact Or.inr hM
    · left
      exact_mod_cast Nat.pos_of_ne_zero hM
  have hnonneg : (0 : ℤ) ≤ ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ) := by
    rcases hMpos with hpos | hzero
    · exact Int.emod_nonneg _ (ne_of_gt hpos)
    · subst hzero
      simp only [Nat.cast_zero, Int.emod_zero]
      have h1 : (0 : ℤ) ≤ (yy : ℤ) := by exact_mod_cast Nat.zero_le _
      have h2 : (0 : ℤ) ≤ (chi b 0 0 v : ℤ) := by exact_mod_cast Nat.zero_le _
      have h3 : (0 : ℤ) ≤ ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ)) := by
        have h4 : ((Nat.digits b v).length : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hlen
        omega
      omega
  have hcast2 : (((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M : ℕ) : ℤ) =
      (((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ)) := hcast
  exact_mod_cast hcast2

lemma nc_chi_eq_iff_aux (b M R ℓ yy v : ℕ) (hb : 2 ≤ b) (hR : R < M)
    (hlen : (Nat.digits b v).length ≤ ℓ) :
    ((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M = R) ↔
      ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
  constructor
  · intro hacc
    have hZ : (((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc
    rw [Int.natCast_mod] at hZ
    push_cast [Nat.cast_sub hlen] at hZ
    have hmodR : (R : ℤ) % (M : ℤ) = (R : ℤ) := by
      rw [← Int.natCast_mod, Nat.mod_eq_of_lt hR]
    have htmp : ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ) =
        (R : ℤ) % (M : ℤ) := by
      rw [hmodR]
      have hcast : (((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length) : ℕ) : ℤ)) =
          (yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ)) := by
        push_cast [Nat.cast_sub hlen]
        ring
      have hZ2 : ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ) = (R : ℤ) := by
        have htmp2 : ((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length) : ℕ) : ℤ) % (M : ℤ) = (R : ℤ) := by
          rw [← hcast] at hZ
          exact hZ
        rwa [hcast] at htmp2
      exact hZ2
    exact htmp
  · intro hmodEq
    have htmp : ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) % (M : ℤ) =
        ((R : ℤ) % (M : ℤ)) := hmodEq
    have hmodR : (R : ℤ) % (M : ℤ) = (R : ℤ) := by
      rw [← Int.natCast_mod, Nat.mod_eq_of_lt hR]
    rw [hmodR] at htmp
    have hcast : ((yy : ℤ) + (chi b 0 M v : ℤ) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ))) =
        ((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hlen]
      ring
    rw [hcast] at htmp
    have hZ : (((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      rw [Int.natCast_mod]
      exact htmp
    exact_mod_cast hZ

lemma nc_chi_mod_count_aux (b M v : ℕ) :
    (chi b 0 M v : ℤ) ≡ ((Nat.digits b v).count 0 : ℤ) [ZMOD (M : ℤ)] := by
  have h1 : (chi b 0 M v : ℤ) = (((Nat.digits b v).count 0 : ℤ)) % (M : ℤ) := by
    rw [chi_def, Int.natCast_mod]
  rw [h1]
  exact Int.mod_modEq _ _

lemma nc_sum_mod_iff_aux (b M R ℓ yy v : ℕ) (hb : 2 ≤ b) (hR : R < M)
    (hlen : (Nat.digits b v).length ≤ ℓ) :
    ((yy + chi b 0 M v + (ℓ - (Nat.digits b v).length)) % M = R) ↔
      ((yy : ℤ) + (((Nat.digits b v).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b v).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)]) := by
  rw [nc_chi_eq_iff_aux b M R ℓ yy v hb hR hlen]
  have hsum := Int.ModEq.add (Int.ModEq.refl (yy : ℤ)) (nc_chi_mod_count_aux b M v)
  have hsum2 := Int.ModEq.add hsum (Int.ModEq.refl ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ)))
  have e1 : (yy : ℤ) + (((Nat.digits b v).count 0 : ℤ) + (ℓ : ℤ) -
      ((Nat.digits b v).length : ℤ)) =
      ((yy : ℤ) + ((Nat.digits b v).count 0 : ℤ)) + ((ℓ : ℤ) - ((Nat.digits b v).length : ℤ)) := by ring
  rw [e1]
  constructor
  · intro h
    exact hsum2.symm.trans h
  · intro h
    exact hsum2.trans h

lemma nc_mem_of_window_aux (b M R k a0 res res' y y' α α' β ℓ e : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k)
    (hy : 0 < y) (hy' : 0 < y') (hℓ : 1 ≤ ℓ) (he : e < b ^ ℓ)
    (hres_eq : res = α * (k / bPart b k) + β)
    (hres'_eq : res' = α' * (k / bPart b k) + β)
    (hβ : β < k / bPart b k) (hα : α < bPart b k) (hα' : α' < bPart b k)
    (hwin : ∀ g ∈ layerI b k β,
      ((chi b 0 M y : ℤ) + padz b (α * (b / bPart b k) + g)) % (M : ℤ) =
        ((chi b 0 M y' : ℤ) + padz b (α' * (b / bPart b k) + g)) % (M : ℤ)) :
    (inT b 0 M R k a0 ((y * k + res) * b ^ ℓ + e) ↔
      inT b 0 M R k a0 ((y' * k + res') * b ^ ℓ + e)) := by
  have hb0 : 0 < b := by omega
  have hMpos : 0 < M := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  set u := (res * b ^ ℓ + e) / k with hudef
  set u' := (res' * b ^ ℓ + e) / k with hu'def
  set wβ := (β * b ^ ℓ + e) / k with hwβdef
  have hfloor : res * b ^ ℓ + e = k * (α * u1 * b ^ (ℓ - 1) + wβ) + (β * b ^ ℓ + e) % k := by
    rw [hres_eq]
    exact nc_floor_pow_aux b k B K0 u1 α β ℓ e hBpos hk_eq hb_eq hα hβ hℓ he
  have hfloor' : res' * b ^ ℓ + e = k * (α' * u1 * b ^ (ℓ - 1) + wβ) + (β * b ^ ℓ + e) % k := by
    rw [hres'_eq]
    exact nc_floor_pow_aux b k B K0 u1 α' β ℓ e hBpos hk_eq hb_eq hα' hβ hℓ he
  have hmodlt : (β * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
  have hu_eq : u = α * u1 * b ^ (ℓ - 1) + wβ := by
    rw [hudef, hfloor, Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hu'_eq : u' = α' * u1 * b ^ (ℓ - 1) + wβ := by
    rw [hu'def, hfloor', Nat.mul_add_div hk, Nat.div_eq_of_lt hmodlt, add_zero]
  have hmod_eq : (res * b ^ ℓ + e) % k = (β * b ^ ℓ + e) % k := by
    rw [hfloor, Nat.mul_add_mod, Nat.mod_eq_of_lt hmodlt]
  have hmod'_eq : (res' * b ^ ℓ + e) % k = (β * b ^ ℓ + e) % k := by
    rw [hfloor', Nat.mul_add_mod, Nat.mod_eq_of_lt hmodlt]
  set P := b ^ (ℓ - 1) with hPdef
  have hPpos : 0 < P := pow_pos hb0 _
  set g := wβ / P with hgdef
  set w := wβ % P with hwdef
  have hwβ_decomp : wβ = g * P + w := by
    have h := Nat.div_add_mod wβ P
    rw [Nat.mul_comm] at h
    exact h.symm
  have hw_lt : w < P := Nat.mod_lt _ hPpos
  have hu_form : u = (α * u1 + g) * P + w := by rw [hu_eq, hwβ_decomp]; ring
  have hu'_form : u' = (α' * u1 + g) * P + w := by rw [hu'_eq, hwβ_decomp]; ring
  have hpow : b ^ ℓ = b * P := by
    calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      _ = P * b := by rw [pow_succ]
      _ = b * P := by ring
  have hdivmodβ : k * wβ + (β * b ^ ℓ + e) % k = β * b ^ ℓ + e := by
    have h0 : k * ((β * b ^ ℓ + e) / k) + (β * b ^ ℓ + e) % k = β * b ^ ℓ + e :=
      Nat.div_add_mod (β * b ^ ℓ + e) k
    have h1 : ((β * b ^ ℓ + e) / k) = wβ := rfl
    rwa [h1] at h0
  have hg_lo : β * b / k ≤ g := by
    have h1 : (β * b / k) * k ≤ β * b := Nat.div_mul_le_self _ _
    have h2 : ((β * b / k) * P) * k ≤ β * b ^ ℓ + e := by
      have e1 : ((β * b / k) * P) * k = ((β * b / k) * k) * P := by ring
      have e2 : β * b * P = β * b ^ ℓ := by
        have htmp : β * b * P = β * (b * P) := by ring
        rw [htmp, hpow]
      calc ((β * b / k) * P) * k = ((β * b / k) * k) * P := e1
        _ ≤ (β * b) * P := Nat.mul_le_mul_right P h1
        _ = β * b ^ ℓ := e2
        _ ≤ β * b ^ ℓ + e := Nat.le_add_right _ _
    have h3 : (β * b / k) * P ≤ wβ := (Nat.le_div_iff_mul_le hk).mpr h2
    exact (Nat.le_div_iff_mul_le hPpos).mpr h3
  have hg_hi : g ≤ (β * b + b - 1) / k := by
    have h1 : β * b + b ≤ ((β * b + b - 1) / k + 1) * k := by
      have h2 : β * b + b - 1 < ((β * b + b - 1) / k + 1) * k := by
        have h4 := Nat.div_add_mod (β * b + b - 1) k
        have h5 := Nat.mod_lt (β * b + b - 1) hk
        have e2 : ((β * b + b - 1) / k + 1) * k = k * ((β * b + b - 1) / k) + k := by ring
        omega
      have hb1 : 1 ≤ b := by omega
      omega
    have h2 : wβ < ((β * b + b - 1) / k + 1) * P := by
      have h3 : k * wβ + (β * b ^ ℓ + e) % k = β * b ^ ℓ + e := hdivmodβ
      have h4 : (β * b ^ ℓ + e) % k < k := Nat.mod_lt _ hk
      have h5 : β * b ^ ℓ + e < (β + 1) * b ^ ℓ := by
        have h6 : e < b ^ ℓ := he
        have h7 : (β + 1) * b ^ ℓ = β * b ^ ℓ + b ^ ℓ := by ring
        omega
      have h6 : β * b ^ ℓ < ((β * b + b - 1) / k + 1) * k * P := by
        have e1 : β * b * P = β * b ^ ℓ := by
          have htmp : β * b * P = β * (b * P) := by ring
          rw [htmp, hpow]
        have h7 : (β * b + b) * P ≤ ((β * b + b - 1) / k + 1) * k * P :=
          Nat.mul_le_mul_right P h1
        have h8 : (β * b + b) * P = β * b * P + b * P := by ring
        have h9 : β * b * P = β * b ^ ℓ := e1
        have h10 : 0 < b * P := Nat.mul_pos hb0 hPpos
        have h11 : (β * b + b) * P = β * b ^ ℓ + b * P := by
          rw [h8, h9]
        calc β * b ^ ℓ < β * b ^ ℓ + b * P := Nat.lt_add_of_pos_right h10
          _ = (β * b + b) * P := h11.symm
          _ ≤ ((β * b + b - 1) / k + 1) * k * P := h7
      have h7 : k * wβ < ((β * b + b - 1) / k + 1) * k * P := by
        have htmp1 : k * wβ + (β * b ^ ℓ + e) % k = β * b ^ ℓ + e := h3
        have htmp2 : (β * b ^ ℓ + e) % k < k := h4
        have htmp3 : β * b ^ ℓ + e < ((β * b + b - 1) / k + 1) * k * P := by
          have e1 : β * b ^ ℓ < ((β * b + b - 1) / k + 1) * k * P := h6
          have h2 : e < b ^ ℓ := he
          have h3 : (β + 1) * b ^ ℓ = β * b ^ ℓ + b ^ ℓ := by ring
          have h4' : ((β + 1) * b ^ ℓ) ≤ ((β * b + b - 1) / k + 1) * k * P := by
            have h5 : (β + 1) * b * P ≤ ((β * b + b - 1) / k + 1) * k * P := by
              have htmp : (β + 1) * b = β * b + b := by ring
              rw [htmp]
              exact Nat.mul_le_mul_right P h1
            have h6' : (β + 1) * b ^ ℓ = (β + 1) * b * P := by rw [hpow]; ring
            calc (β + 1) * b ^ ℓ = (β + 1) * b * P := h6'
              _ ≤ ((β * b + b - 1) / k + 1) * k * P := h5
          have htmp4 : β * b ^ ℓ + e < (β + 1) * b ^ ℓ := by
            have htmp5 : (β + 1) * b ^ ℓ = β * b ^ ℓ + b ^ ℓ := by ring
            rw [htmp5]
            exact Nat.add_lt_add_left he _
          exact lt_of_lt_of_le htmp4 h4'
        have hle' : k * wβ ≤ β * b ^ ℓ + e := by
          have hdm : k * wβ + (β * b ^ ℓ + e) % k = β * b ^ ℓ + e := h3
          omega
        have htmp4 : k * wβ < ((β * b + b - 1) / k + 1) * k * P :=
          lt_of_le_of_lt hle' htmp3
        exact htmp4
      have h8 : wβ < ((β * b + b - 1) / k + 1) * P := by
        by_contra hge
        push_neg at hge
        have h9 : ((β * b + b - 1) / k + 1) * P * k ≤ wβ * k :=
          Nat.mul_le_mul_right k hge
        have e1 : ((β * b + b - 1) / k + 1) * P * k =
            ((β * b + b - 1) / k + 1) * k * P := by ring
        have e2 : wβ * k = k * wβ := by ring
        omega
      exact h8
    have h3 : wβ / P ≤ (β * b + b - 1) / k := by
      have hle : wβ < ((β * b + b - 1) / k + 1) * P := h2
      have hlt : wβ ≤ ((β * b + b - 1) / k + 1) * P - 1 := by omega
      have htmp : ((β * b + b - 1) / k + 1) * P - 1 = P * ((β * b + b - 1) / k) + (P - 1) := by
        have hP1 : 1 ≤ P := hPpos
        have e1 : ((β * b + b - 1) / k + 1) * P = P * ((β * b + b - 1) / k) + P := by ring
        omega
      have hle2 : wβ ≤ P * ((β * b + b - 1) / k) + (P - 1) := by omega
      exact (Nat.div_le_iff_le_mul_add_pred hPpos).mpr hle2
    exact h3
  have hg_mem : g ∈ layerI b k β := Finset.mem_Icc.mpr ⟨hg_lo, hg_hi⟩
  have hwin_g : ((chi b 0 M y : ℤ) + padz b (α * u1 + g)) % (M : ℤ) =
      ((chi b 0 M y' : ℤ) + padz b (α' * u1 + g)) % (M : ℤ) := hwin g hg_mem
  have hwinZ : (chi b 0 M y : ℤ) + padz b (α * u1 + g) ≡
      (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) [ZMOD (M : ℤ)] := hwin_g
  have hdiff : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) -
        (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) =
      padz b (α * u1 + g) - padz b (α' * u1 + g) := by
    have h := nc_padz_ell_diff_aux b (α * u1 + g) (α' * u1 + g) w ℓ hb hℓ hw_lt
    rwa [← hu_form, ← hu'_form] at h
  have hu_lt : u < b ^ ℓ := by
    rw [hudef, Nat.div_lt_iff_lt_mul hk]
    calc res * b ^ ℓ + e < res * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
      _ = (res + 1) * b ^ ℓ := by ring
      _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ ℓ * k := by ring
  have hu'_lt : u' < b ^ ℓ := by
    rw [hu'def, Nat.div_lt_iff_lt_mul hk]
    calc res' * b ^ ℓ + e < res' * b ^ ℓ + b ^ ℓ := Nat.add_lt_add_left he _
      _ = (res' + 1) * b ^ ℓ := by ring
      _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ ℓ * k := by ring
  have hlen_u : (Nat.digits b u).length ≤ ℓ :=
    (Nat.digits_length_le_iff (by omega : 1 < b) u).mpr hu_lt
  have hlen_u' : (Nat.digits b u').length ≤ ℓ :=
    (Nat.digits_length_le_iff (by omega : 1 < b) u').mpr hu'_lt
  rw [mem_main_iff b M R k a0 res y ℓ e hb hk hres hy he,
    mem_main_iff b M R k a0 res' y' ℓ e hb hk hres' hy' he]
  have hmod_iff : ((res * b ^ ℓ + e) % k = a0) ↔ ((res' * b ^ ℓ + e) % k = a0) := by
    rw [hmod_eq, hmod'_eq]
  constructor
  · rintro ⟨hmod1, hacc1⟩
    refine ⟨hmod_iff.mp hmod1, ?_⟩
    have h1Z : (chi b 0 M y : ℤ) +
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) ≡
        (R : ℤ) [ZMOD (M : ℤ)] :=
      (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M y) u hb hR hlen_u).mp hacc1
    have h2Z : (chi b 0 M y' : ℤ) +
        (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) ≡
        (R : ℤ) [ZMOD (M : ℤ)] := by
      have htmp : (chi b 0 M y : ℤ) + padz b (α * u1 + g) ≡
          (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) [ZMOD (M : ℤ)] := hwinZ
      have hsum := Int.ModEq.add_right (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
        ((Nat.digits b w).length : ℤ)) htmp
      have hgen1 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
          padz b (α * u1 + g) + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
            ((Nat.digits b w).length : ℤ)) := by
        have h := nc_padz_ell_diff_aux b (α * u1 + g) (α' * u1 + g) w ℓ hb hℓ hw_lt
        have h2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) -
            (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) =
            padz b (α * u1 + g) - padz b (α' * u1 + g) := by
          rwa [← hu_form, ← hu'_form] at h
        have h := h2
        have hD0 : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
            padz b w + (ℓ : ℤ) - 1 := by unfold padz; ring
        have hgen : (((Nat.digits b ((α * u1 + g) * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b ((α * u1 + g) * b ^ (ℓ - 1) + w)).length : ℤ)) =
            padz b (α * u1 + g) + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
              ((Nat.digits b w).length : ℤ)) := by
          by_cases hq0 : (α * u1 + g) = 0
          · rw [hq0]
            simp only [Nat.zero_mul, Nat.zero_add]
            have hpadz0 : padz b 0 = 1 := nc_padz_zero b hb
            rw [hpadz0]
            have hlenle : (Nat.digits b w).length ≤ ℓ - 1 :=
              (Nat.digits_length_le_iff (by omega : 1 < b) w).mpr hw_lt
            have hcast : ((ℓ : ℤ) - 1) = ((ℓ - 1 : ℕ) : ℤ) := by
              have h2ℓ : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
                rw [Nat.cast_sub hℓ, Nat.cast_one]
              exact h2ℓ.symm
            rw [hcast]
            have hDw : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
                padz b w + (ℓ : ℤ) - 1 := hD0
            have htmp : padz b w = ((Nat.digits b w).count 0 : ℤ) + 1 - ((Nat.digits b w).length : ℤ) := rfl
            have hℓZ : (ℓ : ℤ) = ((ℓ - 1 : ℕ) : ℤ) + 1 := by
              rw [Nat.cast_sub hℓ, Nat.cast_one]
              ring
            linarith [hℓZ]
          · have hqpos : 1 ≤ α * u1 + g := Nat.one_le_iff_ne_zero.mpr hq0
            have h2 := nc_padz_block_aux b (α * u1 + g) w (ℓ - 1) hb hqpos hw_lt
            have e1 : (((Nat.digits b ((α * u1 + g) * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
                  ((Nat.digits b ((α * u1 + g) * b ^ (ℓ - 1) + w)).length : ℤ)) =
                padz b ((α * u1 + g) * b ^ (ℓ - 1) + w) + (ℓ : ℤ) - 1 := by
              unfold padz; ring
            rw [e1, h2]
            unfold padz
            ring
        rwa [← hu_form] at hgen
      have hgen2 : (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) =
          padz b (α' * u1 + g) + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
            ((Nat.digits b w).length : ℤ)) := by
        have hgen : (((Nat.digits b ((α' * u1 + g) * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
              ((Nat.digits b ((α' * u1 + g) * b ^ (ℓ - 1) + w)).length : ℤ)) =
            padz b (α' * u1 + g) + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
              ((Nat.digits b w).length : ℤ)) := by
          by_cases hq0 : (α' * u1 + g) = 0
          · rw [hq0]
            simp only [Nat.zero_mul, Nat.zero_add]
            have hpadz0 : padz b 0 = 1 := nc_padz_zero b hb
            rw [hpadz0]
            have hD0 : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
                padz b w + (ℓ : ℤ) - 1 := by unfold padz; ring
            have hcast : ((ℓ : ℤ) - 1) = ((ℓ - 1 : ℕ) : ℤ) := by
              have h2ℓ : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
                rw [Nat.cast_sub hℓ, Nat.cast_one]
              exact h2ℓ.symm
            rw [hcast]
            have hDw : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
                padz b w + (ℓ : ℤ) - 1 := hD0
            have htmp : padz b w = ((Nat.digits b w).count 0 : ℤ) + 1 - ((Nat.digits b w).length : ℤ) := rfl
            have hℓZ : (ℓ : ℤ) = ((ℓ - 1 : ℕ) : ℤ) + 1 := by
              rw [Nat.cast_sub hℓ, Nat.cast_one]
              ring
            linarith [hℓZ]
          · have hqpos : 1 ≤ α' * u1 + g := Nat.one_le_iff_ne_zero.mpr hq0
            have h2 := nc_padz_block_aux b (α' * u1 + g) w (ℓ - 1) hb hqpos hw_lt
            have e1 : (((Nat.digits b ((α' * u1 + g) * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
                  ((Nat.digits b ((α' * u1 + g) * b ^ (ℓ - 1) + w)).length : ℤ)) =
                padz b ((α' * u1 + g) * b ^ (ℓ - 1) + w) + (ℓ : ℤ) - 1 := by
              unfold padz; ring
            rw [e1, h2]
            unfold padz
            ring
        rwa [← hu'_form] at hgen
      rw [hgen1] at h1Z
      rw [hgen2]
      have hsum2 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) +
          (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) ≡
          (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) +
          (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) [ZMOD (M : ℤ)] := by
        have htmp2 := Int.ModEq.add_right (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
          ((Nat.digits b w).length : ℤ)) hwinZ
        have e1 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) =
            ((chi b 0 M y : ℤ) + padz b (α * u1 + g)) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) := by ring
        have e2 : (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) =
            ((chi b 0 M y' : ℤ) + padz b (α' * u1 + g)) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) := by ring
        rw [e1, e2]
        exact htmp2
      have h1Z2 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) +
          (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) ≡
          (R : ℤ) [ZMOD (M : ℤ)] := by
        have e1 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) =
            (chi b 0 M y : ℤ) + (padz b (α * u1 + g) +
            (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ))) := by ring
        rw [e1]
        exact h1Z
      have htrans := hsum2.symm.trans h1Z2
      have e1 : (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) +
          (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ)) =
          (chi b 0 M y' : ℤ) + (padz b (α' * u1 + g) +
          (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - ((Nat.digits b w).length : ℤ))) := by ring
      rwa [e1] at htrans
    exact (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M y') u' hb hR hlen_u').mpr h2Z
  · rintro ⟨hmod1, hacc1⟩
    refine ⟨hmod_iff.mpr hmod1, ?_⟩
    have h1Z : (chi b 0 M y' : ℤ) +
        (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) ≡
        (R : ℤ) [ZMOD (M : ℤ)] :=
      (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M y') u' hb hR hlen_u').mp hacc1
    have h2Z : (chi b 0 M y : ℤ) +
        (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) ≡
        (R : ℤ) [ZMOD (M : ℤ)] := by
      have hdiff2 : (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) -
          (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) =
        padz b (α * u1 + g) - padz b (α' * u1 + g) := hdiff
      have hwinZ2 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) ≡
          (chi b 0 M y' : ℤ) + padz b (α' * u1 + g) [ZMOD (M : ℤ)] := hwinZ
      have e1 : (chi b 0 M y : ℤ) +
          (((Nat.digits b u).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u).length : ℤ)) =
          (chi b 0 M y' : ℤ) +
          (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) +
          ((chi b 0 M y : ℤ) + padz b (α * u1 + g) - ((chi b 0 M y' : ℤ) + padz b (α' * u1 + g))) := by
        linarith [hdiff2]
      rw [e1]
      have hdiff3 : (chi b 0 M y : ℤ) + padz b (α * u1 + g) - ((chi b 0 M y' : ℤ) + padz b (α' * u1 + g)) ≡
          (0 : ℤ) [ZMOD (M : ℤ)] := by
        have h := hwinZ2
        rw [Int.modEq_iff_dvd] at h
        obtain ⟨t, ht⟩ := h
        rw [Int.modEq_iff_dvd]
        exact ⟨t, by linarith [ht]⟩
      have hsum := Int.ModEq.add (Int.ModEq.refl ((chi b 0 M y' : ℤ) +
        (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)))) hdiff3
      have e2 : ((chi b 0 M y' : ℤ) +
          (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ))) + 0 =
          (chi b 0 M y' : ℤ) +
          (((Nat.digits b u').count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b u').length : ℤ)) := by ring
      rw [e2] at hsum
      exact hsum.trans h1Z
    exact (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M y) u hb hR hlen_u).mpr h2Z

/-- Separation within one non-cross layer: distinct window values give distinct qT.
Reps use α=1 (padz = 0 on the layer by `nc_padz_layer_const`), x = v. -/
lemma nc_ne_sameres_aux (b M R k a0 res v v' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (ha0 : a0 < k) (hres : res < k)
    (hv : v < M) (hv' : v' < M) (hvv : v ≠ v') :
    qT b 0 M R k a0 (b ^ v * k + res) ≠ qT b 0 M R k a0 (b ^ v' * k + res) := by
  intro heq
  have hb0 : 0 < b := by omega
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  obtain ⟨ℓ, e, u, he, hmod, hdiv, hacc⟩ :=
    main_hit_exists b M R k a0 res hb hM hR hk ha0 hres v hv
  have hmem1 : inT b 0 M R k a0 ((b ^ v * k + res) * b ^ ℓ + e) := by
    rw [mem_main_iff b M R k a0 res (b ^ v) ℓ e hb hk hres (pow_pos hb0 v) he]
    exact ⟨hmod, by rw [hdiv]; exact hacc⟩
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 res (b ^ v') ℓ e hb hk hres (pow_pos hb0 v') he] at hmem2
  obtain ⟨_, hacc2⟩ := hmem2
  rw [hdiv] at hacc2
  have hchiv : chi b 0 M (b ^ v) = v := by rw [chi_pow_digit b M v hb, Nat.mod_eq_of_lt hv]
  have hchiv' : chi b 0 M (b ^ v') = v' := by rw [chi_pow_digit b M v' hb, Nat.mod_eq_of_lt hv']
  rw [hchiv] at hacc
  rw [hchiv'] at hacc2
  set S := chi b 0 M u + (ℓ - (Nat.digits b u).length) with hSdef
  have h1 : (v + S) % M = R := by rw [hSdef]; ring_nf at hacc ⊢; exact hacc
  have h2 : (v' + S) % M = R := by rw [hSdef]; ring_nf at hacc2 ⊢; exact hacc2
  have h3 : (v + S) % M = (v' + S) % M := by rw [h1, h2]
  exact hvv (eq_of_add_mod_eq hv hv' h3)

/-- Cross-line separation in the star layer at ℓ=1: α=0 rep vs α=1 rep.
Uses an arbitrary E with g_{β*}(E)=0 (exists since the star layer is {0,1});
at such E the α=0 local quotient is 0 (padz 1) while α=1 gives padz 0. -/
lemma nc_ne_star_cross_aux (b M R k a0 x x' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hbk_le : b ≤ k)
    (hx : x < M) (hx' : x' < M) :
    qT b 0 M R k a0 (b ^ x * k + ((k / bPart b k - 1) / (b / bPart b k))) ≠
      qT b 0 M R k a0 (b ^ x' * k + (1 * (k / bPart b k) + (k / bPart b k - 1) / (b / bPart b k))) := by
  intro heq
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hk_eq : k = B * K0 := hmul.symm
  have hK0pos' : 1 ≤ K0 := hK0ge
  have hβsK0 : βs < K0 := by
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  have hstar1 : (βs * b + b - 1) / k = 1 :=
    layer_star_eq_one b k hb hk hbk hgcd hB hbk_le
  have hstar0 : βs * b / k = 0 := by
    have hcross := (layer_cross_iff b k βs hb hk hbk hgcd hB).mpr rfl
    obtain ⟨h1, h2⟩ := hcross
    have : βs * b < k := h1
    exact Nat.div_eq_of_lt this
  -- big ℓ hit block for res = βs
  obtain ⟨ℓ, hℓ1, hℓ2, hℓ3⟩ := exists_large_len2 b k (M - 1) hb hk
  have hℓge1 : 1 ≤ ℓ := by omega
  obtain ⟨A, hA, hhit⟩ := hit_block_usable b M k a0 βs ℓ (M - 1)
    ((βs * b ^ ℓ + k - 1) / k) (b ^ ℓ / k - 1) hb hM hk ha0
    (by omega) (by omega) (by omega)
    (fun u hu1 hu2 => hit_interval_subset k a0 βs ℓ u hk ha0 hℓ2 hu1 hu2)
  -- choose ρ making side1 accept: (x + ρ + d) % M = R, d = ℓ - len
  have hMpos : 0 < M := by omega
  set d := ℓ - ((Nat.digits b A).length + (M - 1)) with hddef
  obtain ⟨kk, hkk⟩ := exists_add_mod_eq M (x + d) R hR
  set ρ := kk % M with hρdef
  have hρlt : ρ < M := Nat.mod_lt kk hMpos
  obtain ⟨e, u, he, hmod, hdiv, hchiu, hlen, hlo, hhi⟩ := hhit ρ hρlt
  have hdlen : ℓ - (Nat.digits b u).length = d := by rw [hlen, hddef]
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]
    exact Nat.le_mul_of_pos_left K0 hBpos
  have hβsres : βs < k := lt_of_lt_of_le hβsK0 hK0lek
  have hres2 : 1 * K0 + βs < k := by
    have h1 : 1 * K0 + βs < 2 * K0 := by omega
    have h2 : 2 * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 hB2
    rw [hk_eq]
    exact lt_of_lt_of_le h1 h2
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  have hmem1 : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓ + e) := by
    rw [mem_main_iff b M R k a0 βs (b ^ x) ℓ e hb hk hβsres (pow_pos hb0 x) he]
    refine ⟨hmod, ?_⟩
    rw [hdiv, hchiu, hdlen]
    have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
    rw [hchix]
    have hρeq : (x + d + ρ) % M = R := by
      have h1 : (x + d + kk) % M = R := hkk
      have h2 : (x + d + ρ) % M = (x + d + kk) % M := by rw [Nat.add_mod_mod]
      omega
    have heq2 : (x + ρ + d) % M = R := by
      rw [show x + ρ + d = x + d + ρ by ring]; exact hρeq
    exact heq2
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 (1 * K0 + βs) (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  -- mod hit also holds on side2 (difference K0*b^ℓ divisible by k since B ∣ b^ℓ)
  have hBdvd_pow : B ∣ b ^ ℓ := by
    have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
      calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
        _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
        _ = b * b ^ (ℓ - 1) := by ring
    refine ⟨u1 * b ^ (ℓ - 1), ?_⟩
    rw [hpow, hb_eq]
    ring
  have hK0dvd : K0 * b ^ ℓ % k = 0 := by
    have h1 : k ∣ K0 * b ^ ℓ := by
      obtain ⟨t, ht⟩ := hBdvd_pow
      refine ⟨t, ?_⟩
      rw [hk_eq, ht]; ring
    exact Nat.mod_eq_zero_of_dvd h1
  have hmod2' : ((1 * K0 + βs) * b ^ ℓ + e) % k = a0 := by
    have e1 : (1 * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + K0 * b ^ ℓ := by ring
    rw [e1, Nat.add_mod, hK0dvd, hmod, add_zero, Nat.mod_eq_of_lt ha0]
  -- local quotients: u2 = u + u1 * b^(ℓ-1)
  have hdiv2 : ((1 * K0 + βs) * b ^ ℓ + e) / k = u + u1 * b ^ (ℓ - 1) := by
    have e1 : (1 * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + (u1 * b ^ (ℓ - 1)) * k := by
      have hpow : b ^ (ℓ - 1) * b = b ^ ℓ := by
        calc b ^ (ℓ - 1) * b = b ^ ((ℓ - 1) + 1) := by rw [pow_succ]
          _ = b ^ ℓ := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      have hstep : (u1 * b ^ (ℓ - 1)) * k = K0 * b ^ ℓ := by
        calc (u1 * b ^ (ℓ - 1)) * k = u1 * b ^ (ℓ - 1) * k := by ring
          _ = (B * u1) * (b ^ (ℓ - 1) * K0) := by rw [hk_eq]; ring
          _ = K0 * (b ^ (ℓ - 1) * b) := by rw [hb_eq]; ring
          _ = K0 * b ^ ℓ := by rw [hpow]
      rw [show (1 * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + K0 * b ^ ℓ by ring, ← hstep]
    have hdecomp : βs * b ^ ℓ + e = k * u + a0 := by
      have h := Nat.div_add_mod (βs * b ^ ℓ + e) k
      rw [hdiv, hmod] at h
      omega
    rw [e1, hdecomp]
    rw [show k * u + a0 + (u1 * b ^ (ℓ - 1)) * k = k * (u + u1 * b ^ (ℓ - 1)) + a0 by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  -- chi condition on side2
  have hchix' : chi b 0 M (b ^ x') = x' := by rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hdiv2, hchix'] at hacc2
  -- padz_ℓ difference: u2 = u + u1*b^(ℓ-1); split u = lo + hi*b^(ℓ-1)
  set lo := u % b ^ (ℓ - 1) with hlodef
  set hi := u / b ^ (ℓ - 1) with hhidef
  have hℓ1 : 1 ≤ ℓ - 1 ∨ ℓ = 1 := by omega
  have hule : u < b ^ ℓ := by
    have h1 : u * k ≤ βs * b ^ ℓ + e := by
      have h := Nat.mul_div_le (βs * b ^ ℓ + e) k
      rw [hdiv, Nat.mul_comm] at h
      exact h
    have h2 : βs * b ^ ℓ + e < (βs + 1) * b ^ ℓ := by
      have e2 : (βs + 1) * b ^ ℓ = βs * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h3 : (βs + 1) * b ^ ℓ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
    have h4 : u * k < b ^ ℓ * k := by
      have h3' : (βs + 1) * b ^ ℓ ≤ b ^ ℓ * k := by rw [Nat.mul_comm k (b ^ ℓ)] at h3; exact h3
      omega
    exact (Nat.mul_lt_mul_right hk).mp h4
  have hhi_lt : hi < b := by
    rw [hhidef, Nat.div_lt_iff_lt_mul (pow_pos hb0 _)]
    calc u < b ^ ℓ := hule
      _ = b * b ^ (ℓ - 1) := by
          calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
            _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
            _ = b * b ^ (ℓ - 1) := by ring
  have hu_decomp : u = hi * b ^ (ℓ - 1) + lo := by
    have h := Nat.div_add_mod u (b ^ (ℓ - 1))
    rw [Nat.mul_comm] at h
    exact h.symm
  have hpowℓ : b ^ (ℓ - 1) * b = b ^ ℓ := by
    calc b ^ (ℓ - 1) * b = b ^ ((ℓ - 1) + 1) := by rw [pow_succ]
      _ = b ^ ℓ := by rw [show (ℓ - 1) + 1 = ℓ by omega]
  have hhi_g : hi ∈ layerI b k βs := by
    unfold layerI
    rw [Finset.mem_Icc]
    have hu_lo : hi * b ^ (ℓ - 1) ≤ u := Nat.div_mul_le_self u _
    have hu_hi : u < (hi + 1) * b ^ (ℓ - 1) := by
      have h2 : u < (u / b ^ (ℓ - 1) + 1) * b ^ (ℓ - 1) := by
        have hpos : 0 < b ^ (ℓ - 1) := pow_pos hb0 _
        have hdecomp := Nat.div_add_mod u (b ^ (ℓ - 1))
        have hmod := Nat.mod_lt u hpos
        have e1 : (u / b ^ (ℓ - 1) + 1) * b ^ (ℓ - 1) =
            b ^ (ℓ - 1) * (u / b ^ (ℓ - 1)) + b ^ (ℓ - 1) := by ring
        rw [e1]
        omega
      rw [← hhidef] at h2
      exact h2
    constructor
    · -- lower: βs*b/k ≤ hi.  (βs*b/k)*k ≤ βs*b, so k*(βs*b/k)*b^(ℓ-1) ≤ βs*b^ℓ ≤ k*u+a0 < k*((hi+1)*b^(ℓ-1))+k... use: if hi < βs*b/k then hi+1 ≤ βs*b/k, k*((hi+1)*b^(ℓ-1)) ≤ (βs*b/k)*k*b^(ℓ-1) ≤ βs*b^ℓ ≤ k*u+a0, but k*u+a0 < k*(hi+1)*b^(ℓ-1)+k... need a0<k slack handled: k*u+a0 ≤ k*u+(k-1) < k*(hi+1)*b^(ℓ-1)+k; and (hi+1)≤βs*b/k gives k*(hi+1)*b^(ℓ-1) ≤ βs*b^ℓ... contradiction needs strictness: k*u+a0 < k*(hi+1)*b^(ℓ-1)+k ≤ βs*b^ℓ + k... not strict enough. Use sharper: u ≤ (hi+1)*b^(ℓ-1)-1 so k*u+a0 ≤ k*(hi+1)*b^(ℓ-1)-1 < ... and k*(hi+1)*b^(ℓ-1) ≤ βs*b^ℓ gives k*u+a0 ≤ βs*b^ℓ-1, contra hlo.
      by_contra hlt
      push_neg at hlt
      have hle1 : hi + 1 ≤ βs * b / k := hlt
      have hle2 : (hi + 1) * k * b ^ (ℓ - 1) ≤ βs * b ^ ℓ := by
        calc (hi + 1) * k * b ^ (ℓ - 1) ≤ (βs * b / k) * k * b ^ (ℓ - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle1)
          _ ≤ βs * b * b ^ (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ = βs * b ^ ℓ := by rw [← hpowℓ]; ring
      have hle3 : k * u + a0 < (hi + 1) * k * b ^ (ℓ - 1) := by
        have h4 : u + 1 ≤ (hi + 1) * b ^ (ℓ - 1) := hu_hi
        have h5 : k * (u + 1) ≤ k * ((hi + 1) * b ^ (ℓ - 1)) := Nat.mul_le_mul_left k h4
        have h6 : k * (u + 1) = k * u + k := by ring
        have h7 : (hi + 1) * k * b ^ (ℓ - 1) = k * ((hi + 1) * b ^ (ℓ - 1)) := by ring
        omega
      have hcontra : k * u + a0 < βs * b ^ ℓ := lt_of_lt_of_le hle3 hle2
      exact absurd hcontra (by omega)
    · -- upper: hi ≤ (βs*b+b-1)/k. If hi > that, (hi)*k > βs*b+b-1, k*u+a0 ≥ k*hi*b^(ℓ-1) > (βs*b+b-1)*b^(ℓ-1) = βs*b^ℓ + b^ℓ - b^(ℓ-1) ≥ (βs+1)*b^ℓ - b^(ℓ-1)... need ≥(βs+1)*b^ℓ contra hhi. Sharper: k*hi ≥ βs*b+b (since hi > (βs*b+b-1)/k means hi≥(…)+1, k*hi>βs*b+b-1 so ≥βs*b+b), k*hi*b^(ℓ-1) ≥ (βs*b+b)*b^(ℓ-1) = (βs+1)*b^ℓ. And k*u+a0 ≥ k*hi*b^(ℓ-1). Contra.
      by_contra hgt
      push_neg at hgt
      have hle1 : (βs * b + b - 1) / k < hi := hgt
      have hle2 : βs * b + b ≤ hi * k := by
        have h1 : (βs * b + b - 1) / k * k ≤ βs * b + b - 1 := Nat.div_mul_le_self _ _
        have h2 : ((βs * b + b - 1) / k + 1) * k ≤ hi * k := Nat.mul_le_mul_right k hle1
        have h3 : (βs * b + b - 1) / k * k + k ≤ hi * k := by
          have e : ((βs * b + b - 1) / k + 1) * k = (βs * b + b - 1) / k * k + k := by ring
          rw [← e]
          exact h2
        have hb1 : 1 ≤ b := by omega
        have hge : βs * b + b - 1 + 1 ≤ βs * b + b := by omega
        have hle : βs * b + b - 1 + 1 ≤ hi * k := by
          have hstep : βs * b + b - 1 + 1 ≤ ((βs * b + b - 1) / k) * k + k := by
            have hdivle := Nat.div_mul_le_self (βs * b + b - 1) k
            have hmodlt : βs * b + b - 1 < (((βs * b + b - 1) / k) + 1) * k := by
              have hdecomp := Nat.div_add_mod (βs * b + b - 1) k
              have hmod := Nat.mod_lt (βs * b + b - 1) hk
              have e1 : (((βs * b + b - 1) / k) + 1) * k =
                  k * ((βs * b + b - 1) / k) + k := by ring
              omega
            have e2 : βs * b + b - 1 + 1 ≤ ((βs * b + b - 1) / k) * k + k := by
              have hcomm : ((βs * b + b - 1) / k) * k = k * ((βs * b + b - 1) / k) := by ring
              have hge1 : 1 ≤ βs * b + b := by omega
              have hlt2 : βs * b + b - 1 + 1 ≤ (((βs * b + b - 1) / k) + 1) * k := hmodlt
              have e3 : (((βs * b + b - 1) / k) + 1) * k = ((βs * b + b - 1) / k) * k + k := by ring
              omega
            exact e2
          exact le_trans hstep h3
        omega
      have hle3 : (βs + 1) * b ^ ℓ ≤ k * u + a0 := by
        calc (βs + 1) * b ^ ℓ = (βs * b + b) * b ^ (ℓ - 1) := by rw [← hpowℓ]; ring
          _ ≤ (hi * k) * b ^ (ℓ - 1) := Nat.mul_le_mul_right _ hle2
          _ = k * (hi * b ^ (ℓ - 1)) := by ring
          _ ≤ k * u + a0 := by
            have h := Nat.mul_le_mul_left k hu_lo
            omega
      exact absurd hle3 (by omega)
  -- padz_ℓ values at u and u2 = u + u1*b^(ℓ-1); split hi/lo digits
  have hcarry : hi + u1 < b := by
    obtain ⟨hloI, hhiI⟩ := Finset.mem_Icc.mp hhi_g
    -- layerI def unfolded: hi ≤ (βs*b+b-1)/k ≤ u1-1? Use star layer data: hi ≤ 1 (layer_star_eq_one + lower=0) so hi ∈ {0,1}; u1 ≤ b/2 (B≥2) gives strict.
    have hhi1 : hi ≤ 1 := by
      have h1 : hi ≤ (βs * b + b - 1) / k := hhiI
      rw [hstar1] at h1
      exact h1
    have hu1le : u1 * 2 ≤ b := by
      rw [hb_eq]
      calc u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
        _ = B * u1 := by ring
    by_cases hhi0 : hi = 0
    · rw [hhi0, zero_add]
      have : 1 ≤ b := by omega
      omega
    · have hhi1' : hi = 1 := by omega
      rw [hhi1']
      omega
  have hu2_eq : u + u1 * b ^ (ℓ - 1) = (hi + u1) * b ^ (ℓ - 1) + lo := by
    rw [hu_decomp]; ring
  have hlo_lt : lo < b ^ (ℓ - 1) := Nat.mod_lt u (pow_pos hb0 _)
  -- D(w) := count0(w) + (ℓ - len w) in ℤ; congruent to the Nat chi-expression mod M.
  have hD : ∀ w : ℕ, w < b ^ ℓ →
      (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) % (M : ℤ) := by
    intro w hw
    have hlenle : (Nat.digits b w).length ≤ ℓ :=
      (Nat.digits_length_le_iff (by omega : 1 < b) w).mpr hw
    have hsub : (((ℓ - (Nat.digits b w).length) : ℕ) : ℤ) = (ℓ : ℤ) - ((Nat.digits b w).length : ℤ) :=
      Nat.cast_sub hlenle
    have hcast0 : ((chi b 0 M w : ℕ) : ℤ) = ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) := by
      rw [chi_def, Int.natCast_mod]
    have hleft : (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) % M : ℕ) : ℤ) =
        (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) : ℕ) : ℤ) % (M : ℤ) := by
      rw [Int.natCast_mod]
    rw [hleft]
    push_cast [hsub, hcast0]
    have hcong : (((Nat.digits b w).count 0 : ℤ) % (M : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ) =
        (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ) := by
      have hmodeq : ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) ≡ ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) [ZMOD (M : ℤ)] := Int.ModEq.refl _
      have h1 : (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) ≡ ((Nat.digits b w).count 0 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨((Nat.digits b w).count 0 : ℤ) / (M : ℤ), by
          have h : (M : ℤ) * (((Nat.digits b w).count 0 : ℤ) / (M : ℤ)) + ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) =
              ((Nat.digits b w).count 0 : ℤ) := Int.mul_ediv_add_emod _ _
          omega⟩
      have h2 := Int.ModEq.add h1 hmodeq
      exact h2
    have e2 : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
        (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) := by ring
    rw [e2]
    exact hcong
  -- βs ≥ 1 and cross inequalities (for pp_band_exists with t0 = 1)
  have hkb_gt : b < k := lt_of_le_of_ne hbk_le (fun h => hbk ⟨1, by simp [h]⟩)
  have hK0_gt_u1 : u1 < K0 := by
    have h1 : B * u1 < B * K0 := by rw [← hb_eq, ← hk_eq]; exact hkb_gt
    exact (Nat.mul_lt_mul_left hBpos).mp h1
  have hβs1 : 1 ≤ βs := by
    rw [hβsdef]
    apply (Nat.one_le_div_iff (by omega : 0 < u1)).mpr
    omega
  have hcross := (layer_cross_iff b k βs hb hk hbk hgcd hB).mpr rfl
  obtain ⟨hstep_lt, hstep_le⟩ := hcross
  obtain ⟨ℓb, hℓbt, _hℓbk, _hℓbM, hband_lo, hband_hi⟩ :=
    pp_band_exists b M k a0 βs 1 hb hM hk ha0 hβsres hβs1 (by simpa using hstep_lt) (by
      have e : (βs + 1) * b ^ 1 = βs * b + b := by simp; ring
      rw [e]; omega)
  obtain ⟨kkb, hkkb⟩ := exists_add_mod_eq M (x + 1) R hR
  obtain ⟨eb, ub, heb, hmodb, hdivb, hchib, hlenb⟩ := hband_lo (kkb % M) (Nat.mod_lt kkb hMpos)
  have hdlenb : ℓb - (Nat.digits b ub).length = 1 := by rw [hlenb]; omega
  have hub_lt : ub < b ^ (ℓb - 1) :=
    (Nat.digits_length_le_iff (by omega : 1 < b) ub).mp hlenb.le
  have hub_lt_ℓ : ub < b ^ ℓb :=
    lt_of_lt_of_le hub_lt (Nat.pow_le_pow_right hb0 (by omega))
  have hacc1b : (x + kkb % M + 1) % M = R := by
    have h2 : (x + kkb % M + 1) % M = (x + 1 + kkb % M) % M := by congr 1; ring
    rw [h2, Nat.add_mod_mod]; exact hkkb
  have hacc1b' : (x + chi b 0 M ub + (ℓb - (Nat.digits b ub).length)) % M = R := by
    rw [hchib, hdlenb]; exact hacc1b
  have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have hmem1b : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓb + eb) := by
    rw [mem_main_iff b M R k a0 βs (b ^ x) ℓb eb hb hk hβsres (pow_pos hb0 x) heb]
    refine ⟨hmodb, ?_⟩
    rw [hdivb, hchib, hdlenb, hchix]
    exact hacc1b
  have hmem2b := (hall ℓb eb heb).mp hmem1b
  rw [mem_main_iff b M R k a0 (1 * K0 + βs) (b ^ x') ℓb eb hb hk hres2 (pow_pos hb0 x') heb] at hmem2b
  obtain ⟨_hmod2b, hacc2b⟩ := hmem2b
  have hpowℓ : b ^ (ℓb - 1) * b = b ^ ℓb := by
    calc b ^ (ℓb - 1) * b = b ^ ((ℓb - 1) + 1) := by rw [pow_succ]
      _ = b ^ ℓb := by rw [show (ℓb - 1) + 1 = ℓb by omega]
  have hdiv2b : ((1 * K0 + βs) * b ^ ℓb + eb) / k = ub + u1 * b ^ (ℓb - 1) := by
    have hstep : (u1 * b ^ (ℓb - 1)) * k = K0 * b ^ ℓb := by
      calc (u1 * b ^ (ℓb - 1)) * k = u1 * b ^ (ℓb - 1) * k := by ring
        _ = (B * u1) * (b ^ (ℓb - 1) * K0) := by rw [hk_eq]; ring
        _ = K0 * (b ^ (ℓb - 1) * b) := by rw [hb_eq]; ring
        _ = K0 * b ^ ℓb := by rw [hpowℓ]
    have e1 : (1 * K0 + βs) * b ^ ℓb + eb = (βs * b ^ ℓb + eb) + (u1 * b ^ (ℓb - 1)) * k := by
      rw [show (1 * K0 + βs) * b ^ ℓb + eb = (βs * b ^ ℓb + eb) + K0 * b ^ ℓb by ring, ← hstep]
    have hdecomp : βs * b ^ ℓb + eb = k * ub + a0 := by
      have h := Nat.div_add_mod (βs * b ^ ℓb + eb) k
      rw [hdivb, hmodb] at h
      omega
    rw [e1, hdecomp]
    rw [show k * ub + a0 + (u1 * b ^ (ℓb - 1)) * k = k * (ub + u1 * b ^ (ℓb - 1)) + a0 by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  rw [hdiv2b] at hacc2b
  have hchix' : chi b 0 M (b ^ x') = x' := by rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hchix'] at hacc2b
  have hu1_lt_b : u1 < b := by
    have hu1le : u1 * 2 ≤ b := by
      calc u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
        _ = B * u1 := by ring
        _ = b := hb_eq.symm
    omega
  have hu2lt : ub + u1 * b ^ (ℓb - 1) < b ^ ℓb := by
    have e1 : (u1 + 1) * b ^ (ℓb - 1) = u1 * b ^ (ℓb - 1) + b ^ (ℓb - 1) := by ring
    have h2 : (u1 + 1) * b ^ (ℓb - 1) ≤ b * b ^ (ℓb - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : b * b ^ (ℓb - 1) = b ^ ℓb := by rw [← hpowℓ]; ring
    omega
  have hpadz_u1 : padz b u1 = 0 := by
    unfold padz
    rw [Nat.digits_of_lt b u1 (by omega) hu1_lt_b]
    simp [show u1 ≠ 0 by omega]
  have hpadz_u2 : padz b (ub + u1 * b ^ (ℓb - 1)) =
      padz b u1 + ((Nat.digits b ub).count 0 : ℤ) - ((Nat.digits b ub).length : ℤ) := by
    have h := nc_padz_block_aux b u1 ub (ℓb - 1) hb hu1pos hub_lt
    rwa [show u1 * b ^ (ℓb - 1) + ub = ub + u1 * b ^ (ℓb - 1) by ring] at h
  have hDdiff : (((Nat.digits b (ub + u1 * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
        ((Nat.digits b (ub + u1 * b ^ (ℓb - 1))).length : ℤ)) =
      (((Nat.digits b ub).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b ub).length : ℤ)) - 1 := by
    have e2 : padz b (ub + u1 * b ^ (ℓb - 1)) = padz b ub - 1 := by
      rw [hpadz_u2, hpadz_u1]
      unfold padz
      ring
    unfold padz at e2
    linarith [e2]
  have key : ∀ w : ℕ, ∀ xx : ℕ, w < b ^ ℓb →
      ((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length)) % M = R) →
      ((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) ≡
        (R : ℤ) [ZMOD (M : ℤ)] := by
    intro w xx hw hacc
    have hlenle : (Nat.digits b w).length ≤ ℓb :=
      (Nat.digits_length_le_iff (by omega : 1 < b) w).mpr hw
    have hZ : (((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc
    rw [Int.natCast_mod] at hZ
    have e1 : ((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length) : ℕ) : ℤ) =
        (xx : ℤ) + ((chi b 0 M w : ℕ) : ℤ) + ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) := by
      push_cast [Nat.cast_sub hlenle]
      ring
    rw [e1] at hZ
    have e2 : ((chi b 0 M w : ℕ) : ℤ) = (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) := by
      rw [chi_def, Int.natCast_mod]
    rw [e2] at hZ
    have hmodR : ((R : ℤ)) % (M : ℤ) = (R : ℤ) := by
      rw [← Int.natCast_mod, Nat.mod_eq_of_lt hR]
    have hcount : ((Nat.digits b w).count 0 : ℤ) ≡
        (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(((Nat.digits b w).count 0 : ℤ) / (M : ℤ)), ?_⟩
      have h : (M : ℤ) * (((Nat.digits b w).count 0 : ℤ) / (M : ℤ)) +
          ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) =
          ((Nat.digits b w).count 0 : ℤ) := Int.mul_ediv_add_emod _ _
      linarith [h]
    have hsum := Int.ModEq.add (Int.ModEq.add (Int.ModEq.refl (xx : ℤ)) hcount)
      (Int.ModEq.refl ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)))
    have e3 : (xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) =
        ((xx : ℤ) + ((Nat.digits b w).count 0 : ℤ)) + ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) := by ring
    rw [e3]
    have hZmod : ((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) +
        ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
      show (((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) +
        ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ)) = ((R : ℤ) % (M : ℤ))
      rw [hmodR]
      exact hZ
    exact hsum.trans hZmod
  have hk1 := key ub x hub_lt_ℓ hacc1b'
  have hk2 := key _ x' hu2lt hacc2b
  by_cases hxx : x = x'
  · subst hxx
    rw [Int.modEq_iff_dvd] at hk1 hk2
    obtain ⟨a, ha⟩ := hk1
    obtain ⟨c, hc⟩ := hk2
    have hdvd : (M : ℤ) ∣ (1 : ℤ) := by
      refine ⟨c - a, ?_⟩
      have e : (M : ℤ) * (c - a) = (M : ℤ) * c - (M : ℤ) * a := by ring
      rw [e]
      linarith [ha, hc, hDdiff]
    obtain ⟨c0, hc0⟩ := hdvd
    have hnat : M ∣ 1 := by
      refine ⟨c0.natAbs, ?_⟩
      have h1 : ((M : ℤ) * c0).natAbs = (1 : ℤ).natAbs := by rw [hc0]
      rw [Int.natAbs_mul] at h1
      simp at h1
      omega
    have hMeq1 : M = 1 := Nat.dvd_one.mp hnat
    omega
  · obtain ⟨kkc, hkkc⟩ := exists_add_mod_eq M x R hR
    obtain ⟨ec, uc, hec, hmodc, hdivc, hchic, hlenc⟩ := hband_hi (kkc % M) (Nat.mod_lt kkc hMpos)
    have hdlen_c : ℓb - (Nat.digits b uc).length = 0 := by rw [hlenc]; omega
    have huc_lt_ℓ : uc < b ^ ℓb :=
      (Nat.digits_length_le_iff (by omega : 1 < b) uc).mp (by rw [hlenc]; omega)
    have huc_ge : b ^ (ℓb - 1) ≤ uc := by
      by_contra hlt
      push_neg at hlt
      have hle : (Nat.digits b uc).length ≤ ℓb - 1 :=
        (Nat.digits_length_le_iff (by omega : 1 < b) uc).mpr hlt
      rw [hlenc] at hle
      omega
    have hacc1c : (x + chi b 0 M uc + (ℓb - (Nat.digits b uc).length)) % M = R := by
      rw [hdlen_c, hchic]
      have h3 : (x + kkc % M) % M = R := by
        have h4 : (x + kkc % M) % M = (x + kkc) % M := by rw [Nat.add_mod_mod]
        rw [h4]; exact hkkc
      simp only [Nat.add_zero] at h3 ⊢
      exact h3
    have hchixc : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
    have hmem1c : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓb + ec) := by
      rw [mem_main_iff b M R k a0 βs (b ^ x) ℓb ec hb hk hβsres (pow_pos hb0 x) hec]
      refine ⟨hmodc, ?_⟩
      rw [hdivc, hchixc]
      exact hacc1c
    have hmem2c := (hall ℓb ec hec).mp hmem1c
    rw [mem_main_iff b M R k a0 (1 * K0 + βs) (b ^ x') ℓb ec hb hk hres2 (pow_pos hb0 x') hec] at hmem2c
    obtain ⟨_hmod2c, hacc2c⟩ := hmem2c
    have hstepc : (u1 * b ^ (ℓb - 1)) * k = K0 * b ^ ℓb := by
      calc (u1 * b ^ (ℓb - 1)) * k = u1 * b ^ (ℓb - 1) * k := by ring
        _ = (B * u1) * (b ^ (ℓb - 1) * K0) := by rw [hk_eq]; ring
        _ = K0 * (b ^ (ℓb - 1) * b) := by rw [hb_eq]; ring
        _ = K0 * b ^ ℓb := by rw [hpowℓ]
    have hdiv2c : ((1 * K0 + βs) * b ^ ℓb + ec) / k = uc + u1 * b ^ (ℓb - 1) := by
      have e1 : (1 * K0 + βs) * b ^ ℓb + ec = (βs * b ^ ℓb + ec) + (u1 * b ^ (ℓb - 1)) * k := by
        rw [show (1 * K0 + βs) * b ^ ℓb + ec = (βs * b ^ ℓb + ec) + K0 * b ^ ℓb by ring, ← hstepc]
      have hdecomp : βs * b ^ ℓb + ec = k * uc + a0 := by
        have h := Nat.div_add_mod (βs * b ^ ℓb + ec) k
        rw [hdivc, hmodc] at h
        omega
      rw [e1, hdecomp]
      rw [show k * uc + a0 + (u1 * b ^ (ℓb - 1)) * k = k * (uc + u1 * b ^ (ℓb - 1)) + a0 by ring,
        Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
    rw [hdiv2c, hchix'] at hacc2c
    have htop1 : uc / b ^ (ℓb - 1) = 1 := by
      have hlt2 : uc < 2 * b ^ (ℓb - 1) := by
        have hhit_hi : k * uc + a0 < (βs + 1) * b ^ ℓb := by
          have h := Nat.div_add_mod (βs * b ^ ℓb + ec) k
          rw [hdivc, hmodc] at h
          have h2 : βs * b ^ ℓb + ec < (βs + 1) * b ^ ℓb := by
            have e2 : (βs + 1) * b ^ ℓb = βs * b ^ ℓb + b ^ ℓb := by ring
            omega
          omega
        have hcross2 : (βs + 1) * b < 2 * k := by
          have h3 : βs * b < k := hstep_lt
          have e1 : (βs + 1) * b = βs * b + b := by ring
          rw [e1]
          omega
        have h5 : (βs + 1) * b ^ ℓb < 2 * k * b ^ (ℓb - 1) := by
          calc (βs + 1) * b ^ ℓb = ((βs + 1) * b) * b ^ (ℓb - 1) := by rw [← hpowℓ]; ring
            _ < (2 * k) * b ^ (ℓb - 1) := (Nat.mul_lt_mul_right (pow_pos hb0 _)).mpr hcross2
            _ = 2 * k * b ^ (ℓb - 1) := by ring
        by_contra hge
        push_neg at hge
        have h6 : 2 * k * b ^ (ℓb - 1) ≤ k * uc + a0 := by
          have h8 := Nat.mul_le_mul_left k hge
          have e6 : k * (2 * b ^ (ℓb - 1)) = 2 * k * b ^ (ℓb - 1) := by ring
          calc 2 * k * b ^ (ℓb - 1) = 2 * k * b ^ (ℓb - 1) := rfl
            _ ≤ k * uc := by
              have h9 : (2 * k) * b ^ (ℓb - 1) ≤ k * uc := by
                have := h8
                rw [show k * (2 * b ^ (ℓb - 1)) = (2 * k) * b ^ (ℓb - 1) by ring] at this
                exact this
              calc 2 * k * b ^ (ℓb - 1) = (2 * k) * b ^ (ℓb - 1) := by ring
                _ ≤ k * uc := h9
            _ ≤ k * uc + a0 := Nat.le_add_right _ _
        omega
      have h2 : uc / b ^ (ℓb - 1) < 2 := (Nat.div_lt_iff_lt_mul (pow_pos hb0 _)).mpr hlt2
      have h3 : 1 ≤ uc / b ^ (ℓb - 1) := (Nat.one_le_div_iff (pow_pos hb0 _)).mpr huc_ge
      omega
    have huc2lt : uc + u1 * b ^ (ℓb - 1) < b ^ ℓb := by
      have hdecomp : uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
        have h := Nat.div_add_mod uc (b ^ (ℓb - 1))
        rw [htop1] at h
        have e1 : (b ^ (ℓb - 1)) * 1 = b ^ (ℓb - 1) := by ring
        rw [e1] at h
        exact h.symm
      have hmod_lt : uc % b ^ (ℓb - 1) < b ^ (ℓb - 1) := Nat.mod_lt _ (pow_pos hb0 _)
      have hcarry2 : 1 + u1 < b := by
        have hu1le : u1 * 2 ≤ b := by
          calc u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
            _ = B * u1 := by ring
            _ = b := hb_eq.symm
        omega
      calc uc + u1 * b ^ (ℓb - 1) = (1 + u1) * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
            linear_combination hdecomp
        _ < (1 + u1 + 1) * b ^ (ℓb - 1) := by
            have hpos : 0 < b ^ (ℓb - 1) := pow_pos hb0 _
            have e1 : (1 + u1 + 1) * b ^ (ℓb - 1) = (1 + u1) * b ^ (ℓb - 1) + b ^ (ℓb - 1) := by ring
            rw [e1]
            omega
        _ ≤ b * b ^ (ℓb - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ ℓb := by rw [← hpowℓ]; ring
    have hpadz_uc2 : padz b (uc + u1 * b ^ (ℓb - 1)) = padz b uc := by
      have hdecomp_c : uc = 1 * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
        have h := Nat.div_add_mod uc (b ^ (ℓb - 1))
        rw [htop1] at h
        have e1 : (b ^ (ℓb - 1)) * 1 = b ^ (ℓb - 1) := by ring
        rw [e1] at h
        have e2 : uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := h.symm
        calc uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := e2
          _ = 1 * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by rw [Nat.one_mul]
      have hmod_lt : uc % b ^ (ℓb - 1) < b ^ (ℓb - 1) := Nat.mod_lt _ (pow_pos hb0 _)
      have h1 : padz b uc = padz b 1 + ((Nat.digits b (uc % b ^ (ℓb - 1))).count 0 : ℤ) -
          ((Nat.digits b (uc % b ^ (ℓb - 1))).length : ℤ) := by
        have h := nc_padz_block_aux b 1 (uc % b ^ (ℓb - 1)) (ℓb - 1) hb (by omega) hmod_lt
        conv_lhs => rw [hdecomp_c]
        exact h
      have h2 : padz b (uc + u1 * b ^ (ℓb - 1)) =
          padz b (1 + u1) + ((Nat.digits b (uc % b ^ (ℓb - 1))).count 0 : ℤ) -
          ((Nat.digits b (uc % b ^ (ℓb - 1))).length : ℤ) := by
        have h := nc_padz_block_aux b (1 + u1) (uc % b ^ (ℓb - 1)) (ℓb - 1) hb (by omega) hmod_lt
        have e1 : (1 + u1) * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) = uc + u1 * b ^ (ℓb - 1) := by
          linear_combination -hdecomp_c
        rwa [e1] at h
      have hpadz1 : padz b 1 = 0 := by
        unfold padz
        rw [Nat.digits_of_lt b 1 (by omega) hb]
        simp
      have hdiff : padz b (1 + u1) = padz b 1 := by
        have hcarry3 : u1 + 1 < b := by
          have hu1le : u1 * 2 ≤ b := by
            calc u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
              _ = B * u1 := by ring
              _ = b := hb_eq.symm
          omega
        have hpadz_u1p1 : padz b (u1 + 1) = 0 := by
          unfold padz
          rw [Nat.digits_of_lt b _ (by omega) hcarry3]
          simp [show u1 + 1 ≠ 0 by omega]
        have e : (1 + u1) = u1 + 1 := by ring
        rw [e, hpadz_u1p1, hpadz1]
      rw [h2, h1, hdiff]
    have hDdiff_c : (((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).length : ℤ)) =
        (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) := by
      have h1 : (((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).length : ℤ)) =
          padz b (uc + u1 * b ^ (ℓb - 1)) + (ℓb : ℤ) - 1 := by
        unfold padz
        ring
      have h2 : (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) =
          padz b uc + (ℓb : ℤ) - 1 := by
        unfold padz
        ring
      rw [h1, h2, hpadz_uc2]
    have hk1c : (x : ℤ) + (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := key uc x huc_lt_ℓ hacc1c
    have hk2c : (x' : ℤ) + (((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := key (uc + u1 * b ^ (ℓb - 1)) x' huc2lt hacc2c
    have hxxeqZ : (x : ℤ) ≡ (x' : ℤ) [ZMOD (M : ℤ)] := by
      have e1 : (x : ℤ) + (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b uc).length : ℤ)) ≡
          (x' : ℤ) + (((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + u1 * b ^ (ℓb - 1))).length : ℤ)) [ZMOD (M : ℤ)] :=
        hk1c.trans hk2c.symm
      rw [hDdiff_c] at e1
      set Dd := (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) with hDddef
      have e3 := Int.ModEq.add_right (-Dd) e1
      have e4 : (x : ℤ) + Dd + -Dd = (x : ℤ) := by ring
      have e5 : (x' : ℤ) + Dd + -Dd = (x' : ℤ) := by ring
      rw [e4, e5] at e3
      exact e3
    have hxxnat : x = x' := by
      have hmodeq : x % M = x' % M := by
        have h1 : ((x % M : ℕ) : ℤ) = (x : ℤ) % (M : ℤ) := by rw [Int.natCast_mod]
        have h2 : ((x' % M : ℕ) : ℤ) = (x' : ℤ) % (M : ℤ) := by rw [Int.natCast_mod]
        have h3 : (x : ℤ) % (M : ℤ) = (x' : ℤ) % (M : ℤ) := hxxeqZ
        have h4 : ((x % M : ℕ) : ℤ) = ((x' % M : ℕ) : ℤ) := by rw [h1, h2, h3]
        exact_mod_cast h4
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at hmodeq
      exact hmodeq
    exact hxx hxxnat
/-- General star cross-line separation for arbitrary x, x': reduce to x = x' case
via same-res separation (shift x' to x on side1, then apply aux with equal x). -/
lemma nc_ne_star_cross_aux2 (b M R k a0 x x' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hbk_le : b ≤ k)
    (hx : x < M) (hx' : x' < M) :
    qT b 0 M R k a0 (b ^ x * k + ((k / bPart b k - 1) / (b / bPart b k))) ≠
      qT b 0 M R k a0 (b ^ x' * k + (1 * (k / bPart b k) + (k / bPart b k - 1) / (b / bPart b k))) :=
  nc_ne_star_cross_aux b M R k a0 x x' hb hM hR hk hbk hgcd hB ha0 hbk_le hx hx'

/-- Separation by accept bit: exactly one rep accepts on the empty suffix. -/
lemma nc_ne_acc_aux (b M R k a0 res res' x x' : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hres' : res' < k) (hx : x < M) (hx' : x' < M)
    (h1 : res = a0 ∧ x = R) (h2 : ¬(res' = a0 ∧ x' = R)) :
    qT b 0 M R k a0 (b ^ x * k + res) ≠ qT b 0 M R k a0 (b ^ x' * k + res') := by
  intro heq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  have h0 := hall 0 0 (by simp)
  simp only [pow_zero, Nat.mul_one, Nat.add_zero] at h0
  rw [nc_empty_aux b M R k a0 res x hb hk hres hx, nc_empty_aux b M R k a0 res' x' hb hk hres' hx'] at h0
  exact h2 (h0.mp h1)

lemma nc_ne_acc_aux' (b M R k a0 res res' x x' : ℕ) (hb : 2 ≤ b) (hk : 0 < k)
    (hres : res < k) (hres' : res' < k) (hx : x < M) (hx' : x' < M)
    (h1 : ¬(res = a0 ∧ x = R)) (h2 : res' = a0 ∧ x' = R) :
    qT b 0 M R k a0 (b ^ x * k + res) ≠ qT b 0 M R k a0 (b ^ x' * k + res') := by
  intro heq
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  have h0 := hall 0 0 (by simp)
  simp only [pow_zero, Nat.mul_one, Nat.add_zero] at h0
  rw [nc_empty_aux b M R k a0 res x hb hk hres hx, nc_empty_aux b M R k a0 res' x' hb hk hres' hx'] at h0
  exact h1 (h0.mpr h2)

lemma nc_ne_star_cross_gen_aux (b M R k a0 x x' : ℕ) (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hbk : ¬ b ∣ k) (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hbk_le : b ≤ k) (c : ℕ) (hc1 : 1 ≤ c)
    (hcB : c + 1 ≤ bPart b k) (hcu : c * (b / bPart b k) + 1 < b)
    (hx : x < M) (hx' : x' < M) :
    qT b 0 M R k a0 (b ^ x * k + ((k / bPart b k - 1) / (b / bPart b k))) ≠
      qT b 0 M R k a0 (b ^ x' * k + (c * (k / bPart b k) + (k / bPart b k - 1) / (b / bPart b k))) := by
  intro heq
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hk_eq : k = B * K0 := hmul.symm
  have hK0pos' : 1 ≤ K0 := hK0ge
  have hβsK0 : βs < K0 := by
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  have hstar1 : (βs * b + b - 1) / k = 1 :=
    layer_star_eq_one b k hb hk hbk hgcd hB hbk_le
  have hstar0 : βs * b / k = 0 := by
    have hcross := (layer_cross_iff b k βs hb hk hbk hgcd hB).mpr rfl
    obtain ⟨h1, h2⟩ := hcross
    have : βs * b < k := h1
    exact Nat.div_eq_of_lt this
  -- big ℓ hit block for res = βs
  obtain ⟨ℓ, hℓ1, hℓ2, hℓ3⟩ := exists_large_len2 b k (M - 1) hb hk
  have hℓge1 : 1 ≤ ℓ := by omega
  obtain ⟨A, hA, hhit⟩ := hit_block_usable b M k a0 βs ℓ (M - 1)
    ((βs * b ^ ℓ + k - 1) / k) (b ^ ℓ / k - 1) hb hM hk ha0
    (by omega) (by omega) (by omega)
    (fun u hu1 hu2 => hit_interval_subset k a0 βs ℓ u hk ha0 hℓ2 hu1 hu2)
  -- choose ρ making side1 accept: (x + ρ + d) % M = R, d = ℓ - len
  have hMpos : 0 < M := by omega
  set d := ℓ - ((Nat.digits b A).length + (M - 1)) with hddef
  obtain ⟨kk, hkk⟩ := exists_add_mod_eq M (x + d) R hR
  set ρ := kk % M with hρdef
  have hρlt : ρ < M := Nat.mod_lt kk hMpos
  obtain ⟨e, u, he, hmod, hdiv, hchiu, hlen, hlo, hhi⟩ := hhit ρ hρlt
  have hdlen : ℓ - (Nat.digits b u).length = d := by rw [hlen, hddef]
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]
    exact Nat.le_mul_of_pos_left K0 hBpos
  have hβsres : βs < k := lt_of_lt_of_le hβsK0 hK0lek
  have hres2 : c * K0 + βs < k := by
    have h1 : c * K0 + βs < (c + 1) * K0 := by
      have e : (c + 1) * K0 = c * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (c + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 hcB
    rw [hk_eq]
    exact lt_of_lt_of_le h1 h2
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
  have hmem1 : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓ + e) := by
    rw [mem_main_iff b M R k a0 βs (b ^ x) ℓ e hb hk hβsres (pow_pos hb0 x) he]
    refine ⟨hmod, ?_⟩
    rw [hdiv, hchiu, hdlen]
    have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
    rw [hchix]
    have hρeq : (x + d + ρ) % M = R := by
      have h1 : (x + d + kk) % M = R := hkk
      have h2 : (x + d + ρ) % M = (x + d + kk) % M := by rw [Nat.add_mod_mod]
      omega
    have heq2 : (x + ρ + d) % M = R := by
      rw [show x + ρ + d = x + d + ρ by ring]; exact hρeq
    exact heq2
  have hmem2 := (hall ℓ e he).mp hmem1
  rw [mem_main_iff b M R k a0 (c * K0 + βs) (b ^ x') ℓ e hb hk hres2 (pow_pos hb0 x') he] at hmem2
  obtain ⟨hmod2, hacc2⟩ := hmem2
  -- mod hit also holds on side2 (difference K0*b^ℓ divisible by k since B ∣ b^ℓ)
  have hBdvd_pow : B ∣ b ^ ℓ := by
    have hpow : b ^ ℓ = b * b ^ (ℓ - 1) := by
      calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
        _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
        _ = b * b ^ (ℓ - 1) := by ring
    refine ⟨u1 * b ^ (ℓ - 1), ?_⟩
    rw [hpow, hb_eq]
    ring
  have hK0dvd : K0 * b ^ ℓ % k = 0 := by
    have h1 : k ∣ K0 * b ^ ℓ := by
      obtain ⟨t, ht⟩ := hBdvd_pow
      refine ⟨t, ?_⟩
      rw [hk_eq, ht]; ring
    exact Nat.mod_eq_zero_of_dvd h1
  have hmod2' : ((c * K0 + βs) * b ^ ℓ + e) % k = a0 := by
    have e1 : (c * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + c * (K0 * b ^ ℓ) := by ring
    have hcdvd : (c * (K0 * b ^ ℓ)) % k = 0 := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hK0dvd
      exact Nat.mod_eq_zero_of_dvd ⟨c * t, by rw [ht]; ring⟩
    rw [e1, Nat.add_mod, hcdvd, hmod, add_zero, Nat.mod_eq_of_lt ha0]
  -- local quotients: u2 = u + u1 * b^(ℓ-1)
  have hdiv2 : ((c * K0 + βs) * b ^ ℓ + e) / k = u + (c * u1) * b ^ (ℓ - 1) := by
    have e1 : (c * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + ((c * u1) * b ^ (ℓ - 1)) * k := by
      have hpow : b ^ (ℓ - 1) * b = b ^ ℓ := by
        calc b ^ (ℓ - 1) * b = b ^ ((ℓ - 1) + 1) := by rw [pow_succ]
          _ = b ^ ℓ := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      have hstep : ((c * u1) * b ^ (ℓ - 1)) * k = c * (K0 * b ^ ℓ) := by
        calc ((c * u1) * b ^ (ℓ - 1)) * k = c * ((u1 * b ^ (ℓ - 1)) * k) := by ring
          _ = c * (K0 * b ^ ℓ) := by
              congr 1
              calc (u1 * b ^ (ℓ - 1)) * k = u1 * b ^ (ℓ - 1) * k := by ring
                _ = (B * u1) * (b ^ (ℓ - 1) * K0) := by rw [hk_eq]; ring
                _ = K0 * (b ^ (ℓ - 1) * b) := by rw [hb_eq]; ring
                _ = K0 * b ^ ℓ := by rw [hpow]
      rw [show (c * K0 + βs) * b ^ ℓ + e = (βs * b ^ ℓ + e) + c * (K0 * b ^ ℓ) by ring, ← hstep]
    have hdecomp : βs * b ^ ℓ + e = k * u + a0 := by
      have h := Nat.div_add_mod (βs * b ^ ℓ + e) k
      rw [hdiv, hmod] at h
      omega
    rw [e1, hdecomp]
    rw [show k * u + a0 + ((c * u1) * b ^ (ℓ - 1)) * k = k * (u + (c * u1) * b ^ (ℓ - 1)) + a0 by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  -- chi condition on side2
  have hchix' : chi b 0 M (b ^ x') = x' := by rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hdiv2, hchix'] at hacc2
  -- padz_ℓ difference: u2 = u + u1*b^(ℓ-1); split u = lo + hi*b^(ℓ-1)
  set lo := u % b ^ (ℓ - 1) with hlodef
  set hi := u / b ^ (ℓ - 1) with hhidef
  have hℓ1 : 1 ≤ ℓ - 1 ∨ ℓ = 1 := by omega
  have hule : u < b ^ ℓ := by
    have h1 : u * k ≤ βs * b ^ ℓ + e := by
      have h := Nat.mul_div_le (βs * b ^ ℓ + e) k
      rw [hdiv, Nat.mul_comm] at h
      exact h
    have h2 : βs * b ^ ℓ + e < (βs + 1) * b ^ ℓ := by
      have e2 : (βs + 1) * b ^ ℓ = βs * b ^ ℓ + b ^ ℓ := by ring
      omega
    have h3 : (βs + 1) * b ^ ℓ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
    have h4 : u * k < b ^ ℓ * k := by
      have h3' : (βs + 1) * b ^ ℓ ≤ b ^ ℓ * k := by rw [Nat.mul_comm k (b ^ ℓ)] at h3; exact h3
      omega
    exact (Nat.mul_lt_mul_right hk).mp h4
  have hhi_lt : hi < b := by
    rw [hhidef, Nat.div_lt_iff_lt_mul (pow_pos hb0 _)]
    calc u < b ^ ℓ := hule
      _ = b * b ^ (ℓ - 1) := by
          calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
            _ = b ^ (ℓ - 1) * b := by rw [pow_succ]
            _ = b * b ^ (ℓ - 1) := by ring
  have hu_decomp : u = hi * b ^ (ℓ - 1) + lo := by
    have h := Nat.div_add_mod u (b ^ (ℓ - 1))
    rw [Nat.mul_comm] at h
    exact h.symm
  have hpowℓ : b ^ (ℓ - 1) * b = b ^ ℓ := by
    calc b ^ (ℓ - 1) * b = b ^ ((ℓ - 1) + 1) := by rw [pow_succ]
      _ = b ^ ℓ := by rw [show (ℓ - 1) + 1 = ℓ by omega]
  have hhi_g : hi ∈ layerI b k βs := by
    unfold layerI
    rw [Finset.mem_Icc]
    have hu_lo : hi * b ^ (ℓ - 1) ≤ u := Nat.div_mul_le_self u _
    have hu_hi : u < (hi + 1) * b ^ (ℓ - 1) := by
      have h2 : u < (u / b ^ (ℓ - 1) + 1) * b ^ (ℓ - 1) := by
        have hpos : 0 < b ^ (ℓ - 1) := pow_pos hb0 _
        have hdecomp := Nat.div_add_mod u (b ^ (ℓ - 1))
        have hmod := Nat.mod_lt u hpos
        have e1 : (u / b ^ (ℓ - 1) + 1) * b ^ (ℓ - 1) =
            b ^ (ℓ - 1) * (u / b ^ (ℓ - 1)) + b ^ (ℓ - 1) := by ring
        rw [e1]
        omega
      rw [← hhidef] at h2
      exact h2
    constructor
    · -- lower: βs*b/k ≤ hi.  (βs*b/k)*k ≤ βs*b, so k*(βs*b/k)*b^(ℓ-1) ≤ βs*b^ℓ ≤ k*u+a0 < k*((hi+1)*b^(ℓ-1))+k... use: if hi < βs*b/k then hi+1 ≤ βs*b/k, k*((hi+1)*b^(ℓ-1)) ≤ (βs*b/k)*k*b^(ℓ-1) ≤ βs*b^ℓ ≤ k*u+a0, but k*u+a0 < k*(hi+1)*b^(ℓ-1)+k... need a0<k slack handled: k*u+a0 ≤ k*u+(k-1) < k*(hi+1)*b^(ℓ-1)+k; and (hi+1)≤βs*b/k gives k*(hi+1)*b^(ℓ-1) ≤ βs*b^ℓ... contradiction needs strictness: k*u+a0 < k*(hi+1)*b^(ℓ-1)+k ≤ βs*b^ℓ + k... not strict enough. Use sharper: u ≤ (hi+1)*b^(ℓ-1)-1 so k*u+a0 ≤ k*(hi+1)*b^(ℓ-1)-1 < ... and k*(hi+1)*b^(ℓ-1) ≤ βs*b^ℓ gives k*u+a0 ≤ βs*b^ℓ-1, contra hlo.
      by_contra hlt
      push_neg at hlt
      have hle1 : hi + 1 ≤ βs * b / k := hlt
      have hle2 : (hi + 1) * k * b ^ (ℓ - 1) ≤ βs * b ^ ℓ := by
        calc (hi + 1) * k * b ^ (ℓ - 1) ≤ (βs * b / k) * k * b ^ (ℓ - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle1)
          _ ≤ βs * b * b ^ (ℓ - 1) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ = βs * b ^ ℓ := by rw [← hpowℓ]; ring
      have hle3 : k * u + a0 < (hi + 1) * k * b ^ (ℓ - 1) := by
        have h4 : u + 1 ≤ (hi + 1) * b ^ (ℓ - 1) := hu_hi
        have h5 : k * (u + 1) ≤ k * ((hi + 1) * b ^ (ℓ - 1)) := Nat.mul_le_mul_left k h4
        have h6 : k * (u + 1) = k * u + k := by ring
        have h7 : (hi + 1) * k * b ^ (ℓ - 1) = k * ((hi + 1) * b ^ (ℓ - 1)) := by ring
        omega
      have hcontra : k * u + a0 < βs * b ^ ℓ := lt_of_lt_of_le hle3 hle2
      exact absurd hcontra (by omega)
    · -- upper: hi ≤ (βs*b+b-1)/k. If hi > that, (hi)*k > βs*b+b-1, k*u+a0 ≥ k*hi*b^(ℓ-1) > (βs*b+b-1)*b^(ℓ-1) = βs*b^ℓ + b^ℓ - b^(ℓ-1) ≥ (βs+1)*b^ℓ - b^(ℓ-1)... need ≥(βs+1)*b^ℓ contra hhi. Sharper: k*hi ≥ βs*b+b (since hi > (βs*b+b-1)/k means hi≥(…)+1, k*hi>βs*b+b-1 so ≥βs*b+b), k*hi*b^(ℓ-1) ≥ (βs*b+b)*b^(ℓ-1) = (βs+1)*b^ℓ. And k*u+a0 ≥ k*hi*b^(ℓ-1). Contra.
      by_contra hgt
      push_neg at hgt
      have hle1 : (βs * b + b - 1) / k < hi := hgt
      have hle2 : βs * b + b ≤ hi * k := by
        have h1 : (βs * b + b - 1) / k * k ≤ βs * b + b - 1 := Nat.div_mul_le_self _ _
        have h2 : ((βs * b + b - 1) / k + 1) * k ≤ hi * k := Nat.mul_le_mul_right k hle1
        have h3 : (βs * b + b - 1) / k * k + k ≤ hi * k := by
          have e : ((βs * b + b - 1) / k + 1) * k = (βs * b + b - 1) / k * k + k := by ring
          rw [← e]
          exact h2
        have hb1 : 1 ≤ b := by omega
        have hge : βs * b + b - 1 + 1 ≤ βs * b + b := by omega
        have hle : βs * b + b - 1 + 1 ≤ hi * k := by
          have hstep : βs * b + b - 1 + 1 ≤ ((βs * b + b - 1) / k) * k + k := by
            have hdivle := Nat.div_mul_le_self (βs * b + b - 1) k
            have hmodlt : βs * b + b - 1 < (((βs * b + b - 1) / k) + 1) * k := by
              have hdecomp := Nat.div_add_mod (βs * b + b - 1) k
              have hmod := Nat.mod_lt (βs * b + b - 1) hk
              have e1 : (((βs * b + b - 1) / k) + 1) * k =
                  k * ((βs * b + b - 1) / k) + k := by ring
              omega
            have e2 : βs * b + b - 1 + 1 ≤ ((βs * b + b - 1) / k) * k + k := by
              have hcomm : ((βs * b + b - 1) / k) * k = k * ((βs * b + b - 1) / k) := by ring
              have hge1 : 1 ≤ βs * b + b := by omega
              have hlt2 : βs * b + b - 1 + 1 ≤ (((βs * b + b - 1) / k) + 1) * k := hmodlt
              have e3 : (((βs * b + b - 1) / k) + 1) * k = ((βs * b + b - 1) / k) * k + k := by ring
              omega
            exact e2
          exact le_trans hstep h3
        omega
      have hle3 : (βs + 1) * b ^ ℓ ≤ k * u + a0 := by
        calc (βs + 1) * b ^ ℓ = (βs * b + b) * b ^ (ℓ - 1) := by rw [← hpowℓ]; ring
          _ ≤ (hi * k) * b ^ (ℓ - 1) := Nat.mul_le_mul_right _ hle2
          _ = k * (hi * b ^ (ℓ - 1)) := by ring
          _ ≤ k * u + a0 := by
            have h := Nat.mul_le_mul_left k hu_lo
            omega
      exact absurd hle3 (by omega)
  -- padz_ℓ values at u and u2 = u + u1*b^(ℓ-1); split hi/lo digits
  have hcarry : hi + c * u1 < b := by
    have hhi1 : hi ≤ 1 := by
      have h1 : hi ≤ (βs * b + b - 1) / k := (Finset.mem_Icc.mp hhi_g).2
      rw [hstar1] at h1
      exact h1
    omega
  have hu2_eq : u + (c * u1) * b ^ (ℓ - 1) = (hi + c * u1) * b ^ (ℓ - 1) + lo := by
    rw [hu_decomp]; ring
  have hlo_lt : lo < b ^ (ℓ - 1) := Nat.mod_lt u (pow_pos hb0 _)
  -- D(w) := count0(w) + (ℓ - len w) in ℤ; congruent to the Nat chi-expression mod M.
  have hD : ∀ w : ℕ, w < b ^ ℓ →
      (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) % M : ℕ) : ℤ) =
        (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) % (M : ℤ) := by
    intro w hw
    have hlenle : (Nat.digits b w).length ≤ ℓ :=
      (Nat.digits_length_le_iff (by omega : 1 < b) w).mpr hw
    have hsub : (((ℓ - (Nat.digits b w).length) : ℕ) : ℤ) = (ℓ : ℤ) - ((Nat.digits b w).length : ℤ) :=
      Nat.cast_sub hlenle
    have hcast0 : ((chi b 0 M w : ℕ) : ℤ) = ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) := by
      rw [chi_def, Int.natCast_mod]
    have hleft : (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) % M : ℕ) : ℤ) =
        (((chi b 0 M w + (ℓ - (Nat.digits b w).length)) : ℕ) : ℤ) % (M : ℤ) := by
      rw [Int.natCast_mod]
    rw [hleft]
    push_cast [hsub, hcast0]
    have hcong : (((Nat.digits b w).count 0 : ℤ) % (M : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ) =
        (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ) := by
      have hmodeq : ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) ≡ ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) [ZMOD (M : ℤ)] := Int.ModEq.refl _
      have h1 : (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) ≡ ((Nat.digits b w).count 0 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨((Nat.digits b w).count 0 : ℤ) / (M : ℤ), by
          have h : (M : ℤ) * (((Nat.digits b w).count 0 : ℤ) / (M : ℤ)) + ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) =
              ((Nat.digits b w).count 0 : ℤ) := Int.mul_ediv_add_emod _ _
          omega⟩
      have h2 := Int.ModEq.add h1 hmodeq
      exact h2
    have e2 : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) - ((Nat.digits b w).length : ℤ)) =
        (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - ((Nat.digits b w).length : ℤ))) := by ring
    rw [e2]
    exact hcong
  -- βs ≥ 1 and cross inequalities (for pp_band_exists with t0 = 1)
  have hkb_gt : b < k := lt_of_le_of_ne hbk_le (fun h => hbk ⟨1, by simp [h]⟩)
  have hK0_gt_u1 : u1 < K0 := by
    have h1 : B * u1 < B * K0 := by rw [← hb_eq, ← hk_eq]; exact hkb_gt
    exact (Nat.mul_lt_mul_left hBpos).mp h1
  have hβs1 : 1 ≤ βs := by
    rw [hβsdef]
    apply (Nat.one_le_div_iff (by omega : 0 < u1)).mpr
    omega
  have hcross := (layer_cross_iff b k βs hb hk hbk hgcd hB).mpr rfl
  obtain ⟨hstep_lt, hstep_le⟩ := hcross
  obtain ⟨ℓb, hℓbt, _hℓbk, _hℓbM, hband_lo, hband_hi⟩ :=
    pp_band_exists b M k a0 βs 1 hb hM hk ha0 hβsres hβs1 (by simpa using hstep_lt) (by
      have e : (βs + 1) * b ^ 1 = βs * b + b := by simp; ring
      rw [e]; omega)
  obtain ⟨kkb, hkkb⟩ := exists_add_mod_eq M (x + 1) R hR
  obtain ⟨eb, ub, heb, hmodb, hdivb, hchib, hlenb⟩ := hband_lo (kkb % M) (Nat.mod_lt kkb hMpos)
  have hdlenb : ℓb - (Nat.digits b ub).length = 1 := by rw [hlenb]; omega
  have hub_lt : ub < b ^ (ℓb - 1) :=
    (Nat.digits_length_le_iff (by omega : 1 < b) ub).mp hlenb.le
  have hub_lt_ℓ : ub < b ^ ℓb :=
    lt_of_lt_of_le hub_lt (Nat.pow_le_pow_right hb0 (by omega))
  have hacc1b : (x + kkb % M + 1) % M = R := by
    have h2 : (x + kkb % M + 1) % M = (x + 1 + kkb % M) % M := by congr 1; ring
    rw [h2, Nat.add_mod_mod]; exact hkkb
  have hacc1b' : (x + chi b 0 M ub + (ℓb - (Nat.digits b ub).length)) % M = R := by
    rw [hchib, hdlenb]; exact hacc1b
  have hchix : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have hmem1b : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓb + eb) := by
    rw [mem_main_iff b M R k a0 βs (b ^ x) ℓb eb hb hk hβsres (pow_pos hb0 x) heb]
    refine ⟨hmodb, ?_⟩
    rw [hdivb, hchib, hdlenb, hchix]
    exact hacc1b
  have hmem2b := (hall ℓb eb heb).mp hmem1b
  rw [mem_main_iff b M R k a0 (c * K0 + βs) (b ^ x') ℓb eb hb hk hres2 (pow_pos hb0 x') heb] at hmem2b
  obtain ⟨_hmod2b, hacc2b⟩ := hmem2b
  have hpowℓ : b ^ (ℓb - 1) * b = b ^ ℓb := by
    calc b ^ (ℓb - 1) * b = b ^ ((ℓb - 1) + 1) := by rw [pow_succ]
      _ = b ^ ℓb := by rw [show (ℓb - 1) + 1 = ℓb by omega]
  have hdiv2b : ((c * K0 + βs) * b ^ ℓb + eb) / k = ub + (c * u1) * b ^ (ℓb - 1) := by
    have hstep : ((c * u1) * b ^ (ℓb - 1)) * k = c * (K0 * b ^ ℓb) := by
      calc ((c * u1) * b ^ (ℓb - 1)) * k = c * ((u1 * b ^ (ℓb - 1)) * k) := by ring
        _ = c * (K0 * b ^ ℓb) := by
            congr 1
            calc (u1 * b ^ (ℓb - 1)) * k = u1 * b ^ (ℓb - 1) * k := by ring
              _ = (B * u1) * (b ^ (ℓb - 1) * K0) := by rw [hk_eq]; ring
              _ = K0 * (b ^ (ℓb - 1) * b) := by rw [hb_eq]; ring
              _ = K0 * b ^ ℓb := by rw [hpowℓ]
    have e1 : (c * K0 + βs) * b ^ ℓb + eb = (βs * b ^ ℓb + eb) + ((c * u1) * b ^ (ℓb - 1)) * k := by
      rw [show (c * K0 + βs) * b ^ ℓb + eb = (βs * b ^ ℓb + eb) + c * (K0 * b ^ ℓb) by ring, ← hstep]
    have hdecomp : βs * b ^ ℓb + eb = k * ub + a0 := by
      have h := Nat.div_add_mod (βs * b ^ ℓb + eb) k
      rw [hdivb, hmodb] at h
      omega
    rw [e1, hdecomp]
    rw [show k * ub + a0 + ((c * u1) * b ^ (ℓb - 1)) * k = k * (ub + (c * u1) * b ^ (ℓb - 1)) + a0 by ring,
      Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  rw [hdiv2b] at hacc2b
  have hchix' : chi b 0 M (b ^ x') = x' := by rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  rw [hchix'] at hacc2b
  have hu1_lt_b : u1 < b := by
    have hu1le : u1 * 2 ≤ b := by
      calc u1 * 2 ≤ u1 * B := Nat.mul_le_mul_left u1 hB2
        _ = B * u1 := by ring
        _ = b := hb_eq.symm
    omega
  have hu2lt : ub + (c * u1) * b ^ (ℓb - 1) < b ^ ℓb := by
    have e1 : (c * u1 + 1) * b ^ (ℓb - 1) = (c * u1) * b ^ (ℓb - 1) + b ^ (ℓb - 1) := by ring
    have h2 : (c * u1 + 1) * b ^ (ℓb - 1) ≤ b * b ^ (ℓb - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : b * b ^ (ℓb - 1) = b ^ ℓb := by rw [← hpowℓ]; ring
    omega
  have hpadz_u1 : padz b (c * u1) = 0 := by
    unfold padz
    have hpos : c * u1 ≠ 0 := by
      have h1 : 0 < c * u1 := Nat.mul_pos (by omega) hu1pos
      omega
    rw [Nat.digits_of_lt b (c * u1) hpos (by omega)]
    simp [show c * u1 ≠ 0 by omega]
  have hpadz_u2 : padz b (ub + (c * u1) * b ^ (ℓb - 1)) =
      padz b (c * u1) + ((Nat.digits b ub).count 0 : ℤ) - ((Nat.digits b ub).length : ℤ) := by
    have hpos : 1 ≤ c * u1 := Nat.mul_pos (by omega) hu1pos
    have h := nc_padz_block_aux b (c * u1) ub (ℓb - 1) hb hpos hub_lt
    rwa [show (c * u1) * b ^ (ℓb - 1) + ub = ub + (c * u1) * b ^ (ℓb - 1) by ring] at h
  have hDdiff : (((Nat.digits b (ub + (c * u1) * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
        ((Nat.digits b (ub + (c * u1) * b ^ (ℓb - 1))).length : ℤ)) =
      (((Nat.digits b ub).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b ub).length : ℤ)) - 1 := by
    have e2 : padz b (ub + (c * u1) * b ^ (ℓb - 1)) = padz b ub - 1 := by
      rw [hpadz_u2, hpadz_u1]
      unfold padz
      ring
    unfold padz at e2
    linarith [e2]
  have key : ∀ w : ℕ, ∀ xx : ℕ, w < b ^ ℓb →
      ((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length)) % M = R) →
      ((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) ≡
        (R : ℤ) [ZMOD (M : ℤ)] := by
    intro w xx hw hacc
    have hlenle : (Nat.digits b w).length ≤ ℓb :=
      (Nat.digits_length_le_iff (by omega : 1 < b) w).mpr hw
    have hZ : (((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length)) % M : ℕ) : ℤ) = (R : ℤ) := by
      exact_mod_cast hacc
    rw [Int.natCast_mod] at hZ
    have e1 : ((xx + chi b 0 M w + (ℓb - (Nat.digits b w).length) : ℕ) : ℤ) =
        (xx : ℤ) + ((chi b 0 M w : ℕ) : ℤ) + ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) := by
      push_cast [Nat.cast_sub hlenle]
      ring
    rw [e1] at hZ
    have e2 : ((chi b 0 M w : ℕ) : ℤ) = (((Nat.digits b w).count 0 : ℤ)) % (M : ℤ) := by
      rw [chi_def, Int.natCast_mod]
    rw [e2] at hZ
    have hmodR : ((R : ℤ)) % (M : ℤ) = (R : ℤ) := by
      rw [← Int.natCast_mod, Nat.mod_eq_of_lt hR]
    have hcount : ((Nat.digits b w).count 0 : ℤ) ≡
        (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(((Nat.digits b w).count 0 : ℤ) / (M : ℤ)), ?_⟩
      have h : (M : ℤ) * (((Nat.digits b w).count 0 : ℤ) / (M : ℤ)) +
          ((Nat.digits b w).count 0 : ℤ) % (M : ℤ) =
          ((Nat.digits b w).count 0 : ℤ) := Int.mul_ediv_add_emod _ _
      linarith [h]
    have hsum := Int.ModEq.add (Int.ModEq.add (Int.ModEq.refl (xx : ℤ)) hcount)
      (Int.ModEq.refl ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)))
    have e3 : (xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) =
        ((xx : ℤ) + ((Nat.digits b w).count 0 : ℤ)) + ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ)) := by ring
    rw [e3]
    have hZmod : ((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) +
        ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) ≡ (R : ℤ) [ZMOD (M : ℤ)] := by
      show (((xx : ℤ) + (((Nat.digits b w).count 0 : ℤ) % (M : ℤ)) +
        ((ℓb : ℤ) - ((Nat.digits b w).length : ℤ))) % (M : ℤ)) = ((R : ℤ) % (M : ℤ))
      rw [hmodR]
      exact hZ
    exact hsum.trans hZmod
  have hk1 := key ub x hub_lt_ℓ hacc1b'
  have hk2 := key _ x' hu2lt hacc2b
  by_cases hxx : x = x'
  · subst hxx
    rw [Int.modEq_iff_dvd] at hk1 hk2
    obtain ⟨a, ha⟩ := hk1
    obtain ⟨c, hc⟩ := hk2
    have hdvd : (M : ℤ) ∣ (1 : ℤ) := by
      refine ⟨c - a, ?_⟩
      have e : (M : ℤ) * (c - a) = (M : ℤ) * c - (M : ℤ) * a := by ring
      rw [e]
      linarith [ha, hc, hDdiff]
    obtain ⟨c0, hc0⟩ := hdvd
    have hnat : M ∣ 1 := by
      refine ⟨c0.natAbs, ?_⟩
      have h1 : ((M : ℤ) * c0).natAbs = (1 : ℤ).natAbs := by rw [hc0]
      rw [Int.natAbs_mul] at h1
      simp at h1
      omega
    have hMeq1 : M = 1 := Nat.dvd_one.mp hnat
    omega
  · obtain ⟨kkc, hkkc⟩ := exists_add_mod_eq M x R hR
    obtain ⟨ec, uc, hec, hmodc, hdivc, hchic, hlenc⟩ := hband_hi (kkc % M) (Nat.mod_lt kkc hMpos)
    have hdlen_c : ℓb - (Nat.digits b uc).length = 0 := by rw [hlenc]; omega
    have huc_lt_ℓ : uc < b ^ ℓb :=
      (Nat.digits_length_le_iff (by omega : 1 < b) uc).mp (by rw [hlenc]; omega)
    have huc_ge : b ^ (ℓb - 1) ≤ uc := by
      by_contra hlt
      push_neg at hlt
      have hle : (Nat.digits b uc).length ≤ ℓb - 1 :=
        (Nat.digits_length_le_iff (by omega : 1 < b) uc).mpr hlt
      rw [hlenc] at hle
      omega
    have hacc1c : (x + chi b 0 M uc + (ℓb - (Nat.digits b uc).length)) % M = R := by
      rw [hdlen_c, hchic]
      have h3 : (x + kkc % M) % M = R := by
        have h4 : (x + kkc % M) % M = (x + kkc) % M := by rw [Nat.add_mod_mod]
        rw [h4]; exact hkkc
      simp only [Nat.add_zero] at h3 ⊢
      exact h3
    have hchixc : chi b 0 M (b ^ x) = x := by rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
    have hmem1c : inT b 0 M R k a0 ((b ^ x * k + βs) * b ^ ℓb + ec) := by
      rw [mem_main_iff b M R k a0 βs (b ^ x) ℓb ec hb hk hβsres (pow_pos hb0 x) hec]
      refine ⟨hmodc, ?_⟩
      rw [hdivc, hchixc]
      exact hacc1c
    have hmem2c := (hall ℓb ec hec).mp hmem1c
    rw [mem_main_iff b M R k a0 (c * K0 + βs) (b ^ x') ℓb ec hb hk hres2 (pow_pos hb0 x') hec] at hmem2c
    obtain ⟨_hmod2c, hacc2c⟩ := hmem2c
    have hstepc : ((c * u1) * b ^ (ℓb - 1)) * k = c * (K0 * b ^ ℓb) := by
      calc ((c * u1) * b ^ (ℓb - 1)) * k = c * ((u1 * b ^ (ℓb - 1)) * k) := by ring
        _ = c * (K0 * b ^ ℓb) := by
            congr 1
            calc (u1 * b ^ (ℓb - 1)) * k = u1 * b ^ (ℓb - 1) * k := by ring
              _ = (B * u1) * (b ^ (ℓb - 1) * K0) := by rw [hk_eq]; ring
              _ = K0 * (b ^ (ℓb - 1) * b) := by rw [hb_eq]; ring
              _ = K0 * b ^ ℓb := by rw [hpowℓ]
    have hdiv2c : ((c * K0 + βs) * b ^ ℓb + ec) / k = uc + (c * u1) * b ^ (ℓb - 1) := by
      have e1 : (c * K0 + βs) * b ^ ℓb + ec = (βs * b ^ ℓb + ec) + ((c * u1) * b ^ (ℓb - 1)) * k := by
        rw [show (c * K0 + βs) * b ^ ℓb + ec = (βs * b ^ ℓb + ec) + c * (K0 * b ^ ℓb) by ring, ← hstepc]
      have hdecomp : βs * b ^ ℓb + ec = k * uc + a0 := by
        have h := Nat.div_add_mod (βs * b ^ ℓb + ec) k
        rw [hdivc, hmodc] at h
        omega
      rw [e1, hdecomp]
      rw [show k * uc + a0 + ((c * u1) * b ^ (ℓb - 1)) * k = k * (uc + (c * u1) * b ^ (ℓb - 1)) + a0 by ring,
        Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
    rw [hdiv2c, hchix'] at hacc2c
    have htop1 : uc / b ^ (ℓb - 1) = 1 := by
      have hlt2 : uc < 2 * b ^ (ℓb - 1) := by
        have hhit_hi : k * uc + a0 < (βs + 1) * b ^ ℓb := by
          have h := Nat.div_add_mod (βs * b ^ ℓb + ec) k
          rw [hdivc, hmodc] at h
          have h2 : βs * b ^ ℓb + ec < (βs + 1) * b ^ ℓb := by
            have e2 : (βs + 1) * b ^ ℓb = βs * b ^ ℓb + b ^ ℓb := by ring
            omega
          omega
        have hcross2 : (βs + 1) * b < 2 * k := by
          have h3 : βs * b < k := hstep_lt
          have e1 : (βs + 1) * b = βs * b + b := by ring
          rw [e1]
          omega
        have h5 : (βs + 1) * b ^ ℓb < 2 * k * b ^ (ℓb - 1) := by
          calc (βs + 1) * b ^ ℓb = ((βs + 1) * b) * b ^ (ℓb - 1) := by rw [← hpowℓ]; ring
            _ < (2 * k) * b ^ (ℓb - 1) := (Nat.mul_lt_mul_right (pow_pos hb0 _)).mpr hcross2
            _ = 2 * k * b ^ (ℓb - 1) := by ring
        by_contra hge
        push_neg at hge
        have h6 : 2 * k * b ^ (ℓb - 1) ≤ k * uc + a0 := by
          have h8 := Nat.mul_le_mul_left k hge
          have e6 : k * (2 * b ^ (ℓb - 1)) = 2 * k * b ^ (ℓb - 1) := by ring
          calc 2 * k * b ^ (ℓb - 1) = 2 * k * b ^ (ℓb - 1) := rfl
            _ ≤ k * uc := by
              have h9 : (2 * k) * b ^ (ℓb - 1) ≤ k * uc := by
                have := h8
                rw [show k * (2 * b ^ (ℓb - 1)) = (2 * k) * b ^ (ℓb - 1) by ring] at this
                exact this
              calc 2 * k * b ^ (ℓb - 1) = (2 * k) * b ^ (ℓb - 1) := by ring
                _ ≤ k * uc := h9
            _ ≤ k * uc + a0 := Nat.le_add_right _ _
        omega
      have h2 : uc / b ^ (ℓb - 1) < 2 := (Nat.div_lt_iff_lt_mul (pow_pos hb0 _)).mpr hlt2
      have h3 : 1 ≤ uc / b ^ (ℓb - 1) := (Nat.one_le_div_iff (pow_pos hb0 _)).mpr huc_ge
      omega
    have huc2lt : uc + (c * u1) * b ^ (ℓb - 1) < b ^ ℓb := by
      have hdecomp : uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
        have h := Nat.div_add_mod uc (b ^ (ℓb - 1))
        rw [htop1] at h
        have e1 : (b ^ (ℓb - 1)) * 1 = b ^ (ℓb - 1) := by ring
        rw [e1] at h
        exact h.symm
      have hmod_lt : uc % b ^ (ℓb - 1) < b ^ (ℓb - 1) := Nat.mod_lt _ (pow_pos hb0 _)
      calc uc + (c * u1) * b ^ (ℓb - 1) = (1 + c * u1) * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
            linear_combination hdecomp
        _ < (1 + c * u1 + 1) * b ^ (ℓb - 1) := by
            have hpos : 0 < b ^ (ℓb - 1) := pow_pos hb0 _
            have e1 : (1 + c * u1 + 1) * b ^ (ℓb - 1) = (1 + c * u1) * b ^ (ℓb - 1) + b ^ (ℓb - 1) := by ring
            rw [e1]
            omega
        _ ≤ b * b ^ (ℓb - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ ℓb := by rw [← hpowℓ]; ring
    have hpadz_uc2 : padz b (uc + (c * u1) * b ^ (ℓb - 1)) = padz b uc := by
      have hdecomp_c : uc = 1 * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by
        have h := Nat.div_add_mod uc (b ^ (ℓb - 1))
        rw [htop1] at h
        have e1 : (b ^ (ℓb - 1)) * 1 = b ^ (ℓb - 1) := by ring
        rw [e1] at h
        have e2 : uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := h.symm
        calc uc = b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := e2
          _ = 1 * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) := by rw [Nat.one_mul]
      have hmod_lt : uc % b ^ (ℓb - 1) < b ^ (ℓb - 1) := Nat.mod_lt _ (pow_pos hb0 _)
      have h1 : padz b uc = padz b 1 + ((Nat.digits b (uc % b ^ (ℓb - 1))).count 0 : ℤ) -
          ((Nat.digits b (uc % b ^ (ℓb - 1))).length : ℤ) := by
        have h := nc_padz_block_aux b 1 (uc % b ^ (ℓb - 1)) (ℓb - 1) hb (by omega) hmod_lt
        conv_lhs => rw [hdecomp_c]
        exact h
      have h2 : padz b (uc + (c * u1) * b ^ (ℓb - 1)) =
          padz b (1 + c * u1) + ((Nat.digits b (uc % b ^ (ℓb - 1))).count 0 : ℤ) -
          ((Nat.digits b (uc % b ^ (ℓb - 1))).length : ℤ) := by
        have h := nc_padz_block_aux b (1 + c * u1) (uc % b ^ (ℓb - 1)) (ℓb - 1) hb (by omega) hmod_lt
        have e1 : (1 + c * u1) * b ^ (ℓb - 1) + uc % b ^ (ℓb - 1) = uc + (c * u1) * b ^ (ℓb - 1) := by
          linear_combination -hdecomp_c
        rwa [e1] at h
      have hpadz1 : padz b 1 = 0 := by
        unfold padz
        rw [Nat.digits_of_lt b 1 (by omega) hb]
        simp
      have hdiff : padz b (1 + c * u1) = padz b 1 := by
        have hpadz_u1p1 : padz b (c * u1 + 1) = 0 := by
          unfold padz
          rw [Nat.digits_of_lt b _ (by omega) hcu]
          simp [show c * u1 + 1 ≠ 0 by omega]
        have e : (1 + c * u1) = c * u1 + 1 := by ring
        rw [e, hpadz_u1p1, hpadz1]
      rw [h2, h1, hdiff]
    have hDdiff_c : (((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).length : ℤ)) =
        (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) := by
      have h1 : (((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).length : ℤ)) =
          padz b (uc + (c * u1) * b ^ (ℓb - 1)) + (ℓb : ℤ) - 1 := by
        unfold padz
        ring
      have h2 : (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) =
          padz b uc + (ℓb : ℤ) - 1 := by
        unfold padz
        ring
      rw [h1, h2, hpadz_uc2]
    have hk1c : (x : ℤ) + (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := key uc x huc_lt_ℓ hacc1c
    have hk2c : (x' : ℤ) + (((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).length : ℤ)) ≡ (R : ℤ) [ZMOD (M : ℤ)] := key (uc + (c * u1) * b ^ (ℓb - 1)) x' huc2lt hacc2c
    have hxxeqZ : (x : ℤ) ≡ (x' : ℤ) [ZMOD (M : ℤ)] := by
      have e1 : (x : ℤ) + (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b uc).length : ℤ)) ≡
          (x' : ℤ) + (((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).count 0 : ℤ) + (ℓb : ℤ) -
          ((Nat.digits b (uc + (c * u1) * b ^ (ℓb - 1))).length : ℤ)) [ZMOD (M : ℤ)] :=
        hk1c.trans hk2c.symm
      rw [hDdiff_c] at e1
      set Dd := (((Nat.digits b uc).count 0 : ℤ) + (ℓb : ℤ) - ((Nat.digits b uc).length : ℤ)) with hDddef
      have e3 := Int.ModEq.add_right (-Dd) e1
      have e4 : (x : ℤ) + Dd + -Dd = (x : ℤ) := by ring
      have e5 : (x' : ℤ) + Dd + -Dd = (x' : ℤ) := by ring
      rw [e4, e5] at e3
      exact e3
    have hxxnat : x = x' := by
      have hmodeq : x % M = x' % M := by
        have h1 : ((x % M : ℕ) : ℤ) = (x : ℤ) % (M : ℤ) := by rw [Int.natCast_mod]
        have h2 : ((x' % M : ℕ) : ℤ) = (x' : ℤ) % (M : ℤ) := by rw [Int.natCast_mod]
        have h3 : (x : ℤ) % (M : ℤ) = (x' : ℤ) % (M : ℤ) := hxxeqZ
        have h4 : ((x % M : ℕ) : ℤ) = ((x' % M : ℕ) : ℤ) := by rw [h1, h2, h3]
        exact_mod_cast h4
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at hmodeq
      exact hmodeq
    exact hxx hxxnat



/-- 不同 `β` 的分离（L346–361）：`β ≠ β'` 时主类与 transient 四组合的左商必不同。
结论以 `qT` 不等式写。需要：`(res, false, x)` 与 `(res', false, x')`、或 transient
`(res, true, 0)` 与任一主类、或两 transient。难度 L。
路线：大 `ℓ` 使 `b^ℓ ≥ k` 且命中段含对齐块；第一侧在命中点接受，
第二侧同接受给出 `(res'-res)b^ℓ ≡ 0 [MOD k]`，由 `gcd(K0,b)=1`
（`bPart_spec`）消去 `b^ℓ` 得 `β ≡ β'`。 -/
lemma nc_beta_separate (b M R k a0 res res' : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k)
    (hβne : res % (k / bPart b k) ≠ res' % (k / bPart b k)) :
    (∀ x x' : ℕ, x < M → x' < M →
      qT b 0 M R k a0 (b ^ x * k + res) ≠ qT b 0 M R k a0 (b ^ x' * k + res')) ∧
      (∀ x : ℕ, x < M → qT b 0 M R k a0 res ≠ qT b 0 M R k a0 (b ^ x * k + res')) ∧
      qT b 0 M R k a0 res ≠ qT b 0 M R k a0 res' := by
  have hb0 : 0 < b := by omega
  refine ⟨fun x x' hx hx' heq => ?_, fun x' hx' heq => ?_, fun heq => ?_⟩
  · -- main vs main
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
    obtain ⟨ℓ, e, u, he, hmod, hdiv, hacc⟩ :=
      main_hit_exists b M R k a0 res hb hM hR hk ha0 hres x hx
    have hmem1 : inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + e) := by
      rw [mem_main_iff b M R k a0 res (b ^ x) ℓ e hb hk hres (pow_pos hb0 x) he]
      exact ⟨hmod, by rw [hdiv]; exact hacc⟩
    have hmem2 := (hall ℓ e he).mp hmem1
    rw [mem_main_iff b M R k a0 res' (b ^ x') ℓ e hb hk hres' (pow_pos hb0 x') he] at hmem2
    exact nc_beta_cong_aux b k res res' ℓ e a0 hb hk hbk hgcd hB ha0 hres hres' hβne hmod hmem2.1
  · -- transient vs main
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
    obtain ⟨ℓ, e, u, he, hmod, hdiv, hchi⟩ :=
      transient_hit_exists b M R k a0 res hb hM hR hk ha0 hres
    have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
      rw [mem_transient_iff]
      exact ⟨hmod, by rw [hdiv]; exact hchi⟩
    have hmem2 := ((hall ℓ e he).mp hmem1)
    rw [mem_main_iff b M R k a0 res' (b ^ x') ℓ e hb hk hres' (pow_pos hb0 x') he] at hmem2
    exact nc_beta_cong_aux b k res res' ℓ e a0 hb hk hbk hgcd hB ha0 hres hres' hβne hmod hmem2.1
  · -- transient vs transient
    have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp heq
    obtain ⟨ℓ, e, u, he, hmod, hdiv, hchi⟩ :=
      transient_hit_exists b M R k a0 res hb hM hR hk ha0 hres
    have hmem1 : inT b 0 M R k a0 (res * b ^ ℓ + e) := by
      rw [mem_transient_iff]
      exact ⟨hmod, by rw [hdiv]; exact hchi⟩
    have hmem2 := (hall ℓ e he).mp hmem1
    rw [mem_transient_iff] at hmem2
    exact nc_beta_cong_aux b k res res' ℓ e a0 hb hk hbk hgcd hB ha0 hres hres' hβne hmod hmem2.1

lemma nc_window_of_qT_aux (b M R k a0 res res' x x' α α' β g : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k) (hx : x < M) (hx' : x' < M)
    (hres_eq : res = α * (k / bPart b k) + β)
    (hres'_eq : res' = α' * (k / bPart b k) + β)
    (hβ : β < k / bPart b k) (hα : α < bPart b k) (hα' : α' < bPart b k)
    (hg : g ∈ layerI b k β)
    (hqT : qT b 0 M R k a0 (b ^ x * k + res) = qT b 0 M R k a0 (b ^ x' * k + res')) :
    ((x : ℤ) + padz b (α * (b / bPart b k) + g)) % (M : ℤ) =
      ((x' : ℤ) + padz b (α' * (b / bPart b k) + g)) % (M : ℤ) := by
  have hb0 : 0 < b := by omega
  have hMpos : 0 < M := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hb_eq : b = B * u1 := (Nat.mul_div_cancel' hB).symm
  have hu1pos : 1 ≤ u1 := by
    rcases Nat.eq_zero_or_pos u1 with h0 | hpos
    · rw [h0] at hb_eq
      simp only [Nat.mul_zero] at hb_eq
      omega
    · exact hpos
  have hK0pos : 0 < K0 := by
    rcases Nat.eq_zero_or_pos K0 with h0 | hpos
    · rw [h0] at hk_eq
      simp only [Nat.mul_zero] at hk_eq
      omega
    · exact hpos
  obtain ⟨hg_lo, hg_hi⟩ := Finset.mem_Icc.mp hg
  obtain ⟨E, hElt, hEg⟩ : ∃ E : ℕ, E < b ∧ (β * b + E) / k = g := by
    by_cases hcase : g = (β * b + b - 1) / k
    · refine ⟨b - 1, by omega, ?_⟩
      have e1 : β * b + (b - 1) = β * b + b - 1 := by omega
      rw [e1, ← hcase]
    · have hlt2 : g < (β * b + b - 1) / k := by omega
      have h5 : k * g < β * b + b := by
        have h6 : k * ((β * b + b - 1) / k) + (β * b + b - 1) % k = β * b + b - 1 :=
          Nat.div_add_mod _ _
        have hmodlt : (β * b + b - 1) % k < k := Nat.mod_lt _ hk
        have h8 : g + 1 ≤ (β * b + b - 1) / k + 1 := by omega
        have h9 : (g + 1) * k ≤ ((β * b + b - 1) / k + 1) * k :=
          Nat.mul_le_mul_right k h8
        have e3 : (g + 1) * k = k * g + k := by ring
        have e4 : ((β * b + b - 1) / k + 1) * k =
            k * ((β * b + b - 1) / k) + k := by ring
        have hb1 : 1 ≤ b := by omega
        omega
      by_cases hle : β * b ≤ k * g
      · have hElt2 : k * g - β * b < b := by
          have hsub : k * g - β * b ≤ k * g := Nat.sub_le _ _
          -- k*g < β*b + b and β*b ≤ k*g give k*g - β*b < b by omega on atoms k*g, β*b
          omega
        refine ⟨k * g - β * b, hElt2, ?_⟩
        have e1 : β * b + (k * g - β * b) = k * g := by omega
        rw [e1]
        exact Nat.mul_div_cancel_left g hk
      · -- ¬(β*b ≤ k*g): then β*b/k ≥ g (otherwise k*((β*b)/k+1) ≤ β*b ≤ k*g forces ... ), so β*b/k = g with hg_lo.
        have hge : g ≤ β * b / k := by
          by_contra hcon
          have hltg : β * b / k < g := Nat.lt_of_not_ge hcon
          have hle2 : β * b / k + 1 ≤ g := by omega
          have hmul4 : k * (β * b / k + 1) ≤ k * g := Nat.mul_le_mul_left k hle2
          have hdm9 := Nat.div_add_mod (β * b) k
          have hmod9 : (β * b) % k < k := Nat.mod_lt _ hk
          have e9 : k * (β * b / k + 1) = k * (β * b / k) + k := by ring
          omega
        have heq : β * b / k = g := le_antisymm hg_lo hge
        refine ⟨0, by omega, ?_⟩
        simp only [Nat.add_zero]
        exact heq
  obtain ⟨ℓ₀, hℓ₀len, hℓ₀k, hℓ₀M⟩ := exists_large_len2 b k (M - 1) hb hk
  set ℓ := ℓ₀ + 1 with hℓdef
  have hℓ1 : 2 ≤ ℓ := by omega
  set P := b ^ (ℓ - 1) with hPdef
  have hPpos : 0 < P := pow_pos hb0 _
  have hPeq : P = b ^ ℓ₀ := by rw [hPdef, hℓdef, Nat.add_sub_cancel]
  have hpow : b ^ ℓ = b * P := by
    calc b ^ ℓ = b ^ ((ℓ - 1) + 1) := by rw [show (ℓ - 1) + 1 = ℓ by omega]
      _ = P * b := by rw [pow_succ]
      _ = b * P := by ring
  have hkP : k ≤ P := by rw [hPeq]; exact hℓ₀k
  set r := (β * b + E) % k with hrdef
  have hrlt : r < k := Nat.mod_lt _ hk
  have hβE : β * b + E = k * g + r := by
    have h := Nat.div_add_mod (β * b + E) k
    rw [hEg] at h
    omega
  set Xw := (r * P + k - 1) / k with hXwdef
  set Lenw := P / k - 1 with hLenwdef
  have hLenw : 3 * b ^ (M - 1) < Lenw := by
    rw [hLenwdef, hPeq]
    exact hℓ₀len
  obtain ⟨A, hA1, hAX, hALen, hhits⟩ :=
    aligned_block_hits_all_residues b M (M - 1) Xw Lenw hb hM (by omega) (by omega) hLenw
  set Lw := (Nat.digits b A).length + (M - 1) with hLwdef
  have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  set T : ℤ := (R : ℤ) - (x : ℤ) - padz b (α * u1 + g) - (((ℓ : ℤ) - 1) - (Lw : ℤ)) with hTdef
  set ρ := (T % (M : ℤ)).toNat with hρdef
  have hρcast : (ρ : ℤ) = T % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hMposZ))
  have hρlt : ρ < M := by
    have h1 : (ρ : ℤ) < (M : ℤ) := by
      rw [hρcast]
      exact Int.emod_lt_of_pos T hMposZ
    exact_mod_cast h1
  have hρT : (ρ : ℤ) ≡ T [ZMOD (M : ℤ)] := by
    rw [hρcast]
    exact Int.mod_modEq T (M : ℤ)
  obtain ⟨v, hvlt, hchi⟩ := hhits ρ hρlt
  set w := A * b ^ (M - 1) + v with hwdef
  have hchiw : chi b 0 M w = ρ := by rw [hwdef]; exact hchi
  have hlenw : (Nat.digits b w).length = Lw := by
    rw [hwdef, hLwdef]
    exact len_block_eq b A v (M - 1) hb hA1 hvlt
  have hXw_le : Xw ≤ w := by
    rw [hwdef]
    exact le_trans hAX (Nat.le_add_right _ _)
  have hw_hi : w < Xw + Lenw := by
    have hlt : w < (A + 1) * b ^ (M - 1) := by
      rw [hwdef]
      have e1 : (A + 1) * b ^ (M - 1) = A * b ^ (M - 1) + b ^ (M - 1) := by ring
      rw [e1]
      exact Nat.add_lt_add_left hvlt _
    exact lt_of_lt_of_le hlt hALen
  have hkP' : k ≤ b ^ (ℓ - 1) := by rw [← hPdef]; exact hkP
  have hXw1 : (r * b ^ (ℓ - 1) + k - 1) / k ≤ w := by
    rw [← hPdef]
    exact hXw_le
  have hXw2 : w < (r * b ^ (ℓ - 1) + k - 1) / k + (b ^ (ℓ - 1) / k - 1) := by
    rw [← hPdef]
    exact hw_hi
  obtain ⟨hle, hlt⟩ := hit_interval_subset k a0 r (ℓ - 1) w hk ha0 hkP' hXw1 hXw2
  have hle' : r * P ≤ k * w + a0 := by
    rw [← hPdef] at hle
    exact hle
  have hlt' : k * w + a0 < (r + 1) * P := by
    rw [← hPdef] at hlt
    exact hlt
  set e0 := k * w + a0 - r * P with he0def
  have he0lt : e0 < P := by
    have hrP1 : (r + 1) * P = r * P + P := by ring
    omega
  have hrPe0 : r * P + e0 = k * w + a0 := by omega
  have hwfloor : (r * P + e0) / k = w := by
    rw [hrPe0, Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  have hw_lt : w < P := by
    have h1 : (r * P + e0) / k < P := by
      rw [Nat.div_lt_iff_lt_mul hk]
      have h2a : r * P ≤ (k - 1) * P := Nat.mul_le_mul_right P (by omega)
      have h2b : (k - 1) * P + P = k * P := by
        calc (k - 1) * P + P = ((k - 1) + 1) * P := by ring
          _ = k * P := by rw [Nat.sub_add_cancel hk]
      have h3 : r * P + e0 < (k - 1) * P + P := Nat.add_lt_add_of_le_of_lt h2a he0lt
      calc r * P + e0 < (k - 1) * P + P := h3
        _ = k * P := h2b
        _ = P * k := by ring
    rwa [hwfloor] at h1
  have he_lt : E * P + e0 < b ^ ℓ := by
    have h1 : E * P + e0 < (E + 1) * P := by
      have e1 : (E + 1) * P = E * P + P := by ring
      rw [e1]
      exact Nat.add_lt_add_left he0lt _
    have h2 : (E + 1) * P ≤ b * P := Nat.mul_le_mul_right P (by omega)
    calc E * P + e0 < (E + 1) * P := h1
      _ ≤ b * P := h2
      _ = b ^ ℓ := hpow.symm
  have hβe_eq : β * b ^ ℓ + (E * P + e0) = k * (g * P + w) + a0 := by
    have step1 : β * b ^ ℓ + (E * P + e0) = (β * b + E) * P + e0 := by
      have h1 : β * b ^ ℓ = β * b * P := by rw [hpow]; ring
      rw [h1]; ring
    rw [step1, hβE]
    calc (k * g + r) * P + e0 = k * (g * P) + (r * P + e0) := by ring
      _ = k * (g * P + w) + a0 := by rw [hrPe0]; ring
  have hβquot : (β * b ^ ℓ + (E * P + e0)) / k = g * P + w := by
    rw [hβe_eq, Nat.mul_add_div hk, Nat.div_eq_of_lt ha0, add_zero]
  have hβmod : (β * b ^ ℓ + (E * P + e0)) % k = a0 := by
    rw [hβe_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha0]
  have hfloor : res * b ^ ℓ + (E * P + e0) =
      k * (α * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + (E * P + e0)) / k) +
        (β * b ^ ℓ + (E * P + e0)) % k := by
    rw [hres_eq]
    exact nc_floor_pow_aux b k B K0 u1 α β ℓ (E * P + e0) hBpos hk_eq hb_eq hα hβ (by omega) he_lt
  have hfloor' : res' * b ^ ℓ + (E * P + e0) =
      k * (α' * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + (E * P + e0)) / k) +
        (β * b ^ ℓ + (E * P + e0)) % k := by
    rw [hres'_eq]
    exact nc_floor_pow_aux b k B K0 u1 α' β ℓ (E * P + e0) hBpos hk_eq hb_eq hα' hβ (by omega) he_lt
  have hmodres : (res * b ^ ℓ + (E * P + e0)) % k = a0 := by
    have h5 : (res * b ^ ℓ + (E * P + e0)) % k = (β * b ^ ℓ + (E * P + e0)) % k := by
      rw [hfloor, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
    rw [h5, hβmod]
  have hu_eq0 : (res * b ^ ℓ + (E * P + e0)) / k =
      α * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + (E * P + e0)) / k := by
    rw [hfloor, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), add_zero]
  have hu'_eq0 : (res' * b ^ ℓ + (E * P + e0)) / k =
      α' * u1 * b ^ (ℓ - 1) + (β * b ^ ℓ + (E * P + e0)) / k := by
    rw [hfloor', Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), add_zero]
  have hu_form : (res * b ^ ℓ + (E * P + e0)) / k = (α * u1 + g) * P + w := by
    have hPeq2 : b ^ (ℓ - 1) = P := hPdef.symm
    rw [hu_eq0, hPeq2, hβquot]; ring
  have hu'_form : (res' * b ^ ℓ + (E * P + e0)) / k = (α' * u1 + g) * P + w := by
    have hPeq2 : b ^ (ℓ - 1) = P := hPdef.symm
    rw [hu'_eq0, hPeq2, hβquot]; ring
  have hgen : ∀ q0 : ℕ, (((Nat.digits b (q0 * P + w)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b (q0 * P + w)).length : ℤ)) =
      padz b q0 + (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) -
        ((Nat.digits b w).length : ℤ)) := by
    intro q0
    by_cases hq0 : q0 = 0
    · subst hq0
      simp only [Nat.zero_mul, Nat.zero_add]
      have hpadz0 : padz b 0 = 1 := nc_padz_zero b hb
      have hD0 : (((Nat.digits b w).count 0 : ℤ) + (ℓ : ℤ) -
          ((Nat.digits b w).length : ℤ)) = padz b w + (ℓ : ℤ) - 1 := by
        unfold padz; ring
      rw [hpadz0]
      linarith [hD0]
    · have hq0pos : 1 ≤ q0 := by omega
      have hwlt : w < b ^ (ℓ - 1) := hw_lt
      have h := nc_padz_block_aux b q0 w (ℓ - 1) hb hq0pos hwlt
      have e1 : (((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).count 0 : ℤ) + (ℓ : ℤ) -
            ((Nat.digits b (q0 * b ^ (ℓ - 1) + w)).length : ℤ)) =
          padz b (q0 * b ^ (ℓ - 1) + w) + (ℓ : ℤ) - 1 := by
        unfold padz; ring
      rw [← hPdef] at h
      rw [← hPdef] at e1
      rw [e1, h]
      unfold padz
      ring
  have hlen_u : (Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).length ≤ ℓ := by
    have hu_lt : (res * b ^ ℓ + (E * P + e0)) / k < b ^ ℓ := by
      rw [Nat.div_lt_iff_lt_mul hk]
      calc res * b ^ ℓ + (E * P + e0) < res * b ^ ℓ + b ^ ℓ :=
            Nat.add_lt_add_left he_lt _
        _ = (res + 1) * b ^ ℓ := by ring
        _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ ℓ * k := by ring
    exact (Nat.digits_length_le_iff (by omega : 1 < b) _).mpr hu_lt
  have hlen_u' : (Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).length ≤ ℓ := by
    have hu_lt : (res' * b ^ ℓ + (E * P + e0)) / k < b ^ ℓ := by
      rw [Nat.div_lt_iff_lt_mul hk]
      calc res' * b ^ ℓ + (E * P + e0) < res' * b ^ ℓ + b ^ ℓ :=
            Nat.add_lt_add_left he_lt _
        _ = (res' + 1) * b ^ ℓ := by ring
        _ ≤ k * b ^ ℓ := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ ℓ * k := by ring
    exact (Nat.digits_length_le_iff (by omega : 1 < b) _).mpr hu_lt
  have hchix : chi b 0 M (b ^ x) = x := by
    rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
  have hchix' : chi b 0 M (b ^ x') = x' := by
    rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
  have hcount : ((Nat.digits b w).count 0 : ℤ) ≡ (ρ : ℤ) [ZMOD (M : ℤ)] := by
    have h1 := nc_chi_mod_count_aux b M w
    rw [hchiw] at h1
    exact h1.symm
  have hcountT : ((Nat.digits b w).count 0 : ℤ) ≡ T [ZMOD (M : ℤ)] :=
    hcount.trans hρT
  have h1Z : (x : ℤ) + (((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) +
        (ℓ : ℤ) - ((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).length : ℤ)) ≡
      (R : ℤ) [ZMOD (M : ℤ)] := by
    have hDu := hgen (α * u1 + g)
    rw [← hu_form] at hDu
    have hlenwZ : ((Nat.digits b w).length : ℤ) = (Lw : ℤ) := by exact_mod_cast hlenw
    rw [hDu, hlenwZ]
    have hsum2 : ((x : ℤ) + padz b (α * u1 + g)) +
        (((Nat.digits b w).count 0 : ℤ) + (((ℓ : ℤ) - 1) - (Lw : ℤ))) ≡
        ((x : ℤ) + padz b (α * u1 + g)) + (T + (((ℓ : ℤ) - 1) - (Lw : ℤ))) [ZMOD (M : ℤ)] :=
      Int.ModEq.add (Int.ModEq.refl _) (Int.ModEq.add_right _ hcountT)
    have e1 : (x : ℤ) + (padz b (α * u1 + g) +
        (((Nat.digits b w).count 0 : ℤ) + ((ℓ : ℤ) - 1) - (Lw : ℤ))) =
        ((x : ℤ) + padz b (α * u1 + g)) +
        (((Nat.digits b w).count 0 : ℤ) + (((ℓ : ℤ) - 1) - (Lw : ℤ))) := by ring
    have e2 : ((x : ℤ) + padz b (α * u1 + g)) + (T + (((ℓ : ℤ) - 1) - (Lw : ℤ))) = (R : ℤ) := by
      rw [hTdef]; ring
    rw [e1]
    rwa [e2] at hsum2
  have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hqT
  have hmem1 : inT b 0 M R k a0 ((b ^ x * k + res) * b ^ ℓ + (E * P + e0)) := by
    rw [mem_main_iff b M R k a0 res (b ^ x) ℓ (E * P + e0) hb hk hres (pow_pos hb0 x) he_lt]
    refine ⟨hmodres, ?_⟩
    apply (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M (b ^ x))
      ((res * b ^ ℓ + (E * P + e0)) / k) hb hR hlen_u).mpr
    rw [hchix]
    exact h1Z
  have hmem2 := (hall ℓ (E * P + e0) he_lt).mp hmem1
  have hmem2' := (mem_main_iff b M R k a0 res' (b ^ x') ℓ (E * P + e0) hb hk hres'
    (pow_pos hb0 x') he_lt).mp hmem2
  have h2Z : (x' : ℤ) + (((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) +
        (ℓ : ℤ) - ((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).length : ℤ)) ≡
      (R : ℤ) [ZMOD (M : ℤ)] := by
    have h := (nc_sum_mod_iff_aux b M R ℓ (chi b 0 M (b ^ x'))
      ((res' * b ^ ℓ + (E * P + e0)) / k) hb hR hlen_u').mp hmem2'.2
    rw [hchix'] at h
    exact h
  have hdiff : (((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).length : ℤ)) -
      (((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) + (ℓ : ℤ) -
        ((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).length : ℤ)) =
      padz b (α * u1 + g) - padz b (α' * u1 + g) := by
    have h := nc_padz_ell_diff_aux b (α * u1 + g) (α' * u1 + g) w ℓ hb (by omega) hw_lt
    rw [← hPdef] at h
    rwa [← hu_form, ← hu'_form] at h
  have hgoal : ((x : ℤ) + padz b (α * u1 + g)) ≡ ((x' : ℤ) + padz b (α' * u1 + g))
      [ZMOD (M : ℤ)] := by
    have hsub := Int.ModEq.sub h1Z h2Z
    have e1 : ((x : ℤ) + (((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) +
          (ℓ : ℤ) - ((Nat.digits b ((res * b ^ ℓ + (E * P + e0)) / k)).length : ℤ))) -
        ((x' : ℤ) + (((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).count 0 : ℤ) +
          (ℓ : ℤ) - ((Nat.digits b ((res' * b ^ ℓ + (E * P + e0)) / k)).length : ℤ))) =
        ((x : ℤ) + padz b (α * u1 + g)) - ((x' : ℤ) + padz b (α' * u1 + g)) := by
      linarith [hdiff]
    rw [e1] at hsub
    simp only [sub_self] at hsub
    have h4 := Int.ModEq.add_right ((x' : ℤ) + padz b (α' * u1 + g)) hsub
    have e2 : (((x : ℤ) + padz b (α * u1 + g)) - ((x' : ℤ) + padz b (α' * u1 + g))) +
        ((x' : ℤ) + padz b (α' * u1 + g)) = (x : ℤ) + padz b (α * u1 + g) := by ring
    rw [e2, zero_add] at h4
    exact h4
  exact hgoal

lemma nc_window_eq_iff_qT_eq_main (b M R k a0 res res' x x' α α' β β' : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (hres : res < k) (hres' : res' < k) (hx : x < M) (hx' : x' < M)
    (hres_eq : res = α * (k / bPart b k) + β)
    (hres'_eq : res' = α' * (k / bPart b k) + β')
    (hβ : β < k / bPart b k) (hβ' : β' < k / bPart b k)
    (hα : α < bPart b k) (hα' : α' < bPart b k) :
    qT b 0 M R k a0 (b ^ x * k + res) = qT b 0 M R k a0 (b ^ x' * k + res') ↔
      (β = β' ∧
        (∀ g ∈ layerI b k β,
          ((x : ℤ) + padz b (α * (b / bPart b k) + g)) % (M : ℤ) =
            ((x' : ℤ) + padz b (α' * (b / bPart b k) + g)) % (M : ℤ)) ∧
        ((res = a0 ∧ x = R) ↔ (res' = a0 ∧ x' = R))) := by
  have hb0 : 0 < b := by omega
  constructor
  · intro hqT
    have hβeq : β = β' := by
      by_contra hne
      have hmod1 : res % (k / bPart b k) = β := by
        rw [hres_eq, Nat.add_comm (α * (k / bPart b k)) β, mul_comm α (k / bPart b k),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
      have hmod2 : res' % (k / bPart b k) = β' := by
        rw [hres'_eq, Nat.add_comm (α' * (k / bPart b k)) β', mul_comm α' (k / bPart b k),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ']
      have hβne : res % (k / bPart b k) ≠ res' % (k / bPart b k) := by
        rw [hmod1, hmod2]; exact hne
      exact (nc_beta_separate b M R k a0 res res' hb hM hR hk hbk hgcd hB ha0 hres hres'
        hβne).1 x x' hx hx' hqT
    subst hβeq
    refine ⟨rfl, ?_, ?_⟩
    · intro g hg
      exact nc_window_of_qT_aux b M R k a0 res res' x x' α α' β g hb hM hR hk hbk hgcd hB
        ha0 hres hres' hx hx' hres_eq hres'_eq hβ hα hα' hg hqT
    · have hall := (qT_eq_iff b 0 M R k a0 _ _ hb).mp hqT 0 0 (by simp)
      simp only [pow_zero, Nat.mul_one, Nat.add_zero] at hall
      rw [nc_empty_aux b M R k a0 res x hb hk hres hx,
        nc_empty_aux b M R k a0 res' x' hb hk hres' hx'] at hall
      exact hall
  · rintro ⟨hβeq, hwin, hacc⟩
    subst hβeq
    rw [qT_eq_iff b 0 M R k a0 _ _ hb]
    intro ℓ e he
    rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
    · subst hℓ0
      have he0 : e = 0 := by simpa using he
      subst he0
      simp only [pow_zero, Nat.mul_one, Nat.add_zero]
      rw [nc_empty_aux b M R k a0 res x hb hk hres hx,
        nc_empty_aux b M R k a0 res' x' hb hk hres' hx']
      exact hacc
    · have hchix : chi b 0 M (b ^ x) = x := by
        rw [chi_pow_digit b M x hb, Nat.mod_eq_of_lt hx]
      have hchix' : chi b 0 M (b ^ x') = x' := by
        rw [chi_pow_digit b M x' hb, Nat.mod_eq_of_lt hx']
      exact nc_mem_of_window_aux b M R k a0 res res' (b ^ x) (b ^ x') α α' β ℓ e hb hM hR hk
        hbk hgcd hB ha0 hres hres' (pow_pos hb0 x) (pow_pos hb0 x') hℓpos he hres_eq
        hres'_eq hβ hα hα' (fun g hg => by rw [hchix, hchix']; exact hwin g hg)

/-- 命题 3.2（主类计数，L382–417）：主类总数
`= M*(K0+1) + E_β`，其中 `E_β = [β0 ≠ β*] + [β0 = β* ∧ α0 ≥ 1 ∧ B ≥ 3]`，
`a0 = α0*K0 + β0`。以 `Set.range qT` 的基数下界加 `Finset` 分层计数写。
难度 L。路线：逐层计数窗口标签 `(β, W, acc)` 的像（`nc_window_eq_iff_qT_eq_main`）；
非跨零层用 `nc_padz_layer_const`（常值 `0`，一位）；
跨零层 `L ≥ 2` 时 `I_{β*} = {0,1}`（`layer_star_eq_one`），差分走
`nc_padz_one_digit_diff`（引理 3.1a）。 -/
lemma nc_main_count (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    M * (k / bPart b k + 1) +
        (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
          then 1 else 0) ≤
      Nat.card (Set.range (qT b 0 M R k a0)) := by
  have hb0 : 0 < b := by omega
  set B := bPart b k with hBdef
  set K0 := k / B with hK0def
  set u1 := b / B with hu1def
  set βs := (K0 - 1) / u1 with hβsdef
  have hβs_eq : βs = (k / bPart b k - 1) / (b / bPart b k) := by
    rw [hβsdef, hK0def, hu1def, hBdef]
  obtain ⟨hB2, hBlt, hBleK, hK0ge, hmul⟩ := bPart_basic b k hb hk hbk hgcd hB
  have hBpos : 0 < B := by omega
  have hK0pos : 0 < K0 := by omega
  have hk_eq : k = B * K0 := hmul.symm
  have hK0lek : K0 ≤ k := by
    rw [hk_eq]; exact Nat.le_mul_of_pos_left K0 hBpos
  have hbk_le : b ≤ k := by
    by_cases hle : b ≤ k
    · exact hle
    · exfalso
      have hlen1 : (Nat.digits b k).length ≤ 1 :=
        (Nat.digits_length_le_iff (show 1 < b by omega) k).mpr (by simp; omega)
      omega
  have hβsK0 : βs < K0 := by
    have hu1pos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
    have h1 : βs * u1 ≤ K0 - 1 := Nat.div_mul_le_self (K0 - 1) u1
    have h2 : βs ≤ βs * u1 := Nat.le_mul_of_pos_right βs (by omega)
    omega
  have hK0posB : 0 < K0 := hK0pos
  -- layer representatives
  set α1 : ℕ := if α0 = 1 then 0 else 1 with hα1def
  have hα1B : α1 < B := by
    rw [hα1def]; split_ifs <;> omega
  have hα1ne : α1 ≠ α0 := by
    rw [hα1def]; split_ifs with h <;> omega
  set astar : ℕ := if α0 = 1 ∧ 3 ≤ B then 2 else 1 with hastardef
  have hastarB : astar + 1 ≤ B := by
    rw [hastardef]; split_ifs with h
    · omega
    · omega
  have hstarcond : astar ≠ α0 ∨ ¬(α0 = 1 ∧ 3 ≤ B) := by
    rw [hastardef]
    by_cases hcond : α0 = 1 ∧ 3 ≤ B
    · rw [if_pos hcond]
      left; omega
    · rw [if_neg hcond]
      right
      intro hle
      exact hcond hle
  -- res of a layer rep: β < K0, α < B ⟹ α*K0+β < k, (α*K0+β)%K0 = β
  have hres_lt : ∀ α β : ℕ, α < B → β < K0 → α * K0 + β < k := by
    intro α β hα hβ
    have h1 : α * K0 + β < (α + 1) * K0 := by
      have e : (α + 1) * K0 = α * K0 + K0 := by ring
      rw [e]; omega
    have h2 : (α + 1) * K0 ≤ B * K0 := Nat.mul_le_mul_right K0 (by omega)
    rw [hk_eq]; exact lt_of_lt_of_le h1 h2
  have hres_mod : ∀ α β : ℕ, β < K0 → (α * K0 + β) % K0 = β := by
    intro α β hβ
    rw [show α * K0 + β = β + K0 * α by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  -- Finiteness of range (bp pattern, via nc_piZ_cases)
  have hfin : Finite (Set.range (qT b 0 M R k a0)) := by
    have hsub : Set.range (qT b 0 M R k a0) ⊆
        Set.range (fun i : Fin k => qT b 0 M R k a0 i.val) ∪
          Set.range (fun p : Fin k × Fin M => qT b 0 M R k a0 (b ^ p.2.val * k + p.1.val)) := by
      rintro _ ⟨N, rfl⟩
      rcases nc_piZ_cases b M k N hk (by omega) with ⟨res, x, hres, hx, hpi⟩ | ⟨res, hres, hpi⟩
      · right
        refine ⟨⟨⟨res, hres⟩, ⟨x, hx⟩⟩, ?_⟩
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0
          (by rw [piZ_main_rep b M k res x hb hk hres hx, hpi])
      · left
        refine ⟨⟨res, hres⟩, ?_⟩
        have hpi2 : piZ b M k res = (res, true, 0) := (bp_piZ_reachable b M k res 0 hb hk hres (by omega)).2
        exact qT_eq_of_piZ_eq b M R k a0 _ _ hb hk ha0 (by rw [hpi2, hpi])
    exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub
  haveI : Finite (Set.range (qT b 0 M R k a0)) := hfin
  -- Family 1 reps: (β, v) ↦ res(β,v)
  set res1 : Fin K0 × Fin M → ℕ := fun p =>
    if p.1.val = βs then βs
    else if p.1.val = β0 then α1 * K0 + β0
    else 1 * K0 + p.1.val with hres1def
  set F1 : Fin K0 × Fin M → Set.range (qT b 0 M R k a0) := fun p =>
    ⟨qT b 0 M R k a0 (b ^ p.2.val * k + res1 p), ⟨b ^ p.2.val * k + res1 p, rfl⟩⟩ with hF1def
  have hres1_lt : ∀ p : Fin K0 × Fin M, res1 p < k := by
    intro p
    rw [hres1def]; simp only
    by_cases h1 : p.1.val = βs
    · rw [if_pos h1]
      have hβslt : βs < K0 := hβsK0
      exact lt_of_lt_of_le hβslt hK0lek
    · rw [if_neg h1]
      by_cases h2 : p.1.val = β0
      · rw [if_pos h2]; exact hres_lt α1 β0 hα1B hβ0
      · rw [if_neg h2]; exact hres_lt 1 p.1.val (by omega) p.1.isLt
  have hres1_mod : ∀ p : Fin K0 × Fin M, (res1 p) % K0 = p.1.val := by
    intro p
    rw [hres1def]; simp only
    by_cases h1 : p.1.val = βs
    · rw [if_pos h1, ← h1, Nat.mod_eq_of_lt p.1.isLt]
    · rw [if_neg h1]
      by_cases h2 : p.1.val = β0
      · rw [if_pos h2, hres_mod α1 β0 hβ0, h2]
      · rw [if_neg h2, hres_mod 1 p.1.val p.1.isLt]
  have hF1inj : Function.Injective F1 := by
    intro p p' hpp
    have heq : qT b 0 M R k a0 (b ^ p.2.val * k + res1 p) =
        qT b 0 M R k a0 (b ^ p'.2.val * k + res1 p') := congrArg Subtype.val hpp
    by_contra hne
    have hβeq : p.1.val = p'.1.val := by
      by_contra hβne
      have hmodne : (res1 p) % (k / bPart b k) ≠ (res1 p') % (k / bPart b k) := by
        have e1 : (res1 p) % (k / bPart b k) = p.1.val := hres1_mod p
        have e2 : (res1 p') % (k / bPart b k) = p'.1.val := hres1_mod p'
        rw [e1, e2]; exact hβne
      exact (nc_beta_separate b M R k a0 (res1 p) (res1 p') hb hM hR hk hbk hgcd hB ha0
        (hres1_lt p) (hres1_lt p') hmodne).1 p.2.val p'.2.val p.2.isLt p'.2.isLt heq
    have hreseq : res1 p = res1 p' := by
      rw [hres1def]; simp only
      by_cases h1 : p.1.val = βs
      · rw [if_pos h1, if_pos (hβeq.symm.trans h1)]
      · rw [if_neg h1, if_neg (fun he => h1 (hβeq.trans he))]
        by_cases h2 : p.1.val = β0
        · rw [if_pos h2, if_pos (hβeq.symm.trans h2)]
        · rw [if_neg h2, if_neg (fun he => h2 (hβeq.trans he)), hβeq]
    have hveq : p.2.val = p'.2.val := by
      by_contra hvne
      rw [hreseq] at heq
      exact nc_ne_sameres_aux b M R k a0 (res1 p') p.2.val p'.2.val hb hM hR hk ha0
        (hres1_lt p') p.2.isLt p'.2.isLt hvne heq
    exact hne (Prod.ext (Fin.ext hβeq) (Fin.ext hveq))
  have hcard1 : Nat.card (Fin K0 × Fin M) ≤ Nat.card (Set.range (qT b 0 M R k a0)) :=
    Nat.card_le_card_of_injective F1 hF1inj
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard1
  -- Disjointness helpers for extra reps
  -- (a) qT equality would force β equality (via nc_beta_separate)
  have hbeta_eq_of_eq : ∀ (r1 r2 : ℕ) (v1 v2 : ℕ), r1 < k → r2 < k → v1 < M → v2 < M →
      r1 % K0 ≠ r2 % K0 →
      qT b 0 M R k a0 (b ^ v1 * k + r1) ≠ qT b 0 M R k a0 (b ^ v2 * k + r2) := by
    intro r1 r2 v1 v2 hr1 hr2 hv1 hv2 hne
    exact (nc_beta_separate b M R k a0 r1 r2 hb hM hR hk hbk hgcd hB ha0 hr1 hr2 hne).1 v1 v2 hv1 hv2
  -- Case split on β0 vs βs and star-extra condition
  by_cases hβ0s : β0 = βs
  · -- β0 = βs: Eβ term1 = 0; term2 = 1 iff 1 ≤ α0 ∧ 3 ≤ B
    -- star s1 family: (astar, v), v ∈ Fin M. Disjoint from F1 (star line βs vs astar line) and internally distinct.
    set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
    have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
    set FS : Fin M → Set.range (qT b 0 M R k a0) := fun v =>
      ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v), ⟨b ^ v.val * k + resS v, rfl⟩⟩ with hFSdef
    have hresS_mod : (resS ⟨0, by omega⟩) % K0 = βs := hres_mod astar βs hβsK0
    -- F1 ∪ FS disjoint images: prove via sum-type injective into range
    set G : (Fin K0 × Fin M) ⊕ Fin M → Set.range (qT b 0 M R k a0) := fun q =>
      Sum.elim F1 FS q with hGdef
    have hGinj : Function.Injective G := by
      intro q q' hqq
      have heq : G q = G q' := hqq
      cases q with
      | inl p =>
        cases q' with
        | inl p' =>
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl] at h
          have hp : F1 p = F1 p' := Subtype.ext h
          simp [hF1inj hp]
        | inr v =>
          exfalso
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
          -- h : qT (b^p.2*k + res1 p) = qT (b^v*k + resS v)
          by_cases hpβ : p.1.val = βs
          · -- star s0 line vs star astar line: cross separation (c = astar)
            have hres1p : res1 p = βs := by
              rw [hres1def]; simp only; rw [if_pos hpβ]
            rw [hres1p] at h
            simp only [hresSdef] at h
            have hcu : astar * u1 + 1 < b := by
              have hb_eq2 : b = B * u1 := (Nat.mul_div_cancel' hB).symm
              have h1 : astar * u1 + 1 ≤ (B - 1) * u1 + 1 := by
                have h2 : astar ≤ B - 1 := by omega
                have h3 := Nat.mul_le_mul_right u1 h2
                omega
              have h2 : (B - 1) * u1 + u1 = b := by
                have hB1 : B = (B - 1) + 1 := by omega
                calc (B - 1) * u1 + u1 = ((B - 1) + 1) * u1 := by ring
                  _ = B * u1 := by rw [← hB1]
                  _ = b := hb_eq2.symm
              have hu1ge2 : 2 ≤ u1 := by
                by_contra hlt
                push_neg at hlt
                have hu1eq : u1 = 1 := by
                  have hpos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
                  omega
                rw [hu1eq] at hb_eq2
                simp at hb_eq2
                omega
              omega
            have hcross : qT b 0 M R k a0 (b ^ p.2.val * k + βs) ≠
                qT b 0 M R k a0 (b ^ v.val * k + (astar * K0 + βs)) :=
              nc_ne_star_cross_gen_aux b M R k a0 p.2.val v.val hb hM hR hk hbk hgcd hB ha0
                hbk_le astar (by rw [hastardef]; split_ifs <;> omega) (by omega) hcu p.2.isLt v.isLt
            exact hcross h
          · -- cross-β: res1 p %K0 = p.1 ≠ βs = resS %K0
            have hne : (res1 p) % K0 ≠ (resS v) % K0 := by
              rw [hres1_mod p, hres_mod astar βs hβsK0]; exact hpβ
            have hne' : (res1 p) % (k / bPart b k) ≠ (resS v) % (k / bPart b k) := hne
            exact hbeta_eq_of_eq (res1 p) (resS v) p.2.val v.val (hres1_lt p) (hresS_lt v)
              p.2.isLt v.isLt hne' h
      | inr v =>
        cases q' with
        | inl p =>
          exfalso
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
          by_cases hpβ : p.1.val = βs
          · have hres1p : res1 p = βs := by
              rw [hres1def]; simp only; rw [if_pos hpβ]
            rw [hres1p] at h
            simp only [hresSdef] at h
            have hcu : astar * u1 + 1 < b := by
              have hb_eq2 : b = B * u1 := (Nat.mul_div_cancel' hB).symm
              have h1 : astar * u1 + 1 ≤ (B - 1) * u1 + 1 := by
                have h2 : astar ≤ B - 1 := by omega
                have h3 := Nat.mul_le_mul_right u1 h2
                omega
              have h2 : (B - 1) * u1 + u1 = b := by
                have hB1 : B = (B - 1) + 1 := by omega
                calc (B - 1) * u1 + u1 = ((B - 1) + 1) * u1 := by ring
                  _ = B * u1 := by rw [← hB1]
                  _ = b := hb_eq2.symm
              have hu1ge2 : 2 ≤ u1 := by
                by_contra hlt
                push_neg at hlt
                have hu1eq : u1 = 1 := by
                  have hpos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
                  omega
                rw [hu1eq] at hb_eq2
                simp at hb_eq2
                omega
              omega
            have hcross : qT b 0 M R k a0 (b ^ p.2.val * k + βs) ≠
                qT b 0 M R k a0 (b ^ v.val * k + (astar * K0 + βs)) :=
              nc_ne_star_cross_gen_aux b M R k a0 p.2.val v.val hb hM hR hk hbk hgcd hB ha0
                hbk_le astar (by rw [hastardef]; split_ifs <;> omega) (by omega) hcu p.2.isLt v.isLt
            exact hcross h.symm
          · have hne : (resS v) % K0 ≠ (res1 p) % K0 := by
              rw [hres1_mod p, hres_mod astar βs hβsK0]; exact fun h => hpβ h.symm
            exact hbeta_eq_of_eq (resS v) (res1 p) v.val p.2.val (hresS_lt v) (hres1_lt p)
              v.isLt p.2.isLt hne h
        | inr v' =>
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inr, hFSdef] at h
          by_contra hne
          have hvne : v.val ≠ v'.val := fun he => hne (by simp [Fin.ext he])
          exact nc_ne_sameres_aux b M R k a0 (resS v') v.val v'.val hb hM hR hk ha0
            (hresS_lt v') v.isLt v'.isLt hvne h
    have hcardG : Nat.card ((Fin K0 × Fin M) ⊕ Fin M) ≤ Nat.card (Set.range (qT b 0 M R k a0)) :=
      Nat.card_le_card_of_injective G hGinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcardG
    -- hcardG : K0 * M + M ≤ card. Goal: M * (K0 + 1) + 0 + (if cond then 1 else 0) ≤ card
    -- If cond false: done by omega-less rewriting. If cond true: add accept rep.
    by_cases hcond : 1 ≤ α0 ∧ 3 ≤ B
    · -- extra accept rep: distinct from all G images
      have haccres : a0 % K0 = β0 := by
        rw [ha0_eq, hres_mod α0 β0 hβ0]
      have ha0res_lt : a0 < k := ha0
      set G2 : ((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit → Set.range (qT b 0 M R k a0) := fun q =>
        Sum.elim G (fun _ => ⟨qT b 0 M R k a0 (b ^ R * k + a0), ⟨b ^ R * k + a0, rfl⟩⟩) q with hG2def
      have hG2inj : Function.Injective G2 := by
        intro q q' hqq
        cases q with
        | inr u =>
          cases q' with
          | inr u' => simp
          | inl q0 =>
            exfalso
            have h := congrArg Subtype.val hqq
            simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
            -- h : qT (b^R*k+a0) = G q0
            cases q0 with
            | inl p =>
              simp only [hGdef, Sum.elim_inl, hF1def] at h
              -- accept bit: LHS accepts (res=a0, x=R); RHS res1 p ≠ a0 since astar/α1 ≠ α0 handling:
              -- p.1 = βs = β0 layer: res1 = βs; a0 = α0*K0+β0 with α0 ≥ 1 so a0 ≠ βs. Other layers: β ≠ β0 so res ≠ a0 by mod.
              have hnotacc : ¬(res1 p = a0 ∧ p.2.val = R) := by
                rintro ⟨hreq, -⟩
                have hmodeq : (res1 p) % K0 = a0 % K0 := by rw [hreq]
                rw [hres1_mod p, haccres] at hmodeq
                -- p.1 = β0 = βs, so res1 p = βs; a0 = α0*K0+βs > βs (α0≥1, K0≥1)
                have hpβ : p.1.val = βs := by rw [hmodeq, hβ0s]
                have hres1p : res1 p = βs := by
                  rw [hres1def]; simp only; rw [if_pos hpβ]
                rw [hres1p, ha0_eq, hβ0s] at hreq
                have hpos1 : 0 < α0 * K0 := Nat.mul_pos (by omega) hK0pos
                omega
              exact nc_ne_acc_aux b M R k a0 a0 (res1 p) R p.2.val hb hk ha0 (hres1_lt p) hR p.2.isLt
                ⟨rfl, rfl⟩ hnotacc h
            | inr v =>
              simp only [hGdef, Sum.elim_inr, hFSdef] at h
              -- resS v = astar*K0+βs; astar = 2 ≠ α0 = 1 under hcond, so resS ≠ a0
              have hnotacc : ¬(resS v = a0 ∧ v.val = R) := by
                rintro ⟨hreq, -⟩
                have hane : astar ≠ α0 := by
                  rw [hastardef]
                  by_cases hc : α0 = 1 ∧ 3 ≤ B
                  · rw [if_pos hc]; omega
                  · rw [if_neg hc]
                    intro he
                    apply hc
                    constructor
                    · omega
                    · exact hcond.2
                simp only [hresSdef] at hreq
                rw [ha0_eq, hβ0s] at hreq
                have hαeq : astar = α0 := by
                  have h1 : astar * K0 = α0 * K0 := by omega
                  exact Nat.eq_of_mul_eq_mul_right hK0pos h1
                exact hane hαeq
              exact nc_ne_acc_aux b M R k a0 a0 (resS v) R v.val hb hk ha0 (hresS_lt v) hR v.isLt
                ⟨rfl, rfl⟩ hnotacc h
        | inl q0 =>
          cases q' with
          | inl q0' =>
            have h := congrArg Subtype.val hqq
            simp only [hG2def, Sum.elim_inl] at h
            have hGeq : G q0 = G q0' := Subtype.ext h
            simp [hGinj hGeq]
          | inr u =>
            exfalso
            have h := congrArg Subtype.val hqq
            simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
            cases q0 with
            | inl p =>
              simp only [hGdef, Sum.elim_inl, hF1def] at h
              have hnotacc : ¬(res1 p = a0 ∧ p.2.val = R) := by
                rintro ⟨hreq, -⟩
                have hmodeq : (res1 p) % K0 = a0 % K0 := by rw [hreq]
                rw [hres1_mod p, haccres] at hmodeq
                have hpβ : p.1.val = βs := by rw [hmodeq, hβ0s]
                have hres1p : res1 p = βs := by
                  rw [hres1def]; simp only; rw [if_pos hpβ]
                rw [hres1p, ha0_eq, hβ0s] at hreq
                have hpos1 : 0 < α0 * K0 := Nat.mul_pos (by omega) hK0pos
                omega
              exact nc_ne_acc_aux' b M R k a0 (res1 p) a0 p.2.val R hb hk (hres1_lt p) ha0 p.2.isLt hR
                hnotacc ⟨rfl, rfl⟩ h
            | inr v =>
              simp only [hGdef, Sum.elim_inr, hFSdef] at h
              have hnotacc : ¬(resS v = a0 ∧ v.val = R) := by
                rintro ⟨hreq, -⟩
                have hane : astar ≠ α0 := by
                  rw [hastardef]
                  by_cases hc : α0 = 1 ∧ 3 ≤ B
                  · rw [if_pos hc]; omega
                  · rw [if_neg hc]
                    intro he
                    apply hc
                    constructor
                    · omega
                    · exact hcond.2
                simp only [hresSdef] at hreq
                rw [ha0_eq, hβ0s] at hreq
                have hαeq : astar = α0 := by
                  have h1 : astar * K0 = α0 * K0 := by omega
                  exact Nat.eq_of_mul_eq_mul_right hK0pos h1
                exact hane hαeq
              exact nc_ne_acc_aux' b M R k a0 (resS v) a0 v.val R hb hk (hresS_lt v) ha0 v.isLt hR
                hnotacc ⟨rfl, rfl⟩ h
      have hcardG2 : Nat.card (((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit) ≤
          Nat.card (Set.range (qT b 0 M R k a0)) :=
        Nat.card_le_card_of_injective G2 hG2inj
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_punit] at hcardG2
      -- goal ifs: β0 ≠ βs false; cond-form true
      have hgoal1 : ¬ (β0 ≠ (k / bPart b k - 1) / (b / bPart b k)) := by
        simp only [ne_eq, not_not]
        show β0 = (k / bPart b k - 1) / (b / bPart b k)
        rw [← hβs_eq]; exact hβ0s
      have hgoal2 : β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k := by
        refine ⟨?_, hcond.1, hcond.2⟩
        rw [← hβs_eq]; exact hβ0s
      rw [if_neg hgoal1, if_pos hgoal2]
      -- hcardG2 : K0 * M + M + 1 ≤ card; goal M * (K0+1) + 0 + 1 ≤ card (K0 def eq k/bPart)
      have e : M * (k / bPart b k + 1) = K0 * M + M := by ring
      rw [e]; exact hcardG2
    · -- cond false: only G count needed
      have hgoal1 : ¬ (β0 ≠ (k / bPart b k - 1) / (b / bPart b k)) := by
        simp only [ne_eq, not_not]
        show β0 = (k / bPart b k - 1) / (b / bPart b k)
        rw [← hβs_eq]; exact hβ0s
      have hgoal2 : ¬ (β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k) := by
        rintro ⟨-, h1, h3⟩
        exact hcond ⟨h1, h3⟩
      rw [if_neg hgoal1, if_neg hgoal2]
      have e : M * (k / bPart b k + 1) = K0 * M + M := by ring
      rw [e]
      omega
  · -- β0 ≠ βs: term1 = 1, term2 = 0. Extra accept rep beyond F1.
    set resS : Fin M → ℕ := fun v => astar * K0 + βs with hresSdef
    have hresS_lt : ∀ v : Fin M, resS v < k := fun v => hres_lt astar βs (by omega) hβsK0
    set FS : Fin M → Set.range (qT b 0 M R k a0) := fun v =>
      ⟨qT b 0 M R k a0 (b ^ v.val * k + resS v), ⟨b ^ v.val * k + resS v, rfl⟩⟩ with hFSdef
    set G : (Fin K0 × Fin M) ⊕ Fin M → Set.range (qT b 0 M R k a0) := fun q =>
      Sum.elim F1 FS q with hGdef
    have hcu_gen : astar * u1 + 1 < b := by
      have hb_eq2 : b = B * u1 := (Nat.mul_div_cancel' hB).symm
      have h1 : astar * u1 + 1 ≤ (B - 1) * u1 + 1 := by
        have h2 : astar ≤ B - 1 := by omega
        have h3 := Nat.mul_le_mul_right u1 h2
        omega
      have h2 : (B - 1) * u1 + u1 = b := by
        have hB1 : B = (B - 1) + 1 := by omega
        calc (B - 1) * u1 + u1 = ((B - 1) + 1) * u1 := by ring
          _ = B * u1 := by rw [← hB1]
          _ = b := hb_eq2.symm
      have hu1ge2 : 2 ≤ u1 := by
        by_contra hlt
        push_neg at hlt
        have hu1eq : u1 = 1 := by
          have hpos : 1 ≤ u1 := Nat.div_pos (Nat.le_of_dvd (by omega) hB) hBpos
          omega
        rw [hu1eq] at hb_eq2
        simp at hb_eq2
        omega
      omega
    have hGinj : Function.Injective G := by
      intro q q' hqq
      have heq : G q = G q' := hqq
      cases q with
      | inl p =>
        cases q' with
        | inl p' =>
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl] at h
          have hp : F1 p = F1 p' := Subtype.ext h
          simp [hF1inj hp]
        | inr v =>
          exfalso
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
          by_cases hpβ : p.1.val = βs
          · have hres1p : res1 p = βs := by
              rw [hres1def]; simp only; rw [if_pos hpβ]
            rw [hres1p] at h
            simp only [hresSdef] at h
            have hcross : qT b 0 M R k a0 (b ^ p.2.val * k + βs) ≠
                qT b 0 M R k a0 (b ^ v.val * k + (astar * K0 + βs)) :=
              nc_ne_star_cross_gen_aux b M R k a0 p.2.val v.val hb hM hR hk hbk hgcd hB ha0
                hbk_le astar (by rw [hastardef]; split_ifs <;> omega) (by omega) hcu_gen p.2.isLt v.isLt
            exact hcross h
          · have hne : (res1 p) % K0 ≠ (resS v) % K0 := by
              rw [hres1_mod p, hres_mod astar βs hβsK0]; exact hpβ
            have hne' : (res1 p) % (k / bPart b k) ≠ (resS v) % (k / bPart b k) := hne
            exact hbeta_eq_of_eq (res1 p) (resS v) p.2.val v.val (hres1_lt p) (hresS_lt v)
              p.2.isLt v.isLt hne' h
      | inr v =>
        cases q' with
        | inl p =>
          exfalso
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inl, Sum.elim_inr, hF1def, hFSdef] at h
          by_cases hpβ : p.1.val = βs
          · have hres1p : res1 p = βs := by
              rw [hres1def]; simp only; rw [if_pos hpβ]
            rw [hres1p] at h
            simp only [hresSdef] at h
            have hcross : qT b 0 M R k a0 (b ^ p.2.val * k + βs) ≠
                qT b 0 M R k a0 (b ^ v.val * k + (astar * K0 + βs)) :=
              nc_ne_star_cross_gen_aux b M R k a0 p.2.val v.val hb hM hR hk hbk hgcd hB ha0
                hbk_le astar (by rw [hastardef]; split_ifs <;> omega) (by omega) hcu_gen p.2.isLt v.isLt
            exact hcross h.symm
          · have hne : (resS v) % K0 ≠ (res1 p) % K0 := by
              rw [hres1_mod p, hres_mod astar βs hβsK0]; exact fun h => hpβ h.symm
            exact hbeta_eq_of_eq (resS v) (res1 p) v.val p.2.val (hresS_lt v) (hres1_lt p)
              v.isLt p.2.isLt hne h
        | inr v' =>
          have h := congrArg Subtype.val heq
          simp only [hGdef, Sum.elim_inr, hFSdef] at h
          by_contra hne
          have hvne : v.val ≠ v'.val := fun he => hne (by simp [Fin.ext he])
          exact nc_ne_sameres_aux b M R k a0 (resS v') v.val v'.val hb hM hR hk ha0
            (hresS_lt v') v.isLt v'.isLt hvne h
    set G2 : ((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit → Set.range (qT b 0 M R k a0) := fun q =>
      Sum.elim G (fun _ => ⟨qT b 0 M R k a0 (b ^ R * k + a0), ⟨b ^ R * k + a0, rfl⟩⟩) q with hG2def
    have haccres : a0 % K0 = β0 := by rw [ha0_eq, hres_mod α0 β0 hβ0]
    have hnotacc1 : ∀ p : Fin K0 × Fin M, ¬(res1 p = a0 ∧ p.2.val = R) := by
      intro p hcontra
      obtain ⟨hreq, -⟩ := hcontra
      have hmodeq : (res1 p) % K0 = a0 % K0 := by rw [hreq]
      rw [hres1_mod p, haccres] at hmodeq
      by_cases hpβ : p.1.val = βs
      · have hres1p : res1 p = βs := by
          rw [hres1def]; simp only; rw [if_pos hpβ]
        rw [hres1p, ha0_eq] at hreq
        -- βs = α0*K0+β0 with β0 ≠ βs: mod K0 gives βs = β0 contra, or size: use hmodeq
        rw [hmodeq] at hpβ
        exact hβ0s hpβ
      · by_cases hp0 : p.1.val = β0
        · have hres1p : res1 p = α1 * K0 + β0 := by
            rw [hres1def]; simp only; rw [if_neg hpβ, if_pos hp0]
          rw [hres1p, ha0_eq] at hreq
          -- α1*K0+β0 = α0*K0+β0 and both < K0+... use mod/div uniqueness: α1 = α0
          have hαeq : α1 = α0 := by
            have h1 : α1 * K0 = α0 * K0 := by omega
            exact Nat.eq_of_mul_eq_mul_right hK0pos h1
          exact hα1ne hαeq
        · rw [hmodeq] at hp0
          exact hp0 rfl
    have hnotaccS : ∀ v : Fin M, ¬(resS v = a0 ∧ v.val = R) := by
      intro v hcontra
      obtain ⟨hreq, -⟩ := hcontra
      have hmodeq : (resS v) % K0 = a0 % K0 := by rw [hreq]
      simp only [hresSdef] at hmodeq
      rw [hres_mod astar βs hβsK0, haccres] at hmodeq
      rw [hβs_eq] at hmodeq
      exact hβ0s hmodeq.symm
    have hG2inj : Function.Injective G2 := by
      intro q q' hqq
      cases q with
      | inr u =>
        cases q' with
        | inr u' => simp
        | inl q0 =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def] at h
            exact nc_ne_acc_aux b M R k a0 a0 (res1 p) R p.2.val hb hk ha0 (hres1_lt p) hR p.2.isLt
              ⟨rfl, rfl⟩ (hnotacc1 p) h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef] at h
            exact nc_ne_acc_aux b M R k a0 a0 (resS v) R v.val hb hk ha0 (hresS_lt v) hR v.isLt
              ⟨rfl, rfl⟩ (hnotaccS v) h
      | inl q0 =>
        cases q' with
        | inl q0' =>
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl] at h
          have hGeq : G q0 = G q0' := Subtype.ext h
          simp [hGinj hGeq]
        | inr u =>
          exfalso
          have h := congrArg Subtype.val hqq
          simp only [hG2def, Sum.elim_inl, Sum.elim_inr] at h
          cases q0 with
          | inl p =>
            simp only [hGdef, Sum.elim_inl, hF1def] at h
            exact nc_ne_acc_aux' b M R k a0 (res1 p) a0 p.2.val R hb hk (hres1_lt p) ha0 p.2.isLt hR
              (hnotacc1 p) ⟨rfl, rfl⟩ h
          | inr v =>
            simp only [hGdef, Sum.elim_inr, hFSdef] at h
            exact nc_ne_acc_aux' b M R k a0 (resS v) a0 v.val R hb hk (hresS_lt v) ha0 v.isLt hR
              (hnotaccS v) ⟨rfl, rfl⟩ h
    have hcardG2 : Nat.card (((Fin K0 × Fin M) ⊕ Fin M) ⊕ Unit) ≤
        Nat.card (Set.range (qT b 0 M R k a0)) :=
      Nat.card_le_card_of_injective G2 hG2inj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_punit] at hcardG2
    have hgoal1 : β0 ≠ (k / bPart b k - 1) / (b / bPart b k) := by
      show β0 ≠ (k / bPart b k - 1) / (b / bPart b k)
      rw [← hβs_eq]; exact hβ0s
    have hgoal2 : ¬ (β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k) := by
      rintro ⟨h, -, -⟩
      exact hβ0s h
    rw [if_pos hgoal1, if_neg hgoal2]
    have e : M * (k / bPart b k + 1) = K0 * M + M := by ring
    rw [e]; omega


/-- 命题 3.2 的下界版（主类类数 `≥ M(K0+1) + E_β`，`r30` 的 `bp_main_count` 同型）：
单列下界供 Base2 拼装 `bp_base_sc` 的等式用。难度 L，依赖上条。 -/
lemma nc_main_count_ge (b M R k a0 α0 β0 : ℕ)
    (hb : 2 ≤ b) (hM : 2 ≤ M) (hR : R < M) (hk : 0 < k) (hbk : ¬ b ∣ k)
    (hgcd : 1 < Nat.gcd k b) (hB : bPart b k ∣ b)
    (ha0 : a0 < k) (ha0_eq : a0 = α0 * (k / bPart b k) + β0)
    (hβ0 : β0 < k / bPart b k) (hα0 : α0 < bPart b k)
    (hL : 2 ≤ (Nat.digits b k).length) :
    M * (k / bPart b k + 1) +
        (if β0 ≠ (k / bPart b k - 1) / (b / bPart b k) then 1 else 0) +
        (if β0 = (k / bPart b k - 1) / (b / bPart b k) ∧ 1 ≤ α0 ∧ 3 ≤ bPart b k
          then 1 else 0) ≤
      Nat.card (Set.range (qT b 0 M R k a0)) := by
  exact nc_main_count b M R k a0 α0 β0 hb hM hR hk hbk hgcd hB ha0 ha0_eq hβ0 hα0 hL

end EJC28P12
