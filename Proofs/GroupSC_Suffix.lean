import Proofs.GroupSC_Upper

/-!
# GroupSC 第二阶段：后缀实现（引理 4）、`U / K` 与 (3.4)

对应纸面稿引理 4、(3.4) 与 `t = |U/K|`。

* `exists_suffix_C`：对充分大的 `ℓ`，给定 `C`、`h ∈ H`，存在 `e < b^ℓ` 使
  `D = C b^ℓ + e` 满足 `D % m = r` 且 `Φ(D / m) = h`。
* `exists_sep`、`exists_sep_of_mk_ne`：(3.4)，`δ ∈ H`、`δ ∉ K` 时存在 `y ∈ U` 使 `y + δ ∉ U`。
  用 Mathlib 的 `AddAction.mem_stabilizer_set'`（有限集上稳定子的刻画）。
* `UK`：`U / K`，取成商群 `H ⧸ K` 的子集（`U` 在商映射下的像），与第一阶段的 `kappa` 同一商类型；
  `card_UK_eq_tCnt`：`Nat.card (UK) = tCnt`。此式不需要 `U ≠ ∅`：`U = ∅` 时两边都是 0。
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace GroupSC

open EJC28P12
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-! ### 引理 4：后缀实现 -/

/-- 纸面稿引理 4：`ℓ ≥ 2 m b^(|H|-1) + 2 m` 时（此时 `b^ℓ > 2 m Q + m + r`），
存在 `e < b^ℓ` 使 `D = C b^ℓ + e` 满足 `D % m = r` 且 `Φ(D / m) = h`。 -/
lemma exists_suffix_C [Finite G] (b : ℕ) (φ : ℕ → G) (m r C : ℕ) (h : G)
    (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m) (hh : h ∈ Hgen b φ) :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      Phi b φ ((C * b ^ ℓ + e) / m) = h := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = b ^ (Nat.card (Hgen b φ) - 1) := ⟨_, rfl⟩
  refine ⟨2 * (m * Q) + 2 * m, fun ℓ hℓ => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b ^ ℓ := ⟨_, rfl⟩
  have hlB : ℓ < B := by rw [hB]; exact Nat.lt_pow_self (by omega)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (C * B + (m - 1)) / m := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (C * B + (m - 1)) m
  have hml := Nat.mod_lt (C * B + (m - 1)) hm
  rw [← hlam] at hdm
  obtain ⟨q, hq1, hq2, hqPhi⟩ := window_Phi b φ hb hφ0 lam h hh
  rw [← hQ] at hq2
  have hle0 : m * lam ≤ m * q := Nat.mul_le_mul_left m hq1
  have hle1 : m * (q + 1) ≤ m * (lam + 2 * Q) := Nat.mul_le_mul_left m (by omega)
  have e1 : m * (q + 1) = m * q + m := by ring
  have e2 : m * (lam + 2 * Q) = m * lam + 2 * (m * Q) := by ring
  have hCB : C * B ≤ m * q + r := by omega
  have hlt : m * q + r < C * B + B := by omega
  have hsum : C * B + (m * q + r - C * B) = m * q + r := by omega
  refine ⟨m * q + r - C * B, by omega, ?_, ?_⟩
  · rw [← hB, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [← hB, hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
    exact hqPhi

/-! ### (3.4)：`δ ∉ K` 时存在分离点 -/

/-- 纸面稿 (3.4)：`δ ∈ H`、`δ ∉ K` 时存在 `y ∈ U` 使 `y + δ ∉ U`
（否则 `δ +ᵥ U ⊆ U`，有限集上这蕴含 `δ` 在稳定子里）。 -/
lemma exists_sep [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) {δ : G}
    (hδH : δ ∈ Hgen b φ) (hδ : δ ∉ Kstab b φ S) :
    ∃ y ∈ Utar b φ S, y + δ ∉ Utar b φ S := by
  by_contra hcon
  push Not at hcon
  apply hδ
  rw [Kstab, AddSubgroup.mem_inf]
  refine ⟨?_, hδH⟩
  rw [AddAction.mem_stabilizer_set' (finite_Utar b φ S)]
  intro y hy
  rw [vadd_eq_add, add_comm]
  exact hcon y hy

/-- (3.4) 的商形式：`a a' ∈ H` 在 `H ⧸ K` 里的类不同时，存在 `y ∈ U` 使 `y + (a' - a) ∉ U`。 -/
lemma exists_sep_of_mk_ne [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) (a a' : ↥(Hgen b φ))
    (h : (QuotientAddGroup.mk a : ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) ≠
      QuotientAddGroup.mk a') :
    ∃ y ∈ Utar b φ S, y + ((a' : G) - a) ∉ Utar b φ S := by
  refine exists_sep b φ S ((Hgen b φ).sub_mem a'.2 a.2) fun hK => h ?_
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-a + a' : ↥(Hgen b φ)) : G) = (a' : G) - a := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact hK

/-- 引理 4 与 (3.4) 的合成：`a a' ∈ H` 的类不同时，对充分大的 `ℓ` 存在后缀 `e < b^ℓ`，
使 `D = C b^ℓ + e` 满足 `D % m = r`，且 `a + Φ(D / m) ∈ U`、`a' + Φ(D / m) ∉ U`。
纸面稿 §3.3（同一短词长度、不同 `λ`）与 §4.2（成员商两两不同）都用这个形式（`C = r / b^α` 或 `C = r'`）。 -/
lemma exists_suffix_sep [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) (m r C : ℕ)
    (a a' : ↥(Hgen b φ)) (hb : 2 ≤ b) (hφ0 : φ 0 = 0) (hm : 0 < m) (hr : r < m)
    (h : (QuotientAddGroup.mk a : ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) ≠
      QuotientAddGroup.mk a') :
    ∃ ℓ0, ∀ ℓ, ℓ0 ≤ ℓ → ∃ e, e < b ^ ℓ ∧ (C * b ^ ℓ + e) % m = r ∧
      (a : G) + Phi b φ ((C * b ^ ℓ + e) / m) ∈ Utar b φ S ∧
      (a' : G) + Phi b φ ((C * b ^ ℓ + e) / m) ∉ Utar b φ S := by
  obtain ⟨y, hy, hyδ⟩ := exists_sep_of_mk_ne b φ S a a' h
  obtain ⟨ℓ0, hℓ0⟩ := exists_suffix_C b φ m r C ((y : G) - a) hb hφ0 hm hr
    ((Hgen b φ).sub_mem (Utar_subset_Hgen b φ S hy) a.2)
  refine ⟨ℓ0, fun ℓ hℓ => ?_⟩
  obtain ⟨e, he, hmod, hPhi⟩ := hℓ0 ℓ hℓ
  refine ⟨e, he, hmod, ?_, ?_⟩
  · rw [hPhi, show (a : G) + (y - a) = y by abel]
    exact hy
  · rw [hPhi, show (a' : G) + (y - a) = y + (a' - a) by abel]
    exact hyδ

/-! ### `U / K` 与 `t` -/

/-- `U / K`：`U` 在商映射 `H → H ⧸ K` 下的像，是 `H ⧸ K` 的子集。 -/
def UK (b : ℕ) (φ : ℕ → G) (S : Set G) :
    Set (↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) :=
  {x | ∃ u : ↥(Hgen b φ), (u : G) ∈ Utar b φ S ∧ QuotientAddGroup.mk u = x}

/-- `U` 对 `K` 平移不变，所以 `UK` 的原像恰是 `U`。 -/
lemma mk_mem_UK_iff (b : ℕ) (φ : ℕ → G) (S : Set G) (u : ↥(Hgen b φ)) :
    (QuotientAddGroup.mk u : ↥(Hgen b φ) ⧸ (Kstab b φ S).addSubgroupOf (Hgen b φ)) ∈ UK b φ S ↔
      (u : G) ∈ Utar b φ S := by
  constructor
  · rintro ⟨u', hu', he⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at he
    have e : ((-u' + u : ↥(Hgen b φ)) : G) = (u : G) - u' := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [e] at he
    have h2 := mem_U_congr b φ S (x := 0) he
    simp only [add_zero] at h2
    exact h2.2 hu'
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- `Φ(n) ∈ U` 时 `κ(n) ∈ U / K`。 -/
lemma kappa_mem_UK (b : ℕ) (φ : ℕ → G) (S : Set G) (hb : 2 ≤ b) {n : ℕ}
    (hn : Phi b φ n ∈ Utar b φ S) : kappa b φ S hb n ∈ UK b φ S :=
  (mk_mem_UK_iff b φ S (PhiH b φ hb n)).2 hn

/-- `|U / K| · |K| = |U|`。 -/
lemma card_UK_mul_card_Kstab [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) :
    Nat.card (UK b φ S) * Nat.card (Kstab b φ S) = Nat.card (Utar b φ S) := by
  have hK : Nat.card ((Kstab b φ S).addSubgroupOf (Hgen b φ)) = Nat.card (Kstab b φ S) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (Kstab_le_Hgen b φ S)).toEquiv
  have hpre : (QuotientAddGroup.mk ⁻¹' UK b φ S : Set ↥(Hgen b φ)) =
      {u : ↥(Hgen b φ) | (u : G) ∈ Utar b φ S} := by
    ext u
    exact mk_mem_UK_iff b φ S u
  have h1 := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet
    ((Kstab b φ S).addSubgroupOf (Hgen b φ)) (UK b φ S))
  rw [Nat.card_prod, hK] at h1
  have h2 : Nat.card (QuotientAddGroup.mk ⁻¹' UK b φ S : Set ↥(Hgen b φ)) =
      Nat.card (Utar b φ S) := by
    rw [hpre]
    exact Nat.card_congr ⟨fun u => ⟨u.1.1, u.2⟩,
      fun y => ⟨⟨y.1, Utar_subset_Hgen b φ S y.2⟩, y.2⟩, fun u => rfl, fun y => rfl⟩
  rw [mul_comm, ← h1, h2]

/-- `Nat.card (U / K) = t`。`U = ∅` 时两边都是 0，所以不需要 `U ≠ ∅`。 -/
lemma card_UK_eq_tCnt [Finite G] (b : ℕ) (φ : ℕ → G) (S : Set G) :
    Nat.card (UK b φ S) = tCnt b φ S := by
  have hKpos : 0 < Nat.card (Kstab b φ S) := Nat.card_pos
  unfold tCnt
  rw [← card_UK_mul_card_Kstab b φ S, Nat.mul_div_cancel _ hKpos]

end GroupSC
