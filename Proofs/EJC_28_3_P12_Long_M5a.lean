import Proofs.EJC_28_3_P12_Long_Defs

/-!
# EJC 28(3) P3.12 长文 B：M3 / M5 的 `D` 算术与低档集

本文件只收初等算术（对应纸面稿 `M5-proof.md` §2.3 与 §4.7 的 `ε` 判据）：

* `D Q k c0` 的元素都落在 `[0,k)`，且 `1 ≤ |D| ≤ 2`（`J` 至多两个元素）；
* 低档集 `lowM5` 在 `q^s = 2` 与 `q^s ≠ 2` 两种情形下的成员判据；
* 由此把定理 M5 结论中的 `if r ∈ lowM5 ... then 0 else 1` 化成
  `q^s = 2` 时的 `[r % k ∉ D]` 与 `q^s ≠ 2` 时的 `[r / k ≠ c / Q ∨ r % k ∉ D]`；
* `lowM3` 是 `lowM5` 在 `p = 2`、`s = 1` 的特例（供 M3 由 M5 推出）。
-/

namespace EJC28P12

/-! ### `Q = q^(p-s)` 的初等事实 -/

lemma two_le_pow_sub (q p s : ℕ) (hq : 2 ≤ q) (hsp : s < p) : 2 ≤ q ^ (p - s) := by
  have h1 : 1 ≤ p - s := by omega
  calc 2 ≤ q := hq
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ (p - s) := Nat.pow_le_pow_right (by omega) h1

lemma pow_sub_pos (q p s : ℕ) (hq : 2 ≤ q) : 0 < q ^ (p - s) := pow_pos (by omega) _

lemma mod_pow_sub_lt (q p s c : ℕ) (hq : 2 ≤ q) : c % q ^ (p - s) < q ^ (p - s) :=
  Nat.mod_lt _ (pow_sub_pos q p s hq)

/-! ### `J` -/

lemma J_nonempty (Q c0 : ℕ) (hQ : 0 < Q) (hc0 : c0 < Q) : (J Q c0).Nonempty := by
  unfold J
  split_ifs with h
  · exact ⟨1, Finset.mem_singleton_self 1⟩
  · refine ⟨c0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self c0 {c0 + 1}, ?_⟩⟩
    rw [Finset.mem_Icc]
    omega

lemma J_subset (Q c0 j : ℕ) (hQ : 2 ≤ Q) (hc0 : c0 < Q) (hj : j ∈ J Q c0) :
    1 ≤ j ∧ j ≤ Q - 1 := by
  unfold J at hj
  split_ifs at hj with h
  · rw [Finset.mem_singleton] at hj
    omega
  · exact Finset.mem_Icc.mp (Finset.mem_inter.mp hj).2

lemma J_card_le_two (Q c0 : ℕ) : (J Q c0).card ≤ 2 := by
  unfold J
  split_ifs with h
  · simp
  · calc (({c0, c0 + 1} : Finset ℕ) ∩ Finset.Icc 1 (Q - 1)).card
        ≤ ({c0, c0 + 1} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ 2 := by
          calc ({c0, c0 + 1} : Finset ℕ).card
              ≤ ({c0 + 1} : Finset ℕ).card + 1 := Finset.card_insert_le c0 {c0 + 1}
            _ = 2 := by simp

/-! ### `D`：落在 `[0,k)` 且基数为 1 或 2 -/

lemma D_lt (Q k c0 β : ℕ) (hQ : 2 ≤ Q) (hc0 : c0 < Q) (hβ : β ∈ D Q k c0) (hk : 0 < k) :
    β < k := by
  unfold D at hβ
  rw [Finset.mem_image] at hβ
  obtain ⟨j, hj, rfl⟩ := hβ
  obtain ⟨-, h2⟩ := J_subset Q c0 j hQ hc0 hj
  have hQ0 : 0 < Q := by omega
  rw [Nat.div_lt_iff_lt_mul hQ0]
  calc j * k ≤ (Q - 1) * k := Nat.mul_le_mul_right k h2
    _ < Q * k := by
        apply Nat.mul_lt_mul_of_pos_right _ hk
        omega
    _ = k * Q := by ring

lemma D_card_le_two (Q k c0 : ℕ) : (D Q k c0).card ≤ 2 := by
  unfold D
  calc ((J Q c0).image (fun j => j * k / Q)).card ≤ (J Q c0).card := Finset.card_image_le
    _ ≤ 2 := J_card_le_two Q c0

lemma D_card_pos (Q k c0 : ℕ) (hQ : 2 ≤ Q) (hc0 : c0 < Q) : 0 < (D Q k c0).card := by
  unfold D
  rw [Finset.card_pos]
  obtain ⟨j, hj⟩ := J_nonempty Q c0 (by omega) hc0
  exact ⟨j * k / Q, Finset.mem_image_of_mem (fun j => j * k / Q) hj⟩

lemma D_subset_range (Q k c0 : ℕ) (hQ : 2 ≤ Q) (hc0 : c0 < Q) (hk : 0 < k) :
    D Q k c0 ⊆ Finset.range k := fun _ hβ => Finset.mem_range.mpr (D_lt Q k c0 _ hQ hc0 hβ hk)

lemma D_nonempty_iff (Q k c0 : ℕ) (hQ : 2 ≤ Q) (hc0 : c0 < Q) :
    (D Q k c0).Nonempty := by
  rw [← Finset.card_pos]
  exact D_card_pos Q k c0 hQ hc0

/-! ### `a * k + β` 对 `k` 的余数与商 -/

lemma mul_add_mod_self (a k β : ℕ) : (a * k + β) % k = β % k := by
  rw [Nat.mul_comm a k, Nat.add_comm, Nat.add_mul_mod_self_left]

lemma mul_add_div_self (a k β : ℕ) (hk : 0 < k) (hβ : β < k) : (a * k + β) / k = a := by
  rw [Nat.mul_comm a k, Nat.mul_add_div hk, Nat.div_eq_of_lt hβ, add_zero]

/-! ### 低档集 `lowM5` 的成员判据 -/

lemma mem_lowM5_of_two (q p s k c r : ℕ) (h2 : q ^ s = 2) :
    r ∈ lowM5 q p s k c ↔
      r < k * q ^ s ∧ r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s)) := by
  unfold lowM5
  rw [if_pos h2, Finset.mem_filter, Finset.mem_range]

lemma mem_lowM5_of_ne_two (q p s k c r : ℕ) (h2 : q ^ s ≠ 2) :
    r ∈ lowM5 q p s k c ↔
      ∃ β ∈ D (q ^ (p - s)) k (c % q ^ (p - s)), (c / q ^ (p - s)) * k + β = r := by
  unfold lowM5
  rw [if_neg h2, Finset.mem_image]

/-- 低档集的统一成员判据（`q^s = 2` 只看 `r % k`；否则再看 `r / k = c / Q`）。 -/
lemma mem_lowM5_iff (q p s k c r : ℕ) (hk : 0 < k) (hq : 2 ≤ q) (hsp : s < p)
    (hr : r < k * q ^ s) :
    r ∈ lowM5 q p s k c ↔
      r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s)) ∧
        (q ^ s = 2 ∨ r / k = c / q ^ (p - s)) := by
  have hQ2 : 2 ≤ q ^ (p - s) := two_le_pow_sub q p s hq hsp
  have hcQ : c % q ^ (p - s) < q ^ (p - s) := mod_pow_sub_lt q p s c hq
  by_cases h2 : q ^ s = 2
  · rw [mem_lowM5_of_two q p s k c r h2]
    exact ⟨fun h => ⟨h.2, Or.inl h2⟩, fun h => ⟨hr, h.1⟩⟩
  · rw [mem_lowM5_of_ne_two q p s k c r h2]
    constructor
    · rintro ⟨β, hβ, hβr⟩
      have hβk : β < k := D_lt _ _ _ _ hQ2 hcQ hβ hk
      subst hβr
      refine ⟨?_, Or.inr ?_⟩
      · rw [mul_add_mod_self, Nat.mod_eq_of_lt hβk]
        exact hβ
      · rw [mul_add_div_self _ _ _ hk hβk]
    · rintro ⟨hβr, h2' | hc1⟩
      · exact absurd h2' h2
      · refine ⟨r % k, hβr, ?_⟩
        rw [← hc1, Nat.mul_comm]
        exact Nat.div_add_mod r k

/-- 定理 M5 的 `ε`：`q^s = 2` 时只看 `r % k`。 -/
lemma eps_of_two (q p s k c r : ℕ) (hsp : s < p) (h2 : q ^ s = 2)
    (hr : r < k * q ^ s) :
    (if r ∈ lowM5 q p s k c then 0 else 1) =
      (if r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s)) then 0 else 1) := by
  have h := mem_lowM5_of_two q p s k c r h2
  by_cases hβ : r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s))
  · rw [if_pos (h.2 ⟨hr, hβ⟩), if_pos hβ]
  · rw [if_neg (fun hh => hβ (h.1 hh).2), if_neg hβ]

/-- 定理 M5 的 `ε`：`q^s ≠ 2` 时要求 `r / k = c / Q` 且 `r % k ∈ D`。 -/
lemma eps_of_ne_two (q p s k c r : ℕ) (hk : 0 < k) (hq : 2 ≤ q) (hsp : s < p)
    (h2 : q ^ s ≠ 2) :
    (if r ∈ lowM5 q p s k c then 0 else 1) =
      (if (r / k = c / q ^ (p - s) ∧
        r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s))) then 0 else 1) := by
  have hQ2 : 2 ≤ q ^ (p - s) := two_le_pow_sub q p s hq hsp
  have hcQ : c % q ^ (p - s) < q ^ (p - s) := mod_pow_sub_lt q p s c hq
  have hiff : r ∈ lowM5 q p s k c ↔
      (r / k = c / q ^ (p - s) ∧ r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s))) := by
    rw [mem_lowM5_of_ne_two q p s k c r h2]
    constructor
    · rintro ⟨β, hβ, hβr⟩
      have hβk : β < k := D_lt _ _ _ _ hQ2 hcQ hβ hk
      subst hβr
      exact ⟨by rw [mul_add_div_self _ _ _ hk hβk],
        by rw [mul_add_mod_self, Nat.mod_eq_of_lt hβk]; exact hβ⟩
    · rintro ⟨h1, h2'⟩
      refine ⟨r % k, h2', ?_⟩
      rw [← h1, Nat.mul_comm]
      exact Nat.div_add_mod r k
  by_cases h : (r / k = c / q ^ (p - s) ∧ r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s)))
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h]

/-! ### `lowM3` 是 `lowM5` 的特例（`p = 2`、`s = 1`） -/

lemma lowM3_eq_lowM5 (q k c : ℕ) : lowM3 q k c = lowM5 q 2 1 k c := by
  simp [lowM3, lowM5]

lemma D_pow_two_sub_one (q k c : ℕ) : D (q ^ (2 - 1)) k (c % q ^ (2 - 1)) = D q k (c % q) := by
  simp

end EJC28P12
