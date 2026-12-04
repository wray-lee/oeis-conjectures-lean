import Proofs.EJC_28_3_P12_Long_M5f

/-!
# EJC 28(3) P3.12 长文 B：求和与主定理（M5-proof.md §4.8）

* `card_layer`：各层键数（定理 4.20）；
* `card_Kn_closed`：`|range Kn| = M (k + |D|) + ε`；
* `M5_main`、`M3_main`：与 `Long.lean` 中 `M5`、`M3` 逐字相同的陈述。
-/

namespace EJC28P12

open Classical

section

variable {b m Q qs k c M R r : ℕ}

lemma card_layer (hk : 0 < k) (hqs : 2 ≤ qs) (hM0 : 0 < M) (hR : R < M) (hc1 : c / Q < qs)
    (har : r / k < qs) {β : ℕ} (hβ : β < k) :
    (layer b m Q k c M R r qs β).card =
      if β = r % k then
        (if inD b m Q c β then (if c / Q ≠ r / k ∧ 3 ≤ qs then 2 * M + 1 else 2 * M)
          else M + 1)
      else M * (if inD b m Q c β then 2 else 1) := by
  have hRm : R ∈ Finset.range M := Finset.mem_range.2 hR
  by_cases hβr : β = r % k <;> by_cases hD : inD b m Q c β
  · rw [if_pos hβr, if_pos hD]
    by_cases hca : c / Q = r / k
    · rw [if_neg (fun h => h.1 hca), layer_D1 hk hqs hR hc1 hβ hβr hD hca,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range,
          Finset.card_erase_of_mem hRm]
        omega
      · rw [Finset.disjoint_left]
        rintro ⟨a, s, y, z⟩ h1 h2
        simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
        aesop
      · rw [Finset.disjoint_left]
        rintro ⟨a, s, y, z⟩ h1 h2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
          Prod.mk.injEq] at h1 h2
        aesop
    · by_cases hq3 : 3 ≤ qs
      · rw [if_pos ⟨hca, hq3⟩, layer_D2 hk hq3 hR hc1 har hβ hβr hD hca,
          Finset.card_union_of_disjoint]
        · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range,
            Finset.card_univ, Fintype.card_bool]
          omega
        · rw [Finset.disjoint_left]
          rintro ⟨a, s, y, z⟩ h1 h2
          simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
          aesop
      · rw [if_neg (fun h => hq3 h.2),
          layer_D3 hk (by omega) hR hc1 har hβ hβr hD hca,
          Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
        · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range,
            Finset.card_erase_of_mem hRm]
          omega
        · rw [Finset.disjoint_left]
          rintro ⟨a, s, y, z⟩ h1 h2
          simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
          aesop
        · rw [Finset.disjoint_left]
          rintro ⟨a, s, y, z⟩ h1 h2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
            Prod.mk.injEq] at h1 h2
          aesop
  · rw [if_pos hβr, if_neg hD, layer_C hk hqs hM0 hR har hβ hβr hD,
      Finset.card_union_of_disjoint]
    · simp only [Finset.card_product, Finset.card_singleton, Finset.card_range]
      omega
    · rw [Finset.disjoint_left]
      rintro ⟨a, s, y, z⟩ h1 h2
      simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
      aesop
  · rw [if_neg hβr, if_pos hD, layer_A hk hqs hc1 hβ hβr hD]
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_range,
      Finset.card_univ, Fintype.card_bool]
    ring
  · rw [if_neg hβr, if_neg hD, layer_B hk hqs hM0 hβ hβr hD]
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_range]
    ring

/-- 定理 M5 的一般参数版（`b = Q * qs`、`m = k * qs`）。 -/
theorem card_Kn_closed (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hQ : 2 ≤ Q)
    (hqs : 2 ≤ qs) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) (hR : R < M) (hr : r < m)
    (hkQ : Nat.Coprime k Q) :
    Nat.card (Set.range (Kn b m Q k c M R r)) =
      M * (k + (D Q k (c % Q)).card) +
        (if r % k ∈ D Q k (c % Q) ∧ (qs = 2 ∨ r / k = c / Q) then 0 else 1) := by
  have hM0 : 0 < M := by omega
  have hc1 : c / Q < qs := Nat.div_lt_of_lt_mul hc
  have har : r / k < qs := Nat.div_lt_of_lt_mul (by rw [← hm]; exact hr)
  have hbr : r % k < k := Nat.mod_lt _ hk
  have hbrk : r % k ∈ Finset.range k := Finset.mem_range.2 hbr
  rw [card_range_Kn_sum hb hm hk hqs hQ hc0 hc hM]
  have hsum := (Finset.add_sum_erase (Finset.range k)
    (fun β => (layer b m Q k c M R r qs β).card) hbrk).symm
  have herase : ∑ β ∈ (Finset.range k).erase (r % k), (layer b m Q k c M R r qs β).card =
      ∑ β ∈ (Finset.range k).erase (r % k), M * (if inD b m Q c β then 2 else 1) := by
    apply Finset.sum_congr rfl
    intro β hβ
    rw [Finset.mem_erase, Finset.mem_range] at hβ
    rw [card_layer hk hqs hM0 hR hc1 har hβ.2, if_neg hβ.1]
  have hg : ∑ β ∈ Finset.range k, M * (if inD b m Q c β then 2 else 1) =
      M * (k + (D Q k (c % Q)).card) := by
    rw [← Finset.mul_sum]
    congr 1
    have e : ∀ β, (if inD b m Q c β then 2 else 1) = 1 + (if inD b m Q c β then 1 else 0) := by
      intro β; split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun β _ => e β), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one, ← Finset.card_filter,
      filter_inD_eq_D hb hm (by omega) hQ hk hkQ c]
  have hgs := (Finset.add_sum_erase (Finset.range k)
    (fun β => M * (if inD b m Q c β then 2 else 1)) hbrk).symm
  rw [hg] at hgs
  rw [hsum, herase, card_layer hk hqs hM0 hR hc1 har hbr, if_pos rfl]
  have hD := inD_iff_mem_D hb hm (by omega) hQ hk hkQ c (r % k) hbr
  by_cases hin : inD b m Q c (r % k)
  · have hmem := hD.1 hin
    rw [if_pos hin] at hgs ⊢
    by_cases hcond : c / Q ≠ r / k ∧ 3 ≤ qs
    · rw [if_pos hcond, if_neg (fun h => by
        rcases h.2 with h2 | h2
        · omega
        · exact hcond.1 h2.symm)]
      omega
    · rw [if_neg hcond, if_pos ⟨hmem, by
        by_cases h3 : 3 ≤ qs
        · right; by_contra hne; exact hcond ⟨fun h => hne h.symm, h3⟩
        · left; omega⟩]
      omega
  · rw [if_neg hin] at hgs ⊢
    rw [if_neg (fun h => hin (hD.2 h.1))]
    omega

end

/-- 与 `Long.lean` 的 `M5` 逐字相同的陈述。 -/
theorem M5_main (q p s c M R k r : ℕ)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (hs0 : 1 ≤ s) (hsp : s < p)
    (hc0 : 0 < c) (hcb : c < q ^ p) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q ^ s) :
    sc (L (q ^ p) c M R (k * q ^ s) r) =
      M * (k + (D (q ^ (p - s)) k (c % (q ^ (p - s)))).card) +
        (if r ∈ lowM5 q p s k c then 0 else 1) := by
  have hQ := two_le_pow_sub q p s hq hsp
  have hqs : 2 ≤ q ^ s := le_trans hq (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs0)
  have hb : q ^ p = q ^ (p - s) * q ^ s := by rw [← pow_add, Nat.sub_add_cancel hsp.le]
  have hc : c < q ^ (p - s) * q ^ s := hb ▸ hcb
  have hkb : Nat.Coprime k (q ^ p) := Nat.Coprime.pow_right p hkq
  have hkQ : Nat.Coprime k (q ^ (p - s)) := Nat.Coprime.pow_right _ hkq
  rw [sc_eq_card_Kn hb rfl hk hQ hqs hc0 hc hM R r hR hr hkb,
    card_Kn_closed hb rfl hk hQ hqs hc0 hc hM hR hr hkQ]
  congr 1
  have hlow := mem_lowM5_iff q p s k c r hk hq hsp hr
  by_cases h : r % k ∈ D (q ^ (p - s)) k (c % q ^ (p - s)) ∧
      (q ^ s = 2 ∨ r / k = c / q ^ (p - s))
  · rw [if_pos h, if_pos (hlow.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hlow.1 h'))]

/-- 与 `Long.lean` 的 `M3` 逐字相同的陈述（`M5` 取 `p = 2`、`s = 1`）。 -/
theorem M3_main (q c M R k r : ℕ)
    (hq : 2 ≤ q) (hc0 : 0 < c) (hcb : c < q ^ 2) (hM : 2 ≤ M) (hR : R < M)
    (hk : 0 < k) (hkq : Nat.Coprime k q) (hr : r < k * q) :
    sc (L (q ^ 2) c M R (k * q) r) =
      M * (k + (D q k (c % q)).card) +
        (if r ∈ lowM3 q k c then 0 else 1) := by
  have h := M5_main q 2 1 c M R k r hq le_rfl le_rfl (by norm_num) hc0 hcb hM hR hk hkq
    (by rw [pow_one]; exact hr)
  rw [pow_one] at h
  rw [lowM3_eq_lowM5]
  exact h

end EJC28P12
