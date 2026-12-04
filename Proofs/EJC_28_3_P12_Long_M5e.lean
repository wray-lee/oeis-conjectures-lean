import Proofs.EJC_28_3_P12_Long_M5d

/-!
# EJC 28(3) P3.12 长文 B：按层计数（M5-proof.md 定理 4.20）

`range Kn` 写成各层 `layer β` 的不交并；第 `β` 层的键数：
* `β ≠ β_r`：`M (1 + [β ∈ D])`；
* `β = β_r ∉ D`：`M + 1`；
* `β = β_r ∈ D`：`2M + [c₁ ≠ α_r ∧ q^s ≥ 3]`。
-/

namespace EJC28P12

open Classical

/-! ### 小工具 -/

def other (a : ℕ) : ℕ := if a = 0 then 1 else 0

lemma other_ne (a : ℕ) : other a ≠ a := by unfold other; split_ifs <;> omega

lemma other_lt {qs : ℕ} (hqs : 2 ≤ qs) (a : ℕ) : other a < qs := by
  unfold other; split_ifs <;> omega

def third (a a' : ℕ) : ℕ := if a ≠ 0 ∧ a' ≠ 0 then 0 else if a ≠ 1 ∧ a' ≠ 1 then 1 else 2

lemma third_ne (a a' : ℕ) : third a a' ≠ a ∧ third a a' ≠ a' := by
  unfold third; split_ifs <;> omega

lemma third_lt {qs : ℕ} (h : 3 ≤ qs) (a a' : ℕ) : third a a' < qs := by
  unfold third; split_ifs <;> omega

lemma exists_pred_mod (M y : ℕ) (hM : 0 < M) (hy : y < M) : ∃ x < M, (x + 1) % M = y := by
  refine ⟨(y + M - 1) % M, Nat.mod_lt _ hM, ?_⟩
  rw [Nat.mod_add_mod, show y + M - 1 + 1 = y + M by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hy]

lemma mem4 {A : Finset ℕ} {B : Finset Bool} {C : Finset ℕ} {E : Finset Bool}
    {a : ℕ} {s : Bool} {y : ℕ} {z : Bool} :
    ((a, s, y, z) : ℕ × Bool × ℕ × Bool) ∈ A ×ˢ B ×ˢ C ×ˢ E ↔
      a ∈ A ∧ s ∈ B ∧ y ∈ C ∧ z ∈ E := by
  simp only [Finset.mem_product]

lemma mk_eq_r_iff {k : ℕ} (hk : 0 < k) {α β r : ℕ} (hβ : β < k) :
    α * k + β = r ↔ β = r % k ∧ α = r / k := by
  constructor
  · rintro rfl
    exact ⟨by rw [mul_add_mod_self, Nat.mod_eq_of_lt hβ], by rw [mul_add_div_self α k β hk hβ]⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact Nat.div_add_mod' r k

/-! ### 层 -/

section

variable {b m Q qs k c M R r : ℕ}

lemma Kf_mk (hk : 0 < k) (α β x : ℕ) (hβ : β < k) :
    Kf b m Q k c M R r (α * k + β) x =
      if inD b m Q c β then (β, decide (α = c / Q), x, decide (α * k + β = r ∧ x = R))
      else (β, false, (if allc0 b m Q c β ∧ α = c / Q then (x + 1) % M else x),
        decide (α * k + β = r ∧ x = R)) := by
  unfold Kf
  rw [mul_add_mod_self, Nat.mod_eq_of_lt hβ, mul_add_div_self α k β hk hβ]

end

/-- 第 `β` 层的键集。 -/
noncomputable def layer (b m Q k c M R r qs β : ℕ) : Finset (ℕ × Bool × ℕ × Bool) :=
  ((Finset.range qs) ×ˢ (Finset.range M)).image
    (fun p => Kf b m Q k c M R r (p.1 * k + β) p.2)

section

variable {b m Q qs k c M R r : ℕ}

lemma mem_layer {β : ℕ} {t : ℕ × Bool × ℕ × Bool} :
    t ∈ layer b m Q k c M R r qs β ↔
      ∃ α < qs, ∃ x < M, Kf b m Q k c M R r (α * k + β) x = t := by
  unfold layer
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨α, x⟩, hp, h⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact ⟨α, hp.1, x, hp.2, h⟩
  · rintro ⟨α, hα, x, hx, h⟩
    exact ⟨(α, x), Finset.mem_product.2 ⟨Finset.mem_range.2 hα, Finset.mem_range.2 hx⟩, h⟩

lemma fst_of_mem_layer (hk : 0 < k) {β : ℕ} (hβ : β < k) {t : ℕ × Bool × ℕ × Bool}
    (ht : t ∈ layer b m Q k c M R r qs β) : t.1 = β := by
  obtain ⟨α, -, x, -, rfl⟩ := mem_layer.1 ht
  rw [Kf_fst, mul_add_mod_self, Nat.mod_eq_of_lt hβ]

lemma range_Kn_eq (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hqs : 2 ≤ qs)
    (hQ : 2 ≤ Q) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) :
    Set.range (Kn b m Q k c M R r) =
      ↑((Finset.range k).biUnion (layer b m Q k c M R r qs)) := by
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos hk (by omega)
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hcb : c < b := by rw [hb]; exact hc
  ext t
  rw [Finset.mem_coe, Finset.mem_biUnion]
  constructor
  · rintro ⟨N, rfl⟩
    refine ⟨N % m % k, Finset.mem_range.2 (Nat.mod_lt _ hk), mem_layer.2
      ⟨N % m / k, Nat.div_lt_of_lt_mul (by rw [← hm]; exact Nat.mod_lt _ hm0),
        chi b c M (N / m), chi_lt b c M (by omega) _, ?_⟩⟩
    unfold Kn
    rw [Nat.div_add_mod' (N % m) k]
  · rintro ⟨β, hβ, ht⟩
    rw [Finset.mem_range] at hβ
    obtain ⟨α, hα, x, hx, rfl⟩ := mem_layer.1 ht
    obtain ⟨A, hA⟩ := chi_pad b c M 0 0 x hb2 (by omega) hcb hM (by rw [pow_zero]; exact one_pos) hx
    rw [pow_zero, mul_one, add_zero] at hA
    have hlt : α * k + β < m := by
      have h1 := Nat.mul_le_mul_right k (show α + 1 ≤ qs from hα)
      rw [Nat.add_mul, one_mul] at h1
      rw [hm, mul_comm k qs]
      omega
    refine ⟨m * A + (α * k + β), ?_⟩
    unfold Kn
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hm0, Nat.div_eq_of_lt hlt,
      add_zero, hA]

lemma card_range_Kn_sum (hb : b = Q * qs) (hm : m = k * qs) (hk : 0 < k) (hqs : 2 ≤ qs)
    (hQ : 2 ≤ Q) (hc0 : 0 < c) (hc : c < Q * qs) (hM : 2 ≤ M) :
    Nat.card (Set.range (Kn b m Q k c M R r)) =
      ∑ β ∈ Finset.range k, (layer b m Q k c M R r qs β).card := by
  rw [range_Kn_eq hb hm hk hqs hQ hc0 hc hM, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_biUnion]
  intro β hβ β' hβ' hne
  show Disjoint (layer b m Q k c M R r qs β) (layer b m Q k c M R r qs β')
  rw [Finset.disjoint_left]
  intro t ht ht'
  exact hne ((fst_of_mem_layer hk (Finset.mem_range.1 hβ) ht).symm.trans
    (fst_of_mem_layer hk (Finset.mem_range.1 hβ') ht'))

end

end EJC28P12
