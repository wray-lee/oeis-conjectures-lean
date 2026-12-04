import Proofs.EJC_28_3_P12_Long_M5c

/-!
# EJC 28(3) P3.12 长文 B：`D_Q` 的刻画（M5-proof.md 引理 2.2）

`inD`（`g_β` 取到 `c0` 且非常值）恰为 `β ∈ D Q k c0`。

* `gd_eq`：`⌊(β b + d) / m⌋ = ⌊(β Q + ⌊d / qs⌋) / k⌋`，进位只经 `e = ⌊d/qs⌋ ∈ [0, Q)` 依赖 `d`；
* `inDe_iff_mem_D`：`(∃ e < Q, ⌊(βQ+e)/k⌋ = c0) ∧ (∃ e < Q, ⌊(βQ+e)/k⌋ ≠ c0) ↔ β ∈ D`
  （`←` 用 `gcd(k, Q) = 1` 排除 `Q ∣ jk`；`→` 不用互素）；
* `filter_inD_eq_D`：`{β < k | inD β} = D`。
-/

namespace EJC28P12

lemma div_eq_of_bounds {x k j : ℕ} (hk : 0 < k) (h1 : j * k ≤ x) (h2 : x < (j + 1) * k) :
    x / k = j := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).2 h2)
  · exact (Nat.le_div_iff_mul_le hk).2 h1

section

variable {b m Q qs k : ℕ}

lemma gd_eq (hb : b = Q * qs) (hm : m = k * qs) (hqs : 0 < qs) (β d : ℕ) :
    gd b m β d = (β * Q + d / qs) / k := by
  unfold gd
  have e1 : β * b + d = qs * (β * Q) + d := by rw [hb]; ring
  rw [e1, hm, mul_comm k qs, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hqs]

lemma inD_iff_e (hb : b = Q * qs) (hm : m = k * qs) (hqs : 0 < qs) (c β : ℕ) :
    inD b m Q c β ↔
      (∃ e < Q, (β * Q + e) / k = c % Q) ∧ ∃ e < Q, (β * Q + e) / k ≠ c % Q := by
  have hdq : ∀ d, d < b → d / qs < Q := fun d hd =>
    Nat.div_lt_of_lt_mul (by rw [hb, mul_comm] at hd; exact hd)
  have hqd : ∀ e, e < Q → e * qs < b ∧ e * qs / qs = e := fun e he => by
    refine ⟨?_, Nat.mul_div_cancel e hqs⟩
    rw [hb]
    exact Nat.mul_lt_mul_of_pos_right he hqs
  unfold inD
  simp only [gd_eq hb hm hqs]
  constructor
  · rintro ⟨⟨d1, hd1, h1⟩, ⟨d2, hd2, h2⟩⟩
    exact ⟨⟨d1 / qs, hdq d1 hd1, h1⟩, ⟨d2 / qs, hdq d2 hd2, h2⟩⟩
  · rintro ⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩
    obtain ⟨hb1, hq1⟩ := hqd e1 he1
    obtain ⟨hb2, hq2⟩ := hqd e2 he2
    exact ⟨⟨e1 * qs, hb1, by rw [hq1]; exact h1⟩, ⟨e2 * qs, hb2, by rw [hq2]; exact h2⟩⟩

end

/-- 引理 2.2（a ⇔ b）的算术形式。 -/
lemma inDe_iff_mem_D (Q k c0 β : ℕ) (hQ : 2 ≤ Q) (hk : 0 < k) (hkQ : Nat.Coprime k Q)
    (hc0 : c0 < Q) (hβ : β < k) :
    ((∃ e < Q, (β * Q + e) / k = c0) ∧ ∃ e < Q, (β * Q + e) / k ≠ c0) ↔ β ∈ D Q k c0 := by
  unfold D
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩
    rcases Nat.lt_or_gt_of_ne h2 with hlt | hgt
    · -- `g(e2) < c0 = g(e1)`：跳到 `c0` 的点给 `β = ⌊c0 k / Q⌋`
      have hlo : β * Q + e2 < c0 * k := (Nat.div_lt_iff_lt_mul hk).1 hlt
      have hhi : c0 * k ≤ β * Q + e1 := (Nat.le_div_iff_mul_le hk).1 h1.ge
      have hc0pos : c0 ≠ 0 := by
        intro h
        rw [h] at hlt
        exact Nat.not_lt_zero _ hlt
      refine ⟨c0, ?_, ?_⟩
      · unfold J
        rw [if_neg hc0pos, Finset.mem_inter, Finset.mem_Icc]
        exact ⟨Finset.mem_insert_self _ _, by omega, by omega⟩
      · apply div_eq_of_bounds (by omega)
        · omega
        · rw [show (β + 1) * Q = β * Q + Q by ring]; omega
    · -- `g(e2) > c0 = g(e1)`：跳到 `c0 + 1` 的点给 `β = ⌊(c0+1) k / Q⌋`
      have hhi : (c0 + 1) * k ≤ β * Q + e2 := (Nat.le_div_iff_mul_le hk).1 hgt
      have hlo : β * Q + e1 < (c0 + 1) * k :=
        (Nat.div_lt_iff_lt_mul hk).1 (by rw [h1]; omega)
      have hβQ : (β + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q hβ
      rw [Nat.add_mul, one_mul] at hβQ
      have hc1 : c0 + 1 < Q := by
        by_contra hcon
        have : Q * k ≤ (c0 + 1) * k := Nat.mul_le_mul_right k (by omega)
        rw [mul_comm Q k] at this
        omega
      refine ⟨c0 + 1, ?_, ?_⟩
      · unfold J
        split_ifs with hz
        · rw [hz]; exact Finset.mem_singleton_self 1
        · rw [Finset.mem_inter, Finset.mem_Icc]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by omega, by omega⟩
      · apply div_eq_of_bounds (by omega)
        · omega
        · rw [show (β + 1) * Q = β * Q + Q by ring]; omega
  · rintro ⟨j, hj, hjβ⟩
    obtain ⟨hj1, hjQ⟩ := J_subset Q c0 j hQ hc0 hj
    -- `jk = βQ + e*`，`1 ≤ e* ≤ Q - 1`
    have hdm := Nat.div_add_mod (j * k) Q
    rw [hjβ] at hdm
    have hmodlt : j * k % Q < Q := Nat.mod_lt _ (by omega)
    have hmod0 : j * k % Q ≠ 0 := by
      intro h0
      have hdvd : Q ∣ j * k := Nat.dvd_of_mod_eq_zero h0
      have hQj : Q ∣ j := Nat.Coprime.dvd_of_dvd_mul_right hkQ.symm hdvd
      have := Nat.le_of_dvd (by omega) hQj
      omega
    have hjk : k ≤ j * k := Nat.le_mul_of_pos_left k (by omega)
    have hval1 : (β * Q + j * k % Q) / k = j := by
      have e : β * Q + j * k % Q = j * k := by rw [mul_comm β Q]; exact hdm
      rw [e, Nat.mul_div_cancel j hk]
    have hval2 : (β * Q + (j * k % Q - 1)) / k = j - 1 := by
      have e : β * Q + (j * k % Q - 1) = j * k - 1 := by rw [mul_comm β Q]; omega
      rw [e]
      apply div_eq_of_bounds hk
      · have : (j - 1) * k = j * k - k := by rw [Nat.sub_mul, one_mul]
        omega
      · rw [show j - 1 + 1 = j by omega]; omega
    have he1 : j * k % Q < Q := hmodlt
    have he2 : j * k % Q - 1 < Q := by omega
    unfold J at hj
    split_ifs at hj with hz
    · rw [Finset.mem_singleton] at hj
      subst hj
      refine ⟨⟨_, he2, by rw [hval2, hz]⟩, ⟨_, he1, by rw [hval1, hz]; omega⟩⟩
    · rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj.1 with h | h
      · subst h
        exact ⟨⟨_, he1, hval1⟩, ⟨_, he2, by rw [hval2]; omega⟩⟩
      · subst h
        exact ⟨⟨_, he2, by rw [hval2]; omega⟩, ⟨_, he1, by rw [hval1]; omega⟩⟩

section

variable {b m Q qs k : ℕ}

/-- `{β < k | inD β} = D`。 -/
lemma inD_iff_mem_D (hb : b = Q * qs) (hm : m = k * qs) (hqs : 0 < qs) (hQ : 2 ≤ Q)
    (hk : 0 < k) (hkQ : Nat.Coprime k Q) (c β : ℕ) (hβ : β < k) :
    inD b m Q c β ↔ β ∈ D Q k (c % Q) := by
  rw [inD_iff_e hb hm hqs]
  exact inDe_iff_mem_D Q k (c % Q) β hQ hk hkQ (Nat.mod_lt _ (by omega)) hβ

open Classical in
lemma filter_inD_eq_D (hb : b = Q * qs) (hm : m = k * qs) (hqs : 0 < qs) (hQ : 2 ≤ Q)
    (hk : 0 < k) (hkQ : Nat.Coprime k Q) (c : ℕ) :
    (Finset.range k).filter (fun β => inD b m Q c β) = D Q k (c % Q) := by
  ext β
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hβ, h⟩
    exact (inD_iff_mem_D hb hm hqs hQ hk hkQ c β hβ).1 h
  · intro h
    have hβ := D_lt Q k (c % Q) β hQ (Nat.mod_lt _ (by omega)) h hk
    exact ⟨hβ, (inD_iff_mem_D hb hm hqs hQ hk hkQ c β hβ).2 h⟩

end

end EJC28P12
