import Proofs.EJC_28_3_P12_Long_M5e

/-!
# EJC 28(3) P3.12 长文 B：各层键集的显式形式（定理 4.20 的逐型清点）

* A：`β ≠ β_r`、`inD β`：`2M`；
* B：`β ≠ β_r`、`¬inD β`：`M`；
* C：`β = β_r`、`¬inD β`：`M + 1`；
* D1/D2/D3：`β = β_r`、`inD β`，按 `c₁ = α_r`、`c₁ ≠ α_r ∧ q^s ≥ 3`、`c₁ ≠ α_r ∧ q^s = 2`。
-/

namespace EJC28P12

open Classical

section

variable {b m Q qs k c M R r : ℕ}

lemma layer_A (hk : 0 < k) (hqs : 2 ≤ qs) (hc1 : c / Q < qs) {β : ℕ} (hβ : β < k)
    (hne : β ≠ r % k) (hD : inD b m Q c β) :
    layer b m Q k c M R r qs β =
      {β} ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.range M ×ˢ {false} := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, mem4]
  simp only [Finset.mem_singleton, Finset.mem_univ, Finset.mem_range, true_and]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -, h3, h4⟩ := h
    refine ⟨h1.symm, h3 ▸ hx, ?_⟩
    rw [← h4]
    exact decide_eq_false (fun h => hne ((mk_eq_r_iff hk hβ).1 h.1).1)
  · rintro ⟨rfl, hy, rfl⟩
    cases s
    · refine ⟨other (c / Q), other_lt hqs _, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_false (other_ne _), rfl,
        decide_eq_false (fun h => hne ((mk_eq_r_iff hk hβ).1 h.1).1)⟩
    · refine ⟨c / Q, hc1, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_true rfl, rfl,
        decide_eq_false (fun h => hne ((mk_eq_r_iff hk hβ).1 h.1).1)⟩

lemma layer_B (hk : 0 < k) (hqs : 2 ≤ qs) (hM0 : 0 < M) {β : ℕ} (hβ : β < k)
    (hne : β ≠ r % k) (hD : ¬ inD b m Q c β) :
    layer b m Q k c M R r qs β = {β} ×ˢ {false} ×ˢ Finset.range M ×ˢ {false} := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, mem4]
  simp only [Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1.symm, h2.symm, ?_, ?_⟩
    · rw [← h3]
      split_ifs
      · exact Nat.mod_lt _ hM0
      · exact hx
    · rw [← h4]
      exact decide_eq_false (fun h => hne ((mk_eq_r_iff hk hβ).1 h.1).1)
  · rintro ⟨rfl, rfl, hy, rfl⟩
    refine ⟨other (c / Q), other_lt hqs _, y, hy, ?_⟩
    rw [Kf_mk hk _ _ y hβ, if_neg hD, if_neg (fun h => other_ne _ h.2), Prod.mk.injEq,
      Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨rfl, rfl, rfl, decide_eq_false (fun h => hne ((mk_eq_r_iff hk hβ).1 h.1).1)⟩

lemma layer_C (hk : 0 < k) (hqs : 2 ≤ qs) (hM0 : 0 < M) (hR : R < M) (har : r / k < qs)
    {β : ℕ} (hβ : β < k) (hβr : β = r % k) (hD : ¬ inD b m Q c β) :
    layer b m Q k c M R r qs β =
      ({β} ×ˢ {false} ×ˢ Finset.range M ×ˢ {false}) ∪
        {(β, false, (if allc0 b m Q c β ∧ r / k = c / Q then (R + 1) % M else R), true)} := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, Finset.mem_union, mem4]
  simp only [Finset.mem_singleton, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hacc : α = r / k ∧ x = R
    · right
      obtain ⟨hα', hx'⟩ := hacc
      refine ⟨h1.symm, h2.symm, by rw [← h3, hα', hx'], ?_⟩
      rw [← h4]
      exact decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, hα'⟩, hx'⟩
    · left
      refine ⟨h1.symm, h2.symm, ?_, ?_⟩
      · rw [← h3]
        split_ifs
        · exact Nat.mod_lt _ hM0
        · exact hx
      · rw [← h4]
        exact decide_eq_false (fun h => hacc ⟨((mk_eq_r_iff hk hβ).1 h.1).2, h.2⟩)
  · rintro (⟨rfl, rfl, hy, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · have hacc : ∀ x, ¬ (other (r / k) * k + β' = r ∧ x = R) :=
        fun x h => other_ne _ ((mk_eq_r_iff hk hβ).1 h.1).2
      by_cases hh : allc0 b m Q c β' ∧ other (r / k) = c / Q
      · obtain ⟨x, hx, hxy⟩ := exists_pred_mod M y hM0 hy
        refine ⟨other (r / k), other_lt hqs _, x, hx, ?_⟩
        rw [Kf_mk hk _ _ x hβ, if_neg hD, if_pos hh, hxy, Prod.mk.injEq, Prod.mk.injEq,
          Prod.mk.injEq]
        exact ⟨rfl, rfl, rfl, decide_eq_false (hacc x)⟩
      · refine ⟨other (r / k), other_lt hqs _, y, hy, ?_⟩
        rw [Kf_mk hk _ _ y hβ, if_neg hD, if_neg hh, Prod.mk.injEq, Prod.mk.injEq,
          Prod.mk.injEq]
        exact ⟨rfl, rfl, rfl, decide_eq_false (hacc y)⟩
    · refine ⟨r / k, har, R, hR, ?_⟩
      rw [Kf_mk hk _ _ R hβ, if_neg hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, rfl⟩, rfl⟩⟩

lemma layer_D1 (hk : 0 < k) (hqs : 2 ≤ qs) (hR : R < M) (hc1 : c / Q < qs)
    {β : ℕ} (hβ : β < k) (hβr : β = r % k) (hD : inD b m Q c β) (hca : c / Q = r / k) :
    layer b m Q k c M R r qs β =
      {(β, true, R, true)} ∪ ({β} ×ˢ {true} ×ˢ (Finset.range M).erase R ×ˢ {false}) ∪
        ({β} ×ˢ {false} ×ˢ Finset.range M ×ˢ {false}) := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, Finset.mem_union, Finset.mem_union, mem4, mem4]
  simp only [Finset.mem_singleton, Finset.mem_range, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hαc : α = c / Q
    · by_cases hxR : x = R
      · left; left
        refine ⟨h1.symm, by rw [← h2]; exact decide_eq_true hαc, by rw [← h3]; exact hxR, ?_⟩
        rw [← h4]
        exact decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, hαc.trans hca⟩, hxR⟩
      · left; right
        refine ⟨h1.symm, by rw [← h2]; exact decide_eq_true hαc,
          ⟨by rw [← h3]; exact hxR, by rw [← h3]; exact hx⟩, ?_⟩
        rw [← h4]
        exact decide_eq_false (fun h => hxR h.2)
    · right
      refine ⟨h1.symm, by rw [← h2]; exact decide_eq_false hαc, by rw [← h3]; exact hx, ?_⟩
      rw [← h4]
      exact decide_eq_false (fun h => hαc (((mk_eq_r_iff hk hβ).1 h.1).2.trans hca.symm))
  · rintro ((⟨rfl, rfl, hyR, rfl⟩ | ⟨rfl, rfl, ⟨hyR, hy⟩, rfl⟩) | ⟨rfl, rfl, hy, rfl⟩)
    · refine ⟨c / Q, hc1, y, by rw [hyR]; exact hR, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_true rfl, rfl, decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, hca⟩, hyR⟩⟩
    · refine ⟨c / Q, hc1, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_true rfl, rfl, decide_eq_false (fun h => hyR h.2)⟩
    · refine ⟨other (c / Q), other_lt hqs _, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_false (other_ne _), rfl, decide_eq_false
        (fun h => other_ne _ (((mk_eq_r_iff hk hβ).1 h.1).2.trans hca.symm))⟩

lemma layer_D2 (hk : 0 < k) (hq3 : 3 ≤ qs) (hR : R < M) (hc1 : c / Q < qs) (har : r / k < qs)
    {β : ℕ} (hβ : β < k) (hβr : β = r % k) (hD : inD b m Q c β) (hca : c / Q ≠ r / k) :
    layer b m Q k c M R r qs β =
      {(β, false, R, true)} ∪ ({β} ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.range M ×ˢ {false}) := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, Finset.mem_union, mem4]
  simp only [Finset.mem_singleton, Finset.mem_range, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hacc : α = r / k ∧ x = R
    · left
      obtain ⟨hα', hx'⟩ := hacc
      refine ⟨h1.symm, ?_, by rw [← h3]; exact hx', ?_⟩
      · rw [← h2]; exact decide_eq_false (fun h => hca (h.symm.trans hα'))
      · rw [← h4]; exact decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, hα'⟩, hx'⟩
    · right
      refine ⟨h1.symm, by rw [← h3]; exact hx, ?_⟩
      rw [← h4]
      exact decide_eq_false (fun h => hacc ⟨((mk_eq_r_iff hk hβ).1 h.1).2, h.2⟩)
  · rintro (⟨rfl, rfl, hyR, rfl⟩ | ⟨rfl, hy, rfl⟩)
    · refine ⟨r / k, har, y, by rw [hyR]; exact hR, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_false (fun h => hca h.symm), rfl,
        decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, rfl⟩, hyR⟩⟩
    · cases s
      · refine ⟨third (c / Q) (r / k), third_lt hq3 _ _, y, hy, ?_⟩
        rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨rfl, decide_eq_false (third_ne _ _).1, rfl,
          decide_eq_false (fun h => (third_ne _ _).2 ((mk_eq_r_iff hk hβ).1 h.1).2)⟩
      · refine ⟨c / Q, hc1, y, hy, ?_⟩
        rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨rfl, decide_eq_true rfl, rfl,
          decide_eq_false (fun h => hca ((mk_eq_r_iff hk hβ).1 h.1).2)⟩

lemma layer_D3 (hk : 0 < k) (hq2 : qs = 2) (hR : R < M) (hc1 : c / Q < qs) (har : r / k < qs)
    {β : ℕ} (hβ : β < k) (hβr : β = r % k) (hD : inD b m Q c β) (hca : c / Q ≠ r / k) :
    layer b m Q k c M R r qs β =
      {(β, false, R, true)} ∪ ({β} ×ˢ {true} ×ˢ Finset.range M ×ˢ {false}) ∪
        ({β} ×ˢ {false} ×ˢ (Finset.range M).erase R ×ˢ {false}) := by
  ext ⟨β', s, y, a⟩
  rw [mem_layer, Finset.mem_union, Finset.mem_union, mem4, mem4]
  simp only [Finset.mem_singleton, Finset.mem_range, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨α, hα, x, hx, h⟩
    rw [Kf_mk hk α β x hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hacc : α = r / k ∧ x = R
    · left; left
      obtain ⟨hα', hx'⟩ := hacc
      refine ⟨h1.symm, ?_, by rw [← h3]; exact hx', ?_⟩
      · rw [← h2]; exact decide_eq_false (fun h => hca (h.symm.trans hα'))
      · rw [← h4]; exact decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, hα'⟩, hx'⟩
    · have hf : decide (α * k + β = r ∧ x = R) = false :=
        decide_eq_false (fun h => hacc ⟨((mk_eq_r_iff hk hβ).1 h.1).2, h.2⟩)
      by_cases hαc : α = c / Q
      · left; right
        exact ⟨h1.symm, by rw [← h2]; exact decide_eq_true hαc, by rw [← h3]; exact hx,
          by rw [← h4]; exact hf⟩
      · right
        have hαr : α = r / k := by
          have e1 : α < 2 := hq2 ▸ hα
          have e2 : c / Q < 2 := hq2 ▸ hc1
          have e3 : r / k < 2 := hq2 ▸ har
          generalize c / Q = u at e2 hca hαc
          generalize r / k = v at e3 hca ⊢
          omega
        have hxR : x ≠ R := fun h => hacc ⟨hαr, h⟩
        exact ⟨h1.symm, by rw [← h2]; exact decide_eq_false hαc,
          ⟨by rw [← h3]; exact hxR, by rw [← h3]; exact hx⟩, by rw [← h4]; exact hf⟩
  · rintro ((⟨rfl, rfl, hyR, rfl⟩ | ⟨rfl, rfl, hy, rfl⟩) | ⟨rfl, rfl, ⟨hyR, hy⟩, rfl⟩)
    · refine ⟨r / k, har, y, by rw [hyR]; exact hR, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_false (fun h => hca h.symm), rfl,
        decide_eq_true ⟨(mk_eq_r_iff hk hβ).2 ⟨hβr, rfl⟩, hyR⟩⟩
    · refine ⟨c / Q, hc1, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_true rfl, rfl,
        decide_eq_false (fun h => hca ((mk_eq_r_iff hk hβ).1 h.1).2)⟩
    · refine ⟨r / k, har, y, hy, ?_⟩
      rw [Kf_mk hk _ _ y hβ, if_pos hD, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨rfl, decide_eq_false (fun h => hca h.symm), rfl,
        decide_eq_false (fun h => hyR h.2)⟩

end

end EJC28P12
