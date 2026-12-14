import Proofs.NCTD_CardAcc

/-!
# r41 NCTD 计数：`card_predKeys`
-/

namespace NCTD

open EJC28P12

lemma cp_tag_iso (b M R k r s : ℕ) : ∀ y ∈ isoKeys b M R k r s, y.2.1 = 4 := by
  intro y hy
  by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
  · unfold isoKeys at hy; rw [if_pos hiso] at hy
    by_cases hacc : TD.thresh b k < r ∧ r % (k / Bpart b k) = s
    · rw [if_pos hacc] at hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (⟨ν, -, hν⟩ | rfl | rfl)
      · rw [← hν]
      · rfl
      · rfl
    · rw [if_neg hacc] at hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.union_empty] at hy
      obtain ⟨ν, -, hν⟩ := hy
      rw [← hν]
  · unfold isoKeys at hy; rw [if_neg hiso] at hy; simp at hy

lemma cp_tag_orph (b M R k r s : ℕ) : ∀ y ∈ orphKeys b M R k r s, y.2.1 = 3 := by
  intro y hy
  unfold orphKeys at hy
  by_cases hco : 1 < L1nc b k ∧ s = sT b k
  · rw [if_pos hco] at hy; obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hy; rfl
  · rw [if_neg hco] at hy; simp at hy

lemma cp_tag_full (b M R k r s : ℕ) : ∀ y ∈ fullKeys b M R k r s, y.2.1 = 2 := by
  intro y hy
  unfold fullKeys at hy
  by_cases hcf : L1nc b k = 1 ∧ s = sT b k
  · rw [if_pos hcf] at hy; obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy; rfl
  · rw [if_neg hcf] at hy; simp at hy

lemma cp_props_acc (b M R k r s : ℕ) : ∀ y ∈ accKeys b M R k r s, y.2.2.2.1 = 1 ∧ y.2.1 = 0 := by
  intro y hy
  by_cases hA1 : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
      ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s)
  · unfold accKeys at hy
    rw [if_pos hA1] at hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with h | h
    · rcases h with rfl | h
      · exact ⟨rfl, rfl⟩
      · by_cases hB1 : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
        · obtain ⟨h1, -, -⟩ := hB1
          obtain ⟨-, h2, -⟩ := hA1
          omega
        · rw [if_neg hB1] at h; simp at h
    · by_cases hC1 : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)
      · rw [if_pos hC1] at h
        by_cases hcr : sStar b k < s
        · rw [if_pos hcr] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
        · rw [if_neg hcr] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rw [if_neg hC1] at h; simp at h
  · unfold accKeys at hy
    rw [if_neg hA1] at hy
    simp only [Finset.mem_union, Finset.notMem_empty, false_or] at hy
    by_cases hB1 : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
    · rw [if_pos hB1] at hy
      by_cases hC1 : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)
      · rw [if_pos hC1] at hy
        by_cases hcr : sStar b k < s
        · rw [if_pos hcr] at hy
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with (rfl | rfl) | (rfl | rfl) <;> exact ⟨rfl, rfl⟩
        · rw [if_neg hcr] at hy
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with (rfl | rfl) | (rfl | rfl) <;> exact ⟨rfl, rfl⟩
      · rw [if_neg hC1] at hy
        simp only [Finset.mem_singleton] at hy
        simp_all
    · rw [if_neg hB1] at hy
      simp only [Finset.notMem_empty, false_or] at hy
      by_cases hC1 : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)
      · rw [if_pos hC1] at hy
        by_cases hcr : sStar b k < s
        · rw [if_pos hcr] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact ⟨rfl, rfl⟩
        · rw [if_neg hcr] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · rw [if_neg hC1] at hy; simp at hy

lemma cp_disj_nxt (b M R k r s : ℕ) : Disjoint (mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s ∪
    fullKeys b M R k r s ∪ accKeys b M R k r s) (nxtKeys b M R k r s) := by
  rw [Finset.disjoint_left]
  intro y hy hy2
  have hy1 : y ∈ mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s ∪
      fullKeys b M R k r s ∪ accKeys b M R k r s := hy
  have hnxt : y.1 = s ∧ y.2.1 = 0 ∧ y.2.2.2.1 = 0 ∧ y.2.2.2.2 = 1 ∧
      (y.2.2.1 = R ∨ y.2.2.1 = (R + 1) % M) ∧
      sStar b k < s ∧ succHits b k r s = true := by
    by_cases h : sStar b k < s ∧ succHits b k r s = true
    · unfold nxtKeys at hy2
      rw [if_pos h] at hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
      rcases hy2 with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, h.1, h.2⟩
      · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl, h.1, h.2⟩
    · unfold nxtKeys at hy2
      rw [if_neg h] at hy2
      simp at hy2
  obtain ⟨hy1s, hy1tag, hy1acc, hy1nxt, -, hsS, -⟩ := hnxt
  simp only [Finset.mem_union] at hy1
  rcases hy1 with ((((h1 | h2) | h3) | h4) | h5)
  · -- mf
    have hm := (mf_mem_iff b M R k r s y).1 h1
    omega
  · have htag := cp_tag_iso b M R k r s y h2
    omega
  · have htag := cp_tag_orph b M R k r s y h3
    omega
  · have htag := cp_tag_full b M R k r s y h4
    omega
  · have hacc1 : y.2.2.2.1 = 1 := (cp_props_acc b M R k r s y h5).1
    omega

lemma cp_acc_cases (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hy : y ∈ accKeys b M R k r s) :
    (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
      ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s)) ∨
    (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) ∨
    (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
      ¬ (1 < L1nc b k ∧ s = sStar b k)) := by
  by_cases hA1 : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
      ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s)
  · exact Or.inl hA1
  · by_cases hB1 : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
    · exact Or.inr (Or.inl hB1)
    · by_cases hC1 : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)
      · exact Or.inr (Or.inr hC1)
      · unfold accKeys at hy
        rw [if_neg hA1, if_neg hB1, if_neg hC1] at hy
        simp at hy

lemma cp_mf_acc_disj (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    Disjoint (mfKeys b M R k r s) (accKeys b M R k r s) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  have hacc1 : y.2.2.2.1 = 1 := (cp_props_acc b M R k r s y hy2).1
  have hm := (mf_mem_iff b M R k r s y).1 hy1
  have hmacc := hm.2.2.2.2
  have hdip : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = s ∧
      s = sStar b k ∧ y.2.2.1 = R := by
    by_contra hcon
    rw [if_neg hcon] at hmacc
    omega
  obtain ⟨hB2, hα0, hmod, hsStar, -⟩ := hdip
  have hdecomp := Nat.div_add_mod r (k / Bpart b k)
  rw [hα0, hmod] at hdecomp
  simp at hdecomp
  have htge : k / Bpart b k ≤ TD.thresh b k := by
    rw [t_decomp b k hb hk1 hk2 hk3]
    have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb (hkpos_of b k hk1) hk2
    have hle : k / Bpart b k ≤ (Bpart b k - 1) * (k / Bpart b k) := by
      calc k / Bpart b k = 1 * (k / Bpart b k) := by rw [Nat.one_mul]
        _ ≤ (Bpart b k - 1) * (k / Bpart b k) := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases cp_acc_cases b M R k r s y hy2 with hA | hB | hC
  · exact hA.2.2 ⟨hB2, hα0, hsStar, hmod⟩
  · obtain ⟨h1, -, -⟩ := hB
    omega
  · obtain ⟨h1, -, -⟩ := hC
    omega

lemma cp_union_card (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    (mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s ∪
      fullKeys b M R k r s ∪ accKeys b M R k r s).card =
      (mfKeys b M R k r s).card + (isoKeys b M R k r s).card +
      (orphKeys b M R k r s).card + (fullKeys b M R k r s).card +
      (accKeys b M R k r s).card := by
  have hd_acc : Disjoint (mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s ∪
      fullKeys b M R k r s) (accKeys b M R k r s) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_union] at hy1
    rcases hy1 with (((h1 | h2) | h3) | h4)
    · exact (Finset.disjoint_left.1 (cp_mf_acc_disj b M R k r s hb hM hR hk1 hk2 hk3 hr hs) h1) hy2
    · have htag := cp_tag_iso b M R k r s y h2
      have htag0 := (cp_props_acc b M R k r s y hy2).2
      omega
    · have htag := cp_tag_orph b M R k r s y h3
      have htag0 := (cp_props_acc b M R k r s y hy2).2
      omega
    · have htag := cp_tag_full b M R k r s y h4
      have htag0 := (cp_props_acc b M R k r s y hy2).2
      omega
  have hd_full : Disjoint (mfKeys b M R k r s ∪ isoKeys b M R k r s ∪ orphKeys b M R k r s)
      (fullKeys b M R k r s) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have htag2 := cp_tag_full b M R k r s y hy2
    simp only [Finset.mem_union] at hy1
    rcases hy1 with ((h1 | h2) | h3)
    · have hm := (mf_mem_iff b M R k r s y).1 h1
      omega
    · have htag := cp_tag_iso b M R k r s y h2
      omega
    · have htag := cp_tag_orph b M R k r s y h3
      omega
  have hd_orph : Disjoint (mfKeys b M R k r s ∪ isoKeys b M R k r s)
      (orphKeys b M R k r s) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have htag3 := cp_tag_orph b M R k r s y hy2
    simp only [Finset.mem_union] at hy1
    rcases hy1 with (h1 | h2)
    · have hm := (mf_mem_iff b M R k r s y).1 h1
      omega
    · have htag := cp_tag_iso b M R k r s y h2
      omega
  have hd_iso : Disjoint (mfKeys b M R k r s) (isoKeys b M R k r s) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hm := (mf_mem_iff b M R k r s y).1 hy1
    have htag := cp_tag_iso b M R k r s y hy2
    omega
  rw [Finset.card_union_of_disjoint hd_acc, Finset.card_union_of_disjoint hd_full,
    Finset.card_union_of_disjoint hd_orph, Finset.card_union_of_disjoint hd_iso]

set_option maxHeartbeats 400000 in
lemma cp_arith (b M R k r s : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hacc' : (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
        ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
          r % (k / Bpart b k) = s) then 1 else 0) +
      (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k then 1 else 0) +
      (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧ ¬ (1 < L1nc b k ∧ s = sStar b k)
        then 2 else 0) +
      (if 1 < L1nc b k ∧ s = sStar b k then
        (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s then 2 else 0) else 0) =
      (if s = r % (k / Bpart b k) then
        (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
         else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k then 0
         else if TD.thresh b k < r then 2 else 1)
       else 0)) :
    ((((M + (if 1 < L1nc b k ∧ s = sStar b k then M +
        (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s then 2 else 0) else 0)) +
      (if 1 < L1nc b k ∧ s = sT b k then M else 0)) +
      (if L1nc b k = 1 ∧ s = sT b k then 2 * M else 0)) +
      (((if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s) then 1 else 0) +
        (if r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k then 1 else 0)) +
        (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k) then 2 else 0))) +
      (if sStar b k < s ∧ succHits b k r s = true then 2 else 0) =
    (((M + (if s = sT b k then M else 0)) + (if s = sStar b k then M else 0)) +
      (if s = r % (k / Bpart b k) then
        (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
         else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k then 0
         else if TD.thresh b k < r then 2 else 1)
       else 0)) +
      (if sStar b k < s ∧ succHits b k r s = true then 2 else 0) := by
  have hL1pos := (L1_bounds b k hb hk1 hk2 hk3).1
  have htL1 := cd_t_add_L1 b k hb hk1 hk2 hk3
  have hαle : r / (k / Bpart b k) ≤ Bpart b k - 1 := by
    have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb (hkpos_of b k hk1) hk2
    have hK0pos : 0 < k / Bpart b k :=
      Nat.div_pos (Nat.le_of_dvd (hkpos_of b k hk1) (Nat.gcd_dvd_left _ _)) (by omega)
    have h1 : r / (k / Bpart b k) < Bpart b k := by
      rw [Nat.div_lt_iff_lt_mul hK0pos]
      have h2 : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      omega
    omega
  have hdipA : (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = s ∧
        s = sStar b k) ↔
      (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
        r % (k / Bpart b k) = s) := by tauto
  have hstle : sT b k ≤ sStar b k := by
    by_cases hL1 : L1nc b k = 1
    · have h1 : sT b k = k / Bpart b k - 1 := sT_eq_of_L1eq1 b k hL1
      have h2 : sStar b k = k / Bpart b k - 1 :=
        sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1
      omega
    · have hL1gt : 1 < L1nc b k := by omega
      exact le_of_lt (sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1gt)
  by_cases hL1 : L1nc b k = 1
  · have hss : sT b k = sStar b k := by
      rw [sT_eq_of_L1eq1 b k hL1, sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1]
    by_cases hs1 : s = sT b k
    · have hs2 : s = sStar b k := hs1.trans hss
      rw [if_pos hs1, if_pos hs2,
        if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sStar b k)),
        if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sT b k)), if_pos ⟨hL1, hs1⟩]
      split_ifs <;> omega
    · have hs2 : ¬ (s = sStar b k) := by omega
      rw [if_neg hs1, if_neg hs2,
        if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sStar b k)),
        if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sT b k)),
        if_neg (by omega : ¬ (L1nc b k = 1 ∧ s = sT b k))]
      split_ifs <;> omega
  · have hL1gt : 1 < L1nc b k := by omega
    have hlt : sT b k < sStar b k := sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1gt
    by_cases hs1 : s = sT b k
    · rw [if_pos hs1, if_neg (by omega : ¬ (s = sStar b k)),
        if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sStar b k)), if_pos ⟨hL1gt, hs1⟩,
        if_neg (by omega : ¬ (L1nc b k = 1 ∧ s = sT b k))]
      split_ifs at hacc' ⊢ <;> omega
    · by_cases hs2 : s = sStar b k
      · rw [if_neg hs1, if_pos hs2, if_pos ⟨hL1gt, hs2⟩,
          if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sT b k)),
          if_neg (by omega : ¬ (L1nc b k = 1 ∧ s = sT b k))]
        by_cases hs3 : s = r % (k / Bpart b k)
        · rw [if_pos hs3]
          split_ifs at hacc' ⊢ <;> omega
        · rw [if_neg hs3]
          split_ifs at hacc' ⊢ <;> omega
      · rw [if_neg hs1, if_neg hs2,
          if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sStar b k)),
          if_neg (by omega : ¬ (1 < L1nc b k ∧ s = sT b k)),
          if_neg (by omega : ¬ (L1nc b k = 1 ∧ s = sT b k))]
        by_cases hs3 : s = r % (k / Bpart b k)
        · rw [if_pos hs3]
          by_cases hrt : r < TD.thresh b k
          · rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ L1nc b k = 1)),
              if_neg (by omega : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k)),
              if_neg (by omega : ¬ (TD.thresh b k < r)),
              if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k)),
              if_neg (by omega : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                ¬ (1 < L1nc b k ∧ s = sStar b k)))]
            by_cases hdip : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                r % (k / Bpart b k) = s
            · rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                  r % (k / Bpart b k) = s)))]
              omega
            · rw [if_pos (by omega : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                  r % (k / Bpart b k) = s))]
          · by_cases hgt : TD.thresh b k < r
            · rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ L1nc b k = 1)),
                if_neg (by omega : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k)),
                if_pos hgt,
                if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                  ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                    r % (k / Bpart b k) = s))),
                if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k)),
                if_pos (by omega : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                  ¬ (1 < L1nc b k ∧ s = sStar b k))]
            · have heq : r = TD.thresh b k := by omega
              rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ L1nc b k = 1)),
                if_neg (by omega : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k)),
                if_neg (by omega : ¬ (TD.thresh b k < r)),
                if_neg (by omega : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                  ¬ (1 < L1nc b k ∧ s = sStar b k)))]
              rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                  r % (k / Bpart b k) = s)))]
              by_cases hB2 : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
              · rw [if_pos hB2]
              · rw [if_neg hB2]
                have hst : s = sT b k := by
                  rw [hs3, heq]
                  exact t_mod b k hb hk1 hk2 hk3
                omega
        · rw [if_neg hs3]
          split_ifs at hacc' ⊢ <;> omega

set_option maxHeartbeats 400000 in
lemma card_predKeys (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    (predKeys b M R k r s).card =
      M + (if s = sT b k then M else 0) + (if s = sStar b k then M else 0) +
      (if s = r % (k / Bpart b k) then
        (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
         else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k then 0
         else if TD.thresh b k < r then 2 else 1)
       else 0) +
      (if sStar b k < s ∧ succHits b k r s = true then 2 else 0) := by
  have hmf : (mfKeys b M R k r s).card = M := card_mfKeys b M R k r s
  have hiso : (isoKeys b M R k r s).card =
      (if 1 < L1nc b k ∧ s = sStar b k then M +
        (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s then 2 else 0) else 0) :=
    card_isoKeys b M R k r s hb hM hR hk1 hk2 hk3
  have horph : (orphKeys b M R k r s).card =
      (if 1 < L1nc b k ∧ s = sT b k then M else 0) := card_orphKeys b M R k r s hM hR
  have hfull : (fullKeys b M R k r s).card =
      (if L1nc b k = 1 ∧ s = sT b k then 2 * M else 0) := card_fullKeys b M R k r s hM hR
  have hacc := card_accKeys b M R k r s hb hM hR hk1 hk2 hk3 hr
  have hnxt : (nxtKeys b M R k r s).card =
      (if sStar b k < s ∧ succHits b k r s = true then 2 else 0) :=
    card_nxtKeys b M R k r s hM hR
  have hacc' := acc_extra_eq_eNCTD b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  have hunion := cp_union_card b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  unfold predKeys
  rw [Finset.card_union_of_disjoint (cp_disj_nxt b M R k r s), hunion, hmf, hiso, horph,
    hfull, hacc, hnxt]
  exact cp_arith b M R k r s hb hk1 hk2 hk3 hr hacc'


end NCTD
