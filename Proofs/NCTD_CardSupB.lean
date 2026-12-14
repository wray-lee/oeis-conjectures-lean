import Proofs.NCTD_CardDefs

/-!
# r41 NCTD 计数：`s_eq_keys` 的 ⊇ 方向（full/acc/nxt 三族）
-/

namespace NCTD

open EJC28P12

lemma full_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    fullKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  unfold fullKeys at hy
  by_cases hfullcond : L1nc b k = 1 ∧ s = sT b k
  · obtain ⟨hL1one, hsT⟩ := hfullcond
    rw [if_pos ⟨hL1one, hsT⟩] at hy
    obtain ⟨⟨ℓ, μ⟩, hmem_prod, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product, Finset.mem_range] at hmem_prod
    obtain ⟨hℓ, hμ⟩ := hmem_prod
    have htk : TD.thresh b k < k := by
      have h1 := cd_t_add_L1 b k hb hk1 hk2 hk3
      have h2 : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
      omega
    have hmem : (s, 2, ℓ * M + μ,
        (if TD.thresh b k = r ∧ μ = R then 1 else 0),
        (if sStar b k < s ∧ succHits b k r s = true
          then (if μ = R then 1 else 0) else 0)) ∈
        layerKeysNC b M R k r (TD.thresh b k) := by
      unfold layerKeysNC
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.2
      refine ⟨⟨ℓ, μ⟩, ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hℓ, hμ⟩
      · rw [ncKey_eq_t_full b M R k r ℓ μ hμ hL1one, t_mod b k hb hk1 hk2 hk3, ← hsT]
    unfold sLayers
    exact Finset.mem_biUnion.2 ⟨TD.thresh b k,
      by simp [Finset.mem_filter, Finset.mem_range, htk, t_mod b k hb hk1 hk2 hk3, hsT],
      hmem⟩
  · exfalso
    rw [if_neg hfullcond] at hy
    simp at hy

lemma csb_mem_sLayers_of {b M R k r s β : ℕ} {y : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hβ : β ∈ (Finset.range k).filter (fun β => β % (k / Bpart b k) = s))
    (hmem : y ∈ layerKeysNC b M R k r β) :
    y ∈ sLayers b M R k r s :=
  Finset.mem_biUnion.2 ⟨β, hβ, hmem⟩

lemma csb_t_lt_k (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) : TD.thresh b k < k := by
  have h1 := cd_t_add_L1 b k hb hk1 hk2 hk3
  have h2 : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
  omega

lemma csb_top_beta_lt_k (b k s : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) (hs : s < k / Bpart b k) :
    (Bpart b k - 1) * (k / Bpart b k) + s < k := by
  have hkpos := hkpos_of b k hk1
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have h1 : (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) = k := by
    have hq : Bpart b k - 1 + 1 = Bpart b k := by omega
    calc (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k)
        = (Bpart b k - 1) * (k / Bpart b k) + 1 * (k / Bpart b k) := by rw [Nat.one_mul]
      _ = (Bpart b k - 1 + 1) * (k / Bpart b k) := by ring
      _ = k := by rw [hq, hk_eq]
  omega

lemma csb_pred_ne_R (R M : ℕ) (hM : 2 ≤ M) (hR : R < M) : (R + M - 1) % M ≠ R := by
  have hlt' : (R + M - 1) % M < M := Nat.mod_lt _ (by omega)
  by_contra hcon
  by_cases hR0 : R = 0
  · subst hR0
    have h1e : (0 + M - 1) % M = M - 1 := by
      rw [show (0 : ℕ) + M - 1 = M - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1e] at hcon; omega
  · by_cases hR1 : R + 1 < M
    · have hRM : R + M - 1 = (R - 1) + M := by omega
      rw [hRM, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcon
      omega
    · have hRM : R + 1 = M := by omega
      have h1e : (R + M - 1) % M = M - 2 := by
        have hR' : R = M - 1 := by omega
        have h2e : R + M - 1 = (M - 2) + M := by rw [hR']; omega
        rw [h2e, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1e] at hcon; omega

lemma csb_partner_lt (b k s : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) (hs : s < k / Bpart b k) : s < TD.thresh b k := by
  have h := t_decomp b k hb hk1 hk2 hk3
  have hK0 := K0pos_of b k hb hk1 hk2 hk3
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb (hkpos_of b k hk1) hk2
  have h1 : k / Bpart b k ≤ (Bpart b k - 1) * (k / Bpart b k) + sT b k := by
    calc k / Bpart b k = 1 * (k / Bpart b k) := by rw [Nat.one_mul]
      _ ≤ (Bpart b k - 1) * (k / Bpart b k) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (Bpart b k - 1) * (k / Bpart b k) + sT b k := Nat.le_add_right _ _
  omega

lemma acc_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    accKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  unfold accKeys at hy
  simp only [Finset.mem_union] at hy
  rcases hy with (hA | hB) | hC
  · by_cases hAcond : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
        ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
          r % (k / Bpart b k) = s)
    · rw [if_pos hAcond] at hA
      simp only [Finset.mem_singleton] at hA
      obtain ⟨hsr, hrlt, -⟩ := hAcond
      refine csb_mem_sLayers_of (β := r) ?_ ?_
      · simp [Finset.mem_filter, Finset.mem_range, hsr, hr]
      · rw [hA]
        unfold layerKeysNC
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.2
        refine ⟨⟨0, R⟩, by simp [hR], ?_⟩
        rw [ncKey_lt b M R k r r 0 R hR hrlt]
        simp [hsr, Nat.mod_eq_of_lt hR]
    · rw [if_neg hAcond] at hA
      simp at hA
  · by_cases hBcond : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k
    · rw [if_pos hBcond] at hB
      simp only [Finset.mem_singleton] at hB
      obtain ⟨hr2, hL1gt, hsT⟩ := hBcond
      refine csb_mem_sLayers_of (β := TD.thresh b k) ?_ ?_
      · simp [Finset.mem_filter, Finset.mem_range, hsT, t_mod b k hb hk1 hk2 hk3,
          csb_t_lt_k b k hb hk1 hk2 hk3]
      · rw [hB]
        unfold layerKeysNC
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.2
        refine ⟨⟨0, R⟩, by simp [hR], ?_⟩
        have hL1ne : ¬ L1nc b k = 1 := by omega
        have hle : sT b k ≤ sStar b k := by
          have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
          have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
          have h3 := (L2_bounds b k hb hk1 hk2 hk3).2
          omega
        rw [ncKey_eq_t b M R k r 0 R hR hL1ne, t_mod b k hb hk1 hk2 hk3, ← hsT]
        simp [show TD.thresh b k = r from hr2.symm, show ¬ (sStar b k < s) by omega]
    · rw [if_neg hBcond] at hB
      simp at hB
  · by_cases hCcond : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
        ¬ (1 < L1nc b k ∧ s = sStar b k)
    · rw [if_pos hCcond] at hC
      obtain ⟨hgt, hsr, hnot⟩ := hCcond
      have h1 : ¬ (L1nc b k > 1 ∧ r % (k / Bpart b k) = sStar b k) := by
        intro hh
        exact hnot ⟨hh.1, by rw [← hsr]; exact hh.2⟩
      by_cases hcross : sStar b k < s
      · rw [if_pos hcross] at hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with hC | hC
        · refine csb_mem_sLayers_of (β := r) ?_ ?_
          · simp [Finset.mem_filter, Finset.mem_range, hsr, hr]
          · rw [hC]
            unfold layerKeysNC
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.2
            refine ⟨⟨0, R⟩, by simp [hR], ?_⟩
            rw [ncKey_top_cross b M R k r r 0 R hR hgt h1 (by rw [hsr]; exact hcross)]
            simp [hsr, Nat.mod_eq_of_lt hR]
        · refine csb_mem_sLayers_of (β := r) ?_ ?_
          · simp [Finset.mem_filter, Finset.mem_range, hsr, hr]
          · rw [hC]
            unfold layerKeysNC
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.2
            refine ⟨⟨1, R⟩, by simp [hR], ?_⟩
            rw [ncKey_top_cross b M R k r r 1 R hR hgt h1 (by rw [hsr]; exact hcross)]
            simp [hsr, succ_succ_mod]
      · rw [if_neg hcross] at hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        have hnot2 : ¬ sStar b k < r % (k / Bpart b k) := by rw [hsr]; exact hcross
        rcases hC with hC | hC
        · refine csb_mem_sLayers_of (β := r) ?_ ?_
          · simp [Finset.mem_filter, Finset.mem_range, hsr, hr]
          · rw [hC]
            unfold layerKeysNC
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.2
            refine ⟨⟨0, R⟩, by simp [hR], ?_⟩
            rw [ncKey_top_merged b M R k r r 0 R hR hgt h1 hnot2]
            simp [hsr, Nat.mod_eq_of_lt hR]
        · refine csb_mem_sLayers_of (β := r) ?_ ?_
          · simp [Finset.mem_filter, Finset.mem_range, hsr, hr]
          · rw [hC]
            unfold layerKeysNC
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image.2
            refine ⟨⟨1, R⟩, by simp [hR], ?_⟩
            rw [ncKey_top_merged b M R k r r 1 R hR hgt h1 hnot2]
            simp [hsr]
    · rw [if_neg hCcond] at hC
      simp at hC

lemma csb_s_ne_r_of_cross (b k r s : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k)
    (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) (hCr : sStar b k < s ∧ succHits b k r s = true) :
    s ≠ r := by
  intro hsr
  subst hsr
  have hcross := (crossed_predecessor b k s hb hk1 hk2 hk3 hr).1
  have hinCr : ∃ sp : ℕ, inCr b k s sp := by
    refine ⟨s, ?_⟩
    rw [← inCr_iff b k s s hs]
    exact hCr
  have hα : Bpart b k - 1 ≤ s / (k / Bpart b k) := (hcross hinCr).1
  have hkpos := hkpos_of b k hk1
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  have hrlt : s / (k / Bpart b k) = 0 := Nat.div_eq_of_lt hs
  omega

lemma nxt_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    nxtKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  unfold nxtKeys at hy
  by_cases hCr : sStar b k < s ∧ succHits b k r s = true
  · obtain ⟨hsS2, hhit⟩ := hCr
    rw [if_pos ⟨hsS2, hhit⟩] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    have hslt : s < TD.thresh b k := csb_partner_lt b k s hb hk1 hk2 hk3 hs
    have hsk : s < k := by
      have hkpos := hkpos_of b k hk1
      have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
      have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
      have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
      have hK0le : k / Bpart b k ≤ Bpart b k * (k / Bpart b k) :=
        Nat.le_mul_of_pos_left _ (by omega : 0 < Bpart b k)
      omega
    have hsr_ne : s ≠ r := csb_s_ne_r_of_cross b k r s hb hk1 hk2 hk3 hr hs ⟨hsS2, hhit⟩
    rcases hy with rfl | rfl
    · refine csb_mem_sLayers_of (β := s) ?_ ?_
      · simp [Finset.mem_filter, Finset.mem_range, Nat.mod_eq_of_lt hs, hsk]
      · unfold layerKeysNC
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.2
        refine ⟨⟨0, R⟩, by simp [hR], ?_⟩
        rw [ncKey_lt b M R k r s 0 R hR hslt]
        simp [Nat.mod_eq_of_lt hs, hsS2, hhit, Nat.mod_eq_of_lt hR, hsr_ne]
    · have hβgt : TD.thresh b k < (Bpart b k - 1) * (k / Bpart b k) + s := by
        have h1 : sT b k < s := by
          have h2 : sT b k ≤ sStar b k := by
            have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
            have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
            have h3 := (L2_bounds b k hb hk1 hk2 hk3).2
            omega
          omega
        exact top_beta_gt b M R k r s hb hM hR hk1 hk2 hk3 hr hs h1
      have hβk : (Bpart b k - 1) * (k / Bpart b k) + s < k :=
        csb_top_beta_lt_k b k s hb hk1 hk2 hk3 hs
      have hβs2 : ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = s :=
        top_beta_mod b k s hs
      have hnotiso : ¬ (1 < L1nc b k ∧
          ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = sStar b k) := by
        rw [hβs2]
        intro hh
        omega
      refine csb_mem_sLayers_of (β := (Bpart b k - 1) * (k / Bpart b k) + s) ?_ ?_
      · simp [Finset.mem_filter, Finset.mem_range, hβs2, hβk]
      · unfold layerKeysNC
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.2
        refine ⟨⟨1, (R + M - 1) % M⟩, by simp [Nat.mod_lt _ (by omega : 0 < M)], ?_⟩
        rw [ncKey_top_cross b M R k r _ 1 ((R + M - 1) % M)
          (Nat.mod_lt _ (by omega)) hβgt hnotiso (by rw [hβs2]; exact hsS2)]
        have heff : ((R + M - 1) % M + 1) % M = R := eff_pred_succ R M hM hR
        have hval : ((((R + M - 1) % M + 1) % M) + 1) % M = (R + 1) % M := by
          rw [heff]
        have hne : (R + M - 1) % M ≠ R := csb_pred_ne_R R M hM hR
        simp [hβs2, hhit, heff, hval, hne, Nat.mod_eq_of_lt hR]
  · rw [if_neg hCr] at hy
    simp at hy


end NCTD
