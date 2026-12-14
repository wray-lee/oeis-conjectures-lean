import Proofs.NCTD_CardDefs

/-!
# r41 NCTD 计数：`s_eq_keys` 的 ⊇ 方向（mf/iso/orph 三族）
-/

namespace NCTD

open EJC28P12

lemma csa_Bge2 (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) :
    2 ≤ Bpart b k :=
  two_le_B b k hb (hkpos_of b k hk1) hk2

lemma csa_s_lt_k (b k s : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) (hs : s < k / Bpart b k) : s < k := by
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hB1 : 1 ≤ Bpart b k := by
    have h2 := csa_Bge2 b k hb hk1 hk2
    omega
  have hK0le : k / Bpart b k ≤ k := by
    calc k / Bpart b k = 1 * (k / Bpart b k) := by rw [Nat.one_mul]
      _ ≤ Bpart b k * (k / Bpart b k) :=
          Nat.mul_le_mul_right _ hB1
      _ = k := hk_eq
  omega

lemma csa_t_lt_k (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) : TD.thresh b k < k := by
  have ht := cd_t_add_L1 b k hb hk1 hk2 hk3
  have hL1 : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
  omega

lemma csa_top_lt_k (b k s : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) (hs : s < k / Bpart b k) :
    (Bpart b k - 1) * (k / Bpart b k) + s < k := by
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hBge2 : 2 ≤ Bpart b k := csa_Bge2 b k hb hk1 hk2
  have hq : Bpart b k - 1 + 1 = Bpart b k := by omega
  have hsum : (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k) = k := by
    calc (Bpart b k - 1) * (k / Bpart b k) + (k / Bpart b k)
        = (Bpart b k - 1) * (k / Bpart b k) + 1 * (k / Bpart b k) := by rw [Nat.one_mul]
      _ = (Bpart b k - 1 + 1) * (k / Bpart b k) := by ring
      _ = Bpart b k * (k / Bpart b k) := by rw [hq]
      _ = k := hk_eq
  omega

lemma csa_partner_lt_t (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) : s < TD.thresh b k := by
  have hBge2 : 2 ≤ Bpart b k := csa_Bge2 b k hb hk1 hk2
  have h := mkPartner b M R k r s 0 hb hM hR hk1 hk2 hk3 hr hs (by omega) (by omega)
  simpa using h

lemma csa_sT_le_sStar (b k : ℕ) (hb : 3 ≤ b) (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b)
    (hk3 : Bpart b k ∣ b) : sT b k ≤ sStar b k := by
  have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
  have h2 : sStar b k = k / Bpart b k - L2nc b k := rfl
  have h3 := (L2_bounds b k hb hk1 hk2 hk3).2
  rw [h1, h2]
  omega

lemma csa_pred_ne (M x : ℕ) (hM : 2 ≤ M) (hx : x < M) : (x + M - 1) % M ≠ x := by
  intro h
  have h2 := congrArg (fun n : ℕ => (n + 1) % M) h
  rw [eff_pred_succ x M hM hx] at h2
  exact mod_succ_ne_self M x hM hx h2.symm

lemma csa_mem_layers (b M R k r s β ℓ μ : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hβk : β < k) (hβmod : β % (k / Bpart b k) = s) (hℓ : ℓ < 2) (hμ : μ < M)
    (hkey : ncKey b M R k r β (1, ℓ, μ) = y) : y ∈ sLayers b M R k r s := by
  unfold sLayers
  refine Finset.mem_biUnion.2 ⟨β, ?_, ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hβk, hβmod⟩
  · unfold layerKeysNC
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(ℓ, μ), ?_, hkey⟩)
    simp [hℓ, hμ]

lemma mf_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    mfKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  unfold mfKeys at hy
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hy
  simp only [Finset.mem_range] at hν
  have hBge2 : 2 ≤ Bpart b k := csa_Bge2 b k hb hk1 hk2
  have hK0 : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  have hsTle : sT b k ≤ sStar b k := csa_sT_le_sStar b k hb hk1 hk2 hk3
  have hβtopmod : ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = s :=
    top_beta_mod b k s hs
  have hβtopk : (Bpart b k - 1) * (k / Bpart b k) + s < k :=
    csa_top_lt_k b k s hb hk1 hk2 hk3 hs
  have hβmod_s : s % (k / Bpart b k) = s := Nat.mod_eq_of_lt hs
  have hsk : s < k := csa_s_lt_k b k s hb hk1 hk2 hk3 hs
  have hst : s < TD.thresh b k := csa_partner_lt_t b M R k r s hb hM hR hk1 hk2 hk3 hr hs
  have hμne : (R + M - 1) % M ≠ R := csa_pred_ne M R hM hR
  have hμlt : (R + M - 1) % M < M := Nat.mod_lt _ (by omega)
  by_cases hdip : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ r % (k / Bpart b k) = s ∧
      s = sStar b k ∧ ν = R
  · obtain ⟨hB2, hα0, hrs, hsS, hνR⟩ := hdip
    have hr_eq_s : r = s := by
      have hdm := Nat.div_add_mod r (k / Bpart b k)
      rw [hα0, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    have hrt : r < TD.thresh b k := by
      rw [hr_eq_s]
      exact hst
    refine csa_mem_layers b M R k r s r 0 R _ hr hrs (by norm_num) hR ?_
    rw [ncKey_lt b M R k r r 0 R hR hrt, hrs, hνR]
    have hch : ¬ (sStar b k < s ∧ succHits b k r s = true) := fun h => by omega
    rw [if_pos ⟨rfl, rfl⟩, if_neg hch,
      if_pos ⟨hB2, hα0, rfl, hsS, rfl⟩]
  · rw [if_neg hdip]
    by_cases hνR : ν = R
    · rw [hνR]
      by_cases hcross : sStar b k < s
      · -- top crossed layer, (1,0,R-1): ν=R, acc=0, nxt=0
        have hsTlt : sT b k < s := lt_of_le_of_lt hsTle hcross
        have hβgt : TD.thresh b k < (Bpart b k - 1) * (k / Bpart b k) + s :=
          top_beta_gt b M R k r s hb hM hR hk1 hk2 hk3 hr hs hsTlt
        have hnotiso : ¬ (1 < L1nc b k ∧
            ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = sStar b k) := by
          rw [hβtopmod]
          intro hh
          omega
        have hacc0 : ¬ ((Bpart b k - 1) * (k / Bpart b k) + s = r ∧ (R + M - 1) % M = R) :=
          fun h => hμne h.2
        refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 0
          ((R + M - 1) % M) _ hβtopk hβtopmod (by norm_num) hμlt ?_
        rw [ncKey_top_cross b M R k r _ 0 ((R + M - 1) % M) hμlt hβgt hnotiso
          (by rw [hβtopmod]; exact hcross), hβtopmod]
        simp only [Nat.add_zero]
        have heff : (((R + M - 1) % M + 1) % M + 1) % M = (R + 1) % M := by
          rw [eff_pred_succ R M hM hR]
        have heff0 : ((R + M - 1) % M + 1) % M = R := eff_pred_succ R M hM hR
        by_cases hhit : succHits b k r s = true
        · simp [Nat.mod_mod, heff0, heff, hacc0, hμne, hhit]
        · simp [Nat.mod_mod, heff0, hacc0, hhit]
      · by_cases hsr : s = r
        · -- ν=R, s=r, ¬dip, ¬crossed: partner α=1 (B≥3) or B=2 subcases
          have hrK0 : r < k / Bpart b k := by omega
          have hα0' : r / (k / Bpart b k) = 0 := Nat.div_eq_of_lt hrK0
          have hrs' : r % (k / Bpart b k) = s := by
            rw [Nat.mod_eq_of_lt hrK0]
            omega
          have hdip_of : s = sStar b k → Bpart b k = 2 → False :=
            fun hsS hB2 => hdip ⟨hB2, hα0', hrs', hsS, hνR⟩
          by_cases hB3 : 3 ≤ Bpart b k
          · have hβmod : (1 * (k / Bpart b k) + s) % (k / Bpart b k) = s :=
              rep_beta b k s hs 1 (by omega)
            have hβk : 1 * (k / Bpart b k) + s < k := by
              have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
              have hk_eq : Bpart b k * (k / Bpart b k) = k :=
                Nat.mul_div_cancel' hBdk
              have h2K : 2 * (k / Bpart b k) ≤ Bpart b k * (k / Bpart b k) :=
                Nat.mul_le_mul_right _ hBge2
              omega
            have hβt : 1 * (k / Bpart b k) + s < TD.thresh b k :=
              mkPartner b M R k r s 1 hb hM hR hk1 hk2 hk3 hr hs (by omega) (by omega)
            have hβne : ¬ (1 * (k / Bpart b k) + s = r ∧ R = R) := by
              intro h
              omega
            have hnxt : ¬ (sStar b k < s ∧ succHits b k r s = true) :=
              fun h => hcross h.1
            refine csa_mem_layers b M R k r s (1 * (k / Bpart b k) + s) 0 R _ hβk hβmod
              (by norm_num) hR ?_
            rw [ncKey_lt b M R k r _ 0 R hR hβt, hβmod, if_neg hβne, if_neg hnxt]
          · have hB2 : Bpart b k = 2 := by omega
            have hBm1 : Bpart b k - 1 = 1 := by omega
            by_cases hsTlt : sT b k < s
            · have hβgt : TD.thresh b k < (Bpart b k - 1) * (k / Bpart b k) + s :=
                top_beta_gt b M R k r s hb hM hR hk1 hk2 hk3 hr hs hsTlt
              have hnotiso : ¬ (1 < L1nc b k ∧
                  ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = sStar b k) := by
                rw [hβtopmod]
                intro hh
                exact hdip_of hh.2 hB2
              have hncross2 : ¬ sStar b k <
                  ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) := by
                rw [hβtopmod]
                exact hcross
              have hacc0 : ¬ ((Bpart b k - 1) * (k / Bpart b k) + s = r ∧
                  (R + M - 1) % M = R) := fun h => hμne h.2
              refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 1
                ((R + M - 1) % M) _ hβtopk hβtopmod (by norm_num) hμlt ?_
              rw [ncKey_top_merged b M R k r _ 1 ((R + M - 1) % M) hμlt hβgt hnotiso hncross2,
                hβtopmod, eff_pred_succ R M hM hR, if_neg hacc0]
            · by_cases hsTeq : s = sT b k
              · have hL1ne : ¬ L1nc b k = 1 := by
                  intro hL1
                  have h1 : sT b k = k / Bpart b k - 1 := sT_eq_of_L1eq1 b k hL1
                  have h2 : sStar b k = k / Bpart b k - 1 :=
                    sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1
                  exact hdip_of (by omega) hB2
                have htmod : TD.thresh b k % (k / Bpart b k) = s := by
                  rw [t_mod b k hb hk1 hk2 hk3]
                  omega
                have htgt : s < TD.thresh b k := by
                  rw [t_decomp b k hb hk1 hk2 hk3, hBm1]
                  omega
                have htne : TD.thresh b k ≠ r := by omega
                have hnxt : ¬ (sStar b k < s ∧ succHits b k r s = true) :=
                  fun h => hcross h.1
                refine csa_mem_layers b M R k r s (TD.thresh b k) 0 R _
                  (csa_t_lt_k b k hb hk1 hk2 hk3) htmod (by norm_num) hR ?_
                rw [ncKey_eq_t b M R k r 0 R hR hL1ne, htmod]
                simp [htne, hnxt]
              · have hsTlt2 : s < sT b k := by omega
                have hβmod : (1 * (k / Bpart b k) + s) % (k / Bpart b k) = s :=
                  rep_beta b k s hs 1 (by omega)
                have hβk : 1 * (k / Bpart b k) + s < k := by
                  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
                  have hk_eq : Bpart b k * (k / Bpart b k) = k :=
                    Nat.mul_div_cancel' hBdk
                  have h2K : 2 * (k / Bpart b k) ≤ Bpart b k * (k / Bpart b k) :=
                    Nat.mul_le_mul_right _ hBge2
                  omega
                have hβt : 1 * (k / Bpart b k) + s < TD.thresh b k := by
                  rw [t_decomp b k hb hk1 hk2 hk3, hBm1]
                  omega
                have hβne : ¬ (1 * (k / Bpart b k) + s = r ∧ R = R) := by
                  intro h
                  omega
                have hnxt : ¬ (sStar b k < s ∧ succHits b k r s = true) :=
                  fun h => hcross h.1
                refine csa_mem_layers b M R k r s (1 * (k / Bpart b k) + s) 0 R _ hβk hβmod
                  (by norm_num) hR ?_
                rw [ncKey_lt b M R k r _ 0 R hR hβt, hβmod, if_neg hβne, if_neg hnxt]
        · -- ν=R, s≠r, ¬crossed: partner β=s
          have hacc0 : ¬ (s = r ∧ R = R) := fun h => hsr h.1
          have hnxt : ¬ (sStar b k < s ∧ succHits b k r s = true) :=
            fun h => hcross h.1
          refine csa_mem_layers b M R k r s s 0 R _ hsk hβmod_s (by norm_num) hR ?_
          rw [ncKey_lt b M R k r s 0 R hR hst, hβmod_s, if_neg hacc0, if_neg hnxt]
    · -- ν≠R: partner β=s
      have hacc0 : ¬ (s = r ∧ ν = R) := fun h => hνR h.2
      refine csa_mem_layers b M R k r s s 0 ν _ hsk hβmod_s (by norm_num) hν ?_
      rw [ncKey_lt b M R k r s 0 ν hν hst, hβmod_s, if_neg hacc0]
      by_cases hch : sStar b k < s ∧ succHits b k r s = true
      · rw [if_pos hch, if_neg hνR]
      · rw [if_neg hch]

lemma iso_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    isoKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  by_cases hcond : 1 < L1nc b k ∧ s = sStar b k
  · have hcond' : 1 < L1nc b k ∧ s = sStar b k := hcond
    obtain ⟨hL1gt, hsS⟩ := hcond
    have hsTlt : sT b k < s := by
      rw [hsS]
      exact sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1gt
    have hβgt : TD.thresh b k < (Bpart b k - 1) * (k / Bpart b k) + s :=
      top_beta_gt b M R k r s hb hM hR hk1 hk2 hk3 hr hs hsTlt
    have hβtopmod : ((Bpart b k - 1) * (k / Bpart b k) + s) % (k / Bpart b k) = s :=
      top_beta_mod b k s hs
    have hβtopk : (Bpart b k - 1) * (k / Bpart b k) + s < k :=
      csa_top_lt_k b k s hb hk1 hk2 hk3 hs
    have hμne : (R + M - 1) % M ≠ R := csa_pred_ne M R hM hR
    have hμlt : (R + M - 1) % M < M := Nat.mod_lt _ (by omega)
    by_cases hacccond : TD.thresh b k < r ∧ r % (k / Bpart b k) = s
    · have hacccond' : TD.thresh b k < r ∧ r % (k / Bpart b k) = s := hacccond
      obtain ⟨hgt, hsr⟩ := hacccond
      unfold isoKeys at hy
      rw [if_pos hcond', if_pos hacccond'] at hy
      have hrmod : r % (k / Bpart b k) = sStar b k := by rw [hsr]; exact hsS
      rw [Finset.mem_union] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hbase | rfl | rfl
      · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hbase
        simp only [Finset.mem_range] at hν
        by_cases hβr : (Bpart b k - 1) * (k / Bpart b k) + s = r ∧ ν = R
        · obtain ⟨hβr1, hνR⟩ := hβr
          rw [hνR]
          have hacc0 : ¬ ((Bpart b k - 1) * (k / Bpart b k) + s = r ∧ (R + M - 1) % M = R) :=
            fun h => hμne h.2
          refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 1
            ((R + M - 1) % M) _ hβtopk hβtopmod (by norm_num) hμlt ?_
          rw [ncKey_top_iso b M R k r _ 1 ((R + M - 1) % M) hμlt hβgt hL1gt
            (by rw [hβtopmod]; exact hsS), hβtopmod, eff_pred_succ R M hM hR, if_neg hacc0]
        · refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 0 ν _
            hβtopk hβtopmod (by norm_num) hν ?_
          rw [ncKey_top_iso b M R k r _ 0 ν hν hβgt hL1gt (by rw [hβtopmod]; exact hsS),
            hβtopmod, if_neg hβr]
          simp [Nat.mod_eq_of_lt hν]
      · refine csa_mem_layers b M R k r s r 0 R _ hr hsr (by norm_num) hR ?_
        rw [ncKey_top_iso b M R k r r 0 R hR hgt hL1gt hrmod, hsr,
          if_pos ⟨rfl, rfl⟩]
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hR]
      · refine csa_mem_layers b M R k r s r 1 R _ hr hsr (by norm_num) hR ?_
        rw [ncKey_top_iso b M R k r r 1 R hR hgt hL1gt hrmod, hsr,
          if_pos ⟨rfl, rfl⟩]
    · unfold isoKeys at hy
      rw [if_pos hcond', if_neg hacccond] at hy
      simp only [Finset.union_empty] at hy
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_range] at hν
      by_cases hβr : (Bpart b k - 1) * (k / Bpart b k) + s = r ∧ ν = R
      · obtain ⟨hβr1, hνR⟩ := hβr
        rw [hνR]
        have hacc0 : ¬ ((Bpart b k - 1) * (k / Bpart b k) + s = r ∧ (R + M - 1) % M = R) :=
          fun h => hμne h.2
        refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 1
          ((R + M - 1) % M) _ hβtopk hβtopmod (by norm_num) hμlt ?_
        rw [ncKey_top_iso b M R k r _ 1 ((R + M - 1) % M) hμlt hβgt hL1gt
          (by rw [hβtopmod]; exact hsS), hβtopmod, eff_pred_succ R M hM hR, if_neg hacc0]
      · refine csa_mem_layers b M R k r s ((Bpart b k - 1) * (k / Bpart b k) + s) 0 ν _
          hβtopk hβtopmod (by norm_num) hν ?_
        rw [ncKey_top_iso b M R k r _ 0 ν hν hβgt hL1gt (by rw [hβtopmod]; exact hsS),
          hβtopmod, if_neg hβr]
        simp [Nat.mod_eq_of_lt hν]
  · unfold isoKeys at hy
    rw [if_neg hcond] at hy
    simp at hy

lemma orph_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    orphKeys b M R k r s ⊆ sLayers b M R k r s := by
  intro y hy
  by_cases hcond : 1 < L1nc b k ∧ s = sT b k
  · have hcond' : 1 < L1nc b k ∧ s = sT b k := hcond
    obtain ⟨hL1gt, hsT⟩ := hcond
    unfold orphKeys at hy
    rw [if_pos hcond'] at hy
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_range] at hμ
    have htmod : TD.thresh b k % (k / Bpart b k) = s := by
      rw [t_mod b k hb hk1 hk2 hk3]
      exact hsT.symm
    have hL1ne : ¬ L1nc b k = 1 := by omega
    have hsTle : sT b k ≤ sStar b k := csa_sT_le_sStar b k hb hk1 hk2 hk3
    refine csa_mem_layers b M R k r s (TD.thresh b k) 1 μ _
      (csa_t_lt_k b k hb hk1 hk2 hk3) htmod (by norm_num) hμ ?_
    rw [ncKey_eq_t b M R k r 1 μ hμ hL1ne, htmod,
      if_neg (show ¬ ((1 : ℕ) = 0) by norm_num),
      if_neg (show ¬ (sStar b k < s ∧ succHits b k r s = true) from fun h => by omega)]
  · unfold orphKeys at hy
    rw [if_neg hcond] at hy
    simp at hy


end NCTD
