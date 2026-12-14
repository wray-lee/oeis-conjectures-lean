import Proofs.NCTD_CardDefs

/-!
# r41 NCTD 计数：`s_eq_keys` 的 ⊆ 方向（`s_keys_sub`）

每层键按 β<t / β=t / β>t 三案归入 predKeys 的命名族：
β<t 落 mfKeys/accKeys/nxtKeys，β=t 落 fullKeys/orphKeys（ℓ=0 时 mf/acc/nxt），
β>t 落 isoKeys（隔离层）或 mfKeys/accKeys/nxtKeys（merged/crossed）。
-/

namespace NCTD

open EJC28P12

-- family 成员 helper：predKeys 是六族 union，固定每族在 union 中的位置

lemma csub_pred_mf (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ mfKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

lemma csub_pred_iso (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ isoKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

lemma csub_pred_orph (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ orphKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

lemma csub_pred_full (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ fullKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr h))

lemma csub_pred_acc (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ accKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inl (Or.inr h)

lemma csub_pred_nxt (b M R k r s : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h : y ∈ nxtKeys b M R k r s) : y ∈ predKeys b M R k r s := by
  simp only [predKeys, Finset.mem_union]
  exact Or.inr h

-- β<t 案：键 (s,0,μ,acc,nxt) 落 mfKeys（acc=0 或 dip 时 μ=R 由 mf 键自身 acc 给出）、
-- accKeys A 支（μ=R∧β=r 非 dip）、nxtKeys（s∈C_r 而 β≠r∧μ=R，nxt=1）

lemma csub_lt_branch (b M R k r s β ℓ μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hβt : β < TD.thresh b k) (hβs : β % (k / Bpart b k) = s) :
    ncKey b M R k r β (1, ℓ, μ) ∈ predKeys b M R k r s := by
  rw [ncKey_lt b M R k r β ℓ μ hμ hβt, hβs]
  by_cases hCr : sStar b k < s ∧ succHits b k r s = true
  · rw [if_pos hCr]
    by_cases hβr : β = r
    · have hrs : r % (k / Bpart b k) = s := by rw [← hβr]; exact hβs
      have hrt : r < TD.thresh b k := by rw [← hβr]; exact hβt
      by_cases hμR : μ = R
      · rw [if_pos ⟨hβr, hμR⟩, if_pos hμR]
        apply csub_pred_acc
        have hA : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
            ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
              r % (k / Bpart b k) = s) := by
          refine ⟨hrs, hrt, ?_⟩
          rintro ⟨-, -, hsStar, -⟩
          omega
        unfold accKeys
        rw [if_pos hA]
        simp [hCr, hμR]
      · rw [if_neg (fun h => hμR h)]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        exact ⟨μ, Finset.mem_range.2 hμ, by simp [hμR]⟩
    · by_cases hμR : μ = R
      · rw [if_neg (fun h => hβr h.1), if_pos hμR]
        apply csub_pred_nxt
        unfold nxtKeys
        rw [if_pos hCr]
        simp [hμR]
      · rw [if_neg (fun h => hβr h.1), if_neg (fun h => hμR h)]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        exact ⟨μ, Finset.mem_range.2 hμ, by simp [hμR]⟩
  · rw [if_neg hCr]
    by_cases hβr : β = r
    · have hrs : r % (k / Bpart b k) = s := by rw [← hβr]; exact hβs
      have hrt : r < TD.thresh b k := by rw [← hβr]; exact hβt
      by_cases hμR : μ = R
      · rw [if_pos ⟨hβr, hμR⟩]
        by_cases hdip : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = s ∧ s = sStar b k
        · apply csub_pred_mf
          unfold mfKeys
          rw [Finset.mem_image]
          have hdip' : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
              r % (k / Bpart b k) = s ∧ s = sStar b k ∧ μ = R :=
            ⟨hdip.1, hdip.2.1, hdip.2.2.1, hdip.2.2.2, hμR⟩
          refine ⟨μ, Finset.mem_range.2 hμ, ?_⟩
          rw [if_pos hdip']
        · apply csub_pred_acc
          have hA : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
              ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                r % (k / Bpart b k) = s) := by
            refine ⟨hrs, hrt, ?_⟩
            rintro ⟨h1, h2, h3, h4⟩
            exact hdip ⟨h1, h2, h4, h3⟩
          unfold accKeys
          rw [if_pos hA]
          simp [hCr, hμR]
      · rw [if_neg (fun h => hμR h.2)]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        exact ⟨μ, Finset.mem_range.2 hμ, by simp [hμR]⟩
    · rw [if_neg (fun h => hβr h.1)]
      have hmf0 : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
          r % (k / Bpart b k) = s ∧ s = sStar b k ∧ μ = R) := by
        rintro ⟨hB2, hdiv0, hmodr, hsStar, -⟩
        have hr_eq : r = s := by
          have h1 := Nat.div_add_mod r (k / Bpart b k)
          rw [hdiv0, hmodr] at h1
          simp at h1
          exact h1.symm
        have hβeq : (k / Bpart b k) * (β / (k / Bpart b k)) + s = β := by
          have h2 := Nat.div_add_mod β (k / Bpart b k)
          rw [hβs] at h2
          exact h2
        have ht : TD.thresh b k = (k / Bpart b k) + sT b k := by
          have h3 := t_decomp b k hb hk1 hk2 hk3
          have e1 : (Bpart b k - 1) * (k / Bpart b k) = k / Bpart b k := by
            rw [hB2]
            simp
          rw [e1] at h3
          exact h3
        have hle : sT b k ≤ sStar b k := by
          have h1 : sT b k = k / Bpart b k - L1nc b k := rfl
          have h2 : sStar b k = k / Bpart b k - L2nc b k := rfl
          have h3 := (L2_bounds b k hb hk1 hk2 hk3).2
          obtain ⟨-, h4⟩ := L1_bounds b k hb hk1 hk2 hk3
          omega
        by_cases hq : β / (k / Bpart b k) = 0
        · rw [hq] at hβeq
          simp at hβeq
          exact hβr (by rw [← hβeq, hr_eq])
        · have hq1 : 1 ≤ β / (k / Bpart b k) :=
            Nat.one_le_iff_ne_zero.2 hq
          have hge : (k / Bpart b k) + s ≤ β := by
            rw [← hβeq]
            have h5 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
              Nat.mul_le_mul_left _ hq1
            simp only [Nat.mul_one] at h5
            omega
          rw [hsStar] at hge
          have hβt' : β < TD.thresh b k := hβt
          have ht' : TD.thresh b k = (k / Bpart b k) + sT b k := ht
          have hle' : sT b k ≤ sStar b k := hle
          omega
      apply csub_pred_mf
      unfold mfKeys
      rw [Finset.mem_image]
      exact ⟨μ, Finset.mem_range.2 hμ, by simp only [hmf0, ↓reduceIte]⟩


-- β=t, L1=1 案：键落 fullKeys（s=sT，tag 2）

lemma csub_eq_t_full (b M R k r s ℓ μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hℓ : ℓ < 2)
    (hL1 : L1nc b k = 1) (hβs : TD.thresh b k % (k / Bpart b k) = s) :
    ncKey b M R k r (TD.thresh b k) (1, ℓ, μ) ∈ predKeys b M R k r s := by
  have hsT : s = sT b k := by
    rw [← hβs]; exact t_mod b k hb hk1 hk2 hk3
  rw [ncKey_eq_t_full b M R k r ℓ μ hμ hL1, hβs]
  apply csub_pred_full
  unfold fullKeys
  rw [if_pos ⟨hL1, hsT⟩]
  rw [Finset.mem_image]
  refine ⟨⟨ℓ, μ⟩, ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hℓ, hμ⟩
  · simp only [Prod.fst, Prod.snd]

-- β=t, L1>1, ℓ=1 案：键落 orphKeys（s=sT，tag 3）

lemma csub_eq_t_orph (b M R k r s μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hL1 : 1 < L1nc b k)
    (hβs : TD.thresh b k % (k / Bpart b k) = s) :
    ncKey b M R k r (TD.thresh b k) (1, 1, μ) ∈ predKeys b M R k r s := by
  have hsT : s = sT b k := by
    rw [← hβs]; exact t_mod b k hb hk1 hk2 hk3
  have hL : ¬ L1nc b k = 1 := by omega
  rw [ncKey_eq_t b M R k r 1 μ hμ hL, hβs]
  simp only [show ¬ ((1 : ℕ) = 0) by norm_num, ↓reduceIte]
  have hCr : ¬ (sStar b k < s ∧ succHits b k r s = true) := by
    have hexp : sT b k < sStar b k := sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1
    rw [hsT]
    omega
  rw [if_neg hCr]
  apply csub_pred_orph
  unfold orphKeys
  rw [if_pos ⟨hL1, hsT⟩]
  rw [Finset.mem_image]
  refine ⟨μ, Finset.mem_range.2 hμ, ?_⟩
  rfl

-- β=t, L1>1, ℓ=0 案：键 (s,0,μ,acc,nxt) 落 mfKeys（μ≠R 或 r≠t）、
-- accKeys 四支之二（r=t∧μ=R）、nxtKeys（μ=R∧r≠t∧inCr）

lemma csub_eq_t_zero (b M R k r s μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hL1 : 1 < L1nc b k)
    (hβs : TD.thresh b k % (k / Bpart b k) = s) :
    ncKey b M R k r (TD.thresh b k) (1, 0, μ) ∈ predKeys b M R k r s := by
  have hsT : s = sT b k := by
    rw [← hβs]; exact t_mod b k hb hk1 hk2 hk3
  have hL : ¬ L1nc b k = 1 := by omega
  have hsStarlt : sStar b k < s → False := by
    intro hlt
    have hexp : sT b k < sStar b k := sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1
    rw [hsT] at hlt
    omega
  rw [ncKey_eq_t b M R k r 0 μ hμ hL, hβs]
  simp only [↓reduceIte]
  have hCr : ¬ (sStar b k < s ∧ succHits b k r s = true) := by
    rintro ⟨h1, -⟩
    exact hsStarlt h1
  rw [if_neg hCr]
  by_cases hμR : μ = R
  · subst hμR
    by_cases hrt : TD.thresh b k = r
    · rw [if_pos ⟨hrt, rfl⟩]
      apply csub_pred_acc
      unfold accKeys
      have hB : r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k :=
        ⟨hrt.symm, hL1, hsT⟩
      rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧
          r < TD.thresh b k ∧ ¬ (Bpart b k = 2 ∧
            r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s)))]
      rw [if_pos hB]
      simp
    · rw [if_neg (fun h => hrt h.1)]
      apply csub_pred_mf
      unfold mfKeys
      rw [Finset.mem_image]
      refine ⟨μ, Finset.mem_range.2 hμ, ?_⟩
      have hne : s ≠ sStar b k := by
        have hexp : sT b k < sStar b k := sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1
        rw [hsT]
        omega
      simp [hne]
  · rw [if_neg (fun h => hμR h.2)]
    apply csub_pred_mf
    unfold mfKeys
    rw [Finset.mem_image]
    refine ⟨μ, Finset.mem_range.2 hμ, ?_⟩
    simp [hμR]

-- β>t 隔离案（1<L1，s=sStar）：键 (s,4,(μ+ℓ)%M,acc,0) 落 isoKeys

lemma csub_top_iso (b M R k r s β ℓ μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hℓ : ℓ < 2) (hgt : TD.thresh b k < β) (hL1 : 1 < L1nc b k)
    (hβs : β % (k / Bpart b k) = s) (hsS : s = sStar b k) :
    ncKey b M R k r β (1, ℓ, μ) ∈ predKeys b M R k r s := by
  have hβS : β % (k / Bpart b k) = sStar b k := by rw [hβs, hsS]
  rw [ncKey_top_iso b M R k r β ℓ μ hμ hgt hL1 hβS, hβs]
  by_cases hβr : β = r
  · by_cases hμR : μ = R
    · rw [if_pos ⟨hβr, hμR⟩]
      apply csub_pred_iso
      unfold isoKeys
      rw [if_pos ⟨hL1, hsS⟩]
      have hrt : TD.thresh b k < r ∧ r % (k / Bpart b k) = s := by
        refine ⟨by rw [← hβr]; exact hgt, by rw [← hβr]; exact hβs⟩
      rw [if_pos hrt]
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp [hμR, Nat.mod_eq_of_lt hR]
      · have hℓ1 : ℓ = 1 := by omega
        subst hℓ1
        simp [hμR]
    · rw [if_neg (fun h => hμR h.2)]
      apply csub_pred_iso
      unfold isoKeys
      rw [if_pos ⟨hL1, hsS⟩]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      refine Or.inl ⟨(μ + ℓ) % M, Nat.mod_lt _ (by omega), rfl⟩
  · rw [if_neg (fun h => hβr h.1)]
    apply csub_pred_iso
    unfold isoKeys
    rw [if_pos ⟨hL1, hsS⟩]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine Or.inl ⟨(μ + ℓ) % M, Nat.mod_lt _ (by omega), rfl⟩

-- β>t merged 案：键 (s,0,(μ+ℓ)%M,acc,0) 落 mfKeys（acc=0 或 dip 时 μ=R）/
-- accKeys C 支（μ=R∧β=r∧nxt=0，s≤sStar）

lemma csub_top_merged (b M R k r s β ℓ μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hℓ : ℓ < 2) (hgt : TD.thresh b k < β)
    (hnot : ¬ (1 < L1nc b k ∧ β % (k / Bpart b k) = sStar b k))
    (hnotcross : ¬ sStar b k < β % (k / Bpart b k))
    (hβk : β < k)
    (hβs : β % (k / Bpart b k) = s) :
    ncKey b M R k r β (1, ℓ, μ) ∈ predKeys b M R k r s := by
  rw [ncKey_top_merged b M R k r β ℓ μ hμ hgt hnot hnotcross, hβs]
  by_cases hβr : β = r
  · by_cases hμR : μ = R
    · rw [if_pos ⟨hβr, hμR⟩]
      apply csub_pred_acc
      have hsle : ¬ sStar b k < s := by rw [← hβs]; exact hnotcross
      have hC : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k) := by
        refine ⟨by rw [← hβr]; exact hgt, by rw [← hβr]; exact hβs, ?_⟩
        intro hcon
        apply hnot
        rw [hβs]
        exact hcon
      unfold accKeys
      rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧
          r < TD.thresh b k ∧ ¬ (Bpart b k = 2 ∧
            r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s)))]
      rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧
          s = sT b k))]
      rw [if_pos hC, if_neg hsle]
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp [hμR, Nat.mod_eq_of_lt hR]
      · have hℓ1 : ℓ = 1 := by omega
        subst hℓ1
        simp [hμR]
    · rw [if_neg (fun h => hμR h.2)]
      apply csub_pred_mf
      unfold mfKeys
      rw [Finset.mem_image]
      refine ⟨(μ + ℓ) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp [hμR, Nat.mod_eq_of_lt hμ]
      · have hℓ1 : ℓ = 1 := by omega
        subst hℓ1
        have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = s ∧ s = sStar b k ∧ (μ + 1) % M = R) := by
          rintro ⟨-, hdiv0, hmodrs, -, -⟩
          have ht_eq := t_decomp b k hb hk1 hk2 hk3
          have hrgt : TD.thresh b k < r := by rw [← hβr]; exact hgt
          have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
          have hmodr : r % (k / Bpart b k) = r := by
            have h1' := Nat.div_add_mod r (k / Bpart b k)
            rw [hdiv0] at h1'
            simp at h1'
            omega
          have hB1 : 1 ≤ Bpart b k := by
            have hkpos : 0 < k := hkpos_of b k hk1
            have hBp : 0 < Bpart b k := by
              unfold Bpart
              exact Nat.gcd_pos_of_pos_left _ hkpos
            omega
          have hrlt : r < k / Bpart b k := by
            rw [← hmodr]; exact Nat.mod_lt _ hK0pos
          have hslt : s < k / Bpart b k := by
            rw [← hmodrs]; exact Nat.mod_lt _ hK0pos
          have htge : k / Bpart b k ≤ TD.thresh b k := by
            rw [ht_eq]
            have h2 : 2 ≤ Bpart b k := by
              have hkpos : 0 < k := hkpos_of b k hk1
              exact two_le_B b k hb hkpos hk2
            have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [Nat.one_mul] at h3
            omega
          omega
        rw [if_neg hdip]
  · rw [if_neg (fun h => hβr h.1)]
    apply csub_pred_mf
    unfold mfKeys
    rw [Finset.mem_image]
    refine ⟨(μ + ℓ) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
        r % (k / Bpart b k) = s ∧ s = sStar b k ∧ (μ + ℓ) % M = R) := by
      rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
      have ht_eq := t_decomp b k hb hk1 hk2 hk3
      have hrgt : TD.thresh b k < r := by
        have hβk0 : β < k := hβk
        have h1 : β % (k / Bpart b k) = r % (k / Bpart b k) := by rw [hβs, hmodrs]
        have h2 : β / (k / Bpart b k) ≥ 1 := by
          by_contra hcon
          push_neg at hcon
          have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
          have hβeq : β = β % (k / Bpart b k) := by
            have h3 := Nat.div_add_mod β (k / Bpart b k)
            rw [hz] at h3
            simp at h3
            omega
          have hK0p2 : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
          have hβlt : β < k / Bpart b k := by rw [hβeq]; exact Nat.mod_lt _ hK0p2
          have htge2 : k / Bpart b k ≤ TD.thresh b k := by
            rw [ht_eq]
            have h2B : 2 ≤ Bpart b k := by
              have hkpos : 0 < k := hkpos_of b k hk1
              exact two_le_B b k hb hkpos hk2
            have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [Nat.one_mul] at h3
            omega
          omega
        have hβge : (k / Bpart b k) + β % (k / Bpart b k) ≤ β := by
          have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
            Nat.mul_le_mul_left _ h2
          simp only [Nat.mul_one] at h3
          have h4 := Nat.div_add_mod β (k / Bpart b k)
          omega
        have hmodr2 : r % (k / Bpart b k) = r := by
          have h5 := Nat.div_add_mod r (k / Bpart b k)
          rw [hdiv0] at h5
          simp at h5
          omega
        have hK0p : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
        have hrlt2 : r < k / Bpart b k := by rw [← hmodr2]; exact Nat.mod_lt _ hK0p
        have hk_eq : k = Bpart b k * (k / Bpart b k) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
          rw [ht_eq, hB2]
          simp
        have hsle : sT b k ≤ sStar b k := by
          have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
          have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
          have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
          obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
          omega
        rw [hk_eq, hB2] at hβk
        have hβge2 : (k / Bpart b k) + s ≤ β := by
          rw [← hβs]
          exact hβge
        rw [hsStarEq] at hβge2
        have hL1eq : L1nc b k = 1 := by
          have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
          by_contra hcon
          apply hnot
          constructor
          · omega
          · rw [hβs]
            exact hsStarEq
        have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
          sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
        have hK0p2 : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
        have hsTeq : sT b k = k / Bpart b k - 1 := by
          have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
          rw [e1, hL1eq]
        rw [hsStarEq2] at hβge2
        rw [hsTeq] at ht2
        have hK0ge1 : 1 ≤ k / Bpart b k := hK0p2
        have hβk2 : β < 2 * (k / Bpart b k) := by
          have hk_eq2 : k = Bpart b k * (k / Bpart b k) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
            congrArg (· * (k / Bpart b k)) hB2
          calc β < k := hβk0
            _ = Bpart b k * (k / Bpart b k) := hk_eq2
            _ = 2 * (k / Bpart b k) := e2
        omega
      have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
      have hmodr : r % (k / Bpart b k) = r := by
        have h1' := Nat.div_add_mod r (k / Bpart b k)
        rw [hdiv0] at h1'
        simp at h1'
        omega
      have hB1 : 1 ≤ Bpart b k := by
        have hkpos : 0 < k := hkpos_of b k hk1
        have hBp : 0 < Bpart b k := by
          unfold Bpart
          exact Nat.gcd_pos_of_pos_left _ hkpos
        omega
      have hrlt3 : r < k / Bpart b k := by
        rw [← hmodr]; exact Nat.mod_lt _ hK0pos
      have htge3 : k / Bpart b k ≤ TD.thresh b k := by
        rw [ht_eq]
        have h2B : 2 ≤ Bpart b k := by
          have hkpos : 0 < k := hkpos_of b k hk1
          exact two_le_B b k hb hkpos hk2
        have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.one_mul] at h3
        omega
      omega
    rw [if_neg hdip]

-- β>t crossed 案：键 (s,0,((μ+ℓ)%M+1)%M,acc,nxt) 落 mfKeys/accKeys C 支/nxtKeys

lemma csub_top_cross (b M R k r s β ℓ μ : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M)
    (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b)
    (hμ : μ < M) (hℓ : ℓ < 2) (hgt : TD.thresh b k < β)
    (hnot : ¬ (1 < L1nc b k ∧ β % (k / Bpart b k) = sStar b k))
    (hcross : sStar b k < β % (k / Bpart b k))
    (hβk : β < k)
    (hβs : β % (k / Bpart b k) = s) :
    ncKey b M R k r β (1, ℓ, μ) ∈ predKeys b M R k r s := by
  have hsStar : sStar b k < s := by rw [← hβs]; exact hcross
  rw [ncKey_top_cross b M R k r β ℓ μ hμ hgt hnot hcross, hβs]
  by_cases hβr : β = r
  · by_cases hμR : μ = R
    · by_cases hhit : succHits b k r s = true
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          rw [if_pos ⟨hβr, hμR⟩, if_pos hhit,
            if_pos (by simp [hμR, Nat.mod_eq_of_lt hR] : (μ + 0) % M = R)]
          apply csub_pred_acc
          have hC : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
              ¬ (1 < L1nc b k ∧ s = sStar b k) := by
            refine ⟨by rw [← hβr]; exact hgt, by rw [← hβr]; exact hβs, ?_⟩
            intro hcon
            apply hnot
            rw [hβs]
            exact hcon
          unfold accKeys
          rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧
              r < TD.thresh b k ∧ ¬ (Bpart b k = 2 ∧
                r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                r % (k / Bpart b k) = s)))]
          rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧
              s = sT b k))]
          rw [if_pos hC, if_pos hsStar, if_pos hhit]
          simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_singleton]
          refine Or.inl ?_
          have e1 : ((R + 0) % M + 1) % M = (R + 1) % M := by
            simp only [Nat.add_zero]
            rw [Nat.mod_eq_of_lt hR]
          simp [hμR, e1]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          have hne : (μ + 1) % M ≠ R := by
            rw [hμR]
            have h1 : (R + 1) % M ≠ R := mod_succ_ne_self M R hM hR
            exact h1
          rw [if_pos ⟨hβr, hμR⟩, if_pos hhit, if_neg hne]
          apply csub_pred_acc
          have hC : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
              ¬ (1 < L1nc b k ∧ s = sStar b k) := by
            refine ⟨by rw [← hβr]; exact hgt, by rw [← hβr]; exact hβs, ?_⟩
            intro hcon
            apply hnot
            rw [hβs]
            exact hcon
          unfold accKeys
          rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧
              r < TD.thresh b k ∧ ¬ (Bpart b k = 2 ∧
                r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                r % (k / Bpart b k) = s)))]
          rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧
              s = sT b k))]
          rw [if_pos hC, if_pos hsStar, if_pos hhit]
          simp [hμR, hne, mod_succ_ne_self M R hM hR]
      · rw [if_pos ⟨hβr, hμR⟩, if_neg hhit]
        apply csub_pred_acc
        have hC : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
            ¬ (1 < L1nc b k ∧ s = sStar b k) := by
          refine ⟨by rw [← hβr]; exact hgt, by rw [← hβr]; exact hβs, ?_⟩
          intro hcon
          apply hnot
          rw [hβs]
          exact hcon
        unfold accKeys
        rw [if_neg (by omega : ¬ (r % (k / Bpart b k) = s ∧
            r < TD.thresh b k ∧ ¬ (Bpart b k = 2 ∧
              r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
              r % (k / Bpart b k) = s)))]
        rw [if_neg (by omega : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧
            s = sT b k))]
        rw [if_pos hC, if_pos hsStar, if_neg hhit]
        simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          simp [hμR, Nat.mod_eq_of_lt hR]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          simp [hμR, mod_succ_ne_self M R hM hR]
    · by_cases hhit : succHits b k r s = true
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          rw [if_neg (fun h => hμR h.2), if_pos hhit,
            if_neg (by simp [hμR, Nat.mod_eq_of_lt hμ] : ¬ (μ + 0) % M = R)]
          apply csub_pred_mf
          unfold mfKeys
          rw [Finset.mem_image]
          refine ⟨((μ + 0) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
          have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
              r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + 0) % M + 1) % M = R) := by
            rintro ⟨-, hdiv0, -, -, -⟩
            have ht_eq := t_decomp b k hb hk1 hk2 hk3
            have hrgt : TD.thresh b k < r := by rw [← hβr]; exact hgt
            have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
            have hB2le : 2 ≤ Bpart b k := by
              have hkpos : 0 < k := hkpos_of b k hk1
              exact two_le_B b k hb hkpos hk2
            have hmodr : r % (k / Bpart b k) = r := by
              have h1' := Nat.div_add_mod r (k / Bpart b k)
              rw [hdiv0] at h1'
              simp at h1'
              omega
            have hrlt : r < k / Bpart b k := by
              rw [← hmodr]; exact Nat.mod_lt _ hK0pos
            have htge : k / Bpart b k ≤ TD.thresh b k := by
              rw [ht_eq]
              have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                Nat.mul_le_mul_right _ (by omega)
              simp only [Nat.one_mul] at h3
              omega
            omega
          rw [if_neg hdip]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          by_cases hν : (μ + 1) % M = R
          · rw [if_neg (fun h => hμR h.2), if_pos hhit, if_pos hν]
            apply csub_pred_nxt
            unfold nxtKeys
            rw [if_pos ⟨hsStar, hhit⟩]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine Or.inr ?_
            simp [hν, Nat.add_mod]
          · rw [if_neg (fun h => hμR h.2), if_pos hhit, if_neg hν]
            apply csub_pred_mf
            unfold mfKeys
            rw [Finset.mem_image]
            refine ⟨((μ + 1) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
            have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
                r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + 1) % M + 1) % M = R) := by
              rintro ⟨-, hdiv0, -, -, -⟩
              have ht_eq := t_decomp b k hb hk1 hk2 hk3
              have hrgt : TD.thresh b k < r := by rw [← hβr]; exact hgt
              have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
              have hB2le : 2 ≤ Bpart b k := by
                have hkpos : 0 < k := hkpos_of b k hk1
                exact two_le_B b k hb hkpos hk2
              have hmodr : r % (k / Bpart b k) = r := by
                have h1' := Nat.div_add_mod r (k / Bpart b k)
                rw [hdiv0] at h1'
                simp at h1'
                omega
              have hrlt : r < k / Bpart b k := by
                rw [← hmodr]; exact Nat.mod_lt _ hK0pos
              have htge : k / Bpart b k ≤ TD.thresh b k := by
                rw [ht_eq]
                have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                  Nat.mul_le_mul_right _ (by omega)
                simp only [Nat.one_mul] at h3
                omega
              omega
            rw [if_neg hdip]
      · rw [if_neg (fun h => hμR h.2), if_neg hhit]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        refine ⟨((μ + ℓ) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + ℓ) % M + 1) % M = R) := by
          rintro ⟨-, hdiv0, -, -, -⟩
          have ht_eq := t_decomp b k hb hk1 hk2 hk3
          have hrgt : TD.thresh b k < r := by rw [← hβr]; exact hgt
          have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
          have hB2le : 2 ≤ Bpart b k := by
            have hkpos : 0 < k := hkpos_of b k hk1
            exact two_le_B b k hb hkpos hk2
          have hmodr : r % (k / Bpart b k) = r := by
            have h1' := Nat.div_add_mod r (k / Bpart b k)
            rw [hdiv0] at h1'
            simp at h1'
            omega
          have hrlt : r < k / Bpart b k := by
            rw [← hmodr]; exact Nat.mod_lt _ hK0pos
          have htge : k / Bpart b k ≤ TD.thresh b k := by
            rw [ht_eq]
            have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [Nat.one_mul] at h3
            omega
          omega
        rw [if_neg hdip]
  · rw [if_neg (fun h => hβr h.1)]
    by_cases hμR : μ = R
    · by_cases hhit : succHits b k r s = true
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          rw [if_pos hhit, if_pos (by simp [hμR, Nat.mod_eq_of_lt hR, Nat.mod_eq_of_lt hμ] : (μ + 0) % M = R)]
          apply csub_pred_nxt
          unfold nxtKeys
          rw [if_pos ⟨hsStar, hhit⟩]
          simp [hμR, Nat.mod_eq_of_lt hR]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          have hne : (μ + 1) % M ≠ R := by
            rw [hμR]
            by_cases h : R + 1 < M
            · rw [Nat.mod_eq_of_lt h]
              omega
            · rw [show R + 1 = M by omega, Nat.mod_self]
              omega
          rw [if_pos hhit, if_neg hne]
          apply csub_pred_mf
          unfold mfKeys
          rw [Finset.mem_image]
          refine ⟨((μ + 1) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
          have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
              r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + 1) % M + 1) % M = R) := by
            rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
            have ht_eq := t_decomp b k hb hk1 hk2 hk3
            have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
            have hmodr : r % (k / Bpart b k) = r := by
              have h1' := Nat.div_add_mod r (k / Bpart b k)
              rw [hdiv0] at h1'
              simp at h1'
              omega
            have hrlt : r < k / Bpart b k := by
              rw [← hmodr]; exact Nat.mod_lt _ hK0pos
            have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
              rw [ht_eq, hB2]
              simp
            have hsle : sT b k ≤ sStar b k := by
              have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
              have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
              have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
              obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
              omega
            have hβge : (k / Bpart b k) + s ≤ β := by
              have h2 : β / (k / Bpart b k) ≥ 1 := by
                by_contra hcon
                push_neg at hcon
                have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
                have hβeq : β = β % (k / Bpart b k) := by
                  have h3 := Nat.div_add_mod β (k / Bpart b k)
                  rw [hz] at h3
                  simp at h3
                  omega
                have hβlt : β < k / Bpart b k := by
                  rw [hβeq]; exact Nat.mod_lt _ hK0pos
                have htge2 : k / Bpart b k ≤ TD.thresh b k := by
                  rw [ht_eq]
                  have h2B : 2 ≤ Bpart b k := by
                    have hkpos : 0 < k := hkpos_of b k hk1
                    exact two_le_B b k hb hkpos hk2
                  have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                    Nat.mul_le_mul_right _ (by omega)
                  simp only [Nat.one_mul] at h3
                  omega
                omega
              have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
                Nat.mul_le_mul_left _ h2
              simp only [Nat.mul_one] at h3
              have h4 := Nat.div_add_mod β (k / Bpart b k)
              rw [hβs] at h4
              omega
            have hL1eq : L1nc b k = 1 := by
              have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
              by_contra hcon
              apply hnot
              constructor
              · omega
              · rw [hβs]; exact hsStarEq
            have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
              sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
            have hsTeq : sT b k = k / Bpart b k - 1 := by
              have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
              rw [e1, hL1eq]
            have hk_eq : k = Bpart b k * (k / Bpart b k) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
              congrArg (· * (k / Bpart b k)) hB2
            have hβk2 : β < 2 * (k / Bpart b k) := by
              calc β < k := hβk
                _ = Bpart b k * (k / Bpart b k) := hk_eq
                _ = 2 * (k / Bpart b k) := e2
            rw [hsStarEq, hsStarEq2] at hβge
            rw [hsTeq] at ht2
            omega
          rw [if_neg hdip]
      · rw [if_neg hhit]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        refine ⟨((μ + ℓ) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + ℓ) % M + 1) % M = R) := by
          rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
          have ht_eq := t_decomp b k hb hk1 hk2 hk3
          have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
          have hmodr : r % (k / Bpart b k) = r := by
            have h1' := Nat.div_add_mod r (k / Bpart b k)
            rw [hdiv0] at h1'
            simp at h1'
            omega
          have hrlt : r < k / Bpart b k := by
            rw [← hmodr]; exact Nat.mod_lt _ hK0pos
          have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
            rw [ht_eq, hB2]
            simp
          have hsle : sT b k ≤ sStar b k := by
            have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
            have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
            have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
            obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
            omega
          have hβge : (k / Bpart b k) + s ≤ β := by
            have h2 : β / (k / Bpart b k) ≥ 1 := by
              by_contra hcon
              push_neg at hcon
              have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
              have hβeq : β = β % (k / Bpart b k) := by
                have h3 := Nat.div_add_mod β (k / Bpart b k)
                rw [hz] at h3
                simp at h3
                omega
              have hβlt : β < k / Bpart b k := by
                rw [hβeq]; exact Nat.mod_lt _ hK0pos
              have htge2 : k / Bpart b k ≤ TD.thresh b k := by
                rw [ht_eq]
                have h2B : 2 ≤ Bpart b k := by
                  have hkpos : 0 < k := hkpos_of b k hk1
                  exact two_le_B b k hb hkpos hk2
                have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                  Nat.mul_le_mul_right _ (by omega)
                simp only [Nat.one_mul] at h3
                omega
              omega
            have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
              Nat.mul_le_mul_left _ h2
            simp only [Nat.mul_one] at h3
            have h4 := Nat.div_add_mod β (k / Bpart b k)
            rw [hβs] at h4
            omega
          have hL1eq : L1nc b k = 1 := by
            have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
            by_contra hcon
            apply hnot
            constructor
            · omega
            · rw [hβs]; exact hsStarEq
          have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
            sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
          have hsTeq : sT b k = k / Bpart b k - 1 := by
            have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
            rw [e1, hL1eq]
          have hk_eq : k = Bpart b k * (k / Bpart b k) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
            congrArg (· * (k / Bpart b k)) hB2
          have hβk2 : β < 2 * (k / Bpart b k) := by
            calc β < k := hβk
              _ = Bpart b k * (k / Bpart b k) := hk_eq
              _ = 2 * (k / Bpart b k) := e2
          rw [hsStarEq, hsStarEq2] at hβge
          rw [hsTeq] at ht2
          omega
        rw [if_neg hdip]
    · by_cases hhit : succHits b k r s = true
      · by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          rw [if_pos hhit,
            if_neg (by simp [hμR, Nat.mod_eq_of_lt hμ] : ¬ (μ + 0) % M = R)]
          apply csub_pred_mf
          unfold mfKeys
          rw [Finset.mem_image]
          refine ⟨((μ + 0) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
          have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
              r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + 0) % M + 1) % M = R) := by
            rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
            have ht_eq := t_decomp b k hb hk1 hk2 hk3
            have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
            have hmodr : r % (k / Bpart b k) = r := by
              have h1' := Nat.div_add_mod r (k / Bpart b k)
              rw [hdiv0] at h1'
              simp at h1'
              omega
            have hrlt : r < k / Bpart b k := by
              rw [← hmodr]; exact Nat.mod_lt _ hK0pos
            have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
              rw [ht_eq, hB2]
              simp
            have hsle : sT b k ≤ sStar b k := by
              have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
              have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
              have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
              obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
              omega
            have hβge : (k / Bpart b k) + s ≤ β := by
              have h2 : β / (k / Bpart b k) ≥ 1 := by
                by_contra hcon
                push_neg at hcon
                have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
                have hβeq : β = β % (k / Bpart b k) := by
                  have h3 := Nat.div_add_mod β (k / Bpart b k)
                  rw [hz] at h3
                  simp at h3
                  omega
                have hβlt : β < k / Bpart b k := by
                  rw [hβeq]; exact Nat.mod_lt _ hK0pos
                have htge2 : k / Bpart b k ≤ TD.thresh b k := by
                  rw [ht_eq]
                  have h2B : 2 ≤ Bpart b k := by
                    have hkpos : 0 < k := hkpos_of b k hk1
                    exact two_le_B b k hb hkpos hk2
                  have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                    Nat.mul_le_mul_right _ (by omega)
                  simp only [Nat.one_mul] at h3
                  omega
                omega
              have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
                Nat.mul_le_mul_left _ h2
              simp only [Nat.mul_one] at h3
              have h4 := Nat.div_add_mod β (k / Bpart b k)
              rw [hβs] at h4
              omega
            have hL1eq : L1nc b k = 1 := by
              have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
              by_contra hcon
              apply hnot
              constructor
              · omega
              · rw [hβs]; exact hsStarEq
            have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
              sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
            have hsTeq : sT b k = k / Bpart b k - 1 := by
              have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
              rw [e1, hL1eq]
            have hk_eq : k = Bpart b k * (k / Bpart b k) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
              congrArg (· * (k / Bpart b k)) hB2
            have hβk2 : β < 2 * (k / Bpart b k) := by
              calc β < k := hβk
                _ = Bpart b k * (k / Bpart b k) := hk_eq
                _ = 2 * (k / Bpart b k) := e2
            rw [hsStarEq, hsStarEq2] at hβge
            rw [hsTeq] at ht2
            omega
          rw [if_neg hdip]
        · have hℓ1 : ℓ = 1 := by omega
          subst hℓ1
          by_cases hν : (μ + 1) % M = R
          · rw [if_pos hhit, if_pos hν]
            apply csub_pred_nxt
            unfold nxtKeys
            rw [if_pos ⟨hsStar, hhit⟩]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine Or.inr ?_
            simp [hν, Nat.add_mod]
          · rw [if_pos hhit, if_neg hν]
            apply csub_pred_mf
            unfold mfKeys
            rw [Finset.mem_image]
            refine ⟨((μ + 1) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
            have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
                r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + 1) % M + 1) % M = R) := by
              rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
              have ht_eq := t_decomp b k hb hk1 hk2 hk3
              have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
              have hmodr : r % (k / Bpart b k) = r := by
                have h1' := Nat.div_add_mod r (k / Bpart b k)
                rw [hdiv0] at h1'
                simp at h1'
                omega
              have hrlt : r < k / Bpart b k := by
                rw [← hmodr]; exact Nat.mod_lt _ hK0pos
              have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
                rw [ht_eq, hB2]
                simp
              have hsle : sT b k ≤ sStar b k := by
                have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
                have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
                have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
                obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
                omega
              have hβge : (k / Bpart b k) + s ≤ β := by
                have h2 : β / (k / Bpart b k) ≥ 1 := by
                  by_contra hcon
                  push_neg at hcon
                  have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
                  have hβeq : β = β % (k / Bpart b k) := by
                    have h3 := Nat.div_add_mod β (k / Bpart b k)
                    rw [hz] at h3
                    simp at h3
                    omega
                  have hβlt : β < k / Bpart b k := by
                    rw [hβeq]; exact Nat.mod_lt _ hK0pos
                  have htge2 : k / Bpart b k ≤ TD.thresh b k := by
                    rw [ht_eq]
                    have h2B : 2 ≤ Bpart b k := by
                      have hkpos : 0 < k := hkpos_of b k hk1
                      exact two_le_B b k hb hkpos hk2
                    have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                      Nat.mul_le_mul_right _ (by omega)
                    simp only [Nat.one_mul] at h3
                    omega
                  omega
                have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
                  Nat.mul_le_mul_left _ h2
                simp only [Nat.mul_one] at h3
                have h4 := Nat.div_add_mod β (k / Bpart b k)
                rw [hβs] at h4
                omega
              have hL1eq : L1nc b k = 1 := by
                have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
                by_contra hcon
                apply hnot
                constructor
                · omega
                · rw [hβs]; exact hsStarEq
              have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
                sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
              have hsTeq : sT b k = k / Bpart b k - 1 := by
                have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
                rw [e1, hL1eq]
              have hk_eq : k = Bpart b k * (k / Bpart b k) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
              have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
                congrArg (· * (k / Bpart b k)) hB2
              have hβk2 : β < 2 * (k / Bpart b k) := by
                calc β < k := hβk
                  _ = Bpart b k * (k / Bpart b k) := hk_eq
                  _ = 2 * (k / Bpart b k) := e2
              rw [hsStarEq, hsStarEq2] at hβge
              rw [hsTeq] at ht2
              omega
            rw [if_neg hdip]
      · rw [if_neg hhit]
        apply csub_pred_mf
        unfold mfKeys
        rw [Finset.mem_image]
        refine ⟨((μ + ℓ) % M + 1) % M, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        have hdip : ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = s ∧ s = sStar b k ∧ ((μ + ℓ) % M + 1) % M = R) := by
          rintro ⟨hB2, hdiv0, hmodrs, hsStarEq, -⟩
          have ht_eq := t_decomp b k hb hk1 hk2 hk3
          have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
          have hmodr : r % (k / Bpart b k) = r := by
            have h1' := Nat.div_add_mod r (k / Bpart b k)
            rw [hdiv0] at h1'
            simp at h1'
            omega
          have hrlt : r < k / Bpart b k := by
            rw [← hmodr]; exact Nat.mod_lt _ hK0pos
          have ht2 : TD.thresh b k = (k / Bpart b k) + sT b k := by
            rw [ht_eq, hB2]
            simp
          have hsle : sT b k ≤ sStar b k := by
            have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
            have e2 : sStar b k = k / Bpart b k - L2nc b k := rfl
            have e3 := (L2_bounds b k hb hk1 hk2 hk3).2
            obtain ⟨-, e4⟩ := L1_bounds b k hb hk1 hk2 hk3
            omega
          have hβge : (k / Bpart b k) + s ≤ β := by
            have h2 : β / (k / Bpart b k) ≥ 1 := by
              by_contra hcon
              push_neg at hcon
              have hz : β / (k / Bpart b k) = 0 := Nat.lt_one_iff.1 hcon
              have hβeq : β = β % (k / Bpart b k) := by
                have h3 := Nat.div_add_mod β (k / Bpart b k)
                rw [hz] at h3
                simp at h3
                omega
              have hβlt : β < k / Bpart b k := by
                rw [hβeq]; exact Nat.mod_lt _ hK0pos
              have htge2 : k / Bpart b k ≤ TD.thresh b k := by
                rw [ht_eq]
                have h2B : 2 ≤ Bpart b k := by
                  have hkpos : 0 < k := hkpos_of b k hk1
                  exact two_le_B b k hb hkpos hk2
                have h3 : (1 : ℕ) * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
                  Nat.mul_le_mul_right _ (by omega)
                simp only [Nat.one_mul] at h3
                omega
              omega
            have h3 : (k / Bpart b k) * 1 ≤ (k / Bpart b k) * (β / (k / Bpart b k)) :=
              Nat.mul_le_mul_left _ h2
            simp only [Nat.mul_one] at h3
            have h4 := Nat.div_add_mod β (k / Bpart b k)
            rw [hβs] at h4
            omega
          have hL1eq : L1nc b k = 1 := by
            have h1le : 1 ≤ L1nc b k := (L1_bounds b k hb hk1 hk2 hk3).1
            by_contra hcon
            apply hnot
            constructor
            · omega
            · rw [hβs]; exact hsStarEq
          have hsStarEq2 : sStar b k = k / Bpart b k - 1 :=
            sStar_eq_of_L1eq1 b k hb hk1 hk2 hk3 hL1eq
          have hsTeq : sT b k = k / Bpart b k - 1 := by
            have e1 : sT b k = k / Bpart b k - L1nc b k := rfl
            rw [e1, hL1eq]
          have hk_eq : k = Bpart b k * (k / Bpart b k) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
          have e2 : Bpart b k * (k / Bpart b k) = 2 * (k / Bpart b k) :=
            congrArg (· * (k / Bpart b k)) hB2
          have hβk2 : β < 2 * (k / Bpart b k) := by
            calc β < k := hβk
              _ = Bpart b k * (k / Bpart b k) := hk_eq
              _ = 2 * (k / Bpart b k) := e2
          rw [hsStarEq, hsStarEq2] at hβge
          rw [hsTeq] at ht2
          omega
        rw [if_neg hdip]

lemma s_keys_sub (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) :
    sLayers b M R k r s ⊆ predKeys b M R k r s := by
  intro y hy
  obtain ⟨β, hβmem, hyβ⟩ := Finset.mem_biUnion.1 hy
  simp only [Finset.mem_filter, Finset.mem_range] at hβmem
  obtain ⟨hβk, hβs⟩ := hβmem
  have hydef : y ∈ insert (ncKey b M R k r β (0, 0, 0))
      ((Finset.range 2 ×ˢ Finset.range M).image
        fun p => ncKey b M R k r β (1, p.1, p.2)) := hyβ
  by_cases hyt : y = ncKey b M R k r β (0, 0, 0)
  · rw [hyt, ncKey_U_eq b M R k r β]
    -- (1,0,0) 支与 (1,0,0) 同形，按 β 与 t 的 trichotomy 分派
    rcases lt_trichotomy β (TD.thresh b k) with hlt | heq | hgt
    · exact csub_lt_branch b M R k r s β 0 0 hb hM hk1 hk2 hk3 (by omega) hlt hβs
    · subst heq
      have hβT : TD.thresh b k % (k / Bpart b k) = s := hβs
      by_cases hL1eq : L1nc b k = 1
      · exact csub_eq_t_full b M R k r s 0 0 hb hM hk1 hk2 hk3 (by omega) (by omega) hL1eq hβT
      · have hL1gt : 1 < L1nc b k := by
          have h1 := (L1_bounds b k hb hk1 hk2 hk3).1
          omega
        exact csub_eq_t_zero b M R k r s 0 hb hM hk1 hk2 hk3 (by omega) hL1gt hβT
    · by_cases hiso : 1 < L1nc b k ∧ β % (k / Bpart b k) = sStar b k
      · obtain ⟨hL1gt, hβS⟩ := hiso
        have hsS : s = sStar b k := by rw [← hβS]; exact hβs.symm
        exact csub_top_iso b M R k r s β 0 0 hb hM hR hk1 hk2 hk3 (by omega) (by omega) hgt hL1gt hβs hsS
      · by_cases hcross : sStar b k < β % (k / Bpart b k)
        · exact csub_top_cross b M R k r s β 0 0 hb hM hR hk1 hk2 hk3 (by omega) (by omega) hgt hiso hcross hβk hβs
        · exact csub_top_merged b M R k r s β 0 0 hb hM hR hk1 hk2 hk3 (by omega) (by omega) hgt hiso hcross hβk hβs
  · rcases Finset.mem_insert.1 hydef with h | h
    · exfalso; exact hyt h
    · obtain ⟨⟨ℓ, μ⟩, hpm, rfl⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_product, Finset.mem_range] at hpm
      obtain ⟨hℓ, hμ⟩ := hpm
      rcases lt_trichotomy β (TD.thresh b k) with hlt | heq | hgt
      · exact csub_lt_branch b M R k r s β ℓ μ hb hM hk1 hk2 hk3 hμ hlt hβs
      · subst heq
        have hβT : TD.thresh b k % (k / Bpart b k) = s := hβs
        by_cases hL1eq : L1nc b k = 1
        · exact csub_eq_t_full b M R k r s ℓ μ hb hM hk1 hk2 hk3 hμ hℓ hL1eq hβT
        · have hL1gt : 1 < L1nc b k := by
            have h1 := (L1_bounds b k hb hk1 hk2 hk3).1
            omega
          by_cases hℓ0 : ℓ = 0
          · subst hℓ0
            exact csub_eq_t_zero b M R k r s μ hb hM hk1 hk2 hk3 hμ hL1gt hβT
          · have hℓ1 : ℓ = 1 := by omega
            subst hℓ1
            exact csub_eq_t_orph b M R k r s μ hb hM hk1 hk2 hk3 hμ hL1gt hβT
      · by_cases hiso : 1 < L1nc b k ∧ β % (k / Bpart b k) = sStar b k
        · obtain ⟨hL1gt, hβS⟩ := hiso
          have hsS : s = sStar b k := by rw [← hβS]; exact hβs.symm
          exact csub_top_iso b M R k r s β ℓ μ hb hM hR hk1 hk2 hk3 hμ hℓ hgt hL1gt hβs hsS
        · by_cases hcross : sStar b k < β % (k / Bpart b k)
          · exact csub_top_cross b M R k r s β ℓ μ hb hM hR hk1 hk2 hk3 hμ hℓ hgt hiso hcross hβk hβs
          · exact csub_top_merged b M R k r s β ℓ μ hb hM hR hk1 hk2 hk3 hμ hℓ hgt hiso hcross hβk hβs


end NCTD
