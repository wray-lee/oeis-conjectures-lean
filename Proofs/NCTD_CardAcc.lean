import Proofs.NCTD_CardDefs

/-!
# r41 NCTD 计数：`acc_extra_eq_eNCTD`

注（2026-12-14 接手核对）：原陈述 RHS 多了尾项
`(if 1 < L1nc b k ∧ s = sStar b k then (if TD.thresh b k < r ∧ r % (k / Bpart b k) = s then 2 else 0) else 0)`，
与 `isoKeys` 的 +2 重复（LHS 第四项已是它）。反例 (b,k,r,s)=(4,6,5,2)：
lhs=2, rhs=4，见 log-NCTD_CardAcc.md。现删去该重复尾项；
CardStmt 桩 `acc_extra_eq_eNCTD'` 须同步改（组装时只留本引理）。
-/

namespace NCTD

open EJC28P12

lemma acc_extra_eq_eNCTD (b M R k r s : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) (hs : s < k / Bpart b k) :
    (if r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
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
     else 0) := by
  have hkpos : 0 < k := hkpos_of b k hk1
  have hK0pos : 0 < k / Bpart b k := K0pos_of b k hb hk1 hk2 hk3
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  obtain ⟨hL1pos, hL1leK0⟩ := L1_bounds b k hb hk1 hk2 hk3
  have htd := t_decomp b k hb hk1 hk2 hk3
  have hmod := Nat.div_add_mod r (k / Bpart b k)
  by_cases hseq : s = r % (k / Bpart b k)
  · rw [if_pos hseq]
    by_cases hcase1 : r = TD.thresh b k ∧ L1nc b k = 1
    · obtain ⟨hr2, hL1one⟩ := hcase1
      have hcase1' : r = TD.thresh b k ∧ L1nc b k = 1 := ⟨hr2, hL1one⟩
      have hneg1 : ¬ (1 < L1nc b k ∧ s = sStar b k) := by omega
      have nA : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
          ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
            r % (k / Bpart b k) = s)) := by intro hh; omega
      have nB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by intro hh; omega
      have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
          ¬ (1 < L1nc b k ∧ s = sStar b k)) := by intro hh; omega
      rw [if_neg nA, if_neg nB, if_neg nC, if_neg hneg1, if_pos hcase1']
    · rw [if_neg hcase1]
      by_cases hcase2 : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k
      · obtain ⟨hB2, hα0, hsS⟩ := hcase2
        have hcase2' : Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k := ⟨hB2, hα0, hsS⟩
        have hrK : r < k / Bpart b k := by
          have h2 : r = r % (k / Bpart b k) := by rw [← hmod, hα0]; simp
          rw [h2]; exact Nat.mod_lt _ hK0pos
        have htge : k / Bpart b k ≤ TD.thresh b k := by
          rw [htd]
          have hge : 1 * (k / Bpart b k) ≤ (Bpart b k - 1) * (k / Bpart b k) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have nA : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
            ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
              r % (k / Bpart b k) = s)) := by
          rintro ⟨-, -, hdip⟩
          exact hdip ⟨hB2, hα0, hsS, hseq.symm⟩
        have nB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by
          rintro ⟨hr2, hL1gt, hsT⟩
          have hrt : r % (k / Bpart b k) = sT b k := srt_eq_sT_of b k r hb hk1 hk2 hk3 hr2
          have hstlt : sT b k < sStar b k := sT_lt_sStar_of_gt b k hb hk1 hk2 hk3 hL1gt
          omega
        have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
            ¬ (1 < L1nc b k ∧ s = sStar b k)) := by intro hh; omega
        have nInner : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s) := by intro hh; omega
        rw [if_neg nA, if_neg nB, if_neg nC, if_pos hcase2']
        by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
        · rw [if_pos hiso, if_neg nInner]
        · rw [if_neg hiso]
      · rw [if_neg hcase2]
        by_cases hgt : TD.thresh b k < r
        · rw [if_pos hgt]
          have nA : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
              ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                r % (k / Bpart b k) = s)) := by intro hh; omega
          have nB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by intro hh; omega
          by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
          · have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                ¬ (1 < L1nc b k ∧ s = sStar b k)) := by rintro ⟨-, -, hnot⟩; exact hnot hiso
            rw [if_neg nA, if_neg nB, if_neg nC, if_pos hiso, if_pos ⟨hgt, hseq.symm⟩]
          · have hC : TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                ¬ (1 < L1nc b k ∧ s = sStar b k) := ⟨hgt, hseq.symm, hiso⟩
            rw [if_neg nA, if_neg nB, if_pos hC, if_neg hiso]
        · rw [if_neg hgt]
          by_cases hlt : r < TD.thresh b k
          · have hA : r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                  r % (k / Bpart b k) = s) :=
              ⟨hseq.symm, hlt, fun hh => hcase2 ⟨hh.1, hh.2.1, hh.2.2.1⟩⟩
            have nB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by intro hh; omega
            have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                ¬ (1 < L1nc b k ∧ s = sStar b k)) := by intro hh; omega
            have nInner : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s) := by intro hh; omega
            rw [if_pos hA, if_neg nB, if_neg nC]
            by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
            · rw [if_pos hiso, if_neg nInner]
            · rw [if_neg hiso]
          · have hr2 : r = TD.thresh b k := by omega
            have hL1gt : 1 < L1nc b k := by omega
            have hsT : s = sT b k := by rw [hseq]; exact srt_eq_sT_of b k r hb hk1 hk2 hk3 hr2
            have nA : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
                ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
                  r % (k / Bpart b k) = s)) := by intro hh; omega
            have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
                ¬ (1 < L1nc b k ∧ s = sStar b k)) := by intro hh; omega
            have nInner : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s) := by simp [hr2]
            rw [if_neg nA, if_pos ⟨hr2, hL1gt, hsT⟩, if_neg nC]
            by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
            · rw [if_pos hiso, if_neg nInner]
            · rw [if_neg hiso]
  · rw [if_neg hseq]
    have nA : ¬ (r % (k / Bpart b k) = s ∧ r < TD.thresh b k ∧
        ¬ (Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k ∧
          r % (k / Bpart b k) = s)) := fun hh => hseq hh.1.symm
    have nB : ¬ (r = TD.thresh b k ∧ 1 < L1nc b k ∧ s = sT b k) := by
      rintro ⟨hr2, -, hsT⟩
      have hrt : r % (k / Bpart b k) = sT b k := srt_eq_sT_of b k r hb hk1 hk2 hk3 hr2
      exact hseq (by rw [hsT, hrt])
    have nC : ¬ (TD.thresh b k < r ∧ r % (k / Bpart b k) = s ∧
        ¬ (1 < L1nc b k ∧ s = sStar b k)) := fun hh => hseq hh.2.1.symm
    rw [if_neg nA, if_neg nB, if_neg nC]
    by_cases hiso : 1 < L1nc b k ∧ s = sStar b k
    · rw [if_pos hiso, if_neg (fun hh => hseq hh.2.symm)]
    · rw [if_neg hiso]


end NCTD
