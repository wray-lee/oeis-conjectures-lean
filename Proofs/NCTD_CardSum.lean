import Proofs.NCTD_CardPred
import Proofs.NCTD_CardE

/-!
# r41 NCTD 计数：`total_eNCTD`
-/

namespace NCTD

open EJC28P12

lemma cs_sum_ind (b M R k : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) :
    (sT b k < k / Bpart b k) ∧ (sStar b k < k / Bpart b k) := by
  have hK0pos := K0pos_of b k hb hk1 hk2 hk3
  have hL1 := (L1_bounds b k hb hk1 hk2 hk3).1
  have hL2 := (L2_bounds b k hb hk1 hk2 hk3).1
  constructor
  · show k / Bpart b k - L1nc b k < k / Bpart b k
    omega
  · show k / Bpart b k - L2nc b k < k / Bpart b k
    have hL1le := (L1_bounds b k hb hk1 hk2 hk3).2
    have hL2le := (L2_bounds b k hb hk1 hk2 hk3).2
    omega

lemma cs_unq (b k r s t : ℕ) (hb : 3 ≤ b)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k)
    (hs : s < k / Bpart b k) (hdS : sStar b k < s) (hSh : succHits b k r s = true)
    (ht : t < k / Bpart b k) (hdS' : sStar b k < t) (hTh : succHits b k r t = true) :
    s = t := by
  have hK0pos := K0pos_of b k hb hk1 hk2 hk3
  have hkpos := hkpos_of b k hk1
  have hBdk : Bpart b k ∣ k := Nat.gcd_dvd_left _ _
  have hk_eq : Bpart b k * (k / Bpart b k) = k := Nat.mul_div_cancel' hBdk
  have hb_eq : Bpart b k * (b / Bpart b k) = b := Nat.mul_div_cancel' hk3
  have hBge2 : 2 ≤ Bpart b k := two_le_B b k hb hkpos hk2
  obtain ⟨-, _, d1, hd1, hhit1⟩ := (inCr_iff b k r s hs).1 ⟨hdS, hSh⟩
  obtain ⟨-, _, d2, hd2, hhit2⟩ := (inCr_iff b k r t ht).1 ⟨hdS', hTh⟩
  have hjeq : ∀ x d, x < k / Bpart b k → d < b → sStar b k < x →
      (b * x + d) % k = r → b * x + d = r + (b / Bpart b k - 1) * k := by
    intro x d hx hd hxS hhit
    have hdm := Nat.div_add_mod (b * x + d) k
    rw [hhit] at hdm
    have hjlt : (b * x + d) / k < b / Bpart b k := by
      rw [Nat.div_lt_iff_lt_mul hkpos]
      have h1 : b * x ≤ b * (k / Bpart b k - 1) := Nat.mul_le_mul_left b (by omega)
      have h2 : b * (k / Bpart b k - 1) = b * (k / Bpart b k) - b := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h3 : b ≤ b * (k / Bpart b k) := Nat.le_mul_of_pos_right b hK0pos
      have hbk : b * (k / Bpart b k) = (b / Bpart b k) * k := by
        calc b * (k / Bpart b k) = (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) := by rw [hb_eq]
          _ = (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
          _ = (b / Bpart b k) * k := by rw [hk_eq]
      omega
    have hjge : b / Bpart b k - 1 ≤ (b * x + d) / k := by
      by_contra hcon
      push_neg at hcon
      have hjle : (b * x + d) / k ≤ b / Bpart b k - 2 := by omega
      have hle : b * x + d ≤ k * (b / Bpart b k - 2) + r := by
        have h1 : k * ((b * x + d) / k) ≤ k * (b / Bpart b k - 2) :=
          Nat.mul_le_mul_left k hjle
        omega
      have hge : (b / Bpart b k) * k - b * (L2nc b k - 1) ≤ b * x + d := by
        have h1 : sStar b k + 1 ≤ x := by omega
        have h2 : b * (sStar b k + 1) ≤ b * x := Nat.mul_le_mul_left b h1
        have hsS : sStar b k = k / Bpart b k - L2nc b k := rfl
        have e1 : b * (sStar b k + 1) = b * (k / Bpart b k) - b * (L2nc b k - 1) := by
          rw [hsS]
          have hL2pos : 1 ≤ L2nc b k := (L2_bounds b k hb hk1 hk2 hk3).1
          have e3 : b * (k / Bpart b k - L2nc b k) = b * (k / Bpart b k) - b * L2nc b k := by
            rw [Nat.mul_sub]
          have e4 : b * L2nc b k = b * (L2nc b k - 1) + b := by
            have hq2 : L2nc b k - 1 + 1 = L2nc b k := by omega
            calc b * L2nc b k = b * (L2nc b k - 1 + 1) := congrArg (fun u => b * u) hq2.symm
              _ = b * (L2nc b k - 1) + b := by ring
          have e5 : b ≤ b * (k / Bpart b k) := Nat.le_mul_of_pos_right b hK0pos
          have e6 : k / Bpart b k - L2nc b k + 1 = 1 + (k / Bpart b k - L2nc b k) := by omega
          rw [e6]
          have e7 : b * (1 + (k / Bpart b k - L2nc b k)) = b + b * (k / Bpart b k - L2nc b k) := by ring
          have hL2le : L2nc b k ≤ k / Bpart b k := by
            have h1 := (L1_bounds b k hb hk1 hk2 hk3).2
            have h2 := (L2_bounds b k hb hk1 hk2 hk3).2
            omega
          have hmul : b * L2nc b k ≤ b * (k / Bpart b k) := Nat.mul_le_mul_left b hL2le
          omega
        have hbk : b * (k / Bpart b k) = (b / Bpart b k) * k := by
          calc b * (k / Bpart b k) = (Bpart b k * (b / Bpart b k)) * (k / Bpart b k) := by rw [hb_eq]
            _ = (b / Bpart b k) * (Bpart b k * (k / Bpart b k)) := by ring
            _ = (b / Bpart b k) * k := by rw [hk_eq]
        omega
      have hlt : k * (b / Bpart b k - 2) + r < (b / Bpart b k) * k - b * (L2nc b k - 1) := by
        have e2 : (b / Bpart b k) * k = k * (b / Bpart b k - 2) + 2 * k := by
          have hQ1 : 2 ≤ b / Bpart b k := by
            have hBlt : Bpart b k < b := B_lt_b b k hb hk1 hk3
            have hQ1pos : 1 ≤ b / Bpart b k :=
              Nat.div_pos (Nat.le_of_dvd (by omega) hk3)
                (by unfold Bpart; exact Nat.gcd_pos_of_pos_left _ hkpos)
            by_contra hcon
            push_neg at hcon
            have h2 : b / Bpart b k = 1 := by omega
            rw [h2, mul_one] at hb_eq
            omega
          have hq : b / Bpart b k - 2 + 2 = b / Bpart b k := by omega
          calc (b / Bpart b k) * k = k * (b / Bpart b k) := Nat.mul_comm _ _
            _ = k * (b / Bpart b k - 2 + 2) := congrArg (fun u => k * u) hq.symm
            _ = k * (b / Bpart b k - 2) + 2 * k := by ring
        have hKle : k / Bpart b k ≤ k := by
          calc k / Bpart b k = 1 * (k / Bpart b k) := (Nat.one_mul _).symm
            _ ≤ Bpart b k * (k / Bpart b k) := Nat.mul_le_mul_right _ (by omega)
            _ = k := hk_eq
        have hble : b * (L2nc b k - 1) ≤ k / Bpart b k := by
          have hL2eq : L2nc b k - 1 = (L1nc b k - 1) / b := L2_pred_eq b k hb hk1 hk2 hk3
          have h2 : b * ((L1nc b k - 1) / b) ≤ L1nc b k - 1 := by
            have h := Nat.mul_div_le (L1nc b k - 1) b
            have e : b * ((L1nc b k - 1) / b) = ((L1nc b k - 1) / b) * b := Nat.mul_comm _ _
            omega
          have hL1le : L1nc b k ≤ k / Bpart b k := (L1_bounds b k hb hk1 hk2 hk3).2
          have e2 : b * (L2nc b k - 1) = b * ((L1nc b k - 1) / b) := congrArg (fun u => b * u) hL2eq
          omega
        omega
      omega
    have hj : (b * x + d) / k = b / Bpart b k - 1 := by omega
    rw [hj] at hdm
    have hcomm : k * (b / Bpart b k - 1) = (b / Bpart b k - 1) * k := Nat.mul_comm _ _
    omega
  have heq1 := hjeq s d1 hs hd1 hdS hhit1
  have heq2 := hjeq t d2 ht hd2 hdS' hhit2
  have heq : b * s + d1 = b * t + d2 := by omega
  have hq : (b * s + d1) / b = (b * t + d2) / b := congrArg (fun u => u / b) heq
  have hq1 : (b * s + d1) / b = s := by
    rw [Nat.add_comm (b * s) d1, Nat.mul_comm b s, Nat.add_mul_div_right _ _ (by omega : 0 < b),
      Nat.div_eq_of_lt hd1, zero_add]
  have hq2 : (b * t + d2) / b = t := by
    rw [Nat.add_comm (b * t) d2, Nat.mul_comm b t, Nat.add_mul_div_right _ _ (by omega : 0 < b),
      Nat.div_eq_of_lt hd2, zero_add]
  omega

lemma cs_nxt (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) :
    (Finset.range (k / Bpart b k)).sum
        (fun s => if sStar b k < s ∧ succHits b k r s = true then 2 else 0) =
      if Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
          (if sT b k + 1 < k / Bpart b k then
            sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
           else k / Bpart b k) ≤ r % (k / Bpart b k) ∧
          (if sT b k + 1 < k / Bpart b k then
            sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
           else k / Bpart b k) < k / Bpart b k then 2 else 0 := by
  have hK0pos := K0pos_of b k hb hk1 hk2 hk3
  have hcp : (∃ sp, inCr b k r sp) ↔
      (Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
        (if TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) < k / Bpart b k then
          (TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k)) +
            (k / Bpart b k - (TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k))) % b
         else k / Bpart b k) ≤ r % (k / Bpart b k)) :=
    crossed_predecessor b k r hb hk1 hk2 hk3 hr
  have hsx : TD.thresh b k + 1 - (Bpart b k - 1) * (k / Bpart b k) = sT b k + 1 := by
    have h1 := t_decomp b k hb hk1 hk2 hk3
    omega
  by_cases hCr : Bpart b k - 1 ≤ r / (k / Bpart b k) ∧
      (if sT b k + 1 < k / Bpart b k then
        sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
       else k / Bpart b k) ≤ r % (k / Bpart b k) ∧
      (if sT b k + 1 < k / Bpart b k then
        sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
       else k / Bpart b k) < k / Bpart b k
  · rw [if_pos hCr]
    obtain ⟨sp, hsp⟩ := hcp.2 (by
      refine ⟨hCr.1, ?_⟩
      rw [hsx]
      exact hCr.2.1)
    have hspS : sStar b k < sp := hsp.1
    have hspK : sp < k / Bpart b k := hsp.2.1
    obtain ⟨d, hd, hhit⟩ := hsp.2.2
    have hsh : succHits b k r sp = true := ((inCr_iff b k r sp hspK).2 hsp).2
    rw [Finset.sum_eq_single_of_mem sp (Finset.mem_range.2 hspK)]
    · rw [if_pos ⟨hspS, hsh⟩]
    · intro t ht htsp
      rw [if_neg]
      intro hh
      simp only [Finset.mem_range] at ht
      exact htsp (cs_unq b k r t sp hb hk1 hk2 hk3 hr ht hh.1 hh.2 hspK hspS hsh)
  · rw [if_neg hCr]
    apply Finset.sum_eq_zero
    intro s hs
    rw [if_neg]
    intro hh
    simp only [Finset.mem_range] at hs
    have hex : ∃ sp, inCr b k r sp := ⟨s, (inCr_iff b k r s hs).1 hh⟩
    have h4 := hcp.1 hex
    rw [hsx] at h4
    refine hCr ⟨h4.1, h4.2, ?_⟩
    have hmodlt : r % (k / Bpart b k) < k / Bpart b k := Nat.mod_lt _ hK0pos
    have h4s4 : (if sT b k + 1 < k / Bpart b k then
          sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
         else k / Bpart b k) ≤ r % (k / Bpart b k) := h4.2
    by_cases hlt : sT b k + 1 < k / Bpart b k
    · rw [if_pos hlt] at h4s4 ⊢
      omega
    · rw [if_neg hlt] at h4s4 ⊢
      omega

lemma total_eNCTD (b M R k r : ℕ) (hb : 3 ≤ b) (hM : 2 ≤ M) (hR : R < M)
    (hk1 : ¬ b ∣ k) (hk2 : 1 < Nat.gcd k b) (hk3 : Bpart b k ∣ b) (hr : r < k) :
    (Finset.range (k / Bpart b k)).sum (fun s => (predKeys b M R k r s).card) =
      M * (k / Bpart b k + 2) + eNCTD b k r := by
  have hK0pos := K0pos_of b k hb hk1 hk2 hk3
  obtain ⟨hsTlt, hsSlt⟩ := cs_sum_ind b M R k hb hM hR hk1 hk2 hk3
  rw [Finset.sum_congr rfl (fun s hs => by
    simp only [Finset.mem_range] at hs
    exact card_predKeys b M R k r s hb hM hR hk1 hk2 hk3 hr hs)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hbase : (Finset.range (k / Bpart b k)).sum (fun s => M) = M * (k / Bpart b k) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hsT : (Finset.range (k / Bpart b k)).sum (fun s => if s = sT b k then M else 0) = M := by
    rw [Finset.sum_eq_single_of_mem (sT b k) (Finset.mem_range.2 hsTlt)]
    · simp
    · intro t _ ht; exact if_neg ht
  have hsS : (Finset.range (k / Bpart b k)).sum (fun s => if s = sStar b k then M else 0) = M := by
    rw [Finset.sum_eq_single_of_mem (sStar b k) (Finset.mem_range.2 hsSlt)]
    · simp
    · intro t _ ht; exact if_neg ht
  have hsr : r % (k / Bpart b k) ∈ Finset.range (k / Bpart b k) :=
    Finset.mem_range.2 (Nat.mod_lt _ hK0pos)
  have hacc : (Finset.range (k / Bpart b k)).sum
        (fun s => if s = r % (k / Bpart b k) then
          (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
           else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧ s = sStar b k then 0
           else if TD.thresh b k < r then 2 else 1)
          else 0) =
      (if r = TD.thresh b k ∧ L1nc b k = 1 then 0
       else if Bpart b k = 2 ∧ r / (k / Bpart b k) = 0 ∧
            r % (k / Bpart b k) = sStar b k then 0
       else if TD.thresh b k < r then 2 else 1) := by
    rw [Finset.sum_eq_single_of_mem (r % (k / Bpart b k)) hsr]
    · rw [if_pos rfl]
    · intro t _ ht; exact if_neg ht
  have hnxt := cs_nxt b M R k r hb hM hR hk1 hk2 hk3 hr
  rw [hbase, hsT, hsS, hacc, hnxt, eNCTD_eq b k r hb hk1 hk2 hk3 hr]
  have hM2 : M * (k / Bpart b k + 2) = M * (k / Bpart b k) + 2 * M := by ring
  rw [hM2]
  have ht := t_decomp b k hb hk1 hk2 hk3
  have hsTeq : sT b k = k / Bpart b k - L1nc b k := rfl
  have hs4ge : sT b k + 1 ≤ (if sT b k + 1 < k / Bpart b k then
        sT b k + 1 + (k / Bpart b k - (sT b k + 1)) % b
       else k / Bpart b k) := by
    by_cases hlt : sT b k + 1 < k / Bpart b k
    · rw [if_pos hlt]; omega
    · rw [if_neg hlt]; omega
  have hdm : r = (r / (k / Bpart b k)) * (k / Bpart b k) + r % (k / Bpart b k) := by
    have h1 := Nat.div_add_mod r (k / Bpart b k)
    rw [Nat.mul_comm] at h1
    exact h1.symm
  rcases lt_trichotomy (r / (k / Bpart b k)) (Bpart b k - 1) with hαlt | hαeq | hαgt
  · split_ifs <;> omega
  · have hmul : (r / (k / Bpart b k)) * (k / Bpart b k) = (Bpart b k - 1) * (k / Bpart b k) := by
      rw [hαeq]
    split_ifs <;> omega
  · have hmul : (Bpart b k - 1) * (k / Bpart b k) < (r / (k / Bpart b k)) * (k / Bpart b k) :=
      Nat.mul_lt_mul_of_pos_right hαgt hK0pos
    split_ifs <;> omega


end NCTD
