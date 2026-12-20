import Proofs.ConjAW_RoutesBase

namespace ConjAW

variable {A : ℕ} {x : Bits}

theorem masksW_eq_of_S_run (hA : 2 ≤ A) (hx : isS A x) {ms : List ℕ}
    (hr : runW (shiftSpecsW A false) (onesW A) ms (onesW A))
    (hd : decListW A (shiftSpecsW A false) ms = x) : masksW A x = ms := by
  have hn := not_letterB_of_isS hA hx
  obtain ⟨m, hm, he, hc⟩ := masksW_head hA (Or.inl hx) (by
    rw [decide_eq_false hn]
    exact ⟨ms, ((enumW_spec _ _).2 _ _).mpr hr, Or.inr hd⟩)
  rw [decide_eq_false hn] at he hc
  rw [hm]
  exact (G_classify_S hA hr).2 m (((enumW_spec _ _).2 _ _).mp he)
    ((hc.resolve_left hn).trans hd.symm)

theorem masksW_eq_of_B_run (hA : 2 ≤ A) {ms : List ℕ}
    (hr : runW (shiftSpecsW A true) (onesW A) ms (onesW A)) :
    masksW A (letterB A) = ms := by
  have h := masksW_run_aux hA (letterB A) (Or.inr rfl)
  rw [decide_eq_true rfl] at h
  exact G_unique_B hA hr h

theorem masksW_sigma_S (hA : 2 ≤ A) (hx : isS A x) (k : ℕ) (hk : k ≤ 2 * A - 1) :
    boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) (masksW A x) k) =
      sigma (A := A) k ((x.take k).count true) := by
  obtain ⟨ms, hr, hd⟩ := G_exists_S hA hx
  rw [masksW_eq_of_S_run hA hx hr hd]
  obtain ⟨S, _, _, hs, hc⟩ := (decList_dict_of hA (FwdRHyp_of_box A hA)
    (BwdCHyp_of_box A hA) (KHyp_of_box A hA) (StepHyp_of_box A hA) hr).2 k hk
  have e : (List.range k).map (fun j => decodeBitW A j (shiftSpecsW A false) ms) =
      x.take k := by
    rw [← hd]
    unfold decListW
    rw [← List.map_take]
    congr 1
    rw [List.take_range]; congr 1; omega
  rw [hs, hc, e]

theorem masksW_realised_S (hA : 2 ≤ A) (hx : isS A x) (k : ℕ) (hk : k < 2 * A - 1) :
    realisedMask (t := tK A k) (sigma (A := A) k ((x.take k).count true))
      (sigma (A := A) (k + 1) ((x.take (k + 1)).count true))
      (fun i => ((masksW A x)[k]?.getD 0).testBit (2 * i.val)) := by
  have hr := masksW_run_aux hA x (Or.inl hx)
  rw [decide_eq_false (not_letterB_of_isS hA hx)] at hr
  have hl := runW_lengthW _ _ _ _ hr
  rw [shiftSpecsW_false_length hA] at hl
  have hm : (masksW A x)[k]? = some ((masksW A x)[k]?.getD 0) := by
    rw [List.getElem?_eq_getElem (show k < (masksW A x).length by omega)]
    simp
  obtain ⟨hrow, hn⟩ := runW_stateSeq_get hr (shiftSpecsW_false_get hA k hk) hm
  rw [← masksW_sigma_S hA hx k (by omega), ← masksW_sigma_S hA hx (k + 1) hk, hn]
  exact rowW_realised_spec hrow

open Finset

set_option Elab.async false

set_option maxHeartbeats 800000

/-! Step transition lemmas (`StepHyp` and `StepExHyp`) for general `A >= 2`.
    All six regimes share the same closed-form `loEncW`, active-window shift,
    and explicit upper-edge mask `ruleUBit`. -/

theorem loEncW_eq {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
    loEncW A k = if vK A k = 0 then hiK A k - 1 else loK A k := by
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show k ≤ 2 * A - 1 by omega)
  have hn : 1 ≤ nK A k := by unfold nK; omega
  have hhi : hiK A k = loK A k + nK A k := rfl
  by_cases h1 : k < A - 1
  · have hkA : k < A := by omega
    have hnk : nK A k = k + 1 := nK_lt (by omega) hkA
    have hLk : Lvec A k = if k % 2 = A % 2 then A + 1 else A := Lvec_lt hkA
    have hj : (if k ≥ A - 1 then k - (A - 1) else A - 1 - k) = A - 1 - k := by
      rw [if_neg (by omega)]
    by_cases hp : (k + A) % 2 = 1
    · rw [if_neg (by rw [vK_eq_two hp]; decide)]
      unfold loEncW; dsimp only; rw [hj]
      split_ifs at hLk ⊢ <;> omega
    · rw [if_pos (vK_eq_zero hp)]
      unfold loEncW; dsimp only; rw [hj]
      split_ifs at hLk ⊢ <;> omega
  · by_cases h2k : k = A - 1
    · subst k
      have hp : (A - 1 + A) % 2 = 1 := by omega
      have hnk : nK A (A - 1) = A := by
        have := nK_lt (show 1 ≤ A by omega) (show A - 1 < A by omega); omega
      have hLk : Lvec A (A - 1) = A := by rw [Lvec_lt (by omega), if_neg (by omega)]
      rw [if_neg (by rw [vK_eq_two hp]; decide)]
      unfold loEncW; dsimp only
      split_ifs <;> omega
    · by_cases h3 : k = A
      · subst k
        have hp : (A + A) % 2 ≠ 1 := by omega
        have hnk : nK A A = A := nK_self (by omega)
        have hLk : Lvec A A = A := Lvec_self A
        rw [if_pos (vK_eq_zero hp)]
        unfold loEncW; dsimp only
        split_ifs <;> omega
      · have hgt : A < k := by omega
        have hnk : nK A k = 2 * A - k := nK_gt hgt
        have hLk : Lvec A k = if k % 2 ≠ A % 2 then A + 1 else A := Lvec_gt hgt
        have hj : (if k ≥ A - 1 then k - (A - 1) else A - 1 - k) = k - (A - 1) := by
          rw [if_pos (by omega)]
        by_cases hp : (k + A) % 2 = 1
        · rw [if_neg (by rw [vK_eq_two hp]; decide)]
          unfold loEncW; dsimp only; rw [hj]
          split_ifs at hLk ⊢ <;> omega
        · rw [if_pos (vK_eq_zero hp)]
          unfold loEncW; dsimp only; rw [hj]
          split_ifs at hLk ⊢ <;> omega

theorem step_geom {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
    (tK A k = 0 ∨ tK A k = 1) ∧
    (tK A k = 0 →
      (vK A k = 0 →
        Lvec A k = Lvec A (k + 1) + 1 ∧ 1 ≤ loK A k ∧
        loK A (k + 1) = loK A k - 1 ∧ hiK A (k + 1) = hiK A k ∧
        hiK A k ≤ Lvec A (k + 1)) ∧
      (vK A k = 2 →
        (Lvec A (k + 1) = Lvec A k ∨ Lvec A k = Lvec A (k + 1) + 1) ∧
        loK A (k + 1) = loK A k ∧
        hiK A (k + 1) = (if Lvec A (k + 1) = Lvec A k then hiK A k else hiK A k - 1) ∧
        hiK A k ≤ Lvec A (k + 1) ∧
        (Lvec A (k + 1) = Lvec A k → loK A k = 0 ∧ hiK A k = Lvec A k) ∧
        (Lvec A (k + 1) ≠ Lvec A k → 1 ≤ loK A k ∧ 1 ≤ hiK A k))) ∧
    (tK A k = 1 →
      Lvec A (k + 1) = Lvec A k + 1 ∧
      (vK A k = 0 → loK A (k + 1) = loK A k + 1 ∧ hiK A (k + 1) = hiK A k) ∧
      (vK A k = 2 → loK A (k + 1) = loK A k ∧ hiK A (k + 1) = hiK A k + 1 ∧
        1 ≤ loK A k ∧ hiK A k < Lvec A k)) ∧
    loK A (k + 1) + min (k + 1) (A - 1) = loK A k + tK A k + min k (A - 1) ∧
    hiK A k ≤ Lvec A k ∧ hiK A (k + 1) ≤ Lvec A (k + 1) ∧ 1 ≤ nK A k ∧ 1 ≤ nK A (k + 1) := by
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show k ≤ 2 * A - 1 by omega)
  have h2' := two_loK_add_nK (show 1 ≤ A by omega) (show k + 1 ≤ 2 * A - 1 by omega)
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hhi' : hiK A (k + 1) = loK A (k + 1) + nK A (k + 1) := rfl
  have hn : 1 ≤ nK A k := by unfold nK; omega
  have hn' : 1 ≤ nK A (k + 1) := by unfold nK; omega
  by_cases h1 : k < A - 1
  · have hkA : k < A := by omega
    have hk1A : k + 1 < A := by omega
    have hnk : nK A k = k + 1 := nK_lt (by omega) hkA
    have hnk' : nK A (k + 1) = k + 2 := nK_lt (by omega) hk1A
    by_cases hp : (k + A) % 2 = 1
    · have hLk : Lvec A k = A := by rw [Lvec_lt hkA, if_neg (by omega)]
      have hLk' : Lvec A (k + 1) = A + 1 := by rw [Lvec_lt hk1A, if_pos (by omega)]
      have htk : tK A k = 1 := by unfold tK; rw [hLk, hLk', if_pos rfl]
      have hvk : vK A k = 2 := vK_eq_two hp
      simp only [htk, hvk]
      exact ⟨Or.inr trivial, by simp, fun _ => ⟨by omega, by simp, fun _ => by omega⟩, by omega⟩
    · have hLk : Lvec A k = A + 1 := by rw [Lvec_lt hkA, if_pos (by omega)]
      have hLk' : Lvec A (k + 1) = A := by rw [Lvec_lt hk1A, if_neg (by omega)]
      have htk : tK A k = 0 := by unfold tK; rw [hLk, hLk', if_neg (by omega)]
      have hvk : vK A k = 0 := vK_eq_zero hp
      simp only [htk, hvk]
      exact ⟨Or.inl trivial, fun _ => ⟨fun _ => by omega, by simp⟩, by simp, by omega⟩
  · by_cases h2k : k = A - 1
    · subst k
      have hp : (A - 1 + A) % 2 = 1 := by omega
      have hLk : Lvec A (A - 1) = A := by rw [Lvec_lt (by omega), if_neg (by omega)]
      have hLk' : Lvec A (A - 1 + 1) = A := by rw [show A - 1 + 1 = A by omega, Lvec_self]
      have htk : tK A (A - 1) = 0 := by unfold tK; rw [hLk, hLk', if_neg (by omega)]
      have hvk : vK A (A - 1) = 2 := vK_eq_two hp
      have hnk : nK A (A - 1) = A := by
        have := nK_lt (show 1 ≤ A by omega) (show A - 1 < A by omega); omega
      have hnk' : nK A (A - 1 + 1) = A := by rw [show A - 1 + 1 = A by omega, nK_self (by omega)]
      simp only [htk, hvk]
      refine ⟨Or.inl trivial, fun _ => ⟨by simp, fun _ => ?_⟩, by simp, by omega⟩
      rw [hLk, hLk']; simp; omega
    · by_cases h3 : k = A
      · subst k
        have hp : (A + A) % 2 ≠ 1 := by omega
        have hLk : Lvec A A = A := Lvec_self A
        have hLk' : Lvec A (A + 1) = A + 1 := by rw [Lvec_gt (by omega), if_pos (by omega)]
        have htk : tK A A = 1 := by unfold tK; rw [hLk, hLk', if_pos rfl]
        have hvk : vK A A = 0 := vK_eq_zero hp
        have hnk : nK A A = A := nK_self (by omega)
        have hnk' : nK A (A + 1) = A - 1 := by rw [nK_gt (by omega)]; omega
        simp only [htk, hvk]
        exact ⟨Or.inr trivial, by simp, fun _ => ⟨by omega, fun _ => by omega, by simp⟩, by omega⟩
      · have hgt : A < k := by omega
        have hnk : nK A k = 2 * A - k := nK_gt hgt
        have hnk' : nK A (k + 1) = 2 * A - (k + 1) := nK_gt (by omega)
        by_cases hp : (k + A) % 2 = 1
        · have hLk : Lvec A k = A + 1 := by rw [Lvec_gt hgt, if_pos (by omega)]
          have hLk' : Lvec A (k + 1) = A := by rw [Lvec_gt (by omega), if_neg (by omega)]
          have htk : tK A k = 0 := by unfold tK; rw [hLk, hLk', if_neg (by omega)]
          have hvk : vK A k = 2 := vK_eq_two hp
          simp only [htk, hvk]
          refine ⟨Or.inl trivial, fun _ => ⟨by simp, fun _ => ?_⟩, by simp, by omega⟩
          rw [hLk, hLk']; simp; omega
        · have hLk : Lvec A k = A := by rw [Lvec_gt hgt, if_neg (by omega)]
          have hLk' : Lvec A (k + 1) = A + 1 := by rw [Lvec_gt (by omega), if_pos (by omega)]
          have htk : tK A k = 1 := by unfold tK; rw [hLk, hLk', if_pos rfl]
          have hvk : vK A k = 0 := vK_eq_zero hp
          simp only [htk, hvk]
          exact ⟨Or.inr trivial, by simp, fun _ => ⟨by omega, fun _ => by omega, by simp⟩, by omega⟩

/-- Explicit upper-edge choice realizing `sigma (k + 1) (S + b.toNat)` from `sigma k S`. -/
def ruleUBit (A k S : ℕ) (b : Bool) (i : ℕ) : Bool :=
  if i < loK A k then decide (tK A k = 0)
  else if i < hiK A k then
    if i = loK A k + (min k (A - 1) - S) then
      if vK A k = 0 then b else !b
    else decide (vK A k = 0)
  else decide (tK A k = 1)

theorem vK_succ {A k : ℕ} : vK A (k + 1) = 2 - vK A k := by
  unfold vK
  by_cases h : (k + A) % 2 = 1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

theorem ruleUBit_val_v0 {A k S : ℕ} {b : Bool} (hv : vK A k = 0) (i : ℕ) :
    bit (ruleUBit A k S b i) =
      if i < loK A k then (if tK A k = 0 then 1 else 0)
      else if i < hiK A k then
        (if i = loK A k + (min k (A - 1) - S) then b.toNat else 1)
      else (if tK A k = 1 then 1 else 0) := by
  unfold ruleUBit
  rw [hv]
  by_cases h1 : i < loK A k
  · simp only [h1, ite_true, bit]
    by_cases ht : tK A k = 0 <;> simp [ht]
  · by_cases h2 : i < hiK A k
    · simp only [h1, h2, ite_false, ite_true, bit]
      by_cases h3 : i = loK A k + (min k (A - 1) - S)
      · simp only [h3, ite_true]; cases b <;> rfl
      · simp only [h3, ite_false, decide_true, ite_true]
    · simp only [h1, h2, ite_false, bit]
      by_cases ht : tK A k = 1 <;> simp [ht]

theorem ruleUBit_val_v2 {A k S : ℕ} {b : Bool} (hv : vK A k = 2) (i : ℕ) :
    bit (ruleUBit A k S b i) =
      if i < loK A k then (if tK A k = 0 then 1 else 0)
      else if i < hiK A k then
        (if i = loK A k + (min k (A - 1) - S) then 1 - b.toNat else 0)
      else (if tK A k = 1 then 1 else 0) := by
  unfold ruleUBit
  rw [hv]
  by_cases h1 : i < loK A k
  · simp only [h1, ite_true, bit]
    by_cases ht : tK A k = 0 <;> simp [ht]
  · by_cases h2 : i < hiK A k
    · simp only [h1, h2, ite_false, ite_true, bit]
      by_cases h3 : i = loK A k + (min k (A - 1) - S)
      · simp only [h3, ite_true]; cases b <;> rfl
      · simp only [h3, ite_false]; decide
    · simp only [h1, h2, ite_false, bit]
      by_cases ht : tK A k = 1 <;> simp [ht]

theorem loBit_val_v0 {A k S : ℕ} {b : Bool} (hv : vK A k = 0) (i : Fin (Lvec A k)) :
    (2 - sigma (A := A) k S i) - bit (ruleUBit A k S b i.val) =
      if i.val < loK A k then (if tK A k = 0 then 0 else 1)
      else if i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then 1 - b.toNat else 1)
      else (if tK A k = 1 then 0 else 1) := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rw [sigma_apply, hv, ruleUBit_val_v0 hv]
  rcases htcases with ht | ht <;>
    by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
    by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
    cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
      Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

theorem loBit_val_v2 {A k S : ℕ} {b : Bool} (hv : vK A k = 2) (i : Fin (Lvec A k)) :
    (2 - sigma (A := A) k S i) - bit (ruleUBit A k S b i.val) =
      if i.val < loK A k then (if tK A k = 0 then 0 else 1)
      else if i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then b.toNat else 0)
      else (if tK A k = 1 then 0 else 1) := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rw [sigma_apply, hv, ruleUBit_val_v2 hv]
  rcases htcases with ht | ht <;>
    by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
    by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
    cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
      Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

theorem ruleUBit_le_need {A k S : ℕ} {b : Bool} (i : Fin (Lvec A k)) :
    bit (ruleUBit A k S b i.val) ≤ 2 - sigma (A := A) k S i := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rcases vK_cases A k with hv | hv
  · rw [sigma_apply, hv, ruleUBit_val_v0 hv]
    rcases htcases with ht | ht <;>
      by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
      by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
      cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
        Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega
  · rw [sigma_apply, hv, ruleUBit_val_v2 hv]
    rcases htcases with ht | ht <;>
      by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
      by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
      cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
        Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

theorem targetOf_t0_at {w v : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) {j : ℕ} (hj : j < v) :
    targetOf 0 s u ⟨j, hj⟩ =
      (if hj0 : j < w then bit (u ⟨j, hj0⟩) else 0) +
      (if hj1 : j + 1 < w then (2 - s ⟨j + 1, hj1⟩) - bit (u ⟨j + 1, hj1⟩) else 0) := by
  unfold targetOf
  trans (∑ i : Fin w,
    ((if i.val = j then bit (u i) else 0) +
     (if i.val = j + 1 then (2 - s i) - bit (u i) else 0)))
  · apply Finset.sum_congr rfl
    intro i _
    rw [rowC_decomp]
    have h1 : (j = i.val + 0) ↔ i.val = j := by omega
    have h2 : (1 ≤ i.val + 0 ∧ j = i.val + 0 - 1) ↔ i.val = j + 1 := by omega
    simp only [h1, h2]
  · rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h0 : j < w
      · rw [dif_pos h0, Finset.sum_eq_single ⟨j, h0⟩]
        · simp
        · intro i _ hne; rw [if_neg (fun he => hne (Fin.ext he))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg h0]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by have := i.isLt; omega)]
    · by_cases h1 : j + 1 < w
      · rw [dif_pos h1, Finset.sum_eq_single ⟨j + 1, h1⟩]
        · simp
        · intro i _ hne; rw [if_neg (fun he => hne (Fin.ext he))]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg h1]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by have := i.isLt; omega)]

theorem targetOf_t1_at {w v : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) {j : ℕ} (hj : j < v) :
    targetOf 1 s u ⟨j, hj⟩ =
      (if h0 : 1 ≤ j ∧ j - 1 < w then bit (u ⟨j - 1, h0.2⟩) else 0) +
      (if h1 : j < w then (2 - s ⟨j, h1⟩) - bit (u ⟨j, h1⟩) else 0) := by
  unfold targetOf
  trans (∑ i : Fin w,
    ((if j = i.val + 1 then bit (u i) else 0) +
     (if i.val = j then (2 - s i) - bit (u i) else 0)))
  · apply Finset.sum_congr rfl
    intro i _
    rw [rowC_decomp s u 1 i j]
    have hiff : (1 ≤ i.val + 1 ∧ j = i.val + 1 - 1) ↔ i.val = j := by omega
    simp only [hiff]
  · rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h0 : 1 ≤ j ∧ j - 1 < w
      · rw [dif_pos h0, Finset.sum_eq_single ⟨j - 1, h0.2⟩]
        · rw [if_pos (by simp; omega)]
        · intro i _ hne
          rw [if_neg (by intro he; exact hne (Fin.ext (show i.val = j - 1 by omega)))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg h0]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (by have := i.isLt; omega)]
    · by_cases h1 : j < w
      · rw [dif_pos h1, Finset.sum_eq_single ⟨j, h1⟩]
        · rw [if_pos rfl]
        · intro i _ hne
          rw [if_neg (fun he => hne (Fin.ext he))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg h1]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (by have := i.isLt; omega)]

theorem ruleUBit_targetOf_t1 {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S + b.toNat ≤ min (k + 1) (A - 1))
    (hS'lt : min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1))
    (ht : tK A k = 1) (j : Fin (Lvec A (k + 1))) :
    targetOf 1 (sigma (A := A) k S) (fun i => ruleUBit A k S b i.val) j =
      sigma (A := A) (k + 1) (S + b.toNat) j := by
  obtain ⟨_, _, ht1g, hap, hhiL, hhi'L, hn, hn'⟩ := step_geom hA hk
  have hhi_def : hiK A k = loK A k + nK A k := rfl
  have hhi'_def : hiK A (k + 1) = loK A (k + 1) + nK A (k + 1) := rfl
  have ha_ge : loK A k ≤ loK A k + (min k (A - 1) - S) := by omega
  have ha_lt : loK A k + (min k (A - 1) - S) < hiK A k := by omega
  have ha'_ge : loK A (k + 1) ≤ loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) := by omega
  have ha'_lt : loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) < hiK A (k + 1) := by omega
  have ha_eq : loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) + b.toNat =
      loK A k + (min k (A - 1) - S) + tK A k := by omega
  have hvk' : vK A (k + 1) = 2 - vK A k := vK_succ
  have hjLt := j.isLt
  obtain ⟨hL, h0g, h2g⟩ := ht1g ht
  have htg := targetOf_t1_at (sigma (A := A) k S) (fun i => ruleUBit A k S b i.val) hjLt
  have hje : (⟨j.val, hjLt⟩ : Fin (Lvec A (k + 1))) = j := Fin.eta _ _
  rw [hje] at htg; rw [htg]; clear htg hje
  rcases vK_cases A k with hv | hv
  · obtain ⟨hlo', hhi'⟩ := h0g hv
    have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
    rw [sigma_apply, hv']
    have hL1 : Lvec A (k + 1) = Lvec A k + 1 := hL
    by_cases h0 : 1 ≤ j.val ∧ j.val - 1 < Lvec A k <;>
      by_cases h1 : j.val < Lvec A k
    · rw [dif_pos h0, dif_pos h1, ruleUBit_val_v0 hv, loBit_val_v0 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_pos h0, dif_neg h1, ruleUBit_val_v0 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_neg h0, dif_pos h1, loBit_val_v0 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · omega
  · obtain ⟨hlo', hhi', hlo1, hhiLt⟩ := h2g hv
    have hv' : vK A (k + 1) = 0 := by rw [hvk', hv]
    rw [sigma_apply, hv']
    have hL1 : Lvec A (k + 1) = Lvec A k + 1 := hL
    by_cases h0 : 1 ≤ j.val ∧ j.val - 1 < Lvec A k <;>
      by_cases h1 : j.val < Lvec A k
    · rw [dif_pos h0, dif_pos h1, ruleUBit_val_v2 hv, loBit_val_v2 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_pos h0, dif_neg h1, ruleUBit_val_v2 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_neg h0, dif_pos h1, loBit_val_v2 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · omega

theorem ruleUBit_realised {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S + b.toNat ≤ min (k + 1) (A - 1))
    (hS'lt : min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1)) :
    realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) (S + b.toNat))
      (fun i => ruleUBit A k S b i.val) := by
  obtain ⟨htcases, ht0g, ht1g, hap, hhiL, hhi'L, hn, hn'⟩ := step_geom hA hk
  have hhi_def : hiK A k = loK A k + nK A k := rfl
  have hhi'_def : hiK A (k + 1) = loK A (k + 1) + nK A (k + 1) := rfl
  have ha_ge : loK A k ≤ loK A k + (min k (A - 1) - S) := by omega
  have ha_lt : loK A k + (min k (A - 1) - S) < hiK A k := by omega
  have ha'_ge : loK A (k + 1) ≤ loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) := by omega
  have ha'_lt : loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) < hiK A (k + 1) := by omega
  have ha_eq : loK A (k + 1) + (min (k + 1) (A - 1) - (S + b.toNat)) + b.toNat =
      loK A k + (min k (A - 1) - S) + tK A k := by omega
  have hvk' : vK A (k + 1) = 2 - vK A k := vK_succ
  refine ⟨fun i => sigma_le_two i, ?_, ?_, ?_, ?_, ?_⟩
  · -- capacity
    intro i
    have hiLt := i.isLt
    rcases htcases with ht | ht
    · rw [ht]
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, hlo1, -, -, hhiLe⟩ := (ht0g ht).1 hv
        rw [sigma_apply, hv]
        simp only [lowIn, upIn]
        split_ifs <;> omega
      · obtain ⟨hLc, -, -, hhiLe, _, _⟩ := (ht0g ht).2 hv
        rw [sigma_apply, hv]
        simp only [lowIn, upIn]
        split_ifs <;> omega
    · rw [ht]
      obtain ⟨hL, -⟩ := ht1g ht
      have h1 : lowIn (Lvec A (k + 1)) 1 i.val := by unfold lowIn; omega
      have h2 : upIn (Lvec A (k + 1)) 1 i.val := by unfold upIn; omega
      rw [if_pos h1, if_pos h2]
      have := sigma_le_two (A := A) (k := k) (S := S) i
      omega
  · -- row sum equation
    intro i
    have hiLt := i.isLt
    have hble := ruleUBit_le_need (A := A) (k := k) (S := S) (b := b) i
    have hlo_bit : ¬ lowIn (Lvec A (k + 1)) (tK A k) i.val →
        bit (ruleUBit A k S b i.val) = 2 - sigma (A := A) k S i := by
      intro hnl
      rcases htcases with ht | ht
      · -- ¬lowIn with t = 0 forces i.val = 0: otherwise lowIn holds, since
        -- hiK A k ≤ Lvec A (k + 1) gives i.val - 1 < Lvec A (k + 1).
        have hi0 : i.val = 0 := by
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · exact h0
          · exfalso
            apply hnl
            rw [ht]
            have hhiLe : hiK A k ≤ Lvec A (k + 1) := by
              rcases vK_cases A k with hv | hv
              · obtain ⟨_, _, _, _, h1⟩ := (ht0g ht).1 hv; exact h1
              · obtain ⟨_, _, _, h1, _, _⟩ := (ht0g ht).2 hv; exact h1
            have hiLt : i.val < Lvec A k := i.isLt
            have hLkp : Lvec A k ≤ Lvec A (k + 1) + 1 := by
              rcases vK_cases A k with hv | hv
              · obtain ⟨hL, -⟩ := (ht0g ht).1 hv; omega
              · obtain ⟨hLc, -⟩ := (ht0g ht).2 hv; omega
            have hlow1 : 1 ≤ i.val + 0 := by omega
            have hlow2 : i.val + 0 - 1 < Lvec A (k + 1) := by omega
            exact ⟨hlow1, hlow2⟩
        rcases vK_cases A k with hv | hv
        · obtain ⟨_, hlo1, -, -, -⟩ := (ht0g ht).1 hv
          rw [sigma_apply, hv, ruleUBit_val_v0 hv]
          cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true] at ha_eq) <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;>
            split_ifs <;> omega
        · obtain ⟨hLc, hlo', hhi', hhiLe, _, _⟩ := (ht0g ht).2 hv
          rw [sigma_apply, hv, ruleUBit_val_v2 hv]
          cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true] at ha_eq) <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;>
            split_ifs <;> omega
      · obtain ⟨hL, -⟩ := ht1g ht
        exfalso; exact hnl (by unfold lowIn; rw [ht]; omega)
    have hup_bit : ¬ upIn (Lvec A (k + 1)) (tK A k) i.val →
        bit (ruleUBit A k S b i.val) = 0 := by
      intro hnu
      rcases htcases with ht | ht
      · rcases vK_cases A k with hv | hv
        · obtain ⟨_, _, _, _, hhiLe⟩ := (ht0g ht).1 hv
          have hj : hiK A k ≤ i.val := by
            unfold upIn at hnu; rw [ht] at hnu; omega
          rw [ruleUBit_val_v0 hv]
          split_ifs <;> omega
        · obtain ⟨_, _, _, hhiLe, _, _⟩ := (ht0g ht).2 hv
          have hj : hiK A k ≤ i.val := by
            unfold upIn at hnu; rw [ht] at hnu; omega
          rw [ruleUBit_val_v2 hv]
          split_ifs <;> omega
      · obtain ⟨hL, -⟩ := ht1g ht
        exfalso; exact hnu (by unfold upIn; rw [ht]; omega)
    have hbb : bit (ruleUBit A k S b i.val) = bit ((fun i => ruleUBit A k S b i.val) i) := rfl
    have hbb_val : ((⟨i.val, i.isLt⟩ : Fin (Lvec A k)) : ℕ) = i.val := rfl
    have hbb_need : bit (ruleUBit A k S b ((⟨i.val, i.isLt⟩ : Fin (Lvec A k)) : ℕ)) =
        bit (ruleUBit A k S b i.val) := rfl
    by_cases hlow : lowIn (Lvec A (k + 1)) (tK A k) i.val <;>
      by_cases hup : upIn (Lvec A (k + 1)) (tK A k) i.val
    · rw [if_pos hlow, if_pos hup]; omega
    · rw [if_pos hlow, if_neg hup, hup_bit hup]; omega
    · have he := hlo_bit hlow
      rw [if_neg hlow, if_pos hup, he]; omega
    · exfalso
      rcases htcases with ht | ht
      · have hiLt : i.val < Lvec A k := i.isLt
        have hLkp : Lvec A k ≤ Lvec A (k + 1) + 1 := by
          rcases vK_cases A k with hv | hv
          · obtain ⟨hL, -⟩ := (ht0g ht).1 hv; omega
          · obtain ⟨hLc, -⟩ := (ht0g ht).2 hv; omega
        have hnl : ¬ (1 ≤ i.val + tK A k ∧ i.val + tK A k - 1 < Lvec A (k + 1)) := hlow
        have hnu : ¬ (i.val + tK A k < Lvec A (k + 1)) := hup
        rw [ht] at hnl hnu
        have h1 : ¬ (1 ≤ i.val + 0) ∨ ¬ (i.val + 0 - 1 < Lvec A (k + 1)) := by
          by_contra hc
          push_neg at hc
          exact hnl ⟨hc.1, hc.2⟩
        have hup0 : i.val + 0 < Lvec A (k + 1) := by omega
        omega
      · obtain ⟨hL, -⟩ := ht1g ht
        have hnl : ¬ (1 ≤ i.val + tK A k ∧ i.val + tK A k - 1 < Lvec A (k + 1)) := hlow
        have hnu : ¬ (i.val + tK A k < Lvec A (k + 1)) := hup
        rw [ht] at hnl hnu
        omega
  · -- s i = 0 forces u i = true
    intro i hsi _
    show ruleUBit A k S b i.val = true
    unfold ruleUBit
    rcases vK_cases A k with hv | hv
    · rw [sigma_apply, hv] at hsi
      by_cases h1 : i.val < loK A k
      · rw [if_pos h1] at hsi; omega
      · by_cases h2 : i.val < hiK A k
        · rw [if_neg h1, if_pos h2] at hsi
          by_cases h3 : i.val = loK A k + (min k (A - 1) - S)
          · rw [if_pos h3] at hsi; omega
          · rw [if_neg h1, if_pos h2, if_neg h3, hv]; rfl
        · rw [if_neg h1, if_neg h2] at hsi; omega
    · rw [sigma_apply, hv] at hsi; split_ifs at hsi <;> omega
  · -- s i = 2 forces u i = false
    intro i hsi
    show ruleUBit A k S b i.val = false
    unfold ruleUBit
    rcases vK_cases A k with hv | hv
    · rw [sigma_apply, hv] at hsi; split_ifs at hsi <;> omega
    · rw [sigma_apply, hv] at hsi
      by_cases h1 : i.val < loK A k
      · rw [if_pos h1] at hsi; omega
      · by_cases h2 : i.val < hiK A k
        · rw [if_neg h1, if_pos h2] at hsi
          by_cases h3 : i.val = loK A k + (min k (A - 1) - S)
          · rw [if_pos h3] at hsi; omega
          · rw [if_neg h1, if_pos h2, if_neg h3, hv]; rfl
        · rw [if_neg h1, if_neg h2] at hsi; omega
  · -- targetOf equality
    funext j
    have hjLt := j.isLt
    rcases htcases with ht | ht
    · rw [ht]
      have htg := targetOf_t0_at (sigma (A := A) k S) (fun i => ruleUBit A k S b i.val) hjLt
      have hje : (⟨j.val, hjLt⟩ : Fin (Lvec A (k + 1))) = j := Fin.eta _ _
      rw [hje] at htg; rw [htg]
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, hlo1, hlo', hhi', hhiLe⟩ := (ht0g ht).1 hv
        have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
        have hjLt' := hjLt
        rw [dif_pos (show j.val < Lvec A k by omega), dif_pos (show j.val + 1 < Lvec A k by omega),
          ruleUBit_val_v0 hv, loBit_val_v0 hv, sigma_apply, hv']
        simp only [ht, zero_ne_one, ite_true, ite_false, Fin.val_mk]
        cases hb : b <;> simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ⊢ <;>
          (try split_ifs) <;> omega
      · obtain ⟨hLc, hlo', hhi', hhiLe, heq_end, hne_end⟩ := (ht0g ht).2 hv
        have hv' : vK A (k + 1) = 0 := by rw [hvk', hv]
        rw [dif_pos (show j.val < Lvec A k by omega), ruleUBit_val_v2 hv, sigma_apply, hv']
        have hjLt' := hjLt
        by_cases hj1 : j.val + 1 < Lvec A k
        · rw [dif_pos hj1, loBit_val_v2 hv]
          simp only [ht, zero_ne_one, ite_true, ite_false, Fin.val_mk]
          clear htg
          rcases hLc with hLeq | hLdec
          · obtain ⟨hlo0, hhiL0⟩ := heq_end hLeq
            rw [if_pos hLeq] at hhi'
            rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
              simp only [Bool.toNat_true, Bool.toNat_false]
                at ha_eq ha'_lt ha'_ge hS'le hS'lt ⊢ <;>
              (try split_ifs) <;> omega
          · have hLne : Lvec A (k + 1) ≠ Lvec A k := by omega
            obtain ⟨hlo1, hhi1⟩ := hne_end hLne
            rw [if_neg hLne] at hhi'
            rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
              simp only [Bool.toNat_true, Bool.toNat_false]
                at ha_eq ha'_lt ha'_ge hS'le hS'lt ⊢ <;>
              (try split_ifs) <;> omega
        · rw [dif_neg hj1]
          (try rw [dif_pos (show j.val < Lvec A k by omega), ruleUBit_val_v2 hv])
          (try simp only [Fin.val_mk])
          have hLeq : Lvec A (k + 1) = Lvec A k := by omega
          obtain ⟨hlo0, hhiL0⟩ := heq_end hLeq
          rw [if_pos hLeq] at hhi'
          simp only [ht, zero_ne_one, ite_true, ite_false, Fin.val_mk]
          have hvj : ((⟨j.val, by omega⟩ : Fin (Lvec A k)) : ℕ) = j.val := rfl
          clear htg
          rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
            simp only [Bool.toNat_true, Bool.toNat_false]
              at ha_eq ha'_lt ha'_ge hS'le hS'lt ⊢ <;>
            (try rw [show (true : Bool).toNat = 1 from rfl]) <;>
            (try rw [show (false : Bool).toNat = 0 from rfl]) <;>
            (try split_ifs) <;> omega
    · rw [ht]
      exact ruleUBit_targetOf_t1 hA hk hSle hSlt hS'le hS'lt ht j

theorem realised_u_unique_step {A k : ℕ} {s : Fin (Lvec A k) → ℕ}
    {tau : Fin (Lvec A (k + 1)) → ℕ} {u u' : Fin (Lvec A k) → Bool}
    (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (h : realisedMask (t := tK A k) s tau u) (h' : realisedMask (t := tK A k) s tau u') :
    u = u' := by
  obtain ⟨htcases, ht0g, ht1g, -⟩ := step_geom hA hk
  have uniq_t0_succ : ∀ {w v : ℕ} (he : w = v + 1) {s0 : Fin w → ℕ} {t0 : Fin v → ℕ}
      {u1 u2 : Fin w → Bool},
      realisedMask (t := 0) s0 t0 u1 → realisedMask (t := 0) s0 t0 u2 → u1 = u2 := by
    intro w v he s0 t0 u1 u2 h1 h2; subst he; exact realisedMask_u_unique_t0 h1 h2
  have uniq_t0_eq : ∀ {w v : ℕ} (he : w = v) {s0 : Fin w → ℕ} {t0 : Fin v → ℕ}
      {u1 u2 : Fin w → Bool},
      realisedMask (t := 0) s0 t0 u1 → realisedMask (t := 0) s0 t0 u2 → u1 = u2 := by
    intro w v he s0 t0 u1 u2 h1 h2; subst he; exact realisedMask_u_unique_t0_eq h1 h2
  have uniq_t1_succ : ∀ {w v : ℕ} (he : v = w + 1) {s0 : Fin w → ℕ} {t0 : Fin v → ℕ}
      {u1 u2 : Fin w → Bool},
      realisedMask (t := 1) s0 t0 u1 → realisedMask (t := 1) s0 t0 u2 → u1 = u2 := by
    intro w v he s0 t0 u1 u2 h1 h2; subst he; exact realisedMask_u_unique_t1 h1 h2
  rcases htcases with ht | ht
  · rw [ht] at h h'
    rcases vK_cases A k with hv | hv
    · exact uniq_t0_succ ((ht0g ht).1 hv).1 h h'
    · rcases ((ht0g ht).2 hv).1 with heq | hsucc
      · exact uniq_t0_eq heq.symm h h'
      · exact uniq_t0_succ hsucc h h'
  · rw [ht] at h h'
    exact uniq_t1_succ (ht1g ht).1 h h'

/-- For a word `x` with length `2A-1` and `A-1` true bits, every
    prefix count stays in the legal `sigma` range. -/
theorem prefix_count_legal {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x)
    (k : ℕ) (hk : k ≤ 2 * A - 1) :
    (x.take k).count true ≤ min k (A - 1) ∧
      min k (A - 1) - (x.take k).count true < nK A k := by
  have hlen := isS_length hx
  have hcount := isS_count hx
  have hle1 : (x.take k).count true ≤ k := by
    have e := List.count_le_length (a := true) (l := x.take k)
    rw [List.length_take, hlen] at e
    omega
  have hle2 : (x.take k).count true ≤ A - 1 := by
    have e1 : x.take k ++ x.drop k = x := List.take_append_drop k x
    have e2 : x.count true = (x.take k).count true + (x.drop k).count true := by
      conv_lhs => rw [← e1]
      rw [List.count_append]
    have e3 := List.count_le_length (a := true) (l := x.drop k)
    omega
  refine ⟨by omega, ?_⟩
  unfold nK
  by_cases hkA : k < A
  · have e3 : min (k + 1) (min A (2 * A - k)) = k + 1 := by omega
    rw [e3]
    omega
  · have e3 : min (k + 1) (min A (2 * A - k)) = 2 * A - k := by omega
    rw [e3]
    have hmin : min k (A - 1) = A - 1 := by omega
    rw [hmin]
    have e1 : x.take k ++ x.drop k = x := List.take_append_drop k x
    have e2 : x.count true = (x.take k).count true + (x.drop k).count true := by
      conv_lhs => rw [← e1]
      rw [List.count_append]
    have e3 : (x.drop k).count true ≤ (x.drop k).length := List.count_le_length
    rw [List.length_drop, hlen] at e3
    have e4 : A - 1 - (x.take k).count true = (x.drop k).count true := by
      have hcc := hcount
      omega
    have e5 : (x.drop k).count true ≤ 2 * A - 1 - k := e3
    omega

/-- Concatenating two runs along a shared midpoint state gives a run. -/
theorem runW_append {ps₁ ps₂ : List specAW} {z ms₁ ms₂ y₁ y : List ℕ}
    (h₁ : runW ps₁ z ms₁ y₁) (h₂ : runW ps₂ y₁ ms₂ y) :
    runW (ps₁ ++ ps₂) z (ms₁ ++ ms₂) y := by
  induction ps₁ generalizing z ms₁ with
  | nil =>
    cases ms₁ with
    | nil =>
      simp only [runW] at h₁
      subst h₁
      simpa using h₂
    | cons m ms₁ => simp [runW] at h₁
  | cons p ps₁ ih =>
    cases ms₁ with
    | nil => simp [runW] at h₁
    | cons m ms₁ =>
      simp only [runW] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

/-- The `true` (B) specification list has length `2A+1`. -/
theorem shiftSpecsW_true_length {A : ℕ} (hA : 2 ≤ A) :
    (shiftSpecsW A true).length = 2 * A + 1 := by
  have h := shiftSpecs_length hA true
  simp only [↓reduceIte] at h
  unfold shiftSpecsW
  omega

/-- Item `k` of the `true` specification list is `TBspec A k`. -/
theorem shiftSpecsW_true_get {A : ℕ} (hA : 2 ≤ A) (k : ℕ) (hk : k < 2 * A + 1) :
    (shiftSpecsW A true)[k]? = some (TBspec A k) := by
  unfold shiftSpecsW
  exact shiftSpecs_true_get_spec hA k hk

/-- Total degree at the middle column. -/
theorem Qk_self_one {A : ℕ} (hA : 2 ≤ A) : Qk A A = 1 := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by
    unfold vK
    rw [if_neg (by omega)]
  unfold Qk
  rw [hn, hv, Lvec_self]
  simp

/-- `sigma A 0` is the B-letter top vector. -/
theorem sigma_A_zero {A : ℕ} (hA : 2 ≤ A) :
    sigma (A := A) A 0 = BLetter.top := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by unfold vK; rw [if_neg (by omega)]
  have hL : Lvec A A = A := Lvec_self A
  have hlo : loK A A = 0 := by
    have h2 : 2 * loK A A + nK A A = Lvec A A :=
      two_loK_add_nK (by omega) (by omega)
    rw [hn, hL] at h2
    omega
  have hhi : hiK A A = A := by unfold hiK; rw [hn, hlo]; simp
  funext i
  have hiA : i.val < A := by
    have e := i.isLt
    omega
  rw [sigma_apply, hlo, hhi, hv]
  unfold BLetter.top
  simp only [hL]
  rw [if_neg (by omega : ¬ i.val < 0), if_pos hiA]
  by_cases h3 : i.val = A - 1
  · rw [if_pos (by omega : i.val = 0 + (min A (A - 1) - 0)),
      if_pos (by omega : i.val + 1 = A)]
  · rw [if_neg (by omega : i.val ≠ 0 + (min A (A - 1) - 0)),
      if_neg (by omega : ¬ i.val + 1 = A)]

/-- `sigma A (A-1)` is the B-letter bottom vector. -/
theorem sigma_A_end {A : ℕ} (hA : 2 ≤ A) :
    sigma (A := A) A (A - 1) = BLetter.bot := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by unfold vK; rw [if_neg (by omega)]
  have hL : Lvec A A = A := Lvec_self A
  have hlo : loK A A = 0 := by
    have h2 : 2 * loK A A + nK A A = Lvec A A :=
      two_loK_add_nK (by omega) (by omega)
    rw [hn, hL] at h2
    omega
  have hhi : hiK A A = A := by unfold hiK; rw [hn, hlo]; simp
  funext i
  have hiA : i.val < A := by
    have e := i.isLt
    omega
  rw [sigma_apply, hlo, hhi, hv]
  unfold BLetter.bot
  rw [if_neg (by omega : ¬ i.val < 0), if_pos hiA]
  by_cases h3 : i.val = 0
  · rw [if_pos (by omega : i.val = 0 + (min A (A - 1) - (A - 1))),
      if_pos (by omega : i.val = 0)]
  · rw [if_neg (by omega : i.val ≠ 0 + (min A (A - 1) - (A - 1))),
      if_neg h3]

/-- A mask built from a realized upper-edge choice: even bits are
    `u`, odd bits are `decide (s i + bit (u i) = 1)`. -/
def maskOf {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) : ℕ :=
  Nat.ofBits fun j : Fin (2 * w) =>
    let i := j.val / 2
    if j.val % 2 = 0 then u ⟨i, by omega⟩
    else decide (s ⟨i, by omega⟩ + bit (u ⟨i, by omega⟩) = 1)

/-- Even bits of `maskOf` recover `u`. -/
theorem maskOf_even {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool)
    (i : Fin w) : (maskOf s u).testBit (2 * i.val) = u i := by
  have h := Nat.testBit_ofBits_lt
    (f := fun j : Fin (2 * w) =>
      let q := j.val / 2
      if j.val % 2 = 0 then u ⟨q, by omega⟩
      else decide (s ⟨q, by omega⟩ + bit (u ⟨q, by omega⟩) = 1))
    (2 * i.val) (by have := i.isLt; omega)
  have hd : (2 * i.val) / 2 = i.val := by omega
  have hm : (2 * i.val) % 2 = 0 := by omega
  simpa [maskOf, hd, hm] using h

/-- Odd bits of `maskOf`. -/
theorem maskOf_odd {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool)
    (i : Fin w) : (maskOf s u).testBit (2 * i.val + 1) =
      decide (s i + bit (u i) = 1) := by
  have h := Nat.testBit_ofBits_lt
    (f := fun j : Fin (2 * w) =>
      let q := j.val / 2
      if j.val % 2 = 0 then u ⟨q, by omega⟩
      else decide (s ⟨q, by omega⟩ + bit (u ⟨q, by omega⟩) = 1))
    (2 * i.val + 1) (by have := i.isLt; omega)
  have hd : (2 * i.val + 1) / 2 = i.val := by omega
  have hm : (2 * i.val + 1) % 2 = 1 := by omega
  simpa [maskOf, hd, hm] using h

/-- `maskOf s u` is below `2^(2w)`. -/
theorem maskOf_lt {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) :
    maskOf s u < 2 ^ (2 * w) :=
  Nat.ofBits_lt_two_pow _

/-- From a realized mask to a `rowW`: the reverse of
    `rowW_realised_l`, for explicit `p = (w, v, t)`. -/
theorem rowW_of_realised {w v t : ℕ} {s : Fin w → ℕ} {tau : Fin v → ℕ}
    {u : Fin w → Bool}
    (h : realisedMask (t := t) s tau u) :
    rowW (w, v, t) (List.ofFn s) (maskOf s u) ∧
      boxVecL v (nxW (w, v, t) (maskOf s u)) = tau := by
  obtain ⟨hsle, hcap, hrow, hs0, hs2, htar⟩ := h
  have heven : ∀ i : Fin w, (maskOf s u).testBit (2 * i.val) = u i :=
    fun i => maskOf_even s u i
  have hodd : ∀ i : Fin w, (maskOf s u).testBit (2 * i.val + 1) =
      decide (s i + bit (u i) = 1) := fun i => maskOf_odd s u i
  have hsum : ∀ i : Fin w,
      s i + ((maskOf s u).testBit (2 * i.val)).toNat +
        ((maskOf s u).testBit (2 * i.val + 1)).toNat = 2 := by
    intro i
    have hr := hrow i
    have hsi := hsle i
    have hb := bit_le_one (u i)
    have hcap_i := hcap i
    have hbit_eq : bit (u i) = (u i).toNat := by cases u i <;> rfl
    have hb_up : s i = 0 → upIn v t i.val → bit (u i) = 1 := by
      intro hs0v hu
      rw [hs0 i hs0v hu]
      rfl
    have hb_two : s i = 2 → bit (u i) = 0 := by
      intro hs2v
      rw [hs2 i hs2v]
      rfl
    rw [heven i, hodd i]
    have hoddN : (decide (s i + bit (u i) = 1)).toNat =
        if s i + bit (u i) = 1 then 1 else 0 := by
      by_cases h1 : s i + bit (u i) = 1 <;> simp [h1]
    rw [hoddN]
    by_cases hup : upIn v t i.val
    · by_cases hlow : lowIn v t i.val
      · rw [if_pos hup, if_pos hlow] at hr
        by_cases h1 : s i + bit (u i) = 1
        · rw [if_pos h1]
          omega
        · rw [if_neg h1]
          by_cases hs00 : s i = 0
          · have hb1 := hb_up hs00 hup
            omega
          · omega
      · rw [if_pos hup, if_neg hlow] at hr
        by_cases h1 : s i + bit (u i) = 1
        · rw [if_pos h1]
          omega
        · rw [if_neg h1]
          omega
    · by_cases hlow : lowIn v t i.val
      · rw [if_neg hup, if_pos hlow] at hr
        rw [if_pos hlow, if_neg hup] at hcap_i
        by_cases h1 : s i + bit (u i) = 1
        · rw [if_pos h1]
          omega
        · rw [if_neg h1]
          omega
      · rw [if_neg hup, if_neg hlow] at hr
        by_cases h1 : s i + bit (u i) = 1
        · rw [if_pos h1]
          have hs2v : s i = 2 := by omega
          have hb0 := hb_two hs2v
          omega
        · rw [if_neg h1]
          have hs2v : s i = 2 := by omega
          have hb0 := hb_two hs2v
          omega
  have hok1 : maskOf s u < 2 ^ (2 * w) := maskOf_lt s u
  have hok2 : ∀ i < w, ∀ s0 < 2, (maskOf s u).testBit (2 * i + s0) = true →
      s0 ≤ i + t ∧ i + t < v + s0 := by
    intro i hi s0 hs0 hbit
    have hiF : i < w := hi
    have hr := hrow ⟨i, hiF⟩
    have hsi := hsle ⟨i, hiF⟩
    by_cases hs0eq : s0 = 0
    · subst hs0eq
      simp only [Nat.add_zero] at hbit
      rw [heven ⟨i, hiF⟩] at hbit
      have hb : bit (u ⟨i, hiF⟩) = 1 := by
        rw [hbit]
        rfl
      by_cases hup : upIn v t i
      · refine ⟨Nat.zero_le _, hup⟩
      · rw [if_neg hup, hb] at hr
        simp only [Nat.add_zero] at hr
        by_cases hlow2 : lowIn v t i
        · rw [if_pos hlow2] at hr
          have hcontra : (2 - s ⟨i, hiF⟩) - 1 = 2 - s ⟨i, hiF⟩ := hr
          have hle2 := hsle ⟨i, hiF⟩
          have haux : ∀ x : ℕ, x ≤ 2 → (2 - x) - 1 = 2 - x → x = 2 := by
            intro x hx h'
            omega
          have hs2v : s ⟨i, hiF⟩ = 2 := haux _ hle2 hcontra
          have hbf : bit (u ⟨i, hiF⟩) = 0 := by
            rw [hs2 ⟨i, hiF⟩ hs2v]
            rfl
          omega
        · rw [if_neg hlow2] at hr
          have hle2 := hsle ⟨i, hiF⟩
          have haux : ∀ x : ℕ, x ≤ 2 → (0:ℕ) = 2 - x → x = 2 := by
            intro x hx h'
            omega
          have hs2v : s ⟨i, hiF⟩ = 2 := haux _ hle2 hr
          have hbf : bit (u ⟨i, hiF⟩) = 0 := by
            rw [hs2 ⟨i, hiF⟩ hs2v]
            rfl
          omega
    · have hs01 : s0 = 1 := by omega
      subst hs01
      rw [hodd ⟨i, hiF⟩] at hbit
      have heq1 : s ⟨i, hiF⟩ + bit (u ⟨i, hiF⟩) = 1 := of_decide_eq_true hbit
      by_cases hlow : lowIn v t i
      · unfold lowIn upIn at *
        omega
      · rw [if_neg hlow] at hr
        simp only [Nat.zero_add] at hr
        by_cases hup2 : upIn v t i
        · rw [if_pos hup2] at hr
          have hb := bit_le_one (u ⟨i, hiF⟩)
          omega
        · rw [if_neg hup2] at hr
          omega
  have hrowW : rowW (w, v, t) (List.ofFn s) (maskOf s u) := by
    refine ⟨⟨hok1, hok2⟩, by simp, ?_⟩
    intro i hi
    have hiF : i < w := hi
    rw [ofFn_getD s i hiF, outW, heven ⟨i, hiF⟩, hodd ⟨i, hiF⟩]
    have h1 := hsum ⟨i, hiF⟩
    rw [heven ⟨i, hiF⟩, hodd ⟨i, hiF⟩] at h1
    omega
  refine ⟨hrowW, ?_⟩
  have hrm := rowW_realised_l hrowW
  rw [boxVecL_ofFn, show (fun i => (maskOf s u).testBit (2 * i.val)) = u from
    funext fun i => heven i] at hrm
  exact hrm.2.2.2.2.2.symm.trans htar

/-- Mask equality from equal even bits, row sums, and the size bound
    (the even-bit input replaces the `realisedMask` uniqueness step). -/
theorem mask_eq_of_even_bits {w : ℕ} {s : Fin w → ℕ} {m m' : ℕ}
    (hu : ∀ i : Fin w, m.testBit (2 * i.val) = m'.testBit (2 * i.val))
    (hm : m < 2 ^ (2 * w)) (hm' : m' < 2 ^ (2 * w))
    (hrow : ∀ i : Fin w, s i + (m.testBit (2 * i.val)).toNat + (m.testBit (2 * i.val + 1)).toNat = 2)
    (hrow' : ∀ i : Fin w, s i + (m'.testBit (2 * i.val)).toNat + (m'.testBit (2 * i.val + 1)).toNat = 2) :
    m = m' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj2 : j < 2 * w
  · by_cases hpar : j % 2 = 0
    · have e := hu ⟨j / 2, by omega⟩
      have hd : (2 * (j / 2) : ℕ) = j := by omega
      rw [hd] at e
      exact e
    · have hjodd : j = 2 * (j / 2) + 1 := by omega
      have hje : j / 2 < w := by omega
      have h1 : s ⟨j / 2, hje⟩ + (m.testBit (2 * (j / 2))).toNat +
          (m.testBit (2 * (j / 2) + 1)).toNat = 2 := hrow ⟨j / 2, hje⟩
      have h2 : s ⟨j / 2, hje⟩ + (m'.testBit (2 * (j / 2))).toNat +
          (m'.testBit (2 * (j / 2) + 1)).toNat = 2 := hrow' ⟨j / 2, hje⟩
      have he : m.testBit (2 * (j / 2)) = m'.testBit (2 * (j / 2)) :=
        hu ⟨j / 2, hje⟩
      have heN : (m.testBit (2 * (j / 2))).toNat = (m'.testBit (2 * (j / 2))).toNat := by
        rw [he]
      have hodd : (m.testBit (2 * (j / 2) + 1)).toNat =
          (m'.testBit (2 * (j / 2) + 1)).toNat := by omega
      rw [hjodd]
      cases hc : m.testBit (2 * (j / 2) + 1) <;> cases hc' : m'.testBit (2 * (j / 2) + 1) <;>
        simp only [hc, hc', Bool.toNat_false, Bool.toNat_true] at hodd ⊢ <;>
        first | rfl | omega
  · have e1 : m.testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj2)))
    have e2 : m'.testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj2)))
    rw [e1, e2]

/-- Row-sum equation in `boxVecL` form from a `rowW`. -/
theorem rowEq_of_rowW {p : specAW} {z : List ℕ} {m : ℕ} (hrow : rowW p z m)
    (i : Fin p.1) : boxVecL p.1 z i + (m.testBit (2 * i.val)).toNat +
      (m.testBit (2 * i.val + 1)).toNat = 2 := by
  have e := hrow.2.2 i.val i.isLt
  unfold outW at e
  have e2 : boxVecL p.1 z i = z[i.val]?.getD 0 := rfl
  omega

/-- A list is determined by its `boxVecL` image when lengths match. -/
theorem list_eq_ofFn {n : ℕ} {z : List ℕ} {s : Fin n → ℕ}
    (hlen : z.length = n) (h : boxVecL n z = s) : z = List.ofFn s := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    rw [List.length_ofFn] at hi2
    have e := congrFun h ⟨i, hi2⟩
    unfold boxVecL at e
    rw [List.getElem?_eq_getElem hi1] at e
    have e2 : (some z[i]).getD 0 = z[i] := rfl
    rw [List.getElem_ofFn]
    exact e2.symm.trans e

/-- Explicit `Nat` bitmask encoding `ruleUBit` on even bits and `(2 - sigma - u)` on odd bits. -/
def ruleMask (A k S : ℕ) (b : Bool) : ℕ :=
  Nat.ofBits fun j : Fin (2 * Lvec A k) =>
    let i := j.val / 2
    let u := ruleUBit A k S b i
    if j.val % 2 = 0 then u
    else decide (sigma (A := A) k S ⟨i, by omega⟩ + bit u = 1)

theorem ruleMask_rowW {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S + b.toNat ≤ min (k + 1) (A - 1))
    (hS'lt : min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1)) :
    rowW (spec A k) (List.ofFn (sigma (A := A) k S)) (ruleMask A k S b) ∧
    nxW (spec A k) (ruleMask A k S b) = List.ofFn (sigma (A := A) (k+1) (S+b.toNat)) := by
  obtain ⟨hr, hn⟩ := rowW_of_realised (ruleUBit_realised (b := b) hA hk hSle hSlt hS'le hS'lt)
  exact ⟨hr, list_eq_ofFn (by simp [nxW, spec]) hn⟩

theorem isS_reverse (hx : isS A x) : isS A x.reverse := by
  simp only [isS, mem_strings_iff, List.length_reverse, List.count_reverse] at *
  exact hx

theorem masksW_get_S (hA : 2 ≤ A) (hx : isS A x) (k : ℕ) (hk : k < 2*A-1) :
    (masksW A x)[k]? = some (ruleMask A k ((x.take k).count true) (x[k]?.getD false)) := by
  have hS := prefix_count_legal hA hx k hk.le
  have hS1 := prefix_count_legal hA hx (k+1) hk
  set S := (x.take k).count true with hSdef
  set b : Bool := x[k]?.getD false with hbdef
  have hSeq : (x.take (k + 1)).count true = S + b.toNat := by
    have e1 : x.take (k + 1) = x.take k ++ x[k]?.toList := List.take_add_one
    have e2 : (x[k]?.toList).count true = b.toNat := by
      rw [hbdef]
      cases h2 : x[k]? with
      | none => simp
      | some c => cases c <;> rfl
    rw [e1, List.count_append, e2]
  have hr := masksW_run_aux hA x (Or.inl hx)
  rw [decide_eq_false (not_letterB_of_isS hA hx)] at hr
  have hl := runW_lengthW _ _ _ _ hr
  rw [shiftSpecsW_false_length hA] at hl
  have hm : (masksW A x)[k]? = some ((masksW A x)[k]?.getD 0) := by
    rw [List.getElem?_eq_getElem (show k < (masksW A x).length by omega)]
    simp
  obtain ⟨hrow, hn⟩ := runW_stateSeq_get hr (shiftSpecsW_false_get hA k hk) hm
  rw [hSeq] at hS1
  have hu := masksW_realised_S hA hx k hk
  rw [hSeq] at hu
  have he := realised_u_unique_step hA hk hu (ruleUBit_realised (b := b) hA hk hS.1 hS.2 hS1.1 hS1.2)
  have hrule := (ruleMask_rowW (b := b) hA hk hS.1 hS.2 hS1.1 hS1.2).1
  have hs := masksW_sigma_S hA hx k hk.le
  rw [list_eq_ofFn hrow.2.1 hs] at hrow
  rw [hm]
  congr 1
  apply mask_eq_of_even_bits (s := sigma (A := A) k S) _ hrow.1.1 hrule.1.1
  · simpa only [spec, boxVecL_ofFn] using rowEq_of_rowW hrow
  · simpa only [spec, boxVecL_ofFn] using rowEq_of_rowW hrule
  · intro i
    exact (congrFun he i).trans (maskOf_even (sigma (A := A) k S) (fun j => ruleUBit A k S b j.val) i).symm

#print axioms masksW_get_S
#print axioms isS_reverse
theorem exists_left_B (hA : 2 ≤ A)
    (k : ℕ) (hk : k ≤ A) :
    ∃ msk, runW ((shiftSpecsW A true).take k) (onesW A) msk (List.ofFn (sigma (A := A) k 0)) ∧
      msk = (List.range k).map (fun i => ruleMask A i 0 false) := by
  induction k with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    simp only [List.take_zero]
    show onesW A = List.ofFn (sigma (A := A) 0 0)
    rw [sigma_zero_l hA]
    apply list_eq_ofFn (by simp [onesW, cutWidthW_eq_Lvec0 hA])
    rw [boxVec_onesW hA]
  | succ k ih =>
    obtain ⟨msk, hrun, hmlen⟩ := ih (by omega)
    have hklt : k < A := by omega
    have hEx := ruleMask_rowW (k := k) (S := 0) (b := false) hA (by omega) (by omega)
      (by rw [nK_lt (by omega) hklt]; omega) (by simp) (by
        by_cases hkA : k + 1 = A
        · rw [hkA, nK_self (by omega)]; omega
        · rw [nK_lt (by omega) (by omega)]; omega)
    let m := ruleMask A k 0 false
    obtain ⟨hrow, hnext⟩ := hEx
    have htb : TBspec A k = spec A k := TBspec_lt hklt
    have htake : (shiftSpecsW A true).take (k + 1) =
        (shiftSpecsW A true).take k ++ [spec A k] := by
      rw [List.take_succ_eq_append_getElem]
      · congr 2
        have h1 := shiftSpecsW_true_get hA k (by omega)
        rw [htb] at h1
        have e2 : (shiftSpecsW A true)[k]'(by rw [shiftSpecsW_true_length hA]; omega) =
            spec A k := by
          apply Option.some.inj
          rw [← h1, List.getElem?_eq_getElem (by rw [shiftSpecsW_true_length hA]; omega)]
        exact e2
    have hstate : nxW (spec A k) m = List.ofFn (sigma (A := A) (k + 1) 0) := by
      exact hnext
    refine ⟨msk ++ [m], ?_, by simp [hmlen, List.range_succ, m]⟩
    rw [htake]
    have hrun' : runW [spec A k] (List.ofFn (sigma (A := A) k 0)) [m]
        (List.ofFn (sigma (A := A) (k + 1) 0)) := by
      unfold runW
      exact ⟨hrow, hstate.symm ▸ rfl⟩
    exact runW_append hrun hrun'

/-- Right B segment construction: from `bot` to `onesW A` in `A-1`
    steps, all with increment `false`. -/
theorem exists_right_B (hA : 2 ≤ A)
    (j : ℕ) (hj : j ≤ A - 1) :
    ∃ msj, runW (((shiftSpecsW A true).drop (A + 2)).take j) (List.ofFn (sigma (A := A) A (A - 1)))
      msj (List.ofFn (sigma (A := A) (A + j) (A - 1))) ∧ msj = (List.range j).map (fun i => ruleMask A (A+i) (A-1) false) := by
  induction j with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    simp [List.take_zero, runW]
  | succ j ih =>
    obtain ⟨msj, hrun, hmlen⟩ := ih (by omega)
    have hEx := ruleMask_rowW (k := (A + j)) (S := (A - 1)) (b := false) hA (by omega) (by omega)
      (by
        have hnn : 0 < nK A (A + j) := by
          unfold nK
          omega
        omega) (by simp only [Bool.toNat_false, Nat.add_zero]; omega) (by
        have hnn : 0 < nK A (A + j + 1) := by
          unfold nK
          omega
        have e : A + j + 1 = A + (j + 1) := by omega
        omega)
    let m := ruleMask A (A+j) (A-1) false
    obtain ⟨hrow, hnext⟩ := hEx
    have htb : TBspec A (A + 2 + j) = spec A (A + j) := by
      have h1 := TBspec_ge (A := A) (k := A + 2 + j) (by omega)
      rwa [show A + 2 + j - 2 = A + j by omega] at h1
    have htake : ((shiftSpecsW A true).drop (A + 2)).take (j + 1) =
        ((shiftSpecsW A true).drop (A + 2)).take j ++ [spec A (A + j)] := by
      rw [List.take_succ_eq_append_getElem]
      · congr 2
        have h1 : ((shiftSpecsW A true).drop (A + 2))[j]? = some (TBspec A (A + 2 + j)) := by
          rw [List.getElem?_drop]
          have e := shiftSpecsW_true_get hA (A + 2 + j) (by omega)
          have e2 : A + 2 + j = A + 2 + j := rfl
          rwa [e2] at e ⊢
        rw [htb] at h1
        have e3 : ((shiftSpecsW A true).drop (A + 2))[j]'(by
            simp only [List.length_drop]; rw [shiftSpecsW_true_length hA]; omega) =
            spec A (A + j) := by
          apply Option.some.inj
          rw [← h1, List.getElem?_eq_getElem (by
            simp only [List.length_drop]; rw [shiftSpecsW_true_length hA]; omega)]
        exact e3
    have hstate : nxW (spec A (A + j)) m = List.ofFn (sigma (A := A) (A + (j + 1)) (A - 1)) := by
      exact hnext
    refine ⟨msj ++ [m], ?_, by simp [hmlen, List.range_succ, m]⟩
    rw [htake]
    have hrun' : runW [spec A (A + j)] (List.ofFn (sigma (A := A) (A + j) (A - 1))) [m]
        (List.ofFn (sigma (A := A) (A + (j + 1)) (A - 1))) := by
      unfold runW
      refine ⟨hrow, ?_⟩
      rw [hstate]
      exact rfl
    exact runW_append hrun hrun'

/-- `(G)` existence for the `B` branch: the left segment (all zero
    increments), the two central steps from `BLetter.chain_real` and
    `BLetter.single_real`, and the right segment (all zero increments
    at `A-1`). -/
theorem masksW_B_list {A : ℕ} (hA : 2 ≤ A) :
    masksW A (letterB A) = (List.range A).map (fun i => ruleMask A i 0 false) ++
      [maskOf (BLetter.top (A := A)) BLetter.chain, maskOf (BLetter.mid (A := A)) BLetter.single] ++
      (List.range (A-1)).map (fun i => ruleMask A (A+i) (A-1) false) := by
  obtain ⟨msL, hrunL, rfl⟩ := exists_left_B hA A (le_refl A)
  obtain ⟨msR, hrunR, rfl⟩ := exists_right_B hA (A - 1) (le_refl _)
  -- central masks
  obtain ⟨hrow1, hbox1⟩ := rowW_of_realised (w := A) (v := A) (t := 1)
    (BLetter.chain_real (A := A))
  obtain ⟨hrow2, hbox2⟩ := rowW_of_realised (w := A) (v := A) (t := 0)
    (BLetter.single_real (A := A))
  have hmid : nxW (A, A, 1) (maskOf BLetter.top BLetter.chain) = List.ofFn BLetter.mid :=
    list_eq_ofFn (by simp [nxW]) hbox1
  have hbot : nxW (A, A, 0) (maskOf BLetter.mid BLetter.single) = List.ofFn BLetter.bot :=
    list_eq_ofFn (by simp [nxW]) hbox2
  have hrunC : runW [(A, A, 1), (A, A, 0)] (List.ofFn (BLetter.top (A := A)))
      [maskOf (BLetter.top (A := A)) (BLetter.chain (A := A)), maskOf (BLetter.mid (A := A)) (BLetter.single (A := A))]
      (List.ofFn (BLetter.bot (A := A))) := by
    have h1 : runW [(A, A, 1)] (List.ofFn (BLetter.top (A := A)))
        [maskOf (BLetter.top (A := A)) (BLetter.chain (A := A))] (List.ofFn (BLetter.mid (A := A))) := by
      unfold runW
      exact ⟨hrow1, hmid.symm ▸ rfl⟩
    have h2 : runW [(A, A, 0)] (List.ofFn (BLetter.mid (A := A)))
        [maskOf (BLetter.mid (A := A)) (BLetter.single (A := A))] (List.ofFn (BLetter.bot (A := A))) := by
      unfold runW
      exact ⟨hrow2, hbot.symm ▸ rfl⟩
    exact runW_append h1 h2
  -- the final state of the right segment is onesW A
  have hfin : List.ofFn (sigma (A := A) (A + (A - 1)) (A - 1)) = onesW A := by
    have hN : A + (A - 1) = 2 * A - 1 := by omega
    rw [hN, sigma_end_l hA]
    apply List.ext_getElem
    · simp [onesW, cutWidthW_eq_Lvec0 hA, Lvec_symm]
      have hsymm : Lvec A (2 * A - 1) = Lvec A 0 := by
        have h := Lvec_symm A 0 (by omega)
        simpa using h
      rw [hsymm, ← cutWidthW_eq_Lvec0 hA]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp [onesW, List.getElem?_replicate_of_lt (show i < cutWidthW A from by
        rw [cutWidthW_eq_Lvec0 hA]
        have hsymm : Lvec A (2 * A - 1) = Lvec A 0 := by
          have h := Lvec_symm A 0 (by omega)
          simpa using h
        rwa [hsymm] at hi1)]
  -- specification list decomposition
  have hL : (shiftSpecsW A true).length = 2 * A + 1 := shiftSpecsW_true_length hA
  have hdec : shiftSpecsW A true =
      (shiftSpecsW A true).take A ++ [(A, A, 1), (A, A, 0)] ++ (shiftSpecsW A true).drop (A + 2) := by
    have hdrop : (shiftSpecsW A true).drop A =
        TBspec A A :: (shiftSpecsW A true).drop (A + 1) := by
      rw [List.drop_eq_getElem_cons (i := A) (l := shiftSpecsW A true) (h := by rw [hL]; omega)]
      have e := shiftSpecsW_true_get hA A (by omega)
      have e2 : (shiftSpecsW A true)[A]'(by rw [hL]; omega) = TBspec A A :=
        Option.some.inj (by rwa [List.getElem?_eq_getElem] at e)
      rw [e2]
    have hdrop1 : (shiftSpecsW A true).drop (A + 1) =
        TBspec A (A + 1) :: (shiftSpecsW A true).drop (A + 2) := by
      rw [List.drop_eq_getElem_cons (i := A + 1) (l := shiftSpecsW A true) (h := by rw [hL]; omega)]
      have e := shiftSpecsW_true_get hA (A + 1) (by omega)
      have e2 : (shiftSpecsW A true)[A + 1]'(by rw [hL]; omega) = TBspec A (A + 1) :=
        Option.some.inj (by rwa [List.getElem?_eq_getElem] at e)
      rw [e2]
    have hcen := TBspec_center (A := A) (by omega)
    have htake_drop : (shiftSpecsW A true).take A ++ (shiftSpecsW A true).drop A =
        shiftSpecsW A true := List.take_append_drop _ _
    conv_lhs => rw [← htake_drop, hdrop, hdrop1, hcen.1, hcen.2]
    simp [List.append_assoc]
  have htop_eq : List.ofFn (sigma (A := A) A 0) = List.ofFn (BLetter.top (A := A)) := by
    rw [sigma_A_zero hA]
    apply List.ext_getElem
    · simp [Lvec_self]
    · intro i hi1 hi2
      rw [Lvec_self] at hi1
      rw [List.getElem_ofFn, List.getElem_ofFn]
      unfold BLetter.top
      have hL2 : Lvec A A = A := Lvec_self A
      split_ifs <;> first | rfl | omega
  have hbot_eq : List.ofFn (sigma (A := A) A (A - 1)) = List.ofFn (BLetter.bot (A := A)) := by
    rw [sigma_A_end hA]
    apply List.ext_getElem
    · simp [Lvec_self]
    · intro i hi1 hi2
      rw [Lvec_self] at hi1
      rw [List.getElem_ofFn, List.getElem_ofFn]
      unfold BLetter.bot
      have hL2 : Lvec A A = A := Lvec_self A
      split_ifs <;> first | rfl | omega
  -- assemble
  rw [htop_eq] at hrunL
  have hrunR' : runW ((shiftSpecsW A true).drop (A + 2))
      (List.ofFn (BLetter.bot (A := A))) ((List.range (A-1)).map (fun i => ruleMask A (A+i) (A-1) false)) (onesW A) := by
    have h := hrunR
    rw [hbot_eq, hfin] at h
    have e : ((shiftSpecsW A true).drop (A + 2)).take (A - 1) =
        (shiftSpecsW A true).drop (A + 2) := by
      have hlen2 : ((shiftSpecsW A true).drop (A + 2)).length = A - 1 := by
        rw [List.length_drop, hL]; omega
      rw [← hlen2, List.take_length]
    rwa [e] at h
  apply masksW_eq_of_B_run hA
  rw [hdec]
  simpa only [List.append_assoc] using runW_append (runW_append hrunL hrunC) hrunR'

theorem masksW_get_B (hA : 2 ≤ A) (k : ℕ) (hk : k < 2*A+1) :
    (masksW A (letterB A))[k]? = some (if k < A then ruleMask A k 0 false
      else if k = A then maskOf (BLetter.top (A := A)) BLetter.chain
      else if k = A+1 then maskOf (BLetter.mid (A := A)) BLetter.single
      else ruleMask A (k-2) (A-1) false) := by
  rw [masksW_B_list hA, List.append_assoc]
  by_cases h : k < A
  · rw [if_pos h, List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_map, List.getElem?_range, h]
  rw [if_neg h, List.getElem?_append_right (by simp; omega), List.length_map, List.length_range]
  by_cases e : k = A
  · subst k; simp
  by_cases f : k = A+1
  · subst k; simp
  rw [if_neg e, if_neg f, List.getElem?_append_right (by simp; omega)]
  have hl : k - A - 2 < A - 1 := by omega
  have he : A + (k - A - 2) = k - 2 := by omega
  simp [List.getElem?_map, List.getElem?_range, hl, he]

def ruleEdge {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) (t i j : ℕ) : Prop :=
  ∃ hi : i < w, (u ⟨i,hi⟩ = true ∧ j = i+t) ∨
    (s ⟨i,hi⟩ + bit (u ⟨i,hi⟩) = 1 ∧ j = i+t-1)

theorem arcW_maskOf {ps : List specAW} {ms : List ℕ} {w v t k k1 i j : ℕ}
    {s : Fin w → ℕ} {u : Fin w → Bool} (hp : ps[k]? = some (w,v,t))
    (hm : ms[k]? = some (maskOf s u)) :
    arcW ps ms (k,i) (k1,j) = true ↔ k1 = k+1 ∧ ruleEdge s u t i j := by
  by_cases hi : i < w
  · have h0 := maskOf_even s u ⟨i,hi⟩
    have h1 := maskOf_odd s u ⟨i,hi⟩
    simp only [Fin.val_mk] at h0 h1
    simp [arcW, hp, hm, show List.range 2 = [0,1] by rfl, hi, h0, h1, ruleEdge]
    <;> tauto
  · simp [arcW, hp, hm, show List.range 2 = [0,1] by rfl, hi, ruleEdge]

def ruleStep (A k S : ℕ) (b : Bool) (i j : ℕ) : Prop :=
  ruleEdge (sigma (A := A) k S) (fun r => ruleUBit A k S b r.val) (tK A k) i j

theorem arcW_S_iff (hA : 2 ≤ A) (hx : isS A x) (k k1 i j : ℕ) :
    arcW (shiftSpecsW A false) (masksW A x) (k,i) (k1,j) = true ↔
      k < 2*A-1 ∧ k1 = k+1 ∧ ruleStep A k ((x.take k).count true) (x[k]?.getD false) i j := by
  by_cases hk : k < 2*A-1
  · rw [and_iff_right hk]
    exact arcW_maskOf (s := sigma (A := A) k ((x.take k).count true))
      (u := fun r => ruleUBit A k ((x.take k).count true) (x[k]?.getD false) r.val)
      (v := Lvec A (k+1)) (t := tK A k) (shiftSpecsW_false_get hA k hk) (masksW_get_S hA hx k hk)
  · have hp : (shiftSpecsW A false)[k]? = none := List.getElem?_eq_none (by rw [shiftSpecsW_false_length hA]; omega)
    simp [arcW, hp, hk]

theorem arcW_B_iff (hA : 2 ≤ A) (k k1 i j : ℕ) :
    arcW (shiftSpecsW A true) (masksW A (letterB A)) (k,i) (k1,j) = true ↔
      k < 2*A+1 ∧ k1 = k+1 ∧
      (if k < A then ruleStep A k 0 false i j
       else if k = A then ruleEdge (BLetter.top (A := A)) BLetter.chain 1 i j
       else if k = A+1 then ruleEdge (BLetter.mid (A := A)) BLetter.single 0 i j
       else ruleStep A (k-2) (A-1) false i j) := by
  by_cases hk : k < 2*A+1
  · rw [and_iff_right hk]
    have hp := shiftSpecsW_true_get hA k hk
    have hm := masksW_get_B hA k hk
    by_cases h : k < A
    · rw [if_pos h] at hm ⊢
      rw [TBspec_lt h] at hp
      exact arcW_maskOf (s := sigma (A := A) k 0) (u := fun r => ruleUBit A k 0 false r.val)
        (v := Lvec A (k+1)) (t := tK A k) hp hm
    rw [if_neg h] at hm ⊢
    by_cases e : k = A
    · rw [if_pos e] at hm ⊢
      subst k
      rw [(TBspec_center (A := A) (by omega)).1] at hp
      exact arcW_maskOf hp hm
    rw [if_neg e] at hm ⊢
    by_cases f : k = A+1
    · rw [if_pos f] at hm ⊢
      subst k
      rw [(TBspec_center (A := A) (by omega)).2] at hp
      exact arcW_maskOf hp hm
    rw [if_neg f] at hm ⊢
    rw [TBspec_ge (by omega)] at hp
    exact arcW_maskOf (s := sigma (A := A) (k-2) (A-1))
      (u := fun r => ruleUBit A (k-2) (A-1) false r.val)
      (v := Lvec A (k-2+1)) (t := tK A (k-2)) hp hm
  · have hp : (shiftSpecsW A true)[k]? = none := List.getElem?_eq_none (by rw [shiftSpecsW_true_length hA]; omega)
    simp [arcW, hp, hk]


#print axioms ruleUBit_realised
#print axioms ruleMask_rowW
#print axioms arcW_B_iff
#print axioms masksW_B_list
#print axioms masksW_get_B
#print axioms arcW_S_iff
end ConjAW
