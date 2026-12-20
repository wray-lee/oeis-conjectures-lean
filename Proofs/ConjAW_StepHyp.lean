import Proofs.ConjAW_LocalBase

namespace ConjAW

open Finset

set_option Elab.async false

set_option maxHeartbeats 800000

/-! Step transition lemmas (`StepHyp` and `StepExHyp`) for general `A >= 2`.
    All six regimes share the same closed-form `loEncW`, active-window shift,
    and explicit upper-edge mask `uBit`. -/

private theorem loEncW_eq {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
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

private theorem step_geom {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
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
private def uBit (A k S : ℕ) (b : Bool) (i : ℕ) : Bool :=
  if i < loK A k then decide (tK A k = 0)
  else if i < hiK A k then
    if i = loK A k + (min k (A - 1) - S) then
      if vK A k = 0 then b else !b
    else decide (vK A k = 0)
  else decide (tK A k = 1)

private theorem vK_succ {A k : ℕ} : vK A (k + 1) = 2 - vK A k := by
  unfold vK
  by_cases h : (k + A) % 2 = 1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

private theorem uBit_val_v0 {A k S : ℕ} {b : Bool} (hv : vK A k = 0) (i : ℕ) :
    bit (uBit A k S b i) =
      if i < loK A k then (if tK A k = 0 then 1 else 0)
      else if i < hiK A k then
        (if i = loK A k + (min k (A - 1) - S) then b.toNat else 1)
      else (if tK A k = 1 then 1 else 0) := by
  unfold uBit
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

private theorem uBit_val_v2 {A k S : ℕ} {b : Bool} (hv : vK A k = 2) (i : ℕ) :
    bit (uBit A k S b i) =
      if i < loK A k then (if tK A k = 0 then 1 else 0)
      else if i < hiK A k then
        (if i = loK A k + (min k (A - 1) - S) then 1 - b.toNat else 0)
      else (if tK A k = 1 then 1 else 0) := by
  unfold uBit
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

private theorem loBit_val_v0 {A k S : ℕ} {b : Bool} (hv : vK A k = 0) (i : Fin (Lvec A k)) :
    (2 - sigma (A := A) k S i) - bit (uBit A k S b i.val) =
      if i.val < loK A k then (if tK A k = 0 then 0 else 1)
      else if i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then 1 - b.toNat else 1)
      else (if tK A k = 1 then 0 else 1) := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rw [sigma_apply, hv, uBit_val_v0 hv]
  rcases htcases with ht | ht <;>
    by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
    by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
    cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
      Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

private theorem loBit_val_v2 {A k S : ℕ} {b : Bool} (hv : vK A k = 2) (i : Fin (Lvec A k)) :
    (2 - sigma (A := A) k S i) - bit (uBit A k S b i.val) =
      if i.val < loK A k then (if tK A k = 0 then 0 else 1)
      else if i.val < hiK A k then
        (if i.val = loK A k + (min k (A - 1) - S) then b.toNat else 0)
      else (if tK A k = 1 then 0 else 1) := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rw [sigma_apply, hv, uBit_val_v2 hv]
  rcases htcases with ht | ht <;>
    by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
    by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
    cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
      Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

private theorem uBit_le_need {A k S : ℕ} {b : Bool} (i : Fin (Lvec A k)) :
    bit (uBit A k S b i.val) ≤ 2 - sigma (A := A) k S i := by
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rcases vK_cases A k with hv | hv
  · rw [sigma_apply, hv, uBit_val_v0 hv]
    rcases htcases with ht | ht <;>
      by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
      by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
      cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
        Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega
  · rw [sigma_apply, hv, uBit_val_v2 hv]
    rcases htcases with ht | ht <;>
      by_cases h1 : i.val < loK A k <;> by_cases h2 : i.val < hiK A k <;>
      by_cases h3 : i.val = loK A k + (min k (A - 1) - S) <;>
      cases b <;> simp only [ht, h1, h2, h3, zero_ne_one, one_ne_zero, ite_true, ite_false,
        Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;> omega

private theorem targetOf_t0_at {w v : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) {j : ℕ} (hj : j < v) :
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

private theorem targetOf_t1_at {w v : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) {j : ℕ} (hj : j < v) :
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

private theorem uBit_targetOf_t1 {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S + b.toNat ≤ min (k + 1) (A - 1))
    (hS'lt : min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1))
    (ht : tK A k = 1) (j : Fin (Lvec A (k + 1))) :
    targetOf 1 (sigma (A := A) k S) (fun i => uBit A k S b i.val) j =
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
  have htg := targetOf_t1_at (sigma (A := A) k S) (fun i => uBit A k S b i.val) hjLt
  have hje : (⟨j.val, hjLt⟩ : Fin (Lvec A (k + 1))) = j := Fin.eta _ _
  rw [hje] at htg; rw [htg]; clear htg hje
  rcases vK_cases A k with hv | hv
  · obtain ⟨hlo', hhi'⟩ := h0g hv
    have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
    rw [sigma_apply, hv']
    have hL1 : Lvec A (k + 1) = Lvec A k + 1 := hL
    by_cases h0 : 1 ≤ j.val ∧ j.val - 1 < Lvec A k <;>
      by_cases h1 : j.val < Lvec A k
    · rw [dif_pos h0, dif_pos h1, uBit_val_v0 hv, loBit_val_v0 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_pos h0, dif_neg h1, uBit_val_v0 hv]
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
    · rw [dif_pos h0, dif_pos h1, uBit_val_v2 hv, loBit_val_v2 hv]
      simp only [ht, one_ne_zero, ite_true, ite_false]
      rcases (Bool.eq_false_or_eq_true b) with rfl | rfl <;>
        simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ha'_lt ha'_ge ⊢ <;>
        (try split_ifs) <;> omega
    · rw [dif_pos h0, dif_neg h1, uBit_val_v2 hv]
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

private theorem uBit_realised {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S + b.toNat ≤ min (k + 1) (A - 1))
    (hS'lt : min (k + 1) (A - 1) - (S + b.toNat) < nK A (k + 1)) :
    realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) (S + b.toNat))
      (fun i => uBit A k S b i.val) := by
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
    have hble := uBit_le_need (A := A) (k := k) (S := S) (b := b) i
    have hlo_bit : ¬ lowIn (Lvec A (k + 1)) (tK A k) i.val →
        bit (uBit A k S b i.val) = 2 - sigma (A := A) k S i := by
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
          rw [sigma_apply, hv, uBit_val_v0 hv]
          cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true] at ha_eq) <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;>
            split_ifs <;> omega
        · obtain ⟨hLc, hlo', hhi', hhiLe, _, _⟩ := (ht0g ht).2 hv
          rw [sigma_apply, hv, uBit_val_v2 hv]
          cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true] at ha_eq) <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;>
            split_ifs <;> omega
      · obtain ⟨hL, -⟩ := ht1g ht
        exfalso; exact hnl (by unfold lowIn; rw [ht]; omega)
    have hup_bit : ¬ upIn (Lvec A (k + 1)) (tK A k) i.val →
        bit (uBit A k S b i.val) = 0 := by
      intro hnu
      rcases htcases with ht | ht
      · rcases vK_cases A k with hv | hv
        · obtain ⟨_, _, _, _, hhiLe⟩ := (ht0g ht).1 hv
          have hj : hiK A k ≤ i.val := by
            unfold upIn at hnu; rw [ht] at hnu; omega
          rw [uBit_val_v0 hv]
          split_ifs <;> omega
        · obtain ⟨_, _, _, hhiLe, _, _⟩ := (ht0g ht).2 hv
          have hj : hiK A k ≤ i.val := by
            unfold upIn at hnu; rw [ht] at hnu; omega
          rw [uBit_val_v2 hv]
          split_ifs <;> omega
      · obtain ⟨hL, -⟩ := ht1g ht
        exfalso; exact hnu (by unfold upIn; rw [ht]; omega)
    have hbb : bit (uBit A k S b i.val) = bit ((fun i => uBit A k S b i.val) i) := rfl
    have hbb_val : ((⟨i.val, i.isLt⟩ : Fin (Lvec A k)) : ℕ) = i.val := rfl
    have hbb_need : bit (uBit A k S b ((⟨i.val, i.isLt⟩ : Fin (Lvec A k)) : ℕ)) =
        bit (uBit A k S b i.val) := rfl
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
    show uBit A k S b i.val = true
    unfold uBit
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
    show uBit A k S b i.val = false
    unfold uBit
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
      have htg := targetOf_t0_at (sigma (A := A) k S) (fun i => uBit A k S b i.val) hjLt
      have hje : (⟨j.val, hjLt⟩ : Fin (Lvec A (k + 1))) = j := Fin.eta _ _
      rw [hje] at htg; rw [htg]
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, hlo1, hlo', hhi', hhiLe⟩ := (ht0g ht).1 hv
        have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
        have hjLt' := hjLt
        rw [dif_pos (show j.val < Lvec A k by omega), dif_pos (show j.val + 1 < Lvec A k by omega),
          uBit_val_v0 hv, loBit_val_v0 hv, sigma_apply, hv']
        simp only [ht, zero_ne_one, ite_true, ite_false, Fin.val_mk]
        cases hb : b <;> simp only [Bool.toNat_true, Bool.toNat_false] at ha_eq ⊢ <;>
          (try split_ifs) <;> omega
      · obtain ⟨hLc, hlo', hhi', hhiLe, heq_end, hne_end⟩ := (ht0g ht).2 hv
        have hv' : vK A (k + 1) = 0 := by rw [hvk', hv]
        rw [dif_pos (show j.val < Lvec A k by omega), uBit_val_v2 hv, sigma_apply, hv']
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
          (try rw [dif_pos (show j.val < Lvec A k by omega), uBit_val_v2 hv])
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
      exact uBit_targetOf_t1 hA hk hSle hSlt hS'le hS'lt ht j

private theorem list_count_true_eq_sum_bit {w : ℕ} (f : ℕ → Bool) :
    ((List.range w).map f).count true = ∑ i : Fin w, bit (f i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bit (f i)) w]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.sum_range_succ]
    cases h : f w <;> simp [h, bit]

private theorem count_uBit {A k S : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (hSlt : min k (A - 1) - S < nK A k) :
    ((List.range (Lvec A k)).map (uBit A k S b)).count true =
      if vK A k = 0 then hiK A k - 1 + b.toNat else loK A k + (1 - b.toNat) := by
  rw [list_count_true_eq_sum_bit]
  have h2 := two_loK_add_nK (show 1 ≤ A by omega) (show k ≤ 2 * A - 1 by omega)
  have hhi : hiK A k = loK A k + nK A k := rfl
  have hhiL : hiK A k ≤ Lvec A k := by omega
  have hn : 1 ≤ nK A k := by unfold nK; omega
  have hloL : loK A k ≤ Lvec A k := by omega
  set a : Fin (Lvec A k) := ⟨loK A k + (min k (A - 1) - S), by omega⟩
  have hpre : (∑ i : Fin (Lvec A k), if i.val < loK A k then (1 : ℕ) else 0) = loK A k :=
    count_lt_one hloL
  have hblk : (∑ i : Fin (Lvec A k), if loK A k ≤ i.val ∧ i.val < hiK A k then (1 : ℕ) else 0) =
      nK A k := by
    have h := count_block_one (w := Lvec A k) (a := loK A k) (b := hiK A k) (by omega) hhiL
    omega
  have hsuf : (∑ i : Fin (Lvec A k), if hiK A k ≤ i.val then (1 : ℕ) else 0) = loK A k := by
    have h := count_ge_one hhiL
    omega
  have htcases : tK A k = 0 ∨ tK A k = 1 := by unfold tK; split_ifs <;> simp
  rcases vK_cases A k with hv | hv
  · rw [if_pos hv]
    have hpt : ∀ i : Fin (Lvec A k), bit (uBit A k S b i.val) =
        (if tK A k = 0 then (if i.val < loK A k then 1 else 0) else (if hiK A k ≤ i.val then 1 else 0)) +
        (if loK A k ≤ i.val ∧ i.val < hiK A k then 1 else 0) -
        (if i = a then 1 - b.toNat else 0) := by
      intro i
      rw [uBit_val_v0 hv]
      have hia : i = a ↔ i.val = loK A k + (min k (A - 1) - S) := Fin.ext_iff
      simp only [hia]
      split_ifs <;> cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;> omega
    have hsub : (∑ i : Fin (Lvec A k), bit (uBit A k S b i.val)) +
        (∑ i : Fin (Lvec A k), if i = a then 1 - b.toNat else 0) =
        (∑ i : Fin (Lvec A k),
          ((if tK A k = 0 then (if i.val < loK A k then 1 else 0) else (if hiK A k ≤ i.val then 1 else 0)) +
           (if loK A k ≤ i.val ∧ i.val < hiK A k then 1 else 0))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpt i]
      have hle : (if i = a then 1 - b.toNat else 0) ≤
          (if tK A k = 0 then (if i.val < loK A k then 1 else 0) else (if hiK A k ≤ i.val then 1 else 0)) +
          (if loK A k ≤ i.val ∧ i.val < hiK A k then 1 else 0) := by
        by_cases hia : i = a
        · subst hia
          rw [if_pos rfl, if_pos (show loK A k ≤ a.val ∧ a.val < hiK A k by simp [a]; omega)]
          omega
        · rw [if_neg hia]; omega
      omega
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hsub
    have hb01 : b.toNat ≤ 1 := by cases b <;> decide
    rcases htcases with ht | ht
    · simp only [ht, eq_self_iff_true, ite_true] at hsub; rw [hpre, hblk] at hsub; omega
    · simp only [ht, one_ne_zero, ite_false] at hsub; rw [hsuf, hblk] at hsub; omega
  · rw [if_neg (by omega)]
    have hpt : ∀ i : Fin (Lvec A k), bit (uBit A k S b i.val) =
        (if tK A k = 0 then (if i.val < loK A k then 1 else 0) else (if hiK A k ≤ i.val then 1 else 0)) +
        (if i = a then 1 - b.toNat else 0) := by
      intro i
      rw [uBit_val_v2 hv]
      have hia : i = a ↔ i.val = loK A k + (min k (A - 1) - S) := Fin.ext_iff
      simp only [hia]
      split_ifs <;> cases b <;> (try simp only [Bool.toNat_false, Bool.toNat_true]) <;> omega
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Fintype.sum_ite_eq']
    rcases htcases with ht | ht
    · simp only [ht, eq_self_iff_true, ite_true]; rw [hpre]
    · simp only [ht, one_ne_zero, ite_false]; rw [hsuf]

private theorem parity_iff_of_count {A k : ℕ} {b : Bool} (hA : 2 ≤ A) (hk : k < 2 * A - 1)
    (cnt : ℕ) (hcnt : cnt = if vK A k = 0 then hiK A k - 1 + b.toNat else loK A k + (1 - b.toNat)) :
    (((cnt - loEncW A k) % 2 + (k + A) % 2) % 2 = 1) ↔ b = true := by
  rw [loEncW_eq hA hk, hcnt]
  rcases vK_cases A k with hv | hv
  · have hp : (k + A) % 2 = 0 := by
      by_contra hne; have := vK_eq_two (show (k + A) % 2 = 1 by omega); omega
    rw [if_pos hv, if_pos hv, hp]
    cases b <;> simp <;> omega
  · have hp : (k + A) % 2 = 1 := by
      by_contra hne; have := vK_eq_zero hne; omega
    rw [if_neg (by omega), if_neg (by omega), hp]
    cases b <;> simp <;> omega

private theorem pref_cast {w1 w2 : ℕ} (h : w1 = w2) (s : Fin w1 → ℕ) (j : ℕ) :
    pref (fun i : Fin w2 => s ⟨i.val, by omega⟩) j = pref s j := by
  subst h; rfl

private theorem realised_cast_w {w1 w2 v t : ℕ} (h : w1 = w2)
    {s : Fin w1 → ℕ} {tau : Fin v → ℕ} {u : Fin w1 → Bool}
    (hr : realisedMask (t := t) s tau u) :
    realisedMask (t := t) (fun i : Fin w2 => s ⟨i.val, by omega⟩) tau
      (fun i : Fin w2 => u ⟨i.val, by omega⟩) := by
  subst h; exact hr

private theorem realised_cast_v {w v1 v2 t : ℕ} (h : v1 = v2)
    {s : Fin w → ℕ} {tau : Fin v1 → ℕ} {u : Fin w → Bool}
    (hr : realisedMask (t := t) s tau u) :
    realisedMask (v := v2) (t := t) s (fun i : Fin v2 => tau ⟨i.val, by omega⟩) u := by
  subst h; exact hr

/-- Prefix identity for `t = 0`, `w = v`: same formula as `lemmaP_t0`. -/
private theorem lemmaP_t0_eq {v : ℕ} {s tau : Fin v → ℕ} {u : Fin v → Bool}
    (h : realisedMask (t := 0) s tau u) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ v - 1) :
    pref tau j + pref s (j + 1) + bit (u ⟨j, by omega⟩) = 2 * (j + 1) := by
  have htar := h.2.2.2.2.2
  have hs := h.1
  have hrow := h.2.2.1
  have hbit_le : ∀ i : Fin v, bit (u i) ≤ 2 - s i := by
    intro i
    by_cases hs2 : s i = 2
    · rw [h.2.2.2.2.1 i hs2]; simp [bit]
    · have := hs i; have := bit_le_one (u i); omega
  have hbit0 : bit (u ⟨0, by omega⟩) = 2 - s ⟨0, by omega⟩ := by
    have hr := hrow ⟨0, by omega⟩
    rw [if_neg (by unfold lowIn; simp), if_pos (by unfold upIn; simp; omega)] at hr
    omega
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have ht0 := targetOf_t0 s u (show 0 < v by omega)
      rw [htar, dif_pos (show 1 < v by omega)] at ht0
      rw [pref_one tau (by omega), pref_succ s (by omega), pref_one s (by omega), ht0, hbit0]
      have h1 := hbit_le ⟨1, by omega⟩
      have hs0 := hs ⟨0, by omega⟩
      have hs1 := hs ⟨1, by omega⟩
      have e : ∀ h : 1 < v, (⟨1, h⟩ : Fin v) = ⟨0 + 1, h⟩ := fun h => Fin.ext (by simp)
      rw [e] at ht0 h1
      have hs1' : s ⟨0 + 1, by omega⟩ ≤ 2 := hs ⟨0 + 1, by omega⟩
      have hs1eq : s ⟨1, by omega⟩ = s ⟨0 + 1, by omega⟩ :=
        congrArg s (Fin.ext rfl)
      rw [hs1eq]
      try omega
    · have ih' := ih (by omega) (by omega)
      have htj := targetOf_t0 s u (show j < v by omega)
      rw [htar, dif_pos (show j + 1 < v by omega)] at htj
      rw [pref_succ tau (by omega), pref_succ s (by omega), htj]
      have hjle := hbit_le ⟨j, by omega⟩
      have hj1le := hbit_le ⟨j + 1, by omega⟩
      have hsj := hs ⟨j, by omega⟩
      have hsj1 := hs ⟨j + 1, by omega⟩
      omega

private theorem step_range {A k S S' : ℕ} {u : Fin (Lvec A k) → Bool} (hA : 2 ≤ A)
    (hk : k < 2 * A - 1)
    (hSle : S ≤ min k (A - 1)) (hSlt : min k (A - 1) - S < nK A k)
    (hS'le : S' ≤ min (k + 1) (A - 1)) (hS'lt : min (k + 1) (A - 1) - S' < nK A (k + 1))
    (hreal : realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) S') u) :
    S' = S ∨ S' = S + 1 := by
  obtain ⟨htcases, ht0g, ht1g, hap, hhiL, hhi'L, hn, hn'⟩ := step_geom hA hk
  have hhi_def : hiK A k = loK A k + nK A k := rfl
  have hhi'_def : hiK A (k + 1) = loK A (k + 1) + nK A (k + 1) := rfl
  set lo := loK A k
  set hi := hiK A k
  set lo' := loK A (k + 1)
  set hi' := hiK A (k + 1)
  set a := lo + (min k (A - 1) - S)
  set a' := lo' + (min (k + 1) (A - 1) - S')
  have ha_def : a = lo + (min k (A - 1) - S) := rfl
  have ha'_def : a' = lo' + (min (k + 1) (A - 1) - S') := rfl
  have hlo_def : lo = loK A k := rfl
  have hlo'_def : lo' = loK A (k + 1) := rfl
  have hhi_def2 : hi = hiK A k := rfl
  have hhi'_def2 : hi' = hiK A (k + 1) := rfl
  have ha_ge : lo ≤ a := by omega
  have ha_lt : a < hi := by omega
  have ha'_ge : lo' ≤ a' := by omega
  have ha'_lt : a' < hi' := by omega
  have hvk' : vK A (k + 1) = 2 - vK A k := vK_succ
  have h1le := fun i => bit_le_one (u i)
  rcases htcases with ht | ht
  · have hreal0 : realisedMask (t := 0) (sigma (A := A) k S) (sigma (A := A) (k + 1) S') u := by
      rwa [ht] at hreal
    have hLge : Lvec A (k + 1) ≤ Lvec A k := by
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, -⟩ := (ht0g ht).1 hv; omega
      · obtain ⟨hLc, -⟩ := (ht0g ht).2 hv; omega
    have hP : ∀ (j) (_ : 1 ≤ j) (_ : j ≤ Lvec A (k + 1) - 1),
        pref (sigma (A := A) (k + 1) S') j + pref (sigma (A := A) k S) (j + 1) +
          bit (u ⟨j, by omega⟩) = 2 * (j + 1) := by
      intro j hj1 hj2
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, -⟩ := (ht0g ht).1 hv
        have hlp := lemmaP_t0 (realised_cast_w hL hreal0) hj1 hj2
        rwa [pref_cast hL] at hlp
      · obtain ⟨hLc, -⟩ := (ht0g ht).2 hv
        rcases hLc with hLeq | hLgt
        · have hlp := lemmaP_t0_eq (realised_cast_w hLeq.symm hreal0) hj1 hj2
          rwa [pref_cast hLeq.symm] at hlp
        · have hlp := lemmaP_t0 (realised_cast_w hLgt hreal0) hj1 hj2
          rwa [pref_cast hLgt] at hlp
    have hdiff : a' = a ∨ a' + 1 = a := by
      rcases vK_cases A k with hv | hv
      · obtain ⟨hL, hlo1, hlo', hhi', hhiLe⟩ := (ht0g ht).1 hv
        have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
        by_contra hcon
        rcases (by omega : a' + 1 < a ∨ a < a') with hlt | hgt
        · have hlp := hP (a - 1) (by omega) (by omega)
          have hps := sigma_pref_block_v0 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a - 1 + 1) (by omega) (by omega) ha_lt hhiL
          have hpt := sigma_pref_block_v2 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a - 1) (by omega) (by omega) hhi'L
          have hb := h1le ⟨a - 1, by omega⟩
          rw [hps, hpt] at hlp
          have hak : loK A k + (min k (A - 1) - S) = a := by omega
          have hak' : loK A (k + 1) + (min (k + 1) (A - 1) - S') = a' := by omega
          split_ifs at hlp <;> omega
        · have ha1Lt : a + 1 ≤ Lvec A (k + 1) - 1 := by omega
          have hlp := hP (a + 1) (by omega) ha1Lt
          have hps := sigma_pref_block_v0 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a + 1 + 1) (by omega) (by omega) ha_lt hhiL
          have hpt := sigma_pref_block_v2 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a + 1) (by omega) (by omega) hhi'L
          have hs0 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 0 := by
            rw [sigma_apply, hv]
            show (if a + 1 < lo then (1 : ℕ) else
              if a + 1 < hi then (if a + 1 = a then 1 else 0) else 1) = 0
            by_cases hahi : a + 1 < hi
            · rw [if_neg (by omega), if_pos hahi, if_neg (by omega)]
            · have hval1 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 1 := by
                rw [sigma_apply, hv]
                show (if a + 1 < lo then (1 : ℕ) else
                  if a + 1 < hi then (if a + 1 = a then 1 else 0) else 1) = 1
                rw [if_neg (by omega), if_neg hahi]
              have hble1 : bit (u ⟨a + 1, by omega⟩) ≤
                  2 - sigma (A := A) k S ⟨a + 1, by omega⟩ := by
                have h := h1le ⟨a + 1, by omega⟩
                by_cases hs2' : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2
                · rw [hs2']; have huf := hreal0.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2'
                  simp [huf, bit]
                · omega
              have hble1' : bit (u ⟨a + 1, by omega⟩) ≤ 1 := by omega
              have hrow1 := hreal0.2.2.1 ⟨a + 1, by omega⟩
              rw [hval1] at hrow1
              have hup1 : upIn (Lvec A (k + 1)) 0 (a + 1) := by unfold upIn; omega
              rw [if_pos hup1] at hrow1
              by_cases hlow1 : lowIn (Lvec A (k + 1)) 0 (a + 1)
              · rw [if_pos hlow1] at hrow1; omega
              · rw [if_neg hlow1] at hrow1; omega
          have hu1 : u ⟨a + 1, by omega⟩ = true := by
            apply hreal0.2.2.2.1 ⟨a + 1, by omega⟩ hs0
            unfold upIn
            have hval : ((⟨a + 1, by omega⟩ : Fin (Lvec A k)) : ℕ) = a + 1 := rfl
            have ha1Lt2 : a + 1 < Lvec A (k + 1) := by omega
            omega
          have hb1 : bit (u ⟨a + 1, by omega⟩) = 1 := by rw [hu1]; rfl
          rw [hps, hpt, hb1] at hlp
          split_ifs at hlp <;> omega
      · obtain ⟨hLc, hlo', hhi', hhiLe, _, _⟩ := (ht0g ht).2 hv
        have hv' : vK A (k + 1) = 0 := by rw [hvk', hv]
        by_contra hcon
        rcases (by omega : a' + 1 < a ∨ a < a') with hlt | hgt
        · have hlp := hP (a - 1) (by omega) (by omega)
          have hj2' : a - 1 + 1 ≤ hiK A k := by omega
          have hps := sigma_pref_block_v2 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a - 1 + 1) (by omega) hj2' hhiL
          have hj1' : loK A (k + 1) ≤ a - 1 := by
            have h1 : loK A (k + 1) = lo := by rw [← hlo'_def]; exact hlo'
            have h2 : lo ≤ a' := by omega
            omega
          have hj2'' : a - 1 ≤ hiK A (k + 1) := by
            have hh1 : hi' = hiK A (k + 1) := hhi'_def2
            have hh2 : hi - 1 ≤ hi' := by rw [hhi']; split_ifs <;> omega
            have hh3 : a < hi := ha_lt
            have hh4 : hi = hiK A k := hhi_def2
            omega
          have hpt := sigma_pref_block_v0 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a - 1) hj1' hj2'' ha'_lt hhi'L
          have hb := h1le ⟨a - 1, by omega⟩
          rw [hps, hpt] at hlp
          have hak : loK A k + (min k (A - 1) - S) = a := by omega
          have hak' : loK A (k + 1) + (min (k + 1) (A - 1) - S') = a' := by omega
          split_ifs at hlp <;> omega
        · have ha1Lt : a + 1 ≤ Lvec A (k + 1) - 1 := by omega
          have hlp := hP (a + 1) (by omega) ha1Lt
          have hj2h : a + 1 + 1 ≤ hiK A k := by
            have hh1 : hi' = hiK A (k + 1) := hhi'_def2
            have hh2 : hi' ≤ hi := by rw [hhi']; split_ifs <;> omega
            have hh3 : hi = hiK A k := hhi_def2
            omega
          have hps := sigma_pref_block_v2 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a + 1 + 1) (by omega) hj2h hhiL
          have hpt := sigma_pref_block_v0 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a + 1) (by omega) (by omega) ha'_lt hhi'L
          have hs2 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2 := by
            rw [sigma_apply, hv]
            show (if a + 1 < lo then (1 : ℕ) else
              if a + 1 < hi then (if a + 1 = a then 1 else 2) else 1) = 2
            by_cases hahi : a + 1 < hi
            · rw [if_neg (by omega), if_pos hahi, if_neg (by omega)]
            · exfalso
              have hval1 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 1 := by
                rw [sigma_apply, hv]
                show (if a + 1 < lo then (1 : ℕ) else
                  if a + 1 < hi then (if a + 1 = a then 1 else 2) else 1) = 1
                rw [if_neg (by omega), if_neg hahi]
              have hble1 : bit (u ⟨a + 1, by omega⟩) ≤
                  2 - sigma (A := A) k S ⟨a + 1, by omega⟩ := by
                have h := h1le ⟨a + 1, by omega⟩
                by_cases hs2'' : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2
                · rw [hs2'']; have huf := hreal0.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2''
                  simp [huf, bit]
                · omega
              omega
          have hu0 : u ⟨a + 1, by omega⟩ = false :=
            hreal0.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2
          have hb0 : bit (u ⟨a + 1, by omega⟩) = 0 := by rw [hu0]; rfl
          rw [hps, hpt, hb0] at hlp
          have hak : loK A k + (min k (A - 1) - S) = a := by omega
          have hak' : loK A (k + 1) + (min (k + 1) (A - 1) - S') = a' := by omega
          split_ifs at hlp <;> omega
    omega
  · obtain ⟨hL, h0g, h2g⟩ := ht1g ht
    have hreal1 : realisedMask (t := 1) (sigma (A := A) k S) (sigma (A := A) (k + 1) S') u := by
      rwa [ht] at hreal
    have hP : ∀ (j) (_ : 1 ≤ j) (_ : j ≤ Lvec A k),
        pref (sigma (A := A) (k + 1) S') j + pref (sigma (A := A) k S) j +
          bit (u ⟨j - 1, by omega⟩) = 2 * j := by
      intro j hj1 hj2
      have hlp := lemmaP_t1 (realised_cast_v hL hreal1) hj1 hj2
      rwa [pref_cast hL] at hlp
    have hdiff : a' = a + 1 ∨ a' = a := by
      rcases vK_cases A k with hv | hv
      · obtain ⟨hlo', hhi'⟩ := h0g hv
        have hv' : vK A (k + 1) = 2 := by rw [hvk', hv]
        by_contra hcon
        rcases (by omega : a' < a ∨ a + 1 < a') with hlt | hgt
        · have hlp := hP a (by omega) (by omega)
          have hps := sigma_pref_block_v0 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a) (by omega) (by omega) ha_lt hhiL
          have hpt := sigma_pref_block_v2 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a) (by omega) (by omega) hhi'L
          have hb := h1le ⟨a - 1, by omega⟩
          rw [hps, hpt] at hlp
          have hak : loK A k + (min k (A - 1) - S) = a := by omega
          have hak' : loK A (k + 1) + (min (k + 1) (A - 1) - S') = a' := by omega
          split_ifs at hlp <;> omega
        · have hlp := hP (a + 2) (by omega) (by omega)
          have hps := sigma_pref_block_v0 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a + 2) (by omega) (by omega) ha_lt hhiL
          have hpt := sigma_pref_block_v2 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a + 2) (by omega) (by omega) hhi'L
          have hs0 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 0 := by
            rw [sigma_apply, hv]
            show (if a + 1 < lo then (1 : ℕ) else
              if a + 1 < hi then (if a + 1 = a then 1 else 0) else 1) = 0
            by_cases hahi : a + 1 < hi
            · rw [if_neg (by omega), if_pos hahi, if_neg (by omega)]
            · exfalso
              have hval1 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 1 := by
                rw [sigma_apply, hv]
                show (if a + 1 < lo then (1 : ℕ) else
                  if a + 1 < hi then (if a + 1 = a then 1 else 0) else 1) = 1
                rw [if_neg (by omega), if_neg hahi]
              have hle : bit (u ⟨a + 1, by omega⟩) ≤ 2 - sigma (A := A) k S ⟨a + 1, by omega⟩ := by
                have h := h1le ⟨a + 1, by omega⟩
                by_cases hs2 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2
                · rw [hs2]; have := hreal1.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2; simp [this, bit]
                · omega
              omega
          have hu1 : u ⟨a + 1, by omega⟩ = true :=
            hreal1.2.2.2.1 ⟨a + 1, by omega⟩ hs0 (by unfold upIn; omega)
          have hb1 : bit (u ⟨a + 2 - 1, by omega⟩) = 1 := by
            have e : (⟨a + 2 - 1, by omega⟩ : Fin (Lvec A k)) = ⟨a + 1, by omega⟩ :=
              Fin.ext (show a + 2 - 1 = a + 1 by omega)
            rw [e, hu1]; rfl
          rw [hps, hpt, hb1] at hlp
          split_ifs at hlp <;> omega
      · obtain ⟨hlo', hhi', hlo1, hhiLt⟩ := h2g hv
        have hv' : vK A (k + 1) = 0 := by rw [hvk', hv]
        by_contra hcon
        rcases (by omega : a' < a ∨ a + 1 < a') with hlt | hgt
        · have hlp := hP a (by omega) (by omega)
          have hps := sigma_pref_block_v2 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a) (by omega) (by omega) hhiL
          have hpt := sigma_pref_block_v0 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a) (by omega) (by omega) ha'_lt hhi'L
          have hb := h1le ⟨a - 1, by omega⟩
          rw [hps, hpt] at hlp
          have hak : loK A k + (min k (A - 1) - S) = a := by omega
          have hak' : loK A (k + 1) + (min (k + 1) (A - 1) - S') = a' := by omega
          split_ifs at hlp <;> omega
        · have hlp := hP (a + 2) (by omega) (by omega)
          have hps := sigma_pref_block_v2 (S := S) (show 1 ≤ A by omega) (by omega) hv
            (j := a + 2) (by omega) (by omega) hhiL
          have hpt := sigma_pref_block_v0 (S := S') (show 1 ≤ A by omega) (by omega) hv'
            (j := a + 2) (by omega) (by omega) ha'_lt hhi'L
          have hs2 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2 := by
            rw [sigma_apply, hv]
            show (if a + 1 < lo then (1 : ℕ) else
              if a + 1 < hi then (if a + 1 = a then 1 else 2) else 1) = 2
            by_cases hahi : a + 1 < hi
            · rw [if_neg (by omega), if_pos hahi, if_neg (by omega)]
            · exfalso
              have hval1 : sigma (A := A) k S ⟨a + 1, by omega⟩ = 1 := by
                rw [sigma_apply, hv]
                show (if a + 1 < lo then (1 : ℕ) else
                  if a + 1 < hi then (if a + 1 = a then 1 else 2) else 1) = 1
                rw [if_neg (by omega), if_neg hahi]
              have hble1 : bit (u ⟨a + 1, by omega⟩) ≤
                  2 - sigma (A := A) k S ⟨a + 1, by omega⟩ := by
                have h := h1le ⟨a + 1, by omega⟩
                by_cases hs2' : sigma (A := A) k S ⟨a + 1, by omega⟩ = 2
                · rw [hs2']; have huf := hreal1.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2'
                  simp [huf, bit]
                · omega
              omega
          have hu0 : u ⟨a + 1, by omega⟩ = false :=
            hreal1.2.2.2.2.1 ⟨a + 1, by omega⟩ hs2
          have hb0 : bit (u ⟨a + 2 - 1, by omega⟩) = 0 := by
            have e : (⟨a + 2 - 1, by omega⟩ : Fin (Lvec A k)) = ⟨a + 1, by omega⟩ :=
              Fin.ext (show a + 2 - 1 = a + 1 by omega)
            rw [e, hu0]; rfl
          rw [hps, hpt, hb0] at hlp
          split_ifs at hlp <;> omega
    omega

private theorem realised_u_unique_step {A k : ℕ} {s : Fin (Lvec A k) → ℕ}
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

/-- Explicit `Nat` bitmask encoding `uBit` on even bits and `(2 - sigma - u)` on odd bits. -/
private def maskOfU (A k S : ℕ) (b : Bool) : ℕ :=
  Nat.ofBits fun j : Fin (2 * Lvec A k) =>
    let i := j.val / 2
    let u := uBit A k S b i
    if j.val % 2 = 0 then u
    else decide (sigma (A := A) k S ⟨i, by omega⟩ + bit u = 1)

theorem StepHyp_of_box (A : ℕ) (hA : 2 ≤ A) : StepHyp A := by
  intro k hk S S' u m hSle hSlt hS'le hS'lt hreal hu
  have hinc : S' = S ∨ S' = S + 1 := step_range hA hk hSle hSlt hS'le hS'lt hreal
  refine ⟨hinc, ?_⟩
  let b : Bool := decide (S' = S + 1)
  have hSb : S + b.toNat = S' := by
    rcases hinc with rfl | rfl <;> simp [b]
  have hreal_ex : realisedMask (t := tK A k) (sigma (A := A) k S) (sigma (A := A) (k + 1) S')
      (fun i => uBit A k S b i.val) := by
    rw [← hSb]
    exact uBit_realised hA hk hSle hSlt (by omega) (by omega)
  have hueq : u = fun i => uBit A k S b i.val :=
    realised_u_unique_step hA hk hreal hreal_ex
  have hmap : ((List.range (Lvec A k)).map fun i => m.testBit (2 * i)) =
      (List.range (Lvec A k)).map (uBit A k S b) := by
    apply List.map_congr_left
    intro i hi
    have hi' : i < Lvec A k := List.mem_range.mp hi
    have e1 := congrFun hu ⟨i, hi'⟩
    have e2 := congrFun hueq ⟨i, hi'⟩
    exact e1.symm.trans e2
  rw [hmap]
  have hpar := parity_iff_of_count (b := b) hA hk _ (count_uBit (b := b) hA hk hSlt)
  rw [hpar]
  simp [b]

theorem StepExHyp_of_box (A : ℕ) (hA : 2 ≤ A) : StepExHyp A := by
  intro k hk S b hSle hSlt hS'le hS'lt
  let m := maskOfU A k S b
  have hreal := uBit_realised (b := b) hA hk hSle hSlt hS'le hS'lt
  have heven : ∀ i (hi : i < Lvec A k), m.testBit (2 * i) = uBit A k S b i := by
    intro i hi
    have h := Nat.testBit_ofBits_lt
      (f := fun j : Fin (2 * Lvec A k) =>
        let q := j.val / 2
        let u := uBit A k S b q
        if j.val % 2 = 0 then u
        else decide (sigma (A := A) k S ⟨q, by omega⟩ + bit u = 1))
      (2 * i) (by omega)
    simpa [m, maskOfU, Nat.mul_div_right _ (by decide : 0 < 2)] using h
  have hodd : ∀ i (hi : i < Lvec A k),
      m.testBit (2 * i + 1) = decide (sigma (A := A) k S ⟨i, hi⟩ + bit (uBit A k S b i) = 1) := by
    intro i hi
    have h := Nat.testBit_ofBits_lt
      (f := fun j : Fin (2 * Lvec A k) =>
        let q := j.val / 2
        let u := uBit A k S b q
        if j.val % 2 = 0 then u
        else decide (sigma (A := A) k S ⟨q, by omega⟩ + bit u = 1))
      (2 * i + 1) (by omega)
    have hd : (2 * i + 1) / 2 = i := by omega
    have hm : (2 * i + 1) % 2 = 1 := by omega
    simpa [m, maskOfU, hd, hm] using h
  have hsum_row : ∀ i : Fin (Lvec A k),
      1 ≤ sigma (A := A) k S i + bit (uBit A k S b i.val) ∧
      sigma (A := A) k S i + bit (uBit A k S b i.val) ≤ 2 := by
    intro i
    have hsi := hreal.1 i
    have h1 : 1 ≤ sigma (A := A) k S i + bit (uBit A k S b i.val) := by
      by_cases hs0 : sigma (A := A) k S i = 0
      · have hup : upIn (Lvec A (k + 1)) (tK A k) i.val := by
          have hcap := hreal.2.1 i
          by_contra hnu
          rw [if_neg hnu] at hcap
          split_ifs at hcap <;> omega
        have hu1 := hreal.2.2.2.1 i hs0 hup
        have hu1' : uBit A k S b i.val = true := hu1
        rw [hu1']; simp [bit, hs0]
      · omega
    have h2 : sigma (A := A) k S i + bit (uBit A k S b i.val) ≤ 2 := by
      by_cases hs2 : sigma (A := A) k S i = 2
      · have hu0 := hreal.2.2.2.2.1 i hs2
        have hu0' : uBit A k S b i.val = false := hu0
        rw [hu0']; simp [bit, hs2]
      · have := bit_le_one (uBit A k S b i.val); omega
    exact ⟨h1, h2⟩
  have hrow : rowW (spec A k) (List.ofFn (sigma (A := A) k S)) m := by
    refine ⟨⟨Nat.ofBits_lt_two_pow _, ?_⟩, by simp [spec], ?_⟩
    · intro i hi s hs hbit
      have hiL : i < Lvec A k := hi
      have hreq := hreal.2.2.1 ⟨i, hiL⟩
      have hsr := hsum_row ⟨i, hiL⟩
      have hbb_val : ((⟨i, hiL⟩ : Fin (Lvec A k)) : ℕ) = i := rfl
      have hbb : bit (uBit A k S b i) =
          bit ((fun (j : Fin (Lvec A k)) => uBit A k S b j.val) (⟨i, hiL⟩ : Fin (Lvec A k))) := rfl
      have hble : bit (uBit A k S b i) ≤ 2 - sigma (A := A) k S ⟨i, hiL⟩ := by
        have h := uBit_le_need (A := A) (k := k) (S := S) (b := b) ⟨i, hiL⟩
        rwa [hbb_val] at h
      (try dsimp only at hreq)
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · rw [show 2 * i + 0 = 2 * i by omega, heven i hiL] at hbit
        have hup : upIn (Lvec A (k + 1)) (tK A k) i := by
          by_contra hnu
          rw [if_neg hnu] at hreq
          have hb1 : bit (uBit A k S b i) = 1 := by simp [bit, hbit]
          have hbb1 : bit (uBit A k S b i) = bit ((fun (j : Fin (Lvec A k)) => uBit A k S b j.val) (⟨i, hiL⟩ : Fin (Lvec A k))) := rfl
          split_ifs at hreq <;> omega
        unfold upIn at hup
        exact ⟨Nat.zero_le _, by simpa [spec] using hup⟩
      · rw [hodd i hiL] at hbit
        have heq1 : sigma (A := A) k S ⟨i, hiL⟩ + bit (uBit A k S b i) = 1 :=
          of_decide_eq_true hbit
        have hlow : lowIn (Lvec A (k + 1)) (tK A k) i := by
          by_contra hnl
          rw [if_neg hnl] at hreq
          have hb : bit (uBit A k S b i) ≤ 1 := bit_le_one _
          have hbb1 : bit (uBit A k S b i) = bit ((fun (j : Fin (Lvec A k)) => uBit A k S b j.val) (⟨i, hiL⟩ : Fin (Lvec A k))) := rfl
          have hbb2 : bit (uBit A k S b i) = bit (uBit A k S b ((⟨i, hiL⟩ : Fin (Lvec A k)) : ℕ)) := rfl
          (try dsimp only at hreq)
          by_cases hup : upIn (Lvec A (k + 1)) (tK A k) i
          · rw [if_pos hup] at hreq; omega
          · rw [if_neg hup] at hreq; omega
        unfold lowIn at hlow
        simp only [spec]
        omega
    · intro i hi
      simp only [spec] at hi ⊢
      have hi' : i < Lvec A k := hi
      rw [ofFn_getD _ i hi', outW, heven i hi', hodd i hi']
      have hsr := hsum_row ⟨i, hi'⟩
      have hb1 := bit_le_one (uBit A k S b i)
      have hσ2 := hreal.1 ⟨i, hi'⟩
      have hbv : bit (uBit A k S b i) = 0 ∨ bit (uBit A k S b i) = 1 := by omega
      have hval : ((⟨i, hi'⟩ : Fin (Lvec A k)) : ℕ) = i := rfl
      have hbb0 : bit (uBit A k S b i) = bit (uBit A k S b ((⟨i, hi'⟩ : Fin (Lvec A k)) : ℕ)) := rfl
      have hto : (uBit A k S b i).toNat = bit (uBit A k S b i) := by
        cases uBit A k S b i <;> rfl
      rcases hbv with hb | hb
      · have hd : (decide (sigma (A := A) k S ⟨i, hi'⟩ + bit (uBit A k S b i) = 1)).toNat =
            (2 - sigma (A := A) k S ⟨i, hi'⟩) - bit (uBit A k S b i) := by
          rw [hb]
          by_cases hσ : sigma (A := A) k S ⟨i, hi'⟩ = 1
          · simp [hσ]
          · have hσ0 : sigma (A := A) k S ⟨i, hi'⟩ = 0 ∨ sigma (A := A) k S ⟨i, hi'⟩ = 2 ∨
                sigma (A := A) k S ⟨i, hi'⟩ = 1 := by omega
            rcases hσ0 with h0 | h2 | h1
            · exfalso; omega
            · simp [h2]
            · exact absurd h1 hσ
        rw [hd]; omega
      · have hd : (decide (sigma (A := A) k S ⟨i, hi'⟩ + bit (uBit A k S b i) = 1)).toNat =
            (2 - sigma (A := A) k S ⟨i, hi'⟩) - bit (uBit A k S b i) := by
          rw [hb]
          by_cases hσ : sigma (A := A) k S ⟨i, hi'⟩ = 0
          · simp [hσ]
          · have hσ1 : sigma (A := A) k S ⟨i, hi'⟩ = 1 ∨ sigma (A := A) k S ⟨i, hi'⟩ = 2 := by omega
            rcases hσ1 with h1 | h2
            · simp [h1]
            · simp [h2]
        rw [hd]; omega
  have hnx : boxVecL (Lvec A (k + 1)) (nxW (spec A k) m) =
      sigma (A := A) (k + 1) (S + b.toNat) := by
    have hrm := rowW_realised_spec (A := A) hrow
    have hueq : (fun i : Fin (Lvec A k) => m.testBit (2 * i.val)) =
        (fun i => uBit A k S b i.val) := by
      funext i; exact heven i.val i.isLt
    rw [boxVecL_ofFn, hueq] at hrm
    exact hrm.2.2.2.2.2.symm.trans hreal.2.2.2.2.2
  have hmap : ((List.range (Lvec A k)).map fun i => m.testBit (2 * i)) =
      (List.range (Lvec A k)).map (uBit A k S b) := by
    apply List.map_congr_left
    intro i hi
    exact heven i (List.mem_range.mp hi)
  refine ⟨m, hrow, hnx, ?_⟩
  rw [hmap]
  exact parity_iff_of_count (b := b) hA hk _ (count_uBit (b := b) hA hk hSlt)

#print axioms StepHyp_of_box
#print axioms StepExHyp_of_box

end ConjAW
