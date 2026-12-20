import Proofs.ConjAW_BoxesHyp
import Proofs.ConjAW_StepHyp
import Proofs.ConjAW_BLetter

namespace ConjAW

/-- Two masks realising the same target from the same source with
    `t = 1` agree on every entry (prefix identity `lemmaP_t1`). -/
private theorem u_unique_t1 {w : ℕ} {s : Fin w → ℕ} {tau : Fin (w + 1) → ℕ}
    {u u' : Fin w → Bool}
    (h : realisedMask (v := w + 1) (t := 1) s tau u)
    (h' : realisedMask (v := w + 1) (t := 1) s tau u') :
    u = u' := by
  funext i
  have h1 := lemmaP_t1 h (show 1 ≤ i.val + 1 by omega) (show i.val + 1 ≤ w by omega)
  have h2 := lemmaP_t1 h' (show 1 ≤ i.val + 1 by omega) (show i.val + 1 ≤ w by omega)
  have ei : (⟨i.val + 1 - 1, by omega⟩ : Fin w) = i := Fin.eta _ _
  rw [ei] at h1 h2
  have e : bit (u i) = bit (u' i) := by omega
  cases hu : u i <;> cases hu' : u' i <;> simp_all [bit]

/-- Two masks realising the same target from the same source with
    `t = 0` and `w = v + 1` agree on every entry (prefix identity
    `lemmaP_t0` for interior rows, row equation at row `0`, total at
    the last row). -/
private theorem u_unique_t0_succ {v : ℕ} {s : Fin (v + 1) → ℕ} {tau : Fin v → ℕ}
    {u u' : Fin (v + 1) → Bool}
    (h : realisedMask (t := 0) s tau u) (h' : realisedMask (t := 0) s tau u') :
    u = u' := by
  by_cases hv0 : v = 0
  · subst hv0
    funext i
    have ei : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    rw [ei]
    have hr := h.2.2.1 ⟨0, by omega⟩
    have hr' := h'.2.2.1 ⟨0, by omega⟩
    rw [if_neg (by unfold lowIn; omega : ¬ lowIn 0 0 0),
      if_neg (by unfold upIn; omega : ¬ upIn 0 0 0)] at hr hr'
    simp only [add_zero] at hr hr'
    have hsle := h.1 ⟨0, by omega⟩
    have hs2 : s ⟨0, by omega⟩ = 2 := by omega
    have hf := h.2.2.2.2.1 ⟨0, by omega⟩ hs2
    have hf' := h'.2.2.2.2.1 ⟨0, by omega⟩ hs2
    rw [hf, hf']
  · funext i
    have hiv : i.val < v + 1 := i.isLt
    have hvpos : 0 < v := by omega
    by_cases hi0 : i.val = 0
    · have ei : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [ei]
      have hr := h.2.2.1 ⟨0, by omega⟩
      have hr' := h'.2.2.1 ⟨0, by omega⟩
      have hup : upIn v 0 0 := by unfold upIn; omega
      rw [if_neg (by unfold lowIn; omega : ¬ lowIn v 0 0), if_pos hup] at hr hr'
      have e : bit (u ⟨0, by omega⟩) = bit (u' ⟨0, by omega⟩) := by omega
      cases hu : u ⟨0, by omega⟩ <;> cases hu' : u' ⟨0, by omega⟩ <;>
        simp_all [bit] <;> omega
    · by_cases hilast : i.val = v
      · have ei : i = ⟨v, by omega⟩ := Fin.ext hilast
        rw [ei]
        have hr := h.2.2.1 ⟨v, by omega⟩
        have hr' := h'.2.2.1 ⟨v, by omega⟩
        have hsle := h.1 ⟨v, by omega⟩
        have hlow : lowIn v 0 v := by unfold lowIn; omega
        have hup : ¬ upIn v 0 v := by unfold upIn; omega
        rw [if_pos hlow, if_neg hup] at hr hr'
        simp only [add_zero] at hr hr'
        have e : bit (u ⟨v, by omega⟩) = bit (u' ⟨v, by omega⟩) := by
          by_cases hs2 : s ⟨v, by omega⟩ = 2
          · have hf := h.2.2.2.2.1 ⟨v, by omega⟩ hs2
            have hf' := h'.2.2.2.2.1 ⟨v, by omega⟩ hs2
            rw [hf, hf']
          · have hb1 := bit_le_one (u ⟨v, by omega⟩)
            have hb2 := bit_le_one (u' ⟨v, by omega⟩)
            omega
        cases hu : u ⟨v, by omega⟩ <;> cases hu' : u' ⟨v, by omega⟩ <;>
          simp_all [bit] <;> omega
      · have h1 := lemmaP_t0 h (show 1 ≤ i.val by omega) (show i.val ≤ v - 1 by omega)
        have h2 := lemmaP_t0 h' (show 1 ≤ i.val by omega) (show i.val ≤ v - 1 by omega)
        have ei : (⟨i.val, i.isLt⟩ : Fin (v + 1)) = i := Fin.eta _ _
        rw [ei] at h1 h2
        have e : bit (u i) = bit (u' i) := by omega
        cases hu : u i <;> cases hu' : u' i <;> simp_all [bit]

/-- Equal-length uniqueness for `t = 0` (statement form in
    `ConjAW_Local`). -/
private theorem u_unique_eq {v : ℕ} {s : Fin v → ℕ} {tau : Fin v → ℕ}
    {u u' : Fin v → Bool}
    (h : realisedMask (t := 0) s tau u) (h' : realisedMask (t := 0) s tau u') :
    u = u' :=
  realisedMask_u_unique_t0_eq h h'

/-- A mask is determined by its realization data and the source
    vector: equal even bits (unique `u`), equal odd bits (row sums),
    and no bits at or above `2 * w`. -/
private theorem mask_eq_of_realised {w v t : ℕ} {s : Fin w → ℕ} {tau : Fin v → ℕ}
    {m m' : ℕ}
    (hgeom : (t = 1 ∧ v = w + 1) ∨ (t = 0 ∧ w = v + 1) ∨ (t = 0 ∧ w = v))
    (h : realisedMask (t := t) s tau (fun i => m.testBit (2 * i.val)))
    (h' : realisedMask (t := t) s tau (fun i => m'.testBit (2 * i.val)))
    (hm : m < 2 ^ (2 * w)) (hm' : m' < 2 ^ (2 * w))
    (hrow : ∀ i : Fin w, s i + (m.testBit (2 * i.val)).toNat + (m.testBit (2 * i.val + 1)).toNat = 2)
    (hrow' : ∀ i : Fin w, s i + (m'.testBit (2 * i.val)).toNat + (m'.testBit (2 * i.val + 1)).toNat = 2) :
    m = m' := by
  have hu : (fun i : Fin w => m.testBit (2 * i.val)) = (fun i : Fin w => m'.testBit (2 * i.val)) := by
    rcases hgeom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact u_unique_t1 h h'
    · exact u_unique_t0_succ h h'
    · exact u_unique_eq h h'
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj2 : j < 2 * w
  · by_cases hpar : j % 2 = 0
    · have e := congrFun hu ⟨j / 2, by omega⟩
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
        congrFun hu ⟨j / 2, hje⟩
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

/-- The step geometry for `spec A k` gives one of the three shapes
    in `mask_eq_of_realised`. -/
private theorem spec_geom {A k : ℕ} (hA : 2 ≤ A) (hk : k < 2 * A - 1) :
    (tK A k = 1 ∧ Lvec A (k + 1) = Lvec A k + 1) ∨
    (tK A k = 0 ∧ Lvec A k = Lvec A (k + 1) + 1) ∨
    (tK A k = 0 ∧ Lvec A k = Lvec A (k + 1)) := by
  unfold tK
  by_cases h1 : Lvec A (k + 1) = Lvec A k + 1
  · exact Or.inl ⟨by rw [if_pos h1], h1⟩
  · have h2 : ¬ Lvec A (k + 1) = Lvec A k + 1 := h1
    have ht : (if Lvec A (k + 1) = Lvec A k + 1 then 1 else 0) = 0 := by
      rw [if_neg h2]
    rcases Lvec_eq A k with hk1 | hk1 <;> rcases Lvec_eq A (k + 1) with hk2 | hk2
    all_goals first
      | exact Or.inr (Or.inr ⟨ht, by omega⟩)
      | exact Or.inr (Or.inl ⟨ht, by omega⟩)

/-- `(G)` classification and decoding uniqueness for the `S` branch. -/
theorem G_classify_S_proved {A : ℕ} (hA : 2 ≤ A) {ms : List ℕ}
    (h : runW (shiftSpecsW A false) (onesW A) ms (onesW A)) :
    isS A (decListW A (shiftSpecsW A false) ms) ∧
      ∀ ms', runW (shiftSpecsW A false) (onesW A) ms' (onesW A) →
        decListW A (shiftSpecsW A false) ms' = decListW A (shiftSpecsW A false) ms →
        ms' = ms := by
  have hF := FwdRHyp_of_box A hA
  have hB := BwdCHyp_of_box A hA
  have hK := KHyp_of_box A hA
  have hStep := StepHyp_of_box A hA
  refine ⟨isS_decList_of hA hF hB hK hStep h, ?_⟩
  intro ms' h' hdec
  have hlen : ms.length = 2 * A - 1 := by
    have e := runW_lengthW _ _ _ _ h
    rwa [shiftSpecsW_false_length hA] at e
  have hlen' : ms'.length = 2 * A - 1 := by
    have e := runW_lengthW _ _ _ _ h'
    rwa [shiftSpecsW_false_length hA] at e
  apply List.ext_getElem
  · rw [hlen, hlen']
  · intro k hk1 hk2
    have hklt : k < 2 * A - 1 := by omega
    have hp : (shiftSpecsW A false)[k]? = some (spec A k) :=
      shiftSpecsW_false_get hA k hklt
    obtain ⟨S, -, -, hstate, hScount⟩ :=
      state_sigma_ind hA hF hB hK hStep h k (by omega)
    obtain ⟨S', -, -, hstate', hScount'⟩ :=
      state_sigma_ind hA hF hB hK hStep h' k (by omega)
    obtain ⟨S1, -, -, hstate1, -⟩ :=
      state_sigma_ind hA hF hB hK hStep h (k + 1) (by omega)
    obtain ⟨S1', -, -, hstate1', -⟩ :=
      state_sigma_ind hA hF hB hK hStep h' (k + 1) (by omega)
    have hdecCount : ((List.range k).map fun j => decodeBitW A j (shiftSpecsW A false) ms').count true =
        ((List.range k).map fun j => decodeBitW A j (shiftSpecsW A false) ms).count true := by
      have e1 : (List.range k).map (fun j => decodeBitW A j (shiftSpecsW A false) ms') =
          (decListW A (shiftSpecsW A false) ms').take k := by
        unfold decListW
        rw [← List.map_take]
        congr 1
        rw [List.take_range]; congr 1; omega
      have e2 : (List.range k).map (fun j => decodeBitW A j (shiftSpecsW A false) ms) =
          (decListW A (shiftSpecsW A false) ms).take k := by
        unfold decListW
        rw [← List.map_take]
        congr 1
        rw [List.take_range]; congr 1; omega
      rw [e1, e2, hdec]
    have hSeq : S' = S := by rw [hScount', hScount, hdecCount]
    have hget : ms'[k]? = some (ms'[k]?.getD 0) := by
      rw [List.getElem?_eq_getElem hk1]
      simp
    have hget2 : ms[k]? = some (ms[k]?.getD 0) := by
      rw [List.getElem?_eq_getElem hk2]
      simp
    obtain ⟨hrow', -⟩ := runW_stateSeq_get h' hp (m := ms'[k]?.getD 0) hget
    obtain ⟨hrow, -⟩ := runW_stateSeq_get h hp (m := ms[k]?.getD 0) hget2
    have hreal := rowW_realised_spec (A := A) hrow
    have hreal' := rowW_realised_spec (A := A) hrow'
    have hst : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) =
        boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms' k) := by
      rw [hstate, hstate', hSeq]
    have hst1 : boxVecL (Lvec A (k + 1)) (nxW (spec A k) (ms[k]?.getD 0)) =
        boxVecL (Lvec A (k + 1)) (nxW (spec A k) (ms'[k]?.getD 0)) := by
      have e1 := (runW_stateSeq_get h hp hget2).2
      have e2 := (runW_stateSeq_get h' hp hget).2
      have hdecCount1 : ((List.range (k + 1)).map fun j => decodeBitW A j (shiftSpecsW A false) ms').count true =
          ((List.range (k + 1)).map fun j => decodeBitW A j (shiftSpecsW A false) ms).count true := by
        have e1' : (List.range (k + 1)).map (fun j => decodeBitW A j (shiftSpecsW A false) ms') =
            (decListW A (shiftSpecsW A false) ms').take (k + 1) := by
          unfold decListW
          rw [← List.map_take]
          congr 1
          rw [List.take_range]; congr 1; omega
        have e2' : (List.range (k + 1)).map (fun j => decodeBitW A j (shiftSpecsW A false) ms) =
            (decListW A (shiftSpecsW A false) ms).take (k + 1) := by
          unfold decListW
          rw [← List.map_take]
          congr 1
          rw [List.take_range]; congr 1; omega
        rw [e1', e2', hdec]
      obtain ⟨S_next, -, -, hstate_next, hScount_next⟩ :=
        state_sigma_ind hA hF hB hK hStep h (k + 1) (by omega)
      obtain ⟨S_next', -, -, hstate_next', hScount_next'⟩ :=
        state_sigma_ind hA hF hB hK hStep h' (k + 1) (by omega)
      have hSeqNext : S_next' = S_next := by rw [hScount_next', hScount_next, hdecCount1]
      have e1s : boxVecL (Lvec A (k + 1))
          (stateSeqW (shiftSpecsW A false) (onesW A) ms (k + 1)) =
          sigma (A := A) (k + 1) S_next := hstate_next
      have e2s : boxVecL (Lvec A (k + 1))
          (stateSeqW (shiftSpecsW A false) (onesW A) ms' (k + 1)) =
          sigma (A := A) (k + 1) S_next' := hstate_next'
      rw [e1] at e1s
      rw [e2] at e2s
      rw [e1s, e2s, hSeqNext]
    rw [← hst] at hreal'
    rw [← hst1] at hreal'
    have hgeom := spec_geom hA hklt
    rcases hgeom with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
    · have h2 : Lvec A (k + 1) = Lvec A k + 1 := hv
      simp only [spec] at hreal hreal'
      have hje : (ms[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow.1.1
      have hje' : (ms'[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow'.1.1
      have hrowEq : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms k)[i.val]?.getD 0 := rfl
        omega
      have hrowEq' : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms'[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms'[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow'.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms' k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms' k)[i.val]?.getD 0 := rfl
        rw [← e2] at e
        rw [← hst] at e
        omega
      have heq := mask_eq_of_realised (Or.inl ⟨ht, h2⟩) hreal hreal' hje hje' hrowEq hrowEq'
      rw [show ms'[k] = ms'[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk1],
        show ms[k] = ms[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk2]]
      exact heq.symm
    · have h2 : Lvec A k = Lvec A (k + 1) + 1 := hv
      simp only [spec] at hreal hreal'
      have hje : (ms[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow.1.1
      have hje' : (ms'[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow'.1.1
      have hrowEq : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms k)[i.val]?.getD 0 := rfl
        omega
      have hrowEq' : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms'[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms'[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow'.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms' k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms' k)[i.val]?.getD 0 := rfl
        rw [← e2] at e
        rw [← hst] at e
        omega
      have heq := mask_eq_of_realised (Or.inr (Or.inl ⟨ht, h2⟩)) hreal hreal' hje hje' hrowEq hrowEq'
      rw [show ms'[k] = ms'[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk1],
        show ms[k] = ms[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk2]]
      exact heq.symm
    · have h2 : Lvec A k = Lvec A (k + 1) := hv
      simp only [spec] at hreal hreal'
      have hje : (ms[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow.1.1
      have hje' : (ms'[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow'.1.1
      have hrowEq : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms k)[i.val]?.getD 0 := rfl
        omega
      have hrowEq' : ∀ i : Fin (Lvec A k), boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms k) i +
          ((ms'[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms'[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e := hrow'.2.2 i.val i.isLt
        unfold outW at e
        have e2 : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A false) (onesW A) ms' k) i =
            (stateSeqW (shiftSpecsW A false) (onesW A) ms' k)[i.val]?.getD 0 := rfl
        rw [← e2] at e
        rw [← hst] at e
        omega
      have heq := mask_eq_of_realised (Or.inr (Or.inr ⟨ht, h2⟩)) hreal hreal' hje hje' hrowEq hrowEq'
      rw [show ms'[k] = ms'[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk1],
        show ms[k] = ms[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk2]]
      exact heq.symm

/-- Concatenating a one-step row with a tail run gives a run. -/
private theorem runW_cons {p : specAW} {ps : List specAW} {z : List ℕ} {m : ℕ}
    {ms : List ℕ} {y : List ℕ}
    (hrow : rowW p z m) (hrun : runW ps (nxW p m) ms y) :
    runW (p :: ps) z (m :: ms) y :=
  ⟨hrow, hrun⟩

/-- For a word `x` with length `2A-1` and `A-1` true bits, every
    prefix count stays in the legal `sigma` range. -/
private theorem prefix_count_legal {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x)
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
private theorem runW_append {ps₁ ps₂ : List specAW} {z ms₁ ms₂ y₁ y : List ℕ}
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

/-- `(G)` existence for the `S` branch: every `S` word is decoded
    from a mask list built step by step with `StepExHyp_of_box`. -/
theorem G_exists_S_proved {A : ℕ} (hA : 2 ≤ A) {x : Bits} (hx : isS A x) :
    ∃ ms, runW (shiftSpecsW A false) (onesW A) ms (onesW A) ∧
      decListW A (shiftSpecsW A false) ms = x := by
  have hEx := StepExHyp_of_box A hA
  have hlen := isS_length hx
  have key : ∀ k, k ≤ 2 * A - 1 →
      ∃ ms, ms.length = k ∧ ms ++ (List.replicate (2 * A - 1 - k) 0) ≠ [] ∧
        runW ((shiftSpecsW A false).take k) (onesW A) ms
          (List.ofFn (sigma (A := A) k ((x.take k).count true))) ∧
        ∀ j, j < k → decodeBitW A j (shiftSpecsW A false) ms = (x.take k)[j]?.getD false := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], rfl, ?_, ?_, by simp⟩
      · simp only [List.nil_append, List.ne_nil_iff_length_pos, List.length_replicate]
        omega
      show runW [] (onesW A) [] (List.ofFn (sigma (A := A) 0 ((x.take 0).count true)))
      have e1 : (x.take 0).count true = 0 := by simp
      rw [e1, sigma_zero_l hA, List.ofFn_const, ← cutWidthW_eq_Lvec0 hA]
      simp [runW, onesW]
    | succ k ih =>
      intro hk
      have hk' : k ≤ 2 * A - 1 := by omega
      obtain ⟨ms, hmslen, -, hrun, hdec⟩ := ih hk'
      have hklt : k < 2 * A - 1 := by omega
      have hS := prefix_count_legal hA hx k hk'
      have hS1 := prefix_count_legal hA hx (k + 1) hk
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
      obtain ⟨m, hrow, hnx, hpar⟩ := hEx k hklt S b hS.1 hS.2
        (by rw [← hSeq]; exact hS1.1) (by rw [← hSeq]; exact hS1.2)
      have hp : (shiftSpecsW A false)[k]? = some (spec A k) :=
        shiftSpecsW_false_get hA k hklt
      refine ⟨ms ++ [m], by rw [List.length_append, hmslen]; simp, by simp, ?_, ?_⟩
      · have htake : (shiftSpecsW A false).take (k + 1) =
            (shiftSpecsW A false).take k ++ [spec A k] := by
          have hkpos : k < (shiftSpecsW A false).length := by
            rw [shiftSpecsW_false_length hA]; exact hklt
          have e1 := List.take_succ_eq_append_getElem (l := shiftSpecsW A false) (i := k) hkpos
          have e2 : (shiftSpecsW A false)[k] = spec A k := by
            have h2 := hp
            rw [List.getElem?_eq_getElem hkpos] at h2
            exact Option.some.inj h2
          rw [e1, e2]
        rw [htake]
        have htail : runW [spec A k] (List.ofFn (sigma (A := A) k S)) [m]
            (List.ofFn (sigma (A := A) (k + 1) (S + b.toNat))) := by
          have e3 : nxW (spec A k) m = List.ofFn (sigma (A := A) (k + 1) (S + b.toNat)) := by
            have hlen2 : (nxW (spec A k) m).length = Lvec A (k + 1) := by simp [nxW, spec]
            have e4 : nxW (spec A k) m =
                List.ofFn (boxVecL (Lvec A (k + 1)) (nxW (spec A k) m)) := by
              apply List.ext_getElem
              · simp [hlen2]
              · intro i hi1 hi2
                simp only [List.getElem_ofFn, boxVecL]
                rw [List.getElem?_eq_getElem hi1]
                simp
            rw [e4, hnx]
          rw [← e3]
          exact runW_cons hrow (by simp [runW])
        have hrun2 := runW_append hrun htail
        rw [hSeq]
        exact hrun2
      · intro j hj
        by_cases hjk : j < k
        · have hjk2 : j < ms.length := by rw [hmslen]; exact hjk
          have e1 : decodeBitW A j (shiftSpecsW A false) (ms ++ [m]) =
              decodeBitW A j (shiftSpecsW A false) ms := by
            unfold decodeBitW
            rw [List.getElem?_append_left hjk2]
          have e3 : (x.take (k + 1))[j]?.getD false = (x.take k)[j]?.getD false := by
            have h2 : (x.take (k + 1))[j]? = (x.take k)[j]? := by
              rw [List.getElem?_take_of_lt (show j < k + 1 by omega),
                List.getElem?_take_of_lt hjk]
            rw [h2]
          rw [e1, hdec j hjk, e3]
        · have hjk2 : j = k := by omega
          have hm2 : (ms ++ [m])[k]? = some m := by
            rw [List.getElem?_append_right (by rw [hmslen])]
            simp [hmslen]
          have e1 : decodeBitW A k (shiftSpecsW A false) (ms ++ [m]) = true ↔ b = true := by
            rw [decodeBitW_iff_count hp, hm2]
            simp only [Option.getD_some]
            exact hpar
          have e3 : (x.take (k + 1))[k]?.getD false = b := by
            have h1 : (x.take (k + 1))[k]? = x[k]? := List.getElem?_take_of_succ
            rw [h1, hbdef]
          rw [hjk2]
          rw [e3]
          by_cases hb1 : b = true
          · rw [hb1]; exact e1.mpr hb1
          · have hb2 : b = false := by cases hb : b <;> simp_all
            rw [hb2]
            cases h2 : decodeBitW A k (shiftSpecsW A false) (ms ++ [m]) with
            | false => rfl
            | true => exact absurd (e1.mp h2) (fun h => by rw [h] at hb2; simp at hb2)
  obtain ⟨ms, hmslen, -, hrun, hdec⟩ := key (2 * A - 1) (le_refl _)
  refine ⟨ms, ?_, ?_⟩
  · have htake : (shiftSpecsW A false).take (2 * A - 1) = shiftSpecsW A false := by
      rw [List.take_of_length_le (by rw [shiftSpecsW_false_length hA])]
    have hSfinal : (x.take (2 * A - 1)).count true = A - 1 := by
      rw [List.take_of_length_le (by rw [hlen])]
      exact isS_count hx
    rw [htake, hSfinal] at hrun
    have e1 : List.ofFn (sigma (A := A) (2 * A - 1) (A - 1)) = onesW A := by
      rw [sigma_end_l hA, List.ofFn_const,
        show Lvec A (2 * A - 1) = Lvec A 0 from by
          have h := Lvec_symm A 0 (by omega)
          simpa using h,
        ← cutWidthW_eq_Lvec0 hA]
      rfl
    rwa [e1] at hrun
  · unfold decListW
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj1 hj2
      have hjk : j < 2 * A - 1 := by
        simp only [List.length_map, List.length_range] at hj1
        omega
      have e2 : ((List.range (2 * A - 1)).map fun k => decodeBitW A k (shiftSpecsW A false) ms)[j]? =
          some (decodeBitW A j (shiftSpecsW A false) ms) := by
        rw [List.getElem?_map, List.getElem?_range hjk]
        rfl
      have e1 := hdec j hjk
      have e3 : (x.take (2 * A - 1))[j]?.getD false = x[j]?.getD false := by
        have h1 : (x.take (2 * A - 1))[j]? = x[j]? := List.getElem?_take_of_lt hjk
        rw [h1]
      have e4 : ((List.range (2 * A - 1)).map fun k => decodeBitW A k (shiftSpecsW A false) ms)[j] =
          decodeBitW A j (shiftSpecsW A false) ms := by
        have h2 : ((List.range (2 * A - 1)).map fun k => decodeBitW A k (shiftSpecsW A false) ms)[j]? =
            some (((List.range (2 * A - 1)).map fun k => decodeBitW A k (shiftSpecsW A false) ms)[j]) :=
          List.getElem?_eq_getElem hj1
        rw [e2] at h2
        exact Option.some.inj h2.symm
      rw [e4, e1, e3, List.getElem?_eq_getElem hj2]
      simp

/-- The `true` (B) specification list has length `2A+1`. -/
private theorem shiftSpecsW_true_length {A : ℕ} (hA : 2 ≤ A) :
    (shiftSpecsW A true).length = 2 * A + 1 := by
  have h := shiftSpecs_length hA true
  simp only [↓reduceIte] at h
  unfold shiftSpecsW
  omega

/-- Item `k` of the `true` specification list is `TBspec A k`. -/
private theorem shiftSpecsW_true_get {A : ℕ} (hA : 2 ≤ A) (k : ℕ) (hk : k < 2 * A + 1) :
    (shiftSpecsW A true)[k]? = some (TBspec A k) := by
  unfold shiftSpecsW
  exact shiftSpecs_true_get_spec hA k hk

/-- Column height at the central B columns. -/
private theorem HB_central {A : ℕ} (hA : 2 ≤ A) :
    HB A A = A ∧ HB A (A + 1) = A ∧ HB A (A + 2) = Lvec A A := by
  refine ⟨?_, ?_, ?_⟩
  · unfold HB
    rw [if_pos (le_refl A), Lvec_self]
  · unfold HB
    rw [if_neg (by omega), show A + 1 - 2 = A - 1 by omega,
      Lvec_lt (by omega : A - 1 < A)]
    rw [if_neg (by omega : ¬(A - 1) % 2 = A % 2)]
  · unfold HB
    rw [if_neg (by omega : ¬ A + 2 ≤ A), show A + 2 - 2 = A by omega]

/-- Total degree at the middle column. -/
private theorem Qk_self_one {A : ℕ} (hA : 2 ≤ A) : Qk A A = 1 := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by
    unfold vK
    rw [if_neg (by omega)]
  unfold Qk
  rw [hn, hv, Lvec_self]
  simp

/-- `sigma A 0` is the B-letter top vector. -/
private theorem sigma_A_zero {A : ℕ} (hA : 2 ≤ A) :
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
private theorem sigma_A_end {A : ℕ} (hA : 2 ≤ A) :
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

/-- Shifting the state sequence: states after `k` steps in the full
    run agree with states of the dropped run. -/
private theorem stateSeqW_add {ps : List specAW} {z ms : List ℕ} (k j : ℕ) :
    stateSeqW ps z ms (k + j) =
      stateSeqW (ps.drop k) (stateSeqW ps z ms k) (ms.drop k) j := by
  induction k generalizing ps z ms with
  | zero =>
    simp only [Nat.zero_add, List.drop_zero, stateSeqW_zero]
  | succ k ih =>
    have e1 : stateSeqW ps z ms (k + 1 + j) =
        stateSeqW (ps.drop 1) (nxW (ps[0]?.getD (0, 0, 0)) (ms[0]?.getD 0)) (ms.drop 1) (k + j) := by
      have e : k + 1 + j = (k + j) + 1 := by omega
      rw [e]
      rfl
    have e2 : ps.drop (k + 1) = (ps.drop 1).drop k := by
      have e : (ps.drop 1).drop k = ps.drop (1 + k) := List.drop_drop ..
      rw [e]
      congr 1
      omega
    have e3 : ms.drop (k + 1) = (ms.drop 1).drop k := by
      have e : (ms.drop 1).drop k = ms.drop (1 + k) := List.drop_drop ..
      rw [e]
      congr 1
      omega
    have e4 : stateSeqW ps z ms (k + 1) =
        stateSeqW (ps.drop 1) (nxW (ps[0]?.getD (0, 0, 0)) (ms[0]?.getD 0)) (ms.drop 1) k := rfl
    rw [e1, ih, e2, e3, e4]

/-- A mask built from a realized upper-edge choice: even bits are
    `u`, odd bits are `decide (s i + bit (u i) = 1)`. -/
private def maskOf {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) : ℕ :=
  Nat.ofBits fun j : Fin (2 * w) =>
    let i := j.val / 2
    if j.val % 2 = 0 then u ⟨i, by omega⟩
    else decide (s ⟨i, by omega⟩ + bit (u ⟨i, by omega⟩) = 1)

/-- Even bits of `maskOf` recover `u`. -/
private theorem maskOf_even {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool)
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
private theorem maskOf_odd {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool)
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
private theorem maskOf_lt {w : ℕ} (s : Fin w → ℕ) (u : Fin w → Bool) :
    maskOf s u < 2 ^ (2 * w) :=
  Nat.ofBits_lt_two_pow _

/-- From a realized mask to a `rowW`: the reverse of
    `rowW_realised_l`, for explicit `p = (w, v, t)`. -/
private theorem rowW_of_realised {w v t : ℕ} {s : Fin w → ℕ} {tau : Fin v → ℕ}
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
private theorem mask_eq_of_even_bits {w : ℕ} {s : Fin w → ℕ} {m m' : ℕ}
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

/-- `sigma A S = top` forces `S = 0` (read off at row `A-1`). -/
private theorem sigma_A_S_of_top {A S : ℕ} (hA : 2 ≤ A) (hS : S ≤ A - 1)
    (h : sigma (A := A) A S = BLetter.top) : S = 0 := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by unfold vK; rw [if_neg (by omega)]
  have hL : Lvec A A = A := Lvec_self A
  have hlo : loK A A = 0 := by
    have h2 : 2 * loK A A + nK A A = Lvec A A :=
      two_loK_add_nK (by omega) (by omega)
    rw [hn, hL] at h2
    omega
  have hhi : hiK A A = A := by unfold hiK; rw [hn, hlo]; simp
  have hmin : min A (A - 1) = A - 1 := by omega
  have heq := congrFun h ⟨A - 1, by rw [hL]; omega⟩
  rw [sigma_apply, hlo, hhi, hv, hmin] at heq
  unfold BLetter.top at heq
  rw [if_neg (by omega : ¬ A - 1 < 0), if_pos (by omega : A - 1 < A)] at heq
  rw [if_pos (show A - 1 + 1 = Lvec A A from by rw [hL]; omega)] at heq
  by_cases hc : A - 1 = 0 + (A - 1 - S)
  · omega
  · rw [if_neg hc] at heq
    omega

/-- `sigma A S = bot` forces `S = A - 1` (read off at row `0`). -/
private theorem sigma_A_S_of_bot {A S : ℕ} (hA : 2 ≤ A) (hS : S ≤ A - 1)
    (h : sigma (A := A) A S = BLetter.bot) : S = A - 1 := by
  have hn : nK A A = A := nK_self (by omega)
  have hv : vK A A = 0 := by unfold vK; rw [if_neg (by omega)]
  have hL : Lvec A A = A := Lvec_self A
  have hlo : loK A A = 0 := by
    have h2 : 2 * loK A A + nK A A = Lvec A A :=
      two_loK_add_nK (by omega) (by omega)
    rw [hn, hL] at h2
    omega
  have hhi : hiK A A = A := by unfold hiK; rw [hn, hlo]; simp
  have hmin : min A (A - 1) = A - 1 := by omega
  have heq := congrFun h ⟨0, by rw [hL]; omega⟩
  rw [sigma_apply, hlo, hhi, hv, hmin] at heq
  unfold BLetter.bot at heq
  rw [if_neg (by omega : ¬ (0:ℕ) < 0), if_pos (by omega : (0:ℕ) < A)] at heq
  rw [if_pos rfl] at heq
  by_cases hc : (0:ℕ) = 0 + (A - 1 - S)
  · omega
  · rw [if_neg hc] at heq
    omega

/-- Forward `InBoxR` propagation along the left B segment. -/
private theorem stateB_inBoxR_left (hA : 2 ≤ A) (hF : FwdRHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ A) :
    InBoxR A k (boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms k)) := by
  induction k with
  | zero =>
    rw [stateSeqW_zero, boxVec_onesW hA]
    exact inBoxR_zero hA
  | succ k ih =>
    have hk' : k ≤ A := by omega
    have hklt : k < A := by omega
    have ihk := ih hk'
    have hp : (shiftSpecsW A true)[k]? = some (spec A k) := by
      rw [shiftSpecsW_true_get hA k (by omega), TBspec_lt hklt]
    have hms : ms[k]? = some (ms[k]?.getD 0) := by
      have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
      have hpos : k < ms.length := by
        rw [hlen, shiftSpecsW_true_length hA]; omega
      rw [List.getElem?_eq_getElem hpos]
      simp
    obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
    have hreal := rowW_realised_spec (A := A) hrowk
    rw [← hnext] at hreal
    exact hF k (by omega) _ _ _ hreal ihk


/-- `pref` only sees entry values, so it transfers across an equality
    of the index size. -/
private theorem pref_cast {n m : ℕ} (h : n = m) (s : Fin n → ℕ) (t : Fin m → ℕ)
    (hst : ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → s i = t j) (j : ℕ) :
    pref s j = pref t j := by
  unfold pref
  apply Finset.sum_bij (fun i _ => (⟨i.val, by rw [← h]; exact i.isLt⟩ : Fin m))
  · intro a _
    exact Finset.mem_univ _
  · intro a₁ _ a₂ _ hab
    exact Fin.ext (Fin.mk.injEq .. |>.mp hab)
  · intro b _
    refine ⟨⟨b.val, by rw [h]; exact b.isLt⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro a _
    rw [hst a (⟨a.val, by rw [← h]; exact a.isLt⟩ : Fin m) rfl]

/-- Central B steps are pinned by `BLetter.central_unique`: the states
    at columns `A`, `A+1`, `A+2` are `top`, `mid`, `bot`. -/
private theorem central_states (hA : 2 ≤ A) (hF : FwdRHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A)) :
    boxVecL (Lvec A A) (stateSeqW (shiftSpecsW A true) (onesW A) ms A) = BLetter.top ∧
    boxVecL (Lvec A A) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1)) = BLetter.mid ∧
    boxVecL (Lvec A A) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2)) = BLetter.bot ∧
    (fun i : Fin (Lvec A A) => (ms[A]?.getD 0).testBit (2 * i.val)) = BLetter.chain ∧
    (fun i : Fin (Lvec A A) => (ms[A + 1]?.getD 0).testBit (2 * i.val)) = BLetter.single := by
  have hL : Lvec A A = A := Lvec_self A
  have hR := stateB_inBoxR_left hA hF h A (le_refl A)
  have hpref : pref (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms A)) A = 1 := by
    have h1 := hR.1
    rw [Qk_self_one hA] at h1
    have h2 : pref (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms A)) (Lvec A A) = 1 := by
      have hpc := pref_cast hL (boxVecL (Lvec A A) (stateSeqW (shiftSpecsW A true) (onesW A) ms A))
        (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms A)) (fun i j hij => by
          unfold boxVecL
          rw [hij]) (Lvec A A)
      rw [← hpc]
      exact h1
    rwa [hL] at h2
  have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
  have hpA : (shiftSpecsW A true)[A]? = some (TBspec A A) :=
    shiftSpecsW_true_get hA A (by omega)
  have hpA1 : (shiftSpecsW A true)[A + 1]? = some (TBspec A (A + 1)) :=
    shiftSpecsW_true_get hA (A + 1) (by omega)
  have hmsA : ms[A]? = some (ms[A]?.getD 0) := by
    have hpos : A < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
    rw [List.getElem?_eq_getElem hpos]; simp
  have hmsA1 : ms[A + 1]? = some (ms[A + 1]?.getD 0) := by
    have hpos : A + 1 < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
    rw [List.getElem?_eq_getElem hpos]; simp
  obtain ⟨hrowA, hnextA⟩ := runW_stateSeq_get h hpA hmsA
  obtain ⟨hrowA1, hnextA1⟩ := runW_stateSeq_get h hpA1 hmsA1
  have hcen := TBspec_center (A := A) (by omega)
  rw [hcen.1] at hrowA
  rw [hcen.2] at hrowA1
  have hrealA := rowW_realised_l hrowA
  rw [hcen.1] at hnextA
  rw [← hnextA] at hrealA
  have hrealA1 := rowW_realised_l hrowA1
  rw [hcen.2] at hnextA1
  rw [← hnextA1] at hrealA1
  have hL' : ((A, A, 1) : specAW).1 = Lvec A A := by simp [hL]
  have hL'' : ((A, A, 1) : specAW).2.1 = Lvec A A := by simp [hL]
  have hL''' : ((A, A, 0) : specAW).1 = Lvec A A := by simp [hL]
  have hL'''' : ((A, A, 0) : specAW).2.1 = Lvec A A := by simp [hL]
  have hcu := BLetter.central_unique (A := A) hA hpref (show
      realisedMask (t := 1) (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms A))
        (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1)))
        (fun i : Fin A => (ms[A]?.getD 0).testBit (2 * i.val)) from hrealA) (show
      realisedMask (t := 0) (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1)))
        (boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1 + 1)))
        (fun i : Fin A => (ms[A + 1]?.getD 0).testBit (2 * i.val)) from hrealA1)
  obtain ⟨hs_top, hu_chain, hz_mid, hv_single, hy_bot⟩ := hcu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact hs_top
  · rw [hL]
    exact hz_mid
  · rw [hL]
    exact hy_bot
  · funext i
    have e := congrFun hu_chain ⟨i.val, by have hi := i.isLt; omega⟩
    unfold BLetter.chain at e ⊢
    simp only [Fin.val_mk] at e
    split_ifs at e ⊢ <;> first | exact e | (exfalso; omega)
  · funext i
    have e := congrFun hv_single ⟨i.val, by have hi := i.isLt; omega⟩
    unfold BLetter.single at e ⊢
    exact e

/-- Backward `InBoxC` propagation along the left B segment, starting
    from `top` at column `A`. -/
private theorem stateB_inBoxC_left (hA : 2 ≤ A) (hB : BwdCHyp A) (hF : FwdRHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ A) :
    InBoxC A k (boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms k)) := by
  have htop : boxVecL (Lvec A A) (stateSeqW (shiftSpecsW A true) (onesW A) ms A) =
      BLetter.top := (central_states hA hF h).1
  have htopC : InBoxC A A (@BLetter.top (Lvec A A)) := by
    have hb := (sigma_both_mirror hA (by omega) (le_refl A)
      (show (0:ℕ) ≤ min A (A - 1) by omega)
      (show min A (A - 1) - 0 < nK A A by
        rw [nK_self (by omega)]; omega)).2
    rw [sigma_A_zero hA] at hb
    exact hb
  have key : ∀ j, j ≤ A →
      InBoxC A (A - j)
        (boxVecL (Lvec A (A - j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A - j))) := by
    intro j hj
    induction j with
    | zero =>
      have hN : A - 0 = A := by omega
      rw [hN, htop]
      exact htopC
    | succ j ih =>
      have hih := ih (by omega)
      have hkj : A - (j + 1) + 1 = A - j := by omega
      have hklt : A - (j + 1) < A := by omega
      have hih' : InBoxC A (A - (j + 1) + 1)
          (boxVecL (Lvec A (A - (j + 1) + 1))
            (stateSeqW (shiftSpecsW A true) (onesW A) ms (A - (j + 1) + 1))) := by
        rwa [hkj]
      have hp : (shiftSpecsW A true)[A - (j + 1)]? = some (spec A (A - (j + 1))) := by
        rw [shiftSpecsW_true_get hA (A - (j + 1)) (by omega), TBspec_lt hklt]
      have hms : ms[A - (j + 1)]? = some (ms[A - (j + 1)]?.getD 0) := by
        have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
        have hpos : A - (j + 1) < ms.length := by
          rw [hlen, shiftSpecsW_true_length hA]; omega
        rw [List.getElem?_eq_getElem hpos]; simp
      obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
      have hreal := rowW_realised_spec (A := A) hrowk
      rw [← hnext] at hreal
      exact hB (A - (j + 1)) (by omega) _ _ _ hreal hih'
  have := key (A - k) (by omega)
  rwa [show A - (A - k) = k by omega] at this


/-- Entries of a successor state are at most 2 (left B segment). -/
private theorem stateB_le_two_left (hA : 2 ≤ A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ A) (hkpos : 0 < k) (i : Fin (Lvec A k)) :
    boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms k) i ≤ 2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hklt : k' < A := by omega
  have hp : (shiftSpecsW A true)[k']? = some (spec A k') := by
    rw [shiftSpecsW_true_get hA k' (by omega), TBspec_lt hklt]
  have hms : ms[k']? = some (ms[k']?.getD 0) := by
    have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
    have hpos : k' < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
    rw [List.getElem?_eq_getElem hpos]; simp
  obtain ⟨_, hnx⟩ := runW_stateSeq_get h hp hms
  unfold boxVecL
  rw [hnx]
  have hi : i.val < (spec A k').2.1 := i.isLt
  rw [nxW_getD_l hi]
  exact inFW_le_two_all _ _ _

/-- Left B segment states are `sigma k 0`, by backward induction from
    column `A` where the state is `top = sigma A 0`. -/
private theorem stateB_left_sigma_zero (hA : 2 ≤ A) (hF : FwdRHyp A) (hB : BwdCHyp A)
    (hK : KHyp A) (hStep : StepHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (k : ℕ) (hk : k ≤ A) :
    boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms k) = sigma (A := A) k 0 := by
  have key : ∀ j, j ≤ A →
      boxVecL (Lvec A (A - j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A - j)) =
        sigma (A := A) (A - j) 0 := by
    intro j hj
    induction j with
    | zero =>
      have hN : A - 0 = A := by omega
      rw [hN, (central_states hA hF h).1, sigma_A_zero hA]
    | succ j ih =>
      have hih := ih (by omega)
      have hkj : A - (j + 1) + 1 = A - j := by omega
      have hklt : A - (j + 1) < A := by omega
      -- sigma parameter at column (A-(j+1)) from KHyp
      have hsle : ∀ i : Fin (Lvec A (A - (j + 1))),
          boxVecL (Lvec A (A - (j + 1)))
            (stateSeqW (shiftSpecsW A true) (onesW A) ms (A - (j + 1))) i ≤ 2 := by
        intro i
        by_cases hz : A - (j + 1) = 0
        · have hst : stateSeqW (shiftSpecsW A true) (onesW A) ms (A - (j + 1)) = onesW A := by
            rw [hz]
            exact stateSeqW_zero _ _ _
          unfold boxVecL
          rw [hst]
          have hi := i.isLt
          have hEq : cutWidthW A = Lvec A 0 := cutWidthW_eq_Lvec0 hA
          rw [onesW, List.getElem?_replicate_of_lt]
          · rw [Option.getD_some]
            omega
          · have hL0 : Lvec A (A - (j + 1)) = Lvec A 0 := by rw [hz]
            omega
        · exact stateB_le_two_left hA h (A - (j + 1)) (by omega) (by omega) i
      obtain ⟨S, hSle, hSlt, hsig⟩ := (hK (A - (j + 1)) (by omega) _ hsle).mp
        ⟨stateB_inBoxR_left hA hF h _ (by omega), stateB_inBoxC_left hA hB hF h _ (by omega)⟩
      -- step realisedMask from S to sigma (A-(j+1)+1) 0
      have hp : (shiftSpecsW A true)[A - (j + 1)]? = some (spec A (A - (j + 1))) := by
        rw [shiftSpecsW_true_get hA (A - (j + 1)) (by omega), TBspec_lt hklt]
      have hms : ms[A - (j + 1)]? = some (ms[A - (j + 1)]?.getD 0) := by
        have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
        have hpos : A - (j + 1) < ms.length := by
          rw [hlen, shiftSpecsW_true_length hA]; omega
        rw [List.getElem?_eq_getElem hpos]; simp
      obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
      have hreal := rowW_realised_spec (A := A) hrowk
      rw [hsig, ← hnext, hkj, hih, ← hkj] at hreal
      have hstep := hStep (A - (j + 1)) (by omega) S 0
        (fun i : Fin (Lvec A (A - (j + 1))) =>
          (ms[A - (j + 1)]?.getD 0).testBit (2 * i.val))
        (ms[A - (j + 1)]?.getD 0)
        hSle hSlt (by omega) (by
          by_cases hAN : A - (j + 1) + 1 = A
          · rw [hAN, nK_self (by omega)]; omega
          · rw [nK_lt (by omega) (by omega)]; omega) hreal rfl
      have hinc := hstep.1
      have hz2 : S = 0 := by omega
      rw [hsig, hz2]
  have := key (A - k) (by omega)
  rwa [show A - (A - k) = k by omega] at this

/-- Entries of a successor state are at most 2 (right B segment). -/
private theorem stateB_le_two_right (hA : 2 ≤ A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (j : ℕ) (hj : j ≤ A - 1) (hjpos : 0 < j) (i : Fin (Lvec A (A + j))) :
    boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j)) i ≤ 2 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have htb : TBspec A (A + 2 + j') = spec A (A + j') := by
    have h1 := TBspec_ge (A := A) (k := A + 2 + j') (by omega)
    rwa [show A + 2 + j' - 2 = A + j' by omega] at h1
  have hp : (shiftSpecsW A true)[A + 2 + j']? = some (spec A (A + j')) := by
    rw [shiftSpecsW_true_get hA (A + 2 + j') (by omega), htb]
  have hms : ms[A + 2 + j']? = some (ms[A + 2 + j']?.getD 0) := by
    have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
    have hpos : A + 2 + j' < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
    rw [List.getElem?_eq_getElem hpos]; simp
  obtain ⟨_, hnx⟩ := runW_stateSeq_get h hp hms
  unfold boxVecL
  rw [show A + 2 + (j' + 1) = A + 2 + j' + 1 from by omega, hnx]
  have hi : i.val < (spec A (A + j')).2.1 := i.isLt
  rw [nxW_getD_l hi]
  exact inFW_le_two_all _ _ _

/-- Forward `InBoxR` along the right B segment, starting from `bot`. -/
private theorem stateB_inBoxR_right (hA : 2 ≤ A) (hF : FwdRHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (j : ℕ) (hj : j ≤ A - 1) :
    InBoxR A (A + j)
      (boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j))) := by
  induction j with
  | zero =>
    have hbotC := (central_states hA hF h).2.2.1
    have hb := (sigma_both_mirror hA (by omega) (le_refl A)
      (show A - 1 ≤ min A (A - 1) by omega)
      (show min A (A - 1) - (A - 1) < nK A A by
        rw [nK_self (by omega)]; omega)).1
    rw [sigma_A_end hA] at hb
    have e : A + 2 + 0 = A + 2 := by omega
    rw [show A + 0 = A by omega, e, hbotC]
    exact hb
  | succ j ih =>
    have hih := ih (by omega)
    have htb : TBspec A (A + 2 + j) = spec A (A + j) := by
      have h1 := TBspec_ge (A := A) (k := A + 2 + j) (by omega)
      rwa [show A + 2 + j - 2 = A + j by omega] at h1
    have hp : (shiftSpecsW A true)[A + 2 + j]? = some (spec A (A + j)) := by
      rw [shiftSpecsW_true_get hA (A + 2 + j) (by omega), htb]
    have hms : ms[A + 2 + j]? = some (ms[A + 2 + j]?.getD 0) := by
      have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
      have hpos : A + 2 + j < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
      rw [List.getElem?_eq_getElem hpos]; simp
    obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
    have hreal := rowW_realised_spec (A := A) hrowk
    rw [show A + 2 + (j + 1) = A + 2 + j + 1 from by omega, hnext]
    exact hF (A + j) (by omega) _ _ _ hreal hih

/-- Backward `InBoxC` along the right B segment, starting from the end. -/
private theorem stateB_inBoxC_right (hA : 2 ≤ A) (hB : BwdCHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (j : ℕ) (hj : j ≤ A - 1) :
    InBoxC A (A + j)
      (boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j))) := by
  have key : ∀ d, d ≤ A - 1 →
      InBoxC A ((2 * A - 1) - d)
        (boxVecL (Lvec A ((2 * A - 1) - d))
          (stateSeqW (shiftSpecsW A true) (onesW A) ms ((2 * A - 1) - d + 2))) := by
    intro d hd
    induction d with
    | zero =>
      have hN : (2 * A - 1) - 0 = 2 * A - 1 := by omega
      have hfin : stateSeqW (shiftSpecsW A true) (onesW A) ms (2 * A + 1) = onesW A := by
        have e := stateSeqW_end h
        rwa [shiftSpecsW_true_length hA] at e
      rw [hN]
      have e2 : (2 * A - 1) + 2 = 2 * A + 1 := by omega
      rw [e2, hfin, boxVec_onesW_end hA]
      exact inBoxC_end hA
    | succ d ih =>
      have hih := ih (by omega)
      have hkj : (2 * A - 1) - (d + 1) + 1 = (2 * A - 1) - d := by omega
      have hbi : (2 * A - 1) - (d + 1) + 2 + 1 = (2 * A - 1) - d + 2 := by omega
      have hih' : InBoxC A ((2 * A - 1) - (d + 1) + 1)
          (boxVecL (Lvec A ((2 * A - 1) - (d + 1) + 1))
            (stateSeqW (shiftSpecsW A true) (onesW A) ms ((2 * A - 1) - (d + 1) + 1 + 2))) := by
        convert hih using 2 <;> first | omega | (congr 1 <;> omega) | congr 1
      have htb : TBspec A ((2 * A - 1) - (d + 1) + 2) = spec A ((2 * A - 1) - (d + 1)) := by
        have h1 := TBspec_ge (A := A) (k := (2 * A - 1) - (d + 1) + 2) (by omega)
        rwa [show (2 * A - 1) - (d + 1) + 2 - 2 = (2 * A - 1) - (d + 1) by omega] at h1
      have hp : (shiftSpecsW A true)[(2 * A - 1) - (d + 1) + 2]?
          = some (spec A ((2 * A - 1) - (d + 1))) := by
        rw [shiftSpecsW_true_get hA _ (by omega), htb]
      have hms : ms[(2 * A - 1) - (d + 1) + 2]? =
          some (ms[(2 * A - 1) - (d + 1) + 2]?.getD 0) := by
        have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
        have hpos : (2 * A - 1) - (d + 1) + 2 < ms.length := by
          rw [hlen, shiftSpecsW_true_length hA]; omega
        rw [List.getElem?_eq_getElem hpos]; simp
      obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
      have hreal := rowW_realised_spec (A := A) hrowk
      rw [← hnext] at hreal
      exact hB ((2 * A - 1) - (d + 1)) (by omega) _ _ _ hreal hih'
  have hkd : (2 * A - 1) - ((A - 1) - j) = A + j := by omega
  have hthis := key ((A - 1) - j) (by omega)
  convert hthis using 2 <;> first | omega | (congr 1 <;> omega) | exact hkd | congr 1

/-- Right B segment states are `sigma (A+j) (A-1)`, by forward induction. -/
private theorem stateB_right_sigma_end (hA : 2 ≤ A) (hF : FwdRHyp A) (hB : BwdCHyp A)
    (hK : KHyp A) (hStep : StepHyp A)
    {ms : List ℕ} (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (j : ℕ) (hj : j ≤ A - 1) :
    boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j)) =
      sigma (A := A) (A + j) (A - 1) := by
  induction j with
  | zero =>
    have hbotC := (central_states hA hF h).2.2.1
    rw [show A + 0 = A by omega, show A + 2 + 0 = A + 2 by omega, hbotC, sigma_A_end hA]
  | succ j ih =>
    have hih := ih (by omega)
    have e2 : A + (j + 1) = (A + j) + 1 := by omega
    have e1 : A + 2 + (j + 1) = A + 2 + j + 1 := by omega
    have hsle : ∀ i : Fin (Lvec A (A + (j + 1))),
        boxVecL (Lvec A (A + (j + 1)))
          (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + (j + 1))) i ≤ 2 :=
      fun i => stateB_le_two_right hA h (j + 1) (by omega) (by omega) i
    obtain ⟨S', hS'le, hS'lt, hsig'⟩ := (hK (A + (j + 1)) (by omega) _ hsle).mp
      ⟨stateB_inBoxR_right hA hF h (j + 1) hj, stateB_inBoxC_right hA hB h (j + 1) hj⟩
    have htb : TBspec A (A + 2 + j) = spec A (A + j) := by
      have h1 := TBspec_ge (A := A) (k := A + 2 + j) (by omega)
      rwa [show A + 2 + j - 2 = A + j by omega] at h1
    have hp : (shiftSpecsW A true)[A + 2 + j]? = some (spec A (A + j)) := by
      rw [shiftSpecsW_true_get hA (A + 2 + j) (by omega), htb]
    have hms : ms[A + 2 + j]? = some (ms[A + 2 + j]?.getD 0) := by
      have hlen : ms.length = (shiftSpecsW A true).length := runW_lengthW _ _ _ _ h
      have hpos : A + 2 + j < ms.length := by rw [hlen, shiftSpecsW_true_length hA]; omega
      rw [List.getElem?_eq_getElem hpos]; simp
    obtain ⟨hrowk, hnext⟩ := runW_stateSeq_get h hp hms
    have hreal := rowW_realised_spec (A := A) hrowk
    rw [← e2, ← hnext, ← e1, hsig', hih] at hreal
    have hreal' : realisedMask (t := tK A (A + j)) (sigma (A := A) (A + j) (A - 1))
        (sigma (A := A) ((A + j) + 1) S')
        (fun i : Fin (Lvec A (A + j)) => (ms[A + 2 + j]?.getD 0).testBit (2 * i.val)) := hreal
    have hstep := hStep (A + j) (by omega) (A - 1) S'
      (fun i : Fin (Lvec A (A + j)) => (ms[A + 2 + j]?.getD 0).testBit (2 * i.val))
      (ms[A + 2 + j]?.getD 0)
      (by omega) (by
        have hnn : 0 < nK A (A + j) := by unfold nK; omega
        omega) hS'le hS'lt hreal' rfl
    have hinc := hstep.1
    have hSeq : S' = A - 1 := by omega
    exact hsig'.trans (by rw [hSeq])


/-- Row-sum equation in `boxVecL` form from a `rowW`. -/
private theorem rowEq_of_rowW {p : specAW} {z : List ℕ} {m : ℕ} (hrow : rowW p z m)
    (i : Fin p.1) : boxVecL p.1 z i + (m.testBit (2 * i.val)).toNat +
      (m.testBit (2 * i.val + 1)).toNat = 2 := by
  have e := hrow.2.2 i.val i.isLt
  unfold outW at e
  have e2 : boxVecL p.1 z i = z[i.val]?.getD 0 := rfl
  omega

/-- A list is determined by its `boxVecL` image when lengths match. -/
private theorem list_eq_ofFn {n : ℕ} {z : List ℕ} {s : Fin n → ℕ}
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

/-- `(G)` uniqueness for the `B` branch: the mask list of a `B` run is
    unique, by segment-wise mask equality (left steps, the two central
    steps, right steps). -/
theorem G_unique_B_proved {A : ℕ} (hA : 2 ≤ A) {ms ms' : List ℕ}
    (h : runW (shiftSpecsW A true) (onesW A) ms (onesW A))
    (h' : runW (shiftSpecsW A true) (onesW A) ms' (onesW A)) : ms' = ms := by
  have hF := FwdRHyp_of_box A hA
  have hB := BwdCHyp_of_box A hA
  have hK := KHyp_of_box A hA
  have hStep := StepHyp_of_box A hA
  have hlen : ms.length = 2 * A + 1 := by
    rw [runW_lengthW _ _ _ _ h, shiftSpecsW_true_length hA]
  have hlen' : ms'.length = 2 * A + 1 := by
    rw [runW_lengthW _ _ _ _ h', shiftSpecsW_true_length hA]
  apply List.ext_getElem
  · rw [hlen', hlen]
  · intro k hk1 hk2; by_cases hleft : k < A
    · -- left segment: spec A k step between sigma k 0 and sigma (k+1) 0
      have hp : (shiftSpecsW A true)[k]? = some (spec A k) := by
        rw [shiftSpecsW_true_get hA k (by omega), TBspec_lt hleft]
      have hget : ms'[k]? = some (ms'[k]?.getD 0) := by
        rw [List.getElem?_eq_getElem (by omega)]; simp
      have hget2 : ms[k]? = some (ms[k]?.getD 0) := by
        rw [List.getElem?_eq_getElem (by omega)]; simp
      obtain ⟨hrow, hnext⟩ := runW_stateSeq_get h hp hget2
      obtain ⟨hrow', hnext'⟩ := runW_stateSeq_get h' hp hget
      have hreal := rowW_realised_spec (A := A) hrow
      have hreal' := rowW_realised_spec (A := A) hrow'
      have hsigk : boxVecL (Lvec A k)
          (stateSeqW (shiftSpecsW A true) (onesW A) ms k) = sigma (A := A) k 0 :=
        stateB_left_sigma_zero hA hF hB hK hStep h k (by omega)
      have hsigk' : boxVecL (Lvec A k)
          (stateSeqW (shiftSpecsW A true) (onesW A) ms' k) = sigma (A := A) k 0 :=
        stateB_left_sigma_zero hA hF hB hK hStep h' k (by omega)
      have hsigk1 : boxVecL (Lvec A (k + 1))
          (stateSeqW (shiftSpecsW A true) (onesW A) ms (k + 1)) = sigma (A := A) (k + 1) 0 :=
        stateB_left_sigma_zero hA hF hB hK hStep h (k + 1) (by omega)
      have hsigk1' : boxVecL (Lvec A (k + 1))
          (stateSeqW (shiftSpecsW A true) (onesW A) ms' (k + 1)) = sigma (A := A) (k + 1) 0 :=
        stateB_left_sigma_zero hA hF hB hK hStep h' (k + 1) (by omega)
      rw [hsigk, ← hnext, hsigk1] at hreal
      rw [hsigk', ← hnext', hsigk1'] at hreal'
      have hgeom := spec_geom hA (show k < 2 * A - 1 by omega)
      have hrowEq : ∀ i : Fin (Lvec A k), sigma (A := A) k 0 i +
          ((ms[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms k) i +
            ((ms[k]?.getD 0).testBit (2 * i.val)).toNat +
            ((ms[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := rowEq_of_rowW hrow i
        rw [hsigk] at e
        exact e
      have hrowEq' : ∀ i : Fin (Lvec A k), sigma (A := A) k 0 i +
          ((ms'[k]?.getD 0).testBit (2 * i.val)).toNat +
          ((ms'[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
        intro i
        have e : boxVecL (Lvec A k) (stateSeqW (shiftSpecsW A true) (onesW A) ms' k) i +
            ((ms'[k]?.getD 0).testBit (2 * i.val)).toNat +
            ((ms'[k]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := rowEq_of_rowW hrow' i
        rw [hsigk'] at e
        exact e
      have hje : (ms[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow.1.1
      have hje' : (ms'[k]?.getD 0) < 2 ^ (2 * Lvec A k) := hrow'.1.1
      -- the three spec geometries, following G_classify_S
      have heq : (ms'[k]?.getD 0) = (ms[k]?.getD 0) := by
        rcases hgeom with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
        · exact (mask_eq_of_realised (Or.inl ⟨ht, hv⟩) hreal' hreal hje' hje hrowEq' hrowEq)
        · exact (mask_eq_of_realised (Or.inr (Or.inl ⟨ht, hv⟩)) hreal' hreal hje' hje hrowEq' hrowEq)
        · exact (mask_eq_of_realised (Or.inr (Or.inr ⟨ht, hv⟩)) hreal' hreal hje' hje hrowEq' hrowEq)
      rw [show ms'[k] = ms'[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk1],
        show ms[k] = ms[k]?.getD 0 from by simp [List.getElem?_eq_getElem hk2]]
      exact heq
    · by_cases hcen1 : k = A
      · -- central step 1: even bits are BLetter.chain on both runs
        have hp : (shiftSpecsW A true)[A]? = some (TBspec A A) :=
          shiftSpecsW_true_get hA A (by omega)
        have hget : ms'[A]? = some (ms'[A]?.getD 0) := by
          rw [List.getElem?_eq_getElem (by rw [hlen']; omega)]; simp
        have hget2 : ms[A]? = some (ms[A]?.getD 0) := by
          rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]; simp
        obtain ⟨hrow, -⟩ := runW_stateSeq_get h hp hget2
        obtain ⟨hrow', -⟩ := runW_stateSeq_get h' hp hget
        have hcen := (TBspec_center (A := A) (by omega)).1
        rw [hcen] at hrow hrow'
        have hL : Lvec A A = A := Lvec_self A
        have hcu := (central_states hA hF h).2.2.2.1
        have hcu' := (central_states hA hF h').2.2.2.1
        have heven : ∀ i : Fin A, (ms'[A]?.getD 0).testBit (2 * i.val) =
            (ms[A]?.getD 0).testBit (2 * i.val) := by
          intro i
          have e1 := congrFun hcu' ⟨i.val, by rw [hL]; exact i.isLt⟩
          have e2 := congrFun hcu ⟨i.val, by rw [hL]; exact i.isLt⟩
          rw [e1, e2]
        have htop : ∀ i : Fin A, boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms A) i =
            BLetter.top i := by
          intro i
          have e := congrFun (central_states hA hF h).1 ⟨i.val, by rw [hL]; exact i.isLt⟩
          unfold boxVecL BLetter.top at e ⊢
          simp only [Fin.val_mk] at e
          split_ifs at e ⊢ <;> first | exact e | (exfalso; omega)
        have htop' : ∀ i : Fin A, boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms' A) i =
            BLetter.top i := by
          intro i
          have e := congrFun (central_states hA hF h').1 ⟨i.val, by rw [hL]; exact i.isLt⟩
          unfold boxVecL BLetter.top at e ⊢
          simp only [Fin.val_mk] at e
          split_ifs at e ⊢ <;> first | exact e | (exfalso; omega)
        have hrowEq : ∀ i : Fin A, BLetter.top i +
            ((ms[A]?.getD 0).testBit (2 * i.val)).toNat +
            ((ms[A]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
          intro i
          have e := rowEq_of_rowW hrow ⟨i.val, i.isLt⟩
          have ht : boxVecL ((A, A, 1).1) (stateSeqW (shiftSpecsW A true) (onesW A) ms A)
              ⟨i.val, i.isLt⟩ = BLetter.top i := htop i
          rw [ht] at e
          exact e
        have hrowEq' : ∀ i : Fin A, BLetter.top i +
            ((ms'[A]?.getD 0).testBit (2 * i.val)).toNat +
            ((ms'[A]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
          intro i
          have e := rowEq_of_rowW hrow' ⟨i.val, i.isLt⟩
          have ht : boxVecL ((A, A, 1).1) (stateSeqW (shiftSpecsW A true) (onesW A) ms' A)
              ⟨i.val, i.isLt⟩ = BLetter.top i := htop' i
          rw [ht] at e
          exact e
        have hje : (ms[A]?.getD 0) < 2 ^ (2 * A) := by
          have := hrow.1.1
          rwa [show ((A, A, 1) : specAW).1 = A from rfl] at this
        have hje' : (ms'[A]?.getD 0) < 2 ^ (2 * A) := by
          have := hrow'.1.1
          rwa [show ((A, A, 1) : specAW).1 = A from rfl] at this
        have heq := mask_eq_of_even_bits heven hje' hje hrowEq' hrowEq
        have hkA1 : A < ms.length := by rw [hlen]; omega
        have hkA1' : A < ms'.length := by rw [hlen']; omega
        have g1 : ms'[k]'hk1 = ms'[A]?.getD 0 := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hk1, hcen1]
          exact hget
        have g2 : ms[k]'hk2 = ms[A]?.getD 0 := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hk2, hcen1]
          exact hget2
        rw [g1, g2, heq]
      · by_cases hcen2 : k = A + 1
        · -- central step 2: t = 0, w = v problem via mask_eq_of_realised
          have hp : (shiftSpecsW A true)[A + 1]? = some (TBspec A (A + 1)) :=
            shiftSpecsW_true_get hA (A + 1) (by omega)
          have hget : ms'[A + 1]? = some (ms'[A + 1]?.getD 0) := by
            rw [List.getElem?_eq_getElem (by rw [hlen']; omega)]; simp
          have hget2 : ms[A + 1]? = some (ms[A + 1]?.getD 0) := by
            rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]; simp
          obtain ⟨hrow, hnext⟩ := runW_stateSeq_get h hp hget2
          obtain ⟨hrow', hnext'⟩ := runW_stateSeq_get h' hp hget
          have hcen := (TBspec_center (A := A) (by omega)).2
          rw [hcen] at hrow hrow'
          rw [hcen] at hnext hnext'
          have hreal := rowW_realised_l hrow
          have hreal' := rowW_realised_l hrow'
          have hmid : boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1)) =
              BLetter.mid := by
            have e := (central_states hA hF h).2.1
            rwa [Lvec_self] at e
          have hmid' : boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 1)) =
              BLetter.mid := by
            have e := (central_states hA hF h').2.1
            rwa [Lvec_self] at e
          have hbot : boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1 + 1)) =
              BLetter.bot := by
            have e := (central_states hA hF h).2.2.1
            have e2 : A + 1 + 1 = A + 2 := by omega
            rw [e2] at e
            rwa [Lvec_self] at e
          have hbot' : boxVecL A (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 1 + 1)) =
              BLetter.bot := by
            have e := (central_states hA hF h').2.2.1
            have e2 : A + 1 + 1 = A + 2 := by omega
            rw [e2] at e
            rwa [Lvec_self] at e
          rw [hmid, ← hnext, hbot] at hreal
          rw [hmid', ← hnext', hbot'] at hreal'
          have hrowEq : ∀ i : Fin A, BLetter.mid i +
              ((ms[A + 1]?.getD 0).testBit (2 * i.val)).toNat +
              ((ms[A + 1]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
            intro i
            have e := rowEq_of_rowW hrow ⟨i.val, i.isLt⟩
            have ht : boxVecL ((A, A, 0).1) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 1))
                ⟨i.val, i.isLt⟩ = BLetter.mid i := congrFun hmid ⟨i.val, i.isLt⟩
            rw [ht] at e
            exact e
          have hrowEq' : ∀ i : Fin A, BLetter.mid i +
              ((ms'[A + 1]?.getD 0).testBit (2 * i.val)).toNat +
              ((ms'[A + 1]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
            intro i
            have e := rowEq_of_rowW hrow' ⟨i.val, i.isLt⟩
            have ht : boxVecL ((A, A, 0).1) (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 1))
                ⟨i.val, i.isLt⟩ = BLetter.mid i := congrFun hmid' ⟨i.val, i.isLt⟩
            rw [ht] at e
            exact e
          have hje : (ms[A + 1]?.getD 0) < 2 ^ (2 * A) := by
            have := hrow.1.1
            rwa [show ((A, A, 0) : specAW).1 = A from rfl] at this
          have hje' : (ms'[A + 1]?.getD 0) < 2 ^ (2 * A) := by
            have := hrow'.1.1
            rwa [show ((A, A, 0) : specAW).1 = A from rfl] at this
          have heq := mask_eq_of_realised (Or.inr (Or.inr ⟨rfl, rfl⟩)) hreal' hreal hje' hje hrowEq' hrowEq
          have hkA1 : A + 1 < ms.length := by rw [hlen]; omega
          have hkA1' : A + 1 < ms'.length := by rw [hlen']; omega
          have g1 : ms'[k]'hk1 = ms'[A + 1]?.getD 0 := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hk1, hcen2]
            exact hget
          have g2 : ms[k]'hk2 = ms[A + 1]?.getD 0 := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hk2, hcen2]
            exact hget2
          rw [g1, g2, heq]
        · -- right segment: spec A (A+j) step with j = k - (A+2)
          obtain ⟨j, rfl, hj⟩ : ∃ j, k = A + 2 + j ∧ j ≤ A - 1 := ⟨k - (A + 2), by omega, by omega⟩
          have htb : TBspec A (A + 2 + j) = spec A (A + j) := by
            have h1 := TBspec_ge (A := A) (k := A + 2 + j) (by omega)
            rwa [show A + 2 + j - 2 = A + j by omega] at h1
          have hp : (shiftSpecsW A true)[A + 2 + j]? = some (spec A (A + j)) := by
            rw [shiftSpecsW_true_get hA (A + 2 + j) (by omega), htb]
          have hget : ms'[A + 2 + j]? = some (ms'[A + 2 + j]?.getD 0) := by
            rw [List.getElem?_eq_getElem (by rw [hlen']; omega)]; simp
          have hget2 : ms[A + 2 + j]? = some (ms[A + 2 + j]?.getD 0) := by
            rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]; simp
          obtain ⟨hrow, hnext⟩ := runW_stateSeq_get h hp hget2
          obtain ⟨hrow', hnext'⟩ := runW_stateSeq_get h' hp hget
          have hreal := rowW_realised_spec (A := A) hrow
          have hreal' := rowW_realised_spec (A := A) hrow'
          have hsigk : boxVecL (Lvec A (A + j))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j)) = sigma (A := A) (A + j) (A - 1) :=
            stateB_right_sigma_end hA hF hB hK hStep h j hj
          have hsigk' : boxVecL (Lvec A (A + j))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 2 + j)) = sigma (A := A) (A + j) (A - 1) :=
            stateB_right_sigma_end hA hF hB hK hStep h' j hj
          have hsigk1 : boxVecL (Lvec A (A + (j + 1)))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + (j + 1))) =
              sigma (A := A) (A + (j + 1)) (A - 1) :=
            stateB_right_sigma_end hA hF hB hK hStep h (j + 1) (by omega)
          have hsigk1' : boxVecL (Lvec A (A + (j + 1)))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 2 + (j + 1))) =
              sigma (A := A) (A + (j + 1)) (A - 1) :=
            stateB_right_sigma_end hA hF hB hK hStep h' (j + 1) (by omega)
          have e1 : A + 2 + (j + 1) = (A + 2 + j) + 1 := by omega
          have e2 : A + (j + 1) = (A + j) + 1 := by omega
          rw [hsigk, ← hnext] at hreal
          rw [hsigk', ← hnext'] at hreal'
          have ht1 : boxVecL (Lvec A (A + j + 1))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j + 1)) =
              sigma (A := A) (A + j + 1) (A - 1) := hsigk1
          have ht1' : boxVecL (Lvec A (A + j + 1))
              (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 2 + j + 1)) =
              sigma (A := A) (A + j + 1) (A - 1) := hsigk1'
          rw [ht1] at hreal
          rw [ht1'] at hreal'
          -- now hreal/hreal' are in sigma (A+j) (A-1) -> sigma (A+j+1) (A-1) form
          have hrowEq : ∀ i : Fin (Lvec A (A + j)), sigma (A := A) (A + j) (A - 1) i +
              ((ms[A + 2 + j]?.getD 0).testBit (2 * i.val)).toNat +
              ((ms[A + 2 + j]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
            intro i
            have e : boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms (A + 2 + j)) i +
                ((ms[A + 2 + j]?.getD 0).testBit (2 * i.val)).toNat +
                ((ms[A + 2 + j]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := rowEq_of_rowW hrow i
            rw [hsigk] at e
            exact e
          have hrowEq' : ∀ i : Fin (Lvec A (A + j)), sigma (A := A) (A + j) (A - 1) i +
              ((ms'[A + 2 + j]?.getD 0).testBit (2 * i.val)).toNat +
              ((ms'[A + 2 + j]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := by
            intro i
            have e : boxVecL (Lvec A (A + j)) (stateSeqW (shiftSpecsW A true) (onesW A) ms' (A + 2 + j)) i +
                ((ms'[A + 2 + j]?.getD 0).testBit (2 * i.val)).toNat +
                ((ms'[A + 2 + j]?.getD 0).testBit (2 * i.val + 1)).toNat = 2 := rowEq_of_rowW hrow' i
            rw [hsigk'] at e
            exact e
          have hje : (ms[A + 2 + j]?.getD 0) < 2 ^ (2 * Lvec A (A + j)) := hrow.1.1
          have hje' : (ms'[A + 2 + j]?.getD 0) < 2 ^ (2 * Lvec A (A + j)) := hrow'.1.1
          have hgeom := spec_geom hA (show A + j < 2 * A - 1 by omega)
          have heq : (ms'[A + 2 + j]?.getD 0) = (ms[A + 2 + j]?.getD 0) := by
            rcases hgeom with ⟨ht, hv⟩ | ⟨ht, hv⟩ | ⟨ht, hv⟩
            · exact (mask_eq_of_realised (Or.inl ⟨ht, hv⟩) hreal' hreal hje' hje hrowEq' hrowEq)
            · exact (mask_eq_of_realised (Or.inr (Or.inl ⟨ht, hv⟩)) hreal' hreal hje' hje hrowEq' hrowEq)
            · exact (mask_eq_of_realised (Or.inr (Or.inr ⟨ht, hv⟩)) hreal' hreal hje' hje hrowEq' hrowEq)
          have hkpos : A + 2 + j < ms.length := by rw [hlen]; omega
          have hkpos' : A + 2 + j < ms'.length := by rw [hlen']; omega
          rw [show ms'[A + 2 + j] = ms'[A + 2 + j]?.getD 0 from by simp [List.getElem?_eq_getElem hkpos'],
            show ms[A + 2 + j] = ms[A + 2 + j]?.getD 0 from by simp [List.getElem?_eq_getElem hkpos]]
          exact heq

/-- Left B segment construction: from `onesW A` to `sigma k 0` in `k`
    steps, all with increment `false`. -/
private theorem exists_left_B (hA : 2 ≤ A)
    (k : ℕ) (hk : k ≤ A) :
    ∃ msk, runW ((shiftSpecsW A true).take k) (onesW A) msk (List.ofFn (sigma (A := A) k 0)) ∧
      msk.length = k := by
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
    have hEx := StepExHyp_of_box A hA k (by omega) 0 false (by omega)
      (by rw [nK_lt (by omega) hklt]; omega) (by simp) (by
        by_cases hkA : k + 1 = A
        · rw [hkA, nK_self (by omega)]; omega
        · rw [nK_lt (by omega) (by omega)]; omega)
    obtain ⟨m, hrow, hnext, -⟩ := hEx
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
      apply list_eq_ofFn _ hnext
      simp [nxW, spec]
    refine ⟨msk ++ [m], ?_, by simp [hmlen]⟩
    rw [htake]
    have hrun' : runW [spec A k] (List.ofFn (sigma (A := A) k 0)) [m]
        (List.ofFn (sigma (A := A) (k + 1) 0)) := by
      unfold runW
      exact ⟨hrow, hstate.symm ▸ rfl⟩
    exact runW_append hrun hrun'

/-- Right B segment construction: from `bot` to `onesW A` in `A-1`
    steps, all with increment `false`. -/
private theorem exists_right_B (hA : 2 ≤ A)
    (j : ℕ) (hj : j ≤ A - 1) :
    ∃ msj, runW (((shiftSpecsW A true).drop (A + 2)).take j) (List.ofFn (sigma (A := A) A (A - 1)))
      msj (List.ofFn (sigma (A := A) (A + j) (A - 1))) ∧ msj.length = j := by
  induction j with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    simp [List.take_zero, runW]
  | succ j ih =>
    obtain ⟨msj, hrun, hmlen⟩ := ih (by omega)
    have hEx := StepExHyp_of_box A hA (A + j) (by omega) (A - 1) false (by omega)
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
    obtain ⟨m, hrow, hnext, -⟩ := hEx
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
      apply list_eq_ofFn _ hnext
      simp [nxW, spec]
    refine ⟨msj ++ [m], ?_, by simp [hmlen]⟩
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
theorem G_exists_B_proved {A : ℕ} (hA : 2 ≤ A) :
    ∃ ms, runW (shiftSpecsW A true) (onesW A) ms (onesW A) := by
  obtain ⟨msL, hrunL, -⟩ := exists_left_B hA A (le_refl A)
  obtain ⟨msR, hrunR, -⟩ := exists_right_B hA (A - 1) (le_refl _)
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
      (List.ofFn (BLetter.bot (A := A))) msR (onesW A) := by
    have h := hrunR
    rw [hbot_eq, hfin] at h
    have e : ((shiftSpecsW A true).drop (A + 2)).take (A - 1) =
        (shiftSpecsW A true).drop (A + 2) := by
      have hlen2 : ((shiftSpecsW A true).drop (A + 2)).length = A - 1 := by
        rw [List.length_drop, hL]; omega
      rw [← hlen2, List.take_length]
    rwa [e] at h
  refine ⟨msL ++ [maskOf (BLetter.top (A := A)) (BLetter.chain (A := A)),
    maskOf (BLetter.mid (A := A)) (BLetter.single (A := A))] ++ msR, ?_⟩
  rw [hdec]
  simpa only [List.append_assoc] using runW_append (runW_append hrunL hrunC) hrunR'

#print axioms G_classify_S_proved
#print axioms G_exists_S_proved
#print axioms G_unique_B_proved
#print axioms G_exists_B_proved


end ConjAW
