import Proofs.LehmerChar_Table4

/-!
# No single vincular pattern of length four is homomesic

For each mask, twice the expression of `LehmerChar_Table4` is an integer polynomial `A + m B + m (m - 1) C` in
`m = n - 4` (for `m ≥ 1`) with `A ≠ 0`. A zero `m` divides `A`, so `m ≤ 150`, and the kernel checks the rest.
The zeros are the fourteen points settled by orbit sums in `LehmerChar_Except7/8/9`.
-/

namespace LehmerHomomesy

open LehmerCharExcept

theorem zero_set (A B C : Fin 24 → ℤ) (E : Fin 24 → ℕ → Prop)
    (hA : ∀ q, A q ≠ 0 ∧ (A q).natAbs ≤ 150)
    (hE : ∀ q : Fin 24, ∀ m : Fin 151,
      A q + (m.1 : ℤ) * B q + (m.1 : ℤ) * ((m.1 : ℤ) - 1) * C q = 0 → E q m.1)
    {q : Fin 24} {m : ℕ} (h : A q + (m : ℤ) * B q + (m : ℤ) * ((m : ℤ) - 1) * C q = 0) : E q m := by
  have hdvd : (m : ℤ) ∣ A q := ⟨-(B q + ((m : ℤ) - 1) * C q), by linear_combination h⟩
  have h1 : m ∣ (A q).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr (hA q).1) h1
  exact hE q ⟨m, by have := (hA q).2; omega⟩ h

theorem coef0123_ne_zero : ∀ q : Fin 24, coef0123 q ≠ 0 := by decide

theorem mask000_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf false false false) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_000 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * coef0123 q : ℤ) + (m : ℤ) * (2 * (coef023 q + coef123 q)) + (m : ℤ) * ((m : ℤ) - 1) * (coef23 q) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * coef0123 q + ((0 + 1 : ℕ) : ℤ) * (2 * (coef023 q + coef123 q)) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (coef23 q) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * coef0123 q + ((m + 1 + 1 : ℕ) : ℤ) * (2 * (coef023 q + coef123 q)) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (coef23 q) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * coef0123 q) (fun q => 2 * (coef023 q + coef123 q)) (fun q => coef23 q)
    (fun q m => False) (by decide +kernel) (by decide +kernel) key
  exact hE

theorem mask001_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf false false true) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_001 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * coef0123 q : ℤ) + (m : ℤ) * (2 * (coef023 q + coef123 q + coef012 q)) + (m : ℤ) * ((m : ℤ) - 1) * (coef23 q + coef12 q) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * coef0123 q + ((0 + 1 : ℕ) : ℤ) * (2 * (coef023 q + coef123 q + coef012 q)) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (coef23 q + coef12 q) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * coef0123 q + ((m + 1 + 1 : ℕ) : ℤ) * (2 * (coef023 q + coef123 q + coef012 q)) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (coef23 q + coef12 q) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * coef0123 q) (fun q => 2 * (coef023 q + coef123 q + coef012 q)) (fun q => coef23 q + coef12 q)
    (fun q m => (m = 3 ∧ (q = 6 ∨ q = 9 ∨ q = 14 ∨ q = 17)) ∨ (m = 5 ∧ (q = 1 ∨ q = 2 ∨ q = 7 ∨ q = 16 ∨ q = 21 ∨ q = 22))) (by decide +kernel) (by decide +kernel) key
  rw [pat4c_eq_pat4] at hhom
  rcases hE with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩
  · exact except7_q6 hhom
  · exact except7_q9 hhom
  · exact except7_q14 hhom
  · exact except7_q17 hhom
  · exact except9_q1 hhom
  · exact except9_q2 hhom
  · exact except9_q7 hhom
  · exact except9_q16 hhom
  · exact except9_q21 hhom
  · exact except9_q22 hhom

theorem mask010_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf false true false) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_010 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * coef0123 q : ℤ) + (m : ℤ) * (2 * coef123 q) + (m : ℤ) * ((m : ℤ) - 1) * (0) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * coef0123 q + ((0 + 1 : ℕ) : ℤ) * (2 * coef123 q) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * coef0123 q + ((m + 1 + 1 : ℕ) : ℤ) * (2 * coef123 q) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * coef0123 q) (fun q => 2 * coef123 q) (fun q => 0)
    (fun q m => False) (by decide +kernel) (by decide +kernel) key
  exact hE

theorem mask011_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf false true true) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_011 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * coef0123 q : ℤ) + (m : ℤ) * (2 * (coef123 q + coef012 q)) + (m : ℤ) * ((m : ℤ) - 1) * (0) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * coef0123 q + ((0 + 1 : ℕ) : ℤ) * (2 * (coef123 q + coef012 q)) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * coef0123 q + ((m + 1 + 1 : ℕ) : ℤ) * (2 * (coef123 q + coef012 q)) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * coef0123 q) (fun q => 2 * (coef123 q + coef012 q)) (fun q => 0)
    (fun q m => False) (by decide +kernel) (by decide +kernel) key
  exact hE

theorem mask100_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf true false false) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_100 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * (coef0123 q + coef023 q - coef23 q) : ℤ) + (m : ℤ) * (2 * coef23 q) + (m : ℤ) * ((m : ℤ) - 1) * (0) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * (coef0123 q + coef023 q - coef23 q) + ((0 + 1 : ℕ) : ℤ) * (2 * coef23 q) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * (coef0123 q + coef023 q - coef23 q) + ((m + 1 + 1 : ℕ) : ℤ) * (2 * coef23 q) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * (coef0123 q + coef023 q - coef23 q)) (fun q => 2 * coef23 q) (fun q => 0)
    (fun q m => (m = 4 ∧ (q = 6 ∨ q = 7 ∨ q = 16 ∨ q = 17))) (by decide +kernel) (by decide +kernel) key
  rw [pat4c_eq_pat4] at hhom
  rcases hE with ⟨rfl, rfl | rfl | rfl | rfl⟩
  · exact except8_q6 hhom
  · exact except8_q7 hhom
  · exact except8_q16 hhom
  · exact except8_q17 hhom

theorem mask101_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf true false true) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_101 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * (coef0123 q + coef023 q + coef012 q - coef23 q - coef12 q) : ℤ) + (m : ℤ) * (2 * (coef23 q + coef12 q)) + (m : ℤ) * ((m : ℤ) - 1) * (0) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * (coef0123 q + coef023 q + coef012 q - coef23 q - coef12 q) + ((0 + 1 : ℕ) : ℤ) * (2 * (coef23 q + coef12 q)) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        norm_num at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * (coef0123 q + coef023 q + coef012 q - coef23 q - coef12 q) + ((m + 1 + 1 : ℕ) : ℤ) * (2 * (coef23 q + coef12 q)) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * (coef0123 q + coef023 q + coef012 q - coef23 q - coef12 q)) (fun q => 2 * (coef23 q + coef12 q)) (fun q => 0)
    (fun q m => False) (by decide +kernel) (by decide +kernel) key
  exact hE

theorem mask110_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf true true false) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_110 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  exact coef0123_ne_zero q (by exact_mod_cast h720)

theorem mask111_not_homomesic {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen (pat4c q) (adjOf true true true) σ : ℤ)) := by
  classical
  intro hhom
  have hz := sum_tailCoeff_eq_zero_of_homomesic hn _ _ hhom
  have h720 := (tailSum4_111 hn q).symm.trans
    ((congrArg (fun z : ℚ => 720 * z) (by convert hz)).trans (mul_zero _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel] at h720
  have key : (2 * (coef0123 q + coef012 q) : ℤ) + (m : ℤ) * (0) + (m : ℤ) * ((m : ℤ) - 1) * (0) = 0 := by
    rcases m with _ | _ | m
    · exact absurd (by simpa using h720) (coef0123_ne_zero q)
    · have : ((2 * (coef0123 q + coef012 q) + ((0 + 1 : ℕ) : ℤ) * (0) + ((0 + 1 : ℕ) : ℤ) * (((0 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ 0 + 1 by omega, if_true] at h720
        push_cast
        linear_combination 2 * h720
      exact_mod_cast this
    · have : ((2 * (coef0123 q + coef012 q) + ((m + 1 + 1 : ℕ) : ℤ) * (0) + ((m + 1 + 1 : ℕ) : ℤ) * (((m + 1 + 1 : ℕ) : ℤ) - 1) * (0) : ℤ) : ℚ) = 0 := by
        simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true] at h720
        push_cast at h720 ⊢
        linear_combination 2 * h720
      exact_mod_cast this
  have hE := zero_set (fun q => 2 * (coef0123 q + coef012 q)) (fun q => 0) (fun q => 0)
    (fun q m => False) (by decide +kernel) (by decide +kernel) key
  exact hE

/-- No single vincular pattern of length four is homomesic, for any `n ≥ 4`. -/
theorem vincular4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin 4)) (adj : Fin (4 - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  obtain ⟨q, rfl⟩ := exists_pat4c pat
  have heq : adj = adjOf (adj ⟨0, by omega⟩) (adj ⟨1, by omega⟩) (adj ⟨2, by omega⟩) := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  cases adj ⟨0, by omega⟩ <;> cases adj ⟨1, by omega⟩ <;> cases adj ⟨2, by omega⟩
  · exact mask000_not_homomesic hn q
  · exact mask001_not_homomesic hn q
  · exact mask010_not_homomesic hn q
  · exact mask011_not_homomesic hn q
  · exact mask100_not_homomesic hn q
  · exact mask101_not_homomesic hn q
  · exact mask110_not_homomesic hn q
  · exact mask111_not_homomesic hn q

end LehmerHomomesy
