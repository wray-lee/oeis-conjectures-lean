import Proofs.ShRuns

/-!
# The last block of a run: in-shuffles and Monge shuffles
-/

namespace ShQ

/-- Position of a card after an in-shuffle of `2 j` cards. -/
def inPos (j i : ℕ) : ℕ := D (2 * j + 1) i

/-- Position of a card after a Monge shuffle of `2 j` cards. -/
def moPos (j i : ℕ) : ℕ := if i % 2 = 0 then j + 1 - i / 2 else j + (i + 1) / 2

lemma inPos_meth : Meth inPos where
  maps j i h1 h2 := by unfold inPos D; split_ifs <;> omega
  inj j i i' h1 h2 h3 h4 h := by unfold inPos D at h; split_ifs at h <;> omega
  one i h1 h2 := by
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [inPos, D]
  sep j hj e e' he he' h := by
    interval_cases e <;> interval_cases e' <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, inPos, D] at h <;>
      first
        | rfl
        | (exfalso; split_ifs at h <;> omega)
  sep1 := by simp [inPos, D]

lemma moPos_meth : Meth moPos where
  maps j i h1 h2 := by unfold moPos; split_ifs <;> omega
  inj j i i' h1 h2 h3 h4 h := by unfold moPos at h; split_ifs at h <;> omega
  one i h1 h2 := by
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> simp [moPos]
  sep j hj e e' he he' h := by
    interval_cases e <;> interval_cases e' <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, moPos] at h <;>
      first
        | rfl
        | (exfalso; split_ifs at h <;> omega)
  sep1 := by simp [moPos]

/-- The three kinds of blocks. -/
lemma Good.kind {t : List ℕ} (h : Good t) :
    t = [] ∨ (∃ s, t = 1 :: s) ∨ (∃ s, t = 2 :: s ∧ 1 ≤ s.length) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases t with _ | ⟨e, s⟩
  · exact Or.inl rfl
  · have a := h1 e (by simp)
    have b : e ≠ 0 := by simpa using h2
    have : e = 1 ∨ e = 2 := by omega
    rcases this with rfl | rfl
    · exact Or.inr (Or.inl ⟨s, rfl⟩)
    · refine Or.inr (Or.inr ⟨s, rfl, ?_⟩)
      rcases s with _ | ⟨a, s⟩
      · simp at h3
      · simp

section
variable {f : ℕ → ℕ → ℕ}

lemma op_nil_top (r : List (List ℕ)) : op f ([] :: r) (tot r + 1) = tot r + 1 := by
  simp [op, pos]

lemma op_one (r : List (List ℕ)) (s : List ℕ) {i : ℕ} (h1 : 2 * s.length < i)
    (h2 : i ≤ 2 * (s.length + 1)) :
    op f ((1 :: s) :: r) (tot r + i) = tot r + f (s.length + 1) i := by
  simp only [op, pos]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left h2, pos_big s h1]
  rfl

lemma op_two (r : List (List ℕ)) (s : List ℕ) {i : ℕ} (h1 : 2 * s.length < i)
    (h2 : i ≤ 2 * (s.length + 1)) :
    op f ((2 :: s) :: r) (tot r + i) = tot r + f (s.length + 1) (f (s.length + 1) i) := by
  simp only [op, pos]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left h2, pos_big s h1]
  rfl

lemma op_two_top (r : List (List ℕ)) (s : List ℕ) :
    op f ((2 :: s) :: r) (tot r + (2 * (s.length + 1) + 1)) = tot r + (2 * (s.length + 1) + 1) := by
  simp only [op, pos]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_right (by omega)]

lemma op_low (t : List ℕ) (r : List (List ℕ)) {i : ℕ} (h : i ≤ tot r) :
    op f (t :: r) i = op f r i := by
  simp only [op]
  rw [ite_eq_left h]

end

lemma lastEq_mo : LastEq moPos := by
  -- a single card is not confused with a larger block
  have single : ∀ (r : List (List ℕ)) (t' : List ℕ) (r' : List (List ℕ)), Good t' →
      (∀ u ∈ r, Good u) → tot ([] :: r) = tot (t' :: r') →
      (∀ i, 1 ≤ i → i ≤ tot ([] :: r) → op moPos ([] :: r) i = op moPos (t' :: r') i) →
      size [] = size t' := by
    intro r t' r' g' gr h2 h3
    have top := h3 (tot r + 1) (by omega) (by simp [tot, size])
    rw [op_nil_top] at top
    rcases g'.kind with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
    · rfl
    · simp only [tot, size] at h2 h3
      rw [show tot r + 1 = tot r' + 2 * (s.length + 1) by omega,
        op_one r' s (by omega) (by omega)] at top
      simp only [moPos] at top
      split_ifs at top <;> omega
    · exfalso
      simp only [tot, size] at h2 h3
      have b := h3 (tot r) (by omega) (by omega)
      rw [op_low _ _ le_rfl, show tot r = tot r' + 2 * (s.length + 1) by omega,
        op_two r' s (by omega) (by omega)] at b
      have b' : moPos (s.length + 1) (moPos (s.length + 1) (2 * (s.length + 1))) = s.length + 2 := by
        simp only [moPos]; split_ifs <;> omega
      rw [b'] at b
      rcases r with _ | ⟨u, r₂⟩
      · simp only [tot] at h2; omega
      rcases (gr u (by simp)).kind with rfl | ⟨s₂, rfl⟩ | ⟨s₂, rfl, hs₂⟩
      · simp only [tot, size] at h2
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + 1 by omega, op_nil_top] at b
        omega
      · simp only [tot, size] at h2 h3
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + 2 * (s₂.length + 1) by omega,
          op_one r₂ s₂ (by omega) (by omega)] at b
        have c' : moPos (s₂.length + 1) (2 * (s₂.length + 1)) = 1 := by
          simp only [moPos]; split_ifs <;> omega
        rw [c'] at b
        have c := h3 (tot r₂ + (2 * s₂.length + 1)) (by omega) (by omega)
        rw [op_low _ _ (by simp only [tot, size]; omega), op_one r₂ s₂ (by omega) (by omega),
          show tot r₂ + (2 * s₂.length + 1) = tot r' + (2 * s.length + 1) by omega,
          op_two r' s (by omega) (by omega)] at c
        have d1 := moPos_meth.maps (s₂.length + 1) (2 * s₂.length + 1) (by omega) (by omega)
        have d2 : moPos (s.length + 1) (moPos (s.length + 1) (2 * s.length + 1)) = 1 := by
          simp only [moPos]; split_ifs <;> omega
        rw [d2] at c
        omega
      · simp only [tot, size] at h2
        rw [show tot r' + 2 * (s.length + 1) = tot r₂ + (2 * (s₂.length + 1) + 1) by omega,
          op_two_top] at b
        omega
  intro t r t' r' g g' gr gr' h2 h3
  rcases g.kind with rfl | ⟨s, rfl⟩ | ⟨s, rfl, hs⟩
  · exact single r t' r' g' gr h2 h3
  · rcases g'.kind with rfl | ⟨s', rfl⟩ | ⟨s', rfl, hs'⟩
    · exact (single r' _ r g gr' h2.symm fun i h h' => (h3 i h (h2 ▸ h')).symm).symm
    · simp only [tot, size] at *
      have a := h3 (tot r + 2 * (s.length + 1)) (by omega) (by omega)
      rw [op_one r s (by omega) (by omega),
        show tot r + 2 * (s.length + 1) = tot r' + 2 * (s'.length + 1) by omega,
        op_one r' s' (by omega) (by omega)] at a
      have c : ∀ k, moPos (k + 1) (2 * (k + 1)) = 1 := by
        intro k; simp only [moPos]; split_ifs <;> omega
      rw [c, c] at a
      omega
    · exfalso
      simp only [tot, size] at *
      have a := h3 (tot r + 2 * (s.length + 1)) (by omega) (by omega)
      rw [op_one r s (by omega) (by omega),
        show tot r + 2 * (s.length + 1) = tot r' + (2 * (s'.length + 1) + 1) by omega,
        op_two_top] at a
      have := moPos_meth.maps (s.length + 1) (2 * (s.length + 1)) (by omega) (by omega)
      have c : moPos (s.length + 1) (2 * (s.length + 1)) = 1 := by
        simp only [moPos]; split_ifs <;> omega
      omega
  · rcases g'.kind with rfl | ⟨s', rfl⟩ | ⟨s', rfl, hs'⟩
    · exact (single r' _ r g gr' h2.symm fun i h h' => (h3 i h (h2 ▸ h')).symm).symm
    · exfalso
      simp only [tot, size] at *
      have a := h3 (tot r' + 2 * (s'.length + 1)) (by omega) (by omega)
      rw [op_one r' s' (by omega) (by omega),
        show tot r' + 2 * (s'.length + 1) = tot r + (2 * (s.length + 1) + 1) by omega,
        op_two_top] at a
      have c : moPos (s'.length + 1) (2 * (s'.length + 1)) = 1 := by
        simp only [moPos]; split_ifs <;> omega
      omega
    · simp only [tot, size] at *
      have a := h3 (tot r + 2 * (s.length + 1)) (by omega) (by omega)
      rw [op_two r s (by omega) (by omega),
        show tot r + 2 * (s.length + 1) = tot r' + 2 * (s'.length + 1) by omega,
        op_two r' s' (by omega) (by omega)] at a
      have c : ∀ k, moPos (k + 1) (moPos (k + 1) (2 * (k + 1))) = k + 2 := by
        intro k; simp only [moPos]; split_ifs <;> omega
      rw [c, c] at a
      omega

end ShQ
