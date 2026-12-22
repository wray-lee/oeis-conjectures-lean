import Proofs.TrapezoidA4_Engine

/-!
Soundness of the finite check: if every truncated row passes, the accumulated value
vanishes at every admissible state, with no bound on the gaps.
-/

namespace TrapezoidA4

/-- The staged filters of `checkRow` never discard a term that fires. -/
theorem total_stages (a b c d e : ℕ) (ts : List Term) :
    total (G a b c d e)
      ((((ts.filter (alive known1 (St 0 0 0 a 0))).filter
        (alive known2 (St 0 0 (a + b) a 0))).filter
          (alive known3 (St 0 (a + b + c) (a + b) a 0))).filter
            (alive known4 (St (a + b + c + d) (a + b + c) (a + b) a 0))) =
      total (G a b c d e) ts := by
  rw [total_filter _ _ _ (alive_of_eval ?_), total_filter _ _ _ (alive_of_eval ?_),
    total_filter _ _ _ (alive_of_eval ?_), total_filter _ _ _ (alive_of_eval ?_)]
  all_goals
    intro i hi
    simp only [known4, known3, known2, known1, Bool.or_eq_true, Nat.beq_eq] at hi
    rcases hi with hi
    first
      | (rcases hi with rfl | rfl <;> rfl)
      | (rcases hi with (rfl | rfl) | rfl <;> rfl)
      | (rcases hi with ((rfl | rfl) | rfl) | rfl <;> rfl)
      | (rcases hi with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl)

theorem checkRow_flat {C m : ℕ} {ts : List Term} {a : ℕ} (h : checkRow C m ts a = true)
    {b c d e : ℕ} (hb : b ≤ C) (hc : c ≤ C) (hd : d ≤ C) (he : e ≤ C)
    (hadm : admissible C m a b c d e = true) :
    flat C a b c d e (total (G a b c d e) ts) = true := by
  simp only [checkRow, List.all_eq_true, List.mem_range] at h
  have := h b (by omega) c (by omega) d (by omega) e (by omega)
  rw [total_stages, hadm] at this
  exact this

theorem slope_mul {C a : ℕ} {s : ℤ} (h : (!Nat.beq (min a C) C || decide (s = 0)) = true) :
    s * ((a : ℤ) - (min a C : ℕ)) = 0 := by
  rcases Nat.lt_or_ge a C with h1 | h1
  · rw [Nat.min_eq_left h1.le]; simp
  · rw [Nat.min_eq_right h1] at h ⊢
    have hs : s = 0 := by simpa using h
    rw [hs, zero_mul]

/-- A passed finite check gives the identity at every admissible state. -/
theorem value_eq_zero {C m : ℕ} {ts : List Term} (hC : 6 ≤ C)
    (hbd : boundedTerms C ts = true) (hrow : ∀ a ≤ C, checkRow C m ts a = true)
    (a b c d e : ℕ) (h1 : a = 0 ∨ 1 ≤ b) (h2 : a + b = 0 ∨ 1 ≤ c)
    (h3 : a + b + c = 0 ∨ 1 ≤ d) (h4 : 2 ≤ d + e) (h5 : 4 ≤ c + d + e)
    (h6 : 6 ≤ b + c + d + e) (h7 : m ≤ a + b + c + d + e) :
    value (G a b c d e) ts = 0 := by
  have hadm : admissible C m (min a C) (min b C) (min c C) (min d C) (min e C) = true := by
    simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega
  have hf := checkRow_flat (hrow _ (Nat.min_le_right a C)) (Nat.min_le_right b C)
    (Nat.min_le_right c C) (Nat.min_le_right d C) (Nat.min_le_right e C) hadm
  rw [← total_trunc a b c d e hbd] at hf
  rw [← total_val]
  generalize total (G a b c d e) ts = L at hf ⊢
  unfold flat at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h0, ha⟩, hb⟩, hc⟩, hd⟩, he⟩ := hf
  have h0 := of_decide_eq_true h0
  have ha := slope_mul ha
  have hb := slope_mul hb
  have hc := slope_mul hc
  have hd := slope_mul hd
  have he := slope_mul he
  generalize min a C = a' at *
  generalize min b C = b' at *
  generalize min c C = c' at *
  generalize min d C = d' at *
  generalize min e C = e' at *
  simp only [Aff.val, G, St] at h0 ⊢
  push_cast at h0 ⊢
  linear_combination h0 + ha + hb + hc + hd + he

end TrapezoidA4
