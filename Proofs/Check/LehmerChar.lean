import Proofs.LehmerChar

/-!
Statement and axiom check for `Proofs.LehmerChar`. Every main statement
(T1, T2, T2', T3, T3', T4, T4') is restated verbatim and closed by the library
theorem of the same name in `LehmerHomomesy`.
-/

namespace LehmerHomomesy.Check

open LehmerHomomesy

/-- T1. No single vincular pattern of length four is homomesic, for any `n ≥ 4`. -/
theorem vincular4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n) (pat : Equiv.Perm (Fin 4))
    (adj : Fin (4 - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  apply LehmerHomomesy.vincular4_single_not_homomesic <;> assumption

/-- T2. If the last four letters are required to be adjacent, the pattern is never homomesic. -/
theorem endBlock4_single_not_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hadj : ∀ i : Fin (k - 1), k ≤ i.1 + 4 → adj i = true) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  apply LehmerHomomesy.endBlock4_single_not_homomesic <;> assumption

/-- T2'. No consecutive pattern of length `k ≥ 4` is homomesic, for any `n ≥ k`. -/
theorem consecutive_single_not_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occConsecutive pat σ : ℤ)) := by
  apply LehmerHomomesy.consecutive_single_not_homomesic <;> assumption

/-- T3. For every mask except `1…101`, a pattern of length `k ≥ 4` is homomesic for at most two `n ≥ k`. -/
theorem vincular_single_homomesic_at_most_two {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  apply LehmerHomomesy.vincular_single_homomesic_at_most_two <;> assumption

/-- T3'. Classical patterns. -/
theorem classical_single_homomesic_at_most_two {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ n : ℕ, k ≤ n → n ∉ E →
      ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.classical_single_homomesic_at_most_two <;> assumption

/-- T4. For every `k ≥ 20` and every mask except `1…101`, no pattern is homomesic, for any `n ≥ k`. -/
theorem vincular_single_not_homomesic_of_twenty_le {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  apply LehmerHomomesy.vincular_single_not_homomesic_of_twenty_le <;> assumption

/-- T4'. Classical patterns. -/
theorem classical_single_not_homomesic_of_twenty_le {k n : ℕ} (hk : 20 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.classical_single_not_homomesic_of_twenty_le <;> assumption

end LehmerHomomesy.Check

#print axioms LehmerHomomesy.Check.vincular4_single_not_homomesic
#print axioms LehmerHomomesy.Check.endBlock4_single_not_homomesic
#print axioms LehmerHomomesy.Check.consecutive_single_not_homomesic
#print axioms LehmerHomomesy.Check.vincular_single_homomesic_at_most_two
#print axioms LehmerHomomesy.Check.classical_single_homomesic_at_most_two
#print axioms LehmerHomomesy.Check.vincular_single_not_homomesic_of_twenty_le
#print axioms LehmerHomomesy.Check.classical_single_not_homomesic_of_twenty_le
