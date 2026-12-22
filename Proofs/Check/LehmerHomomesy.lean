import Proofs.LehmerHomomesy

/-!
Statement and axiom check for `Proofs.LehmerHomomesy`.  Every frozen statement is
restated verbatim and closed by the library theorem of the same name.
-/

namespace LehmerHomomesy.Check

open LehmerHomomesy

theorem lehmerEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    lehmerEquiv n σ = lehmerCodeOf σ := by
  apply LehmerHomomesy.lehmerEquiv_apply <;> assumption

theorem orbitFinset_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (orbitFinset σ).card = orbitPeriod n := by
  apply LehmerHomomesy.orbitFinset_card <;> assumption

theorem projPerm_lehmerRot {m n : ℕ} (h : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    projPerm h (lehmerRot σ) = lehmerRot (projPerm h σ) := by
  apply LehmerHomomesy.projPerm_lehmerRot <;> assumption

theorem two_mul_orbitPeriod_le_factorial {k : ℕ} (hk : 4 ≤ k) :
    2 * orbitPeriod k ≤ k.factorial := by
  apply LehmerHomomesy.two_mul_orbitPeriod_le_factorial <;> assumption

theorem not_homomesic_single_at_len {k : ℕ} (hk : 4 ≤ k)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin k) => (occGen pat adj σ : ℤ)) := by
  apply LehmerHomomesy.not_homomesic_single_at_len <;> assumption

theorem classical2_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 2)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.classical2_homomesic <;> assumption

theorem classical3_fourth_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occClassical pat132 σ + occClassical pat231 σ + occClassical pat321 σ =
    ∑ j : Fin n, j.1 * (lehmerCodeOf σ j).1 := by
  apply LehmerHomomesy.classical3_fourth_invariant <;> assumption

theorem classical3_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occClassical (pat3 i) σ : ℤ)) ↔
    (α 0 - α 1 = α 2 - α 3 ∧ α 2 - α 3 = α 4 - α 5) := by
  apply LehmerHomomesy.classical3_linear_homomesic_iff <;> assumption

theorem classical3_single_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.classical3_single_not_homomesic <;> assumption

theorem vincAB_C_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincAB_C pat σ : ℤ)) := by
  apply LehmerHomomesy.vincAB_C_homomesic <;> assumption

theorem vincA_BC_linear_homomesic_iff {n : ℕ} (hn : 6 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occVincA_BC (pat3 i) σ : ℤ)) ↔
    (α 0 = α 2 ∧ α 3 = α 5 ∧ α 1 + α 4 = α 0 + α 5) := by
  apply LehmerHomomesy.vincA_BC_linear_homomesic_iff <;> assumption

theorem vincA_BC_single_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occVincA_BC pat σ : ℤ)) := by
  apply LehmerHomomesy.vincA_BC_single_not_homomesic <;> assumption

theorem consec3_linear_homomesic_iff {n : ℕ} (hn : 4 ≤ n) (α : Fin 6 → ℤ) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      ∑ i : Fin 6, α i * (occConsecutive (pat3 i) σ : ℤ)) ↔
    α 1 + α 4 = α 2 + α 3 := by
  apply LehmerHomomesy.consec3_linear_homomesic_iff <;> assumption

theorem lastEntry_not_homomesic {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (lastEntry (by omega) σ : ℤ)) := by
  apply LehmerHomomesy.lastEntry_not_homomesic <;> assumption

theorem firstLtLast_not_homomesic {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) =>
      (occFirstLtLast (by omega) σ : ℤ)) := by
  apply LehmerHomomesy.firstLtLast_not_homomesic <;> assumption

theorem startPair_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartPair pat σ : ℤ)) := by
  apply LehmerHomomesy.startPair_homomesic <;> assumption

theorem endBlock_homomesic {n : ℕ} (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occEndBlock pat σ : ℤ)) := by
  apply LehmerHomomesy.endBlock_homomesic <;> assumption

theorem startBlock_odd_homomesic {n : ℕ} (hn : Odd n)
    (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartBlock pat σ : ℤ)) := by
  apply LehmerHomomesy.startBlock_odd_homomesic <;> assumption

theorem startBlock_even_iff {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (pat : Equiv.Perm (Fin 3)) :
    IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartBlock pat σ : ℤ)) ↔
    pat = pat123 ∨ pat = pat321 := by
  apply LehmerHomomesy.startBlock_even_iff <;> assumption

theorem startClassical_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.startClassical_not_homomesic <;> assumption

theorem startConsec23_not_homomesic {n : ℕ} (hn : 6 ≤ n)
    (pat : Equiv.Perm (Fin 3)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occStartConsec23 pat σ : ℤ)) := by
  apply LehmerHomomesy.startConsec23_not_homomesic <;> assumption

theorem classical4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  apply LehmerHomomesy.classical4_single_not_homomesic <;> assumption

theorem consecutive4_single_not_homomesic {n : ℕ} (hn : 4 ≤ n)
    (pat : Equiv.Perm (Fin 4)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occConsecutive pat σ : ℤ)) := by
  apply LehmerHomomesy.consecutive4_single_not_homomesic <;> assumption

end LehmerHomomesy.Check

#print axioms LehmerHomomesy.Check.lehmerEquiv_apply
#print axioms LehmerHomomesy.Check.orbitFinset_card
#print axioms LehmerHomomesy.Check.projPerm_lehmerRot
#print axioms LehmerHomomesy.Check.two_mul_orbitPeriod_le_factorial
#print axioms LehmerHomomesy.Check.not_homomesic_single_at_len
#print axioms LehmerHomomesy.Check.classical2_homomesic
#print axioms LehmerHomomesy.Check.classical3_fourth_invariant
#print axioms LehmerHomomesy.Check.classical3_linear_homomesic_iff
#print axioms LehmerHomomesy.Check.classical3_single_not_homomesic
#print axioms LehmerHomomesy.Check.vincAB_C_homomesic
#print axioms LehmerHomomesy.Check.vincA_BC_linear_homomesic_iff
#print axioms LehmerHomomesy.Check.vincA_BC_single_not_homomesic
#print axioms LehmerHomomesy.Check.consec3_linear_homomesic_iff
#print axioms LehmerHomomesy.Check.lastEntry_not_homomesic
#print axioms LehmerHomomesy.Check.firstLtLast_not_homomesic
#print axioms LehmerHomomesy.Check.startPair_homomesic
#print axioms LehmerHomomesy.Check.endBlock_homomesic
#print axioms LehmerHomomesy.Check.startBlock_odd_homomesic
#print axioms LehmerHomomesy.Check.startBlock_even_iff
#print axioms LehmerHomomesy.Check.startClassical_not_homomesic
#print axioms LehmerHomomesy.Check.startConsec23_not_homomesic
#print axioms LehmerHomomesy.Check.classical4_single_not_homomesic
#print axioms LehmerHomomesy.Check.consecutive4_single_not_homomesic
#print axioms LehmerHomomesy.occClassical_identity
#print axioms LehmerHomomesy.occClassical_identity_zero
#print axioms LehmerHomomesy.orbit_six_card
