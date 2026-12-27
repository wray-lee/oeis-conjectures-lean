import Proofs.LcCore
import Papers.arxiv_2408_05509.Basic

/-!
# Linear complementary equi-dual codes

A code C of length n over a field F is linear complementary equi-dual (LCED) if some coordinate
permutation of its dual is a complement of C. We prove Conjecture 1 of arXiv:2408.05509: C is
LCED unless the all-ones vector lies in C ∩ C^⊥. The definitions and the converse come from the
formalization of that paper in google-deepmind/formal-papers-2024.
-/

namespace Lced

open Module Submodule TauCeti Papers.arxiv_2408_05509

variable {F ι : Type*} [Field F] [Fintype ι]

lemma sup_dual_dual (C : Submodule F (ι → F)) :
    (C ⊔ C.euclideanDual).euclideanDual = C ⊓ C.euclideanDual := by
  rw [euclideanDual_sup, euclideanDual_euclideanDual, inf_comm]

lemma isLCED_iff_exists (C : LinearCode F ι) :
    IsLCED C ↔ ∃ σ : Equiv.Perm ι, IsCompl C (pm σ C.euclideanDual) := by
  constructor
  · rintro ⟨D, hD, hC⟩
    obtain ⟨e, rfl⟩ := hD.symm
    exact ⟨e.symm, hC⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, IsPermutationEquivalent.symm ⟨σ.symm, rfl⟩, hσ⟩

/-- A code is LCED if and only if the all-ones vector is not in C ∩ C^⊥. -/
theorem isLCED_iff [Nonempty ι] (C : LinearCode F ι) :
    IsLCED C ↔ allOnes F ι ∉ C ⊓ C.euclideanDual := by
  classical
  rw [isLCED_iff_exists, exists_isCompl_iff (finrank_add_finrank_euclideanDual C), sup_dual_dual]
  exact and_self_iff

/-- **Conjecture 1 of arXiv:2408.05509**, over every field. -/
theorem conjectureLCED : ConjectureLCED := by
  intro F _ n _ C h
  by_contra h'
  exact h ((isLCED_iff C).mpr h')

/-- If C is LCED, then the least number of coordinate transpositions that turn the dual code into
a complement of C is the dimension of C ∩ C^⊥. -/
theorem isLeast_hull [DecidableEq ι] [Nonempty ι] {C : LinearCode F ι} (hC : IsLCED C) :
    IsLeast {m | ∃ l : List (Equiv.Perm ι), (∀ τ ∈ l, τ.IsSwap) ∧ l.length = m ∧
      IsLCP C (pm l.prod C.euclideanDual)}
      (finrank F (C ⊓ C.euclideanDual : Submodule F (ι → F))) := by
  have h := (isLCED_iff C).mp hC
  exact isLeast_swaps (finrank_add_finrank_euclideanDual C) h (by rw [sup_dual_dual]; exact h)

/-- If the characteristic does not divide n, then every code of length n is LCED. -/
theorem isLCED_of_not_dvd {n : ℕ} (hn : ¬ ringChar F ∣ n) (C : LinearCode F (Fin n)) :
    IsLCED C :=
  isLCED_of_not_ringChar_dvd (conjectureLCED F) hn C

/-- Over a field with more than two elements every code has a complement that is monomially
equivalent to its dual. -/
theorem exists_monomial (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) {n : ℕ} (C : LinearCode F (Fin n)) :
    ∃ D : LinearCode F (Fin n), IsMonomialEquivalent D C.euclideanDual ∧ IsLCP C D :=
  exists_isMonomialEquivalent_euclideanDual_and_isLCP (conjectureLCED F) hF C

end Lced
