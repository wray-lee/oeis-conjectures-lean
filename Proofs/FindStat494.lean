import Proofs.FindStat494_EvalInter

/-!
Main assembly: `altSum 30 = 10` in `ZMod 31`, hence nonzero, refuting
Conjecture 6.39 of Adams, Elder, Lafreniere, McNicholas, Striker, and Welch
(Mathematics of Computation, 2025, DOI 10.1090/mcom/4166, arXiv:2402.16251v2)
for FindStat Statistic 494 at `n = 30`.
-/

namespace FindStat494

theorem altSum_30_mod_31 : ((altSum 30 : ℤ) : ZMod 31) = 10 := by
  have h1 := weightedSum2_zero_mul_factorial (M := 30) (by decide)
  rw [weightedSum2_30_eq_21] at h1
  have hfac : ((Nat.factorial 30 : ℕ) : ZMod 31) = 30 := by decide
  rw [hfac] at h1
  rw [← h1]
  decide

theorem altSum_30_ne_zero : altSum 30 ≠ 0 := by
  intro h
  have h10 := altSum_30_mod_31
  rw [h, Int.cast_zero] at h10
  exact absurd h10 (by decide)

theorem refute_csp_30 (g : Equiv.Perm (Fin 30) → Equiv.Perm (Fin 30))
    (hfp : ∀ σ, g σ ≠ σ) :
    altSum 30 ≠ ((Finset.univ.filter fun σ => g σ = σ).card : ℤ) := by
  intro h
  have hzero : (Finset.univ.filter fun σ => g σ = σ) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact hfp σ hσ
  rw [hzero] at h
  simp only [Finset.card_empty, Nat.cast_zero] at h
  exact altSum_30_ne_zero h

theorem not_csp_complement_30 :
    altSum 30 ≠ ((Finset.univ.filter fun σ : Equiv.Perm (Fin 30) => compPerm σ = σ).card : ℤ) := by
  apply refute_csp_30
  intro σ
  exact compPerm_no_fixed_point (by decide) ⟨15, rfl⟩ σ

theorem not_conjecture_6_39 :
    ¬ (∀ n : ℕ, 2 ≤ n → Even n → altSum n = 0) := by
  intro h
  exact altSum_30_ne_zero (h 30 (by decide) ⟨15, rfl⟩)

end FindStat494
