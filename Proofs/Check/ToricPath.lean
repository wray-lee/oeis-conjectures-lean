import Proofs.ToricPath_Period

/-! Statement and axiom check for the orbit-length theorem: the statement is restated and closed by the
library theorem. The other statements are checked in `Check/ToricPathPairs` and `Check/ToricPathPatterns`. -/

namespace ToricPromotionPath.Check

variable {n : ℕ} [NeZero n]

/-- Every orbit has size `n - 1` (Defant, Theorem 1.3, for the path). -/
theorem minimalPeriod_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.minimalPeriod toric σ = n - 1 :=
  ToricPromotionPath.minimalPeriod_toric hn σ

end ToricPromotionPath.Check

#print axioms ToricPromotionPath.Check.minimalPeriod_toric
