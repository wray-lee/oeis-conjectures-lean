import Proofs.ToricPath_Pairs

/-! Statement and axiom check: every main statement is restated and closed by the library theorem. -/

namespace ToricPromotionPath.Check

variable {n : ℕ} [NeZero n]

theorem toric_example : ∀ σ : Equiv.Perm (Fin 5),
    (List.ofFn σ = [3, 4, 0, 1, 2]) → List.ofFn (toric σ) = [2, 3, 4, 1, 0] :=
  ToricPromotionPath.toric_example

theorem before_toric (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (x y : Fin n) (hx : x ≠ 0) (hy : y ≠ 0) :
    Before (down x) (down y) (toric σ) ↔ Before x y σ :=
  ToricPromotionPath.before_toric hn σ x y hx hy

theorem pair_combination_homomesic_iff (hn : 3 ≤ n) (c : Fin n → Fin n → ℚ) :
    (∃ μ, IsHomomesic toric (fun σ : Equiv.Perm (Fin n) =>
        ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then c x y else 0) μ) ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        (∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d = y.1 then c x y else 0) =
          ∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + (n - 1 - d) = y.1 then c x y else 0 :=
  ToricPromotionPath.pair_combination_homomesic_iff hn c

theorem before_antipode_homomesic {m : ℕ} (hm : 1 ≤ m) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin (2 * m + 1)) =>
      if Before ⟨1, by omega⟩ ⟨m + 1, by omega⟩ σ then 1 else 0) (1 / 2) :=
  ToricPromotionPath.before_antipode_homomesic hm

theorem noninversion_sum_homomesic (hn : 3 ≤ n) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) =>
      ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then ((y.1 : ℚ) - x.1) else 0)
      ((n : ℚ) * (n - 1) * (n - 2) / 12) :=
  ToricPromotionPath.noninversion_sum_homomesic hn

end ToricPromotionPath.Check

#print axioms ToricPromotionPath.Check.toric_example
#print axioms ToricPromotionPath.Check.before_toric
#print axioms ToricPromotionPath.Check.pair_combination_homomesic_iff
#print axioms ToricPromotionPath.Check.before_antipode_homomesic
#print axioms ToricPromotionPath.Check.noninversion_sum_homomesic
