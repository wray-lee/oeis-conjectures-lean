import Proofs.ToricPath_Translate
import Proofs.ToricPath_Dim
import Proofs.ToricPath_Index

/-! Statement and axiom check: every main statement is restated and closed by the library theorem. -/

namespace ToricPromotionPath.Check

variable {n : ℕ} [NeZero n]

theorem pattern_translate_homomesic (hn : 3 ≤ n) {k m : ℕ} (ι ι' : Fin m → Fin k)
    (hι : StrictMono ι) (h0 : ∀ a, 0 < (ι a).1) (h0' : ∀ a, 0 < (ι' a).1)
    (hgap : ∀ a b, (ι b).1 + (ι' a).1 = (ι' b).1 + (ι a).1) (h : (Fin m → Fin m → Prop) → ℚ) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
      (h (fun a b => q.symm (ι a) < q.symm (ι b)) - h (fun a b => q.symm (ι' a) < q.symm (ι' b))) *
        patternCount q σ) 0 :=
  ToricPromotionPath.pattern_translate_homomesic hn ι ι' hι h0 h0' hgap h

theorem pattern_pair_finrank {k : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) :
    ∃ S : Submodule ℚ ({p : Fin k × Fin k // 0 < p.1.1 ∧ p.1 < p.2} → ℚ),
      (∀ a, a ∈ S ↔ ∃ μ, IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
        (∑ p, a p * if q.symm p.1.1 < q.symm p.1.2 then (1 : ℚ) else 0) * patternCount q σ) μ) ∧
      Module.finrank ℚ S = (k - 1).choose 2 - (k - 2) + (k - 3) / 2 :=
  ToricPromotionPath.pattern_pair_finrank hk hn

theorem symmetric_finrank {n k : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) :
    ∃ S : Submodule ℚ (Fin (k - 2) → ℚ),
      (∀ A, A ∈ S ↔ ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        ∑ e : Fin (k - 2), A e * ((d - 1).choose e * (n - d).choose (k - 1 - e) : ℕ) =
          ∑ e : Fin (k - 2), A e * ((n - 1 - d - 1).choose e * (n - (n - 1 - d)).choose (k - 1 - e) : ℕ)) ∧
      Module.finrank ℚ S = (k - 3) / 2 :=
  ToricPromotionPath.symmetric_finrank hk hn

theorem pattern_family_homomesic (hn : 3 ≤ n) {k : ℕ} (i j i' j' : Fin k) (hi : 0 < i.1) (hi' : 0 < i'.1)
    (hij : i < j) (hgap : j.1 + i'.1 = j'.1 + i.1) :
    IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) - if q.symm i' < q.symm j' then 1 else 0) *
        patternCount q σ) 0 :=
  ToricPromotionPath.pattern_family_homomesic hn i j i' j' hi hi' hij hgap

theorem pattern_family_nonconstant {k : ℕ} (hk : k ≤ n) (i j i' j' : Fin k) (hij : i < j) (hij' : i' < j')
    (hne : i ≠ i') (hgap : j.1 + i'.1 = j'.1 + i.1) :
    ∃ σ : Equiv.Perm (Fin n), (∑ q : Equiv.Perm (Fin k),
      ((if q.symm i < q.symm j then (1 : ℚ) else 0) - if q.symm i' < q.symm j' then 1 else 0) *
        patternCount q σ) ≠ 0 :=
  ToricPromotionPath.pattern_family_nonconstant hk i j i' j' hij hij' hne hgap

end ToricPromotionPath.Check

#print axioms ToricPromotionPath.Check.pattern_translate_homomesic
#print axioms ToricPromotionPath.Check.pattern_pair_finrank
#print axioms ToricPromotionPath.Check.symmetric_finrank
#print axioms ToricPromotionPath.Check.pattern_family_homomesic
#print axioms ToricPromotionPath.Check.pattern_family_nonconstant
