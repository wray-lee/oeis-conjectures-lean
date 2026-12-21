import Proofs.FindStat494

/-! Check all public statements, exact frozen signatures, and axioms for FindStat494. -/

example {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FindStat494.compPerm (FindStat494.compPerm σ) = σ :=
  FindStat494.compPerm_involutive σ
#print axioms FindStat494.compPerm_involutive

example {n : ℕ} (hn0 : n ≠ 0) (hn : Even n) (σ : Equiv.Perm (Fin n)) :
    FindStat494.compPerm σ ≠ σ :=
  FindStat494.compPerm_no_fixed_point hn0 hn σ
#print axioms FindStat494.compPerm_no_fixed_point

example : ((FindStat494.altSum 30 : ℤ) : ZMod 31) = 10 :=
  FindStat494.altSum_30_mod_31
#print axioms FindStat494.altSum_30_mod_31

example : FindStat494.altSum 30 ≠ 0 :=
  FindStat494.altSum_30_ne_zero
#print axioms FindStat494.altSum_30_ne_zero

example (g : Equiv.Perm (Fin 30) → Equiv.Perm (Fin 30))
    (hfp : ∀ σ, g σ ≠ σ) :
    FindStat494.altSum 30 ≠ ((Finset.univ.filter fun σ => g σ = σ).card : ℤ) :=
  FindStat494.refute_csp_30 g hfp
#print axioms FindStat494.refute_csp_30

example :
    FindStat494.altSum 30 ≠
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 30) => FindStat494.compPerm σ = σ).card : ℤ) :=
  FindStat494.not_csp_complement_30
#print axioms FindStat494.not_csp_complement_30

example : ¬ (∀ n : ℕ, 2 ≤ n → Even n → FindStat494.altSum n = 0) :=
  FindStat494.not_conjecture_6_39
#print axioms FindStat494.not_conjecture_6_39

