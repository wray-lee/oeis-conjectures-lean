import Proofs.DetProd
import Proofs.DetRigidAlg

/-!
# Infinite rings with finite determining number

For every `k` there is an infinite commutative ring, not a domain, whose zero-divisor graph has
determining number exactly `k`. This answers Problem 5.1 of Sabeel and Paramasivam.
-/

namespace ZeroDivDet

theorem exists_infinite_detNum_eq (k : ℕ) : ∃ (R : Type) (_ : CommRing R),
    Infinite R ∧ ¬ IsDomain R ∧ detNum (zeroDivGraph R) = (k : ℕ∞) := by
  obtain ⟨B, _, hinf, hat, hrig⟩ := exists_rigid_atomless_booleanRing
  refine ⟨B × (Fin (2 ^ k) → ZMod 2), inferInstance, inferInstance, fun h => ?_, ?_⟩
  · have hne : Nontrivial B := Infinite.instNontrivial B
    have h0 : ((1 : B), (0 : Fin (2 ^ k) → ZMod 2)) * (0, 1) = 0 := by
      refine Prod.ext ?_ ?_ <;> simp
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact one_ne_zero (congrArg Prod.fst h1)
    · have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
      exact one_ne_zero (α := Fin (2 ^ k) → ZMod 2) (congrArg Prod.snd h1)
  · rw [detNum_prod_fin B hat hrig, Nat.clog_pow 2 k one_lt_two]

end ZeroDivDet
