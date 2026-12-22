import Proofs.TrapezoidA4

/-!
Check file: every frozen statement restated and closed by the library theorem of the same
name, followed by the axiom report.
-/

namespace TrapezoidA4.Check

open TrapezoidA4
open scoped BigOperators Nat

theorem expected_ddeg_eq (b : ℕ) (hb : 4 ≤ b)
    (ν : Finset (TrapElem 4 b) → ℚ) (hν : IsToggleSymmetric b ν) :
    (4 + b : ℚ) * expect ν (fun I => (ddeg I : ℚ)) = 4 * b := by
  apply TrapezoidA4.expected_ddeg_eq <;> assumption

theorem ddeg_mesic (b : ℕ) (hb : 4 ≤ b) (I : Finset (TrapElem 4 b))
    (hI : I ∈ ideals b) :
    (4 + b : ℤ) * (∑ J ∈ orbitOf b I, (ddeg J : ℤ)) =
      4 * b * (orbitOf b I).card := by
  apply TrapezoidA4.ddeg_mesic <;> assumption

theorem hopkins_orbit_average (b : ℕ) (hb : 4 ≤ b) (I : Finset (TrapElem 4 b))
    (hI : I ∈ ideals b) :
    (4 + b : ℤ) * (∑ J ∈ orbitOf b I, (ddeg J : ℤ)) =
      4 * b * (orbitOf b I).card := by
  apply TrapezoidA4.hopkins_orbit_average <;> assumption

theorem pointwise_toggle_identity (b : ℕ) (hb : 4 ≤ b) (p : Fin 4 → ℕ)
    (hp : IsIdealProfile b p) :
    ∃ c : Finset (TrapElem 4 b) → ℤ,
      (4 + b : ℤ) * (ddegProfile p) - 4 * b =
        ∑ A ∈ (Finset.univ : Finset (Finset (TrapElem 4 b))).filter IsAntichain,
          c A * tdiff p A := by
  apply TrapezoidA4.pointwise_toggle_identity <;> assumption

theorem profileOf_isIdealProfile (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    IsIdealProfile b (profileOf I) := by
  apply TrapezoidA4.profileOf_isIdealProfile <;> assumption

theorem ddegProfile_profileOf (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    ddegProfile (profileOf I) = (ddeg I : ℤ) := by
  apply TrapezoidA4.ddegProfile_profileOf <;> assumption

theorem tProfile_profileOf (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b)
    (A : Finset (TrapElem 4 b)) (hA : IsAntichain A) :
    tminusProfile (profileOf I) A = tminusIdeal I A ∧
    tplusProfile (profileOf I) A = tplusIdeal I A := by
  apply TrapezoidA4.tProfile_profileOf <;> assumption

theorem orbitOf_nonempty (b : ℕ) (I : Finset (TrapElem 4 b)) :
    I ∈ orbitOf b I ∧ 1 ≤ (orbitOf b I).card := by
  apply TrapezoidA4.orbitOf_nonempty <;> assumption

theorem orbitOf_covers (b : ℕ) (hb : 4 ≤ b)
    (I : Finset (TrapElem 4 b)) (hI : I ∈ ideals b) :
    (ideals b).card ≤ (4 * b)! ∧
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (4 * b)! ∧ (rowmotion b)^[k] I = I := by
  apply TrapezoidA4.orbitOf_covers <;> assumption

end TrapezoidA4.Check

#print axioms TrapezoidA4.Check.expected_ddeg_eq
#print axioms TrapezoidA4.Check.ddeg_mesic
#print axioms TrapezoidA4.Check.hopkins_orbit_average
#print axioms TrapezoidA4.Check.pointwise_toggle_identity
#print axioms TrapezoidA4.Check.profileOf_isIdealProfile
#print axioms TrapezoidA4.Check.ddegProfile_profileOf
#print axioms TrapezoidA4.Check.tProfile_profileOf
#print axioms TrapezoidA4.Check.orbitOf_nonempty
#print axioms TrapezoidA4.Check.orbitOf_covers
#print axioms TrapezoidA4.uniform_toggle_identity
#print axioms TrapezoidA4.mem_orbitOf
