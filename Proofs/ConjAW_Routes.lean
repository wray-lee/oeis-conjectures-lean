import Proofs.ConjAW_RoutesBase
import Proofs.ConjAW_Pairings

namespace ConjAW

theorem routeExistsW {A : ℕ} (hA : 2 ≤ A) (x : Bits) (hx : isS A x ∨ x = letterB A)
    (hgood : Good (pairOfLinks (leftLinks A x) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_left hA x))
      (pairOfLinks (rightLinks A x) (cutWidthW A) (by unfold cutWidthW; omega)
              (pairingOfLinks_right hA x))) :
    let ps := shiftSpecsW A (decide (x = letterB A))
    let ms := masksW A x
    let w := cutWidthW A
    (∀ i < w, ∃ ws, walkW ps ms (0, repOf (leftLinks A x) i) (0, i) ws = true) ∧
    (∀ i < w, ∃ ws, walkW ps ms (ps.length, repOf (rightLinks A x) i) (ps.length, i) ws = true) ∧
    (∃ ws, walkW ps ms (ps.length, freeOf (rightLinks A x) w) (0, freeOf (leftLinks A x) w) ws = true) := by
  obtain ⟨hL, hR, hT⟩ := letter_walks hA x hx
  refine ⟨?_, ?_, hT⟩
  · intro i hi
    unfold repOf
    rcases le_total i (mateOf (leftLinks A x) i) with h | h
    · rw [min_eq_left h]
      exact ⟨[], by simp [walkW]⟩
    · rw [min_eq_right h]
      exact hL i hi
  · intro i hi
    unfold repOf
    rcases le_total i (mateOf (rightLinks A x) i) with h | h
    · rw [min_eq_left h]
      exact ⟨[], by simp [walkW]⟩
    · rw [min_eq_right h]
      exact hR i hi

#print axioms routeExistsW
end ConjAW
