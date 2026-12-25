import Proofs.TutteFaces

/-! Axiom checks and sanity checks for the face numbers of the Tutte polytope. -/

open TutteFaces

#print axioms card_faces
#print axioms card_edges
#print axioms card_two_faces
#print axioms isExposed_iff_isExtreme

/-- The table of Konvalinka and Pak, rows `1` to `10`, with the polytope itself in the last entry. -/
example : (List.range 10).map (fun m => (List.range (m + 2)).map (fun d => fv (m + 1) d)) =
    [[2, 1], [4, 4, 1], [8, 13, 7, 1], [16, 37, 32, 11, 1], [32, 97, 117, 66, 16, 1],
      [64, 241, 375, 297, 121, 22, 1], [128, 577, 1103, 1130, 653, 204, 29, 1],
      [256, 1345, 3055, 3850, 2894, 1296, 323, 37, 1],
      [512, 3073, 8095, 12130, 11255, 6597, 2381, 487, 46, 1],
      [1024, 6913, 20735, 36050, 39865, 28960, 13766, 4117, 706, 56, 1]] := by
  decide +kernel

/-- For `n = 1` the polytope is the segment `[1 - q, 1 + t]`. -/
example (q t : ℝ) (hq : 0 < q) (x : Fin 1 → ℝ) :
    x ∈ tuttePolytope 1 q t ↔ 1 - q ≤ x 0 ∧ x 0 ≤ 1 + t := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 0 0 le_rfl
    simp at h1 h3
    exact ⟨by simpa using h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i j hj => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := by simpa using hj
    simp
    nlinarith
