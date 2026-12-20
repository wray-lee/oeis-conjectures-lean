import Proofs.ConjAW_Edges

namespace ConjAW

/-!
Graphs and the representation relation for general A. The number of vertices and the cut
width are parametrised. The layer bound in the cut all-ones condition changes from the
A=5 bound `i<5` to `i<2⌊A/2⌋+1` (the all-ones width): `A+1` for even A, and `A` for odd A.
-/

open Finset SimpleGraph
open Leaper

variable {A d r : ℕ}

/-- Projection graph (corresponding to `w5Graph`), with parametrised step lengths and vertex number. -/
abbrev graphW (A d r : ℕ) : SimpleGraph (Fin (nVert A d r)) :=
  piGraph (aA A d r) (bA A d r) (nVert A d r)

/-- Cut all-ones width: `w = 2⌊A/2⌋+1`. -/
def cutWidth (A : ℕ) : ℕ := 2 * (A / 2) + 1

theorem cutWidth_even {A : ℕ} : cutWidth (2 * A) = 2 * A + 1 := by
  unfold cutWidth
  simp

theorem cutWidth_odd {A : ℕ} : cutWidth (2 * A + 1) = 2 * A + 1 := by
  unfold cutWidth
  have e : (2 * A + 1) / 2 = A := by omega
  rw [e]

/-- Representation relation (corresponding to `w5RepE`): the edge set is a subset of the graph
edges, and the selection of every directed arc agrees with the word edge-selection predicate.
The predicate uses `Model.selectedW` and the parametrised mask family from Local/Masks. -/
def repW {A d r : ℕ} (W : WordW A d) (masks : Bits → List ℕ) (E : edgesW A d r) : Prop :=
  E ⊆ (graphW A d r).edgeFinset ∧
  ∀ u < hgtA A d r, ∀ i s,
    useW (A := A) (d := d) (r := r) E u i s ↔
      selectedW r W masks (colsW A d r true) u i s

/-- Cut all-ones (corresponding to `w5I`): in the general form the cut column is the head column
`shiftCol A d r x 0` of the shift segment, and the out-degree at the first `cutWidth(A)` layers is
exactly 1. -/
def IW (A d r : ℕ) (E : edgesW A d r) : Prop :=
  ∀ x < d, ∀ i < cutWidth A, degW (A := A) (d := d) (r := r) E (shiftCol A d r x 0) i = 1

/-- Two-factor (corresponding to `w5Two`, in parameter-independent form). -/
def twoW (A d r : ℕ) (E : edgesW A d r) : Prop :=
  E ⊆ (graphW A d r).edgeFinset ∧
  ∀ v : Fin (nVert A d r), (E.filter fun e => v ∈ e).card = 2

/-- Monochromaticity (corresponding to `w5Mono`): a Boolean colouring constant along edges is constant. -/
def monoW (A d r : ℕ) (E : edgesW A d r) : Prop :=
  ∀ f : Fin (nVert A d r) → Bool,
    (∀ v w, s(v, w) ∈ E → f v = f w) → ∀ v w, f v = f w

/-- Lower bound `3≤nVert` for the vertex number (for the call of `w3_cycle_iff` in Cycle).
This follows from `nVert_eq` with `A≥2`, `d>2` and `r<d`, by monotonicity of multiplication. -/
theorem nVert_ge_three {A d r : ℕ} (hA : 2 ≤ A) (hd : 2 < d) (hr : r < d) :
    3 ≤ nVert A d r := by
  have hn := nVert_eq (A := A) (by omega) d r
  have hH : 9 ≤ hgtA A d r := by
    unfold hgtA
    have h1 : 3 * 3 ≤ (2 * A - 1) * d := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2 : 2 * 9 ≤ A * hgtA A d r := Nat.mul_le_mul hA hH
  omega

#print axioms cutWidth_even
#print axioms nVert_ge_three
end ConjAW
