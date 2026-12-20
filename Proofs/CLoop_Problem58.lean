import Proofs.CLoop58Defs
import Proofs.CLoop58Loop
import Proofs.CLoop58Nuc

/-! Main theorem assembling the order-32 example (see `Proofs.CLoop58Defs`
for definitions and `Proofs.CLoop58Loop` / `Proofs.CLoop58Nuc` for the
C-identity and nucleus checks). -/

namespace CLoop58

/-- Main statement: the order-32 loop `C` in the remaining case of
Problem 5.8 is a nonflexible C-loop with nucleus exactly
`K = Z₂²` and quotient the order-8 Steiner loop `Q = Z₂³`
(the Fano Steiner loop); the projection is a homomorphism with
kernel `K`, `K` is normal, and `h : Q → C₂` (parity) is a nonzero
homomorphism. -/
theorem cloop_problem58_example :
    (∀ p : Fin 8 × (ZMod 2 × ZMod 2), cmul ce p = p ∧ cmul p ce = p) ∧
    (∀ p q r : Fin 8 × (ZMod 2 × ZMod 2), cmul p q = cmul p r → q = r) ∧
    (∀ p q r : Fin 8 × (ZMod 2 × ZMod 2), cmul q p = cmul r p → q = r) ∧
    (∀ x y z : Fin 8 × (ZMod 2 × ZMod 2),
      cmul x (cmul y (cmul y z)) = cmul (cmul (cmul x y) y) z) ∧
    (∃ x y : Fin 8 × (ZMod 2 × ZMod 2), cmul x (cmul y x) ≠ cmul (cmul x y) x) ∧
    (∀ a : ZMod 2 × ZMod 2,
      (∀ u v : Fin 8 × (ZMod 2 × ZMod 2),
        cmul (cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v =
          cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧
      (∀ u v : Fin 8 × (ZMod 2 × ZMod 2),
        cmul (cmul u ((0, a) : Fin 8 × (ZMod 2 × ZMod 2))) v =
          cmul u (cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧
      (∀ u v : Fin 8 × (ZMod 2 × ZMod 2),
        cmul (cmul u v) ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) =
          cmul u (cmul v ((0, a) : Fin 8 × (ZMod 2 × ZMod 2))))) ∧
    (∀ p : Fin 8 × (ZMod 2 × ZMod 2), p.1 ≠ 0 →
      ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul p u) v = cmul p (cmul u v)) ∧
      ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u p) v = cmul u (cmul p v)) ∧
      ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) p = cmul u (cmul v p))) ∧
    normalK ∧
    (∀ u v : Fin 8 × (ZMod 2 × ZMod 2),
      cproj (cmul u v) = qmul (cproj u) (cproj v)) ∧
    (∀ p : Fin 8 × (ZMod 2 × ZMod 2), cproj p = 0 ↔ inK p) ∧
    (∀ x y : Fin 8, qmul x x = 0 ∧ qmul x y = qmul y x ∧ qmul x (qmul x y) = y) ∧
    (∃ x : Fin 8, hpar x ≠ 0) ∧
    (∀ x y : Fin 8, hpar (qmul x y) = hpar x + hpar y) := by
  refine ⟨fun p => ⟨c_identity_left p, c_identity_right p⟩,
    c_latin_left_inj, c_latin_right_inj, c_loop_id,
    ⟨(1, (0, 0)), (2, (0, 0)), c_nonflexible⟩, ?_, ?_,
    normalK_proof, proj_hom, fun p => (proj_kernel p).symm, q_steiner,
    hpar_nonzero, hpar_hom⟩
  · exact k_in_nuclei
  · exact outside_fails_nuclei

end CLoop58
