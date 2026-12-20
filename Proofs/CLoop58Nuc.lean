import Proofs.CLoop58Defs
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 4000000

namespace CLoop58

set_option maxHeartbeats 800000 in
theorem knuc00 : (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v ((0, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)))) := by decide

set_option maxHeartbeats 800000 in
theorem knuc01 : (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v ((0, (0, 1)) : Fin 8 × (ZMod 2 × ZMod 2)))) := by decide

set_option maxHeartbeats 800000 in
theorem knuc10 : (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v ((0, (1, 0)) : Fin 8 × (ZMod 2 × ZMod 2)))) := by decide

set_option maxHeartbeats 800000 in
theorem knuc11 : (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v ((0, (1, 1)) : Fin 8 × (ZMod 2 × ZMod 2)))) := by decide

theorem k_in_nuclei (a : ZMod 2 × ZMod 2) : (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u ((0, a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v ((0, a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  obtain ⟨a1, a2⟩ := a
  fin_cases a1 <;> fin_cases a2
  · exact knuc00
  · exact knuc01
  · exact knuc10
  · exact knuc11

set_option maxHeartbeats 800000 in
theorem onuc1 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((1 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc2 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((2 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc3 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((3 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc4 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((4 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc5 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((5 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc6 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((6 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide
set_option maxHeartbeats 800000 in
theorem onuc7 (a : ZMod 2 × ZMod 2) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) u) v = cmul (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2))) v = cmul u (cmul (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)) = cmul u (cmul v (((7 : Fin 8), a) : Fin 8 × (ZMod 2 × ZMod 2)))) := by
  revert a
  decide

theorem outside_fails_nuclei (p : Fin 8 × (ZMod 2 × ZMod 2)) (hp : p.1 ≠ 0) : ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul p u) v = cmul p (cmul u v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u p) v = cmul u (cmul p v)) ∧ ¬ (∀ u v : Fin 8 × (ZMod 2 × ZMod 2), cmul (cmul u v) p = cmul u (cmul v p)) := by
  obtain ⟨x, a⟩ := p
  fin_cases x
  · exact absurd rfl hp
  · simpa using onuc1 a
  · simpa using onuc2 a
  · simpa using onuc3 a
  · simpa using onuc4 a
  · simpa using onuc5 a
  · simpa using onuc6 a
  · simpa using onuc7 a


-- First normality condition `pK ⊆ Kp`, as a single closed decide.
set_option maxHeartbeats 1600000 in
theorem normal1_all : ∀ p k : Fin 8 × (ZMod 2 × ZMod 2),
    k.1 = 0 → ∃ k' : Fin 8 × (ZMod 2 × ZMod 2),
      k'.1 = 0 ∧ cmul p k = cmul k' p := by decide

theorem normalK_proof : normalK := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hk
    exact normal1_all p k hk
  · intro p k y hk
    obtain ⟨kx, ka⟩ := k
    have hkx : kx = 0 := hk
    subst hkx
    revert p y ka
    unfold inK
    decide
  · intro p k y hk
    obtain ⟨kx, ka⟩ := k
    have hkx : kx = 0 := hk
    subst hkx
    revert p y ka
    unfold inK
    decide

theorem proj_hom (u v : Fin 8 × (ZMod 2 × ZMod 2)) :
    cproj (cmul u v) = qmul (cproj u) (cproj v) := rfl

theorem proj_kernel (p : Fin 8 × (ZMod 2 × ZMod 2)) :
    inK p ↔ cproj p = 0 := Iff.rfl

end CLoop58
