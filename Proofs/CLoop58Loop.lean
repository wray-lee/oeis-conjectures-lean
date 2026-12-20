import Proofs.CLoop58Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

namespace CLoop58

theorem c_latin_left_inj (p q r : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul p q = cmul p r → q = r := by
  intro h
  simp only [cmul, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hq1 : q.1 = r.1 := qmul_inj_left p.1 q.1 r.1 h1
  have hq2 : q.2 = r.2 := by
    rw [hq1] at h2
    by_cases hp : p.1.val % 2 = 1
    · simp only [papply, hp, ↓reduceIte, pswap] at h2
      have hfst := congrArg Prod.fst h2
      have hsnd := congrArg Prod.snd h2
      simp only [Prod.fst_add, Prod.snd_add] at hfst hsnd
      exact Prod.ext (by linear_combination hsnd) (by linear_combination hfst)
    · simp only [papply, hp, ↓reduceIte] at h2
      linear_combination h2
  exact Prod.ext hq1 hq2

theorem c_latin_right_inj (p q r : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul q p = cmul r p → q = r := by
  intro h
  simp only [cmul, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hq1 : q.1 = r.1 := qmul_inj_right p.1 q.1 r.1 h1
  have hq2 : q.2 = r.2 := by
    rw [hq1] at h2
    linear_combination h2
  exact Prod.ext hq1 hq2


set_option maxHeartbeats 800000 in
theorem cloop_x0 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((0 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((0 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x1 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((1 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((1 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x2 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((2 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((2 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x3 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((3 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((3 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x4 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((4 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((4 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x5 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((5 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((5 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x6 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((6 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((6 : Fin 8), a) y) y) z := by
    revert a y z
    decide

set_option maxHeartbeats 800000 in
theorem cloop_x7 (a : ZMod 2 × ZMod 2) (y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul ((7 : Fin 8), a) (cmul y (cmul y z)) =
      cmul (cmul (cmul ((7 : Fin 8), a) y) y) z := by
    revert a y z
    decide

theorem c_loop_id (x y z : Fin 8 × (ZMod 2 × ZMod 2)) :
    cmul x (cmul y (cmul y z)) = cmul (cmul (cmul x y) y) z := by
  obtain ⟨x1, a⟩ := x
  fin_cases x1
  · exact cloop_x0 a y z
  · exact cloop_x1 a y z
  · exact cloop_x2 a y z
  · exact cloop_x3 a y z
  · exact cloop_x4 a y z
  · exact cloop_x5 a y z
  · exact cloop_x6 a y z
  · exact cloop_x7 a y z


theorem c_nonflexible :
    cmul ((1, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2))
        (cmul ((2, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) ((1, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2))) ≠
      cmul (cmul ((1, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) ((2, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)))
        ((1, (0, 0)) : Fin 8 × (ZMod 2 × ZMod 2)) := by
  decide

end CLoop58
