import Proofs.FindStat494_EvalData

/-!
Exact evaluation of the 10 interleaving sums `interSum I` (for `I : Fin 10`)
using the rank-1 factorizations of `crossSign` and the cut-at-3 bucketed
Nat contractions `pairEval0N` and `pairEval2N`.
-/

namespace FindStat494

theorem pair_I0_g0 : pairEval0N Q_V0 Q_V0 = 13 := by decide +kernel
theorem interSum_0_eq :
    interSum (0 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 13 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (0 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V0 p : ZMod 31), fun p => (V0 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval 0 (linCombPoly (fun p => (V0 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V0 p : ZMod 31)) (fun p => toPoly (PLit p))) = (13 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, linComb_V0_eq,
      ← pairEval0N_cast, pair_I0_g0]
    rfl
  rw [hg0]

theorem pair_I1_g0 : pairEval2N 1 Q_V1 Q_V2 = 0 := by decide +kernel
theorem pair_I1_g1 : pairEval2N 1 Q_V3 Q_V4 = 0 := by decide +kernel
theorem pair_I1_g2 : pairEval2N 1 Q_V5 Q_V6 = 22 := by decide +kernel
theorem interSum_1_eq :
    interSum (1 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 22 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (1 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V1 p : ZMod 31), fun p => (V2 p : ZMod 31)), (fun p => (V3 p : ZMod 31), fun p => (V4 p : ZMod 31)), (fun p => (V5 p : ZMod 31), fun p => (V6 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (1 : Fin 20) (linCombPoly (fun p => (V1 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V2 p : ZMod 31)) (fun p => toPoly (PLit p))) = (0 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V1_eq, linComb_V2_eq,
      ← pairEval2N_cast (1 : Fin 20) (by decide), pair_I1_g0]
    rfl
  have hg1 : pairEval (1 : Fin 20) (linCombPoly (fun p => (V3 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V4 p : ZMod 31)) (fun p => toPoly (PLit p))) = (0 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V3_eq, linComb_V4_eq,
      ← pairEval2N_cast (1 : Fin 20) (by decide), pair_I1_g1]
    rfl
  have hg2 : pairEval (1 : Fin 20) (linCombPoly (fun p => (V5 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V6 p : ZMod 31)) (fun p => toPoly (PLit p))) = (22 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V5_eq, linComb_V6_eq,
      ← pairEval2N_cast (1 : Fin 20) (by decide), pair_I1_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I2_g0 : pairEval2N 2 Q_V1 Q_V0 = 27 := by decide +kernel
theorem pair_I2_g1 : pairEval2N 2 Q_V3 Q_V7 = 10 := by decide +kernel
theorem pair_I2_g2 : pairEval2N 2 Q_V5 Q_V8 = 19 := by decide +kernel
theorem interSum_2_eq :
    interSum (2 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 25 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (2 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V1 p : ZMod 31), fun p => (V0 p : ZMod 31)), (fun p => (V3 p : ZMod 31), fun p => (V7 p : ZMod 31)), (fun p => (V5 p : ZMod 31), fun p => (V8 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (2 : Fin 20) (linCombPoly (fun p => (V1 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V0 p : ZMod 31)) (fun p => toPoly (PLit p))) = (27 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V1_eq, linComb_V0_eq,
      ← pairEval2N_cast (2 : Fin 20) (by decide), pair_I2_g0]
    rfl
  have hg1 : pairEval (2 : Fin 20) (linCombPoly (fun p => (V3 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V7 p : ZMod 31)) (fun p => toPoly (PLit p))) = (10 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V3_eq, linComb_V7_eq,
      ← pairEval2N_cast (2 : Fin 20) (by decide), pair_I2_g1]
    rfl
  have hg2 : pairEval (2 : Fin 20) (linCombPoly (fun p => (V5 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V8 p : ZMod 31)) (fun p => toPoly (PLit p))) = (19 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V5_eq, linComb_V8_eq,
      ← pairEval2N_cast (2 : Fin 20) (by decide), pair_I2_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I3_g0 : pairEval2N 3 Q_V9 Q_V2 = 4 := by decide +kernel
theorem interSum_3_eq :
    interSum (3 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 4 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (3 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V9 p : ZMod 31), fun p => (V2 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (3 : Fin 20) (linCombPoly (fun p => (V9 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V2 p : ZMod 31)) (fun p => toPoly (PLit p))) = (4 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V9_eq, linComb_V2_eq,
      ← pairEval2N_cast (3 : Fin 20) (by decide), pair_I3_g0]
    rfl
  rw [hg0]

theorem pair_I4_g0 : pairEval2N 4 Q_V10 Q_V11 = 4 := by decide +kernel
theorem pair_I4_g1 : pairEval2N 4 Q_V12 Q_V13 = 30 := by decide +kernel
theorem pair_I4_g2 : pairEval2N 4 Q_V14 Q_V15 = 22 := by decide +kernel
theorem interSum_4_eq :
    interSum (4 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 25 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (4 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V10 p : ZMod 31), fun p => (V11 p : ZMod 31)), (fun p => (V12 p : ZMod 31), fun p => (V13 p : ZMod 31)), (fun p => (V14 p : ZMod 31), fun p => (V15 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (4 : Fin 20) (linCombPoly (fun p => (V10 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V11 p : ZMod 31)) (fun p => toPoly (PLit p))) = (4 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V10_eq, linComb_V11_eq,
      ← pairEval2N_cast (4 : Fin 20) (by decide), pair_I4_g0]
    rfl
  have hg1 : pairEval (4 : Fin 20) (linCombPoly (fun p => (V12 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V13 p : ZMod 31)) (fun p => toPoly (PLit p))) = (30 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V12_eq, linComb_V13_eq,
      ← pairEval2N_cast (4 : Fin 20) (by decide), pair_I4_g1]
    rfl
  have hg2 : pairEval (4 : Fin 20) (linCombPoly (fun p => (V14 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V15 p : ZMod 31)) (fun p => toPoly (PLit p))) = (22 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V14_eq, linComb_V15_eq,
      ← pairEval2N_cast (4 : Fin 20) (by decide), pair_I4_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I5_g0 : pairEval2N 5 Q_V16 Q_V4 = 2 := by decide +kernel
theorem pair_I5_g1 : pairEval2N 5 Q_V17 Q_V18 = 30 := by decide +kernel
theorem pair_I5_g2 : pairEval2N 5 Q_V19 Q_V6 = 1 := by decide +kernel
theorem pair_I5_g3 : pairEval2N 5 Q_V20 Q_V21 = 21 := by decide +kernel
theorem pair_I5_g4 : pairEval2N 5 Q_V22 Q_V23 = 30 := by decide +kernel
theorem pair_I5_g5 : pairEval2N 5 Q_V24 Q_V25 = 30 := by decide +kernel
theorem interSum_5_eq :
    interSum (5 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 21 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (5 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V16 p : ZMod 31), fun p => (V4 p : ZMod 31)), (fun p => (V17 p : ZMod 31), fun p => (V18 p : ZMod 31)), (fun p => (V19 p : ZMod 31), fun p => (V6 p : ZMod 31)), (fun p => (V20 p : ZMod 31), fun p => (V21 p : ZMod 31)), (fun p => (V22 p : ZMod 31), fun p => (V23 p : ZMod 31)), (fun p => (V24 p : ZMod 31), fun p => (V25 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V16 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V4 p : ZMod 31)) (fun p => toPoly (PLit p))) = (2 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V16_eq, linComb_V4_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g0]
    rfl
  have hg1 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V17 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V18 p : ZMod 31)) (fun p => toPoly (PLit p))) = (30 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V17_eq, linComb_V18_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g1]
    rfl
  have hg2 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V19 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V6 p : ZMod 31)) (fun p => toPoly (PLit p))) = (1 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V19_eq, linComb_V6_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g2]
    rfl
  have hg3 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V20 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V21 p : ZMod 31)) (fun p => toPoly (PLit p))) = (21 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V20_eq, linComb_V21_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g3]
    rfl
  have hg4 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V22 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V23 p : ZMod 31)) (fun p => toPoly (PLit p))) = (30 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V22_eq, linComb_V23_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g4]
    rfl
  have hg5 : pairEval (5 : Fin 20) (linCombPoly (fun p => (V24 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V25 p : ZMod 31)) (fun p => toPoly (PLit p))) = (30 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V24_eq, linComb_V25_eq,
      ← pairEval2N_cast (5 : Fin 20) (by decide), pair_I5_g5]
    rfl
  rw [hg0, hg1, hg2, hg3, hg4, hg5]
  decide

theorem pair_I6_g0 : pairEval2N 6 Q_V26 Q_V11 = 21 := by decide +kernel
theorem pair_I6_g1 : pairEval2N 6 Q_V27 Q_V2 = 3 := by decide +kernel
theorem pair_I6_g2 : pairEval2N 6 Q_V28 Q_V13 = 10 := by decide +kernel
theorem interSum_6_eq :
    interSum (6 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 3 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (6 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V26 p : ZMod 31), fun p => (V11 p : ZMod 31)), (fun p => (V27 p : ZMod 31), fun p => (V2 p : ZMod 31)), (fun p => (V28 p : ZMod 31), fun p => (V13 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (6 : Fin 20) (linCombPoly (fun p => (V26 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V11 p : ZMod 31)) (fun p => toPoly (PLit p))) = (21 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V26_eq, linComb_V11_eq,
      ← pairEval2N_cast (6 : Fin 20) (by decide), pair_I6_g0]
    rfl
  have hg1 : pairEval (6 : Fin 20) (linCombPoly (fun p => (V27 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V2 p : ZMod 31)) (fun p => toPoly (PLit p))) = (3 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V27_eq, linComb_V2_eq,
      ← pairEval2N_cast (6 : Fin 20) (by decide), pair_I6_g1]
    rfl
  have hg2 : pairEval (6 : Fin 20) (linCombPoly (fun p => (V28 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V13 p : ZMod 31)) (fun p => toPoly (PLit p))) = (10 : ZMod 31) := by
    rw [← toPoly_linCombPolyN, ← toPoly_linCombPolyN, linComb_V28_eq, linComb_V13_eq,
      ← pairEval2N_cast (6 : Fin 20) (by decide), pair_I6_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I7_g0 : pairEval2N 12 Q_V7 Q_V10 = 11 := by decide +kernel
theorem pair_I7_g1 : pairEval2N 12 Q_V8 Q_V12 = 5 := by decide +kernel
theorem pair_I7_g2 : pairEval2N 12 Q_V29 Q_V14 = 24 := by decide +kernel
theorem interSum_7_eq :
    interSum (7 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 9 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (7 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V10 p : ZMod 31), fun p => (V7 p : ZMod 31)), (fun p => (V12 p : ZMod 31), fun p => (V8 p : ZMod 31)), (fun p => (V14 p : ZMod 31), fun p => (V29 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (7 : Fin 20) (linCombPoly (fun p => (V10 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V7 p : ZMod 31)) (fun p => toPoly (PLit p))) = (11 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V10_eq, linComb_V7_eq]
    change pairEval (12 : Fin 20) (toPoly Q_V7) (toPoly Q_V10) = _
    rw [← pairEval2N_cast (12 : Fin 20) (by decide), pair_I7_g0]
    rfl
  have hg1 : pairEval (7 : Fin 20) (linCombPoly (fun p => (V12 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V8 p : ZMod 31)) (fun p => toPoly (PLit p))) = (5 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V12_eq, linComb_V8_eq]
    change pairEval (12 : Fin 20) (toPoly Q_V8) (toPoly Q_V12) = _
    rw [← pairEval2N_cast (12 : Fin 20) (by decide), pair_I7_g1]
    rfl
  have hg2 : pairEval (7 : Fin 20) (linCombPoly (fun p => (V14 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V29 p : ZMod 31)) (fun p => toPoly (PLit p))) = (24 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V14_eq, linComb_V29_eq]
    change pairEval (12 : Fin 20) (toPoly Q_V29) (toPoly Q_V14) = _
    rw [← pairEval2N_cast (12 : Fin 20) (by decide), pair_I7_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I8_g0 : pairEval2N 11 Q_V18 Q_V26 = 21 := by decide +kernel
theorem pair_I8_g1 : pairEval2N 11 Q_V0 Q_V27 = 3 := by decide +kernel
theorem pair_I8_g2 : pairEval2N 11 Q_V21 Q_V28 = 10 := by decide +kernel
theorem interSum_8_eq :
    interSum (8 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 3 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (8 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V26 p : ZMod 31), fun p => (V18 p : ZMod 31)), (fun p => (V27 p : ZMod 31), fun p => (V0 p : ZMod 31)), (fun p => (V28 p : ZMod 31), fun p => (V21 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (8 : Fin 20) (linCombPoly (fun p => (V26 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V18 p : ZMod 31)) (fun p => toPoly (PLit p))) = (21 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V26_eq, linComb_V18_eq]
    change pairEval (11 : Fin 20) (toPoly Q_V18) (toPoly Q_V26) = _
    rw [← pairEval2N_cast (11 : Fin 20) (by decide), pair_I8_g0]
    rfl
  have hg1 : pairEval (8 : Fin 20) (linCombPoly (fun p => (V27 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V0 p : ZMod 31)) (fun p => toPoly (PLit p))) = (3 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V27_eq, linComb_V0_eq]
    change pairEval (11 : Fin 20) (toPoly Q_V0) (toPoly Q_V27) = _
    rw [← pairEval2N_cast (11 : Fin 20) (by decide), pair_I8_g1]
    rfl
  have hg2 : pairEval (8 : Fin 20) (linCombPoly (fun p => (V28 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V21 p : ZMod 31)) (fun p => toPoly (PLit p))) = (10 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V28_eq, linComb_V21_eq]
    change pairEval (11 : Fin 20) (toPoly Q_V21) (toPoly Q_V28) = _
    rw [← pairEval2N_cast (11 : Fin 20) (by decide), pair_I8_g2]
    rfl
  rw [hg0, hg1, hg2]
  decide

theorem pair_I9_g0 : pairEval2N 10 Q_V2 Q_V15 = 4 := by decide +kernel
theorem interSum_9_eq :
    interSum (9 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) = 4 := by
  have hP : (fun p : Fin 6 => collapsePoly p (stateAfter 12)) = fun p => toPoly (PLit p) :=
    funext collapsePoly_stateAfter12
  rw [hP]
  rw [interSum_eq_groups (9 : Fin 20) (fun p => toPoly (PLit p)) [(fun p => (V15 p : ZMod 31), fun p => (V2 p : ZMod 31))] (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hg0 : pairEval (9 : Fin 20) (linCombPoly (fun p => (V15 p : ZMod 31)) (fun p => toPoly (PLit p)))
      (linCombPoly (fun p => (V2 p : ZMod 31)) (fun p => toPoly (PLit p))) = (4 : ZMod 31) := by
    rw [← pairEval_compInter, ← toPoly_linCombPolyN, ← toPoly_linCombPolyN,
      linComb_V15_eq, linComb_V2_eq]
    change pairEval (10 : Fin 20) (toPoly Q_V2) (toPoly Q_V15) = _
    rw [← pairEval2N_cast (10 : Fin 20) (by decide), pair_I9_g0]
    rfl
  rw [hg0]

theorem weightedSum2_30_eq_21 :
    weightedSum2 (M := 30) (fun _ => 0) allPat allPat = 21 := by
  rw [glue_fin6_ten, Fin.sum_univ_def]
  change (-2 : ZMod 31) * (
    interSum (0 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (1 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (2 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (3 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (4 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (5 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (6 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (7 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (8 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) +
    (interSum (9 : Fin 20) (fun p => collapsePoly p (stateAfter 12)) + 0)))))))))) = 21
  rw [interSum_0_eq, interSum_1_eq, interSum_2_eq, interSum_3_eq, interSum_4_eq,
    interSum_5_eq, interSum_6_eq, interSum_7_eq, interSum_8_eq, interSum_9_eq]
  decide

end FindStat494
