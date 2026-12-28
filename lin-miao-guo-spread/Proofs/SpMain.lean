module

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjSpread

/-!
# Refutation of the Lin-Miao-Guo spread conjecture at n = 5, alpha = 1/2

This module formalizes counterexamples to
`SimpleGraph.LinMiaoGuoSpreadConjecture` at order `n = 5` and parameter
`alpha = 1 / 2`, following the exact `n = 4` witness pattern of
`SimpleGraph.convexAdjSpread_completeGraphMinusEdge_four_half` in
`PaperLib.Combinatorics.SpectralGraph.ConvexAdjSpread`:

1. `SimpleGraph.kiteGraph 5` has signless Laplacian eigenvalues
   `(7 + sqrt 33) / 2`, `3`, `2`, `2`, `(7 - sqrt 33) / 2`, hence
   `convexAdjSpread (1/2) = sqrt 33 / 2`.
2. `SimpleGraph.completeGraphMinusEdge 5` (`K_5 - e`, 9 edges, degree sequence
   `(3, 3, 4, 4, 4)`) is connected, is not isomorphic to `kiteGraph 5`
   (different edge count and different minimum degree), and has signless
   Laplacian eigenvalues `(9 + sqrt 33) / 2`, `3`, `3`, `3`, `(9 - sqrt 33) / 2`,
   hence the same spread `sqrt 33 / 2`. This refutes the conjecture.
3. `Spread.cospectralSeven5` (the join of `K_2` with the empty graph on three
   vertices, 7 edges, degree sequence `(4, 4, 2, 2, 2)`) is connected, is not
   isomorphic to `kiteGraph 5`, and is cospectral with `kiteGraph 5` for the
   signless Laplacian, hence also has spread `sqrt 33 / 2`.

In each case the extremal eigenvalues are certified by explicit eigenvectors
and sum-of-squares decompositions of the quadratic form
`r * (x . x) - xQx` (resp. its negative), exactly as in the `n = 4` witnesses.
-/

@[expose] public section

open scoped Matrix

namespace Spread

open SimpleGraph

/-! ### 1. The second counterexample graph `cospectralSeven5` -/

/-- The graph on `Fin 5` with edges `{0,1}`, `{0,2}`, `{0,3}`, `{0,4}`, `{1,2}`,
`{1,3}`, `{1,4}`: the join of the complete graph on `{0, 1}` with the empty
graph on `{2, 3, 4}`. It has 7 edges and degree sequence `(4, 4, 2, 2, 2)`. -/
def cospectralSeven5 : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ ((u.val ≤ 1 ∧ v.val ≤ 1) ∨ (u.val ≤ 1 ∧ 2 ≤ v.val) ∨
      (v.val ≤ 1 ∧ 2 ≤ u.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of adjacency in `cospectralSeven5`. -/
instance instDecidableRelCospectralSeven5Adj : DecidableRel cospectralSeven5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (u ≠ v ∧ ((u.val ≤ 1 ∧ v.val ≤ 1) ∨ (u.val ≤ 1 ∧ 2 ≤ v.val) ∨
      (v.val ≤ 1 ∧ 2 ≤ u.val))))

/-- Adjacency characterization in `cospectralSeven5`. -/
@[simp, grind =]
theorem cospectralSeven5_adj {u v : Fin 5} :
    cospectralSeven5.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 1 ∧ v.val ≤ 1) ∨ (u.val ≤ 1 ∧ 2 ≤ v.val) ∨
        (v.val ≤ 1 ∧ 2 ≤ u.val)) :=
  Iff.rfl

private lemma isUniversal_cospectralSeven5_zero : cospectralSeven5.IsUniversal (0 : Fin 5) := by
  intro v hv
  rw [cospectralSeven5_adj]
  refine ⟨hv, ?_⟩
  by_cases hle : v.val ≤ 1
  · exact Or.inl ⟨by decide, hle⟩
  · have h2 : 2 ≤ v.val := by omega
    exact Or.inr (Or.inl ⟨by decide, h2⟩)

/-- `cospectralSeven5` is connected. -/
theorem connected_cospectralSeven5 : cospectralSeven5.Connected :=
  .of_isUniversal isUniversal_cospectralSeven5_zero

private lemma neighborFinset_cospectralSeven5_zero :
    cospectralSeven5.neighborFinset (0 : Fin 5) = ({(0 : Fin 5)} : Finset (Fin 5))ᶜ := by
  ext v
  simp only [mem_neighborFinset, cospectralSeven5_adj, Finset.mem_compl, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  have hv_lt : v.val < 5 := v.isLt
  omega

private lemma neighborFinset_cospectralSeven5_one :
    cospectralSeven5.neighborFinset (1 : Fin 5) = ({(1 : Fin 5)} : Finset (Fin 5))ᶜ := by
  ext v
  simp only [mem_neighborFinset, cospectralSeven5_adj, Finset.mem_compl, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  have hv_lt : v.val < 5 := v.isLt
  omega

private lemma neighborFinset_cospectralSeven5_of_two_le {v : Fin 5} (hv : 2 ≤ v.val) :
    cospectralSeven5.neighborFinset v = {(0 : Fin 5), (1 : Fin 5)} := by
  have hv1 : ¬ v.val ≤ 1 :=
    not_le_of_gt (Nat.lt_of_lt_of_le (show (1 : ℕ) < 2 by norm_num) hv)
  ext w
  simp only [mem_neighborFinset, cospectralSeven5_adj, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hdisj⟩
    rcases hdisj with ⟨ha1, -⟩ | ⟨ha2, -⟩ | ⟨ha3, -⟩
    · exact (hv1 ha1).elim
    · exact (hv1 ha2).elim
    · have hw01 : w.val = 0 ∨ w.val = 1 := by omega
      rcases hw01 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  · rintro (rfl | rfl)
    · exact ⟨Fin.ne_of_val_ne (by omega), Or.inr (Or.inr ⟨by decide, hv⟩)⟩
    · exact ⟨Fin.ne_of_val_ne (by omega), Or.inr (Or.inr ⟨by decide, hv⟩)⟩

/-- Vertex `0` in `cospectralSeven5` has degree `4`. -/
theorem degree_cospectralSeven5_zero : cospectralSeven5.degree (0 : Fin 5) = 4 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cospectralSeven5_zero, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- Vertex `1` in `cospectralSeven5` has degree `4`. -/
theorem degree_cospectralSeven5_one : cospectralSeven5.degree (1 : Fin 5) = 4 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cospectralSeven5_one, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin]

/-- Vertices `2, 3, 4` in `cospectralSeven5` have degree `2`. -/
theorem degree_cospectralSeven5_of_two_le {v : Fin 5} (hv : 2 ≤ v.val) :
    cospectralSeven5.degree v = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cospectralSeven5_of_two_le hv]
  decide

/-- `cospectralSeven5` has 7 edges. -/
theorem card_edgeFinset_cospectralSeven5 : cospectralSeven5.edgeFinset.card = 7 := by
  have hhs := cospectralSeven5.sum_degrees_eq_twice_card_edges
  simp only [Fin.sum_univ_five] at hhs
  rw [degree_cospectralSeven5_zero, degree_cospectralSeven5_one,
    degree_cospectralSeven5_of_two_le (v := (2 : Fin 5)) (by decide),
    degree_cospectralSeven5_of_two_le (v := (3 : Fin 5)) (by decide),
    degree_cospectralSeven5_of_two_le (v := (4 : Fin 5)) (by decide)] at hhs
  omega

/-! ### 2. Quadratic forms of the signless Laplacian matrices -/

private lemma quad_signlessLapMatrix_kiteGraph_five (x : Fin 5 → ℝ) :
    x ⬝ᵥ ((kiteGraph 5).signlessLapMatrix ℝ *ᵥ x) =
      4 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + x 4 ^ 2 +
        2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
        2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3 := by
  have hd0 : (kiteGraph 5).degree (0 : Fin 5) = 4 := degree_kiteGraph_zero (by decide)
  have hd1 : (kiteGraph 5).degree (1 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (1 : Fin 5)) (by decide) (by decide)
  have hd2 : (kiteGraph 5).degree (2 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (2 : Fin 5)) (by decide) (by decide)
  have hd3 : (kiteGraph 5).degree (3 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (3 : Fin 5)) (by decide) (by decide)
  have hd4 : (kiteGraph 5).degree (4 : Fin 5) = 1 := degree_kiteGraph_last (by decide)
  have hM : (kiteGraph 5).signlessLapMatrix ℝ =
      !![4, 1, 1, 1, 1; 1, 3, 1, 1, 0; 1, 1, 3, 1, 0; 1, 1, 1, 3, 0; 1, 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hd0, hd1, hd2, hd3, hd4, signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne]
  rw [hM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma quad_signlessLapMatrix_completeGraphMinusEdge_five (x : Fin 5 → ℝ) :
    x ⬝ᵥ ((completeGraphMinusEdge 5).signlessLapMatrix ℝ *ᵥ x) =
      3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
        2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
        2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 +
        2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 * x 4 := by
  have hd0 : (completeGraphMinusEdge 5).degree (0 : Fin 5) = 3 :=
    degree_completeGraphMinusEdge_zero (by decide)
  have hd1 : (completeGraphMinusEdge 5).degree (1 : Fin 5) = 3 :=
    degree_completeGraphMinusEdge_one (by decide)
  have hd2 : (completeGraphMinusEdge 5).degree (2 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (2 : Fin 5)) (by decide)
  have hd3 : (completeGraphMinusEdge 5).degree (3 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (3 : Fin 5)) (by decide)
  have hd4 : (completeGraphMinusEdge 5).degree (4 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (4 : Fin 5)) (by decide)
  have hM : (completeGraphMinusEdge 5).signlessLapMatrix ℝ =
      !![3, 0, 1, 1, 1; 0, 3, 1, 1, 1; 1, 1, 4, 1, 1; 1, 1, 1, 4, 1; 1, 1, 1, 1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hd0, hd1, hd2, hd3, hd4, signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne]
  rw [hM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma quad_signlessLapMatrix_cospectralSeven5 (x : Fin 5 → ℝ) :
    x ⬝ᵥ (cospectralSeven5.signlessLapMatrix ℝ *ᵥ x) =
      4 * x 0 ^ 2 + 4 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
        2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
        2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 := by
  have hd0 : cospectralSeven5.degree (0 : Fin 5) = 4 := degree_cospectralSeven5_zero
  have hd1 : cospectralSeven5.degree (1 : Fin 5) = 4 := degree_cospectralSeven5_one
  have hd2 : cospectralSeven5.degree (2 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have hd3 : cospectralSeven5.degree (3 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have hd4 : cospectralSeven5.degree (4 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have hM : cospectralSeven5.signlessLapMatrix ℝ =
      !![4, 1, 1, 1, 1; 1, 4, 1, 1, 1; 1, 1, 2, 0, 0; 1, 1, 0, 2, 0; 1, 1, 0, 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hd0, hd1, hd2, hd3, hd4, signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne]
  rw [hM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### 3. Exact evaluations at `alpha = 1 / 2` -/

/-- Exact convex adjacency spectral spread of `kiteGraph 5` at `alpha = 1 / 2`:
`(kiteGraph 5).convexAdjSpread (1 / 2) = Real.sqrt 33 / 2`. The signless Laplacian
eigenvalues are `(7 ± sqrt 33) / 2`, `3`, `2`, `2`. -/
theorem convexAdjSpread_kiteGraph_five_half :
    (kiteGraph 5).convexAdjSpread (1 / 2) = Real.sqrt 33 / 2 := by
  let hS := (kiteGraph 5).isSymm_signlessLapMatrix ℝ
  let s := Real.sqrt 33
  have hs_sq : s ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs_gt5 : 5 < s := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt6 : s < 6 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_gt27 : (27 : ℝ) / 5 < s := by
    rw [show ((27 : ℝ) / 5) = Real.sqrt (729 / 25) by
      rw [show (729 : ℝ) / 25 = (27 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let rPlus : ℝ := (7 + s) / 2
  let rMinus : ℝ := (7 - s) / 2
  have hd0 : (kiteGraph 5).degree (0 : Fin 5) = 4 := degree_kiteGraph_zero (by decide)
  have hd1 : (kiteGraph 5).degree (1 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (1 : Fin 5)) (by decide) (by decide)
  have hd2 : (kiteGraph 5).degree (2 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (2 : Fin 5)) (by decide) (by decide)
  have hd3 : (kiteGraph 5).degree (3 : Fin 5) = 3 :=
    degree_kiteGraph_mid (i := (3 : Fin 5)) (by decide) (by decide)
  have hd4 : (kiteGraph 5).degree (4 : Fin 5) = 1 := degree_kiteGraph_last (by decide)
  have heig_r : ∀ r ∈ ({rPlus, rMinus} : Set ℝ), r ∈ Set.Icc hS.minEigenvalue hS.maxEigenvalue := by
    intro r hr
    have hr_poly : r ^ 2 = 7 * r - 4 := by
      rcases hr with rfl | rfl <;> [dsimp [rPlus]; dsimp [rMinus]] <;> linear_combination hs_sq / 4
    let u : Fin 5 → ℝ := ![r + 1, r - 1, r - 1, r - 1, r - 5]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h3 := congrFun h0 0; simp only [u, Matrix.cons_val_zero, Pi.zero_apply] at h3
      rcases hr with rfl | rfl <;> [dsimp [rPlus] at h3; dsimp [rMinus] at h3] <;> linarith
    have hQu : (kiteGraph 5).signlessLapMatrix ℝ *ᵥ u = r • u := by
      ext i; fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4,
          signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne] <;>
        linear_combination -hr_poly
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hQu
  have hmax : hS.maxEigenvalue = rPlus := by
    refine le_antisymm ?_ (heig_r rPlus (Or.inl rfl)).2
    refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [quad_signlessLapMatrix_kiteGraph_five x]; simp only [dotProduct, Fin.sum_univ_five]
    let m : ℝ := (x 1 + x 2 + x 3) / 3
    have hid : rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (4 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3) =
        ((3 + s) / 2) * ((x 1 - m) ^ 2 + (x 2 - m) ^ 2 + (x 3 - m) ^ 2) +
          ((s - 1) / 2) * (x 0 - 3 * (s + 1) / 16 * m - (s + 1) / 16 * x 4) ^ 2 +
          ((-81 + 15 * s) / 16) * (m + (-2 - s / 3) * x 4) ^ 2 := by
      dsimp only [rPlus, m]
      linear_combination
        (s * (-x 1 ^ 2 / 512 - x 1 * x 2 / 256 - x 1 * x 3 / 256 - x 1 * x 4 / 256 -
          x 2 ^ 2 / 512 - x 2 * x 3 / 256 - x 2 * x 4 / 256 - x 3 ^ 2 / 512 -
          x 3 * x 4 / 256 - 163 * x 4 ^ 2 / 1536) +
          (x 0 * x 1 / 16 + x 0 * x 2 / 16 + x 0 * x 3 / 16 + x 0 * x 4 / 16 -
          x 1 ^ 2 / 512 - x 1 * x 2 / 256 - x 1 * x 3 / 256 + 157 * x 1 * x 4 / 768 -
          x 2 ^ 2 / 512 - x 2 * x 3 / 256 + 157 * x 2 * x 4 / 768 -
          x 3 ^ 2 / 512 + 157 * x 3 * x 4 / 768 - 353 * x 4 ^ 2 / 512)) * hs_sq
    have hnn : 0 ≤ rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (4 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3) := by
      rw [hid]
      have t1 : 0 ≤ ((3 + s) / 2) * ((x 1 - m) ^ 2 + (x 2 - m) ^ 2 + (x 3 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t2 : 0 ≤ ((s - 1) / 2) * (x 0 - 3 * (s + 1) / 16 * m - (s + 1) / 16 * x 4) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have t3 : 0 ≤ ((-81 + 15 * s) / 16) * (m + (-2 - s / 3) * x 4) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have hmin : hS.minEigenvalue = rMinus := by
    refine le_antisymm (heig_r rMinus (Or.inr rfl)).1 ?_
    refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    rw [quad_signlessLapMatrix_kiteGraph_five x]; simp only [dotProduct, Fin.sum_univ_five]
    let m : ℝ := (x 1 + x 2 + x 3) / 3
    have hid : (4 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) =
        ((-3 + s) / 2) * ((x 1 - m) ^ 2 + (x 2 - m) ^ 2 + (x 3 - m) ^ 2) +
          ((1 + s) / 2) * (x 0 + 3 * (s - 1) / 16 * m + (s - 1) / 16 * x 4) ^ 2 +
          ((81 + 15 * s) / 16) * (m + (-2 + s / 3) * x 4) ^ 2 := by
      dsimp only [rMinus, m]
      linear_combination
        (s * (-x 1 ^ 2 / 512 - x 1 * x 2 / 256 - x 1 * x 3 / 256 - x 1 * x 4 / 256 -
          x 2 ^ 2 / 512 - x 2 * x 3 / 256 - x 2 * x 4 / 256 - x 3 ^ 2 / 512 -
          x 3 * x 4 / 256 - 163 * x 4 ^ 2 / 1536) -
          (x 0 * x 1 / 16 + x 0 * x 2 / 16 + x 0 * x 3 / 16 + x 0 * x 4 / 16 -
          x 1 ^ 2 / 512 - x 1 * x 2 / 256 - x 1 * x 3 / 256 + 157 * x 1 * x 4 / 768 -
          x 2 ^ 2 / 512 - x 2 * x 3 / 256 + 157 * x 2 * x 4 / 768 -
          x 3 ^ 2 / 512 + 157 * x 3 * x 4 / 768 - 353 * x 4 ^ 2 / 512)) * hs_sq
    have hnn : 0 ≤ (4 * x 0 ^ 2 + 3 * x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) := by
      rw [hid]
      have t1 : 0 ≤ ((-3 + s) / 2) * ((x 1 - m) ^ 2 + (x 2 - m) ^ 2 + (x 3 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t2 : 0 ≤ ((1 + s) / 2) * (x 0 + 3 * (s - 1) / 16 * m + (s - 1) / 16 * x 4) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have t3 : 0 ≤ ((81 + 15 * s) / 16) * (m + (-2 + s / 3) * x 4) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have h2 := (kiteGraph 5).convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue
  rw [hmax, hmin] at h2; dsimp [rPlus, rMinus, s] at h2; linarith

/-- Exact convex adjacency spectral spread of `completeGraphMinusEdge 5` (`K_5 - e`)
at `alpha = 1 / 2`: `(completeGraphMinusEdge 5).convexAdjSpread (1 / 2) =
Real.sqrt 33 / 2`. The signless Laplacian eigenvalues are `(9 ± sqrt 33) / 2`, `3`, `3`, `3`. -/
theorem convexAdjSpread_completeGraphMinusEdge_five_half :
    (completeGraphMinusEdge 5).convexAdjSpread (1 / 2) = Real.sqrt 33 / 2 := by
  let hS := (completeGraphMinusEdge 5).isSymm_signlessLapMatrix ℝ
  let s := Real.sqrt 33
  have hs_sq : s ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs_gt5 : 5 < s := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt6 : s < 6 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let rPlus : ℝ := (9 + s) / 2
  let rMinus : ℝ := (9 - s) / 2
  have hd0 : (completeGraphMinusEdge 5).degree (0 : Fin 5) = 3 :=
    degree_completeGraphMinusEdge_zero (by decide)
  have hd1 : (completeGraphMinusEdge 5).degree (1 : Fin 5) = 3 :=
    degree_completeGraphMinusEdge_one (by decide)
  have hd2 : (completeGraphMinusEdge 5).degree (2 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (2 : Fin 5)) (by decide)
  have hd3 : (completeGraphMinusEdge 5).degree (3 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (3 : Fin 5)) (by decide)
  have hd4 : (completeGraphMinusEdge 5).degree (4 : Fin 5) = 4 :=
    degree_completeGraphMinusEdge_of_two_le (v := (4 : Fin 5)) (by decide)
  have heig_r : ∀ r ∈ ({rPlus, rMinus} : Set ℝ), r ∈ Set.Icc hS.minEigenvalue hS.maxEigenvalue := by
    intro r hr
    have hr_poly : r ^ 2 = 9 * r - 12 := by
      rcases hr with rfl | rfl <;> [dsimp [rPlus]; dsimp [rMinus]] <;> linear_combination hs_sq / 4
    let u : Fin 5 → ℝ := ![r - 6, r - 6, 2, 2, 2]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h3 := congrFun h0 2
      norm_num [u] at h3
    have hQu : (completeGraphMinusEdge 5).signlessLapMatrix ℝ *ᵥ u = r • u := by
      ext i; fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4,
          signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne] <;>
        linarith [hr_poly]
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hQu
  have hmax : hS.maxEigenvalue = rPlus := by
    refine le_antisymm ?_ (heig_r rPlus (Or.inl rfl)).2
    refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [quad_signlessLapMatrix_completeGraphMinusEdge_five x]
    simp only [dotProduct, Fin.sum_univ_five]
    let p : ℝ := (x 0 + x 1) / 2
    let d : ℝ := (x 0 - x 1) / 2
    let m : ℝ := (x 2 + x 3 + x 4) / 3
    have hid : rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 +
          2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 * x 4) =
        (3 + s) * d ^ 2 +
          ((3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) +
          (3 + s) * (p + (3 / 4 - s / 4) * m) ^ 2 := by
      dsimp only [rPlus, p, d, m]
      linear_combination
        (s * (-x 2 ^ 2 / 144 - x 2 * x 3 / 72 - x 2 * x 4 / 72 -
          x 3 ^ 2 / 144 - x 3 * x 4 / 72 - x 4 ^ 2 / 144) +
          (x 0 * x 2 / 12 + x 0 * x 3 / 12 + x 0 * x 4 / 12 +
          x 1 * x 2 / 12 + x 1 * x 3 / 12 + x 1 * x 4 / 12 +
          x 2 ^ 2 / 48 + x 2 * x 3 / 24 + x 2 * x 4 / 24 +
          x 3 ^ 2 / 48 + x 3 * x 4 / 24 + x 4 ^ 2 / 48)) * hs_sq
    have hnn : 0 ≤ rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 +
          2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 * x 4) := by
      rw [hid]
      have t1 : 0 ≤ (3 + s) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ ((3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t3 : 0 ≤ (3 + s) * (p + (3 / 4 - s / 4) * m) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have hmin : hS.minEigenvalue = rMinus := by
    refine le_antisymm (heig_r rMinus (Or.inr rfl)).1 ?_
    refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    rw [quad_signlessLapMatrix_completeGraphMinusEdge_five x]
    simp only [dotProduct, Fin.sum_univ_five]
    let p : ℝ := (x 0 + x 1) / 2
    let d : ℝ := (x 0 - x 1) / 2
    let m : ℝ := (x 2 + x 3 + x 4) / 3
    have hid : (3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 +
          2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 * x 4) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) =
        (-3 + s) * d ^ 2 +
          ((-3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) +
          (-3 + s) * (p + (3 / 4 + s / 4) * m) ^ 2 := by
      dsimp only [rMinus, p, d, m]
      linear_combination
        (s * (-x 2 ^ 2 / 144 - x 2 * x 3 / 72 - x 2 * x 4 / 72 -
          x 3 ^ 2 / 144 - x 3 * x 4 / 72 - x 4 ^ 2 / 144) -
          (x 0 * x 2 / 12 + x 0 * x 3 / 12 + x 0 * x 4 / 12 +
          x 1 * x 2 / 12 + x 1 * x 3 / 12 + x 1 * x 4 / 12 +
          x 2 ^ 2 / 48 + x 2 * x 3 / 24 + x 2 * x 4 / 24 +
          x 3 ^ 2 / 48 + x 3 * x 4 / 24 + x 4 ^ 2 / 48)) * hs_sq
    have hnn : 0 ≤ (3 * x 0 ^ 2 + 3 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 4 ^ 2 +
          2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4 +
          2 * x 2 * x 3 + 2 * x 2 * x 4 + 2 * x 3 * x 4) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) := by
      rw [hid]
      have t1 : 0 ≤ (-3 + s) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ ((-3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t3 : 0 ≤ (-3 + s) * (p + (3 / 4 + s / 4) * m) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have h2 := (completeGraphMinusEdge 5).convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue
  rw [hmax, hmin] at h2; dsimp [rPlus, rMinus, s] at h2; linarith

/-- Exact convex adjacency spectral spread of `cospectralSeven5` at `alpha = 1 / 2`:
`cospectralSeven5.convexAdjSpread (1 / 2) = Real.sqrt 33 / 2`. Its signless
Laplacian spectrum coincides with that of `kiteGraph 5`. -/
theorem convexAdjSpread_cospectralSeven_five_half :
    cospectralSeven5.convexAdjSpread (1 / 2) = Real.sqrt 33 / 2 := by
  let hS := cospectralSeven5.isSymm_signlessLapMatrix ℝ
  let s := Real.sqrt 33
  have hs_sq : s ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs_gt5 : 5 < s := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt6 : s < 6 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let rPlus : ℝ := (7 + s) / 2
  let rMinus : ℝ := (7 - s) / 2
  have hd0 : cospectralSeven5.degree (0 : Fin 5) = 4 := degree_cospectralSeven5_zero
  have hd1 : cospectralSeven5.degree (1 : Fin 5) = 4 := degree_cospectralSeven5_one
  have hd2 : cospectralSeven5.degree (2 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have hd3 : cospectralSeven5.degree (3 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have hd4 : cospectralSeven5.degree (4 : Fin 5) = 2 :=
    degree_cospectralSeven5_of_two_le (by decide)
  have heig_r : ∀ r ∈ ({rPlus, rMinus} : Set ℝ), r ∈ Set.Icc hS.minEigenvalue hS.maxEigenvalue := by
    intro r hr
    have hr_poly : r ^ 2 = 7 * r - 4 := by
      rcases hr with rfl | rfl <;> [dsimp [rPlus]; dsimp [rMinus]] <;> linear_combination hs_sq / 4
    let u : Fin 5 → ℝ := ![r - 2, r - 2, 2, 2, 2]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h3 := congrFun h0 2
      norm_num [u] at h3
    have hQu : cospectralSeven5.signlessLapMatrix ℝ *ᵥ u = r • u := by
      ext i; fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4,
          signlessLapMatrix_apply_eq, signlessLapMatrix_apply_ne] <;>
        linarith [hr_poly]
    exact hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hu_ne hQu
  have hmax : hS.maxEigenvalue = rPlus := by
    refine le_antisymm ?_ (heig_r rPlus (Or.inl rfl)).2
    refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [quad_signlessLapMatrix_cospectralSeven5 x]
    simp only [dotProduct, Fin.sum_univ_five]
    let p : ℝ := (x 0 + x 1) / 2
    let d : ℝ := (x 0 - x 1) / 2
    let m : ℝ := (x 2 + x 3 + x 4) / 3
    have hid : rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (4 * x 0 ^ 2 + 4 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4) =
        (1 + s) * d ^ 2 +
          ((3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) +
          (-3 + s) * (p + (-3 / 4 - s / 4) * m) ^ 2 := by
      dsimp only [rPlus, p, d, m]
      linear_combination
        (s * (-x 2 ^ 2 / 144 - x 2 * x 3 / 72 - x 2 * x 4 / 72 -
          x 3 ^ 2 / 144 - x 3 * x 4 / 72 - x 4 ^ 2 / 144) +
          (x 0 * x 2 / 12 + x 0 * x 3 / 12 + x 0 * x 4 / 12 +
          x 1 * x 2 / 12 + x 1 * x 3 / 12 + x 1 * x 4 / 12 -
          x 2 ^ 2 / 48 - x 2 * x 3 / 24 - x 2 * x 4 / 24 -
          x 3 ^ 2 / 48 - x 3 * x 4 / 24 - x 4 ^ 2 / 48)) * hs_sq
    have hnn : 0 ≤ rPlus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) -
        (4 * x 0 ^ 2 + 4 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4) := by
      rw [hid]
      have t1 : 0 ≤ (1 + s) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ ((3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t3 : 0 ≤ (-3 + s) * (p + (-3 / 4 - s / 4) * m) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have hmin : hS.minEigenvalue = rMinus := by
    refine le_antisymm (heig_r rMinus (Or.inr rfl)).1 ?_
    refine hS.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    rw [quad_signlessLapMatrix_cospectralSeven5 x]
    simp only [dotProduct, Fin.sum_univ_five]
    let p : ℝ := (x 0 + x 1) / 2
    let d : ℝ := (x 0 - x 1) / 2
    let m : ℝ := (x 2 + x 3 + x 4) / 3
    have hid : (4 * x 0 ^ 2 + 4 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) =
        (-1 + s) * d ^ 2 +
          ((-3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) +
          (3 + s) * (p + (-3 / 4 + s / 4) * m) ^ 2 := by
      dsimp only [rMinus, p, d, m]
      linear_combination
        (s * (-x 2 ^ 2 / 144 - x 2 * x 3 / 72 - x 2 * x 4 / 72 -
          x 3 ^ 2 / 144 - x 3 * x 4 / 72 - x 4 ^ 2 / 144) -
          (x 0 * x 2 / 12 + x 0 * x 3 / 12 + x 0 * x 4 / 12 +
          x 1 * x 2 / 12 + x 1 * x 3 / 12 + x 1 * x 4 / 12 -
          x 2 ^ 2 / 48 - x 2 * x 3 / 24 - x 2 * x 4 / 24 -
          x 3 ^ 2 / 48 - x 3 * x 4 / 24 - x 4 ^ 2 / 48)) * hs_sq
    have hnn : 0 ≤ (4 * x 0 ^ 2 + 4 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 +
          2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 4 +
          2 * x 1 * x 2 + 2 * x 1 * x 3 + 2 * x 1 * x 4) -
        rMinus * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4) := by
      rw [hid]
      have t1 : 0 ≤ (-1 + s) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ ((-3 + s) / 2) * ((x 2 - m) ^ 2 + (x 3 - m) ^ 2 + (x 4 - m) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      have t3 : 0 ≤ (3 + s) * (p + (-3 / 4 + s / 4) * m) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact sub_nonneg.mp hnn
  have h2 := cospectralSeven5.convexAdjSpread_half_eq_maxEigenvalue_sub_minEigenvalue
  rw [hmax, hmin] at h2; dsimp [rPlus, rMinus, s] at h2; linarith

/-! ### 4. Connectedness, non-isomorphism to the kite graph, and the refutation -/

/-- The `5`-vertex graph `completeGraphMinusEdge 5` (`K_5 - e`) is connected:
vertex `2` is universal. -/
theorem connected_completeGraphMinusEdge_five : (completeGraphMinusEdge 5).Connected := by
  refine .of_isUniversal (v := (2 : Fin 5)) fun u hu ↦ ?_
  rw [completeGraphMinusEdge_adj]; refine ⟨hu, ?_⟩; fin_cases u <;> simp at hu ⊢

private lemma degree_kiteGraph_five_four :
    (kiteGraph 5).degree (4 : Fin 5) = 1 := degree_kiteGraph_last (by decide)

private lemma card_edgeFinset_kiteGraph_five : (kiteGraph 5).edgeFinset.card = 7 := by
  have h := card_edgeFinset_kiteGraph (n := 5) (by decide)
  norm_num at h ⊢
  exact h

private lemma card_edgeFinset_completeGraphMinusEdge_five :
    (completeGraphMinusEdge 5).edgeFinset.card = 9 :=
  card_edgeFinset_completeGraphMinusEdge (n := 5) (by decide)

private lemma minDegree_completeGraphMinusEdge_five :
    (completeGraphMinusEdge 5).minDegree = 3 := by
  have hne : Nonempty (Fin 5) := ⟨0⟩
  refine le_antisymm ?_ ?_
  · exact ((completeGraphMinusEdge 5).minDegree_le_degree (0 : Fin 5)).trans_eq
      (degree_completeGraphMinusEdge_zero (by decide))
  · refine (completeGraphMinusEdge 5).le_minDegree_of_forall_le_degree 3 fun v ↦ ?_
    by_cases h0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext h0
      rw [hv, degree_completeGraphMinusEdge_zero (by decide)]
    · by_cases h1 : v.val = 1
      · have hv : v = ⟨1, by omega⟩ := Fin.ext h1
        rw [hv, degree_completeGraphMinusEdge_one (by decide)]
      · have h2 : 2 ≤ v.val := by omega
        rw [degree_completeGraphMinusEdge_of_two_le h2]
        omega

/-- `completeGraphMinusEdge 5` is not isomorphic to `kiteGraph 5`: the edge counts
(`9` versus `7`) and the minimum degrees (`3` versus `1`) differ. -/
theorem not_nonempty_iso_completeGraphMinusEdge_five_kiteGraph :
    ¬ Nonempty (completeGraphMinusEdge 5 ≃g kiteGraph 5) := by
  rintro ⟨e⟩
  have hedge : (completeGraphMinusEdge 5).edgeFinset.card =
      (kiteGraph 5).edgeFinset.card := by
    classical
    simpa [SimpleGraph.edgeFinset] using
      Fintype.card_congr e.mapEdgeSet
  rw [card_edgeFinset_completeGraphMinusEdge_five, card_edgeFinset_kiteGraph_five] at hedge
  norm_num at hedge

/-- `cospectralSeven5` is not isomorphic to `kiteGraph 5`: `kiteGraph 5` has a
degree-`1` vertex, while every vertex of `cospectralSeven5` has degree `2` or `4`. -/
theorem not_nonempty_iso_cospectralSeven5_kiteGraph :
    ¬ Nonempty (cospectralSeven5 ≃g kiteGraph 5) := by
  rintro ⟨e⟩
  have hdeg : cospectralSeven5.degree (e.symm (4 : Fin 5)) = 1 := by
    rw [← e.degree_eq (e.symm (4 : Fin 5)), e.apply_symm_apply]
    exact degree_kiteGraph_five_four
  set w := e.symm (4 : Fin 5) with hw
  by_cases hle : w.val ≤ 1
  · have h0 : w = (0 : Fin 5) ∨ w = (1 : Fin 5) := by
      have hw5 : w.val < 5 := w.isLt
      interval_cases h : w.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h0 with hw0 | hw1
    · rw [hw0, degree_cospectralSeven5_zero] at hdeg; norm_num at hdeg
    · rw [hw1, degree_cospectralSeven5_one] at hdeg; norm_num at hdeg
  · have h2 : 2 ≤ w.val := by omega
    rw [degree_cospectralSeven5_of_two_le h2] at hdeg; norm_num at hdeg

/-- **Refutation of the Lin-Miao-Guo spread conjecture at `n = 5`,
`alpha = 1 / 2`** via `completeGraphMinusEdge 5`: the connected graph
`completeGraphMinusEdge 5` attains the kite spread `sqrt 33 / 2` without being
isomorphic to `kiteGraph 5`. -/
theorem not_linMiaoGuoSpreadAt_completeGraphMinusEdge_five_half :
    ¬ (completeGraphMinusEdge 5).LinMiaoGuoSpreadAt (1 / 2) := by
  rw [linMiaoGuoSpreadAt_iff, Fintype.card_fin]
  intro h
  have heq := (h connected_completeGraphMinusEdge_five).2
  rw [convexAdjSpread_completeGraphMinusEdge_five_half, convexAdjSpread_kiteGraph_five_half] at heq
  exact not_nonempty_iso_completeGraphMinusEdge_five_kiteGraph (heq.mp rfl)

/-- **Second refutation at `n = 5`, `alpha = 1 / 2`** via `cospectralSeven5`:
the connected graph `cospectralSeven5` attains the kite spread `sqrt 33 / 2`
without being isomorphic to `kiteGraph 5`. -/
theorem not_linMiaoGuoSpreadAt_cospectralSeven_five_half :
    ¬ cospectralSeven5.LinMiaoGuoSpreadAt (1 / 2) := by
  rw [linMiaoGuoSpreadAt_iff, Fintype.card_fin]
  intro h
  have heq := (h connected_cospectralSeven5).2
  rw [convexAdjSpread_cospectralSeven_five_half, convexAdjSpread_kiteGraph_five_half] at heq
  exact not_nonempty_iso_cospectralSeven5_kiteGraph (heq.mp rfl)

/-- **The Lin-Miao-Guo spread conjecture is false**: at `n = 5` and
`alpha = 1 / 2` (which satisfies `1 / 2 ≤ alpha < 1`), the connected graph
`completeGraphMinusEdge 5` violates `SimpleGraph.LinMiaoGuoSpreadAt`. -/
theorem not_linMiaoGuoSpreadConjecture : ¬ SimpleGraph.LinMiaoGuoSpreadConjecture := by
  intro h
  exact not_linMiaoGuoSpreadAt_completeGraphMinusEdge_five_half
    (h.at (G := completeGraphMinusEdge 5) (α := (1 / 2 : ℝ)) (by simp) (by norm_num) (by norm_num))

end Spread
