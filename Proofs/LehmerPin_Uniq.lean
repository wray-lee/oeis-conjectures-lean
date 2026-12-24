import Mathlib.Analysis.Fourier.AddCircleMulti
import Proofs.LehmerDen_Jump

/-!
# Fourier uniqueness on the cube

A bounded measurable function on the cube whose integrals against all products of characters vanish
is zero almost everywhere (`cube_uniq`).
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The normalization of the measure in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {k : ℕ}

/-- The half-open cube. -/
def cubeO (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}

lemma cubeO_subset : cubeO k ⊆ cube k := fun w hw => mem_cube.mpr fun i => by
  have := hw i; rw [zero_add] at this; exact Set.Ioc_subset_Icc_self this

lemma measurableSet_cubeO : MeasurableSet (cubeO k) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

lemma cubeO_ae : (cubeO k : Set (Fin k → ℝ)) =ᵐ[volume] cube k := by
  have h1 : (cube k : Set (Fin k → ℝ)) = Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) 1 := by
    ext w; rw [mem_cube, Set.mem_univ_pi]
  have h2 : (cubeO k : Set (Fin k → ℝ)) = Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) 1 := by
    ext w; rw [Set.mem_univ_pi]; simp [cubeO]
  rw [h1, h2]
  exact Measure.ae_eq_set_pi fun _ _ => Ioc_ae_eq_Icc

/-- The representative of a point of the torus in the half-open cube. -/
noncomputable def repT (t : UnitAddTorus (Fin k)) : Fin k → ℝ := fun i =>
  (AddCircle.equivIoc (1 : ℝ) 0 (t i) : ℝ)

lemma measurable_repT : Measurable (repT (k := k)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable fun t : UnitAddTorus (Fin k) => t i := measurable_pi_apply i
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp h1)

lemma repT_mem (t : UnitAddTorus (Fin k)) : repT t ∈ cubeO k := fun i =>
  (AddCircle.equivIoc (1 : ℝ) 0 (t i)).2

lemma repT_mk {w : Fin k → ℝ} (hw : w ∈ cubeO k) :
    repT (fun i => ((w i : ℝ) : UnitAddCircle)) = w := by
  funext i
  have h1 : (⟨w i, hw i⟩ : Set.Ioc (0 : ℝ) (0 + 1)) =
      AddCircle.equivIoc (1 : ℝ) 0 ((w i : ℝ) : AddCircle (1 : ℝ)) :=
    (Equiv.symm_apply_eq _).mp rfl
  exact (congrArg Subtype.val h1).symm

lemma mFourier_mk (α : Fin k → ℤ) (w : Fin k → ℝ) :
    UnitAddTorus.mFourier (-α) (fun i => ((w i : ℝ) : UnitAddCircle)) = ∏ i, ch (α i) (w i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply, ch]
  congr 1
  push_cast
  ring

/-- Uniqueness of Fourier coefficients on the cube. -/
theorem cube_uniq {K : (Fin k → ℝ) → ℂ} (hK : BM K)
    (h : ∀ α : Fin k → ℤ, ∫ w in cube k, K w * ∏ i, ch (α i) (w i) = 0) :
    ∀ᵐ w ∂(volume.restrict (cube k)), K w = 0 := by
  obtain ⟨hm, B, hB⟩ := hK
  let G : UnitAddTorus (Fin k) → ℂ := fun t => K (repT t)
  have hGm : Measurable G := hm.comp measurable_repT
  have hG2 : MemLp G 2 volume := MemLp.of_bound hGm.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun t => hB _ (cubeO_subset (repT_mem t)))
  have hcoef : ∀ n : Fin k → ℤ, UnitAddTorus.mFourierCoeff G n = 0 := by
    intro n
    rw [UnitAddTorus.mFourierCoeff_eq_integral G n 0, ← h n, ← setIntegral_congr_set cubeO_ae]
    refine setIntegral_congr_fun measurableSet_cubeO fun w hw => ?_
    simp only [G, smul_eq_mul]
    rw [mFourier_mk, repT_mk hw, mul_comm]
  have hzero : hG2.toLp G = 0 := by
    have h1 : UnitAddTorus.mFourierBasis.repr (hG2.toLp G) = 0 := by
      ext n
      rw [UnitAddTorus.mFourierBasis_repr]
      refine Eq.trans ?_ (hcoef n)
      refine integral_congr_ae ?_
      filter_upwards [hG2.coeFn_toLp] with t ht
      rw [ht]
    exact (LinearIsometryEquiv.map_eq_zero_iff _).mp h1
  have hGz : G =ᵐ[volume] 0 := by
    have h1 := hG2.coeFn_toLp
    rw [hzero] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)
  have hint : ∫ w in cubeO k, ‖K w‖ ^ 2 = 0 := by
    have h1 : ∫ t, ‖G t‖ ^ 2 = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ ℝ)
      filter_upwards [hGz] with t ht
      simp [ht]
    rw [UnitAddTorus.integral_preimage (fun t => ‖G t‖ ^ 2) 0] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_cubeO fun w hw => ?_
    simp only [G]
    rw [repT_mk hw]
  have hfin : volume (cubeO k) ≠ ⊤ :=
    ((measure_mono cubeO_subset).trans_lt (isCompact_cube k).measure_lt_top).ne
  have hi : IntegrableOn (fun w => ‖K w‖ ^ 2) (cubeO k) := by
    refine Measure.integrableOn_of_bounded (M := B ^ 2) hfin
      (hm.norm.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_cubeO).mpr (Filter.Eventually.of_forall fun w hw => ?_))
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB w (cubeO_subset hw)) 2
  have h2 := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict (cubeO k))
    (fun w => by positivity) hi).mp hint
  rw [← Measure.restrict_congr_set cubeO_ae]
  filter_upwards [h2] with w hw
  simpa using hw

end LehmerLim
