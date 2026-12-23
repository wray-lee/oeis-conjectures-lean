import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Functions that agree with their running averages

A bounded function that agrees off a finite set with its running averages from `0` is constant on
`(0, y)`, and one that agrees with its running averages from `1` is zero on `(y, 1)`.
-/

open MeasureTheory Set

namespace LehmerLim

/-- If `φ z = z⁻¹ * ∫ t in a..z, φ t` on an interval off a finite set, then the running average is
constant there. -/
theorem running_const {φ : ℝ → ℂ} (hi : ∀ a b, IntervalIntegrable φ volume a b)
    (hm : Measurable φ) (E : Finset ℝ) (a : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (h : ∀ z ∈ Ioo u v, z ∉ E → φ z = (z : ℂ)⁻¹ * ∫ t in a..z, φ t) :
    (u : ℂ)⁻¹ * ∫ t in a..u, φ t = (v : ℂ)⁻¹ * ∫ t in a..v, φ t := by
  have hG : Continuous fun z => ∫ t in a..z, φ t := intervalIntegral.continuous_primitive hi a
  have hinv : ∀ z : ℝ, 0 < z → HasDerivAt (fun z : ℝ => (z : ℂ)⁻¹) (-((z : ℂ) ^ 2)⁻¹) z := by
    intro z hz
    exact (hasDerivAt_inv (x := (z : ℂ)) (by exact_mod_cast hz.ne')).comp_ofReal
  have key := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun z : ℝ => (z : ℂ)⁻¹ * ∫ t in a..z, φ t) (fun _ => 0) huv (E.finite_toSet.countable)
    (fun z hz => ((hinv z (hu.trans_le hz.1)).continuousAt.mul hG.continuousAt).continuousWithinAt)
    (fun z hz => by
      have hz0 : 0 < z := hu.trans hz.1.1
      have hnhds : ∀ᶠ x in nhds z, x ∈ Ioo u v ∧ x ∉ E :=
        Filter.Eventually.and (Ioo_mem_nhds hz.1.1 hz.1.2)
          (E.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)
      have hc : ContinuousAt φ z := by
        have h1 : ContinuousAt (fun z : ℝ => (z : ℂ)⁻¹ * ∫ t in a..z, φ t) z :=
          (hinv z hz0).continuousAt.mul hG.continuousAt
        exact h1.congr (hnhds.mono fun x hx => (h x hx.1 hx.2).symm)
      have hd := (hinv z hz0).mul (intervalIntegral.integral_hasDerivAt_right (hi a z)
        hm.stronglyMeasurable.stronglyMeasurableAtFilter hc)
      convert hd using 1
      rw [h z hz.1 hz.2]
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
      field_simp
      ring)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at key
  exact (sub_eq_zero.mp key.symm).symm

/-- A bounded function that agrees off a finite set with its running averages is constant on `(0, y)`
and zero on `(y, 1)`. -/
theorem slot_const {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {φ : ℝ → ℂ} (hm : Measurable φ)
    (hb : ∃ B : ℝ, ∀ z, ‖φ z‖ ≤ B) (E : Finset ℝ)
    (hR : ∀ z ∈ Set.Ioo 0 y, z ∉ E → φ z = (z : ℂ)⁻¹ * ∫ t in (0:ℝ)..z, φ t)
    (hL : ∀ z ∈ Set.Ioo y 1, z ∉ E → φ z = -((z : ℂ)⁻¹ * ∫ t in z..(1:ℝ), φ t)) :
    (∃ C : ℂ, ∀ z ∈ Set.Ioo 0 y, z ∉ E → φ z = C) ∧ ∀ z ∈ Set.Ioo y 1, z ∉ E → φ z = 0 := by
  obtain ⟨B, hB⟩ := hb
  have hi : ∀ a b, IntervalIntegrable φ volume a b := fun a b =>
    (intervalIntegrable_const (c := B)).mono_fun hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hB x).trans (le_abs_self B))
  have hL' : ∀ z ∈ Set.Ioo y 1, z ∉ E → φ z = (z : ℂ)⁻¹ * ∫ t in (1:ℝ)..z, φ t :=
    fun z hz hE => by rw [hL z hz hE, intervalIntegral.integral_symm 1 z]; ring
  constructor
  · refine ⟨((y / 2 : ℝ) : ℂ)⁻¹ * ∫ t in (0:ℝ)..(y / 2), φ t, fun z hz hE => ?_⟩
    rw [hR z hz hE]
    rcases le_total z (y / 2) with h | h
    · exact running_const hi hm E 0 hz.1 h fun x hx =>
        hR x ⟨hz.1.trans hx.1, hx.2.trans (by linarith)⟩
    · exact (running_const hi hm E 0 (by linarith) h fun x hx =>
        hR x ⟨(by linarith : (0:ℝ) < y / 2).trans hx.1, hx.2.trans hz.2⟩).symm
  · intro z hz hE
    rw [hL' z hz hE, running_const hi hm E 1 (hy0.trans hz.1) hz.2.le fun x hx =>
      hL' x ⟨hz.1.trans hx.1, hx.2⟩]
    simp

end LehmerLim
