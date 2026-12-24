import Proofs.LehmerPin_Beta
import Proofs.LehmerPin_Dens
import Proofs.LehmerPin_Cham
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The end of the pattern

If the functional with the density `winH` of the last letter vanishes at all balanced lists of
elements, then the coefficient vector does not depend on its last letter (`edge_indep`).
-/

open Finset MeasureTheory

namespace LehmerLim

lemma analytic_ch (ξ : ℤ) (x : ℝ) : AnalyticAt ℝ (ch ξ) x := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => -(2 * Real.pi * Complex.I * ξ) * (x : ℂ)) x :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt x)
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h1

lemma analytic_kap (ξ : ℤ) (x : ℝ) : AnalyticAt ℝ (kap ξ) x := by
  have h : kap ξ = fun x => (1 - ch ξ x) * (2 * Real.pi * Complex.I * ξ : ℂ)⁻¹ := by
    funext x; rw [kap, div_eq_mul_inv]
  rw [h]
  exact (analyticAt_const.sub (analytic_ch ξ x)).mul analyticAt_const

lemma analytic_opA (ξ : ℤ) {f : ℝ → ℂ} (hf : ∀ x, AnalyticAt ℝ f x) (x : ℝ) :
    AnalyticAt ℝ (opA ξ f) x := ((hf x).mul (analytic_kap ξ x)).deriv.neg

lemma analytic_winH (x : ℝ) : AnalyticAt ℝ winH x := by
  unfold winH
  have h : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) x := Complex.ofRealCLM.analyticAt x
  exact ((analyticAt_const.mul (h.pow 2)).sub (analyticAt_const.mul h)).add analyticAt_const

/-- The primitive of the density of the last letter. -/
noncomputable def edH (x : ℝ) : ℂ := opA (-1) winH x * kap 2 x

lemma kap_eq_zero {ξ : ℤ} (hξ : ξ ≠ 0) {x : ℝ} (h : kap ξ x = 0) : ch ξ x = 1 := by
  have hc : (2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by
    have : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    simp [Real.pi_ne_zero, this]
  rcases div_eq_zero_iff.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd h hc

lemma ch_ne_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : ch 2 x ≠ 1 := by
  intro h
  rw [ch, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : ((-(2 * x) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ hpi ?_
    push_cast at hn ⊢
    linear_combination hn
  have h3 : -(2 * x) = n := Complex.ofReal_injective h2
  have h4 : (n : ℝ) < 0 := by linarith
  have h5 : (-1 : ℝ) < n := by linarith
  have h6 : n < 0 := by exact_mod_cast h4
  have h7 : -1 < n := by exact_mod_cast h5
  omega

lemma nlc_edH : Nlc edH := by
  intro a b _ hab _ z
  by_contra! h
  have hx : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hA : AnalyticOnNhd ℝ edH Set.univ := fun x _ =>
    (analytic_opA (-1) analytic_winH x).mul (analytic_kap 2 x)
  have h1 := hA.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => z)
    (fun x _ => analyticAt_const) isPreconnected_univ (Set.mem_univ ((a + b) / 2))
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h)
  have hz : z = 0 := by
    have := h1 (Set.mem_univ (0 : ℝ))
    simp only [edH] at this
    rw [← this]; simp [kap, ch_zero]
  have h2 : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), opA (-1) winH x = 0 := by
    intro x hx
    have h3 := h1 (Set.mem_univ x)
    simp only [edH, hz] at h3
    exact (mul_eq_zero.mp h3).resolve_right fun h4 =>
      ch_ne_one hx.1 hx.2 (kap_eq_zero (by norm_num) h4)
  let G : ℝ → ℂ := fun x => winH x * kap (-1) x
  have hG : ∀ x, AnalyticAt ℝ G x := fun x => (analytic_winH x).mul (analytic_kap (-1) x)
  have h4 : G (1 / 2) = G 0 := by
    have h5 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), G x = G 0 := by
      refine constant_of_derivWithin_zero (fun x _ => (hG x).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hd : deriv G x = 0 := by
        rcases eq_or_lt_of_le hx.1 with h0 | h0
        · -- continuity of the derivative at `0`
          have hc : Continuous (deriv G) := by
            rw [continuous_iff_continuousAt]; exact fun x => (hG x).deriv.continuousAt
          have hcl : x ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
            rw [closure_Ioo (by norm_num)]; exact ⟨hx.1, hx.2.le⟩
          exact closure_minimal (s := Set.Ioo (0 : ℝ) (1 / 2)) (t := {x | deriv G x = 0})
            (fun y hy => neg_eq_zero.mp (h2 y hy)) (isClosed_eq hc continuous_const) hcl
        · exact neg_eq_zero.mp (h2 x ⟨h0, hx.2⟩)
      rw [(hG x).differentiableAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) x (Set.Ico_subset_Icc_self hx)), hd]
    exact h5 _ (by norm_num)
  have h6 : G 0 = 0 := by simp [G, kap, ch_zero]
  rw [h6] at h4
  rcases mul_eq_zero.mp h4 with h7 | h7
  · unfold winH at h7
    have h8 := congrArg Complex.re h7
    norm_num [← Complex.ofReal_ofNat, ← Complex.ofReal_pow] at h8
  · have h8 := kap_eq_zero (by norm_num) h7
    rw [ch, show (-(2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ)) * (((1 / 2 : ℝ)) : ℂ)) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I] at h8
    norm_num at h8

/-- The coefficient vector does not depend on its last letter. -/
theorem edge_indep {m : ℕ} {c : Equiv.Perm (Fin (m + 1)) → ℂ}
    (H : ∀ E, AdmE E → (E.map fun q => (q.1 : ℚ) / q.2).sum = 0 →
      dRunB (m + 1) 0 1 (E.map fun q => (q.1, (q.2 : ℝ))) (dfunOf (m + 1) c) 1 (fun _ => winH) = 0)
    {w w' : Fin (m + 1) → ℝ} (hw : Function.Injective w) (hw' : Function.Injective w')
    (hww : ∀ i : Fin m, w i.castSucc = w' i.castSucc) : c (ordOf w) = c (ordOf w') := by
  have hs : Smooth edH := by
    have h1 : Smooth (opA (-1) winH) := opA_smooth (-1) winH_smooth
    have h2 : Smooth (kap 2) := contDiff_infty.mpr fun n => ContDiff.div_const
      (contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp) _
    exact h1.mul h2
  refine last_indep (H := edH) (hs.of_le (by exact_mod_cast le_top)) ?_ nlc_edH (fun L => ?_) hw hw' hww
  · simp [edH, kap, ch_zero, ch_one]
  · exact dens_free c ⟨winH, winH_smooth⟩ H L

end LehmerLim
