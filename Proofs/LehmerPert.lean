import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Limits of kernels of convergent functionals

`eventually_finrank_le_of_limits` bounds the dimension of a sequence of subspaces by a subspace that
contains all limits of their elements. `exists_second_order` is the second-order condition that such
a limit satisfies when the functionals are of order `1 / n` on the common kernel of their limits.
-/

open Finset Filter Topology

namespace LehmerLim

variable {ι : Type*} [Fintype ι]

set_option linter.unusedFintypeInType false

/-- Rational vectors as complex vectors. -/
def castV (v : ι → ℚ) : ι → ℂ := fun i => (v i : ℂ)

/-- Rational vectors that are independent over `ℚ` are independent over `ℂ`. -/
lemma linearIndependent_castV {d : ℕ} {b : Fin d → ι → ℚ} (hb : LinearIndependent ℚ b) :
    LinearIndependent ℂ fun j => castV (b j) := by
  classical
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℚ b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun m hm =>
      funext (Fintype.linearIndependent_iff.mp hb m (by rwa [Fintype.linearCombination_apply] at hm)))
  have hgb : ∀ j, g (b j) = Pi.single j 1 := fun j => by
    have h := LinearMap.congr_fun hg (Pi.single j 1)
    simpa using h
  rw [Fintype.linearIndependent_iff]
  intro a ha j₀
  let φ : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ i, (g (Pi.single i 1) j₀ : ℂ) • LinearMap.proj i
  have hφ : ∀ v : ι → ℚ, φ (castV v) = (g v j₀ : ℂ) := fun v => by
    have hv : v = ∑ i, v i • Pi.single i (1 : ℚ) := by
      funext i; simp [Pi.single_apply, Finset.sum_apply]
    have hgv : g v j₀ = ∑ i, v i * g (Pi.single i 1) j₀ := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [hgv]
    simp [φ, castV, LinearMap.sum_apply, mul_comm]
  have h0 := congrArg φ ha
  rw [map_zero, map_sum] at h0
  simpa [map_smul, hφ, hgb, Pi.single_apply, apply_ite ((↑) : ℚ → ℂ)] using h0

/-- The complex span of a rational subspace. -/
def spanC (H : Submodule ℚ (ι → ℚ)) : Submodule ℂ (ι → ℂ) := Submodule.span ℂ (castV '' H)

lemma finrank_le_spanC (H : Submodule ℚ (ι → ℚ)) :
    Module.finrank ℚ H ≤ Module.finrank ℂ (spanC H) := by
  have h1 := (Module.finBasis ℚ H).linearIndependent.map' H.subtype H.ker_subtype
  have h2 := linearIndependent_castV h1
  let v : Fin (Module.finrank ℚ H) → spanC H := fun j =>
    ⟨castV (Module.finBasis ℚ H j : ι → ℚ),
      Submodule.subset_span ⟨_, (Module.finBasis ℚ H j).2, rfl⟩⟩
  have h3 : LinearIndependent ℂ v := LinearIndependent.of_comp (spanC H).subtype h2
  simpa using h3.fintype_card_le_finrank

omit [Fintype ι] in
lemma spanC_le_ker {H : Submodule ℚ (ι → ℚ)} {φ : (ι → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ c ∈ H, φ (castV c) = 0) : ∀ v ∈ spanC H, φ v = 0 := by
  have : spanC H ≤ LinearMap.ker φ := Submodule.span_le.mpr fun v hv => by
    obtain ⟨c, hc, rfl⟩ := hv
    exact h c hc
  exact fun v hv => this hv

/-- A subspace that contains all limits of elements bounds the dimensions for large `n`. -/
theorem eventually_finrank_le_of_limits (L : ℕ → Submodule ℂ (ι → ℂ)) (S : Submodule ℂ (ι → ℂ))
    (h : ∀ (u : ℕ → ℕ) (c : ℕ → ι → ℂ) (v : ι → ℂ), Tendsto u atTop atTop →
      (∀ n, c n ∈ L (u n)) → Tendsto c atTop (𝓝 v) → v ∈ S) :
    ∀ᶠ n in atTop, Module.finrank ℂ (L n) ≤ Module.finrank ℂ S := by
  by_contra hcon
  obtain ⟨u, hu, hP⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
  obtain ⟨T, hT⟩ := S.exists_isCompl
  have key : ∀ n, ∃ v ∈ L (u n) ⊓ T, ‖v‖ = 1 := by
    intro n
    have h1 := not_le.mp (hP n)
    have h2 := Submodule.finrank_add_eq_of_isCompl hT
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (L (u n)) T
    have h4 := Submodule.finrank_le (L (u n) ⊔ T)
    have h5 : L (u n) ⊓ T ≠ ⊥ := fun h0 => by
      rw [h0, finrank_bot] at h3
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h5
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, Submodule.smul_mem _ _ hw, ?_⟩
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  choose c hc hc1 using key
  obtain ⟨v, hv, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq
    (x := c) fun n => by simpa using hc1 n
  have hvS := h (u ∘ ψ) (c ∘ ψ) v (hu.tendsto_atTop.comp hψ.tendsto_atTop)
    (fun n => (hc (ψ n)).1) hlim
  have hvT : v ∈ T := T.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (hc (ψ n)).2)
  have h0 : v = 0 := by
    have : v ∈ S ⊓ T := ⟨hvS, hvT⟩
    rwa [hT.inf_eq_bot, Submodule.mem_bot] at this
  rw [h0] at hv
  simp at hv

/-- Pointwise convergence of linear functionals is locally uniform. -/
lemma tendsto_apply {lam : ℕ → (ι → ℂ) →ₗ[ℂ] ℂ} {lim : (ι → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ v, Tendsto (fun n => lam n v) atTop (𝓝 (lim v))) {x : ℕ → ι → ℂ} {v : ι → ℂ}
    (hx : Tendsto x atTop (𝓝 v)) : Tendsto (fun n => lam n (x n)) atTop (𝓝 (lim v)) := by
  classical
  have e : ∀ (φ : (ι → ℂ) →ₗ[ℂ] ℂ) w, φ w = ∑ i, w i * φ (Pi.single i 1) := fun φ w => by
    conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : ℂ) by
      funext i; simp [Pi.single_apply, Finset.sum_apply]]
    simp [map_sum, map_smul]
  rw [e lim v]
  exact (tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.mp hx) i).mul (h _)).congr
    fun n => (e (lam n) (x n)).symm

/-- A family that is bounded at every vector of a subspace tends to zero along null sequences. -/
lemma tendsto_zero_of_bounded {K : Submodule ℂ (ι → ℂ)} {φ : ℕ → (ι → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ v ∈ K, ∃ C : ℝ, ∀ᶠ n in atTop, ‖φ n v‖ ≤ C) {x : ℕ → ι → ℂ} (hx : ∀ n, x n ∈ K)
    (h0 : Tendsto x atTop (𝓝 0)) : Tendsto (fun n => φ n (x n)) atTop (𝓝 0) := by
  let b := Module.finBasis ℂ K
  let y : ℕ → K := fun n => ⟨x n, hx n⟩
  have hy : Tendsto y atTop (𝓝 0) := tendsto_subtype_rng.mpr h0
  have e : ∀ n, φ n (x n) = ∑ j, b.repr (y n) j * φ n (b j) := fun n => by
    have h1 : x n = ∑ j, b.repr (y n) j • (b j : ι → ℂ) :=
      (congrArg Subtype.val (b.sum_repr (y n))).symm.trans (by rw [Submodule.coe_sum]; rfl)
    conv_lhs => rw [h1]
    simp [map_sum, map_smul]
  simp only [e]
  rw [show (0 : ℂ) = ∑ _j : Fin (Module.finrank ℂ K), (0 : ℂ) by simp]
  refine tendsto_finsetSum _ fun j _ => ?_
  obtain ⟨C, hC⟩ := h (b j) (b j).2
  have h2 : Tendsto (fun n => b.repr (y n) j) atTop (𝓝 0) := by
    have hc : Continuous fun w : K => b.repr w j :=
      (Finsupp.lapply j ∘ₗ b.repr.toLinearMap).continuous_of_finiteDimensional
    have h3 : Tendsto (fun n => b.repr (y n) j) atTop (𝓝 (b.repr (0 : K) j)) :=
      (hc.tendsto 0).comp hy
    rwa [map_zero, Finsupp.zero_apply] at h3
  exact h2.zero_mul_isBoundedUnder_le ⟨C, by simpa [Filter.eventually_map] using hC⟩

/-- If the values of convergent functionals at `x n` converge, the limits are attained. -/
lemma exists_limit_value {E : Type*} {lam : ℕ → E → (ι → ℂ) →ₗ[ℂ] ℂ}
    {lim : E → (ι → ℂ) →ₗ[ℂ] ℂ} (h : ∀ e v, Tendsto (fun n => lam n e v) atTop (𝓝 (lim e v)))
    {T : Submodule ℂ (ι → ℂ)} (hT : Disjoint (⨅ e, LinearMap.ker (lim e)) T) {x : ℕ → ι → ℂ}
    (hx : ∀ n, x n ∈ T) {a : E → ℂ} (ha : ∀ e, Tendsto (fun n => lam n e (x n)) atTop (𝓝 (a e))) :
    ∃ ρ : ι → ℂ, ∀ e, lim e ρ = a e := by
  by_cases hinf : Tendsto (fun n => ‖x n‖) atTop atTop
  · exfalso
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hinf.eventually_ge_atTop 1)
    let y : ℕ → ι → ℂ := fun n => ((‖x (n + n₀)‖⁻¹ : ℝ) : ℂ) • x (n + n₀)
    have hy1 : ∀ n, ‖y n‖ = 1 := fun n => by
      have h1 := hn₀ (n + n₀) (by omega)
      simp only [y]
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (by linarith)
    obtain ⟨v, hv, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : ι → ℂ) 1).tendsto_subseq
      (x := y) fun n => by simpa using hy1 n
    have hvT : v ∈ T := T.isClosed_of_finiteDimensional.mem_of_tendsto hlim
      (Eventually.of_forall fun n => T.smul_mem _ (hx _))
    have hs : Tendsto (fun n => ψ n + n₀) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hψ.tendsto_atTop
    have hvK : v ∈ ⨅ e, LinearMap.ker (lim e) := by
      refine (Submodule.mem_iInf _).mpr fun e => LinearMap.mem_ker.mpr ?_
      have h1 := tendsto_apply (lam := fun n => lam (ψ n + n₀) e) (lim := lim e)
        (fun w => (h e w).comp hs) hlim
      have h2 : Tendsto (fun n => ((‖x (ψ n + n₀)‖⁻¹ : ℝ) : ℂ) * lam (ψ n + n₀) e (x (ψ n + n₀)))
          atTop (𝓝 (((0 : ℝ) : ℂ) * a e)) :=
        ((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (hinf.comp hs))).mul ((ha e).comp hs)
      rw [Complex.ofReal_zero, zero_mul] at h2
      refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
      simp [y, map_smul]
    have h0 : v = 0 := Submodule.disjoint_def.mp hT v hvK hvT
    rw [h0] at hv
    simp at hv
  · obtain ⟨B, hB⟩ : ∃ B : ℝ, ∃ᶠ n in atTop, ‖x n‖ < B := by
      by_contra hno
      push Not at hno
      refine hinf (tendsto_atTop.mpr fun B => ?_)
      have := hno B
      simpa [not_frequently] using this
    obtain ⟨u, hu, hP⟩ := extraction_of_frequently_atTop hB
    obtain ⟨ρ, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) B).tendsto_subseq
      (x := x ∘ u) fun n => by simpa using (hP n).le
    refine ⟨ρ, fun e => ?_⟩
    have hs := hu.tendsto_atTop.comp hψ.tendsto_atTop
    exact tendsto_nhds_unique (tendsto_apply (lam := fun n => lam (u (ψ n)) e) (lim := lim e)
      (fun w => (h e w).comp hs) hlim) ((ha e).comp hs)

/-- The second-order condition at a limit `v` of vectors that are killed by the functionals. -/
theorem exists_second_order {E : Type*} {lam : ℕ → E → (ι → ℂ) →ₗ[ℂ] ℂ}
    {lim : E → (ι → ℂ) →ₗ[ℂ] ℂ} (h : ∀ e v, Tendsto (fun n => lam n e v) atTop (𝓝 (lim e v)))
    (hb : ∀ e, ∀ v ∈ ⨅ e, LinearMap.ker (lim e), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖(n : ℂ) * lam n e v‖ ≤ C)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {c : ℕ → ι → ℂ} {v : ι → ℂ}
    (hc : Tendsto c atTop (𝓝 v)) (hvan : ∀ e, ∀ᶠ n in atTop, lam (u n) e (c n) = 0)
    {w : ℕ → ι → ℂ} (hw : Tendsto w atTop (𝓝 v)) {mu : E → ℂ}
    (hmu : ∀ e, Tendsto (fun n : ℕ => (n : ℂ) * lam n e (w n)) atTop (𝓝 (mu e))) :
    ∃ ρ : ι → ℂ, ∀ e, mu e + lim e ρ = 0 := by
  set K : Submodule ℂ (ι → ℂ) := ⨅ e, LinearMap.ker (lim e) with hK
  obtain ⟨T, hT⟩ := K.exists_isCompl
  let P : (ι → ℂ) →ₗ[ℂ] K := K.projectionOnto T hT
  let δ : ℕ → ι → ℂ := fun n => c n - w (u n)
  let κ : ℕ → ι → ℂ := fun n => (P (δ n) : ι → ℂ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa using hc.sub (hw.comp hu)
  have hκ : Tendsto κ atTop (𝓝 0) := by
    have hcont : Continuous fun x => (P x : ι → ℂ) :=
      (K.subtype ∘ₗ P).continuous_of_finiteDimensional
    have h3 : Tendsto κ atTop (𝓝 ((P 0 : K) : ι → ℂ)) := (hcont.tendsto 0).comp hδ
    rwa [map_zero, Submodule.coe_zero] at h3
  have hτ : ∀ n, (u n : ℂ) • (δ n - κ n) ∈ T := fun n => by
    refine T.smul_mem _ ?_
    have h1 : P (δ n - κ n) = 0 := by
      have h2 : P (κ n) = P (δ n) := Submodule.projectionOnto_apply_left hT (P (δ n))
      rw [map_sub, h2, sub_self]
    exact (Submodule.projectionOnto_apply_eq_zero_iff hT).mp h1
  have ha : ∀ e, Tendsto (fun n => lam (u n) e ((u n : ℂ) • (δ n - κ n))) atTop (𝓝 (-mu e)) := by
    intro e
    have h1 : Tendsto (fun n => ((u n : ℂ) • lam (u n) e) (κ n)) atTop (𝓝 0) :=
      tendsto_zero_of_bounded (K := K) (φ := fun n => (u n : ℂ) • lam (u n) e) (fun v hv => by
        obtain ⟨C, hC⟩ := hb e v hv
        exact ⟨C, hu.eventually hC⟩) (fun n => (P (δ n)).2) hκ
    have h2 := ((hmu e).comp hu).neg.sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hvan e] with n hn
    simp only [Function.comp_apply, LinearMap.smul_apply, smul_eq_mul, map_smul, map_sub, δ, hn]
    ring
  obtain ⟨ρ, hρ⟩ := exists_limit_value (lam := fun n => lam (u n)) (lim := lim)
    (fun e v => (h e v).comp hu) hT.disjoint hτ ha
  exact ⟨ρ, fun e => by rw [hρ e, add_neg_cancel]⟩

end LehmerLim
