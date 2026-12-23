import Proofs.LehmerDen_Bg

/-!
# Relabelling, changes of representation, and changes of variables

Three general tools for the jump functional: the sum over the orders reduces to the identity order;
the sum over fillings depends only on the sum of the products of position function and density in
each slot; and an integral over a product of cells is an integral over the unit cube.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

/-- Relabelling of the letters in a mass. -/
lemma VV_perm (ν : Measure ℝ) [IsFiniteMeasure ν] (pos : ℝ → ℝ) (Y : ℝ) (a : Fin k → ℝ → ℂ)
    (σ : Equiv.Perm (Fin k)) : VV ν pos Y a σ = VV ν pos Y (fun u => a (σ u)) 1 := by
  classical
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin k => ℝ) (fun _ => ν) σ
  unfold VV
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  have e : ∀ i, MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ ζ (σ i) = ζ i := fun i =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin k => ℝ) σ ζ i
  have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ ζ ∈ ordSet pos Y σ ↔
      ζ ∈ ordSet pos Y (1 : Equiv.Perm (Fin k)) := by
    rw [mem_ordSet, mem_ordSet, ← σ.forall_congr_right (q := fun u =>
      pos (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ ζ u) < Y)]
    simp only [e, Equiv.Perm.one_apply]
  have h2 : ∏ u, a u (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ ζ u) =
      ∏ u, a (σ u) (ζ u) := by
    rw [← Equiv.prod_comp σ]
    simp only [e]
  simp only [Set.indicator_apply, h1, h2]

/-- The summand of the jump functional for the identity order. -/
noncomputable def NS (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ)
    (o : Fin k → Option Lett) (p q : Fin k) : ℂ :=
  VV (nu N) (posJ z y b) 2 (slotA z y a b o p q) 1 *
    Mg c p q (fun x => chiO (o p) x * chiO (o q) x * θ x) fun i => chiO (o i)

lemma NO_eq_NS (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ)
    (o : Fin k → Option Lett) : NO c z N y a b θ o =
      ∑ σ : Equiv.Perm (Fin k), ∑ q, ∑ p ∈ univ \ {q}, NS c z N y a b θ (o ∘ σ) p q := by
  unfold NO
  have h : ∀ q, ∑ p ∈ univ \ {q}, ∑ σ : Equiv.Perm (Fin k), VV (nu N) (posJ z y b) 2
      (slotA z y a b o p q) σ * Mg c (σ.symm p) (σ.symm q)
        (fun x => chiO (o p) x * chiO (o q) x * θ x) (fun i => chiO (o (σ i))) =
      ∑ σ : Equiv.Perm (Fin k), ∑ p ∈ univ \ {q},
        NS c z N y a b θ (o ∘ σ) (σ.symm p) (σ.symm q) := by
    intro q
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun p _ => ?_
    rw [VV_perm]
    unfold NS
    have e : (fun u => slotA z y a b o p q (σ u)) =
        slotA z y a b (o ∘ σ) (σ.symm p) (σ.symm q) := by
      funext u
      unfold slotA
      simp only [Function.update_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.eq_symm_apply]
    rw [e]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.symm_apply_apply]
  refine sum_nbij' σ.symm σ ?_ ?_ ?_ ?_ ?_
  · intro p hp; simpa [Equiv.symm_apply_eq] using hp
  · intro p hp; simpa using hp
  · simp
  · simp
  · simp

/-- The sum over the fillings reduces to the identity order. -/
theorem sum_NO_eq {J : Type} [Fintype J] (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ)
    (a b : ℕ) (θ : ℝ → ℂ) (h : J → Lett) :
    ∑ f : Fin k → Option J, NO c z N y a b θ (fun u => (f u).map h) =
      (k.factorial : ℂ) * ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Option J,
        NS c z N y a b θ (fun u => (f u).map h) p q := by
  simp only [NO_eq_NS]
  rw [sum_comm]
  have e : ∀ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Option J, ∑ q, ∑ p ∈ univ \ {q},
      NS c z N y a b θ ((fun u => (f u).map h) ∘ σ) p q =
      ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Option J,
        NS c z N y a b θ (fun u => (f u).map h) p q := by
    intro σ
    refine (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Option J))) _
      (fun f => ∑ q, ∑ p ∈ univ \ {q}, NS c z N y a b θ (fun u => (f u).map h) p q)
      fun f => rfl).trans ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_comm
  rw [sum_congr rfl fun σ _ => e σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

lemma cube_measure (k : ℕ) : (volume : Measure (Fin k → ℝ)).restrict (cube k) =
    Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [volume_pi]
  exact Measure.restrict_pi_pi _ _

section Rep

variable {O : Type} [Fintype O]

private lemma rep_form (ν : Measure ℝ) [IsFiniteMeasure ν] {pos : ℝ → ℝ} (hpos : Measurable pos)
    (Y : ℝ) (σ : Equiv.Perm (Fin k)) {K : (Fin k → ℝ) → ℂ} (hK : BM K) (v : Fin k → Fin k)
    {a χ : Fin k → O → ℝ → ℂ} (ha : ∀ u o, BP (a u o)) (hχ : ∀ u o, BD (χ u o)) :
    ∑ f : Fin k → O, VV ν pos Y (fun u => a u (f u)) σ *
        ∫ w in cube k, K w * ∏ u, χ u (f u) (w (v u)) =
      ∫ ζ, (∫ w in cube k, (ordSet pos Y σ).indicator
        (fun ζ => K w * ∏ u, ∑ o, a u o (ζ u) * χ u o (w (v u))) ζ)
          ∂(Measure.pi fun _ : Fin k => ν) := by
  classical
  have hB : ∀ f : Fin k → O, BM fun w => K w * ∏ u, χ u (f u) (w (v u)) := fun f =>
    hK.mul (BM.finprod _ fun u _ => BM.comp_eval (hχ u (f u)) (v u))
  unfold VV
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun f _ => ((integrable_prod_slots ν fun u => ha u (f u)).indicator
    (measurableSet_ordSet hpos Y σ)).mul_const _]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun f _ => (hB f).integrableOn.const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hm : ζ ∈ ordSet pos Y σ
  · simp only [Set.indicator_of_mem hm]
    rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib]; ring
  · simp [Set.indicator_of_notMem hm]

/-- The sum over the fillings depends only on the sum of the products in each slot. -/
theorem rep_congr {O' : Type} [Fintype O'] (ν : Measure ℝ) [IsFiniteMeasure ν] {pos : ℝ → ℝ}
    (hpos : Measurable pos) (Y : ℝ) (σ : Equiv.Perm (Fin k)) {K : (Fin k → ℝ) → ℂ} (hK : BM K)
    (v : Fin k → Fin k) {a χ : Fin k → O → ℝ → ℂ} (ha : ∀ u o, BP (a u o))
    (hχ : ∀ u o, BD (χ u o)) {a' χ' : Fin k → O' → ℝ → ℂ} (ha' : ∀ u o, BP (a' u o))
    (hχ' : ∀ u o, BD (χ' u o)) (h : ∀ u, ∀ᵐ x ∂ν, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∑ o, a u o x * χ u o t = ∑ o, a' u o x * χ' u o t) :
    ∑ f : Fin k → O, VV ν pos Y (fun u => a u (f u)) σ *
        ∫ w in cube k, K w * ∏ u, χ u (f u) (w (v u)) =
      ∑ f : Fin k → O', VV ν pos Y (fun u => a' u (f u)) σ *
        ∫ w in cube k, K w * ∏ u, χ' u (f u) (w (v u)) := by
  rw [rep_form ν hpos Y σ hK v ha hχ, rep_form ν hpos Y σ hK v ha' hχ']
  have h1 : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin k => ν), ∀ u, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∑ o, a u o (ζ u) * χ u o t = ∑ o, a' u o (ζ u) * χ' u o t :=
    ae_all_iff.mpr fun u =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => ν) (i := u)).eventually (h u)
  have h2 : ∀ᵐ w ∂((volume : Measure (Fin k → ℝ)).restrict (cube k)), ∀ u,
      w u ∈ Set.Ico (0 : ℝ) 1 := by
    rw [cube_measure]
    refine ae_pi_all ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Set.Icc 0 1), x ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  refine integral_congr_ae (h1.mono fun ζ hζ => integral_congr_ae (h2.mono fun w hw => ?_))
  classical
  simp only [Set.indicator_apply]
  rw [prod_congr rfl fun u _ => hζ u _ (hw (v u))]

end Rep

/-- An integral over a product of cells, in the coordinates of the cells. -/
theorem pi_cov {ν l : Measure ℝ} [IsFiniteMeasure ν] [IsProbabilityMeasure l] {S : Fin k → Set ℝ}
    (hS : ∀ u, MeasurableSet (S u)) {L : Fin k → ℝ} (hL : ∀ u, 0 ≤ L u) {Φ : Fin k → ℝ → ℝ}
    (hΦ : ∀ u, Measurable (Φ u))
    (h : ∀ u, ν.restrict (S u) = ENNReal.ofReal (L u) • Measure.map (Φ u) l)
    {F : (Fin k → ℝ) → ℂ} (hF : Measurable F) :
    ∫ ζ, (∏ u, (S u).indicator (fun _ => (1 : ℂ)) (ζ u)) * F ζ ∂(Measure.pi fun _ : Fin k => ν) =
      (∏ u, (L u : ℂ)) * ∫ t, F (fun u => Φ u (t u)) ∂(Measure.pi fun _ : Fin k => l) := by
  have hm : Measurable fun (t : Fin k → ℝ) u => Φ u (t u) :=
    measurable_pi_iff.mpr fun u => (hΦ u).comp (measurable_pi_apply u)
  have key : (Measure.pi fun u => ν.restrict (S u)) = ENNReal.ofReal (∏ u, L u) •
      Measure.map (fun (t : Fin k → ℝ) u => Φ u (t u)) (Measure.pi fun _ : Fin k => l) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have e : (fun (t : Fin k → ℝ) u => Φ u (t u)) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun u => Φ u ⁻¹' s u := by ext t; simp
    rw [e, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun u _ => hL u, smul_eq_mul,
      ← prod_mul_distrib]
    refine prod_congr rfl fun u _ => ?_
    rw [h u, Measure.smul_apply, Measure.map_apply (hΦ u) (hs u), smul_eq_mul]
  have h1 : ∀ ζ : Fin k → ℝ, (∏ u, (S u).indicator (fun _ => (1 : ℂ)) (ζ u)) * F ζ =
      (Set.univ.pi S).indicator F ζ := by
    intro ζ
    by_cases hz : ζ ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hz, prod_eq_one fun u _ =>
        Set.indicator_of_mem (hz u (Set.mem_univ u)) _, one_mul]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨u, hu⟩ := hz
      rw [prod_eq_zero (mem_univ u) (Set.indicator_of_notMem hu _), zero_mul]
  simp only [h1]
  rw [integral_indicator (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi, key,
    integral_smul_measure, integral_map hm.aemeasurable hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal (prod_nonneg fun u _ => hL u)]
  rw [Complex.real_smul]
  push_cast
  rfl

end LehmerLim
