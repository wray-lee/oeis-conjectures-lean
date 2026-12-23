import Proofs.LehmerDen_Jump
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Divergence identity on the chambers of the unit cube

The integral over a chamber of the divergence of the field `κ (w u) * R w` vanishes when `κ` is zero
at `0` and at `1`: the boundary terms of the two letters that meet at a wall cancel.
-/

open Finset MeasureTheory

namespace LehmerLim

lemma integral_cube_swap {k : ℕ} (p q : Fin k) (F : (Fin k → ℝ) → ℂ) :
    ∫ w in cube k, F (w ∘ Equiv.swap p q) = ∫ w in cube k, F w := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q)
  have he : ∀ (w : Fin k → ℝ), e w = w ∘ Equiv.swap p q := fun w => by
    ext i
    change (Equiv.piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q) w) i = w (Equiv.swap p q i)
    rw [show i = (Equiv.swap p q) (Equiv.swap p q i) by simp, Equiv.piCongrLeft_apply_apply]
    simp
  have hcube : e ⁻¹' cube k = cube k := by
    ext w; simp only [Set.mem_preimage, he, cube, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (Equiv.swap p q i), fun h i => h _⟩
  have h := (volume_preserving_swap p q).setIntegral_preimage_emb e.measurableEmbedding F (cube k)
  change ∫ w in e ⁻¹' cube k, F (e w) = _ at h
  rw [hcube] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [he])

private lemma integral_step_of_hasDerivAt {h h' : ℝ → ℂ} (hm : Measurable h') {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h' t‖ ≤ B)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, (if a < t then 1 else 0) * h' t = h 1 - h a := by
  have h1 : ∀ t, (if a < t then (1 : ℂ) else 0) * h' t = (Set.Ioi a).indicator h' t := by
    intro t; by_cases h : a < t <;> simp [h]
  simp only [h1]
  have hsub : Set.uIcc a 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ha.2]; exact Set.Icc_subset_Icc_left ha.1
  rw [setIntegral_indicator measurableSet_Ioi, show Set.Icc (0 : ℝ) 1 ∩ Set.Ioi a = Set.Ioc a 1 by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.1.trans h.1.le, h.2⟩, h.1⟩⟩,
    ← intervalIntegral.integral_of_le ha.2]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht)) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2]
  refine Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable (M := B) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Filter.Eventually.of_forall fun t ht => hB t ⟨ha.1.trans ht.1.le, ht.2⟩)

/-- One coordinate of the divergence, integrated against a function of the order. -/
private lemma integral_coord {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k)
    {H D : (Fin k → ℝ) → ℂ} (hD : BM D)
    (hd : ∀ w ∈ cube k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => H (Function.update w q t)) (D (Function.update w q t)) t)
    (h0 : ∀ w, H (Function.update w q 0) = 0) (h1 : ∀ w, H (Function.update w q 1) = 0) :
    ∫ w in cube k, c (ordOf w) * D w =
      ∑ v ∈ univ \ {q}, ∫ w in cube k, -((c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
        H (Function.update w q (w v))) := by
  have hstep : ∀ w ∈ cube k, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in Set.Icc (0 : ℝ) 1, (if a < t then 1 else 0) * D (Function.update w q t) =
        -H (Function.update w q a) := by
    intro w hw a ha
    obtain ⟨hDm, B, hB⟩ := hD
    rw [integral_step_of_hasDerivAt (h := fun t => H (Function.update w q t))
      (h' := fun t => D (Function.update w q t))
      (hDm.comp (measurable_update w)) (fun t ht => hB _ (update_mem_cube hw q ht)) (hd w hw) ha,
      h1 w, zero_sub]
  have hJ : ∀ v, BM fun w => c (ordAdj v q 1 w) - c (ordAdj v q (-1) w) := fun v =>
    (BM_ordAdj c v q 1).sub (BM_ordAdj c v q (-1))
  have hind : ∀ v, BM fun w : Fin k → ℝ => (if w v < w q then (1 : ℂ) else 0) := fun v =>
    ⟨Measurable.ite (measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply q))
      measurable_const measurable_const, 1, fun w _ => by beta_reduce; split_ifs <;> simp⟩
  have hbu : ∀ (w : Fin k → ℝ) t, botC c q (Function.update w q t) = botC c q w := fun w t => by
    unfold botC; congr 2; funext i; by_cases hi : i = q <;> simp [hi]
  have hJu : ∀ v, v ≠ q → ∀ (s : ℤ) (w : Fin k → ℝ) t,
      ordAdj v q s (Function.update w q t) = ordAdj v q s w := fun v hv s w t => by
    unfold ordAdj; congr 1; funext i; by_cases hi : i = q <;> simp [hi, hv]
  have hT0 := (BM_botC c q).mul hD
  have hTv := fun v => ((hJ v).mul (hind v)).mul hD
  have h2 : ∫ w in cube k, c (ordOf w) * D w =
      ∫ w in cube k, (botC c q w * D w +
        ∑ v ∈ univ \ {q}, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
          (if w v < w q then 1 else 0) * D w) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_cube k] with w hw
    rw [step_repr c q hw, ← sum_mul]; ring
  rw [h2, integral_add hT0.integrableOn (integrable_finsetSum _ fun v _ => (hTv v).integrableOn),
    integral_finsetSum _ fun v _ => (hTv v).integrableOn]
  have hz : ∫ w in cube k, botC c q w * D w = 0 := by
    rw [integral_cube_update q hT0.integrableOn]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℂ)) (measurableSet_cube k) fun w hw => ?_).trans
      (by simp)
    simp only [hbu]
    have h3 := hstep w hw 0 (by simp)
    rw [h0 w, neg_zero, integral_Icc_eq_integral_Ioc] at h3
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc]
    have h4 : ∫ t in Set.Ioc (0 : ℝ) 1, (if (0 : ℝ) < t then (1 : ℂ) else 0) *
        D (Function.update w q t) = ∫ t in Set.Ioc (0 : ℝ) 1, D (Function.update w q t) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [ht.1]
    rw [← h4, h3, mul_zero]
  rw [hz, zero_add]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ≠ q := by simpa using hv
  rw [integral_cube_update q (hTv v).integrableOn]
  refine setIntegral_congr_fun (measurableSet_cube k) fun w hw => ?_
  simp only [hJu v hv', Function.update_self, Function.update_of_ne hv']
  have h3 := hstep w hw (w v) (mem_cube.mp hw v)
  rw [← mul_neg, ← h3, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

/-- Divergence identity against a function of the order, for the vector field with the components
`κ (w u) * R w`, whose partial derivatives are `D u`. -/
theorem integral_chamber_div {j : ℕ} (c : Equiv.Perm (Fin j) → ℂ) {κ : ℝ → ℂ}
    (h0 : κ 0 = 0) (h1 : κ 1 = 0) {R : (Fin j → ℝ) → ℂ} {D : Fin j → (Fin j → ℝ) → ℂ}
    (hD : ∀ u, BM (D u))
    (hd : ∀ u, ∀ w ∈ cube j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => κ t * R (Function.update w u t)) (D u (Function.update w u t)) t) :
    ∫ w in cube j, c (ordOf w) * ∑ u, D u w = 0 := by
  have h := fun u => integral_coord c u (H := fun w => κ (w u) * R w) (hD u)
    (by simpa only [Function.update_self] using hd u)
    (fun w => by simp [h0]) (fun w => by simp [h1])
  simp only [mul_sum]
  rw [integral_finsetSum _ fun u _ => ((BM_ord c).mul (hD u)).integrableOn,
    sum_congr rfl fun u _ => h u]
  simp only [Function.update_self]
  set T : Fin j → Fin j → ℂ := fun u v => ∫ w in cube j,
    -((c (ordAdj v u 1 w) - c (ordAdj v u (-1) w)) *
      (κ (w v) * R (Function.update w u (w v)))) with hT
  have hanti : ∀ u v, v ≠ u → T u v = -T v u := by
    intro u v hv
    simp only [hT]
    rw [← integral_cube_swap v u, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_cube j] with w hw
    rw [ordAdj_swap hv hw, ordAdj_swap hv hw]
    have e2 : Function.update (w ∘ Equiv.swap v u) u (w u) = Function.update w v (w u) := by
      funext i
      by_cases hi : i = u
      · subst hi; simp [hv.symm]
      · by_cases hi' : i = v
        · subst hi'; simp [hi]
        · simp [hi, hi', Equiv.swap_apply_of_ne_of_ne hi' hi]
    simp only [Function.comp_apply, Equiv.swap_apply_left, e2, neg_neg]
    ring
  have e3 : ∑ u, ∑ v ∈ univ \ {u}, T u v = ∑ u, ∑ v, if v = u then 0 else T u v := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (· = u),
      sum_eq_zero (s := filter _ _) fun v hv => if_pos (mem_filter.mp hv).2, zero_add]
    refine sum_congr (by ext v; simp) fun v hv => ?_
    rw [if_neg (by simpa using hv)]
  change ∑ u, ∑ v ∈ univ \ {u}, T u v = 0
  rw [e3]
  refine self_eq_neg.mp ?_
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hvu : v = u
  · simp [hvu]
  · rw [if_neg hvu, if_neg (Ne.symm hvu), hanti v u (Ne.symm hvu)]

end LehmerLim
