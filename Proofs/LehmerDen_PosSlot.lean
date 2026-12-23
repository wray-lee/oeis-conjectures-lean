import Proofs.LehmerDen_Lett

/-!
# The jump functional as a linear functional of one letter

With the other letters fixed, the jump functional is an integral of the position function of one
letter against a function of the position, and an integral of its density against a kernel.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- The positions `t` have the order `σ` and lie below `Y`. -/
def ordP {k : ℕ} (Y : ℝ) (σ : Equiv.Perm (Fin k)) (t : Fin k → ℝ) : Prop :=
  (∀ i j, i < j → t (σ j) < t (σ i)) ∧ ∀ u, t u < Y

lemma measurableSet_ordP {k : ℕ} (Y : ℝ) (σ : Equiv.Perm (Fin k)) :
    MeasurableSet {t : Fin k → ℝ | ordP Y σ t} := by
  refine MeasurableSet.inter (s₁ := {t : Fin k → ℝ | ∀ i j, i < j → t (σ j) < t (σ i)})
    (s₂ := {t : Fin k → ℝ | ∀ u, t u < Y}) ?_ ?_
  · simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i < j
    · simpa [hij] using measurableSet_lt (measurable_pi_apply (σ j)) (measurable_pi_apply (σ i))
    · simp [hij]
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun u => measurableSet_lt (measurable_pi_apply u) measurable_const

/-- The mass of the uniform position. -/
noncomputable def unifA : ℝ → ℂ := fun x => if 0 < x ∧ x < 1 then 1 else 0

lemma BP_unifA : BP unifA := (BP_const 1).ite measurableSet_Ioo

lemma integral_unifA (N : ℕ) : ∫ x, unifA x ∂(nu N) = 1 := by
  have h : ∑ i ∈ range N, unifA (lam i) = 0 := sum_eq_zero fun i _ => if_neg (lam_notMem i)
  rw [integral_nu N BP_unifA, h, add_zero]
  rw [setIntegral_congr_fun (f := unifA) (g := fun _ => (1 : ℂ)) measurableSet_Ioo
    fun x hx => if_pos hx]
  simp

variable {k : ℕ}

/-- The mass of the order `σ` when the letter `u` is placed at `s`. -/
noncomputable def VVp (ν : Measure ℝ) (pos : ℝ → ℝ) (Y : ℝ) (a : Fin k → ℝ → ℂ)
    (σ : Equiv.Perm (Fin k)) (u : Fin k) (s : ℝ) : ℂ :=
  open Classical in
  ∫ ζ, (if ordP Y σ (Function.update (pos ∘ ζ) u s) then
    unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) else 0) ∂(Measure.pi fun _ : Fin k => ν)

private lemma prod_erase_succAbove {n : ℕ} (u : Fin (n + 1)) (f : Fin (n + 1) → ℂ) :
    ∏ v ∈ univ.erase u, f v = ∏ i, f (u.succAbove i) := by
  have h : univ.erase u = univ.image u.succAbove := by
    rw [Fin.image_succAbove_univ]; ext v; simp
  rw [h, prod_image fun i _ j _ h => Fin.succAbove_right_injective h]

private lemma integrable_ordP {ν : Measure ℝ} [IsFiniteMeasure ν] {pos : ℝ → ℝ}
    (hpos : Measurable pos) (Y : ℝ) {a : Fin k → ℝ → ℂ} (ha : ∀ v, BP (a v))
    (σ : Equiv.Perm (Fin k)) (u : Fin k) (s : ℝ) : open Classical in
    Integrable (fun ζ : Fin k → ℝ => if ordP Y σ (Function.update (pos ∘ ζ) u s) then
      unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) else 0) (Measure.pi fun _ : Fin k => ν) := by
  classical
  have h1 : (fun ζ : Fin k → ℝ => if ordP Y σ (Function.update (pos ∘ ζ) u s) then
      unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) else 0) =
      {ζ : Fin k → ℝ | ordP Y σ (Function.update (pos ∘ ζ) u s)}.indicator
        fun ζ => ∏ v, Function.update a u unifA v (ζ v) := by
    funext ζ
    have h2 : ∏ v, Function.update a u unifA v (ζ v) =
        unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) := by
      rw [← mul_prod_erase univ _ (mem_univ u), Function.update_self]
      congr 1
      exact prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [Set.indicator_apply, h2]
    rfl
  rw [h1]
  refine (integrable_prod_slots ν fun v => ?_).indicator ?_
  · rcases eq_or_ne v u with rfl | hv
    · rw [Function.update_self]; exact BP_unifA
    · rw [Function.update_of_ne hv]; exact ha v
  · refine (measurableSet_ordP Y σ).preimage (measurable_pi_iff.mpr fun v => ?_)
    rcases eq_or_ne v u with rfl | hv
    · simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hv]; exact hpos.comp (measurable_pi_apply v)

/-- The mass is linear in the position function of one letter. -/
theorem VV_slot (N : ℕ) {pos : ℝ → ℝ} (hpos : Measurable pos) (Y : ℝ) {a : Fin k → ℝ → ℂ}
    (ha : ∀ v, BP (a v)) (σ : Equiv.Perm (Fin k)) (u : Fin k) :
    VV (nu N) pos Y a σ = ∫ x, a u x * VVp (nu N) pos Y a σ u (pos x) ∂(nu N) := by
  classical
  rcases k with _ | n
  · exact u.elim0
  set ν := nu N
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) u
  let ins : ℝ → (Fin n → ℝ) → Fin (n + 1) → ℝ := fun s ζ =>
    u.insertNth (α := fun _ => ℝ) s fun i => pos (ζ i)
  let K : (Fin n → ℝ) → ℂ := fun ζ => ∏ i, a (u.succAbove i) (ζ i)
  have key : ∀ (F : ℝ × (Fin n → ℝ) → ℂ), ∫ ζ, F (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) u ζ) ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ p, F p ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) := fun F =>
    hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  -- the left side
  let F1 : ℝ × (Fin n → ℝ) → ℂ := fun p => if ordP Y σ (ins (pos p.1) p.2) then a u p.1 * K p.2 else 0
  have h1 : (fun ζ => (ordSet pos Y σ).indicator (fun ζ => ∏ v, a v (ζ v)) ζ) =
      F1 ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) u := by
    funext ζ
    have e1 : ins (pos (ζ u)) (fun i => ζ (u.succAbove i)) = pos ∘ ζ := by
      funext v
      rcases Fin.eq_self_or_eq_succAbove u v with rfl | ⟨i, rfl⟩ <;> simp [ins]
    have e2 : ζ ∈ ordSet pos Y σ ↔ ordP Y σ (pos ∘ ζ) := mem_ordSet
    change _ = if ordP Y σ (ins (pos (ζ u)) fun i => ζ (u.succAbove i)) then
      a u (ζ u) * K (fun i => ζ (u.succAbove i)) else 0
    rw [e1, Set.indicator_apply]
    simp only [e2, Fin.prod_univ_succAbove _ u, K]
  have i1 : Integrable F1 (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), ← h1]
    exact (integrable_prod_slots ν ha).indicator (measurableSet_ordSet hpos Y σ)
  have hL : VV ν pos Y a σ = ∫ x, ∫ ζ, F1 (x, ζ) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
    unfold VV
    rw [h1]
    exact (key F1).trans (integral_prod _ i1)
  rw [hL]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  -- the right side
  let F2 : ℝ × (Fin n → ℝ) → ℂ := fun p => unifA p.1 *
    (if ordP Y σ (ins (pos x) p.2) then K p.2 else 0)
  have h2 : (fun ζ : Fin (n + 1) → ℝ => if ordP Y σ (Function.update (pos ∘ ζ) u (pos x)) then
      unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) else 0) =
      F2 ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) u := by
    funext ζ
    have e1 : ins (pos x) (fun i => ζ (u.succAbove i)) = Function.update (pos ∘ ζ) u (pos x) := by
      funext v
      rcases Fin.eq_self_or_eq_succAbove u v with rfl | ⟨i, rfl⟩
      · simp [ins]
      · simp [ins, Fin.succAbove_ne]
    change _ = unifA (ζ u) * if ordP Y σ (ins (pos x) fun i => ζ (u.succAbove i)) then
      K (fun i => ζ (u.succAbove i)) else 0
    rw [e1, prod_erase_succAbove, mul_ite, mul_zero]
  have hR : VVp ν pos Y a σ u (pos x) =
      ∫ ζ, (if ordP Y σ (ins (pos x) ζ) then K ζ else 0) ∂(Measure.pi fun _ : Fin n => ν) := by
    unfold VVp
    rw [h2]
    refine (key F2).trans ?_
    rw [integral_prod_mul (μ := ν) (ν := Measure.pi fun _ : Fin n => ν) unifA
      fun ζ => if ordP Y σ (ins (pos x) ζ) then K ζ else 0, integral_unifA, one_mul]
  simp only
  rw [hR, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [F1, mul_ite, mul_zero]

lemma VVp_congr {ν : Measure ℝ} [IsFiniteMeasure ν] {pos pos' : ℝ → ℝ} (Y : ℝ)
    {a a' : Fin k → ℝ → ℂ} (σ : Equiv.Perm (Fin k)) (u : Fin k)
    (ha : ∀ v ≠ u, ∀ᵐ x ∂ν, a v x = a' v x)
    (hpos : ∀ v ≠ u, ∀ᵐ x ∂ν, a v x ≠ 0 → pos x = pos' x) (s : ℝ) :
    VVp ν pos Y a σ u s = VVp ν pos' Y a' σ u s := by
  classical
  unfold VVp
  have h2 : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin k => ν), ∀ v ≠ u, a v (ζ v) = a' v (ζ v) := by
    refine ae_all_iff.mpr fun v => ?_
    by_cases hv : v = u
    · exact Eventually.of_forall fun ζ h => absurd hv h
    · exact ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => ν) (i := v)).eventually
        (ha v hv)).mono fun ζ h _ => h
  have h1 : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin k => ν), ∀ v ≠ u, a v (ζ v) ≠ 0 →
      pos (ζ v) = pos' (ζ v) := by
    refine ae_all_iff.mpr fun v => ?_
    by_cases hv : v = u
    · exact Eventually.of_forall fun ζ h => absurd hv h
    · exact ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => ν) (i := v)).eventually
        (hpos v hv)).mono fun ζ h _ => h
  refine integral_congr_ae ((h1.and h2).mono fun ζ hζ2 => ?_)
  obtain ⟨hζ, hζ'⟩ := hζ2
  have e1 : ∏ v ∈ univ.erase u, a v (ζ v) = ∏ v ∈ univ.erase u, a' v (ζ v) :=
    prod_congr rfl fun v hv => hζ' v (ne_of_mem_erase hv)
  simp only
  by_cases h0 : ∏ v ∈ univ.erase u, a v (ζ v) = 0
  · rw [← e1, h0]; simp
  · have e2 : Function.update (pos ∘ ζ) u s = Function.update (pos' ∘ ζ) u s := by
      funext v
      rcases eq_or_ne v u with rfl | hv
      · simp
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
        exact hζ v hv (prod_ne_zero_iff.mp h0 v (mem_erase.mpr ⟨hv, mem_univ v⟩))
    rw [e1, e2]

lemma VVp_bound {ν : Measure ℝ} [IsFiniteMeasure ν] (pos : ℝ → ℝ) (Y : ℝ) {a : Fin k → ℝ → ℂ}
    (ha : ∀ v, BP (a v)) (σ : Equiv.Perm (Fin k)) (u : Fin k) :
    ∃ C : ℝ, ∀ s, ‖VVp ν pos Y a σ u s‖ ≤ C := by
  classical
  choose hm B hB using ha
  refine ⟨(∏ v ∈ univ.erase u, B v) * (Measure.pi fun _ : Fin k => ν).real Set.univ, fun s => ?_⟩
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ζ => ?_)
  have h1 : ‖∏ v ∈ univ.erase u, a v (ζ v)‖ ≤ ∏ v ∈ univ.erase u, B v := by
    rw [norm_prod]; gcongr with v; exact hB v _
  have h2 : ‖unifA (ζ u)‖ ≤ 1 := by unfold unifA; split_ifs <;> simp
  split_ifs
  · rw [norm_mul]
    calc _ ≤ 1 * ∏ v ∈ univ.erase u, B v :=
          mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [norm_zero]; exact (norm_nonneg _).trans h1

lemma measurable_VVp {ν : Measure ℝ} [IsFiniteMeasure ν] {pos : ℝ → ℝ} (hpos : Measurable pos)
    (Y : ℝ) {a : Fin k → ℝ → ℂ} (ha : ∀ v, BP (a v)) (σ : Equiv.Perm (Fin k)) (u : Fin k) :
    Measurable (VVp ν pos Y a σ u) := by
  classical
  unfold VVp
  refine (StronglyMeasurable.integral_prod_right (f := fun (s : ℝ) (ζ : Fin k → ℝ) =>
    if ordP Y σ (Function.update (pos ∘ ζ) u s) then
      unifA (ζ u) * ∏ v ∈ univ.erase u, a v (ζ v) else 0)
    (Measurable.stronglyMeasurable ?_)).measurable
  refine Measurable.ite ?_ ?_ measurable_const
  · refine (measurableSet_ordP Y σ).preimage (measurable_pi_iff.mpr fun v => ?_)
    rcases eq_or_ne v u with rfl | hv
    · simp only [Function.update_self]; exact measurable_fst
    · simp only [Function.update_of_ne hv]
      exact hpos.comp ((measurable_pi_apply v).comp measurable_snd)
  · exact (BP_unifA.1.comp ((measurable_pi_apply u).comp measurable_snd)).mul
      (Finset.measurable_prod _ fun v _ => (ha v).1.comp
        ((measurable_pi_apply v).comp measurable_snd))

end LehmerLim
