import Proofs.LehmerDen_Side

/-!
# The mass of the orders of the positions, and its limits

`VV` is the integral of a product of position functions over the configurations with a given order.
It depends on the positions only through comparisons, so it passes to limits.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- The mass of the configurations below `Y` with the order `σ`. -/
noncomputable def VV (ν : Measure ℝ) (pos : ℝ → ℝ) {n : ℕ} (Y : ℝ) (a : Fin n → ℝ → ℂ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∫ ζ, (ordSet pos Y σ).indicator (fun ζ => ∏ u, a u (ζ u)) ζ ∂(Measure.pi fun _ : Fin n => ν)

lemma SS_eq_VV (ν : Measure ℝ) [IsFiniteMeasure ν] {pos : ℝ → ℝ} (hpos : Measurable pos) {n : ℕ}
    (Y : ℝ) (F : DFun) {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ) :
    SS ν pos Y F a χ = ∑ σ : Equiv.Perm (Fin n), F n (χ ∘ σ) * VV ν pos Y a σ := by
  unfold SS VV
  rw [show ssI pos Y F a χ = _ from funext (ssI_eq_sum Y F a χ), integral_finsetSum]
  · exact sum_congr rfl fun σ _ => integral_const_mul _ _
  · exact fun σ _ => Integrable.const_mul
      ((integrable_prod_slots ν ha).indicator (measurableSet_ordSet hpos Y σ)) _

lemma mem_ordSet {pos : ℝ → ℝ} {n : ℕ} {Y : ℝ} {σ : Equiv.Perm (Fin n)} {ζ : Fin n → ℝ} :
    ζ ∈ ordSet pos Y σ ↔
      (∀ i j, i < j → pos (ζ (σ j)) < pos (ζ (σ i))) ∧ ∀ u, pos (ζ u) < Y := by
  refine and_congr_left fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨h1, rfl⟩ i j hij
    exact dsort_strictAnti h1 hij
  · have h' : StrictAnti ((pos ∘ ζ) ∘ σ) := fun i j hij => h i j hij
    refine ⟨fun i j hij => ?_, dsort_unique h'⟩
    have := h'.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
    simpa using this

lemma ae_pi_all {ν : Measure ℝ} [IsFiniteMeasure ν] {n : ℕ} {p : ℝ → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ ζ ∂(Measure.pi fun _ : Fin n => ν), ∀ u, p (ζ u) :=
  ae_all_iff.mpr fun u => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν) (i := u)).eventually h

/-- The masses converge when the comparisons are eventually those of the limit. -/
theorem tendsto_VV (ν : Measure ℝ) [IsFiniteMeasure ν] {n : ℕ} {pos : ℕ → ℝ → ℝ} {pos' : ℝ → ℝ}
    (hpos : ∀ m, Measurable (pos m)) {Y Y' : ℝ} {a : ℕ → Fin n → ℝ → ℂ} {a' : Fin n → ℝ → ℂ}
    (ha : ∀ m u, Measurable (a m u)) {G : Set ℝ} (hG : ∀ᵐ x ∂ν, x ∈ G)
    (hlt : ∀ x ∈ G, ∀ x' ∈ G, ∀ᶠ m in atTop, (pos m x < pos m x' ↔ pos' x < pos' x'))
    (hY : ∀ x ∈ G, ∀ᶠ m in atTop, (pos m x < Y ↔ pos' x < Y'))
    (hlim : ∀ u, ∀ x ∈ G, Tendsto (fun m => a m u x) atTop (𝓝 (a' u x)))
    {B : Fin n → ℝ} (hB : ∀ᶠ m in atTop, ∀ u x, ‖a m u x‖ ≤ B u) (σ : Equiv.Perm (Fin n)) :
    Tendsto (fun m => VV ν (pos m) Y (a m) σ) atTop (𝓝 (VV ν pos' Y' a' σ)) := by
  unfold VV
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∏ u : Fin n, B u) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun m => (Measurable.indicator (Finset.measurable_prod _ fun u _ =>
      (ha m u).comp (measurable_pi_apply u)) (measurableSet_ordSet (hpos m) Y σ)).aestronglyMeasurable
  · filter_upwards [hB] with m hm
    refine Eventually.of_forall fun ζ => ?_
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_prod]
    gcongr with u
    exact hm u _
  · filter_upwards [ae_pi_all (n := n) hG] with ζ hζ
    have h1 : ∀ᶠ m in atTop, (ζ ∈ ordSet (pos m) Y σ ↔ ζ ∈ ordSet pos' Y' σ) := by
      have e1 : ∀ᶠ m in atTop, ∀ i j : Fin n,
          (pos m (ζ (σ j)) < pos m (ζ (σ i)) ↔ pos' (ζ (σ j)) < pos' (ζ (σ i))) :=
        eventually_all.mpr fun i => eventually_all.mpr fun j => hlt _ (hζ _) _ (hζ _)
      have e2 : ∀ᶠ m in atTop, ∀ u : Fin n, (pos m (ζ u) < Y ↔ pos' (ζ u) < Y') :=
        eventually_all.mpr fun u => hY _ (hζ u)
      filter_upwards [e1, e2] with m h1 h2
      simp only [mem_ordSet, h1, h2]
    have h2 : Tendsto (fun m => ∏ u, a m u (ζ u)) atTop (𝓝 (∏ u, a' u (ζ u))) :=
      tendsto_finsetProd _ fun u _ => hlim u _ (hζ u)
    by_cases hm : ζ ∈ ordSet pos' Y' σ
    · rw [Set.indicator_of_mem hm]
      refine h2.congr' ?_
      filter_upwards [h1] with m h
      rw [Set.indicator_of_mem (h.mpr hm)]
    · rw [Set.indicator_of_notMem hm]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with m h
      rw [Set.indicator_of_notMem fun h' => hm (h.mp h')]

/-- The points that carry the measure `nu N`. -/
def Gz (N : ℕ) : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∨ ∃ i < N, x = lam i}

lemma ae_nu (N : ℕ) : ∀ᵐ x ∂(nu N), x ∈ Gz N := by
  unfold nu
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using Or.inl hx
  · have key : ∀ s : Finset ℕ, (∀ i ∈ s, i < N) →
        ∀ᵐ x ∂(∑ i ∈ s, Measure.dirac (lam i)), x ∈ Gz N := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi IH =>
        intro h
        rw [sum_insert hi, ae_add_measure_iff, ae_dirac_eq]
        exact ⟨Or.inr ⟨i, h i (mem_insert_self _ _), rfl⟩,
          IH fun j hj => h j (mem_insert_of_mem hj)⟩
    exact key _ fun i hi => mem_range.mp hi

lemma posz_update {z : ℕ → ℝ} {N b : ℕ} (t : ℝ) {x : ℝ} (hx : x ∈ Gz N) (hb : x ≠ lam b) :
    posz (Function.update z b t) x = posz z x := by
  rcases hx with hx | ⟨i, _, rfl⟩
  · rw [posz_of_mem _ hx, posz_of_mem _ hx]
  · rw [posz_lam, posz_lam, Function.update_of_ne fun h => hb (by rw [h])]

lemma aL_lam (z : ℕ → ℝ) {i : ℕ} : ∀ J : List ℕ, i ∉ J → aL z J (lam i) = 0
  | [], _ => if_neg (lam_notMem i)
  | j :: J, h => by
    have h1 : i ≠ j := fun he => h (he ▸ List.mem_cons_self)
    have h2 := aL_lam z J fun he => h (List.mem_cons_of_mem _ he)
    simp only [aL, h2, ite_self, mul_zero, zero_sub, neg_eq_zero, ite_eq_right_iff, and_imp]
    exact fun _ h3 => absurd (lam_injective h3) h1

lemma aR_update {z : ℕ → ℝ} {N b : ℕ} (t : ℝ) {x : ℝ} (hx : x ∈ Gz N) : ∀ J : List ℕ, b ∉ J →
    aR (Function.update z b t) J x = aR z J x
  | [], _ => rfl
  | j :: J, h => by
    rcases eq_or_ne x (lam b) with rfl | hxb
    · rw [aR_lam _ _ h, aR_lam _ _ h]
    · have h1 : j ≠ b := fun he => h (he ▸ List.mem_cons_self)
      simp only [aR, aR_update t hx J fun he => h (List.mem_cons_of_mem _ he),
        posz_update t hx hxb, Function.update_of_ne h1]

lemma aL_update {z : ℕ → ℝ} {N b : ℕ} (t : ℝ) {x : ℝ} (hx : x ∈ Gz N) : ∀ J : List ℕ, b ∉ J →
    aL (Function.update z b t) J x = aL z J x
  | [], _ => rfl
  | j :: J, h => by
    rcases eq_or_ne x (lam b) with rfl | hxb
    · rw [aL_lam _ _ h, aL_lam _ _ h]
    · have h1 : j ≠ b := fun he => h (he ▸ List.mem_cons_self)
      simp only [aL, aL_update t hx J fun he => h (List.mem_cons_of_mem _ he),
        posz_update t hx hxb, Function.update_of_ne h1]

lemma aM_update {z : ℕ → ℝ} {N b : ℕ} (t : ℝ) {x : ℝ} (hx : x ∈ Gz N) {J J' : List ℕ}
    (h : b ∉ J) (h' : b ∉ J') : aM (Function.update z b t) J J' x = aM z J J' x := by
  unfold aM
  split_ifs
  · exact aR_update t hx J' h'
  · exact aL_update t hx J h
  · rfl

private lemma bound_step {w X : ℂ} {D P : ℝ} {p : Prop} [Decidable p] (hD : ‖w‖ + 1 ≤ D)
    (hP : 1 ≤ P) (hX : ‖X‖ ≤ P) : ‖w * X - (if p then 1 else 0)‖ ≤ D * P := by
  have h1 : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have h2 : ‖w‖ * ‖X‖ ≤ ‖w‖ * P := mul_le_mul_of_nonneg_left hX (norm_nonneg _)
  have h3 : (‖w‖ + 1) * P ≤ D * P := mul_le_mul_of_nonneg_right hD (by linarith)
  have h4 := norm_sub_le (w * X) (if p then (1 : ℂ) else 0)
  rw [norm_mul] at h4
  nlinarith

lemma one_le_prod_map {C : ℕ → ℝ} (hC : ∀ i, 1 ≤ C i) : ∀ J : List ℕ, 1 ≤ (J.map C).prod
  | [] => le_rfl
  | i :: J => by
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hC i) (one_le_prod_map hC J)

lemma aR_bound {z C : ℕ → ℝ} (hC : ∀ i, 1 ≤ C i) : ∀ (J : List ℕ),
    (∀ i ∈ J, ‖(z i : ℂ)⁻¹‖ + 1 ≤ C i) → ∀ x : ℝ, ‖aR z J x‖ ≤ (J.map C).prod
  | [], _, x => by simp only [aR]; split_ifs <;> simp
  | i :: J, hz, x => by
    have h1 := one_le_prod_map hC J
    rw [List.map_cons, List.prod_cons]
    refine bound_step (hz i List.mem_cons_self) h1 ?_
    split_ifs
    · exact aR_bound hC J (fun j hj => hz j (List.mem_cons_of_mem _ hj)) x
    · rw [norm_zero]; linarith

lemma aL_bound {z C : ℕ → ℝ} (hC : ∀ i, 1 ≤ C i) : ∀ (J : List ℕ),
    (∀ i ∈ J, ‖(z i : ℂ)⁻¹‖ + 1 ≤ C i) → ∀ x : ℝ, ‖aL z J x‖ ≤ (J.map C).prod
  | [], _, x => by simp only [aL]; split_ifs <;> simp
  | i :: J, hz, x => by
    have h1 := one_le_prod_map hC J
    rw [List.map_cons, List.prod_cons]
    refine bound_step (by rw [norm_neg]; exact hz i List.mem_cons_self) h1 ?_
    split_ifs
    · rw [norm_zero]; linarith
    · exact aL_bound hC J (fun j hj => hz j (List.mem_cons_of_mem _ hj)) x

lemma aM_bound {z C : ℕ → ℝ} (hC : ∀ i, 1 ≤ C i) {J J' : List ℕ}
    (hz : ∀ i ∈ J, ‖(z i : ℂ)⁻¹‖ + 1 ≤ C i) (hz' : ∀ i ∈ J', ‖(z i : ℂ)⁻¹‖ + 1 ≤ C i) (x : ℝ) :
    ‖aM z J J' x‖ ≤ (J.map C).prod + (J'.map C).prod := by
  have h1 := one_le_prod_map hC J
  have h2 := one_le_prod_map hC J'
  unfold aM
  split_ifs
  · exact (aR_bound hC J' hz' x).trans (by linarith)
  · exact (aL_bound hC J hz x).trans (by linarith)
  · rw [norm_zero]; linarith

/-- Linearity of the mass in one position function. -/
lemma VV_lin (ν : Measure ℝ) [IsFiniteMeasure ν] {pos : ℝ → ℝ} (hpos : Measurable pos) {n : ℕ}
    (Y : ℝ) {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u)) (v : Fin n) {f g : ℝ → ℂ} (hf : BP f)
    (hg : BP g) (s : ℂ) (σ : Equiv.Perm (Fin n)) :
    VV ν pos Y (Function.update a v fun x => f x + s * g x) σ =
      VV ν pos Y (Function.update a v f) σ + s * VV ν pos Y (Function.update a v g) σ := by
  have hu : ∀ {φ : ℝ → ℂ}, BP φ → ∀ u, BP (Function.update a v φ u) := by
    intro φ hφ u
    rcases eq_or_ne u v with rfl | h
    · simpa using hφ
    · simpa [h] using ha u
  have hi := fun {φ : ℝ → ℂ} (hφ : BP φ) =>
    (integrable_prod_slots ν (hu hφ)).indicator (measurableSet_ordSet hpos Y σ)
  unfold VV
  rw [← integral_const_mul, ← integral_add (hi hf) ((hi hg).const_mul s)]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  have key : ∀ φ : ℝ → ℂ, ∏ u, Function.update a v φ u (ζ u) =
      φ (ζ v) * ∏ u ∈ univ.erase v, a u (ζ u) := by
    intro φ
    rw [← mul_prod_erase univ _ (mem_univ v), Function.update_self]
    congr 1
    exact prod_congr rfl fun u h => by rw [Function.update_of_ne (ne_of_mem_erase h)]
  by_cases hm : ζ ∈ ordSet pos Y σ
  · simp only [Set.indicator_of_mem hm, key]; ring
  · simp only [Set.indicator_of_notMem hm]; ring

lemma VV_zero_slot (ν : Measure ℝ) {pos : ℝ → ℝ} {n : ℕ} (Y : ℝ) {a : Fin n → ℝ → ℂ} (v : Fin n)
    (h : ∀ x, a v x = 0) (σ : Equiv.Perm (Fin n)) : VV ν pos Y a σ = 0 := by
  have : ∀ ζ : Fin n → ℝ, ∏ u, a u (ζ u) = 0 := fun ζ => prod_eq_zero (mem_univ v) (h _)
  unfold VV
  simp [this]

/-- The positions in the limit: the atom `b` lies immediately below the level `y`. -/
noncomputable def posJ (z : ℕ → ℝ) (y : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  if x = lam b then y else if posz z x < y then posz z x else posz z x + 1

lemma measurable_posJ (z : ℕ → ℝ) (y : ℝ) (b : ℕ) : Measurable (posJ z y b) :=
  Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_lt (measurable_posz z) measurable_const) (measurable_posz z)
      ((measurable_posz z).add_const 1))

section Jump

variable {z : ℕ → ℝ} {N b : ℕ} {y : ℝ} {t : ℕ → ℝ}

lemma eventually_lt_iff (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y) (s : ℝ) :
    ∀ᶠ m in atTop, (s < t m ↔ s < y) := by
  by_cases h : s < y
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with m hm using ⟨fun _ => h, fun _ => hm⟩
  · exact Eventually.of_forall fun m => ⟨fun h' => absurd (h'.trans (hty m)) h, fun h' => absurd h' h⟩

lemma eventually_gt_iff (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y) (s : ℝ) :
    ∀ᶠ m in atTop, (t m < s ↔ y ≤ s) := by
  by_cases h : s < y
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with m hm
    exact ⟨fun h' => absurd h' (lt_asymm hm), fun h' => absurd h (not_lt.mpr h')⟩
  · exact Eventually.of_forall fun m => ⟨fun _ => not_lt.mp h, fun h' => (hty m).trans_le h'⟩

/-- The comparisons of positions in the limit. -/
lemma jump_lt (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y) {x x' : ℝ} (hx : x ∈ Gz N)
    (hx' : x' ∈ Gz N) : ∀ᶠ m in atTop,
      (posz (Function.update z b (t m)) x < posz (Function.update z b (t m)) x' ↔
        posJ z y b x < posJ z y b x') := by
  by_cases h : x = lam b <;> by_cases h' : x' = lam b
  · subst h; subst h'
    exact Eventually.of_forall fun m => by simp
  · subst h
    filter_upwards [eventually_gt_iff ht hty (posz z x')] with m hm
    rw [posz_lam, Function.update_self, posz_update _ hx' h', hm, posJ, posJ, if_pos rfl, if_neg h']
    split_ifs with h1
    · exact ⟨fun h2 => absurd h1 (not_lt.mpr h2), fun h2 => absurd h1 (lt_asymm h2)⟩
    · exact ⟨fun h2 => by linarith, fun _ => not_lt.mp h1⟩
  · subst h'
    filter_upwards [eventually_lt_iff ht hty (posz z x)] with m hm
    rw [posz_lam, Function.update_self, posz_update _ hx h, hm, posJ, posJ, if_pos rfl, if_neg h]
    split_ifs with h1
    · exact ⟨fun _ => h1, fun _ => h1⟩
    · exact ⟨fun h2 => absurd h2 h1, fun h2 => by linarith⟩
  · refine Eventually.of_forall fun m => ?_
    rw [posz_update _ hx h, posz_update _ hx' h', posJ, posJ, if_neg h, if_neg h']
    split_ifs with h1 h2 h2
    · rfl
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact (add_lt_add_iff_right 1).symm

lemma jump_cut (hy1 : y < 1) (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y) {x : ℝ}
    (hx : x ∈ Gz N) : ∀ᶠ m in atTop,
      (posz (Function.update z b (t m)) x < 1 ↔ posJ z y b x < 2) := by
  refine Eventually.of_forall fun m => ?_
  by_cases h : x = lam b
  · subst h
    rw [posz_lam, Function.update_self, posJ, if_pos rfl]
    exact ⟨fun _ => by linarith, fun _ => (hty m).trans hy1⟩
  · rw [posz_update _ hx h, posJ, if_neg h]
    split_ifs with h1
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- The position function of a letter with the moving element `b`. -/
lemma tendsto_aM_b (hy : 0 < y) (hzb : z b = y) (ht : Tendsto t atTop (𝓝 y)) (hty : ∀ m, t m < y)
    {x : ℝ} (hx : x ∈ Gz N) {J J' : List ℕ} (h' : b ∉ J') :
    Tendsto (fun m => aM (Function.update z b (t m)) J (b :: J') x) atTop
      (𝓝 (aM z J (b :: J') x)) := by
  by_cases hJ : J = []
  swap
  · simp [aM, hJ]
  subst hJ
  simp only [aM, if_true, aR, Function.update_self, hzb]
  refine Tendsto.sub (Tendsto.mul ?_ ?_) tendsto_const_nhds
  · exact ((Complex.continuous_ofReal.tendsto y).comp ht).inv₀ (by exact_mod_cast hy.ne')
  · refine tendsto_const_nhds.congr' ?_
    by_cases hxb : x = lam b
    · subst hxb
      exact Eventually.of_forall fun m => by
        simp only [posz_lam, Function.update_self, hzb, lt_irrefl, if_false]
    · filter_upwards [eventually_lt_iff ht hty (posz z x)] with m hm
      rw [posz_update _ hx hxb, aR_update _ hx J' h']
      simp only [hm]

end Jump

end LehmerLim
