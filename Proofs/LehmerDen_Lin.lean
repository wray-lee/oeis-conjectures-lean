import Proofs.LehmerDen_PosSlot

/-!
# Linearity of the jump functional in the position and in the density of one letter
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

/-- Measurable functions that are bounded on `[0, 1]`. -/
def BD (χ : ℝ → ℂ) : Prop := Measurable χ ∧ ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖χ x‖ ≤ B

lemma BD.of_continuous {χ : ℝ → ℂ} (h : Continuous χ) : BD χ :=
  ⟨h.measurable, isCompact_Icc.exists_bound_of_continuousOn h.continuousOn⟩

lemma BD.of_BP {χ : ℝ → ℂ} (h : BP χ) : BD χ := ⟨h.1, h.2.imp fun _ hB x _ => hB x⟩

lemma BD.integrableOn {χ : ℝ → ℂ} (h : BD χ) : IntegrableOn χ (Set.Icc 0 1) := by
  obtain ⟨hm, B, hB⟩ := h
  exact Measure.integrableOn_of_bounded (M := B) (by simp) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hB))

lemma BD.mul {χ χ' : ℝ → ℂ} (h : BD χ) (h' : BD χ') : BD fun x => χ x * χ' x := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨hm', B', hB'⟩ := h'
  refine ⟨hm.mul hm', B * B', fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB x hx) (hB' x hx) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))

lemma BD.sum {ι : Type*} (s : Finset ι) (b : ι → ℂ) {H : ι → ℝ → ℂ} (h : ∀ i ∈ s, BD (H i)) :
    BD fun x => ∑ i ∈ s, b i * H i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BD.of_continuous continuous_const
  | insert i s hi IH =>
    obtain ⟨h1, B1, hB1⟩ := h i (mem_insert_self _ _)
    obtain ⟨h2, B2, hB2⟩ := IH fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    refine ⟨(h1.const_mul _).add h2, ‖b i‖ * B1 + B2, fun x hx => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB2 x hx))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB1 x hx) (norm_nonneg _)

variable {k : ℕ}

lemma BM.comp_eval {χ : ℝ → ℂ} (h : BD χ) (i : Fin k) : BM fun w : Fin k → ℝ => χ (w i) := by
  obtain ⟨hm, B, hB⟩ := h
  exact ⟨hm.comp (measurable_pi_apply i), B, fun w hw => hB _ (mem_cube.mp hw i)⟩

lemma BM.finprod {ι : Type*} (s : Finset ι) {F : ι → (Fin k → ℝ) → ℂ} (h : ∀ i ∈ s, BM (F i)) :
    BM fun w => ∏ i ∈ s, F i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BM.of_continuous continuous_const
  | insert i s hi IH =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (IH fun j hj => h j (mem_insert_of_mem hj))

/-- An integral over the cube is linear in the density of one coordinate. -/
lemma cube_density (r : Fin k) {K : (Fin k → ℝ) → ℂ} (hK : BM K) : ∃ H : ℝ → ℂ, BD H ∧
    ∀ χ : ℝ → ℂ, BD χ → ∫ w in cube k, K w * χ (w r) = ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t := by
  refine ⟨fun t => ∫ w in cube k, K (Function.update w r t), ⟨?_, ?_⟩, fun χ hχ => ?_⟩
  · refine (StronglyMeasurable.integral_prod_right (ν := volume.restrict (cube k))
      (f := fun (t : ℝ) (w : Fin k → ℝ) => K (Function.update w r t))
      (Measurable.stronglyMeasurable (hK.1.comp (measurable_pi_iff.mpr fun v => ?_)))).measurable
    rcases eq_or_ne v r with rfl | hv
    · simp only [Function.update_self]; exact measurable_fst
    · simp only [Function.update_of_ne hv]; exact (measurable_pi_apply v).comp measurable_snd
  · obtain ⟨_, B, hB⟩ := hK
    refine ⟨B * (volume : Measure (Fin k → ℝ)).real (cube k), fun t ht => ?_⟩
    exact norm_setIntegral_le_of_norm_le_const (isCompact_cube k).measure_lt_top
      fun w hw => hB _ (update_mem_cube hw r ht)
  · have hF : BM fun w : Fin k → ℝ => K w * χ (w r) := hK.mul (BM.comp_eval hχ r)
    rw [integral_cube_update r hF.integrableOn]
    simp only [Function.update_self]
    have hsw : Integrable (Function.uncurry fun (w : Fin k → ℝ) (t : ℝ) =>
        K (Function.update w r t) * χ t) ((volume.restrict (cube k)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      have hf1 : IsFiniteMeasure (volume.restrict (cube k)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_cube k).measure_lt_top⟩
      obtain ⟨hKm, B, hB⟩ := hK
      obtain ⟨hχm, B', hB'⟩ := hχ
      refine Integrable.of_bound (C := B * B') (Measurable.aestronglyMeasurable
        ((hKm.comp (measurable_pi_iff.mpr fun v => ?_)).mul (hχm.comp measurable_snd))) ?_
      · rcases eq_or_ne v r with rfl | hv
        · simp only [Function.update_self]; exact measurable_snd
        · simp only [Function.update_of_ne hv]; exact (measurable_pi_apply v).comp measurable_fst
      · rw [Measure.prod_restrict, ae_restrict_iff' ((measurableSet_cube k).prod measurableSet_Icc)]
        refine Eventually.of_forall fun p hp => ?_
        simp only [Function.uncurry]
        rw [norm_mul]
        have h1 := hB _ (update_mem_cube hp.1 r hp.2)
        exact mul_le_mul h1 (hB' _ hp.2) (norm_nonneg _) ((norm_nonneg _).trans h1)
    rw [integral_integral_swap hsw]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [integral_mul_const, mul_comm]

lemma Mg_kernel_prod {p q r : Fin k} (hr : r ∉ ({p, q} : Finset (Fin k))) (f : Fin k → ℂ) :
    ∏ i ∈ univ \ {p, q}, f i = (∏ i ∈ (univ \ {p, q}).erase r, f i) * f r := by
  rw [mul_comm, mul_prod_erase _ _ (by simpa using hr)]

/-- `NO` is linear in the density of one letter. -/
theorem NO_density (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) {θ : ℝ → ℂ}
    (hθ : BD θ) (o : Fin k → Option Lett) (ho : ∀ u, BD (chiO (o u))) (v : Fin k) (f : ℝ → ℂ) :
    ∃ H : ℝ → ℂ, BD H ∧ ∀ χ : ℝ → ℂ, BD χ →
      NO c z N y a b θ (Function.update o v (some (f, χ))) =
        ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t := by
  have key : ∀ (q p : Fin k) (σ : Equiv.Perm (Fin k)), p ∈ univ \ {q} → ∃ H : ℝ → ℂ, BD H ∧
      ∀ χ : ℝ → ℂ, BD χ → Mg c (σ.symm p) (σ.symm q)
        (fun x => chiO (Function.update o v (some (f, χ)) p) x *
          chiO (Function.update o v (some (f, χ)) q) x * θ x)
        (fun i => chiO (Function.update o v (some (f, χ)) (σ i))) =
        ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t := by
    intro q p σ hp
    have hpq : p ≠ q := by simpa using hp
    have hD : BM fun w : Fin k → ℝ => c (ordAdj (σ.symm p) (σ.symm q) (-1) w) -
        c (ordAdj (σ.symm p) (σ.symm q) 1 w) := (BM_ordAdj c _ _ _).sub (BM_ordAdj c _ _ _)
    have hO : ∀ (u i : Fin k), BM fun w : Fin k → ℝ => chiO (o u) (w i) := fun u i =>
      BM.comp_eval (ho u) i
    have hP : ∀ s : Finset (Fin k), BM fun w : Fin k → ℝ => ∏ i ∈ s, chiO (o (σ i)) (w i) :=
      fun s => BM.finprod s fun i _ => hO _ i
    have hrest : ∀ (χ : ℝ → ℂ) (i : Fin k), σ i ≠ v →
        chiO (Function.update o v (some (f, χ)) (σ i)) = chiO (o (σ i)) := fun χ i hi => by
      rw [Function.update_of_ne hi]
    rcases eq_or_ne v p with rfl | hvp
    · obtain ⟨H, hH, hH'⟩ := cube_density (σ.symm v) ((hD.mul ((hO q (σ.symm v)).mul
        (BM.comp_eval hθ (σ.symm v)))).mul (hP (univ \ {σ.symm v, σ.symm q})))
      refine ⟨H, hH, fun χ hχ => ?_⟩
      rw [← hH' χ hχ]
      unfold Mg
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      rw [Function.update_self, Function.update_of_ne hpq.symm]
      have : ∏ i ∈ univ \ {σ.symm v, σ.symm q}, chiO (Function.update o v (some (f, χ)) (σ i)) (w i) =
          ∏ i ∈ univ \ {σ.symm v, σ.symm q}, chiO (o (σ i)) (w i) := prod_congr rfl fun i hi => by
        rw [hrest χ i fun h => by simp [← h] at hi]
      rw [this]
      simp only [chiO]
      ring
    rcases eq_or_ne v q with rfl | hvq
    · obtain ⟨H, hH, hH'⟩ := cube_density (σ.symm p) ((hD.mul ((hO p (σ.symm p)).mul
        (BM.comp_eval hθ (σ.symm p)))).mul (hP (univ \ {σ.symm p, σ.symm v})))
      refine ⟨H, hH, fun χ hχ => ?_⟩
      rw [← hH' χ hχ]
      unfold Mg
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      rw [Function.update_self, Function.update_of_ne hpq]
      have : ∏ i ∈ univ \ {σ.symm p, σ.symm v}, chiO (Function.update o v (some (f, χ)) (σ i)) (w i) =
          ∏ i ∈ univ \ {σ.symm p, σ.symm v}, chiO (o (σ i)) (w i) := prod_congr rfl fun i hi => by
        rw [hrest χ i fun h => by simp [← h] at hi]
      rw [this]
      simp only [chiO]
      ring
    · obtain ⟨H, hH, hH'⟩ := cube_density (σ.symm v) ((hD.mul (((hO p (σ.symm p)).mul
        (hO q (σ.symm p))).mul (BM.comp_eval hθ (σ.symm p)))).mul
          (hP ((univ \ {σ.symm p, σ.symm q}).erase (σ.symm v))))
      refine ⟨H, hH, fun χ hχ => ?_⟩
      rw [← hH' χ hχ]
      unfold Mg
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      rw [Function.update_of_ne hvp.symm, Function.update_of_ne hvq.symm,
        Mg_kernel_prod (r := σ.symm v) (by simp [hvp, hvq])]
      have : ∏ i ∈ (univ \ {σ.symm p, σ.symm q}).erase (σ.symm v),
          chiO (Function.update o v (some (f, χ)) (σ i)) (w i) =
          ∏ i ∈ (univ \ {σ.symm p, σ.symm q}).erase (σ.symm v), chiO (o (σ i)) (w i) :=
        prod_congr rfl fun i hi => by
          rw [hrest χ i fun h => ne_of_mem_erase hi (by rw [← h, Equiv.symm_apply_apply])]
      rw [this, Equiv.apply_symm_apply, Function.update_self]
      simp only [chiO]
      ring
  choose! H hH hH' using key
  let W : Fin k → Fin k → Equiv.Perm (Fin k) → ℂ := fun q p σ =>
    VV (nu N) (posJ z y b) 2 (slotA z y a b (Function.update o v (some (f, fun _ => 0))) p q) σ
  have hS : ∀ χ p q, slotA z y a b (Function.update o v (some (f, χ))) p q =
      slotA z y a b (Function.update o v (some (f, fun _ => 0))) p q := by
    intro χ p q
    have h1 : ∀ u, stdA (Function.update o v (some (f, χ)) u) =
        stdA (Function.update o v (some (f, fun _ => 0)) u) := fun u => by
      rcases eq_or_ne u v with rfl | hu
      · rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne hu, Function.update_of_ne hu]
    have h2 : ∀ u, topA z y a (Function.update o v (some (f, χ)) u) =
        topA z y a (Function.update o v (some (f, fun _ => 0)) u) := fun u => by
      rcases eq_or_ne u v with rfl | hu
      · rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne hu, Function.update_of_ne hu]
    have h3 : ∀ u, botA z y b (Function.update o v (some (f, χ)) u) =
        botA z y b (Function.update o v (some (f, fun _ => 0)) u) := fun u => by
      rcases eq_or_ne u v with rfl | hu
      · rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne hu, Function.update_of_ne hu]
    unfold slotA
    simp only [h1, h2, h3]
  let T : Finset ((_ : Fin k) × (_ : Fin k) × Equiv.Perm (Fin k)) :=
    univ.sigma fun q => (univ \ {q}).sigma fun _ => univ
  refine ⟨fun t => ∑ i ∈ T, W i.1 i.2.1 i.2.2 * H i.1 i.2.1 i.2.2 t,
    BD.sum T _ fun i hi => hH _ _ _ (by simpa [T] using hi), fun χ hχ => ?_⟩
  simp only [mul_sum]
  rw [integral_finsetSum]
  · simp only [T, sum_sigma]
    unfold NO
    refine sum_congr rfl fun q _ => sum_congr rfl fun p hp => sum_congr rfl fun σ _ => ?_
    rw [hH' q p σ hp χ hχ, hS, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [W]; ring)
  · intro i hi
    have h1 := (hχ.mul (hH i.1 i.2.1 i.2.2 (by simpa [T] using hi))).integrableOn.const_mul
      (W i.1 i.2.1 i.2.2)
    exact h1.congr (Eventually.of_forall fun t => by simp only; ring)

/-- `NO` is linear in the density at the level. -/
theorem NO_theta (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ)
    (o : Fin k → Option Lett) (ho : ∀ u, BD (chiO (o u))) :
    ∃ H : ℝ → ℂ, BD H ∧ ∀ θ : ℝ → ℂ, BD θ → NO c z N y a b θ o =
      ∫ t in Set.Icc (0 : ℝ) 1, θ t * H t := by
  have key : ∀ (q p : Fin k) (σ : Equiv.Perm (Fin k)), ∃ H : ℝ → ℂ, BD H ∧
      ∀ θ : ℝ → ℂ, BD θ → Mg c (σ.symm p) (σ.symm q)
        (fun x => chiO (o p) x * chiO (o q) x * θ x) (fun i => chiO (o (σ i))) =
        ∫ t in Set.Icc (0 : ℝ) 1, θ t * H t := by
    intro q p σ
    have hD : BM fun w : Fin k → ℝ => c (ordAdj (σ.symm p) (σ.symm q) (-1) w) -
        c (ordAdj (σ.symm p) (σ.symm q) 1 w) := (BM_ordAdj c _ _ _).sub (BM_ordAdj c _ _ _)
    obtain ⟨H, hH, hH'⟩ := cube_density (σ.symm p) ((hD.mul ((BM.comp_eval (ho p) (σ.symm p)).mul
      (BM.comp_eval (ho q) (σ.symm p)))).mul (BM.finprod (univ \ {σ.symm p, σ.symm q})
        fun i _ => BM.comp_eval (ho (σ i)) i))
    refine ⟨H, hH, fun θ hθ => ?_⟩
    rw [← hH' θ hθ]
    unfold Mg
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  choose H hH hH' using key
  let W : Fin k → Fin k → Equiv.Perm (Fin k) → ℂ := fun q p σ =>
    VV (nu N) (posJ z y b) 2 (slotA z y a b o p q) σ
  let T : Finset ((_ : Fin k) × (_ : Fin k) × Equiv.Perm (Fin k)) :=
    univ.sigma fun q => (univ \ {q}).sigma fun _ => univ
  refine ⟨fun t => ∑ i ∈ T, W i.1 i.2.1 i.2.2 * H i.1 i.2.1 i.2.2 t,
    BD.sum T _ fun i _ => hH _ _ _, fun θ hθ => ?_⟩
  simp only [mul_sum]
  rw [integral_finsetSum]
  · simp only [T, sum_sigma]
    unfold NO
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun σ _ => ?_
    rw [hH' q p σ θ hθ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [W]; ring)
  · intro i _
    have h1 := (hθ.mul (hH i.1 i.2.1 i.2.2)).integrableOn.const_mul (W i.1 i.2.1 i.2.2)
    exact h1.congr (Eventually.of_forall fun t => by simp only; ring)

/-- The position after the jump, as a function of the position. -/
noncomputable def jJ (y s : ℝ) : ℝ := if s < y then s else s + 1

/-- The factor of the letter `v` for the pair `p`, `q`. -/
noncomputable def wtS (y : ℝ) (p q v : Fin k) (s : ℝ) : ℂ :=
  if v = q then (y : ℂ)⁻¹ * (if s < y then 1 else 0)
  else if v = p then -(y : ℂ)⁻¹ * (if s < y then 0 else 1) else 1

lemma posz_update' {z : ℕ → ℝ} {N l : ℕ} (t : ℝ) {x : ℝ} (hx : x ∈ Gz N) (h : x ≠ lam l) :
    posz (Function.update z l t) x = posz z x := posz_update t hx h

lemma BP_topA (z : ℕ → ℝ) (y : ℝ) (a : ℕ) {o : Option Lett} (h : BP (stdA o)) :
    BP (topA z y a o) := by
  cases o with
  | none => exact BP.sub (BP_aM z [] [a]) ((BP_const _).mul (BP_aM z [] []))
  | some g =>
    refine (BP_const _).mul ?_
    have h1 : BP fun x => if ¬ posz z x < y then g.1 x else 0 :=
      h.ite (measurableSet_lt (measurable_posz z) measurable_const).compl
    simpa only [ite_not] using h1

lemma BP_botA (z : ℕ → ℝ) (y : ℝ) (b : ℕ) {o : Option Lett} (h : BP (stdA o)) :
    BP (botA z y b o) := by
  cases o with
  | none => exact BP_aM z [] [b]
  | some g => exact (BP_const _).mul (h.ite (measurableSet_lt (measurable_posz z) measurable_const))

lemma BP_slotA (z : ℕ → ℝ) (y : ℝ) (a b : ℕ) {o : Fin k → Option Lett} (h : ∀ u, BP (stdA (o u)))
    (p q u : Fin k) : BP (slotA z y a b o p q u) := by
  unfold slotA
  rcases eq_or_ne u q with rfl | hq
  · rw [Function.update_self]; exact BP_botA z y b (h u)
  · rw [Function.update_of_ne hq]
    rcases eq_or_ne u p with rfl | hp
    · rw [Function.update_self]; exact BP_topA z y a (h u)
    · rw [Function.update_of_ne hp]; exact h u

/-- `NO` is linear in the position function of one letter, and the kernel does not depend on the
position of an element that no other letter carries. -/
theorem NO_position (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) {a b l : ℕ}
    (hla : l ≠ a) (hlb : l ≠ b) (θ : ℝ → ℂ) (o : Fin k → Option Lett)
    (ho : ∀ u, BP (stdA (o u))) (v : Fin k) (hol : ∀ u ≠ v, stdA (o u) (lam l) = 0) (χ : ℝ → ℂ) :
    ∃ H : ℝ → ℂ, BP H ∧ ∀ (t : ℝ) (f : ℝ → ℂ), BP f → f (lam b) = 0 →
      NO c (Function.update z l t) N y a b θ (Function.update o v (some (f, χ))) =
        ∫ x, f x * H (posz (Function.update z l t) x) ∂(nu N) := by
  let o1 : (ℝ → ℂ) → Fin k → Option Lett := fun f => Function.update o v (some (f, χ))
  let o0 : Fin k → Option Lett := o1 fun _ => 0
  have ho1 : ∀ f, BP f → ∀ u, BP (stdA (o1 f u)) := fun f hf u => by
    simp only [o1]
    rcases eq_or_ne u v with rfl | hu
    · rw [Function.update_self]; exact hf
    · rw [Function.update_of_ne hu]; exact ho u
  have hchi : ∀ f u, chiO (o1 f u) = chiO (o0 u) := fun f u => by
    simp only [o0, o1]
    rcases eq_or_ne u v with rfl | hu
    · rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have h0 := ho1 _ (BP_const 0)
  let V : Fin k → Fin k → Equiv.Perm (Fin k) → ℝ → ℂ := fun q p σ s =>
    VVp (nu N) (posJ z y b) 2 (slotA z y a b o0 p q) σ v (jJ y s)
  let G : Fin k → Fin k → Equiv.Perm (Fin k) → ℂ := fun q p σ =>
    Mg c (σ.symm p) (σ.symm q) (fun x => chiO (o0 p) x * chiO (o0 q) x * θ x)
      (fun i => chiO (o0 (σ i)))
  have hj : Measurable (jJ y) := Measurable.ite measurableSet_Iio measurable_id
    (measurable_id.add_const 1)
  have hw : ∀ p q : Fin k, BP (wtS y p q v) := fun p q => by
    unfold wtS
    split_ifs
    · exact (BP_const _).mul ((BP_const 1).ite measurableSet_Iio)
    · refine (BP_const _).mul ?_
      simpa only [ite_not] using (BP_const 1).ite (p := fun s => ¬ s < y) measurableSet_Iio.compl
    · exact BP_const 1
  have hV : ∀ q p σ, BP (V q p σ) := fun q p σ =>
    ⟨(measurable_VVp (measurable_posJ z y b) 2 (BP_slotA z y a b h0 p q) σ v).comp hj,
      (VVp_bound (ν := nu N) (posJ z y b) 2 (BP_slotA z y a b h0 p q) σ v).imp fun _ h s => h _⟩
  have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → ℝ → ℂ), (∀ i ∈ s, BP (F i)) →
      BP fun x => ∑ i ∈ s, F i x := by
    classical
    intro ι s F hF
    induction s using Finset.induction_on with
    | empty => simpa using BP_const 0
    | insert i s hi IH =>
      obtain ⟨h1, B1, hB1⟩ := hF i (mem_insert_self _ _)
      obtain ⟨h2, B2, hB2⟩ := IH fun j hj => hF j (mem_insert_of_mem hj)
      simp only [sum_insert hi]
      exact ⟨h1.add h2, B1 + B2, fun x => (norm_add_le _ _).trans (add_le_add (hB1 x) (hB2 x))⟩
  have hterm : ∀ q p σ, BP fun s => wtS y p q v s * V q p σ s * G q p σ := fun q p σ =>
    ((hw p q).mul (hV q p σ)).mul (BP_const _)
  refine ⟨fun s => ∑ q : Fin k, ∑ p ∈ univ \ {q}, ∑ σ : Equiv.Perm (Fin k),
    wtS y p q v s * V q p σ s * G q p σ, hsum _ _ fun q _ => hsum _ _ fun p _ => hsum _ _
      fun σ _ => hterm q p σ, fun t f hf hfb => ?_⟩
  set z' := Function.update z l t with hz'
  -- the other letters do not see the element `l`
  have hzero : ∀ (f : ℝ → ℂ) (p q : Fin k), ∀ u ≠ v, slotA z y a b (o1 f) p q u (lam l) = 0 ∧
      slotA z' y a b (o1 f) p q u (lam l) = 0 := by
    intro f p q u hu
    have e : o1 f u = o u := Function.update_of_ne hu _ _
    have hs := hol u hu
    have ht : ∀ w : ℕ → ℝ, topA w y a (o u) (lam l) = 0 := fun w => by
      cases hou : o u with
      | none =>
        simp only [topA, aTop, aM, if_true]
        rw [aR_lam w [a] (by simpa using hla), aR_lam w [] (by simp)]; simp
      | some g => rw [hou] at hs; simp only [stdA] at hs; simp [topA, hs]
    have hb : ∀ w : ℕ → ℝ, botA w y b (o u) (lam l) = 0 := fun w => by
      cases hou : o u with
      | none =>
        simp only [botA, aM, if_true]
        exact aR_lam w [b] (by simpa using hlb)
      | some g => rw [hou] at hs; simp only [stdA] at hs; simp [botA, hs]
    unfold slotA
    rcases eq_or_ne u q with rfl | hq
    · simp only [Function.update_self, e]; exact ⟨hb z, hb z'⟩
    · simp only [Function.update_of_ne hq]
      rcases eq_or_ne u p with rfl | hp
      · simp only [Function.update_self, e]; exact ⟨ht z, ht z'⟩
      · simp only [Function.update_of_ne hp, e]; exact ⟨hs, hs⟩
  have hsame : ∀ (p q : Fin k), ∀ u ≠ v, ∀ x ∈ Gz N, x ≠ lam l →
      slotA z' y a b (o1 f) p q u x = slotA z y a b o0 p q u x := by
    intro p q u hu x hx hxl
    have e : o1 f u = o u := Function.update_of_ne hu _ _
    have e0 : o0 u = o u := Function.update_of_ne hu _ _
    have hpz : posz z' x = posz z x := posz_update t hx hxl
    have ht : topA z' y a (o u) x = topA z y a (o u) x := by
      cases hou : o u with
      | none =>
        simp only [topA, aTop]
        rw [aM_update t hx (by simp) (by simpa using hla), aM_update t hx (by simp) (by simp)]
      | some g => simp only [topA, hpz]
    have hb : botA z' y b (o u) x = botA z y b (o u) x := by
      cases hou : o u with
      | none => simp only [botA]; rw [aM_update t hx (by simp) (by simpa using hlb)]
      | some g => simp only [botA, hpz]
    unfold slotA
    rcases eq_or_ne u q with rfl | hq
    · simp only [Function.update_self, e, e0]; exact hb
    · simp only [Function.update_of_ne hq]
      rcases eq_or_ne u p with rfl | hp
      · simp only [Function.update_self, e, e0]; exact ht
      · simp only [Function.update_of_ne hp, e, e0]
  have hterm' : ∀ q p σ, p ∈ univ \ {q} → VV (nu N) (posJ z' y b) 2 (slotA z' y a b (o1 f) p q) σ =
      ∫ x, f x * (wtS y p q v (posz z' x) * V q p σ (posz z' x)) ∂(nu N) := by
    intro q p σ hp
    have hpq : p ≠ q := by simpa using hp
    rw [VV_slot N (measurable_posJ z' y b) 2 (BP_slotA z' y a b (ho1 f hf) p q) σ v]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    have e1 : slotA z' y a b (o1 f) p q v x = f x * wtS y p q v (posz z' x) := by
      have e : o1 f v = some (f, χ) := Function.update_self _ _ _
      unfold slotA wtS
      rcases eq_or_ne v q with rfl | hq
      · rw [Function.update_self, e, if_pos rfl]
        simp only [botA]
        split_ifs <;> ring
      · rw [Function.update_of_ne hq, if_neg hq]
        rcases eq_or_ne v p with rfl | hp'
        · rw [Function.update_self, e, if_pos rfl]
          simp only [topA]
          split_ifs <;> ring
        · rw [Function.update_of_ne hp', if_neg hp', e, mul_one]; rfl
    rw [e1]
    by_cases hxb : x = lam b
    · rw [hxb, hfb]; ring
    · have e2 : posJ z' y b x = jJ y (posz z' x) := if_neg hxb
      rw [e2, mul_assoc]
      congr 2
      refine VVp_congr 2 σ v (fun u hu => ?_) (fun u hu => ?_) _
      · filter_upwards [ae_nu N] with x hx
        by_cases hxl : x = lam l
        · rw [hxl, (hzero f p q u hu).2]
          exact ((hzero (fun _ => 0) p q u hu).1).symm
        · exact hsame p q u hu x hx hxl
      · filter_upwards [ae_nu N] with x hx hne
        have hxl : x ≠ lam l := fun h => hne (by rw [h]; exact (hzero f p q u hu).2)
        unfold posJ
        rw [posz_update t hx hxl]
  have hHi : ∀ q p σ, Integrable (fun x => f x * (wtS y p q v (posz z' x) * V q p σ (posz z' x) *
      G q p σ)) (nu N) := fun q p σ => (hf.mul
        (show BP fun x => wtS y p q v (posz z' x) * V q p σ (posz z' x) * G q p σ from
          ⟨(hterm q p σ).1.comp (measurable_posz z'), (hterm q p σ).2.imp fun _ h x => h _⟩)).integrable
      _
  simp only [mul_sum]
  rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun p _ => integrable_finsetSum _
    fun σ _ => hHi q p σ]
  unfold NO
  refine sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun σ _ => hHi q p σ]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ fun σ _ => hHi q p σ]
  refine sum_congr rfl fun σ _ => ?_
  have e3 := hterm' q p σ hp
  simp only [o1] at e3
  rw [e3, ← integral_mul_const]
  have e4 : Mg c (σ.symm p) (σ.symm q)
      (fun x => chiO (Function.update o v (some (f, χ)) p) x *
        chiO (Function.update o v (some (f, χ)) q) x * θ x)
      (fun i => chiO (Function.update o v (some (f, χ)) (σ i))) = G q p σ := by
    have := hchi f
    simp only [o1] at this
    simp only [G, this]
  rw [e4]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

end LehmerLim
