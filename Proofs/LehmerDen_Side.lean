import Proofs.LehmerDen_Right

/-!
# Moving elements to the other side of a reference level

An element that acts on the letters below its position can be replaced by one that acts, with the
opposite sign, on the letters above it: the sum of the motions of all letters vanishes.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The position function of a letter with the given left elements (in increasing order). -/
noncomputable def aL (z : ℕ → ℝ) : List ℕ → ℝ → ℂ
  | [] => fun x => if 0 < x ∧ x < 1 then 1 else 0
  | i :: J => fun x => -(z i : ℂ)⁻¹ * (if posz z x < z i then 0 else aL z J x) -
      if J = [] ∧ x = lam i then 1 else 0

/-- The position function of a letter with left elements `J` and right elements `J'`. -/
noncomputable def aM (z : ℕ → ℝ) (J J' : List ℕ) : ℝ → ℂ :=
  if J = [] then aR z J' else if J' = [] then aL z J else fun _ => 0

/-- The density of a letter with left elements `J` and right elements `J'`. -/
noncomputable def chiM (ξ : ℕ → ℤ) (J J' : List ℕ) : ℝ → ℂ :=
  if J = [] then chiR ξ J' else chiR ξ J

variable {z : ℕ → ℝ} {ξ : ℕ → ℤ} {N : ℕ}

lemma BP_aL (z : ℕ → ℝ) : ∀ J : List ℕ, BP (aL z J)
  | [] => (BP_const 1).ite measurableSet_Ioo
  | i :: J => by
    refine BP.sub ((BP_const _).mul ?_) ((BP_const 1).ite ?_)
    · have h := (BP_aL z J).ite (p := fun x => ¬ posz z x < z i)
        (measurableSet_lt (measurable_posz z) measurable_const).compl
      simpa only [ite_not] using h
    · by_cases h : J = []
      · simp only [h, true_and]; exact measurableSet_singleton _
      · simp [h]

lemma BP_aM (z : ℕ → ℝ) (J J' : List ℕ) : BP (aM z J J') := by
  unfold aM
  split_ifs
  · exact BP_aR z J'
  · exact BP_aL z J
  · exact BP_const 0

lemma chiM_smooth (ξ : ℕ → ℤ) (J J' : List ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chiM ξ J J') := by
  unfold chiM
  split_ifs <;> exact chiR_smooth ξ _

lemma aR_supp {J : List ℕ} (hJ : J ≠ []) {s x : ℝ} (h : ∀ j ∈ J, z j < s) (hx : ¬ posz z x < s) :
    aR z J x = 0 := by
  cases J with
  | nil => exact absurd rfl hJ
  | cons j J =>
    have hj := h j List.mem_cons_self
    have h1 : ¬ posz z x < z j := fun h' => hx (h'.trans hj)
    have h2 : ¬ (J = [] ∧ x = lam j) := fun h' => hx (by rw [h'.2, posz_lam]; exact hj)
    simp [aR, h1, h2]

lemma aL_supp {J : List ℕ} (hJ : J ≠ []) {s x : ℝ} (h : ∀ j ∈ J, s < z j) (hx : posz z x < s) :
    aL z J x = 0 := by
  cases J with
  | nil => exact absurd rfl hJ
  | cons j J =>
    have hj := h j List.mem_cons_self
    have h1 : posz z x < z j := hx.trans hj
    have h2 : ¬ (J = [] ∧ x = lam j) := fun h' => by
      rw [h'.2, posz_lam] at hx; exact lt_asymm hx hj
    simp [aL, h1, h2]

/-- Additivity of `SS` in one position function. -/
lemma SS_sub_slot {n : ℕ} (Y : ℝ) (F : DFun) {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u))
    (χ : Fin n → ℝ → ℂ) (v : Fin n) {f g : ℝ → ℂ} (hf : BP f) (hg : BP g) :
    SS (nu N) (posz z) Y F (Function.update a v f) χ -
      SS (nu N) (posz z) Y F (Function.update a v g) χ =
      SS (nu N) (posz z) Y F (Function.update a v fun x => f x - g x) χ := by
  have hu : ∀ {φ : ℝ → ℂ}, BP φ → ∀ u, BP (Function.update a v φ u) := by
    intro φ hφ u
    rcases eq_or_ne u v with rfl | h
    · simpa using hφ
    · simpa [h] using ha u
  unfold SS
  rw [← integral_sub (integrable_ssI (nu N) (measurable_posz z) Y F (hu hf) χ)
    (integrable_ssI (nu N) (measurable_posz z) Y F (hu hg) χ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  have key : ∀ φ : ℝ → ℂ, ∏ u, Function.update a v φ u (ζ u) =
      φ (ζ v) * ∏ u ∈ univ.erase v, a u (ζ u) := by
    intro φ
    rw [← mul_prod_erase univ _ (mem_univ v), Function.update_self]
    congr 1
    exact prod_congr rfl fun u h => by rw [Function.update_of_ne (ne_of_mem_erase h)]
  simp only [ssI, key]
  split_ifs
  · ring
  · ring

lemma SS_zero_slot {n : ℕ} (Y : ℝ) (F : DFun) {a : Fin n → ℝ → ℂ} (χ : Fin n → ℝ → ℂ) (v : Fin n)
    (h : ∀ x, a v x = 0) : SS (nu N) (posz z) Y F a χ = 0 := by
  unfold SS ssI
  have : ∀ ζ : Fin n → ℝ, ∏ u, a u (ζ u) = 0 := fun ζ => prod_eq_zero (mem_univ v) (h _)
  simp [this]

/-- The sum of the motions of all letters vanishes. -/
lemma SS_motion {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {η : ℤ} (hη : η ≠ 0) (Y : ℝ)
    {a : Fin k → ℝ → ℂ} (ha : ∀ u, BP (a u)) {χ : Fin k → ℝ → ℂ}
    (hχ : ∀ u, ContDiff ℝ (⊤ : ℕ∞) (χ u)) :
    ∑ v : Fin k, SS (nu N) (posz z) Y (dfunOf k c) a (Function.update χ v (opA η (χ v))) = 0 := by
  have h := SS_functional (nu N) univ (measurable_posz z) Y (F := fun _ _ => 0)
    (fun _ : Fin k => dfunOf k c) ha χ (fun v => Function.update χ v (opA η (χ v)))
    (fun _ => 1) fun σ => ?_
  · simp only [one_mul] at h
    rw [← h]
    unfold SS ssI; simp
  · simp only [one_mul]
    have h1 := sum_Tc_opA c hη (χ ∘ σ) fun i => (hχ _).of_le (by simp)
    rw [← h1]
    refine Fintype.sum_equiv σ _ _ fun u => ?_
    rw [Function.update_comp_equiv]
    simp [dfunOf]

/-- The effect of one element on the letter `v`: the two versions differ by a motion. -/
lemma side_slot {k e : ℕ} (F : DFun) (JL JR : Fin k → List ℕ)
    (hL : ∀ u, ∀ j ∈ JL u, z e < z j) (hR : ∀ u, ∀ j ∈ JR u, z j < z e) (v : Fin k) :
    SS (nu N) (posz z) 1 F
        (fun u => aM z (JL u) (Function.update JR v (e :: JR v) u))
        (fun u => chiM ξ (JL u) (Function.update JR v (e :: JR v) u)) -
      SS (nu N) (posz z) 1 F
        (fun u => aM z (Function.update JL v (e :: JL v) u) (JR u))
        (fun u => chiM ξ (Function.update JL v (e :: JL v) u) (JR u)) =
      (z e : ℂ)⁻¹ * SS (nu N) (posz z) 1 F (fun u => aM z (JL u) (JR u))
        (Function.update (fun u => chiM ξ (JL u) (JR u)) v
          (opA (ξ e) (chiM ξ (JL v) (JR v)))) := by
  set a : Fin k → ℝ → ℂ := fun u => aM z (JL u) (JR u) with ha
  set χ : Fin k → ℝ → ℂ := fun u => chiM ξ (JL u) (JR u) with hχ
  have hBP : ∀ u, BP (a u) := fun u => BP_aM z _ _
  have a1 : (fun u => aM z (JL u) (Function.update JR v (e :: JR v) u)) =
      Function.update a v (aM z (JL v) (e :: JR v)) := by
    funext u; rcases eq_or_ne u v with rfl | h <;> simp [*]
  have a2 : (fun u => aM z (Function.update JL v (e :: JL v) u) (JR u)) =
      Function.update a v (aM z (e :: JL v) (JR v)) := by
    funext u; rcases eq_or_ne u v with rfl | h <;> simp [*]
  have c1 : (fun u => chiM ξ (JL u) (Function.update JR v (e :: JR v) u)) =
      Function.update χ v (chiM ξ (JL v) (e :: JR v)) := by
    funext u; rcases eq_or_ne u v with rfl | h <;> simp [*]
  have c2 : (fun u => chiM ξ (Function.update JL v (e :: JL v) u) (JR u)) =
      Function.update χ v (chiM ξ (e :: JL v) (JR v)) := by
    funext u; rcases eq_or_ne u v with rfl | h <;> simp [*]
  rw [a1, a2, c1, c2, ← SS_smul_slot (nu N) 1 F a _ v]
  have z1 : ∀ (f : ℝ → ℂ) (χ' : Fin k → ℝ → ℂ), (∀ x, f x = 0) →
      SS (nu N) (posz z) 1 F (Function.update a v f) χ' = 0 := fun f χ' hf =>
    SS_zero_slot 1 F χ' v (by simpa using hf)
  have hu : ∀ {f g : ℝ → ℂ} (χ' : Fin k → ℝ → ℂ), (∀ x, f x = g x) →
      SS (nu N) (posz z) 1 F (Function.update a v f) χ' =
        SS (nu N) (posz z) 1 F (Function.update a v g) χ' := fun χ' h => by rw [funext h]
  by_cases hl : JL v = [] <;> by_cases hr : JR v = []
  · have e1 : chiM ξ (JL v) (e :: JR v) = opA (ξ e) (chiM ξ (JL v) (JR v)) := by
      simp [chiM, hl, hr, chiR]
    have e2 : chiM ξ (e :: JL v) (JR v) = opA (ξ e) (chiM ξ (JL v) (JR v)) := by
      simp [chiM, hl, hr, chiR]
    rw [e1, e2, SS_sub_slot 1 F hBP _ v (BP_aM z _ _) (BP_aM z _ _)]
    refine hu _ fun x => ?_
    simp only [ha, aM, hl, hr, if_true, List.cons_ne_nil, if_false, aR, aL, true_and]
    by_cases hx : posz z x < z e
    · rw [if_pos hx, if_pos hx]; ring
    · rw [if_neg hx, if_neg hx]; ring
  · have e1 : chiM ξ (JL v) (e :: JR v) = opA (ξ e) (chiM ξ (JL v) (JR v)) := by
      simp [chiM, hl, chiR]
    rw [e1, z1 (aM z (e :: JL v) (JR v)) _ fun x => by simp [aM, hr], sub_zero]
    refine hu _ fun x => ?_
    simp only [ha, aM, hl, hr, if_true, aR, false_and, if_false, sub_zero]
    split_ifs with hx
    · rfl
    · rw [aR_supp hr (hR v) hx]
  · have e2 : chiM ξ (e :: JL v) (JR v) = opA (ξ e) (chiM ξ (JL v) (JR v)) := by
      simp [chiM, hl, chiR]
    rw [e2, z1 (aM z (JL v) (e :: JR v)) _ fun x => by simp [aM, hl], zero_sub,
      ← neg_one_mul, ← SS_smul_slot (nu N) 1 F _ _ v, Function.update_idem, Function.update_self]
    refine hu _ fun x => ?_
    simp only [ha, aM, hl, hr, List.cons_ne_nil, if_true, aL, false_and, if_false, sub_zero]
    split_ifs with hx
    · rw [aL_supp hl (hL v) hx]; ring
    · ring
  · rw [z1 (aM z (JL v) (e :: JR v)) _ fun x => by simp [aM, hl],
      z1 (aM z (e :: JL v) (JR v)) _ fun x => by simp [aM, hr],
      z1 (fun x => (z e : ℂ)⁻¹ * a v x) _ fun x => by simp [ha, aM, hl, hr], sub_zero]

/-- The limit functional as a symmetric integral with left elements `Λ` and right elements `R`. -/
theorem limM_eq_sides (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : ∀ (Λ R : List ℕ),
    Adm z ξ N (Λ.reverse ++ R) →
    limM k c ((Λ.reverse ++ R).map fun i => (ξ i, z i)) = ((k.factorial : ℂ))⁻¹ *
      sumA k Λ fun JL => sumA k R fun JR => SS (nu N) (posz z) 1 (dfunOf k c)
        (fun u => aM z (JL u) (JR u)) (fun u => chiM ξ (JL u) (JR u))
  | [], R, h => by
    simpa [sumA, aM, chiM] using limM_eq_sumA k c h
  | e :: Λ, R, h => by
    have hl : (e :: Λ).reverse ++ R = Λ.reverse ++ e :: R := by simp
    rw [hl] at h ⊢
    rw [limM_eq_sides k c Λ (e :: R) h]
    congr 1
    have hp := List.pairwise_append.mp h.anti
    have hR : ∀ j ∈ R, z j < z e := (List.pairwise_cons.mp hp.2.1).1
    have hL : ∀ j ∈ Λ, z e < z j := fun j hj =>
      hp.2.2 j (List.mem_reverse.mpr hj) e List.mem_cons_self
    simp only [sumA]
    rw [← sub_eq_zero, sumA_sum, ← sum_sub_distrib]
    have h1 : ∀ v : Fin k, (sumA k Λ fun JL => sumA k R fun JR => SS (nu N) (posz z) 1 (dfunOf k c)
          (fun u => aM z (JL u) (Function.update JR v (e :: JR v) u))
          (fun u => chiM ξ (JL u) (Function.update JR v (e :: JR v) u))) -
        (sumA k Λ fun JL => sumA k R fun JR => SS (nu N) (posz z) 1 (dfunOf k c)
          (fun u => aM z (Function.update JL v (e :: JL v) u) (JR u))
          (fun u => chiM ξ (Function.update JL v (e :: JL v) u) (JR u))) =
        sumA k Λ fun JL => sumA k R fun JR => (z e : ℂ)⁻¹ * SS (nu N) (posz z) 1 (dfunOf k c)
          (fun u => aM z (JL u) (JR u)) (Function.update (fun u => chiM ξ (JL u) (JR u)) v
            (opA (ξ e) (chiM ξ (JL v) (JR v)))) := by
      intro v
      rw [sub_eq_iff_eq_add, ← sumA_add]
      refine sumA_congr Λ fun JL hJL => ?_
      rw [← sumA_add]
      refine sumA_congr R fun JR hJR => ?_
      rw [← sub_eq_iff_eq_add]
      exact side_slot _ JL JR (fun u j hj => hL j ((hJL u).subset hj))
        (fun u j hj => hR j ((hJR u).subset hj)) v
    simp only [h1]
    rw [← sumA_sum]
    simp only [← sumA_sum, ← mul_sum]
    have h2 : ∀ JL JR : Fin k → List ℕ, ∑ v : Fin k, SS (nu N) (posz z) 1 (dfunOf k c)
        (fun u => aM z (JL u) (JR u)) (Function.update (fun u => chiM ξ (JL u) (JR u)) v
          (opA (ξ e) (chiM ξ (JL v) (JR v)))) = 0 := fun JL JR =>
      SS_motion c (h.ne e (by simp)) 1 (fun u => BP_aM z _ _) fun u => chiM_smooth ξ _ _
    simp only [h2, mul_zero, sumA_zero]

end LehmerLim
