import Proofs.LehmerDen_Lin

/-!
# Sums over the placements of letters

`SE` is the sum of the jump functional over all ways to place the letters `g i` in different slots;
the other slots are free.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ} {ι : Type}

/-- The letters placed by the embedding `e`. -/
noncomputable def plc (e : ι ↪ Fin k) (g : ι → Lett) (u : Fin k) : Option Lett :=
  open Classical in if h : ∃ i, e i = u then some (g (Classical.choose h)) else none

lemma plc_apply (e : ι ↪ Fin k) (g : ι → Lett) (i : ι) : plc e g (e i) = some (g i) := by
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  unfold plc
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

lemma plc_none (e : ι ↪ Fin k) (g : ι → Lett) {u : Fin k} (h : ∀ i, e i ≠ u) : plc e g u = none :=
  dif_neg fun ⟨i, hi⟩ => h i hi

lemma plc_update [DecidableEq ι] (e : ι ↪ Fin k) (g : ι → Lett) (i : ι) (l : Lett) :
    plc e (Function.update g i l) = Function.update (plc e g) (e i) (some l) := by
  funext u
  by_cases h : ∃ j, e j = u
  · obtain ⟨j, rfl⟩ := h
    rw [plc_apply]
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (e.injective h), plc_apply]
  · push Not at h
    rw [plc_none _ _ h, Function.update_of_ne fun h' => h i h'.symm, plc_none _ _ h]

lemma plc_cases {p : Option Lett → Prop} (e : ι ↪ Fin k) {g : ι → Lett} (h0 : p none)
    (h : ∀ i, p (some (g i))) (u : Fin k) : p (plc e g u) := by
  by_cases hu : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := hu; rw [plc_apply]; exact h i
  · push Not at hu; rw [plc_none _ _ hu]; exact h0

variable [Fintype ι] [DecidableEq ι]

/-- The sum over all placements. -/
noncomputable def SE (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ)
    (g : ι → Lett) : ℂ :=
  ∑ e : ι ↪ Fin k, NO c z N y a b θ (plc e g)

/-- Slotwise extension of a vanishing statement. -/
lemma extend_slots {L : Type*} {F : (ι → L) → ℂ} {A A' G : ι → L → Prop}
    (hA : ∀ i l, A i l → G i l) (hA' : ∀ i l, A' i l → G i l)
    (step : ∀ (i : ι) (g : ι → L), (∀ j, G j (g j)) → (∀ l, A i l → F (Function.update g i l) = 0) →
      ∀ l, A' i l → F (Function.update g i l) = 0)
    (h0 : ∀ g, (∀ j, A j (g j)) → F g = 0) : ∀ g, (∀ j, A' j (g j)) → F g = 0 := by
  have key : ∀ (T : Finset ι) (g : ι → L), (∀ j ∈ T, A' j (g j)) → (∀ j ∉ T, A j (g j)) →
      F g = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun g _ h => h0 g fun j => h j (notMem_empty j)
    | insert i T hi IH =>
      intro g h1 h2
      have hG : ∀ j, G j (g j) := fun j => by
        by_cases hj : j ∈ insert i T
        · exact hA' j _ (h1 j hj)
        · exact hA j _ (h2 j hj)
      have := step i g hG (fun l hl => IH _ (fun j hj => ?_) fun j hj => ?_) (g i)
        (h1 i (mem_insert_self _ _))
      · rwa [Function.update_eq_self] at this
      · rw [Function.update_of_ne fun h => hi (by rw [← h]; exact hj)]; exact h1 j (mem_insert_of_mem hj)
      · rcases eq_or_ne j i with rfl | hji
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact h2 j fun h => (mem_insert.mp h).elim hji hj
  exact fun g h => key univ g (fun j _ => h j) fun j hj => absurd (mem_univ j) hj

lemma BD_one : BD (chiO none) := BD.of_continuous continuous_const

lemma BD.finsum {κ : Type*} (s : Finset κ) {H : κ → ℝ → ℂ} (h : ∀ i ∈ s, BD (H i)) :
    BD fun x => ∑ i ∈ s, H i x := by
  simpa using BD.sum s (fun _ => 1) h

lemma BP.finsum {κ : Type*} (s : Finset κ) {H : κ → ℝ → ℂ} (h : ∀ i ∈ s, BP (H i)) :
    BP fun x => ∑ i ∈ s, H i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BP_const 0
  | insert i s hi IH =>
    obtain ⟨h1, B1, hB1⟩ := h i (mem_insert_self _ _)
    obtain ⟨h2, B2, hB2⟩ := IH fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    exact ⟨h1.add h2, B1 + B2, fun x => (norm_add_le _ _).trans (add_le_add (hB1 x) (hB2 x))⟩

/-- `SE` is linear in the density of one letter. -/
theorem SE_density (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) {θ : ℝ → ℂ}
    (hθ : BD θ) (g : ι → Lett) (hg : ∀ i, BD (g i).2) (i : ι) (f : ℝ → ℂ) :
    ∃ H : ℝ → ℂ, BD H ∧ ∀ χ : ℝ → ℂ, BD χ →
      SE c z N y a b θ (Function.update g i (f, χ)) = ∫ t in Set.Icc (0 : ℝ) 1, χ t * H t := by
  have h := fun e : ι ↪ Fin k => NO_density c z N y a b hθ (plc e g)
    (plc_cases (p := fun o => BD (chiO o)) e BD_one hg) (e i) f
  choose H hH hH' using h
  refine ⟨fun t => ∑ e : ι ↪ Fin k, H e t, BD.finsum _ fun e _ => hH e, fun χ hχ => ?_⟩
  simp only [mul_sum]
  rw [integral_finsetSum _ fun e _ => (hχ.mul (hH e)).integrableOn]
  exact sum_congr rfl fun e _ => by rw [plc_update, hH' e χ hχ]

/-- `SE` is linear in the density at the level. -/
theorem SE_theta (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ)
    (g : ι → Lett) (hg : ∀ i, BD (g i).2) : ∃ H : ℝ → ℂ, BD H ∧ ∀ θ : ℝ → ℂ, BD θ →
      SE c z N y a b θ g = ∫ t in Set.Icc (0 : ℝ) 1, θ t * H t := by
  have h := fun e : ι ↪ Fin k => NO_theta c z N y a b (plc e g)
    (plc_cases (p := fun o => BD (chiO o)) e BD_one hg)
  choose H hH hH' using h
  refine ⟨fun t => ∑ e : ι ↪ Fin k, H e t, BD.finsum _ fun e _ => hH e, fun θ hθ => ?_⟩
  simp only [mul_sum]
  rw [integral_finsetSum _ fun e _ => (hθ.mul (hH e)).integrableOn]
  exact sum_congr rfl fun e _ => hH' e θ hθ

/-- `SE` is linear in the position function of one letter. -/
theorem SE_position (c : Equiv.Perm (Fin k) → ℂ) (z : ℕ → ℝ) (N : ℕ) (y : ℝ) {a b l : ℕ}
    (hla : l ≠ a) (hlb : l ≠ b) (θ : ℝ → ℂ) (g : ι → Lett) (hg : ∀ i, BP (g i).1) (i : ι)
    (hgl : ∀ j ≠ i, (g j).1 (lam l) = 0) (χ : ℝ → ℂ) :
    ∃ H : ℝ → ℂ, BP H ∧ ∀ (t : ℝ) (f : ℝ → ℂ), BP f → f (lam b) = 0 →
      SE c (Function.update z l t) N y a b θ (Function.update g i (f, χ)) =
        ∫ x, f x * H (posz (Function.update z l t) x) ∂(nu N) := by
  have h := fun e : ι ↪ Fin k => NO_position c z N y hla hlb θ (plc e g)
    (plc_cases (p := fun o => BP (stdA o)) e BP_unifA hg) (e i) (fun u hu => by
      by_cases hu' : ∃ j, e j = u
      · obtain ⟨j, rfl⟩ := hu'
        rw [plc_apply]
        exact hgl j fun h => hu (by rw [h])
      · push Not at hu'
        rw [plc_none _ _ hu']
        exact if_neg (lam_notMem l)) χ
  choose H hH hH' using h
  refine ⟨fun s => ∑ e : ι ↪ Fin k, H e s, BP.finsum _ fun e _ => hH e, fun t f hf hfb => ?_⟩
  simp only [mul_sum]
  rw [integral_finsetSum _ fun e _ => (hf.mul (show BP fun x => H e (posz _ x) from
    ⟨(hH e).1.comp (measurable_posz _), (hH e).2.imp fun _ h x => h _⟩)).integrable _]
  exact sum_congr rfl fun e _ => by rw [plc_update, hH' e t f hf hfb]

/-- Relabelling of the letters. -/
lemma SE_equiv {ι' : Type} [Fintype ι'] [DecidableEq ι'] (ε : ι' ≃ ι) (c : Equiv.Perm (Fin k) → ℂ)
    (z : ℕ → ℝ) (N : ℕ) (y : ℝ) (a b : ℕ) (θ : ℝ → ℂ) (g : ι → Lett) :
    SE c z N y a b θ (g ∘ ε) = SE c z N y a b θ g := by
  unfold SE
  refine Fintype.sum_equiv (Equiv.embeddingCongr ε (Equiv.refl _)) _ _ fun e => ?_
  congr 1
  funext u
  by_cases h : ∃ j, e j = u
  · obtain ⟨j, rfl⟩ := h
    have h1 : e j = Equiv.embeddingCongr ε (Equiv.refl _) e (ε j) := by
      simp [Equiv.embeddingCongr]
    rw [plc_apply, h1, plc_apply]
    rfl
  · push Not at h
    rw [plc_none _ _ h, plc_none _ _ fun i => ?_]
    have := h (ε.symm i)
    simpa [Equiv.embeddingCongr] using this

end LehmerLim
