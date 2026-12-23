import Proofs.LehmerDen_Pos
import Mathlib.MeasureTheory.Function.Floor

/-!
# Words of limit operators as sums over assignments of the elements to the letters

The position space is `ℝ` with Lebesgue measure on `(0, 1)` and one atom `lam i` outside `(0, 1)` for
every element `i`. The element `i` sits at the position `z i`.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The atom of the element `i`. -/
noncomputable def lam (i : ℕ) : ℝ := 2 + i

/-- The measure on the position space. -/
noncomputable def nu (N : ℕ) : Measure ℝ :=
  volume.restrict (Set.Ioo 0 1) + ∑ i ∈ range N, Measure.dirac (lam i)

instance (N : ℕ) : IsFiniteMeasure (nu N) := by
  unfold nu; infer_instance

/-- The position of a point of the position space. -/
noncomputable def posz (z : ℕ → ℝ) (x : ℝ) : ℝ := if x < 2 then x else z ⌊x - 2⌋₊

lemma posz_lam (z : ℕ → ℝ) (i : ℕ) : posz z (lam i) = z i := by
  have h : ¬ ((2 : ℝ) + i < 2) := by simp
  rw [posz, lam, if_neg h, add_sub_cancel_left, Nat.floor_natCast]

lemma posz_of_mem (z : ℕ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : posz z x = x :=
  if_pos (hx.2.trans (by norm_num))

lemma measurable_posz (z : ℕ → ℝ) : Measurable (posz z) :=
  Measurable.ite measurableSet_Iio measurable_id
    ((measurable_from_top (f := z)).comp (Nat.measurable_floor.comp (measurable_id.sub_const 2)))

lemma lam_notMem (i : ℕ) : lam i ∉ Set.Ioo (0 : ℝ) 1 := fun h => by
  have h1 := h.2
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold lam at h1
  linarith

lemma lam_injective : Function.Injective lam := fun i j h => by
  unfold lam at h
  exact_mod_cast add_left_cancel h

lemma BP.integrable {a : ℝ → ℂ} (ha : BP a) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable a μ := by
  obtain ⟨hm, B, hB⟩ := ha
  exact Integrable.of_bound hm.aestronglyMeasurable (C := B) (Filter.Eventually.of_forall hB)

lemma integral_nu (N : ℕ) {f : ℝ → ℂ} (hf : BP f) :
    ∫ x, f x ∂(nu N) = (∫ x in Set.Ioo 0 1, f x) + ∑ i ∈ range N, f (lam i) := by
  unfold nu
  rw [integral_add_measure (hf.integrable _)
    (integrable_finsetSum_measure.mpr fun i _ => hf.integrable _),
    integral_finsetSum_measure fun i _ => hf.integrable _]
  simp only [integral_dirac]

lemma BP.mul {a b : ℝ → ℂ} (ha : BP a) (hb : BP b) : BP fun x => a x * b x := by
  obtain ⟨ha, B, hB⟩ := ha
  obtain ⟨hb, C, hC⟩ := hb
  refine ⟨ha.mul hb, B * C, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB x) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

lemma BP.ite {a : ℝ → ℂ} (ha : BP a) {p : ℝ → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : BP fun x => if p x then a x else 0 := by
  obtain ⟨ha, B, hB⟩ := ha
  refine ⟨Measurable.ite hp ha measurable_const, max B 0, fun x => ?_⟩
  change ‖if p x then a x else 0‖ ≤ _
  split_ifs
  · exact (hB x).trans (le_max_left _ _)
  · simp

lemma BP_const (b : ℂ) : BP fun _ => b := ⟨measurable_const, ‖b‖, fun _ => le_rfl⟩

lemma BP_SS (z : ℕ → ℝ) (N : ℕ) {n : ℕ} (F : DFun) {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u))
    (χ : Fin n → ℝ → ℂ) : BP fun x => SS (nu N) (posz z) (posz z x) F a χ :=
  ⟨(measurable_SS (nu N) (measurable_posz z) F ha χ).measurable.comp (measurable_posz z),
    (bounded_SS (pos := posz z) (nu N) F ha χ).imp fun _ h x => h _⟩

/-- The contribution of the strip between the cuts `y` and `t`. -/
theorem SS_strip (z : ℕ → ℝ) (N : ℕ) {n : ℕ} {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ 1)
    (F : DFun) {a : Fin (n + 1) → ℝ → ℂ} (ha : ∀ u, BP (a u)) (χ : Fin (n + 1) → ℝ → ℂ)
    (e : Fin (n + 1) → ℂ) (he : ∀ u, ∀ x ∈ Set.Ioo y 1, a u x = e u) :
    SS (nu N) (posz z) t F a χ = SS (nu N) (posz z) y F a χ +
      ∑ u : Fin (n + 1), ((∑ i ∈ range N, if y ≤ z i ∧ z i < t then a u (lam i) *
          SS (nu N) (posz z) (z i) (dcons (χ u) F) (fun i => a (u.succAbove i))
            (fun i => χ (u.succAbove i)) else 0) +
        e u * ∫ x in Set.Ioo y t, SS (nu N) (posz z) x (dcons (χ u) F)
          (fun i => a (u.succAbove i)) (fun i => χ (u.succAbove i))) := by
  rw [SS_succ (nu N) (measurable_posz z) t F ha χ, SS_succ (nu N) (measurable_posz z) y F ha χ,
    ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  set S : ℝ → ℂ := fun Y => SS (nu N) (posz z) Y (dcons (χ u) F) (fun i => a (u.succAbove i))
    (fun i => χ (u.succAbove i)) with hS
  have hg : BP fun x => a u x * S (posz z x) :=
    (ha u).mul (BP_SS z N _ (fun i => ha (u.succAbove i)) _)
  have hcut : ∀ Y : ℝ, BP fun x => if posz z x < Y then a u x * S (posz z x) else 0 := fun Y =>
    hg.ite (measurableSet_lt (measurable_posz z) measurable_const)
  change ∫ x, (if posz z x < t then a u x * S (posz z x) else 0) ∂(nu N) =
    ∫ x, (if posz z x < y then a u x * S (posz z x) else 0) ∂(nu N) +
      ((∑ i ∈ range N, if y ≤ z i ∧ z i < t then a u (lam i) * S (z i) else 0) +
        e u * ∫ x in Set.Ioo y t, S x)
  rw [integral_nu N (hcut t), integral_nu N (hcut y)]
  have h1 : ∑ i ∈ range N, (if posz z (lam i) < t then a u (lam i) * S (posz z (lam i)) else 0) =
      ∑ i ∈ range N, (if posz z (lam i) < y then a u (lam i) * S (posz z (lam i)) else 0) +
        ∑ i ∈ range N, if y ≤ z i ∧ z i < t then a u (lam i) * S (z i) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [posz_lam]
    by_cases h : z i < y
    · rw [if_pos h, if_pos (h.trans_le hyt), if_neg fun h' => absurd h (not_lt.mpr h'.1), add_zero]
    · rw [if_neg h, zero_add]
      simp only [not_lt.mp h, true_and]
  have h2 : ∫ x in Set.Ioo (0 : ℝ) 1, (if posz z x < t then a u x * S (posz z x) else 0) =
      (∫ x in Set.Ioo (0 : ℝ) 1, (if posz z x < y then a u x * S (posz z x) else 0)) +
        e u * ∫ x in Set.Ioo y t, S x := by
    rw [← integral_const_mul]
    have h3 : ∫ x in Set.Ioo y t, e u * S x = ∫ x in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo y t).indicator (fun x => e u * S x) x := by
      rw [setIntegral_indicator measurableSet_Ioo]
      congr 2
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h => ⟨⟨hy.trans_lt h.1, h.2.trans_le ht⟩, h⟩, fun h => h.2⟩
    rw [h3, ← integral_add ((hcut y).integrable _)]
    · refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hne : ∀ᵐ x : ℝ, x ≠ y := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hxy hx
      rw [posz_of_mem z hx]
      by_cases h : x < y
      · rw [if_pos h, if_pos (h.trans_le hyt),
          Set.indicator_of_notMem (fun h' : x ∈ Set.Ioo y t => absurd h (not_lt.mpr h'.1.le)), add_zero]
      · have hyx : y < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hxy)
        rw [if_neg h, zero_add]
        by_cases h' : x < t
        · rw [if_pos h', Set.indicator_of_mem (show x ∈ Set.Ioo y t from ⟨hyx, h'⟩),
            he u x ⟨hyx, hx.2⟩]
        · rw [if_neg h', Set.indicator_of_notMem fun h'' : x ∈ Set.Ioo y t => h' h''.2]
    · have hi : IntegrableOn (fun x => e u * S x) (Set.Ioo y t) :=
        (integrableOn_SS (nu N) (measurable_posz z) _ (fun i => ha (u.succAbove i)) _ y t).const_mul
          (e u)
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr hi).restrict
  rw [h1, h2]
  ring

end LehmerLim
