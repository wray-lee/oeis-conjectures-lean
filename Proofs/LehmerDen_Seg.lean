import Proofs.LehmerDen_Cov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Consecutive cells

A finite family of cells with given lengths is laid out from `0` in the order of a rank function.
Comparisons of points in the cells depend only on the ranks and on the relative coordinates.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {S : Type} [Fintype S]

/-- The left end of the cell `j`. -/
def stt (rk : S → ℕ) (l : S → ℝ) (j : S) : ℝ := ∑ i with rk i < rk j, l i

/-- The cell `j`. -/
def cell (rk : S → ℕ) (l : S → ℝ) (j : S) : Set ℝ := Set.Ico (stt rk l j) (stt rk l j + l j)

/-- The coordinate of the cell `j`. -/
def cph (rk : S → ℕ) (l : S → ℝ) (j : S) (t : ℝ) : ℝ := stt rk l j + l j * t

variable {rk : S → ℕ} {l : S → ℝ}

lemma measurableSet_cell (j : S) : MeasurableSet (cell rk l j) := measurableSet_Ico

lemma measurable_cph (j : S) : Measurable (cph rk l j) :=
  (measurable_id.const_mul _).const_add _

lemma stt_nonneg (hl : ∀ i, 0 < l i) (j : S) : 0 ≤ stt rk l j := sum_nonneg fun i _ => (hl i).le

lemma stt_add (hrk : Function.Injective rk) (j : S) :
    stt rk l j + l j = ∑ i with rk i ≤ rk j, l i := by
  classical
  have h : (univ.filter fun i => rk i ≤ rk j) = insert j (univ.filter fun i => rk i < rk j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, hrk.eq_iff]
    exact or_comm
  rw [h, sum_insert (by simp), add_comm, stt]

lemma stt_add_le (hrk : Function.Injective rk) (hl : ∀ i, 0 < l i) {T : Finset S} {j : S}
    (h : ∀ i, rk i ≤ rk j → i ∈ T) : stt rk l j + l j ≤ ∑ i ∈ T, l i := by
  rw [stt_add hrk]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => h i (mem_filter.mp hi).2) fun i _ _ => (hl i).le

lemma le_stt (hl : ∀ i, 0 < l i) {T : Finset S} {j : S} (h : ∀ i ∈ T, rk i < rk j) :
    ∑ i ∈ T, l i ≤ stt rk l j :=
  sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩)
    fun i _ _ => (hl i).le

lemma stt_step (hrk : Function.Injective rk) (hl : ∀ i, 0 < l i) {i j : S} (h : rk i < rk j) :
    stt rk l i + l i ≤ stt rk l j :=
  stt_add_le hrk hl (T := univ.filter fun x => rk x < rk j) fun x hx =>
    mem_filter.mpr ⟨mem_univ _, hx.trans_lt h⟩

lemma cell_disj (hrk : Function.Injective rk) (hl : ∀ i, 0 < l i) {i j : S} {x : ℝ}
    (hi : x ∈ cell rk l i) (hj : x ∈ cell rk l j) : i = j := by
  rcases lt_trichotomy (rk i) (rk j) with h | h | h
  · exact absurd hj.1 (not_le.mpr (hi.2.trans_le (stt_step hrk hl h)))
  · exact hrk h
  · exact absurd hi.1 (not_le.mpr (hj.2.trans_le (stt_step hrk hl h)))

lemma cell_cover (hrk : Function.Injective rk) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < ∑ i, l i) : ∃ j, x ∈ cell rk l j := by
  classical
  have hne : (univ.filter fun j => x < stt rk l j + l j).Nonempty := by
    have hS : (univ : Finset S).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h1
      exact absurd h0 (not_le.mpr h1)
    obtain ⟨j, _, hj⟩ := exists_max_image univ rk hS
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [stt_add hrk, filter_true_of_mem fun i _ => hj i (mem_univ _)]
    exact h1
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ rk hne
  refine ⟨j, ?_, (mem_filter.mp hj).2⟩
  by_cases he : (univ.filter fun i => rk i < rk j).Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image _ rk he
    have hij := (mem_filter.mp hi).2
    have h2 : stt rk l i + l i = stt rk l j := by
      rw [stt_add hrk, stt]
      refine sum_congr (filter_congr fun u _ => ⟨fun h => h.trans_lt hij, fun h =>
        hmax u (mem_filter.mpr ⟨mem_univ _, h⟩)⟩) fun _ _ => rfl
    by_contra h
    rw [← h2] at h
    exact absurd (hmin i (mem_filter.mpr ⟨mem_univ _, not_le.mp h⟩)) (not_le.mpr hij)
  · rw [stt, not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact h0

/-- Sums over the cells. -/
lemma sum_cell (hrk : Function.Injective rk) (hl : ∀ i, 0 < l i) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x < ∑ i, l i) (F : S → ℂ) : ∃ j, x ∈ cell rk l j ∧
      ∑ i, (cell rk l i).indicator (fun _ => F i) x = F j := by
  obtain ⟨j, hj⟩ := cell_cover hrk h0 h1
  refine ⟨j, hj, ?_⟩
  rw [sum_eq_single_of_mem j (mem_univ _) fun i _ hi => Set.indicator_of_notMem
    (fun h => hi (cell_disj hrk hl h hj)) _, Set.indicator_of_mem hj]

lemma cph_mem (hl : ∀ i, 0 < l i) (j : S) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    stt rk l j < cph rk l j t ∧ cph rk l j t < stt rk l j + l j := by
  have h1 := mul_pos (hl j) ht.1
  have h2 := mul_lt_mul_of_pos_left ht.2 (hl j)
  unfold cph
  constructor <;> linarith

/-- Comparisons depend on ranks and coordinates. -/
lemma cph_lt (hrk : Function.Injective rk) (hl : ∀ i, 0 < l i) {i j : S} {t u : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cph rk l i t < cph rk l j u ↔ (rk i : ℝ) + t < rk j + u := by
  have h1 := cph_mem (rk := rk) hl i ht
  have h2 := cph_mem (rk := rk) hl j hu
  rcases lt_trichotomy (rk i) (rk j) with h | h | h
  · have h3 := stt_step hrk hl h
    have h4 : (rk i : ℝ) + 1 ≤ rk j := by exact_mod_cast h
    exact ⟨fun _ => by linarith [ht.2, hu.1], fun _ => by linarith⟩
  · have hij := hrk h
    subst hij
    unfold cph
    rw [add_lt_add_iff_left, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (hl i)]
  · have h3 := stt_step hrk hl h
    have h4 : (rk j : ℝ) + 1 ≤ rk i := by exact_mod_cast h
    exact ⟨fun _ => by linarith, fun _ => by linarith [hu.2, ht.1]⟩

/-- Lebesgue measure on a cell. -/
lemma vol_cell (hl : ∀ i, 0 < l i) (j : S) : (volume : Measure ℝ).restrict (cell rk l j) =
    ENNReal.ofReal (l j) • Measure.map (cph rk l j) (volume.restrict (Set.Icc 0 1)) := by
  have hlj := hl j
  have hm : (volume : Measure ℝ) = ENNReal.ofReal (l j) • Measure.map (cph rk l j) volume := by
    have h1 : Measure.map (cph rk l j) (volume : Measure ℝ) =
        Measure.map (fun x => stt rk l j + x) (Measure.map (fun x => l j * x) volume) := by
      rw [Measure.map_map (measurable_const_add _) (measurable_const_mul _)]
      rfl
    rw [h1, Real.map_volume_mul_left hlj.ne', Measure.map_smul, map_add_left_eq_self, smul_smul,
      ← ENNReal.ofReal_mul hlj.le, abs_of_pos (inv_pos.mpr hlj), mul_inv_cancel₀ hlj.ne',
      ENNReal.ofReal_one, one_smul]
    exact (measurable_const_add _).aemeasurable
  have hpre : cph rk l j ⁻¹' cell rk l j = Set.Ico 0 1 := by
    ext t
    simp only [cph, cell, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  conv_lhs => rw [hm]
  rw [Measure.restrict_smul, Measure.restrict_map (measurable_cph j) (measurableSet_cell j), hpre]
  congr 2
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

/-- A bounded cell inside a measure that is Lebesgue measure there. -/
lemma restrict_cell {ν : Measure ℝ} (hl : ∀ i, 0 < l i) (j : S)
    (h : ν.restrict (cell rk l j) = (volume : Measure ℝ).restrict (cell rk l j)) :
    ν.restrict (cell rk l j) =
      ENNReal.ofReal (l j) • Measure.map (cph rk l j) (volume.restrict (Set.Icc 0 1)) :=
  h.trans (vol_cell hl j)

lemma nu_restrict {N : ℕ} {T : Set ℝ} (hT : MeasurableSet T) (h : T ⊆ Set.Ico 0 1) :
    (nu N).restrict T = (volume : Measure ℝ).restrict T := by
  have h1 : (∑ i ∈ range N, Measure.dirac (lam i)).restrict T = 0 := by
    rw [Measure.restrict_eq_zero, Measure.finsetSum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ hT]
    refine Set.indicator_of_notMem (fun h' => ?_) _
    have := (h h').2
    unfold lam at this
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [nu, Measure.restrict_add, h1, add_zero, Measure.restrict_restrict hT]
  have h2 : (T ∩ Set.Ioo 0 1 : Set ℝ) =ᵐ[volume] (T ∩ Set.Ico 0 1 : Set ℝ) :=
    ae_eq_set_inter (Eventually.of_forall fun _ => Iff.rfl) Ioo_ae_eq_Ico
  rw [Measure.restrict_congr_set h2, Set.inter_eq_left.mpr h]

lemma nu_atom {N i : ℕ} (hi : i < N) {l : Measure ℝ} [IsProbabilityMeasure l] :
    (nu N).restrict {lam i} = ENNReal.ofReal 1 • Measure.map (fun _ => lam i) l := by
  have h1 : (nu N) {lam i} = 1 := by
    rw [nu, Measure.add_apply, Measure.restrict_apply (measurableSet_singleton _),
      Measure.finsetSum_apply, Set.singleton_inter_eq_empty.mpr (lam_notMem i), measure_empty,
      zero_add, sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    · intro j _ hj
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      exact Set.indicator_of_notMem (fun h => hj (lam_injective h)) _
  rw [Measure.restrict_singleton, h1, Measure.map_const]
  simp

end LehmerLim
