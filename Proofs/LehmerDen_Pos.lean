import Proofs.LehmerDen_Jump

/-!
# Integrals over the positions of the letters

`SS` integrates a functional of densities over the positions of `n` letters. The letters are read in
decreasing order of position. The basic tool is the decomposition by the leftmost letter.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The letters in decreasing order of position: rank to index. -/
noncomputable def dsort {n : ℕ} (t : Fin n → ℝ) : Equiv.Perm (Fin n) := Tuple.sort fun i => -t i

lemma dsort_unique {n : ℕ} {t : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : StrictAnti (t ∘ σ)) : dsort t = σ := by
  have ht : Function.Injective t := by
    intro i j hij
    have := h.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
    simpa using this
  have h1 : StrictMono ((fun i => -t i) ∘ σ) := fun i j hij => neg_lt_neg (h hij)
  have := Tuple.unique_monotone (f := fun i => -t i) h1.monotone
    (Tuple.monotone_sort fun i => -t i)
  refine Equiv.ext fun i => ?_
  have h2 := congrFun this i
  simp only [Function.comp_apply, neg_inj] at h2
  exact (ht h2).symm

lemma dsort_strictAnti {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) :
    StrictAnti (t ∘ dsort t) := by
  have h : Monotone ((fun i => -t i) ∘ dsort t) := Tuple.monotone_sort _
  intro i j hij
  have h1 := h hij.le
  simp only [Function.comp_apply, neg_le_neg_iff] at h1 ⊢
  exact lt_of_le_of_ne h1 fun he => hij.ne' ((dsort t).injective (ht he))

/-- The leftmost letter comes first, then the other letters in their order. -/
lemma dsort_top {n : ℕ} {t : Fin (n + 1) → ℝ} (u : Fin (n + 1))
    (hinj : Function.Injective (t ∘ u.succAbove)) (hu : ∀ i, t (u.succAbove i) < t u) (i : Fin (n + 1)) :
    dsort t i = Fin.cases u (fun j => u.succAbove (dsort (t ∘ u.succAbove) j)) i := by
  let g : Fin (n + 1) → Fin (n + 1) :=
    fun i => Fin.cases u (fun j => u.succAbove (dsort (t ∘ u.succAbove) j)) i
  have hanti : StrictAnti (t ∘ g) := by
    intro a b hab
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b =>
      induction a using Fin.cases with
      | zero => exact hu _
      | succ a => exact dsort_strictAnti hinj (Fin.succ_lt_succ_iff.mp hab)
  have hg : Function.Injective g := fun a b h => hanti.injective (congrArg t h)
  have := dsort_unique (t := t) (σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))
    hanti
  rw [this]; rfl

section

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (pos : ℝ → ℝ)

/-- The integrand of `SS`. -/
noncomputable def ssI {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin n → ℝ → ℂ) (χ : Fin n → ℝ → ℂ)
    (ζ : Fin n → ℝ) : ℂ :=
  open Classical in
  if Function.Injective (pos ∘ ζ) ∧ ∀ u, pos (ζ u) < Y then
    (∏ u, a u (ζ u)) * F n (fun i => χ (dsort (pos ∘ ζ) i)) else 0

/-- The integral over positions below `Y`. -/
noncomputable def SS {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin n → ℝ → ℂ) (χ : Fin n → ℝ → ℂ) : ℂ :=
  ∫ ζ, ssI pos Y F a χ ζ ∂(Measure.pi fun _ : Fin n => ν)

/-- Bounded measurable functions of the position. -/
def BP (a : ℝ → ℂ) : Prop := Measurable a ∧ ∃ B : ℝ, ∀ x, ‖a x‖ ≤ B

/-- Prefixing a density. -/
def dcons (φ : ℝ → ℂ) (F : DFun) : DFun := fun j χ => F (j + 1) (Fin.cons φ χ)

variable {pos}

lemma measurableSet_dsort {n : ℕ} (hpos : Measurable pos) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {ζ : Fin n → ℝ | Function.Injective (pos ∘ ζ) ∧ dsort (pos ∘ ζ) = σ} := by
  have : {ζ : Fin n → ℝ | Function.Injective (pos ∘ ζ) ∧ dsort (pos ∘ ζ) = σ} =
      ⋂ i, ⋂ j, {ζ | i < j → pos (ζ (σ j)) < pos (ζ (σ i))} := by
    ext ζ
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨h1, rfl⟩ i j hij
      exact dsort_strictAnti h1 hij
    · intro h
      have h' : StrictAnti ((pos ∘ ζ) ∘ σ) := fun i j hij => h i j hij
      refine ⟨fun i j hij => ?_, dsort_unique h'⟩
      have := h'.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      simpa using this
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i < j
  · simpa [hij] using measurableSet_lt (hpos.comp (measurable_pi_apply (σ j)))
      (hpos.comp (measurable_pi_apply (σ i)))
  · simp [hij]

lemma measurableSet_below {n : ℕ} (hpos : Measurable pos) (Y : ℝ) :
    MeasurableSet {ζ : Fin n → ℝ | ∀ u, pos (ζ u) < Y} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun u =>
    measurableSet_lt (hpos.comp (measurable_pi_apply u)) measurable_const

/-- The configurations below `Y` with a given order. -/
def ordSet (pos : ℝ → ℝ) {n : ℕ} (Y : ℝ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {ζ | (Function.Injective (pos ∘ ζ) ∧ dsort (pos ∘ ζ) = σ) ∧ ∀ u, pos (ζ u) < Y}

lemma measurableSet_ordSet {n : ℕ} (hpos : Measurable pos) (Y : ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (ordSet pos Y σ) :=
  (measurableSet_dsort hpos σ).inter (measurableSet_below hpos Y)

/-- The integrand as a finite sum over the orders. -/
lemma ssI_eq_sum {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin n → ℝ → ℂ) (χ : Fin n → ℝ → ℂ)
    (ζ : Fin n → ℝ) : ssI pos Y F a χ ζ = ∑ σ : Equiv.Perm (Fin n),
      F n (χ ∘ σ) * (ordSet pos Y σ).indicator (fun ζ => ∏ u, a u (ζ u)) ζ := by
  classical
  unfold ssI
  by_cases h : Function.Injective (pos ∘ ζ) ∧ ∀ u, pos (ζ u) < Y
  · rw [if_pos h, sum_eq_single (dsort (pos ∘ ζ))]
    · rw [Set.indicator_of_mem (show ζ ∈ ordSet pos Y _ from ⟨⟨h.1, rfl⟩, h.2⟩), mul_comm]; rfl
    · intro σ _ hσ
      rw [Set.indicator_of_notMem (fun hm : ζ ∈ ordSet pos Y σ => hσ hm.1.2.symm), mul_zero]
    · simp
  · rw [if_neg h, sum_eq_zero]
    intro σ _
    rw [Set.indicator_of_notMem (fun hm : ζ ∈ ordSet pos Y σ => h ⟨hm.1.1, hm.2⟩), mul_zero]

lemma integrable_prod_slots {n : ℕ} {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u)) :
    Integrable (fun ζ : Fin n → ℝ => ∏ u, a u (ζ u)) (Measure.pi fun _ : Fin n => ν) := by
  choose hm B hB using ha
  refine Integrable.of_bound (C := ∏ u, B u) (Measurable.aestronglyMeasurable
    (Finset.measurable_prod _ fun u _ => (hm u).comp (measurable_pi_apply u)))
    (Filter.Eventually.of_forall fun ζ => ?_)
  rw [norm_prod]
  gcongr with u
  exact hB u _

lemma integrable_ssI {n : ℕ} (hpos : Measurable pos) (Y : ℝ) (F : DFun) {a : Fin n → ℝ → ℂ}
    (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ) :
    Integrable (ssI pos Y F a χ) (Measure.pi fun _ : Fin n => ν) := by
  rw [show ssI pos Y F a χ = _ from funext (ssI_eq_sum Y F a χ)]
  exact integrable_finsetSum _ fun σ _ => Integrable.const_mul
    ((integrable_prod_slots ν ha).indicator (measurableSet_ordSet hpos Y σ)) _

/-- The configurations whose leftmost letter is `u`. -/
def topSet (pos : ℝ → ℝ) {n : ℕ} (u : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {ζ | ∀ i, pos (ζ (u.succAbove i)) < pos (ζ u)}

/-- The integrand on the configurations whose leftmost letter is `u`. -/
lemma ssI_top {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin (n + 1) → ℝ → ℂ) (χ : Fin (n + 1) → ℝ → ℂ)
    (u : Fin (n + 1)) (ζ : Fin (n + 1) → ℝ) :
    (topSet pos u).indicator
        (ssI pos Y F a χ) ζ =
      if pos (ζ u) < Y then a u (ζ u) * ssI pos (pos (ζ u)) (dcons (χ u) F)
        (fun i => a (u.succAbove i)) (fun i => χ (u.succAbove i)) (fun i => ζ (u.succAbove i))
      else 0 := by
  classical
  by_cases hY : pos (ζ u) < Y
  swap
  · rw [if_neg hY]
    refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
    unfold ssI
    rw [if_neg fun h => hY (h.2 u)]
  rw [if_pos hY]
  by_cases hu : ∀ i, pos (ζ (u.succAbove i)) < pos (ζ u)
  swap
  · rw [Set.indicator_of_notMem (show ζ ∉ topSet pos u from hu)]
    unfold ssI
    rw [if_neg fun h => hu h.2, mul_zero]
  rw [Set.indicator_of_mem (show ζ ∈ topSet pos u from hu)]
  have hiff : Function.Injective (pos ∘ ζ) ↔
      Function.Injective (pos ∘ fun i => ζ (u.succAbove i)) := by
    constructor
    · exact fun h => h.comp Fin.succAbove_right_injective
    · intro h i j hij
      rcases Fin.eq_self_or_eq_succAbove u i with hi | ⟨i, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove u j with hj | ⟨j, rfl⟩
      · exact hi.trans hj.symm
      · rw [hi] at hij; exact absurd hij (hu j).ne'
      · rw [hj] at hij; exact absurd hij (hu i).ne
      · exact congrArg _ (h hij)
  unfold ssI
  by_cases hi : Function.Injective (pos ∘ fun i => ζ (u.succAbove i))
  · have hall : ∀ v, pos (ζ v) < Y := by
      intro v
      rcases Fin.eq_self_or_eq_succAbove u v with rfl | ⟨v, rfl⟩
      · exact hY
      · exact (hu v).trans hY
    rw [if_pos ⟨hiff.mpr hi, hall⟩, if_pos ⟨hi, hu⟩, Fin.prod_univ_succAbove _ u, mul_assoc]
    congr 2
    unfold dcons
    congr 1
    funext i
    rw [dsort_top u (t := pos ∘ ζ) hi hu i]
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  · rw [if_neg fun h => hi (hiff.mp h.1), if_neg fun h => hi h.1, mul_zero]

lemma ssI_eq_sum_top {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin (n + 1) → ℝ → ℂ)
    (χ : Fin (n + 1) → ℝ → ℂ) (ζ : Fin (n + 1) → ℝ) :
    ssI pos Y F a χ ζ = ∑ u : Fin (n + 1),
      (topSet pos u).indicator
        (ssI pos Y F a χ) ζ := by
  classical
  by_cases h : Function.Injective (pos ∘ ζ)
  swap
  · have h0 : ssI pos Y F a χ ζ = 0 := by unfold ssI; rw [if_neg fun h' => h h'.1]
    rw [h0, sum_eq_zero]
    exact fun u _ => Set.indicator_apply_eq_zero.mpr fun _ => h0
  obtain ⟨u, hu⟩ := Finite.exists_max (pos ∘ ζ)
  have hu' : ∀ i, pos (ζ (u.succAbove i)) < pos (ζ u) := fun i =>
    lt_of_le_of_ne (hu _) fun he => Fin.succAbove_ne u i (h he)
  rw [sum_eq_single u, Set.indicator_of_mem (show ζ ∈ topSet pos u from hu')]
  · intro v _ hv
    refine Set.indicator_of_notMem (fun hm => ?_) _
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := u) (y := v) hv.symm
    have := hm i
    rw [hi] at this
    exact absurd (hu v) (not_le.mpr this)
  · simp

/-- The decomposition by the leftmost letter. -/
theorem SS_succ [SigmaFinite ν] {n : ℕ} (hpos : Measurable pos) (Y : ℝ) (F : DFun)
    {a : Fin (n + 1) → ℝ → ℂ} (ha : ∀ u, BP (a u)) (χ : Fin (n + 1) → ℝ → ℂ) :
    SS ν pos Y F a χ = ∑ u : Fin (n + 1), ∫ x, (if pos x < Y then a u x *
      SS ν pos (pos x) (dcons (χ u) F) (fun i => a (u.succAbove i)) (fun i => χ (u.succAbove i))
        else 0) ∂ν := by
  have hS : ∀ u : Fin (n + 1),
      MeasurableSet (topSet pos u) := by
    intro u
    rw [topSet, Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (hpos.comp (measurable_pi_apply _))
      (hpos.comp (measurable_pi_apply _))
  have hint := fun u => (integrable_ssI ν hpos Y F ha χ).indicator (hS u)
  unfold SS
  rw [show ssI pos Y F a χ = _ from funext (ssI_eq_sum_top Y F a χ),
    integral_finsetSum _ fun u _ => hint u]
  refine sum_congr rfl fun u _ => ?_
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) u
  let G : ℝ × (Fin n → ℝ) → ℂ := fun p => if pos p.1 < Y then a u p.1 *
    ssI pos (pos p.1) (dcons (χ u) F) (fun i => a (u.succAbove i)) (fun i => χ (u.succAbove i)) p.2
      else 0
  have hG : ((topSet pos u).indicator
      (ssI pos Y F a χ)) = G ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) u := by
    funext ζ
    exact ssI_top Y F a χ u ζ
  have hGi : Integrable G (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _), ← hG]
    exact hint u
  rw [hG]
  refine (hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) G).trans ?_
  rw [integral_prod _ hGi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : pos x < Y
  · simp only [G, if_pos h, integral_const_mul]
  · simp only [G, if_neg h, integral_zero]

lemma measurable_SS {n : ℕ} (hpos : Measurable pos) (F : DFun) {a : Fin n → ℝ → ℂ}
    (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ) :
    StronglyMeasurable fun Y => SS ν pos Y F a χ := by
  unfold SS
  refine StronglyMeasurable.integral_prod_right
    (f := fun (Y : ℝ) (ζ : Fin n → ℝ) => ssI pos Y F a χ ζ) (Measurable.stronglyMeasurable ?_)
  have h : (Function.uncurry fun (Y : ℝ) (ζ : Fin n → ℝ) => ssI pos Y F a χ ζ) =
      fun q : ℝ × (Fin n → ℝ) => ∑ σ : Equiv.Perm (Fin n), F n (χ ∘ σ) *
        {q : ℝ × (Fin n → ℝ) | q.2 ∈ ordSet pos q.1 σ}.indicator (fun q => ∏ u, a u (q.2 u)) q :=
    funext fun q => ssI_eq_sum q.1 F a χ q.2
  rw [h]
  refine Finset.measurable_sum _ fun σ _ => Measurable.const_mul (Measurable.indicator
    (Finset.measurable_prod _ fun u _ => (ha u).1.comp
      ((measurable_pi_apply u).comp measurable_snd)) ?_) _
  have h1 : MeasurableSet ((Prod.snd : ℝ × (Fin n → ℝ) → Fin n → ℝ) ⁻¹'
      {ζ | Function.Injective (pos ∘ ζ) ∧ dsort (pos ∘ ζ) = σ}) :=
    measurable_snd (measurableSet_dsort hpos σ)
  refine MeasurableSet.inter (s₂ :={q : ℝ × (Fin n → ℝ) | ∀ u, pos (q.2 u) < q.1}) h1 ?_
  rw [show {q : ℝ × (Fin n → ℝ) | ∀ u, pos (q.2 u) < q.1} = ⋂ u, {q | pos (q.2 u) < q.1} by
    ext; simp]
  exact MeasurableSet.iInter fun u => measurableSet_lt
    (hpos.comp ((measurable_pi_apply u).comp measurable_snd)) measurable_fst

lemma bounded_SS {n : ℕ} (F : DFun) {a : Fin n → ℝ → ℂ}
    (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ) : ∃ C : ℝ, ∀ Y, ‖SS ν pos Y F a χ‖ ≤ C := by
  choose hm B hB using ha
  refine ⟨((∏ u, B u) * ∑ σ : Equiv.Perm (Fin n), ‖F n (χ ∘ σ)‖) *
    (Measure.pi fun _ : Fin n => ν).real Set.univ, fun Y => ?_⟩
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ζ => ?_)
  have h1 : ‖∏ u, a u (ζ u)‖ ≤ ∏ u, B u := by
    rw [norm_prod]; gcongr with u; exact hB u _
  have h0 : 0 ≤ ∏ u, B u := (norm_nonneg _).trans h1
  unfold ssI
  split_ifs with h
  · rw [norm_mul]
    exact mul_le_mul h1 (single_le_sum (f := fun σ : Equiv.Perm (Fin n) => ‖F n (χ ∘ σ)‖)
      (fun _ _ => norm_nonneg _) (mem_univ (dsort (pos ∘ ζ)))) (norm_nonneg _) h0
  · rw [norm_zero]
    exact mul_nonneg h0 (sum_nonneg fun _ _ => norm_nonneg _)

lemma integrableOn_SS {n : ℕ} (hpos : Measurable pos) (F : DFun) {a : Fin n → ℝ → ℂ}
    (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ) (y t : ℝ) :
    IntegrableOn (fun Y => SS ν pos Y F a χ) (Set.Ioo y t) := by
  obtain ⟨C, hC⟩ := bounded_SS (pos := pos) ν F ha χ
  exact Measure.integrableOn_of_bounded (M := C) (by simp)
    (measurable_SS ν hpos F ha χ).aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma SS_zero (Y : ℝ) (F : DFun) (a : Fin 0 → ℝ → ℂ) (χ : Fin 0 → ℝ → ℂ) :
    SS ν pos Y F a χ = F 0 ![] := by
  have h : ∀ ζ : Fin 0 → ℝ, ssI pos Y F a χ ζ = F 0 ![] := fun ζ => by
    unfold ssI
    rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩, Fin.prod_univ_zero, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)
  unfold SS
  simp [h, Measure.real, Measure.pi_univ]

/-- `SS` depends on the position functions only below the cut. -/
lemma SS_congr {n : ℕ} (Y : ℝ) {F : DFun} {a a' : Fin n → ℝ → ℂ} (χ : Fin n → ℝ → ℂ)
    (h : ∀ u x, pos x < Y → a u x = a' u x) : SS ν pos Y F a χ = SS ν pos Y F a' χ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  unfold ssI
  split_ifs with hc
  · rw [prod_congr rfl fun u _ => h u _ (hc.2 u)]
  · rfl

/-- `SS` for a combination of functionals. -/
lemma SS_functional {ι : Type*} (s : Finset ι) {n : ℕ} (hpos : Measurable pos) (Y : ℝ)
    {F : DFun} (G : ι → DFun) {a : Fin n → ℝ → ℂ} (ha : ∀ u, BP (a u)) (χ : Fin n → ℝ → ℂ)
    (χ' : ι → Fin n → ℝ → ℂ) (b : ι → ℂ)
    (h : ∀ σ : Equiv.Perm (Fin n), F n (χ ∘ σ) = ∑ i ∈ s, b i * G i n (χ' i ∘ σ)) :
    SS ν pos Y F a χ = ∑ i ∈ s, b i * SS ν pos Y (G i) a (χ' i) := by
  unfold SS
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (integrable_ssI ν hpos Y (G i) ha (χ' i)).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hc : Function.Injective (pos ∘ ζ) ∧ ∀ u, pos (ζ u) < Y
  swap
  · simp only [ssI, if_neg hc, mul_zero, sum_const_zero]
  · simp only [ssI, if_pos hc]
    refine (congrArg _ (h (dsort (pos ∘ ζ)))).trans ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Function.comp_def]; ring

/-- Scaling of one position function. -/
lemma SS_smul_slot {n : ℕ} (Y : ℝ) (F : DFun) (a : Fin n → ℝ → ℂ) (χ : Fin n → ℝ → ℂ)
    (u : Fin n) (b : ℂ) :
    SS ν pos Y F (Function.update a u fun x => b * a u x) χ = b * SS ν pos Y F a χ := by
  unfold SS
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hc : Function.Injective (pos ∘ ζ) ∧ ∀ u, pos (ζ u) < Y
  swap
  · simp only [ssI, if_neg hc, mul_zero]
  · simp only [ssI, if_pos hc]
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ (fun v => a v (ζ v)) (mem_univ u),
      Function.update_self]
    have : ∏ v ∈ univ.erase u, Function.update a u (fun x => b * a u x) v (ζ v) =
        ∏ v ∈ univ.erase u, a v (ζ v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [this]
    ring

end

end LehmerLim
