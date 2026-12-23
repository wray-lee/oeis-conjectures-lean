import Proofs.LehmerDen_Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Jump formula, invariance, and oscillatory limits for `Tc`

We prove the jump formula for `Tc` with a derivative density `-deriv H`, the antisymmetry
of `Mg`, the invariance identity `∑ q, Tc c (update χ q (opA ξ (χ q))) = 0`, and oscillatory
limits as the frequency `|M n| → ∞`.
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

lemma ordOf_eq_of_lt_iff {k : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : Fin k → α} {g : Fin k → β} (h : ∀ i j, f i < f j ↔ g i < g j) :
    ordOf f = ordOf g := by
  have heq : ∀ i j, f i = f j ↔ g i = g j := fun i j => by
    constructor
    · intro hij
      exact le_antisymm (not_lt.mp fun hlt => (h j i).mpr hlt |>.ne hij.symm)
        (not_lt.mp fun hlt => (h i j).mpr hlt |>.ne hij)
    · intro hij
      exact le_antisymm (not_lt.mp fun hlt => (h j i).mp hlt |>.ne hij.symm)
        (not_lt.mp fun hlt => (h i j).mp hlt |>.ne hij)
  have hs : Tuple.sort f = Tuple.sort g := by
    symm
    refine Tuple.eq_sort_iff.mpr ?_
    obtain ⟨hm, hst⟩ := Tuple.eq_sort_iff.mp (rfl : Tuple.sort g = Tuple.sort g)
    refine ⟨fun a b hab => ?_, fun a b hab hf => hst hab ((heq _ _).mp hf)⟩
    exact not_lt.mp fun hlt => (hm hab).not_gt ((h _ _).mp hlt)
  simp [ordOf, hs]

lemma ordAdj_swap {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {w : Fin k → ℝ}
    (hw : Function.Injective w) (t : ℤ) :
    ordAdj p q t (w ∘ Equiv.swap p q) = ordAdj q p (-t) w := by
  apply ordOf_eq_of_lt_iff
  intro i j
  simp only [Function.comp_apply]
  by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hi' : i = q <;> by_cases hj' : j = q <;>
    subst_vars <;>
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne,
      Prod.Lex.toLex_lt_toLex, hw.eq_iff, hpq.symm, *] <;> tauto

lemma volume_preserving_swap {k : ℕ} (p q : Fin k) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q))
      volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q)

lemma ae_injective_cube (k : ℕ) :
    ∀ᵐ w ∂(volume.restrict (cube k)), Function.Injective w := by
  have hpair : ∀ i j : Fin k, i ≠ j → volume {w : Fin k → ℝ | w i = w j} = 0 := by
    intro i j hij
    rcases k with _ | n
    · exact Fin.elim0 i
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    obtain ⟨j', hj'⟩ : ∃ j' : Fin n, i.succAbove j' = j := Fin.exists_succAbove_eq hij.symm
    have hmeas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j'} := by
      have h1 : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 - p.2 j') :=
        measurable_fst.sub ((measurable_pi_apply j').comp measurable_snd)
      convert h1 (measurableSet_singleton 0) using 1
      ext p; simp [sub_eq_zero]
    have hpre : {w : Fin (n + 1) → ℝ | w i = w j} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) ⁻¹'
          {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j'} := by
      ext w; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply, hj']
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm hmeas]
    have h0 : ∀ y : Fin n → ℝ, volume {x : ℝ | x = y j'} = 0 := fun y => by
      change volume ({y j'} : Set ℝ) = 0; simp
    simp [Set.preimage]
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {w : Fin k → ℝ | w i = w j})
    (fun w hw => ?_) ?_
  · simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hw
    obtain ⟨i, j, hij, hne⟩ := hw
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, hij⟩⟩⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hne =>
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (hpair i j hne).le)

lemma measurableSet_cube (k : ℕ) : MeasurableSet (cube k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_cube (k : ℕ) : IsCompact (cube k) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma mem_cube {k : ℕ} {w : Fin k → ℝ} : w ∈ cube k ↔ ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [cube, Set.mem_univ_pi]

lemma update_mem_cube {k : ℕ} {w : Fin k → ℝ} (hw : w ∈ cube k) (q : Fin k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Function.update w q t ∈ cube k := by
  rw [mem_cube] at hw ⊢
  intro i
  rcases eq_or_ne i q with rfl | h
  · simpa using ht
  · simpa [h] using hw i

/-- Bounded measurable functions on the cube. -/
def BM {k : ℕ} (F : (Fin k → ℝ) → ℂ) : Prop :=
  Measurable F ∧ ∃ B : ℝ, ∀ w ∈ cube k, ‖F w‖ ≤ B

lemma BM.mul {k : ℕ} {F G : (Fin k → ℝ) → ℂ} (hF : BM F) (hG : BM G) :
    BM fun w => F w * G w := by
  obtain ⟨hF, B, hB⟩ := hF
  obtain ⟨hG, C, hC⟩ := hG
  refine ⟨hF.mul hG, B * C, fun w hw => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB w hw) (hC w hw) (norm_nonneg _) ((norm_nonneg _).trans (hB w hw))

lemma BM.sub {k : ℕ} {F G : (Fin k → ℝ) → ℂ} (hF : BM F) (hG : BM G) :
    BM fun w => F w - G w := by
  obtain ⟨hF, B, hB⟩ := hF
  obtain ⟨hG, C, hC⟩ := hG
  exact ⟨hF.sub hG, B + C, fun w hw => (norm_sub_le _ _).trans (add_le_add (hB w hw) (hC w hw))⟩

lemma BM.of_continuous {k : ℕ} {F : (Fin k → ℝ) → ℂ} (hF : Continuous F) : BM F :=
  ⟨hF.measurable, (isCompact_cube k).exists_bound_of_continuousOn hF.continuousOn⟩

lemma BM.integrableOn {k : ℕ} {F : (Fin k → ℝ) → ℂ} (hF : BM F) :
    IntegrableOn F (cube k) := by
  obtain ⟨hF, B, hB⟩ := hF
  exact Measure.integrableOn_of_bounded (isCompact_cube k).measure_lt_top.ne
    hF.aestronglyMeasurable (M := B)
    ((ae_restrict_iff' (measurableSet_cube k)).mpr (Eventually.of_forall hB))

/-- A function of the order of finitely many quantities is bounded and measurable. -/
private lemma BM.ordOf {k : ℕ} {α : Type*} [LinearOrder α] (c : Equiv.Perm (Fin k) → ℂ)
    (g : (Fin k → ℝ) → Fin k → α) (hg : ∀ i j, MeasurableSet {w | g w i < g w j}) :
    BM fun w => c (ordOf (g w)) := by
  classical
  refine ⟨?_, ∑ σ, ‖c σ‖, fun w _ =>
    single_le_sum (f := fun σ => ‖c σ‖) (fun _ _ => norm_nonneg _) (mem_univ (LehmerLim.ordOf (g w)))⟩
  let r : (Fin k → ℝ) → Fin k → Fin k → Prop := fun w i j => g w i < g w j
  have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    measurableSet_setOf.mp (hg i j)
  have hf : Function.FactorsThrough (fun w => c (LehmerLim.ordOf (g w))) r := fun w w' h => by
    have := ordOf_eq_of_lt_iff (f := g w) (g := g w') fun i j => iff_of_eq (congrFun (congrFun h i) j)
    simp only [this]
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff _).mp hf
  rw [he]
  exact (Measurable.of_discrete (f := e)).comp hr

lemma BM_ord {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) : BM fun w => c (ordOf w) :=
  BM.ordOf c (fun w => w) fun i j => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma BM_ordAdj {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (t : ℤ) :
    BM fun w => c (ordAdj p q t w) := by
  refine BM.ordOf c (fun w i => if i = q then toLex (w p, t) else toLex (w i, (0 : ℤ))) fun i j => ?_
  have key : ∀ (a b : Fin k) (s s' : ℤ),
      MeasurableSet {w : Fin k → ℝ | toLex (w a, s) < toLex (w b, s')} := by
    intro a b s s'
    simp only [Prod.Lex.toLex_lt_toLex]
    exact (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)).union
      ((measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).inter
        (MeasurableSet.const _))
  by_cases hi : i = q <;> by_cases hj : j = q <;> simp only [hi, hj, if_true, if_false] <;>
    exact key _ _ _ _

/-- The value of `c` with `q` moved below all other letters. -/
noncomputable def botC {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) (w : Fin k → ℝ) : ℂ :=
  c (ordOf fun i => if i = q then (⊥ : WithBot ℝ) else (w i : WithBot ℝ))

lemma BM_botC {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) : BM (botC c q) := by
  refine BM.ordOf c (fun w i => if i = q then (⊥ : WithBot ℝ) else (w i : WithBot ℝ)) fun i j => ?_
  by_cases hi : i = q <;> by_cases hj : j = q <;> simp only [hi, hj, if_true, if_false]
  · exact MeasurableSet.const _
  · simp
  · simp
  · simp only [WithBot.coe_lt_coe]
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- Integrating out one coordinate, which is kept as a dummy. -/
lemma integral_cube_update {k : ℕ} (q : Fin k) {F : (Fin k → ℝ) → ℂ}
    (hF : IntegrableOn F (cube k)) :
    ∫ w in cube k, F w = ∫ w in cube k, ∫ t in Set.Icc (0 : ℝ) 1, F (Function.update w q t) := by
  rcases k with _ | n
  · exact Fin.elim0 q
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 1) with hμ
  have hcube : (volume : Measure (Fin (n + 1) → ℝ)).restrict (cube (n + 1)) =
      Measure.pi fun _ => μ := by
    rw [volume_pi, cube, Measure.restrict_pi_pi]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) q
  have hinv := hmp.symm
  have happ : ∀ z : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) q).symm z = q.insertNth z.1 z.2 :=
    fun z => rfl
  have hF' := hF
  rw [IntegrableOn, hcube] at hF'
  have hFi := (hinv.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF'
  rw [hcube, ← hinv.integral_comp' F, ← hinv.integral_comp'
    (fun w => ∫ t in Set.Icc (0 : ℝ) 1, F (Function.update w q t))]
  simp only [happ, Fin.update_insertNth]
  rw [integral_prod_symm _ (by simpa only [Function.comp_def, happ] using hFi)]
  rw [integral_fun_snd (μ := μ) (f := fun y : Fin n → ℝ => ∫ t in Set.Icc (0 : ℝ) 1, F (q.insertNth t y))]
  have h1 : μ.real Set.univ = 1 := by simp [hμ, Measure.real]
  rw [h1, one_smul]

lemma continuous_ch (ξ : ℤ) : Continuous (ch ξ) := by unfold ch; fun_prop

lemma norm_ch (ξ : ℤ) (x : ℝ) : ‖ch ξ x‖ = 1 := by
  rw [ch, show -(2 * Real.pi * Complex.I * ξ) * (x : ℂ) = ((-(2 * Real.pi * ξ * x) : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ch_zero (ξ : ℤ) : ch ξ 0 = 1 := by simp [ch]

lemma ch_one (ξ : ℤ) : ch ξ 1 = 1 := by
  rw [ch, Complex.exp_eq_one_iff]
  exact ⟨-ξ, by push_cast; ring⟩

lemma ch_mul (a b : ℤ) (x : ℝ) : ch a x * ch b x = ch (a + b) x := by
  rw [ch, ch, ch, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma riemann_lebesgue (φ : ℝ → ℂ) {M : ℕ → ℤ}
    (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => ∫ t in Set.Icc (0 : ℝ) 1, φ t * ch (M n) t) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => (M n : ℝ)) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_intCast_atTop_atTop.comp hM).congr fun n => ?_
    simp [Real.norm_eq_abs]
  refine ((Real.tendsto_integral_exp_smul_cocompact ((Set.Icc (0 : ℝ) 1).indicator φ)).comp
    hc).congr fun n => ?_
  rw [Function.comp_apply, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, ch]
    congr 2; push_cast; ring
  · simp [Set.indicator_of_notMem ht]

/-- A character of high frequency in one coordinate kills the integral, uniformly in bounded
factors that do not involve this coordinate. -/
lemma osc_gen {k : ℕ} (p : Fin k) {K : (Fin k → ℝ) → ℂ} (hK : BM K)
    {R : ℕ → (Fin k → ℝ) → ℂ} (hR : ∀ n, Measurable (R n)) {B' : ℝ}
    (hB' : ∀ n, ∀ w ∈ cube k, ‖R n w‖ ≤ B')
    (hind : ∀ n w t, R n (Function.update w p t) = R n w)
    {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => ∫ w in cube k, K w * ch (M n) (w p) * R n w) atTop (𝓝 0) := by
  have hKB := hK
  obtain ⟨hKm, B, hB⟩ := hK
  have hchm : ∀ n, BM fun w : Fin k → ℝ => ch (M n) (w p) := fun n =>
    BM.of_continuous ((continuous_ch _).comp (continuous_apply p))
  have hFB : ∀ n, BM fun w => K w * ch (M n) (w p) * R n w := fun n =>
    (hKB.mul (hchm n)).mul ⟨hR n, B', hB' n⟩
  have h1 : ∀ n, ∫ w in cube k, K w * ch (M n) (w p) * R n w =
      ∫ w in cube k, (∫ t in Set.Icc (0 : ℝ) 1, K (Function.update w p t) * ch (M n) t) * R n w := by
    intro n
    rw [integral_cube_update p (hFB n).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hind, Function.update_self]
    exact integral_mul_const _ _
  simp only [h1]
  have hzero : (0 : ℂ) = ∫ w in cube k, (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ => B * B') (fun n => ?_) ?_ (fun n => ?_) ?_
  · refine (Measurable.mul ?_ (hR n)).aestronglyMeasurable
    have hm : Measurable fun z : (Fin k → ℝ) × ℝ => K (Function.update z.1 p z.2) * ch (M n) z.2 :=
      (hKm.comp measurable_update').mul ((continuous_ch _).measurable.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right').measurable
  · exact integrableOn_const (isCompact_cube k).measure_lt_top.ne
  · refine (ae_restrict_iff' (measurableSet_cube k)).mpr (Eventually.of_forall fun w hw => ?_)
    have h2 : ‖∫ t in Set.Icc (0 : ℝ) 1, K (Function.update w p t) * ch (M n) t‖ ≤ B := by
      refine (norm_setIntegral_le_of_norm_le_const (C := B) (by simp) fun t ht => ?_).trans (by simp)
      rw [norm_mul, norm_ch, mul_one]
      exact hB _ (update_mem_cube hw p ht)
    rw [norm_mul]
    exact mul_le_mul h2 (hB' n w hw) (norm_nonneg _) ((norm_nonneg _).trans h2)
  · refine (ae_restrict_iff' (measurableSet_cube k)).mpr (Eventually.of_forall fun w hw => ?_)
    have h3 := (riemann_lebesgue (fun t => K (Function.update w p t)) hM).norm.mul_const B'
    rw [norm_zero, zero_mul] at h3
    refine squeeze_zero_norm (fun n => ?_) h3
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB' n w hw) (norm_nonneg _)

/-- The value of `c` at the order of `w`, as a step function of the coordinate `w q`. -/
lemma step_repr {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) {w : Fin k → ℝ}
    (hw : Function.Injective w) :
    c (ordOf w) = botC c q w + ∑ v ∈ univ \ {q},
      (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) * (if w v < w q then 1 else 0) := by
  classical
  let rk : Fin k → ℕ := fun j => #{u ∈ univ \ {q} | w u < w j}
  have hrk : ∀ i j, i ≠ q → (w i < w j ↔ rk i < rk j) := by
    intro i j hi
    constructor
    · intro h
      refine card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.trans h⟩
      · have : i ∈ ({u ∈ univ \ {q} | w u < w i} : Finset (Fin k)) :=
          hsub (by simp [hi, h])
        simp at this
    · intro h
      by_contra hle
      refine absurd (card_le_card fun u hu => ?_) (not_le.mpr h)
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans_le (not_lt.mp hle)⟩
  let D : ℕ → ℂ := fun r => c (ordOf fun i => if i = q then 2 * r else 2 * rk i + 1)
  have hD : ∀ {α : Type} [LinearOrder α] (g : Fin k → α) (r : ℕ),
      (∀ i j, i ≠ q → j ≠ q → (g i < g j ↔ w i < w j)) → (∀ i, i ≠ q → (g i < g q ↔ rk i < r)) →
      (∀ i, i ≠ q → g i ≠ g q) → c (ordOf g) = D r := by
    intro α _ g r h1 h2 h3
    refine congrArg c (ordOf_eq_of_lt_iff fun i j => ?_)
    by_cases hi : i = q <;> by_cases hj : j = q
    · subst hi; subst hj; simp
    · subst hi
      have h4 := h2 j hj
      have h5 : g i < g j ↔ ¬ g j < g i := ⟨fun h => h.le.not_gt, fun h =>
        lt_of_le_of_ne (not_lt.mp h) (h3 j hj).symm⟩
      rw [h5, h4]; simp only [if_true, hj, if_false]; omega
    · subst hj; rw [h2 i hi]; simp only [if_true, hi, if_false]; omega
    · rw [h1 i j hi hj, hrk i j hi]; simp only [hi, hj, if_false]; omega
  have e0 : c (ordOf w) = D (rk q) :=
    hD w _ (fun _ _ _ _ => Iff.rfl) (fun i hi => hrk i q hi) fun i hi => hw.ne hi
  have eb : botC c q w = D 0 := by
    refine hD _ _ (fun i j hi hj => ?_) (fun i hi => ?_) fun i hi => ?_ <;> simp [*]
  have e1 : ∀ v, v ≠ q → c (ordAdj v q 1 w) = D (rk v + 1) := by
    intro v hv
    refine hD _ _ (fun i j hi hj => ?_) (fun i hi => ?_) fun i hi => ?_
    · simp [hi, hj, Prod.Lex.toLex_lt_toLex]
    · have h6 : w i < w v ∨ w i = w v ↔ ¬ rk v < rk i := by
        rw [← hrk v i hv, not_lt, le_iff_lt_or_eq]
      simp only [hi, if_true, if_false, Prod.Lex.toLex_lt_toLex]
      simp only [show (0 : ℤ) < 1 by norm_num, and_true, h6]; omega
    · simp [hi]
  have e2 : ∀ v, v ≠ q → c (ordAdj v q (-1) w) = D (rk v) := by
    intro v hv
    refine hD _ _ (fun i j hi hj => ?_) (fun i hi => ?_) fun i hi => ?_
    · simp [hi, hj, Prod.Lex.toLex_lt_toLex]
    · simp [hi, Prod.Lex.toLex_lt_toLex, hrk i v hi]
    · simp [hi]
  rw [e0, eb]
  have hS : ∑ v ∈ univ \ {q}, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
      (if w v < w q then 1 else 0) = ∑ v ∈ univ \ {q} with w v < w q, (D (rk v + 1) - D (rk v)) := by
    rw [sum_filter]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≠ q := by simpa using hv
    rw [e1 v hv', e2 v hv']; split_ifs <;> simp
  have hinj : Set.InjOn rk (({v ∈ univ \ {q} | w v < w q} : Finset (Fin k)) : Set (Fin k)) := by
    intro a ha b hb hab
    have ha' : a ≠ q := by simp at ha; exact ha.1
    have hb' : b ≠ q := by simp at hb; exact hb.1
    by_contra hne
    rcases lt_or_gt_of_ne (hw.ne hne) with h | h
    · exact absurd hab ((hrk a b ha').mp h).ne
    · exact absurd hab ((hrk b a hb').mp h).ne'
  have himg : image rk {v ∈ univ \ {q} | w v < w q} = range (rk q) := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
      rw [mem_filter] at hv
      exact mem_range.mpr ((hrk v q (by simpa using hv.1)).mp hv.2)
    · rw [card_image_of_injOn hinj, card_range]
  rw [hS, ← sum_image (f := fun r => D (r + 1) - D r) hinj, himg, sum_range_sub]
  ring

lemma prod_split {k : ℕ} {v q : Fin k} (hv : v ≠ q) (F : Fin k → ℂ) :
    ∏ i ∈ univ \ {q}, F i = F v * ∏ i ∈ univ \ {v, q}, F i := by
  rw [← mul_prod_erase _ _ (show v ∈ univ \ {q} by simp [hv])]
  congr 2
  ext i; simp

lemma Tc_update {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) (φ : ℝ → ℂ)
    (χ : Fin k → ℝ → ℂ) :
    Tc c (Function.update χ q φ) =
      ∫ w in cube k, c (ordOf w) * φ (w q) * ∏ i ∈ univ \ {q}, χ i (w i) := by
  unfold Tc
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have : ∏ i, Function.update χ q φ i (w i) = φ (w q) * ∏ i ∈ univ \ {q}, χ i (w i) := by
    rw [← mul_prod_erase univ _ (mem_univ q), Function.update_self]
    congr 1
    refine prod_congr (by ext; simp) fun i hi => ?_
    rw [Function.update_of_ne (by simpa using hi)]
  simp only [this]; ring

lemma integral_step {H : ℝ → ℂ} (hH : ContDiff ℝ 1 H) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, (if a < t then 1 else 0) * -deriv H t = H a - H 1 := by
  have h1 : ∀ t, (if a < t then (1 : ℂ) else 0) * -deriv H t =
      (Set.Ioi a).indicator (fun t => -deriv H t) t := by
    intro t; by_cases h : a < t <;> simp [h]
  simp only [h1]
  rw [setIntegral_indicator measurableSet_Ioi, show Set.Icc (0 : ℝ) 1 ∩ Set.Ioi a = Set.Ioc a 1 by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.1.trans h.1.le, h.2⟩, h.1⟩⟩,
    ← intervalIntegral.integral_of_le ha.2, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hH.differentiable (by norm_num)) t)
      ((hH.continuous_deriv le_rfl).intervalIntegrable _ _)]
  ring

/-- The jump formula with boundary terms. -/
private lemma Tc_deriv_gen {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) {H : ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i)) :
    Tc c (Function.update χ q (fun x => -deriv H x)) =
      (H 0 - H 1) * (∫ w in cube k, botC c q w * ∏ i ∈ univ \ {q}, χ i (w i)) +
      ∑ v ∈ univ \ {q}, ∫ w in cube k, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
        (H (w v) - H 1) * ∏ i ∈ univ \ {q}, χ i (w i) := by
  have hP : BM fun w : Fin k → ℝ => ∏ i ∈ univ \ {q}, χ i (w i) :=
    BM.of_continuous (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i))
  have hd : BM fun w : Fin k → ℝ => -deriv H (w q) :=
    BM.of_continuous ((hH.continuous_deriv le_rfl).comp (continuous_apply q)).neg
  have hJ : ∀ v, BM fun w => c (ordAdj v q 1 w) - c (ordAdj v q (-1) w) := fun v =>
    (BM_ordAdj c v q 1).sub (BM_ordAdj c v q (-1))
  have hind : ∀ v, BM fun w : Fin k → ℝ => (if w v < w q then (1 : ℂ) else 0) := fun v =>
    ⟨Measurable.ite (measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply q))
      measurable_const measurable_const, 1, fun w _ => by beta_reduce; split_ifs <;> simp⟩
  have hPu : ∀ (w : Fin k → ℝ) t, ∏ i ∈ univ \ {q}, χ i (Function.update w q t i) =
      ∏ i ∈ univ \ {q}, χ i (w i) := fun w t => prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]
  have hbu : ∀ (w : Fin k → ℝ) t, botC c q (Function.update w q t) = botC c q w := fun w t => by
    unfold botC; congr 2; funext i; by_cases hi : i = q <;> simp [hi]
  have hJu : ∀ v, v ≠ q → ∀ (s : ℤ) (w : Fin k → ℝ) t,
      ordAdj v q s (Function.update w q t) = ordAdj v q s w := fun v hv s w t => by
    unfold ordAdj; congr 1; funext i; by_cases hi : i = q <;> simp [hi, hv]
  rw [Tc_update]
  have hT0 := (BM_botC c q).mul (hd.mul hP)
  have hTv := fun v => ((hJ v).mul (hind v)).mul (hd.mul hP)
  have h1 : ∫ w in cube k, c (ordOf w) * -deriv H (w q) * ∏ i ∈ univ \ {q}, χ i (w i) =
      ∫ w in cube k, (botC c q w * (-deriv H (w q) * ∏ i ∈ univ \ {q}, χ i (w i)) +
        ∑ v ∈ univ \ {q}, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
          (if w v < w q then 1 else 0) * (-deriv H (w q) * ∏ i ∈ univ \ {q}, χ i (w i))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_cube k] with w hw
    rw [step_repr c q hw, ← sum_mul]; ring
  rw [h1, integral_add hT0.integrableOn (integrable_finsetSum _ fun v _ => (hTv v).integrableOn),
    integral_finsetSum _ fun v _ => (hTv v).integrableOn]
  congr 1
  · rw [integral_cube_update q hT0.integrableOn, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_cube k) fun w _ => ?_
    simp only [hbu, hPu, Function.update_self]
    have h2 : ∫ t in Set.Icc (0 : ℝ) 1, -deriv H t = H 0 - H 1 := by
      rw [← integral_step hH (a := 0) (by simp), integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [ht.1]
    rw [integral_const_mul, integral_mul_const, h2]; ring
  · refine sum_congr rfl fun v hv => ?_
    have hv' : v ≠ q := by simpa using hv
    rw [integral_cube_update q (hTv v).integrableOn]
    refine setIntegral_congr_fun (measurableSet_cube k) fun w hw => ?_
    simp only [hJu v hv', hPu, Function.update_self, Function.update_of_ne hv']
    have h3 := integral_step hH (mem_cube.mp hw v)
    calc ∫ t in Set.Icc (0 : ℝ) 1, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
          (if w v < t then 1 else 0) * (-deriv H t * ∏ i ∈ univ \ {q}, χ i (w i))
        = ∫ t in Set.Icc (0 : ℝ) 1, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
          (((if w v < t then 1 else 0) * -deriv H t) * ∏ i ∈ univ \ {q}, χ i (w i)) :=
          integral_congr_ae (Eventually.of_forall fun t => by ring)
      _ = _ := by rw [integral_const_mul, integral_mul_const, h3]; ring

theorem Mg_antisymm {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    (f : ℝ → ℂ) (χ : Fin k → ℝ → ℂ) :
    Mg c p q f χ = -Mg c q p f χ := by
  unfold Mg
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q)
  have he_apply : ∀ (w : Fin k → ℝ), e w = w ∘ Equiv.swap p q := fun w => by
    ext i
    change (Equiv.piCongrLeft (fun _ : Fin k => ℝ) (Equiv.swap p q) w) i = w (Equiv.swap p q i)
    rw [show i = (Equiv.swap p q) (Equiv.swap p q i) by simp]
    rw [Equiv.piCongrLeft_apply_apply]
    simp
  have hmp := volume_preserving_swap p q
  have hcube : e ⁻¹' cube k = cube k := by
    ext w; simp only [Set.mem_preimage, he_apply, cube, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (Equiv.swap p q i), fun h i => h _⟩
  have hswap := hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun w => (c (ordAdj p q (-1) w) - c (ordAdj p q 1 w)) * f (w p) *
      ∏ i ∈ univ \ {p, q}, χ i (w i))
    (cube k)
  rw [hcube] at hswap
  rw [← hswap, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_cube k] with w hw
  rw [he_apply w]
  rw [ordAdj_swap hpq hw (-1), ordAdj_swap hpq hw 1]
  simp only [neg_neg, Function.comp_apply, Equiv.swap_apply_left]
  have hprod : ∏ i ∈ univ \ {p, q}, χ i (w (Equiv.swap p q i)) =
      ∏ i ∈ univ \ {q, p}, χ i (w i) := by
    rw [Finset.pair_comm]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hi
    rw [Equiv.swap_apply_of_ne_of_ne hi.2 hi.1]
  rw [hprod]; ring

theorem Tc_neg_deriv {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (q : Fin k) {H : ℝ → ℂ}
    (hH : ContDiff ℝ 1 H) (h0 : H 0 = 0) (h1 : H 1 = 0)
    (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i)) :
    Tc c (Function.update χ q (fun x => -deriv H x)) =
      ∑ v ∈ univ \ {q}, Mg c q v (fun x => H x * χ v x) χ := by
  rw [Tc_deriv_gen c q hH χ hχ, h0, h1, sub_zero, zero_mul, zero_add]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ≠ q := by simpa using hv
  rw [Mg_antisymm c hv'.symm, Mg, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [prod_split hv' fun i => χ i (w i)]
  ring

lemma kap_contDiff (ξ : ℤ) : ContDiff ℝ 1 (kap ξ) := by
  unfold kap ch
  refine ContDiff.div_const (contDiff_const.sub ?_) _
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem sum_Tc_opA {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {ξ : ℤ} (hξ : ξ ≠ 0)
    (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, ContDiff ℝ 1 (χ i)) :
    ∑ q : Fin k, Tc c (Function.update χ q (opA ξ (χ q))) = 0 := by
  have h1 : ∀ q, Tc c (Function.update χ q (opA ξ (χ q))) =
      ∑ v, if v = q then 0 else Mg c q v (fun x => χ q x * kap ξ x * χ v x) χ := by
    intro q
    refine (Tc_neg_deriv c q (H := fun t => χ q t * kap ξ t) ((hχ q).mul (kap_contDiff ξ))
      (by simp [kap, ch_zero]) (by simp [kap, ch_one]) χ fun i => (hχ i).continuous).trans ?_
    rw [← sum_filter_add_sum_filter_not univ (· = q)]
    rw [sum_eq_zero fun v hv => if_pos (mem_filter.mp hv).2, zero_add]
    refine sum_congr (by ext v; simp) fun v hv => ?_
    rw [if_neg (by simpa using hv)]
  simp only [h1]
  have h2 : ∑ q, ∑ v, (if v = q then 0 else Mg c q v (fun x => χ q x * kap ξ x * χ v x) χ) =
      -∑ q, ∑ v, (if v = q then 0 else Mg c q v (fun x => χ q x * kap ξ x * χ v x) χ) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : v = q
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h), Mg_antisymm c h]
      congr 2; funext x; ring
  exact self_eq_neg.mp h2

theorem tendsto_osc_single {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (p : Fin k)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i))
    {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => Tc c (Function.update χ p (fun x => f x * ch (M n) x)))
      atTop (𝓝 0) := by
  have hK : BM fun w : Fin k → ℝ => c (ordOf w) * (f (w p) * ∏ i ∈ univ \ {p}, χ i (w i)) :=
    (BM_ord c).mul (BM.of_continuous ((hf.continuous.comp (continuous_apply p)).mul
      (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i))))
  refine (osc_gen p hK (R := fun _ _ => 1) (B' := 1) (fun _ => measurable_const) (by simp)
    (fun _ _ _ => rfl) hM).congr fun n => ?_
  rw [Tc_update]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

theorem tendsto_osc_Mg {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (_hpq : p ≠ q)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, Continuous (χ i))
    {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto (fun n => Mg c p q (fun x => f x * ch (M n) x) χ)
      atTop (𝓝 0) := by
  have hK : BM fun w : Fin k → ℝ => (c (ordAdj p q (-1) w) - c (ordAdj p q 1 w)) *
      (f (w p) * ∏ i ∈ univ \ {p, q}, χ i (w i)) :=
    ((BM_ordAdj c p q (-1)).sub (BM_ordAdj c p q 1)).mul
      (BM.of_continuous ((hf.continuous.comp (continuous_apply p)).mul
        (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i))))
  refine (osc_gen p hK (R := fun _ _ => 1) (B' := 1) (fun _ => measurable_const) (by simp)
    (fun _ _ _ => rfl) hM).congr fun n => ?_
  rw [Mg]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

lemma hasDerivAt_ch (ξ : ℤ) (x : ℝ) :
    HasDerivAt (ch ξ) (-(2 * Real.pi * Complex.I * ξ) * ch ξ x) x := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
    (-(2 * Real.pi * Complex.I * ξ) : ℂ)).cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
  unfold ch
  convert h using 1
  ring

lemma ch_contDiff (ξ : ℤ) : ContDiff ℝ 1 (ch ξ) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem tendsto_osc_pair {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k} (hpq : p ≠ q)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (χ : Fin k → ℝ → ℂ) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (a : ℤ) {M : ℕ → ℤ} (hM : Tendsto (fun n => |M n|) atTop atTop) :
    Tendsto
      (fun n => (2 * Real.pi * Complex.I * M n) *
        Tc c (Function.update (Function.update χ p (fun x => f x * ch (M n) x)) q
          (fun x => g x * ch (a - M n) x)))
      atTop (𝓝 (Mg c p q (fun x => f x * g x * ch a x) χ)) := by
  set Q : (Fin k → ℝ) → ℂ := fun w => ∏ i ∈ univ \ {p, q}, χ i (w i) with hQ
  have hfQ : BM fun w : Fin k → ℝ => f (w p) * Q w :=
    BM.of_continuous ((hf.continuous.comp (continuous_apply p)).mul
      (continuous_finsetProd _ fun i _ => (hχ i).continuous.comp (continuous_apply i)))
  let J : Fin k → (Fin k → ℝ) → ℂ := fun v w => c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)
  have hJ : ∀ v, BM (J v) := fun v => (BM_ordAdj c v q 1).sub (BM_ordAdj c v q (-1))
  have hP : ∀ n (w : Fin k → ℝ), ∏ i ∈ univ \ {q},
      Function.update χ p (fun x => f x * ch (M n) x) i (w i) = f (w p) * ch (M n) (w p) * Q w := by
    intro n w
    rw [prod_split hpq fun i => Function.update χ p (fun x => f x * ch (M n) x) i (w i),
      Function.update_self]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (by simp at hi; exact hi.1)]
  -- the two kinds of vanishing integrals
  have hosc1 : ∀ K : (Fin k → ℝ) → ℂ, BM K →
      Tendsto (fun n => ∫ w in cube k, K w * (f (w p) * ch (M n) (w p) * Q w)) atTop (𝓝 0) := by
    intro K hK
    refine (osc_gen p (hK.mul hfQ) (R := fun _ _ => 1) (B' := 1) (fun _ => measurable_const)
      (by simp) (fun _ _ _ => rfl) hM).congr fun n => ?_
    exact integral_congr_ae (Eventually.of_forall fun w => by ring)
  have hosc2 : ∀ K : (Fin k → ℝ) → ℂ, BM K → ∀ (v : Fin k), v ≠ p → ∀ g' : ℝ → ℂ, Continuous g' →
      Tendsto (fun n => ∫ w in cube k, K w * (g' (w v) * ch (a - M n) (w v)) *
        (f (w p) * ch (M n) (w p) * Q w)) atTop (𝓝 0) := by
    intro K hK v hv g' hg'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) 1) hg'.continuousOn
    refine (osc_gen p (hK.mul hfQ) (R := fun n w => g' (w v) * ch (a - M n) (w v)) (B' := B)
      (fun n => ((hg'.mul (continuous_ch _)).comp (continuous_apply v)).measurable)
      (fun n w hw => ?_) (fun n w t => ?_) hM).congr fun n => ?_
    · rw [norm_mul, norm_ch, mul_one]; exact hB _ (mem_cube.mp hw v)
    · simp only [Function.update_of_ne hv]
    · exact integral_congr_ae (Eventually.of_forall fun w => by ring)
  let X : ℕ → ℂ := fun n => ∫ w in cube k, c (ordOf w) * (g (w q) * ch (a - M n) (w q)) *
        (f (w p) * ch (M n) (w p) * Q w)
  let Y : ℕ → ℂ := fun n => ∫ w in cube k, c (ordOf w) * (deriv g (w q) * ch (a - M n) (w q)) *
        (f (w p) * ch (M n) (w p) * Q w)
  have hg'c : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hX : Tendsto X atTop (𝓝 0) := hosc2 _ (BM_ord c) q hpq.symm g hg.continuous
  have hY : Tendsto Y atTop (𝓝 0) := hosc2 _ (BM_ord c) q hpq.symm _ hg'c
  let Z : ℕ → ℂ := fun n => ∑ v ∈ univ \ {q}, ∫ w in cube k, J v w *
        (g (w v) * ch (a - M n) (w v)) * (f (w p) * ch (M n) (w p) * Q w)
  have hZ : Tendsto Z atTop (𝓝 (-Mg c p q (fun x => f x * g x * ch a x) χ)) := by
    have : -Mg c p q (fun x => f x * g x * ch a x) χ = ∑ v ∈ univ \ {q},
        if v = p then -Mg c p q (fun x => f x * g x * ch a x) χ else 0 := by
      rw [sum_ite_eq' _ p, if_pos (by simp [hpq])]
    rw [this]
    refine tendsto_finsetSum _ fun v _ => ?_
    by_cases hv : v = p
    · subst hv
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [Mg, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      have : ch a (w v) = ch (a - M n) (w v) * ch (M n) (w v) := by rw [ch_mul, sub_add_cancel]
      simp only [this, J, hQ]; ring
    · rw [if_neg hv]
      exact hosc2 _ (hJ v) v hv g hg.continuous
  let U : ℕ → ℂ := fun n => (g 0 - g 1) * (∫ w in cube k, botC c q w *
      (f (w p) * ch (M n) (w p) * Q w)) - g 1 * ∑ v ∈ univ \ {q}, ∫ w in cube k, J v w *
        (f (w p) * ch (M n) (w p) * Q w)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 := (hosc1 _ (BM_botC c q)).const_mul (g 0 - g 1)
    have h2 := (tendsto_finsetSum (univ \ {q}) fun v _ => hosc1 _ (hJ v)).const_mul (g 1)
    have h := h1.sub h2
    simp only [sum_const_zero, mul_zero, sub_zero] at h
    exact h
  have hbmch : ∀ n (v : Fin k) (g' : ℝ → ℂ), Continuous g' →
      BM fun w : Fin k → ℝ => g' (w v) * ch (a - M n) (w v) := fun n v g' hg' =>
    BM.of_continuous ((hg'.mul (continuous_ch _)).comp (continuous_apply v))
  have hbmP : ∀ n, BM fun w : Fin k → ℝ => f (w p) * ch (M n) (w p) * Q w := fun n =>
    BM.of_continuous (((hf.continuous.mul (continuous_ch _)).comp (continuous_apply p)).mul
      (continuous_finsetProd _ fun i _ => (hχ i).continuous.comp (continuous_apply i)))
  have hmain : ∀ n, (2 * Real.pi * Complex.I * M n) *
      Tc c (Function.update (Function.update χ p (fun x => f x * ch (M n) x)) q
        (fun x => g x * ch (a - M n) x)) =
      2 * Real.pi * Complex.I * a * X n - (Z n + U n) - Y n := by
    intro n
    have hTX : Tc c (Function.update (Function.update χ p (fun x => f x * ch (M n) x)) q
        (fun x => g x * ch (a - M n) x)) = X n := by
      rw [Tc_update]; simp only [hP]; rfl
    have hder : ∀ x, -deriv (fun x => g x * ch (a - M n) x) x =
        2 * Real.pi * Complex.I * (a - M n) * (g x * ch (a - M n) x) -
          deriv g x * ch (a - M n) x := by
      intro x
      have := ((hg.differentiable (by norm_num)) x).hasDerivAt.mul (hasDerivAt_ch (a - M n) x)
      rw [HasDerivAt.deriv (f := fun x => g x * ch (a - M n) x) this]
      push_cast; ring
    have hcont : ∀ i, Continuous (Function.update χ p (fun x => f x * ch (M n) x) i) := by
      intro i
      by_cases hi : i = p
      · subst hi; rw [Function.update_self]; exact hf.continuous.mul (continuous_ch _)
      · simpa [hi] using (hχ i).continuous
    have hgen := Tc_deriv_gen c q (H := fun x => g x * ch (a - M n) x)
      (hg.mul (ch_contDiff _)) _ hcont
    rw [Tc_update] at hgen
    simp only [hP, hder, ch_zero, ch_one, mul_one] at hgen
    have hL : ∫ w in cube k, c (ordOf w) * (2 * Real.pi * Complex.I * (a - M n) *
        (g (w q) * ch (a - M n) (w q)) - deriv g (w q) * ch (a - M n) (w q)) *
        (f (w p) * ch (M n) (w p) * Q w) = 2 * Real.pi * Complex.I * (a - M n) * X n - Y n := by
      rw [← integral_const_mul, ← integral_sub
        ((((BM_ord c).mul (hbmch n q g hg.continuous)).mul (hbmP n)).integrableOn.const_mul _)
        (((BM_ord c).mul (hbmch n q _ hg'c)).mul (hbmP n)).integrableOn]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    have hRv : ∑ v ∈ univ \ {q}, ∫ w in cube k, (c (ordAdj v q 1 w) - c (ordAdj v q (-1) w)) *
        (g (w v) * ch (a - M n) (w v) - g 1) * (f (w p) * ch (M n) (w p) * Q w) =
        Z n - g 1 * ∑ v ∈ univ \ {q}, ∫ w in cube k, J v w *
          (f (w p) * ch (M n) (w p) * Q w) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← integral_const_mul, ← integral_sub
        (((hJ v).mul (hbmch n v g hg.continuous)).mul (hbmP n)).integrableOn
        (((hJ v).mul (hbmP n)).integrableOn.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    rw [hL, hRv] at hgen
    rw [hTX]
    linear_combination -hgen
  simp only [hmain]
  have := ((hX.const_mul (2 * Real.pi * Complex.I * a)).sub (hZ.add hU)).sub hY
  simpa using this

end LehmerLim
