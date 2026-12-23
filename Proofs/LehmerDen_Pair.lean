import Proofs.LehmerDen_Motion
import Proofs.LehmerFin_Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Equivalence between the family and density formulations

This module connects the power-series family operators (`famOf`, `opI0`, `opI`, `opD`, `runL`,
`valE`, `limM`) with the product-density functionals (`Tc`, `dfunOf`, `dI0`, `dU`, `dRun`, `dfunF`).
-/

open Finset MeasureTheory

namespace LehmerLim

/-- Smoothness shorthand for complex-valued functions on `ℝ`. -/
abbrev Smooth (f : ℝ → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f

/-- A family whose every entry has rapid coefficient decay. -/
abbrev DecF (Φ : Fam) : Prop := ∀ j s, Dec (Φ j s)

private lemma patOf_zero {j : ℕ} (i : Fin (j + 1)) (s : Slots j) :
    patOf (j + 1) (i, s) 0 = i := by
  change (finSuccEquiv' i).symm ((Equiv.optionCongr (patOf j s)) ((finSuccEquiv' 0) 0)) = i
  rw [show (finSuccEquiv' 0) 0 = (none : Option (Fin j)) from finSuccEquiv'_at 0]
  simp

private lemma patOf_succ {j : ℕ} (i : Fin (j + 1)) (s : Slots j) (p : Fin j) :
    patOf (j + 1) (i, s) p.succ = i.succAbove (patOf j s p) := by
  change (finSuccEquiv' i).symm ((Equiv.optionCongr (patOf j s)) ((finSuccEquiv' 0) p.succ)) = _
  rw [show (finSuccEquiv' 0) p.succ = some p from by
    rw [← Fin.succAbove_zero_apply p]; exact finSuccEquiv'_succAbove 0 p]
  simp

private lemma patOf_injective : ∀ (j : ℕ), Function.Injective (patOf j)
  | 0 => fun a b _ => Unit.ext a b
  | j + 1 => by
    rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
    have hi : i₁ = i₂ := by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin (j + 1)) => σ 0) h
      simpa [patOf_zero] using h0
    subst hi
    have ht : patOf j t₁ = patOf j t₂ := by
      ext p
      have hp := congrArg (fun σ : Equiv.Perm (Fin (j + 1)) => σ p.succ) h
      rw [patOf_succ, patOf_succ] at hp
      exact congrArg Fin.val ((Fin.strictMono_succAbove i₁).injective hp)
    rw [patOf_injective j ht]

private lemma card_slots : ∀ (j : ℕ), Fintype.card (Slots j) = j.factorial
  | 0 => rfl
  | j + 1 => by
    change Fintype.card (Fin (j + 1) × Slots j) = (j + 1) * j.factorial
    rw [Fintype.card_prod, Fintype.card_fin, card_slots j]

private noncomputable def slotsEquiv (j : ℕ) : Slots j ≃ Equiv.Perm (Fin j) :=
  Equiv.ofBijective (patOf j)
    ((Fintype.bijective_iff_injective_and_card (patOf j)).mpr
      ⟨patOf_injective j, by rw [card_slots, Fintype.card_perm, Fintype.card_fin]⟩)

private lemma ordOf_eq_iff_strictMono {j : ℕ} {w : Fin j → ℝ} (hw : Function.Injective w)
    (σ : Equiv.Perm (Fin j)) :
    ordOf w = σ ↔ StrictMono (w ∘ σ.symm) := by
  constructor
  · rintro rfl
    exact (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)
  · intro hsm
    have hsort : σ.symm = Tuple.sort w := by
      rw [Tuple.eq_sort_iff]
      refine ⟨hsm.monotone, ?_⟩
      rw [Tuple.isStable_iff]
      intro i j hij
      have : i = j := hw hij
      subst this; simp
    rw [ordOf, ← hsort]
    rfl

private lemma measurableSet_ordOf_eq {j : ℕ} (σ : Equiv.Perm (Fin j)) :
    MeasurableSet {w : Fin j → ℝ | ordOf w = σ} := by
  have heq : {w : Fin j → ℝ | ordOf w = σ} =
      (⋂ (r₁ : Fin j) (r₂ : Fin j), {w | r₁ ≤ r₂ → w (σ.symm r₁) ≤ w (σ.symm r₂)}) ∩
      (⋂ (i : Fin j) (j' : Fin j), {w | w i = w j' → (i ≤ j' ↔ σ i ≤ σ j')}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ordOf]
    rw [show ((Tuple.sort w)⁻¹ = σ) ↔ (σ.symm = Tuple.sort w) from by
      constructor <;> intro h
      · rw [← h]; rfl
      · rw [← h]; rfl]
    rw [Tuple.eq_sort_iff, Tuple.isStable_iff]
    rfl
  rw [heq]
  refine (MeasurableSet.iInter fun r₁ => MeasurableSet.iInter fun r₂ => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j' => ?_)
  · by_cases h : r₁ ≤ r₂
    · simpa [h] using
        measurableSet_le (measurable_pi_apply (σ.symm r₁)) (measurable_pi_apply (σ.symm r₂))
    · simp [h]
  · by_cases h : (i ≤ j' ↔ σ i ≤ σ j')
    · simp [h]
    · have : {w : Fin j → ℝ | w i = w j' → (i ≤ j' ↔ σ i ≤ σ j')} = {w | w i = w j'}ᶜ := by
        ext w; simp [h]
      rw [this]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j')).compl

theorem dfunF_famOf {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (χ : Fin k → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) :
    dfunF (famOf k c) k χ = Tc c χ := by
  have hcomp : IsCompact (cube k) := isCompact_univ_pi fun _ => isCompact_Icc
  have hprod_cont : Continuous (fun w : Fin k → ℝ => ∏ i, χ i (w i)) :=
    continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i)
  have hev : ∀ (s : Slots k) (w : Fin k → ℝ), evP (famOf k c k s) (gapsOf w) = c (patOf k s) := by
    intro s w
    rw [evP, tsum_eq_single 0]
    · simp [famOf]
    · intro b hb; simp [famOf, hb]
  have hint : ∀ s : Slots k, IntegrableOn
      (fun w : Fin k → ℝ =>
        (if ordOf w = patOf k s then evP (famOf k c k s) (gapsOf w) else 0) *
          ∏ i, χ i (w i)) (cube k) volume := by
    intro s
    simp_rw [hev s]
    have hmeas : AEStronglyMeasurable
        (fun w : Fin k → ℝ =>
          (if ordOf w = patOf k s then c (patOf k s) else 0) * ∏ i, χ i (w i))
        (volume.restrict (cube k)) := by
      refine (Measurable.aestronglyMeasurable ?_).mul hprod_cont.aestronglyMeasurable
      exact Measurable.ite (measurableSet_ordOf_eq _) measurable_const measurable_const
    have hprod_int : IntegrableOn (fun w : Fin k → ℝ => ∏ i, χ i (w i)) (cube k) volume :=
      hprod_cont.continuousOn.integrableOn_compact hcomp
    refine (hprod_int.norm.const_mul ‖c (patOf k s)‖).mono' hmeas ?_
    filter_upwards with w
    rw [norm_mul]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [dfunF, ← integral_finsetSum _ fun s _ => hint s, Tc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [hev]
  have hsum : (∑ s : Slots k, if ordOf w = patOf k s then c (patOf k s) else 0) =
      if ordOf w = patOf k ((slotsEquiv k).symm (ordOf w)) then
        c (patOf k ((slotsEquiv k).symm (ordOf w))) else 0 :=
    Finset.sum_eq_single ((slotsEquiv k).symm (ordOf w))
      (fun s _ hs => by
        split_ifs with h
        · exact absurd ((slotsEquiv k).injective (by simpa [slotsEquiv] using h.symm)) hs
        · rfl)
      (fun h => absurd (Finset.mem_univ _) h)
  have happly : patOf k ((slotsEquiv k).symm (ordOf w)) = ordOf w :=
    (slotsEquiv k).apply_symm_apply (ordOf w)
  rw [hsum, happly, ite_eq_left rfl]

theorem dfunF_famOf_ne {k j : ℕ} (hjk : j ≠ k) (c : Equiv.Perm (Fin k) → ℂ)
    (χ : Fin j → ℝ → ℂ) :
    dfunF (famOf k c) j χ = 0 := by
  simp [dfunF, famOf, hjk, evP]

theorem valE_eq (Φ : Fam) : valE Φ = dfunF Φ 0 ![] := by
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  have hgap : ∀ w : Fin 0 → ℝ, gapsOf w = fun _ => 1 := by
    intro w; funext i; simp [gapsOf]
  have hcube : cube 0 = Set.univ := by
    ext w; simp [cube]
  have hord : ∀ w : Fin 0 → ℝ, ordOf w = patOf 0 () := fun w => Subsingleton.elim _ _
  simp only [dfunF, valE, hord, hgap, hcube, Measure.restrict_univ,
    Fin.prod_univ_zero, mul_one, evP, Complex.ofReal_one, one_pow, Finset.prod_const_one,
    integral_const, measureReal_def, hvol, ENNReal.toReal_one, one_smul]
  have hsum : (∑ x : Slots 0,
      if patOf 0 () = patOf 0 x then ∑' b : Fin 1 → ℕ, Φ 0 x b else 0) =
      if patOf 0 () = patOf 0 () then ∑' b : Fin 1 → ℕ, Φ 0 () b else 0 :=
    Finset.sum_eq_single (() : Slots 0)
      (fun x _ hx => absurd (Unit.ext x ()) hx)
      (fun h => absurd (Finset.mem_univ _) h)
  simp [hsum]

private lemma summable_pow_sum_fin : ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r < 1 →
    Summable fun b : Fin n → ℕ => r ^ (∑ i, b i)
  | 0, _, _, _ => (hasSum_fintype _).summable
  | n + 1, r, hr0, hr1 => by
    have ih := summable_pow_sum_fin (n := n) (r := r) hr0 hr1
    have hgeo : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr1
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.insertNthEquiv (fun _ => ℕ) 0
    rw [← e.summable_iff]
    refine (hgeo.mul_of_nonneg ih (fun k => pow_nonneg hr0 _) (fun b => pow_nonneg hr0 _)).congr
      fun ⟨k, b⟩ => ?_
    change r ^ k * r ^ (∑ x, b x) = r ^ (∑ i, (Fin.insertNthEquiv (fun _ => ℕ) 0 (k, b)) i)
    rw [Fin.sum_univ_succ]
    simp [pow_add]

private lemma summable_evP_norm {j : ℕ} {a : Arr j} (ha : Dec a)
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    Summable fun b : Fin (j + 1) → ℕ => ‖a b * ∏ i, (x i : ℂ) ^ b i‖ := by
  obtain ⟨K, hK⟩ := ha 4 (by norm_num)
  have hs : Summable fun b : Fin (j + 1) → ℕ => max K 0 * ((2 : ℝ)⁻¹) ^ (∑ i, b i) :=
    (summable_pow_sum_fin (n := j + 1) (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_) hs
  rw [norm_mul, norm_prod]
  have hprod : ∏ i, ‖(x i : ℂ) ^ b i‖ ≤ (2 : ℝ) ^ (∑ i, b i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  have hb : ‖a b‖ ≤ max K 0 * ((4 : ℝ)⁻¹) ^ (∑ i, b i) :=
    (hK b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc ‖a b‖ * ∏ i, ‖(x i : ℂ) ^ b i‖
      ≤ (max K 0 * ((4 : ℝ)⁻¹) ^ (∑ i, b i)) * (2 : ℝ) ^ (∑ i, b i) :=
        mul_le_mul hb hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = max K 0 * ((4 : ℝ)⁻¹ * 2) ^ (∑ i, b i) := by rw [mul_assoc, ← mul_pow]
    _ = max K 0 * ((2 : ℝ)⁻¹) ^ (∑ i, b i) := by norm_num

private lemma summable_evP {j : ℕ} {a : Arr j} (ha : Dec a)
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    Summable fun b : Fin (j + 1) → ℕ => a b * ∏ i, (x i : ℂ) ^ b i :=
  (summable_evP_norm ha hx).of_norm

private lemma evP_add {j : ℕ} {a a' : Arr j} (ha : Dec a) (ha' : Dec a')
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    evP (a + a') x = evP a x + evP a' x := by
  simp only [evP, Pi.add_apply, add_mul]
  exact (summable_evP ha hx).tsum_add (summable_evP ha' hx)

private lemma evP_sub {j : ℕ} {a a' : Arr j} (ha : Dec a) (ha' : Dec a')
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    evP (a - a') x = evP a x - evP a' x := by
  simp only [evP, Pi.sub_apply, sub_mul]
  exact (summable_evP ha hx).tsum_sub (summable_evP ha' hx)

private lemma evP_smul {j : ℕ} (c : ℂ) (a : Arr j) (x : Fin (j + 1) → ℝ) :
    evP (c • a) x = c * evP a x := by
  simp only [evP, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private lemma evP_oneA {j : ℕ} (x : Fin (j + 1) → ℝ) : evP (oneA j) x = 1 := by
  rw [evP, tsum_eq_single 0]
  · simp [oneA]
  · intro b hb; simp [oneA, hb]

private lemma evP_mulA {j : ℕ} {a a' : Arr j} (ha : Dec a) (ha' : Dec a')
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    evP (mulA a a') x = evP a x * evP a' x := by
  let f : (Fin (j + 1) → ℕ) → ℂ := fun b => a b * ∏ i, (x i : ℂ) ^ b i
  let g : (Fin (j + 1) → ℕ) → ℂ := fun d => a' d * ∏ i, (x i : ℂ) ^ d i
  have hfn := summable_evP_norm ha hx
  have hgn := summable_evP_norm ha' hx
  have hprod_norm : Summable fun p : (Fin (j + 1) → ℕ) × (Fin (j + 1) → ℕ) => ‖f p.1 * g p.2‖ := by
    have h := hfn.mul_of_nonneg hgn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact h.congr fun p => (norm_mul (f p.1) (g p.2)).symm
  rw [evP, evP, evP, hfn.of_norm.tsum_mul_tsum hgn.of_norm hprod_norm.of_norm]
  let S := Σ e : Fin (j + 1) → ℕ, {d : Fin (j + 1) → ℕ // d ∈ Finset.Iic e}
  have hmk : ∀ {e₁ e₂ : Fin (j + 1) → ℕ} (h : e₁ = e₂) (d : Fin (j + 1) → ℕ)
      (h1 : d ∈ Finset.Iic e₁) (h2 : d ∈ Finset.Iic e₂),
      (⟨e₁, ⟨d, h1⟩⟩ : S) = ⟨e₂, ⟨d, h2⟩⟩ := by
    rintro e _ rfl d _ _; rfl
  let eqv : S ≃ (Fin (j + 1) → ℕ) × (Fin (j + 1) → ℕ) :=
    { toFun := fun ⟨e, d, _⟩ => (d, e - d)
      invFun := fun ⟨d, d'⟩ => ⟨d + d', d, Finset.mem_Iic.mpr le_self_add⟩
      left_inv := fun ⟨e, d, hd⟩ =>
        hmk (funext fun i => Nat.add_sub_cancel' (Finset.mem_Iic.mp hd i)) d _ hd
      right_inv := fun ⟨d, d'⟩ => Prod.ext rfl (funext fun i => Nat.add_sub_cancel_left _ _) }
  have hS : Summable fun p : S => f (eqv p).1 * g (eqv p).2 :=
    eqv.summable_iff.mpr hprod_norm.of_norm
  rw [← eqv.tsum_eq, hS.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  congr 1; ext e
  rw [tsum_fintype]
  simp only [mulA, Finset.sum_mul]
  rw [← Finset.sum_coe_sort (Finset.Iic e)]
  refine Finset.sum_congr rfl fun ⟨d, hd⟩ _ => ?_
  have hle : d ≤ e := Finset.mem_Iic.mp hd
  change a d * a' (e - d) * ∏ i, (x i : ℂ) ^ e i =
    (a d * ∏ i, (x i : ℂ) ^ d i) * (a' (e - d) * ∏ i, (x i : ℂ) ^ (e - d) i)
  have hpow : (∏ i, (x i : ℂ) ^ d i) * (∏ i, (x i : ℂ) ^ (e - d) i) = ∏ i, (x i : ℂ) ^ e i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Pi.sub_apply, Nat.add_sub_cancel' (hle i)]
  rw [← hpow]; ring

private lemma dec_chiA {j : ℕ} (ξ : ℤ) (t : ℕ) : Dec (chiA (j := j) ξ t) := by
  intro R hR
  set C : ℝ := 2 * Real.pi * |(ξ : ℝ)|
  refine ⟨Real.exp ((j + 1 : ℝ) * (C * R)), fun d => ?_⟩
  by_cases hd : ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0
  · simp only [chiA, ite_eq_left hd]
    have hnorm : ‖(-(2 * Real.pi * Complex.I * ξ)) ^ (∑ l, d l) /
        ((∏ l, (d l).factorial : ℕ) : ℂ)‖ =
        ∏ l : Fin (j + 1), C ^ d l / ((d l).factorial : ℝ) := by
      have hC : ‖-(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = C := by
        simp [C, Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [norm_div, norm_pow, hC, Complex.norm_natCast, Nat.cast_prod,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    rw [hnorm]
    have hfactor : ∀ l : Fin (j + 1),
        C ^ d l / ((d l).factorial : ℝ) ≤ Real.exp (C * R) * (R⁻¹) ^ d l := by
      intro l
      have hRpos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR
      have h1 : (C * R) ^ d l / ((d l).factorial : ℝ) ≤ Real.exp (C * R) :=
        Real.pow_div_factorial_le_exp (C * R) (by positivity) (d l)
      have h2 : (C * R) ^ d l / ((d l).factorial : ℝ) * (R⁻¹) ^ d l =
          C ^ d l / ((d l).factorial : ℝ) := by
        rw [mul_pow, div_mul_eq_mul_div, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hRpos.ne', one_pow, mul_one]
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ∏ l : Fin (j + 1), C ^ d l / ((d l).factorial : ℝ)
        ≤ ∏ l : Fin (j + 1), (Real.exp (C * R) * (R⁻¹) ^ d l) := by gcongr with l; exact hfactor l
      _ = (∏ _ : Fin (j + 1), Real.exp (C * R)) * (∏ l : Fin (j + 1), (R⁻¹) ^ d l) :=
          Finset.prod_mul_distrib
      _ = Real.exp ((j + 1 : ℝ) * (C * R)) * (R⁻¹) ^ (∑ l, d l) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
            Finset.prod_pow_eq_pow_sum]; push_cast; rfl
  · simp only [chiA, ite_eq_right hd, norm_zero]
    positivity

private lemma dec_oneA (j : ℕ) : Dec (oneA j) := by
  intro R hR
  refine ⟨1, fun d => ?_⟩
  by_cases hd : d = 0
  · simp [oneA, hd]
  · simp only [oneA, ite_eq_right hd, norm_zero]; positivity

private lemma dec_gapA {j : ℕ} (ξ : ℤ) (i : Fin (j + 1)) : Dec (gapA ξ i) := by
  intro R hR
  obtain ⟨K1, hK1⟩ := dec_chiA (j := j) ξ i.1 R hR
  obtain ⟨K2, hK2⟩ := dec_oneA j R hR
  obtain ⟨K3, hK3⟩ := dec_chiA (j := j) ξ (i.1 + 1) R hR
  refine ⟨(max K1 0 + max K2 0 + max K3 0) / ‖(2 * Real.pi * Complex.I * ξ : ℂ)‖, fun d => ?_⟩
  rw [gapA, norm_div]
  have hR0 : 0 ≤ (R⁻¹) ^ (∑ l, d l) := by positivity
  have hnum : ‖chiA ξ i.1 d - (if i = Fin.last j then oneA j d else chiA ξ (i.1 + 1) d)‖ ≤
      (max K1 0 + max K2 0 + max K3 0) * (R⁻¹) ^ (∑ l, d l) := by
    have h1 : ‖chiA ξ i.1 d‖ ≤ max K1 0 * (R⁻¹) ^ (∑ l, d l) :=
      (hK1 d).trans (mul_le_mul_of_nonneg_right (le_max_left K1 0) hR0)
    have h2 : ‖if i = Fin.last j then oneA j d else chiA ξ (i.1 + 1) d‖ ≤
        (max K2 0 + max K3 0) * (R⁻¹) ^ (∑ l, d l) := by
      split_ifs
      · calc ‖oneA j d‖ ≤ max K2 0 * (R⁻¹) ^ (∑ l, d l) :=
              (hK2 d).trans (mul_le_mul_of_nonneg_right (le_max_left K2 0) hR0)
          _ ≤ (max K2 0 + max K3 0) * (R⁻¹) ^ (∑ l, d l) := by
              gcongr; linarith [le_max_right K3 0]
      · calc ‖chiA ξ (i.1 + 1) d‖ ≤ max K3 0 * (R⁻¹) ^ (∑ l, d l) :=
              (hK3 d).trans (mul_le_mul_of_nonneg_right (le_max_left K3 0) hR0)
          _ ≤ (max K2 0 + max K3 0) * (R⁻¹) ^ (∑ l, d l) := by
              gcongr; linarith [le_max_right K2 0]
    calc ‖chiA ξ i.1 d - (if i = Fin.last j then oneA j d else chiA ξ (i.1 + 1) d)‖
        ≤ ‖chiA ξ i.1 d‖ + ‖if i = Fin.last j then oneA j d else chiA ξ (i.1 + 1) d‖ :=
          norm_sub_le _ _
      _ ≤ (max K1 0 + max K2 0 + max K3 0) * (R⁻¹) ^ (∑ l, d l) := by linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

private lemma summable_norm_prod_fin : ∀ {n : ℕ} (g : Fin n → ℕ → ℂ),
    (∀ l, Summable fun m => ‖g l m‖) →
    Summable fun d : Fin n → ℕ => ‖∏ l : Fin n, g l (d l)‖
  | 0, _, _ => (hasSum_fintype _).summable
  | n + 1, g, hg => by
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.insertNthEquiv (fun _ => ℕ) 0
    rw [← e.summable_iff]
    have hhead := hg 0
    have htail := summable_norm_prod_fin (fun l => g l.succ) (fun l => hg l.succ)
    exact (hhead.mul_of_nonneg htail (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun ⟨m, d⟩ => by
        change ‖g 0 m‖ * ‖∏ l, g l.succ (d l)‖ =
          ‖∏ l, g l (Fin.insertNth (α := fun _ => ℕ) 0 m d l)‖
        rw [Fin.prod_univ_succ, norm_mul]
        simp [Fin.insertNth]

private lemma prod_tsum_fin : ∀ {n : ℕ} (g : Fin n → ℕ → ℂ),
    (∀ l, Summable fun m => ‖g l m‖) →
    ∏ l : Fin n, ∑' m : ℕ, g l m = ∑' d : Fin n → ℕ, ∏ l : Fin n, g l (d l)
  | 0, _, _ => by rw [Fin.prod_univ_zero, tsum_fintype]; simp
  | n + 1, g, hg => by
    rw [Fin.prod_univ_succ, prod_tsum_fin (fun l => g l.succ) (fun l => hg l.succ)]
    have h0 := hg 0
    have ht := summable_norm_prod_fin (fun l => g l.succ) (fun l => hg l.succ)
    have hpair : Summable fun p : ℕ × (Fin n → ℕ) =>
        g 0 p.1 * ∏ l : Fin n, g l.succ (p.2 l) :=
      (h0.mul_of_nonneg ht (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
        fun p => by rw [norm_mul]
    rw [h0.of_norm.tsum_mul_tsum ht.of_norm hpair]
    let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.insertNthEquiv (fun _ => ℕ) 0
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨m, d⟩ => ?_
    change g 0 m * ∏ l : Fin n, g l.succ (d l) =
      ∏ l : Fin (n + 1), g l (Fin.insertNth (α := fun _ => ℕ) 0 m d l)
    rw [Fin.prod_univ_succ]
    simp [Fin.insertNth]

private lemma evP_chiA {j : ℕ} (ξ : ℤ) (t : ℕ) (x : Fin (j + 1) → ℝ) :
    evP (chiA ξ t) x = ch ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t), x l) := by
  set c : ℂ := -(2 * Real.pi * Complex.I * ξ)
  have hexp_prod : ∀ l : Fin (j + 1),
      Complex.exp (if l.1 < t then c * (x l : ℂ) else 0) =
        ∑' n : ℕ, (if l.1 < t then (c * (x l : ℂ)) ^ n / (n.factorial : ℂ) else
          if n = 0 then 1 else 0) := by
    intro l
    split_ifs with hl
    · rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    · rw [Complex.exp_zero, tsum_eq_single 0]
      · simp
      · intro n hn; simp [hn]
  have hch : ch ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t), x l) =
      ∏ l : Fin (j + 1), Complex.exp (if l.1 < t then c * (x l : ℂ) else 0) := by
    rw [ch, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    simp_rw [apply_ite Complex.exp, Complex.exp_zero]
    rw [Finset.prod_filter (fun l : Fin (j + 1) => l.1 < t) (fun l => Complex.exp (c * (x l : ℂ)))]
  rw [hch]
  simp_rw [hexp_prod]
  have hsum_one : ∀ l : Fin (j + 1), Summable fun n : ℕ =>
      ‖if l.1 < t then (c * (x l : ℂ)) ^ n / (n.factorial : ℂ) else
        if n = 0 then (1 : ℂ) else 0‖ := by
    intro l
    split_ifs
    · simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖c * (x l : ℂ)‖
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have : n ≠ 0 := by simpa using hn
        simp [this]
  rw [prod_tsum_fin _ hsum_one, evP]
  refine tsum_congr fun d => ?_
  by_cases hd : ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0
  · simp only [chiA, ite_eq_left hd]
    have hfac : ∀ l : Fin (j + 1),
        (if l.1 < t then (c * (x l : ℂ)) ^ d l / ((d l).factorial : ℂ) else
          if d l = 0 then (1 : ℂ) else 0) =
        c ^ d l / ((d l).factorial : ℂ) * (x l : ℂ) ^ d l := by
      intro l
      split_ifs with h1 h2
      · rw [mul_pow]; ring
      · simp [h2]
      · exact absurd (hd l (Nat.le_of_not_lt h1)) h2
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.cast_prod]
  · simp only [chiA, ite_eq_right hd, zero_mul]
    push Not at hd
    obtain ⟨l₀, hl₀, hd₀⟩ := hd
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    simp [Nat.not_lt.mpr hl₀, hd₀]

private lemma evP_gapA {j : ℕ} {ξ : ℤ} (hξ : ξ ≠ 0) (i : Fin (j + 1))
    {x : Fin (j + 1) → ℝ} (hx : ∀ l, |x l| ≤ 2) (hsum : ∑ l, x l = 1) :
    evP (gapA ξ i) x =
      kap ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < i.1 + 1), x l) -
      kap ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < i.1), x l) := by
  have heq : gapA ξ i = ((2 * Real.pi * Complex.I * ξ : ℂ)⁻¹) •
      (chiA ξ i.1 - (if i = Fin.last j then oneA j else chiA ξ (i.1 + 1))) := by
    ext d; split_ifs <;> simp [gapA, div_eq_inv_mul, *]
  have hdec : Dec (if i = Fin.last j then oneA j else chiA ξ (i.1 + 1)) := by
    split_ifs
    · exact dec_oneA j
    · exact dec_chiA _ _
  rw [heq, evP_smul, evP_sub (dec_chiA ξ i.1) hdec hx, evP_chiA]
  have hright : evP (if i = Fin.last j then oneA j else chiA ξ (i.1 + 1)) x =
      ch ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < i.1 + 1), x l) := by
    split_ifs with hlast
    · rw [evP_oneA]
      have hfilt : Finset.univ.filter (fun l : Fin (j + 1) => l.1 < i.1 + 1) = Finset.univ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := l.2; subst hlast; simp [Fin.last]; omega
      rw [hfilt, hsum, ch, Complex.ofReal_one, mul_one]
      have : -(2 * Real.pi * Complex.I * (ξ : ℂ)) = ((-ξ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    · exact evP_chiA ξ (i.1 + 1) x
  rw [hright, kap, kap]
  have hne : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hξ]
  field_simp [hne]
  ring

private lemma sum_split {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (e : Fin (j + 1) → ℕ) :
    ∑ l, split i b b' e l = b + b' + ∑ k : Fin j, e (i.succAbove k) := by
  rw [split, Fin.sum_univ_succAbove _ i.castSucc, Fin.insertNth_apply_same]
  have htail : ∑ k : Fin (j + 1), Fin.insertNth (α := fun _ => ℕ) i.castSucc b
      (Function.update e i b') (i.castSucc.succAbove k) = ∑ k : Fin (j + 1), Function.update e i b' k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.insertNth_apply_succAbove]
  rw [htail, Fin.sum_univ_succAbove _ i, Function.update_self]
  have hrest : ∑ k : Fin j, Function.update e i b' (i.succAbove k) =
      ∑ k : Fin j, e (i.succAbove k) :=
    Finset.sum_congr rfl fun k _ => Function.update_of_ne (Fin.succAbove_ne i k) b' e
  rw [hrest]; ring

private lemma dec_add {j : ℕ} {a a' : Arr j} (ha : Dec a) (ha' : Dec a') : Dec (a + a') := by
  intro R hR
  obtain ⟨K1, hK1⟩ := ha R hR
  obtain ⟨K2, hK2⟩ := ha' R hR
  refine ⟨max K1 0 + max K2 0, fun b => ?_⟩
  have hR0 : 0 ≤ (R⁻¹) ^ (∑ l, b l) := by positivity
  calc ‖(a + a') b‖ ≤ ‖a b‖ + ‖a' b‖ := norm_add_le _ _
    _ ≤ max K1 0 * (R⁻¹) ^ (∑ l, b l) + max K2 0 * (R⁻¹) ^ (∑ l, b l) :=
        add_le_add ((hK1 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0))
          ((hK2 b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0))
    _ = (max K1 0 + max K2 0) * (R⁻¹) ^ (∑ l, b l) := by ring

private lemma dec_smul {j : ℕ} (c : ℂ) {a : Arr j} (ha : Dec a) : Dec (c • a) := by
  intro R hR
  obtain ⟨K, hK⟩ := ha R hR
  refine ⟨‖c‖ * max K 0, fun b => ?_⟩
  have hR0 : 0 ≤ (R⁻¹) ^ (∑ l, b l) := by positivity
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hK b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0)) (norm_nonneg c)

private lemma dec_sum {ι : Type*} {j : ℕ} (s : Finset ι) {f : ι → Arr j}
    (hf : ∀ i ∈ s, Dec (f i)) : Dec (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro R hR; refine ⟨0, fun b => ?_⟩; simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact dec_add (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma dec_insG {j : ℕ} (i : Fin (j + 1)) {a : Arr (j + 1)} (ha : Dec a) :
    Dec (insG i a) := by
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨K, hK⟩ := ha (2 * R) (by linarith)
  refine ⟨2 * R * max K 0, fun e => ?_⟩
  by_cases he : e i = 0
  · simp only [insG, ite_eq_left he, norm_zero]; positivity
  · simp only [insG, ite_eq_right he]
    have hnorm : ‖∑ p ∈ antidiagonal (e i - 1),
        ((p.1.factorial * p.2.factorial : ℕ) : ℂ) / ((e i).factorial : ℂ) *
          a (split i p.1 p.2 e)‖ ≤
        ∑ p ∈ antidiagonal (e i - 1), max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) - 1) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      have hmem : p.1 + p.2 = e i - 1 := Finset.mem_antidiagonal.mp hp
      have hfac_le : p.1.factorial * p.2.factorial ≤ (e i).factorial := by
        have h1 : p.1.factorial * p.2.factorial ≤ (p.1 + p.2).factorial := by
          simpa [Nat.choose_eq_factorial_div_factorial (Nat.le_add_right p.1 p.2)] using
            (Nat.mul_le_mul_left (p.1.factorial * p.2.factorial)
              (Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_add_right p.1 p.2)))).trans_eq
              (by
                have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p.1 p.2)
                simp only [add_tsub_cancel_left] at h; linarith)
        exact h1.trans (Nat.factorial_le (by omega))
      have hc : ‖((p.1.factorial * p.2.factorial : ℕ) : ℂ) / ((e i).factorial : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact div_le_one_of_le₀ (Nat.cast_le.mpr hfac_le) (Nat.cast_nonneg _)
      have hsp : ∑ l, split i p.1 p.2 e l = (∑ l, e l) - 1 := by
        rw [sum_split, Fin.sum_univ_succAbove e i]; omega
      have hb : ‖a (split i p.1 p.2 e)‖ ≤ max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) - 1) := by
        rw [← hsp]
        exact (hK _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [norm_mul]
      calc _ ≤ 1 * (max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) - 1)) :=
              mul_le_mul hc hb (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine hnorm.trans ?_
    rw [Finset.sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    have hsum_pos : 1 ≤ ∑ l, e l := by
      rw [Fin.sum_univ_succAbove e i]; omega
    have hcard : (e i : ℝ) ≤ (2 : ℝ) ^ ((∑ l, e l) - 1) := by
      have hei : e i ≤ ∑ l, e l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hn : e i ≤ 2 ^ ((∑ l, e l) - 1) :=
        (by omega : e i ≤ (∑ l, e l - 1) + 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast hn
    have hsub : e i - 1 + 1 = e i := by omega
    rw [hsub]
    calc (e i : ℝ) * (max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) - 1))
        ≤ (2 : ℝ) ^ ((∑ l, e l) - 1) * (max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) - 1)) := by gcongr
      _ = max K 0 * (2 * (2 * R)⁻¹) ^ ((∑ l, e l) - 1) := by rw [mul_left_comm, ← mul_pow]
      _ = max K 0 * (R⁻¹) ^ ((∑ l, e l) - 1) := by field_simp [hRpos.ne']
      _ = 2 * R * max K 0 * (R⁻¹) ^ (∑ l, e l) * (1 / 2) := by
          have hpow : (R⁻¹) ^ (∑ l, e l) = R⁻¹ * (R⁻¹) ^ ((∑ l, e l) - 1) := by
            conv_lhs => rw [show ∑ l, e l = (∑ l, e l - 1) + 1 by omega, pow_succ']
          rw [hpow]; field_simp [hRpos.ne']
      _ ≤ 2 * R * max K 0 * (R⁻¹) ^ (∑ l, e l) := by
          have : 0 ≤ 2 * R * max K 0 * (R⁻¹) ^ (∑ l, e l) := by positivity
          linarith

private lemma dec_mulA {j : ℕ} {a a' : Arr j} (ha : Dec a) (ha' : Dec a') :
    Dec (mulA a a') := by
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨K1, hK1⟩ := ha (2 * R) (by linarith)
  obtain ⟨K2, hK2⟩ := ha' (2 * R) (by linarith)
  refine ⟨max K1 0 * max K2 0, fun e => ?_⟩
  rw [mulA]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ Finset.Iic e,
      ‖a d * a' (e - d)‖ ≤ max K1 0 * max K2 0 * ((2 * R)⁻¹) ^ (∑ l, e l) := by
    intro d hd
    have hle : d ≤ e := Finset.mem_Iic.mp hd
    have hsum_add : ∑ l, d l + ∑ l, (e - d) l = ∑ l, e l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Nat.add_sub_cancel' (hle l)
    rw [norm_mul]
    have h1 := (hK1 d).trans (mul_le_mul_of_nonneg_right (le_max_left K1 0) (by positivity))
    have h2 := (hK2 (e - d)).trans (mul_le_mul_of_nonneg_right (le_max_left K2 0) (by positivity))
    calc ‖a d‖ * ‖a' (e - d)‖
        ≤ (max K1 0 * ((2 * R)⁻¹) ^ (∑ l, d l)) *
            (max K2 0 * ((2 * R)⁻¹) ^ (∑ l, (e - d) l)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = max K1 0 * max K2 0 * ((2 * R)⁻¹) ^ (∑ l, d l + ∑ l, (e - d) l) := by
          rw [pow_add]; ring
      _ = max K1 0 * max K2 0 * ((2 * R)⁻¹) ^ (∑ l, e l) := by rw [hsum_add]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Iic e).card : ℝ) ≤ (2 : ℝ) ^ (∑ l, e l) := by
    have hIic : (Finset.Iic e).card = ∏ l, (e l + 1) := by
      change (Fintype.piFinset fun l => Finset.Iic (e l)).card = ∏ l, (e l + 1)
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun l _ => by simp
    rw [hIic, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
    gcongr with l
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e l))
  calc ((Finset.Iic e).card : ℝ) * (max K1 0 * max K2 0 * ((2 * R)⁻¹) ^ (∑ l, e l))
      ≤ (2 : ℝ) ^ (∑ l, e l) * (max K1 0 * max K2 0 * ((2 * R)⁻¹) ^ (∑ l, e l)) := by gcongr
    _ = max K1 0 * max K2 0 * (2 * (2 * R)⁻¹) ^ (∑ l, e l) := by
        rw [mul_left_comm, ← mul_pow]
    _ = max K1 0 * max K2 0 * (R⁻¹) ^ (∑ l, e l) := by field_simp [hRpos.ne']

private lemma dec_derA {j : ℕ} (i : Fin (j + 1)) {a : Arr j} (ha : Dec a) :
    Dec (derA i a) := by
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨K, hK⟩ := ha (2 * R) (by linarith)
  refine ⟨max K 0, fun e => ?_⟩
  rw [derA, norm_mul]
  have hnorm_c : ‖((e i : ℂ) + 1)‖ = (e i + 1 : ℝ) := by
    rw [show (e i : ℂ) + 1 = ((e i + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; rfl
  rw [hnorm_c]
  have hsum_upd : ∑ l, Function.update e i (e i + 1) l = (∑ l, e l) + 1 := by
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove e i, Function.update_self]
    have hrest : ∑ k : Fin j, Function.update e i (e i + 1) (i.succAbove k) =
        ∑ k : Fin j, e (i.succAbove k) :=
      Finset.sum_congr rfl fun k _ => Function.update_of_ne (Fin.succAbove_ne i k) _ e
    rw [hrest]; ring
  have hb := (hK (Function.update e i (e i + 1))).trans
    (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))
  rw [hsum_upd] at hb
  have hle : (e i + 1 : ℝ) ≤ (2 : ℝ) ^ ((∑ l, e l) + 1) := by
    have hei : e i ≤ ∑ l, e l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (Nat.add_le_add_right hei 1).trans Nat.lt_two_pow_self.le
  calc (e i + 1 : ℝ) * ‖a (Function.update e i (e i + 1))‖
      ≤ (2 : ℝ) ^ ((∑ l, e l) + 1) * (max K 0 * ((2 * R)⁻¹) ^ ((∑ l, e l) + 1)) :=
        mul_le_mul hle hb (norm_nonneg _) (by positivity)
    _ = max K 0 * (2 * (2 * R)⁻¹) ^ ((∑ l, e l) + 1) := by
        rw [mul_left_comm, ← mul_pow]
    _ = max K 0 * (R⁻¹) ^ ((∑ l, e l) + 1) := by field_simp [hRpos.ne']
    _ = max K 0 * (R⁻¹) ^ (∑ l, e l) * R⁻¹ := by rw [pow_succ]; ring
    _ ≤ max K 0 * (R⁻¹) ^ (∑ l, e l) := by
        have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
        exact mul_le_of_le_one_right (by positivity) this

private lemma decF_famOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : DecF (famOf k c) := by
  intro j s R hR
  by_cases hjk : j = k
  · refine ⟨‖c (hjk ▸ patOf j s)‖, fun d => ?_⟩
    by_cases hd : d = 0
    · simp [famOf, hjk, hd]
    · simp only [famOf, dite_eq_left hjk, ite_eq_right hd, norm_zero]; positivity
  · refine ⟨0, fun d => ?_⟩; simp only [famOf, dite_eq_right hjk, norm_zero]; positivity

private lemma decF_opI0 {Φ : Fam} (hΦ : DecF Φ) : DecF (opI0 Φ) := fun j s =>
  dec_sum Finset.univ fun i _ => dec_insG i (hΦ (j + 1) (i, s))

private lemma decF_opI (ξ : ℤ) {Φ : Fam} (hΦ : DecF Φ) : DecF (opI ξ Φ) := fun j s =>
  dec_sum Finset.univ fun i _ => dec_insG i (dec_mulA (dec_chiA ξ (i.1 + 1)) (hΦ (j + 1) (i, s)))

private lemma decF_opD (ξ : ℤ) {Φ : Fam} (hΦ : DecF Φ) : DecF (opD ξ Φ) := fun j s =>
  dec_sum Finset.univ fun i _ => dec_mulA (dec_gapA ξ i) (dec_derA i (hΦ j s))

private lemma decF_add {Φ Ψ : Fam} (hΦ : DecF Φ) (hΨ : DecF Ψ) : DecF (Φ + Ψ) := fun j s =>
  dec_add (hΦ j s) (hΨ j s)

private lemma decF_smul (c : ℂ) {Φ : Fam} (hΦ : DecF Φ) : DecF (c • Φ) := fun j s =>
  dec_smul c (hΦ j s)

private lemma decF_opI0_iter {Φ : Fam} (hΦ : DecF Φ) : ∀ h : ℕ, DecF (opI0^[h] Φ)
  | 0 => hΦ
  | h + 1 => by rw [Function.iterate_succ_apply']; exact decF_opI0 (decF_opI0_iter hΦ h)

private lemma decF_expI0 (k : ℕ) (s : ℝ) {Φ : Fam} (hΦ : DecF Φ) : DecF (expI0 k s Φ) := by
  intro j t
  have heq : expI0 k s Φ j t = ∑ h ∈ range (k + 1),
      ((s : ℂ) ^ h / (h.factorial : ℂ)) • opI0^[h] Φ j t := by
    ext d; simp [expI0, Finset.sum_apply, Pi.smul_apply]
  rw [heq]
  exact dec_sum _ fun h _ => dec_smul _ (decF_opI0_iter hΦ h j t)

private lemma intervalIntegral_pow_eq (b : ℕ) (X : ℝ) :
    ∫ t in (0 : ℝ)..X, t ^ b = X ^ (b + 1) / ((b + 1 : ℕ) : ℝ) := by
  induction b with
  | zero =>
    simp [intervalIntegral.integral_const]
  | succ b ih =>
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb2 : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => t ^ (b + 1))
      (u' := fun t : ℝ => ((b + 1 : ℕ) : ℝ) * t ^ b)
      (v := fun t : ℝ => t)
      (v' := fun _ : ℝ => (1 : ℝ))
      (a := 0) (b := X)
      (fun t _ => ((hasDerivAt_id t).pow (b + 1)).congr_deriv (by simp))
      (fun t _ => hasDerivAt_id t)
      (((continuous_id.pow b).const_mul _).intervalIntegrable 0 X)
      intervalIntegrable_const
    have hL : ∫ t in (0 : ℝ)..X, t ^ (b + 1) * (1 : ℝ) = ∫ t in (0 : ℝ)..X, t ^ (b + 1) := by
      simp
    have hR : ∫ t in (0 : ℝ)..X, ((b + 1 : ℕ) : ℝ) * t ^ b * t =
        ((b + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..X, t ^ (b + 1) := by
      have heq : ∀ t : ℝ, ((b + 1 : ℕ) : ℝ) * t ^ b * t = ((b + 1 : ℕ) : ℝ) * t ^ (b + 1) := by
        intro t; ring
      simp_rw [heq, intervalIntegral.integral_const_mul]
    have h0 : (0 : ℝ) ^ (b + 1) = 0 := zero_pow (by omega)
    rw [hL, hR, h0] at h_ibp
    have hmul : ((b + 2 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..X, t ^ (b + 1) = X ^ (b + 2) := by
      have : ((b + 2 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this]; linarith [h_ibp, show X ^ (b + 1) * X = X ^ (b + 2) by ring]
    have : ∫ t in (0 : ℝ)..X, t ^ (b + 1) = X ^ (b + 2) / ((b + 2 : ℕ) : ℝ) := by
      field_simp [hb2]; linarith [hmul]
    exact this

private lemma intervalIntegral_pow_mul_sub_pow (b b' : ℕ) (X : ℝ) :
    ∫ t in (0 : ℝ)..X, t ^ b * (X - t) ^ b' =
      ((b.factorial * b'.factorial : ℕ) : ℝ) / (((b + b' + 1).factorial : ℕ) : ℝ) *
        X ^ (b + b' + 1) := by
  induction b' generalizing b with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero]
    rw [intervalIntegral_pow_eq]
    have hb : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
    rw [hb, Nat.factorial_succ]
    push_cast
    have hne : ((b : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  | succ b' ih =>
    have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (X - t) ^ (b' + 1))
      (u' := fun t : ℝ => -((b' + 1 : ℕ) : ℝ) * (X - t) ^ b')
      (v := fun t : ℝ => t ^ (b + 1) / ((b + 1 : ℕ) : ℝ))
      (v' := fun t : ℝ => t ^ b)
      (a := 0) (b := X)
      (fun t _ => by
        have h := (((hasDerivAt_const t X).sub (hasDerivAt_id t)).pow (b' + 1))
        exact h.congr_deriv (by simp; ring))
      (fun t _ => by
        have h := ((hasDerivAt_id t).pow (b + 1)).div_const ((b + 1 : ℕ) : ℝ)
        exact h.congr_deriv (by
          have hne : (b : ℝ) + 1 ≠ 0 := by positivity
          simp; field_simp [hne]))
      (((continuous_const.sub continuous_id).pow b').const_mul _ |>.intervalIntegrable 0 X)
      ((continuous_id.pow b).intervalIntegrable 0 X)
    have h_ibp' : ∫ t in (0 : ℝ)..X, (X - t) ^ (b' + 1) * t ^ b =
        ((b' + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) *
          ∫ t in (0 : ℝ)..X, t ^ (b + 1) * (X - t) ^ b' := by
      have h1 : ∫ t in (0 : ℝ)..X, (X - t) ^ (b' + 1) * t ^ b =
          -∫ t in (0 : ℝ)..X, -((b' + 1 : ℕ) : ℝ) * (X - t) ^ b' *
            (t ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) := by
        rw [h_ibp]
        have h0 : (0 : ℝ) ^ (b + 1) = 0 := zero_pow (by omega)
        simp [h0]
      rw [h1]
      have hcongr : ∀ t, -((b' + 1 : ℕ) : ℝ) * (X - t) ^ b' *
          (t ^ (b + 1) / ((b + 1 : ℕ) : ℝ)) =
          (-((b' + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) * (t ^ (b + 1) * (X - t) ^ b') := by
        intro t; ring
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
      ring
    have hswap : ∫ t in (0 : ℝ)..X, t ^ b * (X - t) ^ (b' + 1) =
        ∫ t in (0 : ℝ)..X, (X - t) ^ (b' + 1) * t ^ b :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hswap, h_ibp', ih (b := b + 1)]
    have hidx : b + 1 + b' = b + (b' + 1) := by omega
    rw [hidx]
    have hfac_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ b
    have hfac_b' : ((b' + 1).factorial : ℝ) = ((b' + 1 : ℕ) : ℝ) * (b'.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ b'
    have hsum_ne : (((b + (b' + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_mul]
    rw [hfac_b, hfac_b']
    field_simp [hb1, hsum_ne]

private def splitW {j : ℕ} (i : Fin (j + 1)) (t : ℝ) (x : Fin (j + 1) → ℝ) : Fin (j + 2) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i.castSucc t (Function.update x i (x i - t))

private lemma evP_insG {j : ℕ} (i : Fin (j + 1)) {a : Arr (j + 1)} (ha : Dec a)
    {x : Fin (j + 1) → ℝ} (hx : ∀ l, x l ∈ Set.Icc (0 : ℝ) 1) :
    evP (insG i a) x = ∫ t in (0 : ℝ)..x i, evP a (splitW i t x) := by
  have hxi0 : 0 ≤ x i := (hx i).1
  have hxi1 : x i ≤ 1 := (hx i).2
  have hterm_eq : ∀ (d : Fin (j + 2) → ℕ) (t : ℝ),
      a d * ∏ l, (splitW i t x l : ℂ) ^ d l =
        a d * (∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ d (i.castSucc.succAbove (i.succAbove r))) *
          (((t ^ d i.castSucc * (x i - t) ^ d i.succ : ℝ) : ℂ)) := by
    intro d t
    rw [splitW, Fin.prod_univ_succAbove _ i.castSucc, Fin.insertNth_apply_same]
    have htail : ∏ k : Fin (j + 1),
        (Fin.insertNth (α := fun _ => ℝ) i.castSucc t (Function.update x i (x i - t))
          (i.castSucc.succAbove k) : ℂ) ^ d (i.castSucc.succAbove k) =
        ∏ k : Fin (j + 1), (Function.update x i (x i - t) k : ℂ) ^ d (i.castSucc.succAbove k) :=
      Finset.prod_congr rfl fun k _ => by simp [Fin.insertNth_apply_succAbove]
    rw [htail, Fin.prod_univ_succAbove _ i, Function.update_self]
    have hsucc : i.castSucc.succAbove i = i.succ := by
      apply Fin.succAbove_of_le_castSucc
      exact Fin.le_def.mpr (by simp)
    rw [hsucc]
    have hrest : ∏ r : Fin j,
        (Function.update x i (x i - t) (i.succAbove r) : ℂ) ^
          d (i.castSucc.succAbove (i.succAbove r)) =
        ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ d (i.castSucc.succAbove (i.succAbove r)) :=
      Finset.prod_congr rfl fun r _ => by rw [Function.update_of_ne (Fin.succAbove_ne i r)]
    rw [hrest]
    push_cast
    ring
  have hnorm_le : ∀ (d : Fin (j + 2) → ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) (x i) →
      ‖a d * ∏ l, (splitW i t x l : ℂ) ^ d l‖ ≤ ‖a d‖ := by
    intro d t ht
    rw [norm_mul, norm_prod]
    have hprod : ∏ l : Fin (j + 2), ‖(splitW i t x l : ℂ) ^ d l‖ ≤ 1 := by
      have hle1 : ∀ l : Fin (j + 2), ‖(splitW i t x l : ℂ) ^ d l‖ ≤ 1 := by
        intro l
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        refine pow_le_one₀ (abs_nonneg _) ?_
        by_cases hl : l = i.castSucc
        · subst hl; simp only [splitW, Fin.insertNth_apply_same]
          rw [abs_of_nonneg ht.1.le]; exact ht.2.trans hxi1
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
          simp only [splitW, Fin.insertNth_apply_succAbove]
          by_cases hk : k = i
          · subst hk; simp only [Function.update_self]
            rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hxi1]
          · simp only [Function.update_of_ne hk]
            rw [abs_of_nonneg (hx k).1]; exact (hx k).2
      exact Finset.prod_induction _ (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        ⟨zero_le_one, le_rfl⟩ (fun l _ => ⟨norm_nonneg _, hle1 l⟩) |>.2
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  have hcont : ∀ d : Fin (j + 2) → ℕ,
      Continuous fun t : ℝ => a d * ∏ l, (splitW i t x l : ℂ) ^ d l := by
    intro d
    have heq : (fun t : ℝ => a d * ∏ l, (splitW i t x l : ℂ) ^ d l) =
        fun t : ℝ => a d * (∏ r : Fin j,
          (x (i.succAbove r) : ℂ) ^ d (i.castSucc.succAbove (i.succAbove r))) *
          (((t ^ d i.castSucc * (x i - t) ^ d i.succ : ℝ) : ℂ)) := funext (hterm_eq d)
    rw [heq]
    fun_prop
  have hF_int : ∀ d : Fin (j + 2) → ℕ,
      Integrable (fun t : ℝ => a d * ∏ l, (splitW i t x l : ℂ) ^ d l)
        (volume.restrict (Set.Ioc 0 (x i))) :=
    fun d => (hcont d).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsum_a : Summable fun d : Fin (j + 2) → ℕ => ‖a d‖ := by
    obtain ⟨K, hK⟩ := ha 2 (by norm_num)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d =>
      (hK d).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)))
      ((summable_pow_sum_fin (n := j + 2) (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _)
  have hF_sum : Summable fun d : Fin (j + 2) → ℕ =>
      ∫ t in Set.Ioc 0 (x i), ‖a d * ∏ l, (splitW i t x l : ℂ) ^ d l‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun d => ?_) hsum_a
    calc ∫ t in Set.Ioc 0 (x i), ‖a d * ∏ l, (splitW i t x l : ℂ) ^ d l‖
        ≤ ∫ _ in Set.Ioc 0 (x i), ‖a d‖ :=
          setIntegral_mono_on (hF_int d).norm (integrableOn_const (by simp)) measurableSet_Ioc
            (fun t ht => hnorm_le d t ht)
      _ = x i * ‖a d‖ := by simp [max_eq_left hxi0]
      _ ≤ 1 * ‖a d‖ := mul_le_mul_of_nonneg_right hxi1 (norm_nonneg _)
      _ = ‖a d‖ := one_mul _
  rw [intervalIntegral.integral_of_le hxi0]
  simp_rw [evP]
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
  have hterm_int : ∀ d : Fin (j + 2) → ℕ,
      ∫ t in Set.Ioc 0 (x i), a d * ∏ l, (splitW i t x l : ℂ) ^ d l =
        a d * (((d i.castSucc).factorial * (d i.succ).factorial : ℕ) : ℂ) /
          (((d i.castSucc + d i.succ + 1).factorial : ℕ) : ℂ) *
          (x i : ℂ) ^ (d i.castSucc + d i.succ + 1) *
          ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ d (i.castSucc.succAbove (i.succAbove r)) := by
    intro d
    rw [← intervalIntegral.integral_of_le hxi0]
    simp_rw [hterm_eq d]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral_pow_mul_sub_pow]
    push_cast
    ring
  simp_rw [hterm_int]
  have hsum_rhs : Summable fun d : Fin (j + 2) → ℕ =>
      a d * (((d i.castSucc).factorial * (d i.succ).factorial : ℕ) : ℂ) /
        (((d i.castSucc + d i.succ + 1).factorial : ℕ) : ℂ) *
        (x i : ℂ) ^ (d i.castSucc + d i.succ + 1) *
        ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ d (i.castSucc.succAbove (i.succAbove r)) := by
    have h1 := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).summable
    exact h1.congr fun d => hterm_int d
  let S := Σ e : {e : Fin (j + 1) → ℕ // e i ≠ 0},
    {p : ℕ × ℕ // p ∈ antidiagonal (e.1 i - 1)}
  have hsucc : i.castSucc.succAbove i = i.succ := Fin.succAbove_of_le_castSucc i.castSucc i le_rfl
  have hSmk : ∀ {e₁ e₂ : {e : Fin (j + 1) → ℕ // e i ≠ 0}} (he : e₁ = e₂)
      {p₁ : {p : ℕ × ℕ // p ∈ antidiagonal (e₁.1 i - 1)}}
      {p₂ : {p : ℕ × ℕ // p ∈ antidiagonal (e₂.1 i - 1)}},
      p₁.1 = p₂.1 → (⟨e₁, p₁⟩ : S) = ⟨e₂, p₂⟩ := by
    rintro e _ rfl ⟨p, hp⟩ ⟨q, hq⟩ rfl; rfl
  let eqv : S ≃ (Fin (j + 2) → ℕ) :=
    { toFun := fun ⟨e, p, _⟩ => split i p.1 p.2 e.1
      invFun := fun d =>
        ⟨⟨Function.update (fun k => d (i.castSucc.succAbove k)) i (d i.castSucc + d i.succ + 1),
          by simp⟩,
         ⟨(d i.castSucc, d i.succ), by simp [Finset.mem_antidiagonal]⟩⟩
      left_inv := fun ⟨⟨e, he⟩, ⟨⟨b, b'⟩, hp⟩⟩ => by
        have hbp : b + b' = e i - 1 := Finset.mem_antidiagonal.mp hp
        have h1 : split i b b' e i.castSucc = b := by simp [split]
        have h2 : split i b b' e i.succ = b' := by
          rw [← hsucc]; simp [split]
        have he_eq : Function.update (fun k => split i b b' e (i.castSucc.succAbove k)) i
            (split i b b' e i.castSucc + split i b b' e i.succ + 1) = e := by
          funext k
          by_cases hk : k = i
          · subst hk; simp [h1, h2]; omega
          · simp [Function.update_of_ne hk, split, Fin.insertNth_apply_succAbove]
        exact hSmk (Subtype.ext he_eq) (Prod.ext h1 h2)
      right_inv := fun d => by
        funext l
        by_cases hl : l = i.castSucc
        · subst hl; simp [split]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
          simp only [split, Fin.insertNth_apply_succAbove]
          by_cases hk : k = i
          · subst hk; rw [Function.update_self, hsucc]
          · simp [Function.update_of_ne hk] }
  rw [← eqv.tsum_eq]
  have hS : Summable fun s : S =>
      a (eqv s) * ((((eqv s) i.castSucc).factorial * ((eqv s) i.succ).factorial : ℕ) : ℂ) /
        ((((eqv s) i.castSucc + (eqv s) i.succ + 1).factorial : ℕ) : ℂ) *
        (x i : ℂ) ^ ((eqv s) i.castSucc + (eqv s) i.succ + 1) *
        ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ (eqv s) (i.castSucc.succAbove (i.succAbove r)) :=
    eqv.summable_iff.mpr hsum_rhs
  rw [hS.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  have hinner : ∀ e : {e : Fin (j + 1) → ℕ // e i ≠ 0},
      (∑' p : {p : ℕ × ℕ // p ∈ antidiagonal (e.1 i - 1)},
        a (eqv ⟨e, p⟩) * ((((eqv ⟨e, p⟩) i.castSucc).factorial *
            ((eqv ⟨e, p⟩) i.succ).factorial : ℕ) : ℂ) /
          ((((eqv ⟨e, p⟩) i.castSucc + (eqv ⟨e, p⟩) i.succ + 1).factorial : ℕ) : ℂ) *
          (x i : ℂ) ^ ((eqv ⟨e, p⟩) i.castSucc + (eqv ⟨e, p⟩) i.succ + 1) *
          ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^
            (eqv ⟨e, p⟩) (i.castSucc.succAbove (i.succAbove r))) =
      insG i a e.1 * ∏ k, (x k : ℂ) ^ e.1 k := by
    rintro ⟨e, he⟩
    rw [tsum_fintype]
    simp only [eqv, Equiv.coe_fn_mk, insG, ite_eq_right he, Finset.sum_mul]
    have hcoe : (∑ p : ↥(antidiagonal (e i - 1)),
        a (split i p.1.1 p.1.2 e) *
          (((split i p.1.1 p.1.2 e i.castSucc).factorial *
              (split i p.1.1 p.1.2 e i.succ).factorial : ℕ) : ℂ) /
          (((split i p.1.1 p.1.2 e i.castSucc +
              split i p.1.1 p.1.2 e i.succ + 1).factorial : ℕ) : ℂ) *
          (x i : ℂ) ^ (split i p.1.1 p.1.2 e i.castSucc + split i p.1.1 p.1.2 e i.succ + 1) *
          ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^
            split i p.1.1 p.1.2 e (i.castSucc.succAbove (i.succAbove r))) =
        ∑ p ∈ antidiagonal (e i - 1),
          a (split i p.1 p.2 e) *
            (((split i p.1 p.2 e i.castSucc).factorial *
                (split i p.1 p.2 e i.succ).factorial : ℕ) : ℂ) /
            (((split i p.1 p.2 e i.castSucc +
                split i p.1 p.2 e i.succ + 1).factorial : ℕ) : ℂ) *
            (x i : ℂ) ^ (split i p.1 p.2 e i.castSucc + split i p.1 p.2 e i.succ + 1) *
            ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^
              split i p.1 p.2 e (i.castSucc.succAbove (i.succAbove r)) :=
      Finset.sum_coe_sort (antidiagonal (e i - 1)) fun p =>
        a (split i p.1 p.2 e) *
          (((split i p.1 p.2 e i.castSucc).factorial *
              (split i p.1 p.2 e i.succ).factorial : ℕ) : ℂ) /
          (((split i p.1 p.2 e i.castSucc +
              split i p.1 p.2 e i.succ + 1).factorial : ℕ) : ℂ) *
          (x i : ℂ) ^ (split i p.1 p.2 e i.castSucc + split i p.1 p.2 e i.succ + 1) *
          ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^
            split i p.1 p.2 e (i.castSucc.succAbove (i.succAbove r))
    refine hcoe.trans (Finset.sum_congr rfl fun p hp => ?_)
    have hbp : p.1 + p.2 = e i - 1 := Finset.mem_antidiagonal.mp hp
    have hbadd : p.1 + p.2 + 1 = e i := by omega
    have h1 : split i p.1 p.2 e i.castSucc = p.1 := by simp [split]
    have h2 : split i p.1 p.2 e i.succ = p.2 := by
      rw [← hsucc]; simp [split]
    have h3 : ∀ r : Fin j,
        split i p.1 p.2 e (i.castSucc.succAbove (i.succAbove r)) = e (i.succAbove r) := by
      intro r
      simp [split, Fin.insertNth_apply_succAbove]
    have hprod_e : (∏ k : Fin (j + 1), (x k : ℂ) ^ e k) =
        (x i : ℂ) ^ e i * ∏ r : Fin j, (x (i.succAbove r) : ℂ) ^ e (i.succAbove r) :=
      Fin.prod_univ_succAbove _ i
    simp_rw [h1, h2, h3, hbadd, hprod_e]
    ring
  simp_rw [hinner]
  have hsub : (∑' b : {e : Fin (j + 1) → ℕ // e i ≠ 0}, insG i a b.1 * ∏ k, (x k : ℂ) ^ b.1 k) =
      ∑' e : Fin (j + 1) → ℕ,
        ({e : Fin (j + 1) → ℕ | e i ≠ 0} : Set (Fin (j + 1) → ℕ)).indicator
          (fun e => insG i a e * ∏ k, (x k : ℂ) ^ e k) e :=
    tsum_subtype {e : Fin (j + 1) → ℕ | e i ≠ 0} (fun e => insG i a e * ∏ k, (x k : ℂ) ^ e k)
  refine (tsum_congr fun e => ?_).trans hsub.symm
  by_cases he : e i ≠ 0
  · simp [Set.indicator_of_mem (show e ∈ {e : Fin (j + 1) → ℕ | e i ≠ 0} from he)]
  · push Not at he
    have hnot : e ∉ {e : Fin (j + 1) → ℕ | e i ≠ 0} := by simp [he]
    simp [insG, he]

private noncomputable def gapLo {j : ℕ} (w : Fin j → ℝ) (i : Fin (j + 1)) : ℝ :=
  if h : 0 < i.1 then w (Tuple.sort w ⟨i.1 - 1, by omega⟩) else 0

private noncomputable def gapHi {j : ℕ} (w : Fin j → ℝ) (i : Fin (j + 1)) : ℝ :=
  if h : i.1 < j then w (Tuple.sort w ⟨i.1, h⟩) else 1

private lemma gapsOf_eq_sub {j : ℕ} (w : Fin j → ℝ) (i : Fin (j + 1)) :
    gapsOf w i = gapHi w i - gapLo w i := rfl

private lemma gapLo_le_gapHi {j : ℕ} {w : Fin j → ℝ} (hw : ∀ p, w p ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (j + 1)) : gapLo w i ≤ gapHi w i := by
  unfold gapLo gapHi
  split_ifs with h1 h2
  · exact Tuple.monotone_sort w (Fin.mk_le_mk.mpr (by omega))
  · exact (hw _).2
  · exact (hw _).1
  · norm_num

private lemma gapsOf_mem_Icc {j : ℕ} {w : Fin j → ℝ} (hw : w ∈ cube j)
    (i : Fin (j + 1)) : gapsOf w i ∈ Set.Icc (0 : ℝ) 1 := by
  have hwc : ∀ p, w p ∈ Set.Icc (0 : ℝ) 1 := fun p => hw p (Set.mem_univ p)
  rw [gapsOf_eq_sub]
  constructor
  · linarith [gapLo_le_gapHi hwc i]
  · have hlo : 0 ≤ gapLo w i := by
      unfold gapLo; split_ifs
      · exact (hwc _).1
      · norm_num
    have hhi : gapHi w i ≤ 1 := by
      unfold gapHi; split_ifs
      · exact (hwc _).2
      · norm_num
    linarith

private lemma sum_gapsOf_lt {j : ℕ} (w : Fin j → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ j),
      ∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t), gapsOf w l =
        gapLo w ⟨t, by omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro _; simp [gapLo]
  | succ t ih =>
    intro ht
    have hfilt : Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t + 1) =
        insert ⟨t, by omega⟩ (Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨t, by omega⟩ : Fin (j + 1)) ∉
        Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih (by omega), gapsOf_eq_sub]
    have hhi : gapHi w ⟨t, by omega⟩ = gapLo w ⟨t + 1, by omega⟩ := by
      unfold gapHi gapLo
      have h1 : t < j := by omega
      have h2 : 0 < t + 1 := by omega
      rw [dite_eq_left h1, dite_eq_left h2]
      simp
    linarith

private lemma patOf_succ_symm_at {j : ℕ} (i : Fin (j + 1)) (s : Slots j) :
    (patOf (j + 1) (i, s)).symm i = 0 :=
  (patOf (j + 1) (i, s)).symm_apply_eq.mpr (patOf_zero i s).symm

private lemma patOf_succ_symm_below {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    (m : Fin j) (hm : m.1 < i.1) :
    (patOf (j + 1) (i, s)).symm m.castSucc = ((patOf j s).symm m).succ := by
  refine (patOf (j + 1) (i, s)).symm_apply_eq.mpr ?_
  rw [patOf_succ, Equiv.apply_symm_apply]
  exact (Fin.succAbove_of_castSucc_lt i m (Fin.lt_def.mpr hm)).symm

private lemma patOf_succ_symm_above {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    (m : Fin j) (hm : i.1 ≤ m.1) :
    (patOf (j + 1) (i, s)).symm m.succ = ((patOf j s).symm m).succ := by
  refine (patOf (j + 1) (i, s)).symm_apply_eq.mpr ?_
  rw [patOf_succ, Equiv.apply_symm_apply]
  exact (Fin.succAbove_of_le_castSucc i m (Fin.le_def.mpr hm)).symm

private lemma cons_injective {j : ℕ} {x : ℝ} {w : Fin j → ℝ}
    (hw : Function.Injective w) (hx : ∀ p, x ≠ w p) :
    Function.Injective (Fin.cons (α := fun _ => ℝ) x w) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b' => exact absurd (by simpa using hab) (hx b')
  | succ a' =>
    cases b using Fin.cases with
    | zero => exact absurd (by simpa using hab.symm) (hx a')
    | succ b' => exact congrArg Fin.succ (hw (by simpa using hab))

private lemma sort_eq_of_ordOf_eq {j : ℕ} {w : Fin j → ℝ} {π : Equiv.Perm (Fin j)}
    (h : ordOf w = π) : Tuple.sort w = π.symm := by
  have : (Tuple.sort w)⁻¹ = π := h
  rw [← this]; rfl

private lemma cons_patOf_succ_symm {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    (x : ℝ) (w : Fin j → ℝ) (r : Fin (j + 1)) :
    Fin.cons (α := fun _ => ℝ) x w ((patOf (j + 1) (i, s)).symm r) =
      if h1 : r.1 < i.1 then w ((patOf j s).symm ⟨r.1, by omega⟩)
      else if h2 : r.1 = i.1 then x
      else w ((patOf j s).symm ⟨r.1 - 1, by have := r.2; omega⟩) := by
  by_cases h1 : r.1 < i.1
  · rw [dite_eq_left h1]
    let m : Fin j := ⟨r.1, by omega⟩
    have hcs : m.castSucc = r := Fin.ext rfl
    have hsym : (patOf (j + 1) (i, s)).symm r = ((patOf j s).symm m).succ :=
      (congrArg (patOf (j + 1) (i, s)).symm hcs.symm).trans
        (patOf_succ_symm_below i s m h1)
    rw [hsym]; rfl
  · rw [dite_eq_right h1]
    by_cases h2 : r.1 = i.1
    · rw [dite_eq_left h2]
      have hsym : (patOf (j + 1) (i, s)).symm r = 0 := by
        rw [Fin.ext h2]; exact patOf_succ_symm_at i s
      rw [hsym]; rfl
    · rw [dite_eq_right h2]
      let m : Fin j := ⟨r.1 - 1, by have := r.2; omega⟩
      have hr : m.succ = r := Fin.ext (by change r.1 - 1 + 1 = r.1; omega)
      have hsym : (patOf (j + 1) (i, s)).symm r = ((patOf j s).symm m).succ :=
        (congrArg (patOf (j + 1) (i, s)).symm hr.symm).trans
          (patOf_succ_symm_above i s m (by change i.1 ≤ r.1 - 1; omega))
      rw [hsym]; rfl

private lemma ordOf_cons_eq_iff {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    {x : ℝ} {w : Fin j → ℝ} (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    (hw : Function.Injective w) (hx : ∀ p, x ≠ w p) :
    ordOf (Fin.cons (α := fun _ => ℝ) x w) = patOf (j + 1) (i, s) ↔
      ordOf w = patOf j s ∧ gapLo w i < x ∧ x < gapHi w i := by
  have hinj := cons_injective hw hx
  let g : Fin (j + 1) → ℝ := fun r =>
    if h1 : r.1 < i.1 then w ((patOf j s).symm ⟨r.1, by omega⟩)
    else if h2 : r.1 = i.1 then x
    else w ((patOf j s).symm ⟨r.1 - 1, by have := r.2; omega⟩)
  have hcomp : Fin.cons (α := fun _ => ℝ) x w ∘ (patOf (j + 1) (i, s)).symm = g :=
    funext (cons_patOf_succ_symm i s x w)
  rw [ordOf_eq_iff_strictMono hinj, ordOf_eq_iff_strictMono hw, hcomp]
  constructor
  · intro hsm
    have hsmw : StrictMono (w ∘ (patOf j s).symm) := by
      intro a b hab
      let fa : Fin (j + 1) := if a.1 < i.1 then a.castSucc else a.succ
      let fb : Fin (j + 1) := if b.1 < i.1 then b.castSucc else b.succ
      have hlt : fa < fb := by
        change fa.1 < fb.1; dsimp only [fa, fb]
        split_ifs <;> simp <;> omega
      have hga : g fa = w ((patOf j s).symm a) := by
        dsimp only [g, fa]
        by_cases ha : a.1 < i.1
        · simp [ha]
        · simp [ha, show ¬(a.1 + 1 < i.1) by omega, show a.1 + 1 ≠ i.1 by omega]
      have hgb : g fb = w ((patOf j s).symm b) := by
        dsimp only [g, fb]
        by_cases hb : b.1 < i.1
        · simp [hb]
        · simp [hb, show ¬(b.1 + 1 < i.1) by omega, show b.1 + 1 ≠ i.1 by omega]
      simpa [hga, hgb] using hsm hlt
    have hsort : Tuple.sort w = (patOf j s).symm :=
      sort_eq_of_ordOf_eq ((ordOf_eq_iff_strictMono hw _).mpr hsmw)
    refine ⟨hsmw, ?_, ?_⟩
    · unfold gapLo
      split_ifs with h0
      · rw [hsort]
        have h := hsm (show (⟨i.1 - 1, by omega⟩ : Fin (j + 1)) < i from
          Fin.lt_def.mpr (by change i.1 - 1 < i.1; omega))
        have hga : g ⟨i.1 - 1, by omega⟩ = w ((patOf j s).symm ⟨i.1 - 1, by omega⟩) := by
          dsimp only [g]; rw [dite_eq_left (by omega)]
        have hgi : g i = x := by dsimp only [g]; simp
        linarith
      · exact hx01.1
    · unfold gapHi
      split_ifs with hlt
      · rw [hsort]
        have h := hsm (show i < ⟨i.1 + 1, by omega⟩ from
          Fin.lt_def.mpr (by change i.1 < i.1 + 1; omega))
        have hgi : g i = x := by dsimp only [g]; simp
        have hgb : g ⟨i.1 + 1, by omega⟩ = w ((patOf j s).symm ⟨i.1, hlt⟩) := by
          dsimp only [g]
          rw [dite_eq_right (by omega),
              dite_eq_right (by change i.1 + 1 ≠ i.1; omega)]
          simp
        linarith
      · exact hx01.2
  · rintro ⟨hsmw, hlo, hhi⟩
    have hsort : Tuple.sort w = (patOf j s).symm :=
      sort_eq_of_ordOf_eq ((ordOf_eq_iff_strictMono hw _).mpr hsmw)
    have hlo' : ∀ (a : Fin (j + 1)), a.1 < i.1 → g a < x := by
      intro a ha
      have hga : g a = w ((patOf j s).symm ⟨a.1, by omega⟩) := by
        dsimp only [g]; rw [dite_eq_left ha]
      have h0 : 0 < i.1 := by omega
      have hgap : w ((patOf j s).symm ⟨i.1 - 1, by omega⟩) < x := by
        simpa [gapLo, h0, hsort] using hlo
      have hle : w ((patOf j s).symm ⟨a.1, by omega⟩) ≤
          w ((patOf j s).symm ⟨i.1 - 1, by omega⟩) :=
        hsmw.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    have hhi' : ∀ (b : Fin (j + 1)), i.1 < b.1 → x < g b := by
      intro b hb
      have hgb : g b = w ((patOf j s).symm ⟨b.1 - 1, by have := b.2; omega⟩) := by
        dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hlt : i.1 < j := by have := b.2; omega
      have hgap : x < w ((patOf j s).symm ⟨i.1, hlt⟩) := by
        simpa [gapHi, hlt, hsort] using hhi
      have hle : w ((patOf j s).symm ⟨i.1, hlt⟩) ≤
          w ((patOf j s).symm ⟨b.1 - 1, by have := b.2; omega⟩) :=
        hsmw.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    intro a b hab
    have hlt : a.1 < b.1 := hab
    by_cases ha1 : a.1 < i.1
    · by_cases hb1 : b.1 < i.1
      · simp only [g, dite_eq_left ha1, dite_eq_left hb1]
        exact hsmw (Fin.mk_lt_mk.mpr hlt)
      · by_cases hb2 : b.1 = i.1
        · rw [show g b = x by dsimp only [g]; simp [hb2]]
          exact hlo' a ha1
        · exact (hlo' a ha1).trans (hhi' b (by omega))
    · by_cases ha2 : a.1 = i.1
      · rw [show g a = x by dsimp only [g]; simp [ha2]]
        exact hhi' b (by omega)
      · simp only [g, dite_eq_right ha1, dite_eq_right ha2,
          dite_eq_right (show ¬b.1 < i.1 by omega),
          dite_eq_right (show b.1 ≠ i.1 by omega)]
        exact hsmw (Fin.mk_lt_mk.mpr (by omega))

private lemma gapsOf_cons_eq_splitW {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    {x : ℝ} {w : Fin j → ℝ} (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    (hw : Function.Injective w) (hx : ∀ p, x ≠ w p)
    (hord : ordOf w = patOf j s) (hlo : gapLo w i < x) (hhi : x < gapHi w i) :
    gapsOf (Fin.cons (α := fun _ => ℝ) x w) = splitW i (x - gapLo w i) (gapsOf w) := by
  have hord' : ordOf (Fin.cons (α := fun _ => ℝ) x w) = patOf (j + 1) (i, s) :=
    (ordOf_cons_eq_iff i s hx01 hw hx).mpr ⟨hord, hlo, hhi⟩
  have hsw : Tuple.sort w = (patOf j s).symm := sort_eq_of_ordOf_eq hord
  have hsc : Tuple.sort (Fin.cons (α := fun _ => ℝ) x w) = (patOf (j + 1) (i, s)).symm :=
    sort_eq_of_ordOf_eq hord'
  let gc : Fin (j + 1) → ℝ := fun r =>
    if h1 : r.1 < i.1 then w ((patOf j s).symm ⟨r.1, by omega⟩)
    else if h2 : r.1 = i.1 then x
    else w ((patOf j s).symm ⟨r.1 - 1, by have := r.2; omega⟩)
  have hgc_eq : ∀ r : Fin (j + 1),
      Fin.cons (α := fun _ => ℝ) x w (Tuple.sort (Fin.cons (α := fun _ => ℝ) x w) r) = gc r :=
    fun r => by rw [hsc]; exact cons_patOf_succ_symm i s x w r
  have hgw_eq : ∀ r : Fin j, w (Tuple.sort w r) = w ((patOf j s).symm r) :=
    fun r => by rw [hsw]
  funext l
  change (if h : l.1 < j + 1 then Fin.cons (α := fun _ => ℝ) x w
      (Tuple.sort (Fin.cons (α := fun _ => ℝ) x w) ⟨l.1, h⟩) else 1) -
    (if h : 0 < l.1 then Fin.cons (α := fun _ => ℝ) x w
      (Tuple.sort (Fin.cons (α := fun _ => ℝ) x w) ⟨l.1 - 1, by omega⟩) else 0) =
    splitW i (x - gapLo w i) (gapsOf w) l
  simp_rw [hgc_eq]
  by_cases hl1 : l.1 < i.1
  · let k : Fin (j + 1) := ⟨l.1, by omega⟩
    have hl_eq : l = i.castSucc.succAbove k := by
      rw [Fin.succAbove_of_castSucc_lt i.castSucc k (Fin.lt_def.mpr hl1)]; rfl
    have hk_ne : k ≠ i := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
    have hrhs : splitW i (x - gapLo w i) (gapsOf w) l = gapsOf w k := by
      rw [hl_eq, splitW, Fin.insertNth_apply_succAbove, Function.update_of_ne hk_ne]
    rw [hrhs, gapsOf_eq_sub, gapHi, gapLo]
    have hup : (if h : l.1 < j + 1 then gc ⟨l.1, h⟩ else 1) =
        (if h : k.1 < j then w (Tuple.sort w ⟨k.1, h⟩) else 1) := by
      rw [dite_eq_left (by omega), dite_eq_left (by change l.1 < j; omega), hgw_eq]
      dsimp only [gc]; rw [dite_eq_left hl1]
    have hdn : (if h : 0 < l.1 then gc ⟨l.1 - 1, by omega⟩ else 0) =
        (if h : 0 < k.1 then w (Tuple.sort w ⟨k.1 - 1, by omega⟩) else 0) := by
      by_cases h0 : 0 < l.1
      · rw [dite_eq_left h0, dite_eq_left h0, hgw_eq]
        dsimp only [gc]; rw [dite_eq_left (by change l.1 - 1 < i.1; omega)]
      · rw [dite_eq_right h0, dite_eq_right h0]
    rw [hup, hdn]
  · by_cases hl2 : l.1 = i.1
    · have hl_eq : l = i.castSucc := Fin.ext hl2
      have hrhs : splitW i (x - gapLo w i) (gapsOf w) l = x - gapLo w i := by
        rw [hl_eq, splitW, Fin.insertNth_apply_same]
      rw [hrhs]
      have hup : (if h : l.1 < j + 1 then gc ⟨l.1, h⟩ else 1) = x := by
        rw [dite_eq_left (by omega)]; dsimp only [gc]
        rw [dite_eq_right hl1, dite_eq_left hl2]
      have hdn : (if h : 0 < l.1 then gc ⟨l.1 - 1, by omega⟩ else 0) = gapLo w i := by
        unfold gapLo
        by_cases h0 : 0 < l.1
        · rw [dite_eq_left h0, dite_eq_left (by omega), hgw_eq]
          dsimp only [gc]; rw [dite_eq_left (by change l.1 - 1 < i.1; omega)]
          congr 2; exact Fin.ext (by change l.1 - 1 = i.1 - 1; omega)
        · rw [dite_eq_right h0, dite_eq_right (by omega)]
      rw [hup, hdn]
    · by_cases hl3 : l.1 = i.1 + 1
      · have hsucc : i.castSucc.succAbove i = i.succ := Fin.succAbove_of_le_castSucc i.castSucc i le_rfl
        have hl_eq : l = i.castSucc.succAbove i := by
          rw [hsucc]; exact Fin.ext hl3
        have hrhs : splitW i (x - gapLo w i) (gapsOf w) l = gapHi w i - x := by
          rw [hl_eq, splitW, Fin.insertNth_apply_succAbove, Function.update_self, gapsOf_eq_sub]
          ring
        rw [hrhs]
        have hup : (if h : l.1 < j + 1 then gc ⟨l.1, h⟩ else 1) = gapHi w i := by
          unfold gapHi
          by_cases hlt : i.1 < j
          · rw [dite_eq_left (by omega), dite_eq_left hlt, hgw_eq]
            dsimp only [gc]
            rw [dite_eq_right (by change ¬(l.1 < i.1); omega),
                dite_eq_right (by change l.1 ≠ i.1; omega)]
            congr 2; exact Fin.ext (by change l.1 - 1 = i.1; omega)
          · rw [dite_eq_right (by omega), dite_eq_right hlt]
        have hdn : (if h : 0 < l.1 then gc ⟨l.1 - 1, by omega⟩ else 0) = x := by
          rw [dite_eq_left (by omega)]; dsimp only [gc]
          rw [dite_eq_right (by change ¬(l.1 - 1 < i.1); omega),
              dite_eq_left (by change l.1 - 1 = i.1; omega)]
        rw [hup, hdn]
      · let k : Fin (j + 1) := ⟨l.1 - 1, by have := l.2; omega⟩
        have hge : i.castSucc ≤ k.castSucc := Fin.le_def.mpr (by change i.1 ≤ l.1 - 1; omega)
        have hl_eq : l = i.castSucc.succAbove k := by
          rw [Fin.succAbove_of_le_castSucc i.castSucc k hge]
          exact Fin.ext (by change l.1 = l.1 - 1 + 1; omega)
        have hk_ne : k ≠ i := fun h => by have := congrArg Fin.val h; dsimp [k] at this; omega
        have hrhs : splitW i (x - gapLo w i) (gapsOf w) l = gapsOf w k := by
          rw [hl_eq, splitW, Fin.insertNth_apply_succAbove, Function.update_of_ne hk_ne]
        rw [hrhs, gapsOf_eq_sub, gapHi, gapLo]
        have hup : (if h : l.1 < j + 1 then gc ⟨l.1, h⟩ else 1) =
            (if h : k.1 < j then w (Tuple.sort w ⟨k.1, h⟩) else 1) := by
          by_cases hlt : l.1 < j + 1
          · rw [dite_eq_left hlt, dite_eq_left (by change l.1 - 1 < j; omega), hgw_eq]
            dsimp only [gc]
            rw [dite_eq_right (by change ¬(l.1 < i.1); omega),
                dite_eq_right (by change l.1 ≠ i.1; omega)]
          · rw [dite_eq_right hlt, dite_eq_right (by change ¬(l.1 - 1 < j); omega)]
        have hdn : (if h : 0 < l.1 then gc ⟨l.1 - 1, by omega⟩ else 0) =
            (if h : 0 < k.1 then w (Tuple.sort w ⟨k.1 - 1, by omega⟩) else 0) := by
          rw [dite_eq_left (by omega), dite_eq_left (by change 0 < l.1 - 1; omega), hgw_eq]
          dsimp only [gc]
          rw [dite_eq_right (by change ¬(l.1 - 1 < i.1); omega),
              dite_eq_right (by change l.1 - 1 ≠ i.1; omega)]
        rw [hup, hdn]

private lemma sum_gapsOf_cons_eq_x {j : ℕ} (i : Fin (j + 1)) (s : Slots j)
    {x : ℝ} {w : Fin j → ℝ} (hx01 : x ∈ Set.Ioo (0 : ℝ) 1)
    (hw : Function.Injective w) (hx : ∀ p, x ≠ w p)
    (hord : ordOf w = patOf j s) (hlo : gapLo w i < x) (hhi : x < gapHi w i) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin (j + 2) => l.1 < i.1 + 1),
      gapsOf (Fin.cons (α := fun _ => ℝ) x w) l = x := by
  rw [sum_gapsOf_lt _ (i.1 + 1) (by omega)]
  have hord' : ordOf (Fin.cons (α := fun _ => ℝ) x w) = patOf (j + 1) (i, s) :=
    (ordOf_cons_eq_iff i s hx01 hw hx).mpr ⟨hord, hlo, hhi⟩
  have hsc : Tuple.sort (Fin.cons (α := fun _ => ℝ) x w) = (patOf (j + 1) (i, s)).symm :=
    sort_eq_of_ordOf_eq hord'
  unfold gapLo
  rw [dite_eq_left (by change 0 < i.1 + 1; omega), hsc]
  have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (j + 1)) = i := Fin.ext (by simp)
  rw [hidx, patOf_succ_symm_at i s]; rfl

private lemma measure_coord_eq_zero {j : ℕ} (p : Fin j) (c : ℝ) :
    volume {w : Fin j → ℝ | w p = c} = 0 := by
  cases j with
  | zero => exact p.elim0
  | succ j =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) p
    have hpre : {w : Fin (j + 1) → ℝ | w p = c} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) p) ⁻¹'
          (({c} : Set ℝ) ×ˢ Set.univ) := by
      ext w; simp
    rw [hpre, hmp.measure_preimage ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma measure_eq_coords_zero {j : ℕ} {p q : Fin j} (hpq : p ≠ q) :
    volume {w : Fin j → ℝ | w p = w q} = 0 := by
  cases j with
  | zero => exact p.elim0
  | succ j =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) p
    obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hpq.symm
    let S : Set (ℝ × (Fin j → ℝ)) := {z | z.1 = z.2 q'}
    have hpre : {w : Fin (j + 1) → ℝ | w p = w q} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) p) ⁻¹' S := by
      ext w
      have hremove : p.removeNth w q' = w q := by
        rw [← hq']; rfl
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      change w p = w q ↔ w p = p.removeNth w q'
      rw [hremove]
    have hS : MeasurableSet S :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply q').comp measurable_snd)
    rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm hS]
    simp [S]

private lemma ae_cube_good (j : ℕ) :
    ∀ᵐ w : Fin j → ℝ ∂(volume.restrict (cube j)),
      w ∈ cube j ∧ Function.Injective w ∧ ∀ p, w p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem : ∀ᵐ w : Fin j → ℝ ∂(volume.restrict (cube j)), w ∈ cube j :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have h0 : ∀ᵐ w : Fin j → ℝ, ∀ p : Fin j, w p ≠ 0 :=
    ae_all_iff.mpr fun p => by
      rw [ae_iff]; push_neg; exact measure_coord_eq_zero p 0
  have h1 : ∀ᵐ w : Fin j → ℝ, ∀ p : Fin j, w p ≠ 1 :=
    ae_all_iff.mpr fun p => by
      rw [ae_iff]; push_neg; exact measure_coord_eq_zero p 1
  have hinj : ∀ᵐ w : Fin j → ℝ, Function.Injective w := by
    have : ∀ᵐ w : Fin j → ℝ, ∀ p q : Fin j, p ≠ q → w p ≠ w q :=
      ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => by
        by_cases h : p = q
        · subst h; exact Filter.Eventually.of_forall fun _ h' => absurd rfl h'
        · rw [ae_iff]
          have heq : {w : Fin j → ℝ | ¬(p ≠ q → w p ≠ w q)} = {w | w p = w q} := by
            ext w; simp [h]
          rw [heq]; exact measure_eq_coords_zero h
    filter_upwards [this] with w hw p q hpq
    by_contra hne; exact hw p q hne hpq
  filter_upwards [hmem, ae_restrict_of_ae h0, ae_restrict_of_ae h1, ae_restrict_of_ae hinj]
    with w hm hw0 hw1 hwi
  refine ⟨hm, hwi, fun p => ?_⟩
  have hp := hm p (Set.mem_univ p)
  exact ⟨lt_of_le_of_ne hp.1 (hw0 p).symm, lt_of_le_of_ne hp.2 (hw1 p)⟩

/-! ## Analytic properties of the evaluated series -/

private lemma norm_term_le {j : ℕ} {a : Arr j} {K B : ℝ} (hB : 1 ≤ B)
    (hK : ∀ b, ‖a b‖ ≤ K * ((4 * B)⁻¹) ^ (∑ i, b i)) (b : Fin (j + 1) → ℕ) :
    ‖a b‖ * (2 * B) ^ (∑ i, b i) ≤ K * ((2 : ℝ)⁻¹) ^ (∑ i, b i) := by
  have h := mul_le_mul_of_nonneg_right (hK b) (by positivity : (0 : ℝ) ≤ (2 * B) ^ (∑ i, b i))
  rw [mul_assoc, ← mul_pow] at h
  have e : (4 * B)⁻¹ * (2 * B) = (2 : ℝ)⁻¹ := by field_simp; norm_num
  rwa [e] at h

private lemma norm_prod_pow_le {j : ℕ} {B : ℝ} (hB : 1 ≤ B) {x : Fin (j + 1) → ℝ}
    (hx : ∀ l, |x l| ≤ B) (t : Finset (Fin (j + 1))) (b : Fin (j + 1) → ℕ) :
    ‖∏ l ∈ t, (x l : ℂ) ^ b l‖ ≤ ∏ l ∈ t, B ^ b l := by
  rw [norm_prod]
  gcongr with l _
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx l) _

private lemma summable_half (j : ℕ) (K : ℝ) :
    Summable fun b : Fin (j + 1) → ℕ => K * ((2 : ℝ)⁻¹) ^ (∑ i, b i) :=
  (summable_pow_sum_fin (n := j + 1) (by norm_num) (by norm_num)).mul_left K

private lemma continuous_evP {j : ℕ} {a : Arr j} (ha : Dec a) : Continuous (evP a) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ l, |x₀ l| < B := by
    refine ⟨1 + ∑ l, |x₀ l|, by have := sum_nonneg fun l (_ : l ∈ univ) => abs_nonneg (x₀ l); linarith,
      fun l => ?_⟩
    have := single_le_sum (fun l (_ : l ∈ univ) => abs_nonneg (x₀ l)) (mem_univ l)
    linarith
  obtain ⟨K, hK⟩ := ha (4 * B) (by linarith)
  let U : Set (Fin (j + 1) → ℝ) := {x | ∀ l, |x l| < B}
  have hU : IsOpen U := by
    simp only [U, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt (continuous_apply l).abs continuous_const
  have hc : ContinuousOn (evP a) U := by
    refine continuousOn_tsum (fun b => ?_) (summable_half j K) fun b x hx => ?_
    · exact (continuous_const.mul (continuous_finsetProd _ fun l _ =>
        ((Complex.continuous_ofReal.comp (continuous_apply l)).pow _))).continuousOn
    · rw [norm_mul]
      refine le_trans ?_ (norm_term_le hB1 hK b)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_prod_pow_le hB1 (fun l => (hx l).le) univ b).trans ?_
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
  exact hc.continuousAt (hU.mem_nhds hB)

/-- The terms of the partial derivative in the direction `l`. -/
private noncomputable def dterm {j : ℕ} (a : Arr j) (l : Fin (j + 1)) (x : Fin (j + 1) → ℝ)
    (b : Fin (j + 1) → ℕ) : ℂ :=
  a b * ((b l : ℂ) * (x l : ℂ) ^ (b l - 1) * ∏ m ∈ univ.erase l, (x m : ℂ) ^ b m)

private lemma norm_dterm_le {j : ℕ} {a : Arr j} {K B : ℝ} (hB : 1 ≤ B)
    (hK : ∀ b, ‖a b‖ ≤ K * ((4 * B)⁻¹) ^ (∑ i, b i)) (l : Fin (j + 1))
    {x : Fin (j + 1) → ℝ} (hx : ∀ l, |x l| ≤ B) (b : Fin (j + 1) → ℕ) :
    ‖dterm a l x b‖ ≤ K * ((2 : ℝ)⁻¹) ^ (∑ i, b i) := by
  refine le_trans ?_ (norm_term_le hB hK b)
  rw [dterm, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have h1 : (b l : ℝ) * |x l| ^ (b l - 1) ≤ (2 * B) ^ b l := by
    have e1 : (b l : ℝ) ≤ 2 ^ b l := by exact_mod_cast (Nat.lt_two_pow_self (n := b l)).le
    have e2 : |x l| ^ (b l - 1) ≤ B ^ b l :=
      (pow_le_pow_left₀ (abs_nonneg _) (hx l) _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _))
    rw [mul_pow]
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have h2 := norm_prod_pow_le hB hx (univ.erase l) b
  have h3 : ∏ m ∈ univ.erase l, B ^ b m ≤ ∏ m ∈ univ.erase l, (2 * B) ^ b m := by
    gcongr; linarith
  calc _ ≤ (2 * B) ^ b l * ∏ m ∈ univ.erase l, (2 * B) ^ b m :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_prod_erase univ (fun m => (2 * B) ^ b m) (mem_univ l), prod_pow_eq_pow_sum]

private lemma tsum_dterm {j : ℕ} (a : Arr j) (l : Fin (j + 1)) (x : Fin (j + 1) → ℝ) :
    ∑' b, dterm a l x b = evP (derA l a) x := by
  let φ : (Fin (j + 1) → ℕ) → (Fin (j + 1) → ℕ) := fun e => Function.update e l (e l + 1)
  have hφ : Function.Injective φ := by
    intro e e' h
    funext m
    have hm := congrFun h m
    by_cases hml : m = l
    · subst hml; simpa [φ] using hm
    · simpa [φ, hml] using hm
  have hsupp : Function.support (dterm a l x) ⊆ Set.range φ := by
    intro b hb
    have hbl : b l ≠ 0 := by
      intro h0; exact hb (by simp [dterm, h0])
    refine ⟨Function.update b l (b l - 1), ?_⟩
    simp only [φ, Function.update_self, Function.update_idem]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hbl), Function.update_eq_self]
  rw [← hφ.tsum_eq hsupp, evP]
  refine tsum_congr fun e => ?_
  have h1 : ∏ m ∈ univ.erase l, (x m : ℂ) ^ φ e m = ∏ m ∈ univ.erase l, (x m : ℂ) ^ e m :=
    prod_congr rfl fun m hm => by
      rw [show φ e m = e m from Function.update_of_ne (ne_of_mem_erase hm) _ _]
  rw [dterm, h1, show φ e l = e l + 1 from Function.update_self _ _ _, Nat.add_sub_cancel, derA,
    ← mul_prod_erase univ (fun m => (x m : ℂ) ^ e m) (mem_univ l)]
  push_cast
  ring

private lemma hasDerivAt_evP {j : ℕ} {a : Arr j} (ha : Dec a) (p q : Fin (j + 1) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => evP a (fun l => p l + t * q l))
      (∑ l, (q l : ℂ) * evP (derA l a) (fun l => p l + t₀ * q l)) t₀ := by
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Metric.ball t₀ 1, ∀ l, |p l + t * q l| ≤ B := by
    refine ⟨1 + ∑ l, (|p l| + (|t₀| + 1) * |q l|), ?_, fun t ht l => ?_⟩
    · have := sum_nonneg fun l (_ : l ∈ (univ : Finset (Fin (j + 1)))) =>
        (by positivity : 0 ≤ |p l| + (|t₀| + 1) * |q l|)
      linarith
    · have h1 := single_le_sum (fun l (_ : l ∈ (univ : Finset (Fin (j + 1)))) =>
        (by positivity : 0 ≤ |p l| + (|t₀| + 1) * |q l|)) (mem_univ l)
      have h2 : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have := abs_sub_abs_le_abs_sub t t₀; linarith
      calc |p l + t * q l| ≤ |p l| + |t| * |q l| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |p l| + (|t₀| + 1) * |q l| := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨K, hK⟩ := ha (4 * B) (by linarith)
  have hd := fun l t (ht : t ∈ Metric.ball t₀ 1) b => norm_dterm_le hB1 hK l (hB t ht) b
  have hsl : ∀ l, Summable (dterm a l fun l => p l + t₀ * q l) := fun l =>
    Summable.of_norm_bounded (summable_half j K) fun b => hd l t₀ (Metric.mem_ball_self one_pos) b
  have hsum : Summable fun b : Fin (j + 1) → ℕ =>
      ∑ l, |q l| * (K * ((2 : ℝ)⁻¹) ^ (∑ i, b i)) :=
    summable_sum fun l _ => (summable_half j K).mul_left _
  have h := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball t₀ 1) (y₀ := t₀) (y := t₀)
    (g := fun b (t : ℝ) => a b * ∏ l, ((p l + t * q l : ℝ) : ℂ) ^ b l)
    (g' := fun b t => ∑ l, (q l : ℂ) * dterm a l (fun l => p l + t * q l) b)
    hsum Metric.isOpen_ball (convex_ball t₀ 1).isPreconnected (fun b t _ => ?_) (fun b t ht => ?_)
    (Metric.mem_ball_self one_pos) ?_ (Metric.mem_ball_self one_pos)
  · have e : ∑' b, ∑ l, (q l : ℂ) * dterm a l (fun l => p l + t₀ * q l) b =
        ∑ l, (q l : ℂ) * evP (derA l a) (fun l => p l + t₀ * q l) := by
      rw [Summable.tsum_finsetSum fun l _ => (hsl l).mul_left _]
      exact sum_congr rfl fun l _ => by rw [tsum_mul_left, tsum_dterm]
    rw [e] at h
    exact h
  · have h1 : ∀ l ∈ (univ : Finset (Fin (j + 1))),
        HasDerivAt (fun t : ℝ => ((p l + t * q l : ℝ) : ℂ) ^ b l)
          ((b l : ℂ) * ((p l + t * q l : ℝ) : ℂ) ^ (b l - 1) * (q l : ℂ)) t := by
      intro l _
      have h2 : HasDerivAt (fun t : ℝ => ((p l + t * q l : ℝ) : ℂ)) (q l : ℂ) t := by
        have h3 := (((hasDerivAt_id t).mul_const (q l)).const_add (p l)).ofReal_comp
        simpa using h3
      exact h2.pow (b l)
    have h2 := (HasDerivAt.fun_finsetProd h1).const_mul (a b)
    refine h2.congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [dterm, smul_eq_mul]
    ring
  · refine norm_sum_le_of_le _ fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd l t ht b) (abs_nonneg _)
  · refine Summable.of_norm_bounded (summable_half j K) fun b => ?_
    rw [norm_mul]
    refine le_trans ?_ (norm_term_le hB1 hK b)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_prod_pow_le hB1 (hB t₀ (Metric.mem_ball_self one_pos)) univ b).trans ?_
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

private lemma evP_sum {ι : Type*} {j : ℕ} (t : Finset ι) {f : ι → Arr j} (hf : ∀ i, Dec (f i))
    {x : Fin (j + 1) → ℝ} (hx : ∀ i, |x i| ≤ 2) :
    evP (∑ i ∈ t, f i) x = ∑ i ∈ t, evP (f i) x := by
  simp only [evP, Finset.sum_apply, sum_mul]
  exact Summable.tsum_finsetSum fun i _ => summable_evP (hf i) hx

/-! ## The integral over one chamber -/

/-- The widths of the gaps for a given order. -/
private noncomputable def gapS {j : ℕ} (σ : Equiv.Perm (Fin j)) (w : Fin j → ℝ) :
    Fin (j + 1) → ℝ := fun i =>
  (if h : i.1 < j then w (σ.symm ⟨i.1, h⟩) else 1) -
    (if h : 0 < i.1 then w (σ.symm ⟨i.1 - 1, by omega⟩) else 0)

private lemma gapsOf_eq_gapS {j : ℕ} {σ : Equiv.Perm (Fin j)} {w : Fin j → ℝ} (h : ordOf w = σ) :
    gapsOf w = gapS σ w := by
  subst h; rfl

private lemma continuous_gapS {j : ℕ} (σ : Equiv.Perm (Fin j)) : Continuous (gapS σ) := by
  refine continuous_pi fun i => ?_
  unfold gapS
  by_cases h1 : i.1 < j <;> by_cases h2 : 0 < i.1 <;>
    simp only [h1, h2, dite_true, dite_false] <;> fun_prop

/-- The integral over one chamber. -/
private noncomputable def slotInt {j : ℕ} (s : Slots j) (a : Arr j) (χ : Fin j → ℝ → ℂ) : ℂ :=
  ∫ w in cube j, (if ordOf w = patOf j s then evP a (gapsOf w) else 0) * ∏ i, χ i (w i)

private lemma dfunF_eq (Φ : Fam) {j : ℕ} (χ : Fin j → ℝ → ℂ) :
    dfunF Φ j χ = ∑ s, slotInt s (Φ j s) χ := rfl

private lemma ite_eq_mul {j : ℕ} (σ : Equiv.Perm (Fin j)) (a : Arr j) (w : Fin j → ℝ) :
    (if ordOf w = σ then evP a (gapsOf w) else 0) =
      (fun τ : Equiv.Perm (Fin j) => if τ = σ then (1 : ℂ) else 0) (ordOf w) *
        evP a (gapS σ w) := by
  by_cases h : ordOf w = σ
  · simp only [h, if_true, one_mul, gapsOf_eq_gapS h]
  · simp [h]

private lemma BM_prod {j : ℕ} {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) :
    BM fun w : Fin j → ℝ => ∏ i, χ i (w i) :=
  BM.of_continuous (continuous_finsetProd _ fun i _ => (hχ i).comp (continuous_apply i))

private lemma BM_slot {j : ℕ} (σ : Equiv.Perm (Fin j)) {a : Arr j} (ha : Dec a)
    {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) :
    BM fun w => (if ordOf w = σ then evP a (gapsOf w) else 0) * ∏ i, χ i (w i) := by
  have h1 : BM fun w : Fin j → ℝ => evP a (gapS σ w) :=
    BM.of_continuous ((continuous_evP ha).comp (continuous_gapS σ))
  have h2 := (BM_ord fun τ : Equiv.Perm (Fin j) => if τ = σ then (1 : ℂ) else 0).mul h1
  have h3 : (fun w : Fin j → ℝ => if ordOf w = σ then evP a (gapsOf w) else 0) =
      fun w => (fun τ : Equiv.Perm (Fin j) => if τ = σ then (1 : ℂ) else 0) (ordOf w) *
        evP a (gapS σ w) := funext fun w => ite_eq_mul σ a w
  rw [← h3] at h2
  exact h2.mul (BM_prod hχ)

private lemma gaps_le_two {j : ℕ} {w : Fin j → ℝ} (hw : w ∈ cube j) (i : Fin (j + 1)) :
    |gapsOf w i| ≤ 2 := by
  have h := gapsOf_mem_Icc hw i
  rw [abs_of_nonneg h.1]; linarith [h.2]

private lemma slotInt_sum {ι : Type*} (t : Finset ι) {j : ℕ} (s : Slots j) {f : ι → Arr j}
    (hf : ∀ i, Dec (f i)) {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) :
    slotInt s (∑ i ∈ t, f i) χ = ∑ i ∈ t, slotInt s (f i) χ := by
  unfold slotInt
  rw [← integral_finsetSum _ fun i _ => (BM_slot _ (hf i) hχ).integrableOn]
  refine setIntegral_congr_fun (measurableSet_cube j) fun w hw => ?_
  simp only [← sum_mul]
  congr 1
  split_ifs
  · exact evP_sum t hf (gaps_le_two hw)
  · simp

private lemma slotInt_smul {j : ℕ} (s : Slots j) (c : ℂ) (a : Arr j) (χ : Fin j → ℝ → ℂ) :
    slotInt s (c • a) χ = c * slotInt s a χ := by
  unfold slotInt
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [evP_smul]
  split_ifs <;> ring

private lemma dfunF_smul (c : ℂ) (Φ : Fam) {j : ℕ} (χ : Fin j → ℝ → ℂ) :
    dfunF (c • Φ) j χ = c * dfunF Φ j χ := by
  rw [dfunF_eq, dfunF_eq, mul_sum]
  exact sum_congr rfl fun s _ => slotInt_smul s c (Φ j s) χ

private lemma dfunF_sum {ι : Type*} (t : Finset ι) {Φ : ι → Fam} (h : ∀ i, DecF (Φ i)) {j : ℕ}
    {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) :
    dfunF (∑ i ∈ t, Φ i) j χ = ∑ i ∈ t, dfunF (Φ i) j χ := by
  simp only [dfunF_eq]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← slotInt_sum t s (fun i => h i j s) hχ]
  congr 1
  simp only [Finset.sum_apply]

private lemma dfunF_add {Φ Φ' : Fam} (h : DecF Φ) (h' : DecF Φ') {j : ℕ}
    {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Continuous (χ i)) :
    dfunF (Φ + Φ') j χ = dfunF Φ j χ + dfunF Φ' j χ := by
  have := dfunF_sum univ (Φ := ![Φ, Φ']) (fun i => by fin_cases i <;> assumption) hχ
  simpa [Fin.sum_univ_two] using this

/-! ## Insertion -/

private lemma integral_cube_cons {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℂ}
    (hF : IntegrableOn F (cube (n + 1))) :
    ∫ u in cube (n + 1), F u =
      ∫ w in cube n, ∫ x in Set.Icc (0 : ℝ) 1, F (Fin.cons (α := fun _ => ℝ) x w) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 1) with hμ
  have hc : ∀ m, (volume : Measure (Fin m → ℝ)).restrict (cube m) = Measure.pi fun _ => μ := by
    intro m; rw [volume_pi, cube, Measure.restrict_pi_pi]
  have hinv := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have happ : ∀ z : ℝ × (Fin n → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z =
        Fin.cons (α := fun _ => ℝ) z.1 z.2 := fun z => by
    change Fin.insertNth (α := fun _ => ℝ) 0 z.1 z.2 = _
    exact Fin.insertNth_zero _ _
  have hF' := hF
  rw [IntegrableOn, hc] at hF'
  have hFi := (hinv.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF'
  rw [hc, hc, ← hinv.integral_comp' F]
  simp only [happ]
  rw [integral_prod_symm _ (by simpa only [Function.comp_def, happ] using hFi)]

private lemma prod_cons {j : ℕ} (ψ : ℝ → ℂ) (χ : Fin j → ℝ → ℂ) (x : ℝ) (w : Fin j → ℝ) :
    ∏ r : Fin (j + 1), (Fin.cons (α := fun _ => ℝ → ℂ) ψ χ : Fin (j + 1) → ℝ → ℂ) r
      (Fin.cons (α := fun _ => ℝ) x w r) = ψ x * ∏ r, χ r (w r) := by
  rw [Fin.prod_univ_succ]; simp

private lemma continuous_cons {j : ℕ} {ψ : ℝ → ℂ} (hψ : Continuous ψ) {χ : Fin j → ℝ → ℂ}
    (hχ : ∀ i, Continuous (χ i)) (r : Fin (j + 1)) :
    Continuous ((Fin.cons (α := fun _ => ℝ → ℂ) ψ χ : Fin (j + 1) → ℝ → ℂ) r) := by
  refine Fin.cases ?_ (fun r => ?_) r
  · simpa using hψ
  · simpa using hχ r

private lemma ae_good_x {j : ℕ} (w : Fin j → ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ p, x ≠ w p := by
  have h1 : ∀ᵐ x : ℝ, x ∉ (({0, 1} : Finset ℝ) ∪ univ.image w : Finset ℝ) :=
    (Finset.countable_toSet _).ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with x hx h
  simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_or,
    not_exists] at h
  exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h.1.1), lt_of_le_of_ne hx.2 h.1.2⟩,
    fun p hp => h.2 p hp.symm⟩

private lemma slotInt_insG {j : ℕ} (i : Fin (j + 1)) (s : Slots j) {a : Arr (j + 1)} (ha : Dec a)
    {χ : Fin j → ℝ → ℂ} (hχ : ∀ r, Continuous (χ r)) :
    slotInt s (insG i a) χ =
      slotInt (j := j + 1) (i, s) a (Fin.cons (α := fun _ => ℝ → ℂ) (fun _ => 1) χ) := by
  unfold slotInt
  rw [integral_cube_cons (BM_slot _ ha (continuous_cons continuous_const hχ)).integrableOn]
  refine integral_congr_ae ?_
  filter_upwards [ae_cube_good j] with w hw
  obtain ⟨hwc, hinj, _⟩ := hw
  have hwc' : ∀ p, w p ∈ Set.Icc (0 : ℝ) 1 := fun p => hwc p (Set.mem_univ p)
  simp only [prod_cons, one_mul]
  rw [integral_mul_const]
  congr 1
  have hlo : 0 ≤ gapLo w i := by
    unfold gapLo; split_ifs
    · exact (hwc' _).1
    · exact le_rfl
  have hhi : gapHi w i ≤ 1 := by
    unfold gapHi; split_ifs
    · exact (hwc' _).2
    · exact le_rfl
  have hle := gapLo_le_gapHi hwc' i
  by_cases ho : ordOf w = patOf j s
  · rw [if_pos ho, evP_insG i ha (gapsOf_mem_Icc hwc)]
    have h1 : ∫ x in Set.Icc (0 : ℝ) 1, (if ordOf (Fin.cons (α := fun _ => ℝ) x w) =
        patOf (j + 1) (i, s) then evP a (gapsOf (Fin.cons (α := fun _ => ℝ) x w)) else 0) =
        ∫ x in Set.Icc (0 : ℝ) 1, (Set.Ioo (gapLo w i) (gapHi w i)).indicator
          (fun x => evP a (splitW i (x - gapLo w i) (gapsOf w))) x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_good_x w] with x hx
      by_cases hb : gapLo w i < x ∧ x < gapHi w i
      · rw [if_pos ((ordOf_cons_eq_iff i s hx.1 hinj hx.2).mpr ⟨ho, hb⟩),
          Set.indicator_of_mem (show x ∈ Set.Ioo _ _ from hb),
          gapsOf_cons_eq_splitW i s hx.1 hinj hx.2 ho hb.1 hb.2]
      · rw [if_neg fun h => hb ((ordOf_cons_eq_iff i s hx.1 hinj hx.2).mp h).2,
          Set.indicator_of_notMem (show x ∉ Set.Ioo _ _ from hb)]
    rw [h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hlo hhi)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_right (fun t => evP a (splitW i t (gapsOf w))), sub_self,
      gapsOf_eq_sub]
  · rw [if_neg ho]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [ae_good_x w] with x hx
    exact if_neg fun h => ho ((ordOf_cons_eq_iff i s hx.1 hinj hx.2).mp h).1

private lemma dfunF_ins {j : ℕ} (s : Slots j) {f : Fin (j + 1) → Arr (j + 1)}
    (hf : ∀ i, Dec (f i)) {χ : Fin j → ℝ → ℂ} (hχ : ∀ r, Continuous (χ r)) :
    slotInt s (∑ i, insG i (f i)) χ =
      ∑ i, slotInt (j := j + 1) (i, s) (f i) (Fin.cons (α := fun _ => ℝ → ℂ) (fun _ => 1) χ) := by
  rw [slotInt_sum univ s (fun i => dec_insG i (hf i)) hχ]
  exact sum_congr rfl fun i _ => slotInt_insG i s (hf i) hχ

private lemma sum_slots_succ {j : ℕ} (F : Slots (j + 1) → ℂ) :
    ∑ t : Slots (j + 1), F t = ∑ s : Slots j, ∑ i : Fin (j + 1), F (i, s) :=
  Fintype.sum_prod_type_right (fun p : Fin (j + 1) × Slots j => F p)

theorem dfunF_opI0 {Φ : Fam} (hΦ : DecF Φ) {j : ℕ} (χ : Fin j → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) :
    dfunF (opI0 Φ) j χ = dfunF Φ (j + 1) (Fin.cons (fun _ => 1) χ) := by
  rw [dfunF_eq, dfunF_eq, sum_slots_succ]
  exact sum_congr rfl fun s _ => dfunF_ins s (fun i => hΦ (j + 1) (i, s)) hχ

theorem dfunF_opI (ξ : ℤ) {Φ : Fam} (hΦ : DecF Φ) {j : ℕ} (χ : Fin j → ℝ → ℂ)
    (hχ : ∀ i, Continuous (χ i)) :
    dfunF (opI ξ Φ) j χ = dfunF Φ (j + 1) (Fin.cons (ch ξ) χ) := by
  rw [dfunF_eq, dfunF_eq, sum_slots_succ]
  refine sum_congr rfl fun s _ => ?_
  refine (dfunF_ins s (fun i => dec_mulA (dec_chiA ξ (i.1 + 1)) (hΦ (j + 1) (i, s))) hχ).trans ?_
  refine sum_congr rfl fun i _ => ?_
  unfold slotInt
  refine integral_congr_ae ?_
  filter_upwards [ae_cube_good (j + 1)] with u hu
  obtain ⟨huc, hinj, h01⟩ := hu
  have hue : u = Fin.cons (α := fun _ => ℝ) (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
  have hP : ∀ ψ : ℝ → ℂ, ∏ r : Fin (j + 1),
      (Fin.cons (α := fun _ => ℝ → ℂ) ψ χ : Fin (j + 1) → ℝ → ℂ) r (u r) =
      ψ (u 0) * ∏ r, χ r (u r.succ) := fun ψ => by
    rw [Fin.prod_univ_succ]; simp
  rw [hP, hP]
  by_cases ho : ordOf u = patOf (j + 1) (i, s)
  · rw [if_pos ho, if_pos ho, evP_mulA (dec_chiA ξ (i.1 + 1)) (hΦ (j + 1) (i, s)) (gaps_le_two huc),
      evP_chiA]
    have hti : Function.Injective (Fin.tail u) := fun a b h => Fin.succ_injective _ (hinj h)
    have htx : ∀ p, u 0 ≠ Fin.tail u p := fun p h => (Fin.succ_ne_zero p).symm (hinj h)
    have ho' := ho
    rw [hue] at ho'
    obtain ⟨k1, k2, k3⟩ := (ordOf_cons_eq_iff i s (h01 0) hti htx).mp ho'
    have hs := sum_gapsOf_cons_eq_x i s (h01 0) hti htx k1 k2 k3
    rw [← hue] at hs
    rw [hs]; ring
  · rw [if_neg ho, if_neg ho, zero_mul, zero_mul]

/-! ## Motion -/

private lemma prod_update_fun {j : ℕ} (u : Fin j) (φ : ℝ → ℂ) (χ : Fin j → ℝ → ℂ)
    (w : Fin j → ℝ) :
    ∏ i, Function.update χ u φ i (w i) = φ (w u) * ∏ i ∈ univ \ {u}, χ i (w i) := by
  rw [← mul_prod_erase univ _ (mem_univ u), Function.update_self]
  congr 1
  refine prod_congr (by ext; simp) fun i hi => ?_
  rw [Function.update_of_ne (by simpa using hi)]

private lemma hasDerivAt_kap {ξ : ℤ} (hξ : ξ ≠ 0) (x : ℝ) : HasDerivAt (kap ξ) (ch ξ x) x := by
  have hc : (2 * Real.pi * Complex.I * ξ : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
  have h := ((hasDerivAt_ch ξ x).const_sub 1).div_const (2 * Real.pi * Complex.I * ξ : ℂ)
  refine h.congr_deriv ?_
  field_simp

private lemma gapS_update {j : ℕ} (σ : Equiv.Perm (Fin j)) (w : Fin j → ℝ) (u : Fin j) (t : ℝ) :
    gapS σ (Function.update w u t) = fun l => gapS σ (Function.update w u 0) l +
      t * ((if l = (σ u).castSucc then 1 else 0) - (if l = (σ u).succ then 1 else 0)) := by
  funext l
  have hv : ∀ p : Fin j, Function.update w u t (σ.symm p) =
      Function.update w u 0 (σ.symm p) + if p = σ u then t else 0 := by
    intro p
    by_cases hp : p = σ u
    · subst hp; simp
    · have : σ.symm p ≠ u := fun h => hp (by rw [← h]; simp)
      simp [this, hp]
  have h1 : (if h : l.1 < j then Function.update w u t (σ.symm ⟨l.1, h⟩) else (1 : ℝ)) =
      (if h : l.1 < j then Function.update w u 0 (σ.symm ⟨l.1, h⟩) else 1) +
        t * (if l = (σ u).castSucc then 1 else 0) := by
    by_cases h : l.1 < j
    · rw [dif_pos h, dif_pos h, hv]
      have : ((⟨l.1, h⟩ : Fin j) = σ u) ↔ l = (σ u).castSucc := by simp [Fin.ext_iff]
      simp only [this]; split_ifs <;> simp
    · have : l ≠ (σ u).castSucc := fun h' => h (by rw [h']; simp)
      simp [h, this]
  have h2 : (if h : 0 < l.1 then Function.update w u t (σ.symm ⟨l.1 - 1, by omega⟩) else (0 : ℝ)) =
      (if h : 0 < l.1 then Function.update w u 0 (σ.symm ⟨l.1 - 1, by omega⟩) else 0) +
        t * (if l = (σ u).succ then 1 else 0) := by
    by_cases h : 0 < l.1
    · rw [dif_pos h, dif_pos h, hv]
      have : ((⟨l.1 - 1, by omega⟩ : Fin j) = σ u) ↔ l = (σ u).succ := by
        simp only [Fin.ext_iff, Fin.val_succ]; omega
      simp only [this]; split_ifs <;> simp
    · have : l ≠ (σ u).succ := fun h' => h (by rw [h']; simp)
      simp [h, this]
  unfold gapS
  rw [h1, h2]; ring

private lemma hasDerivAt_evP_gapS {j : ℕ} {a : Arr j} (ha : Dec a) (σ : Equiv.Perm (Fin j))
    (w : Fin j → ℝ) (u : Fin j) (t : ℝ) :
    HasDerivAt (fun t => evP a (gapS σ (Function.update w u t)))
      (evP (derA (σ u).castSucc a) (gapS σ (Function.update w u t)) -
        evP (derA (σ u).succ a) (gapS σ (Function.update w u t))) t := by
  have h := hasDerivAt_evP ha (gapS σ (Function.update w u 0))
    (fun l => (if l = (σ u).castSucc then 1 else 0) - (if l = (σ u).succ then 1 else 0)) t
  simp only [← gapS_update] at h
  refine h.congr_deriv ?_
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  congr 1 <;>
  · rw [sum_eq_single_of_mem _ (mem_univ _) fun l _ hl => by rw [if_neg hl]; simp]
    simp

/-- Summation by parts over the gaps. -/
private lemma sum_gap_parts {j : ℕ} (K : ℕ → ℂ) (E : Fin (j + 1) → ℂ) (h0 : K 0 = 0)
    (h1 : K (j + 1) = 0) :
    ∑ i : Fin (j + 1), (K (i.1 + 1) - K i.1) * E i =
      ∑ r : Fin j, K (r.1 + 1) * (E r.castSucc - E r.succ) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]; simp [h1]
  · rw [Fin.sum_univ_succ]; simp [h0]

private lemma sum_gapsOf {j : ℕ} (w : Fin j → ℝ) : ∑ l, gapsOf w l = 1 := by
  have h := sum_gapsOf_lt w j le_rfl
  have h2 : (univ : Finset (Fin (j + 1))) =
      insert (Fin.last j) (univ.filter fun l : Fin (j + 1) => l.1 < j) := by
    ext l; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff,
      Fin.val_last]; omega
  rw [h2, sum_insert (by simp), h, gapsOf_eq_sub]
  have : (⟨j, by omega⟩ : Fin (j + 1)) = Fin.last j := rfl
  rw [this, sub_add_cancel]
  simp [gapHi]

private lemma evP_opD {ξ : ℤ} (hξ : ξ ≠ 0) {j : ℕ} {a : Arr j} (ha : Dec a)
    {σ : Equiv.Perm (Fin j)} {w : Fin j → ℝ} (hw : w ∈ cube j) (ho : ordOf w = σ) :
    evP (∑ i : Fin (j + 1), mulA (gapA ξ i) (derA i a)) (gapsOf w) =
      ∑ u, kap ξ (w u) * (evP (derA (σ u).castSucc a) (gapS σ w) -
        evP (derA (σ u).succ a) (gapS σ w)) := by
  have hx := gaps_le_two hw
  rw [evP_sum univ (fun i => dec_mulA (dec_gapA ξ i) (dec_derA i ha)) hx]
  let K : ℕ → ℂ := fun t =>
    kap ξ (∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => l.1 < t), gapsOf w l)
  have h1 : ∀ i : Fin (j + 1), evP (mulA (gapA ξ i) (derA i a)) (gapsOf w) =
      (K (i.1 + 1) - K i.1) * evP (derA i a) (gapsOf w) := fun i => by
    rw [evP_mulA (dec_gapA ξ i) (dec_derA i ha) hx, evP_gapA hξ i hx (sum_gapsOf w)]
  have hK0 : K 0 = 0 := by simp [K, kap, ch_zero]
  have hK1 : K (j + 1) = 0 := by
    have : (univ.filter fun l : Fin (j + 1) => l.1 < j + 1) = univ :=
      filter_true_of_mem fun l _ => l.2
    simp only [K, this, sum_gapsOf, kap, ch_one, sub_self, zero_div]
  simp only [h1]
  rw [sum_gap_parts K _ hK0 hK1, ← Equiv.sum_comp σ]
  refine sum_congr rfl fun u _ => ?_
  have h2 : K ((σ u).1 + 1) = kap ξ (w u) := by
    have h3 := sum_gapsOf_lt w ((σ u).1 + 1) (by have := (σ u).2; omega)
    simp only [K]
    rw [h3]
    congr 1
    have h4 : Tuple.sort w = σ.symm := sort_eq_of_ordOf_eq ho
    unfold gapLo
    rw [dif_pos (Nat.succ_pos _)]
    have h5 : (⟨(σ u).1 + 1 - 1, by have := (σ u).2; omega⟩ : Fin j) = σ u := by simp
    change w (Tuple.sort w ⟨(σ u).1 + 1 - 1, _⟩) = w u
    rw [h5, h4, Equiv.symm_apply_apply]
  rw [h2, gapsOf_eq_gapS ho]

private lemma slotInt_opD {ξ : ℤ} (hξ : ξ ≠ 0) {j : ℕ} (s : Slots j) {a : Arr j} (ha : Dec a)
    {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, ContDiff ℝ 1 (χ i)) :
    slotInt s (∑ i : Fin (j + 1), mulA (gapA ξ i) (derA i a)) χ =
      ∑ u, slotInt s a (Function.update χ u (opA ξ (χ u))) := by
  set σ := patOf j s with hσ
  let c : Equiv.Perm (Fin j) → ℂ := fun τ => if τ = σ then 1 else 0
  let E : (Fin j → ℝ) → ℂ := fun w => evP a (gapS σ w)
  let dE : Fin j → (Fin j → ℝ) → ℂ := fun u w =>
    evP (derA (σ u).castSucc a) (gapS σ w) - evP (derA (σ u).succ a) (gapS σ w)
  let P : Fin j → (Fin j → ℝ) → ℂ := fun u w => ∏ i ∈ univ \ {u}, χ i (w i)
  have hχc : ∀ i, Continuous (χ i) := fun i => (hχ i).continuous
  have hχ' : ∀ i, Continuous (deriv (χ i)) := fun i => (hχ i).continuous_deriv le_rfl
  have hkc : Continuous (kap ξ) := (kap_contDiff ξ).continuous
  have hEc : Continuous E := (continuous_evP ha).comp (continuous_gapS σ)
  have hdEc : ∀ u, Continuous (dE u) := fun u =>
    ((continuous_evP (dec_derA _ ha)).comp (continuous_gapS σ)).sub
      ((continuous_evP (dec_derA _ ha)).comp (continuous_gapS σ))
  have hPc : ∀ u, Continuous (P u) := fun u =>
    continuous_finsetProd _ fun i _ => (hχc i).comp (continuous_apply i)
  have hPu : ∀ u (w : Fin j → ℝ) t, P u (Function.update w u t) = P u w := fun u w t =>
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (by simpa using hi)]
  have hprod : ∀ u (w : Fin j → ℝ), ∏ i, χ i (w i) = χ u (w u) * P u w := fun u w => by
    have := prod_update_fun u (χ u) χ w
    rwa [Function.update_eq_self] at this
  have hopA : ∀ u x, opA ξ (χ u) x = -(deriv (χ u) x * kap ξ x + χ u x * ch ξ x) := by
    intro u x
    have h := ((hχ u).differentiable (by norm_num) x).hasDerivAt.mul (hasDerivAt_kap hξ x)
    have h' : deriv (fun t => χ u t * kap ξ t) x = _ := h.deriv
    rw [opA, h']
  have hopAc : ∀ u, Continuous (opA ξ (χ u)) := fun u => by
    have : opA ξ (χ u) = fun x => -(deriv (χ u) x * kap ξ x + χ u x * ch ξ x) := funext (hopA u)
    rw [this]
    exact (((hχ' u).mul hkc).add ((hχc u).mul (continuous_ch ξ))).neg
  let D : Fin j → (Fin j → ℝ) → ℂ := fun u w =>
    ch ξ (w u) * (E w * (χ u (w u) * P u w)) +
      kap ξ (w u) * (dE u w * (χ u (w u) * P u w) + E w * (deriv (χ u) (w u) * P u w))
  have hDc : ∀ u, Continuous (D u) := fun u => by
    have hw := continuous_apply (A := fun _ : Fin j => ℝ) u
    exact (((continuous_ch ξ).comp hw).mul (hEc.mul (((hχc u).comp hw).mul (hPc u)))).add
      ((hkc.comp hw).mul (((hdEc u).mul (((hχc u).comp hw).mul (hPc u))).add
        (hEc.mul (((hχ' u).comp hw).mul (hPc u)))))
  have key := integral_chamber_div c (κ := kap ξ) (R := fun w => E w * ∏ i, χ i (w i)) (D := D)
    (by simp [kap, ch_zero]) (by simp [kap, ch_one]) (fun u => BM.of_continuous (hDc u))
    (fun u w _ t _ => by
      have e : (fun t => kap ξ t * (E (Function.update w u t) *
          ∏ i, χ i (Function.update w u t i))) =
          fun t => kap ξ t * (E (Function.update w u t) * (χ u t * P u w)) := by
        funext t; rw [hprod u, hPu, Function.update_self]
      rw [e]
      have h := (hasDerivAt_kap hξ t).mul ((hasDerivAt_evP_gapS ha σ w u t).mul
        ((((hχ u).differentiable (by norm_num) t).hasDerivAt).mul_const (P u w)))
      refine h.congr_deriv ?_
      simp only [D, E, dE, hPu, Function.update_self, Pi.mul_apply])
  have hL := (BM_slot σ (dec_sum univ fun i _ => dec_mulA (dec_gapA ξ i) (dec_derA i ha)) hχc)
  have hupd : ∀ u i, Continuous (Function.update χ u (opA ξ (χ u)) i) := fun u i => by
    by_cases hi : i = u
    · subst hi; rw [Function.update_self]; exact hopAc _
    · rw [Function.update_of_ne hi]; exact hχc i
  have hR := fun u => BM_slot σ ha (hupd u)
  unfold slotInt
  rw [← sub_eq_zero, ← integral_finsetSum _ fun u _ => (hR u).integrableOn,
    ← integral_sub hL.integrableOn (integrable_finsetSum _ fun u _ => (hR u).integrableOn)]
  refine Eq.trans ?_ key
  refine setIntegral_congr_fun (measurableSet_cube j) fun w hw => ?_
  simp only [c]
  by_cases ho : ordOf w = σ
  · simp only [ho, if_true, one_mul]
    rw [evP_opD hξ ha hw ho, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_update_fun, hopA, hprod u, gapsOf_eq_gapS ho]
    simp only [D, E, dE, P]
    ring
  · simp [ho]

private lemma Smooth.one {f : ℝ → ℂ} (h : Smooth f) : ContDiff ℝ 1 f :=
  h.of_le (by exact_mod_cast le_top)

theorem dfunF_opD {ξ : ℤ} (hξ : ξ ≠ 0) {Φ : Fam} (hΦ : DecF Φ) {j : ℕ} (χ : Fin j → ℝ → ℂ)
    (hχ : ∀ i, Smooth (χ i)) :
    dfunF (opD ξ Φ) j χ = ∑ u : Fin j, dfunF Φ j (Function.update χ u (opA ξ (χ u))) := by
  simp only [dfunF_eq]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => slotInt_opD hξ s (hΦ j s) fun i => (hχ i).one

/-! ## Words of operators -/

/-- Equality on smooth densities. -/
private def DEq (F F' : DFun) : Prop :=
  ∀ j (χ : Fin j → ℝ → ℂ), (∀ i, Smooth (χ i)) → F j χ = F' j χ

private lemma smooth_cons {j : ℕ} {ψ : ℝ → ℂ} (hψ : Smooth ψ) {χ : Fin j → ℝ → ℂ}
    (hχ : ∀ i, Smooth (χ i)) (r : Fin (j + 1)) :
    Smooth ((Fin.cons (α := fun _ => ℝ → ℂ) ψ χ : Fin (j + 1) → ℝ → ℂ) r) := by
  refine Fin.cases ?_ (fun r => ?_) r
  · simpa using hψ
  · simpa using hχ r

private lemma smooth_ch (ξ : ℤ) : Smooth (ch ξ) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma smooth_opA (ξ : ℤ) {f : ℝ → ℂ} (hf : Smooth f) : Smooth (opA ξ f) := by
  have h : Smooth fun t => f t * kap ξ t :=
    hf.mul ((contDiff_const.sub (smooth_ch ξ)).div_const _)
  exact ((contDiff_infty_iff_deriv.mp h).2).neg

private lemma smooth_update {j : ℕ} (ξ : ℤ) {χ : Fin j → ℝ → ℂ} (hχ : ∀ i, Smooth (χ i))
    (u i : Fin j) : Smooth (Function.update χ u (opA ξ (χ u)) i) := by
  by_cases hi : i = u
  · subst hi; rw [Function.update_self]; exact smooth_opA ξ (hχ _)
  · rw [Function.update_of_ne hi]; exact hχ i

private lemma DEq.dI0 {F F' : DFun} (h : DEq F F') : DEq (LehmerLim.dI0 F) (LehmerLim.dI0 F') := fun j χ hχ =>
  h (j + 1) _ (smooth_cons contDiff_const hχ)

private lemma DEq.iter {F F' : DFun} (h : DEq F F') : ∀ n : ℕ, DEq (LehmerLim.dI0^[n] F) (LehmerLim.dI0^[n] F')
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (DEq.iter h n).dI0

private lemma DEq.dExp {F F' : DFun} (h : DEq F F') (k : ℕ) (s : ℝ) :
    DEq (LehmerLim.dExp k s F) (LehmerLim.dExp k s F') := fun j χ hχ =>
  sum_congr rfl fun n _ => by rw [DEq.iter h n j χ hχ]

private lemma DEq.dU {F F' : DFun} (h : DEq F F') (ξ : ℤ) (y : ℝ) :
    DEq (LehmerLim.dU ξ y F) (LehmerLim.dU ξ y F') := fun j χ hχ => by
  unfold LehmerLim.dU
  rw [h (j + 1) _ (smooth_cons (smooth_ch ξ) hχ)]
  congr 2
  exact sum_congr rfl fun u _ => h j _ (smooth_update ξ hχ u)

private lemma dfunF_iter {Φ : Fam} (hΦ : DecF Φ) : ∀ n : ℕ,
    DEq (dfunF (opI0^[n] Φ)) (dI0^[n] (dfunF Φ))
  | 0 => fun _ _ _ => rfl
  | n + 1 => fun j χ hχ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dfunF_opI0 (decF_opI0_iter hΦ n) χ fun i => (hχ i).continuous]
    exact dfunF_iter hΦ n (j + 1) _ (smooth_cons contDiff_const hχ)

private lemma dfunF_expI0 {Φ : Fam} (hΦ : DecF Φ) (k : ℕ) (s : ℝ) :
    DEq (dfunF (expI0 k s Φ)) (dExp k s (dfunF Φ)) := fun j χ hχ => by
  rw [expI0, dfunF_sum _ (fun n => decF_smul _ (decF_opI0_iter hΦ n)) fun i => (hχ i).continuous]
  exact sum_congr rfl fun n _ => by rw [dfunF_smul, dfunF_iter hΦ n j χ hχ]

private lemma dfunF_runL (k : ℕ) : ∀ (l : List (ℤ × ℝ)) (y₀ : ℝ), (∀ q ∈ l, q.1 ≠ 0) →
    ∀ (Φ : Fam) (F : DFun), DecF Φ → DEq (dfunF Φ) F →
      DEq (dfunF (runL k y₀ l Φ)) (dRun k y₀ l F)
  | [], y₀, _, Φ, F, hΦ, h => fun j χ hχ =>
    (dfunF_expI0 hΦ k y₀ j χ hχ).trans (h.dExp k y₀ j χ hχ)
  | (ξ, y) :: l, y₀, hl, Φ, F, hΦ, h => by
    have hξ : ξ ≠ 0 := hl (ξ, y) (List.mem_cons_self ..)
    have hΦ₀ := decF_expI0 k (y₀ - y) hΦ
    refine dfunF_runL k l y (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ _
      (decF_add (decF_opI ξ hΦ₀) (decF_smul (y : ℂ)⁻¹ (decF_opD ξ hΦ₀))) fun j χ hχ => ?_
    have hc := fun i => (hχ i).continuous
    have hE : DEq (dfunF (expI0 k (y₀ - y) Φ)) (dExp k (y₀ - y) F) := fun j χ hχ =>
      (dfunF_expI0 hΦ k _ j χ hχ).trans (h.dExp k _ j χ hχ)
    refine Eq.trans ?_ (hE.dU ξ y j χ hχ)
    rw [opU, dfunF_add (decF_opI ξ hΦ₀) (decF_smul (y : ℂ)⁻¹ (decF_opD ξ hΦ₀)) hc, dfunF_smul,
      dfunF_opI ξ hΦ₀ χ hc, dfunF_opD hξ hΦ₀ χ hχ]
    rfl

theorem limM_eq_dRun (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (l : List (ℤ × ℝ))
    (hl : ∀ q ∈ l, q.1 ≠ 0) :
    limM k c l = dRun k 1 l (dfunOf k c) 0 ![] := by
  rw [limM, valE_eq]
  refine dfunF_runL k l 1 hl (famOf k c) (dfunOf k c) (decF_famOf k c) (fun j χ hχ => ?_)
    0 ![] fun i => i.elim0
  by_cases hjk : j = k
  · subst hjk
    simp only [dfunOf, dite_eq_left rfl]
    exact dfunF_famOf c χ fun i => (hχ i).continuous
  · simp only [dfunOf, dite_eq_right hjk]
    exact dfunF_famOf_ne hjk c χ

end LehmerLim
