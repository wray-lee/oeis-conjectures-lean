import Proofs.LehmerPin_Win
import Proofs.LehmerPin_Den
import Proofs.LehmerPin_Kappa
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The values at one letter as integrals

The value of an array at a state with one letter is an integral against a Beta density
(`ev_beta`). The value after the last three steps with characters at the places `4` and `2` is the
density functional at the polynomial `winH` (`runB_win`).
-/

open Finset MeasureTheory

namespace LehmerLim

open private decF_famOf continuous_evP from Proofs.LehmerDen_Pair
open private summable_pow_sum from Proofs.LehmerFin_Conv

/-! ### Beta integrals -/

lemma integral_beta (p q : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (x : ℂ) ^ p * ((1 - x : ℝ) : ℂ) ^ q =
      (q.factorial : ℂ) / ((p + 1).ascFactorial (q + 1) : ℕ) := by
  have h := Complex.betaIntegral_eval_nat_add_one_right (u := (p : ℂ) + 1)
    (by rw [Complex.add_re, Complex.one_re, Complex.natCast_re]; positivity) q
  have h2 : ∏ j ∈ range (q + 1), ((p : ℂ) + 1 + j) = ((p + 1).ascFactorial (q + 1) : ℕ) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  rw [← h2, ← h, Complex.betaIntegral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [add_sub_cancel_right, Complex.cpow_natCast]
  push_cast; rfl

/-- The Beta density for the state `g`. -/
noncomputable def betaD (g : Fin (1 + 1) → ℕ) (x : ℝ) : ℂ :=
  ((g 0 + g 1 + 1).factorial : ℂ) / ((g 0).factorial * (g 1).factorial) *
    ((x : ℂ) ^ g 0 * ((1 - x : ℝ) : ℂ) ^ g 1)

lemma continuous_betaD (g : Fin (1 + 1) → ℕ) : Continuous (betaD g) := by
  unfold betaD; fun_prop

/-- The widths of the two gaps. -/
def gp (x : ℝ) : Fin (1 + 1) → ℝ := ![x, 1 - x]

lemma EB_beta (b g : Fin (1 + 1) → ℕ) :
    EB b g = ∫ x in Set.Icc (0 : ℝ) 1, (∏ i, (gp x i : ℂ) ^ b i) * betaD g x := by
  have e : ∀ x : ℝ, (∏ i, (gp x i : ℂ) ^ b i) * betaD g x =
      ((g 0 + g 1 + 1).factorial : ℂ) / ((g 0).factorial * (g 1).factorial) *
        ((x : ℂ) ^ (g 0 + b 0) * ((1 - x : ℝ) : ℂ) ^ (g 1 + b 1)) := by
    intro x
    rw [Fin.prod_univ_two]
    simp only [gp, betaD, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [e]
  rw [integral_const_mul, integral_beta]
  unfold EB
  rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have f1 := Nat.factorial_mul_ascFactorial (g 0) (b 0)
  have f2 := Nat.factorial_mul_ascFactorial (g 1) (b 1)
  have f3 := Nat.factorial_mul_ascFactorial (g 0 + g 1 + 1) (b 0 + b 1)
  have f4 := Nat.factorial_mul_ascFactorial (g 0 + b 0) (g 1 + b 1 + 1)
  have e1 : g 0 + 1 + (g 1 + 1) = g 0 + g 1 + 1 + 1 := by omega
  have e2 : g 0 + b 0 + (g 1 + b 1 + 1) = g 0 + g 1 + 1 + (b 0 + b 1) := by omega
  rw [e1]
  rw [e2, ← f3, ← f1] at f4
  rw [← f2]
  have p1 : ((g 0).factorial : ℂ) ≠ 0 := by exact_mod_cast (g 0).factorial_ne_zero
  have p2 : ((g 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (g 1).factorial_ne_zero
  have p3 : (((g 0 + g 1 + 1 + 1).ascFactorial (b 0 + b 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  have p4 : (((g 0 + b 0 + 1).ascFactorial (g 1 + b 1 + 1) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  have f5 := congrArg (Nat.cast (R := ℂ)) f4
  push_cast at f5 ⊢
  rw [div_mul_div_comm, div_eq_div_iff p3 (mul_ne_zero (mul_ne_zero p1 p2) p4)]
  linear_combination ((g 1).factorial : ℂ) * ((g 1 + 1).ascFactorial (b 1) : ℂ) * f5

/-- The value of an array at a state with one letter. -/
theorem ev_beta {a : Arr 1} (ha : Dec a) (g : Fin (1 + 1) → ℕ) :
    ev a g = ∫ x in Set.Icc (0 : ℝ) 1, evP a (gp x) * betaD g x := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (continuous_betaD g).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  obtain ⟨K, hK⟩ := ha 2 (by norm_num)
  have hb : ∀ b : Fin (1 + 1) → ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖a b * (∏ i, (gp x i : ℂ) ^ b i) * betaD g x‖ ≤ K * ((2 : ℝ)⁻¹) ^ (∑ i, b i) * B := by
    intro b x hx
    rw [norm_mul, norm_mul]
    have h2 : ∀ i, ‖(gp x i : ℂ) ^ b i‖ ≤ 1 := fun i => by
      rw [norm_pow, Complex.norm_real]
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i
      · exact ⟨by simp [gp]; linarith [hx.1], by simp [gp]; exact hx.2⟩
      · exact ⟨by simp [gp]; linarith [hx.2], by simp [gp]; exact hx.1⟩
    have h1 : ‖∏ i, (gp x i : ℂ) ^ b i‖ ≤ 1 := by
      rw [Fin.prod_univ_two, norm_mul]
      exact mul_le_one₀ (h2 0) (norm_nonneg _) (h2 1)
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (hK b)) (hB x hx)
      (norm_nonneg _) ((norm_nonneg _).trans (hK b))
  have hc : ∀ b : Fin (1 + 1) → ℕ,
      Continuous fun x : ℝ => a b * (∏ i, (gp x i : ℂ) ^ b i) * betaD g x := by
    intro b
    simp only [Fin.prod_univ_two, gp, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (continuous_const.mul (by fun_prop)).mul (continuous_betaD g)
  have hs : Summable fun b : Fin (1 + 1) → ℕ =>
      ∫ x in Set.Icc (0 : ℝ) 1, ‖a b * (∏ i, (gp x i : ℂ) ^ b i) * betaD g x‖ := by
    refine Summable.of_nonneg_of_le (fun b => integral_nonneg fun _ => norm_nonneg _) (fun b => ?_)
      (((summable_pow_sum (ι := Fin (1 + 1)) (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).mul_left K).mul_right B)
    refine (setIntegral_mono_on (hc b).norm.continuousOn.integrableOn_Icc
      (integrableOn_const (by simp)) measurableSet_Icc (hb b)).trans ?_
    simp
  have h := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun b => (hc b).continuousOn.integrableOn_Icc) hs
  calc ev a g = ∑' b, ∫ x in Set.Icc (0 : ℝ) 1, a b * (∏ i, (gp x i : ℂ) ^ b i) * betaD g x := by
        refine tsum_congr fun b => ?_
        simp only [mul_assoc]
        rw [integral_const_mul, EB_beta]
    _ = _ := h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => tsum_mul_right))

/-- The state with one letter. -/
def s1 : Slots 1 := ((0 : Fin 1), ())

/-- The functional of a family at one density. -/
lemma dfunF_one (Φ : Fam) (φ : ℝ → ℂ) :
    dfunF Φ 1 (fun _ => φ) =
      ∫ x in Set.Icc (0 : ℝ) 1, evP (Φ 1 s1) (gp x) * φ x := by
  have h0 : ∀ s : Slots 1, s = s1 := fun s => by
    obtain ⟨i, u⟩ := s; exact Prod.ext (Fin.fin_one_eq_zero i) rfl
  have hu : (univ : Finset (Slots 1)) = {s1} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_univ _, fun s _ => h0 s⟩
  unfold dfunF
  rw [hu, sum_singleton]
  have e : ∀ w : Fin 1 → ℝ, (if ordOf w = patOf 1 s1 then
      evP (Φ 1 s1) (gapsOf w) else 0) * ∏ i, φ (w i) =
      (fun _ : Fin 0 → ℝ => (1 : ℂ)) (fun i => w i.castSucc) *
        (fun x => evP (Φ 1 s1) (gp x) * φ x) (w (Fin.last 0)) := by
    intro w
    have hg : gapsOf w = gp (w (Fin.last 0)) := by
      have hs : ∀ i, Tuple.sort w i = Fin.last 0 := fun i => Subsingleton.elim _ _
      funext i
      fin_cases i
      · simp [gapsOf, gp, hs]
      · simp [gapsOf, gp, hs]
    rw [if_pos (Subsingleton.elim _ _), hg, Fin.prod_univ_one]
    simp
  simp only [e]
  refine (integral_last (fun _ : Fin 0 → ℝ => (1 : ℂ))
    fun x => evP (Φ 1 s1) (gp x) * φ x).trans ?_
  have hc : cube 0 = Set.univ := by ext w; simp [cube]
  have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]; simp
  rw [hc, Measure.restrict_univ, integral_const, measureReal_def, hv]
  simp

/-! ### The last three steps -/

lemma ite_add0 {p : Prop} [Decidable p] {x y : ℂ} (h : y = 0) :
    (if p then x + y else 0) = if p then x else 0 := by rw [h, add_zero]

lemma avg_one {F : FFam} (hF : ∀ j, 2 ≤ j → ∀ s g, F j s g = 0) (N : ℕ) (w : ℕ → ℂ) (s : Slots 1)
    (a b : ℕ) : avg N w F 1 s ![a, b] = (N : ℂ)⁻¹ * ∑ l ∈ range N, w l *
      ((if l ≤ a then F 1 s ![a + 1, b] else 0) +
        if a + 1 ≤ l ∧ l ≤ a + 1 + b then F 1 s ![a, b + 1] else 0) := by
  unfold avg
  congr 1
  refine sum_congr rfl fun l _ => ?_
  congr 1
  unfold stepOne
  rw [Fin.sum_univ_two]
  have b0 : below ![a, b] (0 : Fin (1 + 1)) = 0 := by unfold below; rfl
  have b1 : below ![a, b] (1 : Fin (1 + 1)) = a + 1 := by unfold below; rfl
  have u0 : Function.update ![a, b] (0 : Fin (1 + 1)) (a + 1) = ![a + 1, b] := by
    funext i; fin_cases i <;> rfl
  have u1 : Function.update ![a, b] (1 : Fin (1 + 1)) (b + 1) = ![a, b + 1] := by
    funext i; fin_cases i <;> rfl
  have g0 : (![a, b] : Fin (1 + 1) → ℕ) 0 = a := rfl
  have g1 : (![a, b] : Fin (1 + 1) → ℕ) 1 = b := rfl
  rw [b0, b1, g0, g1, u0, u1]
  refine (congrArg₂ (· + ·) (ite_add0 (hF 2 le_rfl _ _)) (ite_add0 (hF 2 le_rfl _ _))).trans ?_
  simp

lemma avg_supp {F : FFam} (hF : ∀ j, 2 ≤ j → ∀ s g, F j s g = 0) (N : ℕ) (w : ℕ → ℂ) :
    ∀ j, 2 ≤ j → ∀ s g, avg N w F j s g = 0 := by
  intro j hj s g
  unfold avg stepOne
  refine mul_eq_zero_of_right _ (sum_eq_zero fun l _ => mul_eq_zero_of_right _
    (sum_eq_zero fun i _ => ?_))
  refine (ite_add0 (hF (j + 1) (by omega) _ _)).trans ?_
  rw [hF j hj, ite_self]

/-- The weights at the last four places. -/
noncomputable def winW (N l : ℕ) : ℂ :=
  (if N = 4 then zeta (-2) 4 ^ l else 1) * if N = 2 then zeta 1 2 ^ l else 1

lemma zeta_two : zeta 1 2 = -1 := by
  unfold zeta
  rw [show (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ)) / ((2 : ℕ) : ℂ)) = -(Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma zeta_four : zeta (-2) 4 = -1 := by
  unfold zeta
  rw [show (-(2 * Real.pi * Complex.I * ((-2 : ℤ) : ℂ)) / ((4 : ℕ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]

lemma runB_win_eq (F : FFam) (s : Slots 1) :
    runB winW 3 4 (only 1 F) 1 s ![0, 0] = (12 : ℂ)⁻¹ *
      (F 1 s ![3, 0] - F 1 s ![2, 1] - F 1 s ![1, 2] + F 1 s ![0, 3]) := by
  have h0 : ∀ j, 2 ≤ j → ∀ s g, only 1 F j s g = 0 := fun j hj s g => if_neg (by omega)
  have h1 := avg_supp h0 4 (winW 4)
  have h2 := avg_supp h1 3 (winW 3)
  have e1 : ∀ g, only 1 F 1 s g = F 1 s g := fun g => if_pos rfl
  change avg 2 (winW 2) (avg 3 (winW 3) (avg 4 (winW 4) (only 1 F))) 1 s ![0, 0] = _
  rw [avg_one h2]
  simp only [avg_one h1, avg_one h0, e1, sum_range_succ, sum_range_zero, winW, zeta_two, zeta_four]
  norm_num
  ring

/-- The density of the last three steps. -/
noncomputable def winH (x : ℝ) : ℂ := 2 * (x : ℂ) ^ 2 - 2 * x + 1 / 3

lemma winH_smooth : Smooth winH := by
  unfold winH
  have h : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul (h.pow 2)).sub (contDiff_const.mul h)).add contDiff_const

lemma winH_eq (x : ℝ) : winH x = (12 : ℂ)⁻¹ *
    (betaD ![3, 0] x - betaD ![2, 1] x - betaD ![1, 2] x + betaD ![0, 3] x) := by
  simp only [winH, betaD, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [Nat.factorial]
  ring

/-- The value after the last three steps. -/
theorem runB_win (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (l : List (ℤ × ℝ))
    (hl : ∀ q ∈ l, q.1 ≠ 0) :
    runB winW 3 4 (only 1 (evF (runP k 0 1 l (famOf k c)))) 1 s1 ![0, 0] =
      dRunB k 0 1 l (dfunOf k c) 1 fun _ => winH := by
  obtain ⟨h1, h2⟩ := dfunF_runP k 0 l 1 hl (famOf k c) (dfunOf k c) (decF_famOf k c)
    fun j χ hχ => by
      by_cases hjk : j = k
      · subst hjk
        simp only [dfunOf, dite_eq_left rfl]
        exact dfunF_famOf c χ fun i => (hχ i).continuous
      · simp only [dfunOf, dite_eq_right hjk]
        exact dfunF_famOf_ne hjk c χ
  rw [runB_win_eq, ← h2 1 _ fun _ => winH_smooth, dfunF_one]
  generalize runP k 0 1 l (famOf k c) = Ψ at h1
  change _ * (ev (Ψ 1 s1) _ - ev (Ψ 1 s1) _ -
    ev (Ψ 1 s1) _ + ev (Ψ 1 s1) _) = _
  have ha := h1 1 s1
  generalize Ψ 1 s1 = a at ha
  have hi : ∀ g, IntegrableOn (fun x => evP a (gp x) * betaD g x) (Set.Icc (0 : ℝ) 1) := by
    intro g
    have h3 : Continuous gp := continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_const.sub continuous_id
    exact (((continuous_evP ha).comp h3).mul (continuous_betaD g)).continuousOn.integrableOn_Icc
  let I : (Fin (1 + 1) → ℕ) → ℝ → ℂ := fun g x => evP a (gp x) * betaD g x
  rw [ev_beta ha, ev_beta ha, ev_beta ha, ev_beta ha, ← integral_sub (hi _) (hi _),
    ← integral_sub (f := fun x => I ![3, 0] x - I ![2, 1] x) (g := I ![1, 2])
      ((hi _).sub (hi _)) (hi _),
    ← integral_add (f := fun x => I ![3, 0] x - I ![2, 1] x - I ![1, 2] x) (g := I ![0, 3])
      (((hi _).sub (hi _)).sub (hi _)) (hi _), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [winH_eq, I]
  ring

end LehmerLim
