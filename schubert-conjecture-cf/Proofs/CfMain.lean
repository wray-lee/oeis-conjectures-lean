module

public import Papers.arxiv_2110_11549.Identities
public import Proofs.CfGf

/-! Main theorem: Fan--Li Conjecture 4.4 (ConjectureCF for arXiv:2110.11549). -/

public section

open Polynomial

namespace Cf

/-- The rational model of fPoly a b 1, with the upstream bound. -/
noncomputable def fPolyQ (a b : ℕ) : Polynomial ℚ :=
  if a + b = 0 then 1
  else
    let m : ℕ := a + b - 1
    Polynomial.C ((m.factorial : ℚ)⁻¹) *
      ∑ j ∈ Finset.range (if b ≤ 1 then b + 1 else b),
        Polynomial.C ((-1 : ℚ) ^ j * (((a + b).choose j : ℕ) : ℚ)) *
          ∏ r ∈ Finset.Icc 1 m,
            (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
              Polynomial.C ((a : ℚ) + 1 - (r : ℚ)))

/-- The real fPoly a b 1 is the cast of the rational model (b at least 1 case split on bound). -/
theorem fPoly_one_eq_map (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Papers.arxiv_2110_11549.fPoly a b 1 =
      (fPolyQ a b).map (Rat.castHom ℝ) := by
  rw [Papers.arxiv_2110_11549.fPoly_def, fPolyQ]
  have hab : ¬ (a + b = 0) := by omega
  rw [if_neg hab, if_neg hab]
  simp only []
  have hC : ∀ q : ℚ, (Polynomial.C q).map (Rat.castHom ℝ) = Polynomial.C (q : ℝ) := by
    intro q
    rw [Polynomial.map_C]
    rfl
  have hterm : ∀ j : ℕ, ∀ r : ℕ,
      (Polynomial.C ((b : ℝ) - (j : ℝ)) * (Polynomial.X + 1) +
        Polynomial.C ((a : ℝ) + (1 : ℝ) - (r : ℝ))) =
      (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
        Polynomial.C ((a : ℚ) + 1 - (r : ℚ))).map (Rat.castHom ℝ) := by
    intro j r
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, hC]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      · push_cast
        ring
  by_cases hb1 : b = 1
  · subst hb1
    have hboundN : (if (1 : ℕ) ≤ 1 then 1 + 1 else 1) = 2 := by norm_num
    have hboundZ : (if ((1 : ℕ) : ℤ) ≤ (1 : ℤ) then (1 : ℕ) + 1 else (1 : ℕ)) = 2 := by norm_num
    rw [hboundN, hboundZ, Polynomial.map_mul, Polynomial.map_sum]
    congr 1
    · simp [hC]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_zero, zero_add]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_prod]
      congr 1
      · congr 1
        · simp [hC]
        · exact Finset.prod_congr rfl (fun r _ => by simpa using hterm 0 r)
      · congr 1
        · simp [hC]
        · exact Finset.prod_congr rfl (fun r _ => by simpa using hterm 1 r)
  · have hnotN : ¬ (b ≤ 1) := fun h => hb1 (by omega)
    have hnotZ : ¬ ((b : ℤ) ≤ (1 : ℤ)) := by
      intro h
      have h2 : b ≤ 1 := by exact_mod_cast h
      exact hnotN h2
    have hboundN : (if b ≤ 1 then b + 1 else b) = b := if_neg hnotN
    have hboundZ : (if (b : ℤ) ≤ (1 : ℤ) then b + 1 else b) = b := if_neg hnotZ
    rw [hboundN, hboundZ, Polynomial.map_mul, Polynomial.map_sum]
    congr 1
    · simp [hC]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Polynomial.map_mul, Polynomial.map_prod]
      congr 1
      · simp [hC]
      · exact Finset.prod_congr rfl (fun r _ => by simp only [Nat.cast_one, Int.cast_one]; exact hterm j r)

/-- Reindexing `Icc 1 L` products to `range L` products. -/
theorem prod_Icc_one_eq_range (L : ℕ) (f : ℕ → Polynomial ℚ) :
    (∏ r ∈ Finset.Icc 1 L, f r) = ∏ i ∈ Finset.range L, f (i + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_Icc_succ_top (by omega : (1:ℕ) ≤ L + 1), ih, Finset.prod_range_succ]

/-- The `m`-th coefficient of one summand of `fPolyQ`, in `esymmShiftQ` form. -/
theorem coeff_prod_term (a b j m : ℕ)
    (hm1 : 1 ≤ m) (hmb : m ≤ a + b - 1) :
    ((∏ r ∈ Finset.Icc 1 (a + b - 1),
      (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
        Polynomial.C ((a : ℚ) + 1 - (r : ℚ)))).coeff m) =
    (((b : ℚ) - (j : ℚ)) ^ m) * CfGf.esymmShiftQ (a + b - 1) (((a : ℚ) + (b : ℚ) - (j : ℚ))) (a + b - 1 - m) := by
  rw [prod_Icc_one_eq_range]
  have hfac : ∀ i : ℕ, (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
      Polynomial.C ((a : ℚ) + 1 - ((i + 1 : ℕ) : ℚ))) =
      Polynomial.C ((b : ℚ) - (j : ℚ)) * Polynomial.X +
        Polynomial.C (((a : ℚ) + (b : ℚ) - (j : ℚ)) - (i : ℚ)) := by
    intro i
    have e1 : Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) =
        Polynomial.C ((b : ℚ) - (j : ℚ)) * Polynomial.X + Polynomial.C ((b : ℚ) - (j : ℚ)) := by
      rw [mul_add, mul_one]
    rw [e1, add_assoc, ← Polynomial.C_add]
    congr 2
    push_cast
    ring
  rw [Finset.prod_congr rfl (fun i _ => hfac i), CfGf.prod_factorQ_coeff (a + b - 1) m ((b : ℚ) - (j : ℚ)) (((a : ℚ) + (b : ℚ) - (j : ℚ))) hmb]

/-- The `m`-th coefficient of `fPolyQ` (middle range) via `pmPoly` extraction. -/
theorem coeff_fPolyQ_eq (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm1 : 1 ≤ m) (hmb : m ≤ a + b - 1) :
    (fPolyQ a b).coeff m = (CfGf.qPoly (a + b) m * CfGf.eulerPolyUnshifted m).coeff (b - 1) := by
  have hn : 1 ≤ a + b := by omega
  have hexp : (fPolyQ a b) = Polynomial.C (((a + b - 1).factorial : ℚ))⁻¹ *
      ∑ j ∈ Finset.range (if b ≤ 1 then b + 1 else b),
        Polynomial.C ((-1 : ℚ) ^ j * (((a + b).choose j : ℕ) : ℚ)) *
          ∏ r ∈ Finset.Icc 1 (a + b - 1),
            (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
              Polynomial.C ((a : ℚ) + 1 - (r : ℚ))) := by
    rw [fPolyQ, if_neg (by omega : ¬ (a + b = 0))]
  have hterm : ∀ j : ℕ, j < b →
      (((a + b - 1).factorial : ℚ))⁻¹ *
        ((Polynomial.C ((-1 : ℚ) ^ j * (((a + b).choose j : ℕ) : ℚ)) *
          ∏ r ∈ Finset.Icc 1 (a + b - 1),
            (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
              Polynomial.C ((a : ℚ) + 1 - (r : ℚ)))).coeff m) =
      ((CfGf.pmPoly (a + b) m).coeff j) * (((b - j : ℕ) : ℚ) ^ m) := by
    intro j hjb
    rw [Polynomial.coeff_C_mul, coeff_prod_term a b j m hm1 hmb, CfGf.coeff_pmPoly]
    have hj1 : j ≤ a + b := by omega
    rw [if_pos hj1]
    have hbj : ((b : ℚ) - (j : ℚ)) = ((b - j : ℕ) : ℚ) := by
      rw [← Nat.cast_sub (by omega : j ≤ b)]
    have hs : ((a : ℚ) + (b : ℚ) - (j : ℚ)) = (((a + b : ℕ) : ℚ) - (j : ℚ)) := by push_cast; ring
    rw [hbj, hs]
    ring
  have hsum : (∑ j ∈ Finset.range (if b ≤ 1 then b + 1 else b),
      ((((a + b - 1).factorial : ℚ))⁻¹) *
        ((Polynomial.C ((-1 : ℚ) ^ j * (((a + b).choose j : ℕ) : ℚ)) *
          ∏ r ∈ Finset.Icc 1 (a + b - 1),
            (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
              Polynomial.C ((a : ℚ) + 1 - (r : ℚ)))).coeff m)) =
      ∑ j ∈ Finset.range b, ((CfGf.pmPoly (a + b) m).coeff j) * (((b - j : ℕ) : ℚ) ^ m) := by
    by_cases hb1 : b = 1
    · subst hb1
      have hbound : (if (1:ℕ) ≤ 1 then 1 + 1 else 1) = 2 := by norm_num
      rw [hbound, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_zero, zero_add]
      rw [hterm 0 (by omega)]
      have hz0 := coeff_prod_term a 1 1 m hm1 hmb
      simp only [Nat.cast_one] at hz0
      rw [Polynomial.coeff_C_mul]
      simp only [Nat.cast_one]
      rw [hz0]
      simp [zero_pow (by omega : m ≠ 0), Finset.sum_range_succ]
    · have hnot : ¬ (b ≤ 1) := by omega
      have hbound : (if b ≤ 1 then b + 1 else b) = b := if_neg hnot
      rw [hbound]
      exact Finset.sum_congr rfl (fun j hj => hterm j (by simp only [Finset.mem_range] at hj; omega))
  rw [hexp, Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Finset.mul_sum]
  rw [hsum, CfGf.extraction_identity (a + b) m b hn hm1 hmb hb]

/-- Degree bound for `fPolyQ`: `natDegree ≤ a + b - 1`. -/
theorem natDegree_fPolyQ_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (fPolyQ a b).natDegree ≤ a + b - 1 := by
  have hexp : (fPolyQ a b) = Polynomial.C (((a + b - 1).factorial : ℚ))⁻¹ *
      ∑ j ∈ Finset.range (if b ≤ 1 then b + 1 else b),
        Polynomial.C ((-1 : ℚ) ^ j * (((a + b).choose j : ℕ) : ℚ)) *
          ∏ r ∈ Finset.Icc 1 (a + b - 1),
            (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
              Polynomial.C ((a : ℚ) + 1 - (r : ℚ))) := by
    rw [fPolyQ, if_neg (by omega : ¬ (a + b = 0))]
  rw [hexp]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hcard : (Finset.Icc 1 (a + b - 1)).card = a + b - 1 := by
    rw [Nat.card_Icc]
    omega
  have hfactor : ∀ r ∈ Finset.Icc 1 (a + b - 1),
      (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) +
        Polynomial.C ((a : ℚ) + 1 - (r : ℚ))).natDegree ≤ 1 := by
    intro r _
    have h1 : (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have hC : (Polynomial.C ((b : ℚ) - (j : ℚ))).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      have hX1 : ((Polynomial.X + 1) : Polynomial ℚ).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) ?_
        have hX : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := Polynomial.natDegree_X_le
        have hone : ((1 : Polynomial ℚ)).natDegree ≤ 1 := by rw [Polynomial.natDegree_one]; omega
        exact max_le_iff.mpr ⟨hX, hone⟩
      omega
    have h2 : (Polynomial.C ((a : ℚ) + 1 - (r : ℚ))).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_C]
      omega
    have hle := Polynomial.natDegree_add_le (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1)) (Polynomial.C ((a : ℚ) + 1 - (r : ℚ)))
    omega
  calc (∑ r ∈ Finset.Icc 1 (a + b - 1),
        (Polynomial.C ((b : ℚ) - (j : ℚ)) * (Polynomial.X + 1) + Polynomial.C ((a : ℚ) + 1 - (r : ℚ))).natDegree)
      ≤ ∑ _r ∈ Finset.Icc 1 (a + b - 1), 1 := by
        apply Finset.sum_le_sum
        exact hfactor
    _ = a + b - 1 := by rw [Finset.sum_const, hcard]; simp

/-- Every coefficient of `fPoly a b 1` is nonnegative. -/
theorem coeff_fPolyQ_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    0 ≤ (fPolyQ a b).coeff m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hcast : (((fPolyQ a b).coeff 0 : ℚ) : ℝ) = (Papers.arxiv_2110_11549.fPoly a b 1).coeff 0 := by
      rw [fPoly_one_eq_map a b ha hb, Polynomial.coeff_map]
      rfl
    have h4 : Papers.arxiv_2110_11549.fCount a b 1 0 = 0 := by
      rw [Papers.arxiv_2110_11549.fCount_def]
      rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
      intro x _
      have hsum : (∑ i : Fin (a + b), ((x i : ℕ) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hlt := (x i).isLt
        have hv : (x i).val = 0 := by omega
        simp [hv]
      rw [hsum]
      simp
    have h2 : (Papers.arxiv_2110_11549.fPoly a b 1).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have hev0 := Papers.arxiv_2110_11549.fPoly_eval_eq_fCount a b (c := 1) (t := 0)
      have hev : (Papers.arxiv_2110_11549.fPoly a b 1).eval 0 = (Papers.arxiv_2110_11549.fCount a b 1 0 : ℝ) := by
        have h1 : -((a : ℤ)) - (1 : ℤ) ≤ ((0 : ℕ) : ℤ) := by omega
        have h2 : (1 : ℤ) - (b : ℤ) ≤ ((0 : ℕ) : ℤ) := by omega
        have := hev0 h1 h2
        simpa using this
      rw [hev, h4]
      simp
    have h0 : (fPolyQ a b).coeff 0 = 0 := by
      have hz : (((fPolyQ a b).coeff 0 : ℚ) : ℝ) = 0 := by rw [hcast, h2]
      exact_mod_cast hz
    rw [h0]
  · by_cases hm_mid : m ≤ a + b - 1
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [coeff_fPolyQ_eq a b m ha hb hm1 hm_mid]
      exact CfGf.coeff_qPoly_mul_euler_nonneg (a + b) m (b - 1)
    · have hdeg : (fPolyQ a b).natDegree < m := by
        have := natDegree_fPolyQ_le a b ha hb
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]


/-- Nonnegativity of the real `fPoly a b 1` coefficients, via the rational model. -/
theorem coeff_fPoly_one_nonneg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    0 ≤ (Papers.arxiv_2110_11549.fPoly a b 1).coeff m := by
  rw [fPoly_one_eq_map a b ha hb, Polynomial.coeff_map]
  have h := coeff_fPolyQ_nonneg a b ha hb m
  have hcast : (0 : ℝ) ≤ (((fPolyQ a b).coeff m : ℚ) : ℝ) := by exact_mod_cast h
  exact hcast

/-- Fan--Li Conjecture 4.4. -/
theorem conjectureCF : Papers.arxiv_2110_11549.ConjectureCF := by
  rw [Papers.arxiv_2110_11549.conjectureCF_iff_pm_one]
  intro a b ha hb
  constructor
  · rw [Papers.arxiv_2110_11549.isPolyCoeffNonneg_iff]
    intro m
    exact coeff_fPoly_one_nonneg a b ha hb m
  · rw [Papers.arxiv_2110_11549.fPoly_swap a b (-1), Papers.arxiv_2110_11549.isPolyCoeffNonneg_iff]
    intro m
    exact coeff_fPoly_one_nonneg b a hb ha m

end Cf
