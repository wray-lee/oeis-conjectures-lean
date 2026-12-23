import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The polynomial part of the dimension count

This module is the pure polynomial part of Section 6 of the Lehmer upper
bound paper.  For the resonant monomials `c_ω` of `LehmerSwapEq`, the
polynomials below are the limits `Π_ω` of Lemma `lem:Mc`.  We work over
`ℂ` and use the single index type `Fin (2*r)`: the variable at `2*i` is
`y_i` and the variable at `2*i+1` is `U_i`.

One-variable factor: for `b ≥ 1`,
`f a b = (1-y)^a * Σ_{j=1}^b -(b!/(b-j+1)!) y^(b-j) U^j`
in `MvPolynomial (Fin 2) ℂ` with `y = X 0`, `U = X 1`.  The scalar factors
`1/(k-N)!`, `1/a_i!`, `1/b_i!` of the paper are omitted; they are nonzero
constants and do not affect divisibility, degree bounds or linear
independence.  `PiOmega a b` is the product of the embedded factors.

Main contents (proved):
* definitions `gpoly`, `fpoly`, `PiOmega`, `prodU`, `ePoly`, `evalYU`;
* coefficients of `gpoly`, of `(1-y)^a`, and of `fpoly` at `U`-degree `b`
  (including `coeff_fpoly_top`: coefficient at `U^b` is `-b!`);
* `PiOmega a b` is divisible by `Π_i U_i` (`prodU_dvd_PiOmega`) and has
  total degree at most `Σ a_i + Σ b_i` (`totalDegree_PiOmega_le`).

Not yet proved (definitions `ePoly`, `evalYU` are in place for them):
* linear independence of the one-variable factors, hence of the
  `PiOmega a b` at fixed `r`;
* divisibility by `(Π_i U_i) * e` from vanishing at the resonant points
  (Lemma `lem:div`);
* the dimension count of Proposition `prop:count`.
-/



open Finset MvPolynomial

namespace LehmerPi

noncomputable section

open scoped ComplexOrder

/-- The second summand of a one-variable factor, with `y = X 0`, `U = X 1`. -/
def gpoly (b : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ Finset.range b,
    C (-((b.factorial : ℂ) / (b - j).factorial)) * (X 0) ^ (b - (j + 1)) * (X 1) ^ (j + 1)

/-- The one-variable factor `(1-y)^a * Σ_{j=1}^b -(b!/(b-j+1)!) y^(b-j) U^j`. -/
def fpoly (a b : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (1 - X 0) ^ a * gpoly b

/-- The index of `y_i` in `Fin (2*r)`. -/
def yIdx {r : ℕ} (i : Fin r) : Fin (2 * r) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The index of `U_i` in `Fin (2*r)`. -/
def uIdx {r : ℕ} (i : Fin r) : Fin (2 * r) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The product of the one-variable factors.  The nonzero scalar factors
`1/(k-N)!`, `1/a_i!`, `1/b_i!` of the paper are omitted. -/
def PiOmega {r : ℕ} (a b : Fin r → ℕ) : MvPolynomial (Fin (2 * r)) ℂ :=
  ∏ i : Fin r, rename (fun c : Fin 2 =>
    if c = 0 then yIdx i else uIdx i) (fpoly (a i) (b i))

/-- The product `Π_i U_i`. -/
def prodU {r : ℕ} : MvPolynomial (Fin (2 * r)) ℂ :=
  ∏ i : Fin r, X (uIdx i)

/-- The polynomial `e = Σ_i Π_{j≠i} U_j`. -/
def ePoly {r : ℕ} : MvPolynomial (Fin (2 * r)) ℂ :=
  ∑ i : Fin r, ∏ j ∈ univ \ {i}, X (uIdx j)

/-- Evaluation map at a point given by `y : Fin r → ℂ` and `U : Fin r → ℂ`. -/
def evalYU {r : ℕ} (y U : Fin r → ℂ) : Fin (2 * r) → ℂ :=
  fun c => if h : c.val % 2 = 0 then y ⟨c.val / 2, by omega⟩ else U ⟨c.val / 2, by omega⟩

theorem yIdx_val {r : ℕ} (i : Fin r) : (yIdx i).val = 2 * i.val := rfl

theorem uIdx_val {r : ℕ} (i : Fin r) : (uIdx i).val = 2 * i.val + 1 := rfl

theorem yIdx_ne_uIdx {r : ℕ} (i j : Fin r) : yIdx i ≠ uIdx j := by
  intro h
  have := congrArg Fin.val h
  simp only [yIdx_val, uIdx_val] at this
  omega

theorem uIdx_injective {r : ℕ} : Function.Injective (uIdx : Fin r → Fin (2 * r)) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [uIdx_val] at this
  exact Fin.ext (by omega)

theorem yIdx_injective {r : ℕ} : Function.Injective (yIdx : Fin r → Fin (2 * r)) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [yIdx_val] at this
  exact Fin.ext (by omega)

theorem evalYU_yIdx {r : ℕ} (y U : Fin r → ℂ) (i : Fin r) :
    evalYU y U (yIdx i) = y i := by
  simp [evalYU, yIdx]

theorem evalYU_uIdx {r : ℕ} (y U : Fin r → ℂ) (i : Fin r) :
    evalYU y U (uIdx i) = U i := by
  have h2 : (uIdx i).val % 2 ≠ 0 := by
    show (2 * i.val + 1) % 2 ≠ 0
    omega
  simp only [evalYU, dif_neg h2]
  congr 1
  apply Fin.ext
  show (uIdx i).val / 2 = i.val
  show (2 * i.val + 1) / 2 = i.val
  omega

/-- Coefficients of `gpoly`. -/
theorem coeff_gpoly (b : ℕ) (m : Fin 2 →₀ ℕ) :
    (gpoly b).coeff m =
      if m 1 ≥ 1 ∧ m 1 ≤ b ∧ m 0 + m 1 = b then
        -((b.factorial : ℂ) / (b - (m 1 - 1)).factorial)
      else 0 := by
  classical
  -- each summand is a monomial
  have hmono : ∀ j : ℕ,
      (C (-((b.factorial : ℂ) / (b - j).factorial)) * (X 0) ^ (b - (j + 1)) *
        (X 1) ^ (j + 1) : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single (0 : Fin 2) (b - (j + 1)) +
        Finsupp.single (1 : Fin 2) (j + 1))
        (-((b.factorial : ℂ) / (b - j).factorial)) := by
    intro j
    have hsplit : monomial (Finsupp.single (0 : Fin 2) (b - (j + 1)) +
        Finsupp.single (1 : Fin 2) (j + 1))
        (-((b.factorial : ℂ) / (b - j).factorial)) =
      monomial (Finsupp.single (0 : Fin 2) (b - (j + 1))) (-((b.factorial : ℂ) / (b - j).factorial)) *
        monomial (Finsupp.single (1 : Fin 2) (j + 1)) 1 := by
      rw [monomial_mul_monomial]
      simp
    rw [hsplit, ← C_mul_X_pow_eq_monomial, ← X_pow_eq_monomial]
  by_cases h : m 1 ≥ 1 ∧ m 1 ≤ b ∧ m 0 + m 1 = b
  · rw [if_pos h]
    have hmem : m 1 - 1 ∈ Finset.range b := by
      simp only [Finset.mem_range]; omega
    rw [gpoly, coeff_sum, Finset.sum_eq_single_of_mem _ hmem]
    · rw [hmono]
      simp only [coeff_monomial]
      rw [if_pos (by
        ext c
        fin_cases c <;> simp <;> omega)]
    · intro j hj hjne
      rw [hmono]
      simp only [coeff_monomial]
      apply if_neg
      intro hm
      have h1 := congrFun (congrArg DFunLike.coe hm) 1
      simp at h1
      apply hjne
      omega
  · rw [if_neg h, gpoly, coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hmono]
    simp only [coeff_monomial]
    apply if_neg
    intro hm
    apply h
    have h1 := congrFun (congrArg DFunLike.coe hm) 1
    have h0 := congrFun (congrArg DFunLike.coe hm) 0
    simp at h1 h0
    simp only [Finset.mem_range] at hj
    exact ⟨by omega, by omega, by omega⟩

theorem totalDegree_gpoly_term_le (b j : ℕ) (hj : j + 1 ≤ b) :
    (C (-((b.factorial : ℂ) / (b - j).factorial)) * (X 0) ^ (b - (j + 1)) *
      (X 1) ^ (j + 1) : MvPolynomial (Fin 2) ℂ).totalDegree ≤ b := by
  have hmono : (C (-((b.factorial : ℂ) / (b - j).factorial)) * (X 0) ^ (b - (j + 1)) *
        (X 1) ^ (j + 1) : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single (0 : Fin 2) (b - (j + 1)) +
        Finsupp.single (1 : Fin 2) (j + 1))
        (-((b.factorial : ℂ) / (b - j).factorial)) := by
    have hsplit : monomial (Finsupp.single (0 : Fin 2) (b - (j + 1)) +
        Finsupp.single (1 : Fin 2) (j + 1))
        (-((b.factorial : ℂ) / (b - j).factorial)) =
      monomial (Finsupp.single (0 : Fin 2) (b - (j + 1))) (-((b.factorial : ℂ) / (b - j).factorial)) *
        monomial (Finsupp.single (1 : Fin 2) (j + 1)) 1 := by
      rw [monomial_mul_monomial]
      simp
    rw [hsplit, ← C_mul_X_pow_eq_monomial, ← X_pow_eq_monomial]
  rw [hmono]
  refine (totalDegree_monomial_le _ _).trans ?_
  have hsum : (Finsupp.single (0 : Fin 2) (b - (j + 1)) +
      Finsupp.single (1 : Fin 2) (j + 1)).sum (fun _ e => e) ≤ b := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    omega
  exact hsum

theorem totalDegree_gpoly_le (b : ℕ) : (gpoly b).totalDegree ≤ b := by
  unfold gpoly
  exact totalDegree_finsetSum_le (fun j hj => totalDegree_gpoly_term_le b j
    (by simp only [Finset.mem_range] at hj; omega))

theorem totalDegree_fpoly_le (a b : ℕ) : (fpoly a b).totalDegree ≤ a + b := by
  unfold fpoly
  have hsub : (1 - (X 0 : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_one, totalDegree_X]
    simp
  have hpow : ((1 - (X 0 : MvPolynomial (Fin 2) ℂ)) ^ a).totalDegree ≤ a := by
    refine (totalDegree_pow _ _).trans ?_
    calc a * (1 - (X 0 : MvPolynomial (Fin 2) ℂ)).totalDegree ≤ a * 1 :=
          Nat.mul_le_mul_left a hsub
      _ = a := Nat.mul_one a
  refine (totalDegree_mul _ _).trans ?_
  have h2 := totalDegree_gpoly_le b
  omega

/-- `PiOmega` has total degree at most `Σ a_i + Σ b_i`. -/
theorem totalDegree_PiOmega_le {r : ℕ} (a b : Fin r → ℕ) :
    (PiOmega a b).totalDegree ≤ (∑ i, a i) + ∑ i, b i := by
  unfold PiOmega
  calc (∏ i : Fin r, rename (fun c : Fin 2 =>
        if c = 0 then yIdx i else uIdx i) (fpoly (a i) (b i))).totalDegree
      ≤ ∑ i : Fin r, (rename (fun c : Fin 2 =>
          if c = 0 then yIdx i else uIdx i) (fpoly (a i) (b i))).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin r, (a i + b i) :=
        Finset.sum_le_sum (fun i _ => (totalDegree_rename_le _ _).trans (totalDegree_fpoly_le _ _))
    _ = (∑ i, a i) + ∑ i, b i := by rw [Finset.sum_add_distrib]

theorem totalDegree_prodU {r : ℕ} :
    (prodU (r := r)).totalDegree ≤ r := by
  have hstep : ∀ i : Fin r,
      (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree ≤ 1 := by
    intro i
    have h1 : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) =
        monomial (Finsupp.single (uIdx i) 1) 1 := by
      rw [← X_pow_eq_monomial (σ := Fin (2 * r)) (R := ℂ) (n := uIdx i) (e := 1), pow_one]
    rw [h1]
    refine (totalDegree_monomial_le _ _).trans ?_
    simp
  calc prodU.totalDegree
      ≤ ∑ i : Fin r, (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree := by
        exact totalDegree_finsetProd Finset.univ (fun i => (X (uIdx i) :
          MvPolynomial (Fin (2 * r)) ℂ))
    _ ≤ ∑ _i : Fin r, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hstep i)
    _ = r := by simp

/-- `X_i` divides `gpoly b` for `b ≥ 1` (as `X 1`). -/
theorem dvd_gpoly {b : ℕ} (hb : b ≥ 1) : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ gpoly b := by
  unfold gpoly
  apply Finset.dvd_sum
  intro j _
  refine ⟨C (-((b.factorial : ℂ) / (b - j).factorial)) * (X 0) ^ (b - (j + 1)) *
    (X 1) ^ j, by ring⟩

theorem dvd_fpoly {a b : ℕ} (hb : b ≥ 1) : (X 1 : MvPolynomial (Fin 2) ℂ) ∣ fpoly a b :=
  Dvd.dvd.mul_left (dvd_gpoly hb) _

theorem prodU_dvd_PiOmega {r : ℕ} {a b : Fin r → ℕ} (hb : ∀ i, b i ≥ 1) :
    prodU ∣ PiOmega a b := by
  unfold PiOmega prodU
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  obtain ⟨q, hq⟩ := dvd_fpoly (hb i) (a := a i) (b := b i)
  refine ⟨rename (fun c : Fin 2 => if c = 0 then yIdx i else uIdx i) q, ?_⟩
  rw [hq]
  simp only [map_mul]
  congr 1
  simp [rename_X]

/-- Coefficients of `(1-y)^a` in `MvPolynomial (Fin 2) ℂ`. -/
theorem coeff_one_sub_X_pow (a : ℕ) (m : Fin 2 →₀ ℕ) :
    ((1 - (X 0 : MvPolynomial (Fin 2) ℂ)) ^ a).coeff m =
      if m 1 = 0 ∧ m 0 ≤ a then (-1 : ℂ) ^ (m 0) * (a.choose (m 0) : ℂ) else 0 := by
  classical
  have h : (1 - (X 0 : MvPolynomial (Fin 2) ℂ)) ^ a =
      ∑ k ∈ Finset.range (a + 1),
        C ((-1 : ℂ) ^ k * (a.choose k : ℂ)) * (X 0) ^ k := by
    have h3 : (1 - (X 0 : MvPolynomial (Fin 2) ℂ)) = (-X 0) + 1 := by ring
    rw [h3, (Commute.all _ _).add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [one_pow, mul_one, neg_pow]
    have hcast : ((a.choose k : ℕ) : MvPolynomial (Fin 2) ℂ) =
        C (a.choose k : ℂ) := by simp [C_eq_natCast]
    rw [hcast]
    simp only [map_mul, map_pow, map_one]
    have hCneg : (C (-1 : ℂ) : MvPolynomial (Fin 2) ℂ) = -1 := by simp
    rw [← hCneg, ← map_pow]
    ring
  rw [h, coeff_sum]
  by_cases hm : m 1 = 0 ∧ m 0 ≤ a
  · rw [if_pos hm]
    have hmem : m 0 ∈ Finset.range (a + 1) := by
      simp only [Finset.mem_range]; omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [C_mul_X_pow_eq_monomial]
      simp only [coeff_monomial]
      have hval : (Finsupp.single (0 : Fin 2) (m 0)) = m := by
        ext c
        fin_cases c <;> simp [hm.1]
      rw [if_pos hval]
    · intro k hk hkne
      rw [C_mul_X_pow_eq_monomial]
      simp only [coeff_monomial]
      apply if_neg
      intro hm2
      have h0 := congrFun (congrArg DFunLike.coe hm2) 0
      simp at h0
      exact hkne (by omega)
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro k _
    rw [C_mul_X_pow_eq_monomial]
    simp only [coeff_monomial]
    apply if_neg
    intro hm2
    apply hm
    have h1 := congrFun (congrArg DFunLike.coe hm2) 1
    have h0 := congrFun (congrArg DFunLike.coe hm2) 0
    simp at h1 h0
    simp only [Finset.mem_range] at *
    constructor <;> omega

/-- Coefficient of `fpoly a b` at exponent with `U`-degree `b` and `y`-degree `t`. -/
theorem coeff_fpoly_Udeg {a b : ℕ} (hb : b ≥ 1) (t : ℕ) :
    (fpoly a b).coeff (Finsupp.single 0 t + Finsupp.single 1 b) =
      if t ≤ a then (-1 : ℂ) ^ t * (a.choose t : ℂ) * (-(b.factorial : ℂ)) else 0 := by
  classical
  unfold fpoly
  rw [coeff_mul]
  have hmem : (Finsupp.single (0 : Fin 2) t, Finsupp.single (1 : Fin 2) b) ∈
      Finset.antidiagonal (Finsupp.single (0 : Fin 2) t + Finsupp.single (1 : Fin 2) b) := by
    rw [Finset.mem_antidiagonal]
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp only [Prod.fst, Prod.snd]
    rw [coeff_one_sub_X_pow, coeff_gpoly]
    have e1a : (Finsupp.single (1 : Fin 2) b) 1 = b := by simp
    have e0a : (Finsupp.single (1 : Fin 2) b) 0 = 0 := by simp
    have e1b : (Finsupp.single (0 : Fin 2) t) 1 = 0 := by simp
    have e0b : (Finsupp.single (0 : Fin 2) t) 0 = t := by simp
    by_cases ht : t ≤ a
    · have hcond1 : (Finsupp.single (1 : Fin 2) b) 1 ≥ 1 ∧
          (Finsupp.single (1 : Fin 2) b) 1 ≤ b ∧
          (Finsupp.single (1 : Fin 2) b) 0 + (Finsupp.single (1 : Fin 2) b) 1 = b := by
        rw [e1a, e0a]
        exact ⟨by omega, by omega, by omega⟩
      have hcond2 : (Finsupp.single (0 : Fin 2) t) 1 = 0 ∧ (Finsupp.single (0 : Fin 2) t) 0 ≤ a := by
        rw [e1b, e0b]
        exact ⟨rfl, ht⟩
      rw [if_pos ht, if_pos hcond1, if_pos hcond2, e1a, e0b]
      have hf : (b - (b - 1)).factorial = 1 := by
        have hbb : b - (b - 1) = 1 := by omega
        rw [hbb]
        simp
      rw [hf]
      simp
    · rw [if_neg ht]
      have hcond2 : ¬ ((Finsupp.single (0 : Fin 2) t) 1 = 0 ∧ (Finsupp.single (0 : Fin 2) t) 0 ≤ a) := by
        rw [e1b, e0b]
        exact fun hcc => ht hcc.2
      rw [if_neg hcond2]
      simp
  · intro x hx hxne
    by_cases hg : (gpoly b).coeff x.2 = 0
    · rw [hg, mul_zero]
    · by_cases hx1 : x.1 1 = 0
      · exfalso
        apply hxne
        rw [Finset.mem_antidiagonal] at hx
        have h0 := congrFun (congrArg DFunLike.coe hx) 0
        have h1 := congrFun (congrArg DFunLike.coe hx) 1
        simp only [Finsupp.add_apply] at h0 h1
        have s00 : (Finsupp.single (0 : Fin 2) t) 0 = t := by simp
        have s10 : (Finsupp.single (1 : Fin 2) b) 0 = 0 := by simp
        have s01 : (Finsupp.single (0 : Fin 2) t) 1 = 0 := by simp
        have s11 : (Finsupp.single (1 : Fin 2) b) 1 = b := by simp
        rw [s00, s10] at h0
        rw [s01, s11] at h1
        rw [coeff_gpoly] at hg
        by_cases hgcond : x.2 1 ≥ 1 ∧ x.2 1 ≤ b ∧ x.2 0 + x.2 1 = b
        · have hx21 : x.2 1 = b := by omega
          have hx20 : x.2 0 = 0 := by omega
          have hx10 : x.1 0 = t := by omega
          apply Prod.ext
          · ext c
            fin_cases c
            · simp [hx10]
            · simp [hx1]
          · ext c
            fin_cases c
            · simp [hx20]
            · simp [hx21]
        · rw [if_neg hgcond] at hg
          exact absurd rfl hg
      · rw [coeff_one_sub_X_pow]
        simp [hx1]

theorem coeff_fpoly_top {a b : ℕ} (hb : b ≥ 1) :
    (fpoly a b).coeff (Finsupp.single 1 b) = -((b.factorial : ℂ)) := by
  classical
  have h0 : Finsupp.single (1 : Fin 2) b =
      Finsupp.single (0 : Fin 2) 0 + Finsupp.single (1 : Fin 2) b := by simp
  rw [h0, coeff_fpoly_Udeg hb 0]
  simp

end

end LehmerPi
