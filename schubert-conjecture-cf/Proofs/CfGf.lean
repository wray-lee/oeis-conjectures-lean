module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.GeomSum

/-! Algebraic core for Fan--Li Conjecture 4.4 coefficient nonnegativity.
    Standalone (narrow Mathlib imports only); no Papers / PaperLib dependency. -/

public section

open Finset

namespace CfGf

/-- The binomial polynomial (z choose r) over Q (descending factorial / r!). -/
noncomputable def choosePoly (r : ℕ) : Polynomial ℚ :=
  (r.factorial : ℚ)⁻¹ • ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))

theorem descFactorial_eq_prod_range (n k : ℕ) :
    n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ, mul_comm]

/-- Vandermonde test-set identity:
    C(N, K) = sum_{j} C(R, j) * C(N - R, K - j)  (for R <= N). -/
theorem choose_split (N K R : ℕ) (hR : R ≤ N) :
    N.choose K = ∑ j ∈ Finset.range (K + 1), R.choose j * (N - R).choose (K - j) := by
  have h := Nat.add_choose_eq (N - R) R K
  rw [Nat.sub_add_cancel hR] at h
  rw [h]
  refine Finset.sum_bij (fun ij _ => K - ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij
    simp only [Finset.mem_range]
    omega
  · intro ij1 h1 ij2 h2 heq
    simp only [Finset.mem_antidiagonal] at h1 h2
    have e1 : ij1.1 = ij2.1 := by omega
    have e2 : ij1.2 = ij2.2 := by omega
    exact Prod.ext e1 e2
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨(K - j, j), ?_, by omega⟩
    simp only [Finset.mem_antidiagonal]
    omega
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij
    have hk1 : K - ij.1 = ij.2 := by omega
    rw [mul_comm, hk1]
    congr 1
    congr 1
    omega


/-- Multiset elementary symmetric sum over the values 0, ..., r-1 (as rationals). -/
noncomputable def esymmRange (r k : ℕ) : ℚ :=
  (((Finset.range r).val.map (fun i : ℕ => (i : ℚ)) : Multiset ℚ)).esymm k


theorem esymmRange_zero (r : ℕ) : esymmRange r 0 = 1 := by
  simp [esymmRange, Multiset.esymm_zero]

theorem esymmRange_succ_succ (r k : ℕ) :
    esymmRange (r + 1) (k + 1) = esymmRange r (k + 1) + (r : ℚ) * esymmRange r k := by
  have hmem : r ∉ Finset.range r := by simp
  rw [esymmRange, esymmRange, esymmRange, Finset.range_add_one, Finset.esymm_map_val,
    Finset.esymm_map_val, Finset.esymm_map_val,
    Finset.powersetCard_succ_insert hmem k, Finset.sum_union]
  · rw [Finset.sum_image]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := ht
      simp only [Finset.mem_powersetCard] at ht'
      have hnot : r ∉ t := fun hcon => hmem (ht'.1 hcon)
      rw [Finset.prod_insert hnot]
    · intro s hs t ht heq
      have hs' := Finset.mem_powersetCard.mp hs
      have ht' := Finset.mem_powersetCard.mp ht
      have h1 : s = insert r s \ {r} := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          exact ⟨Or.inr hi, fun hir => hmem (hs'.1 (hir ▸ hi))⟩
        · rintro ⟨hi | hi, hne⟩
          · exact absurd hi hne
          · exact hi
      have h2 : t = insert r t \ {r} := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi
          exact ⟨Or.inr hi, fun hir => hmem (ht'.1 (hir ▸ hi))⟩
        · rintro ⟨hi | hi, hne⟩
          · exact absurd hi hne
          · exact hi
      rw [h1, h2, heq]
  · exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Finset.mem_powersetCard] at ht1
      simp only [Finset.mem_image, Finset.mem_powersetCard] at ht2
      obtain ⟨u, hu, rfl⟩ := ht2
      have hr_mem : r ∈ insert r u := Finset.mem_insert_self r u
      have hsub : insert r u ⊆ Finset.range r := ht1.1
      exact hmem (hsub hr_mem)

theorem esymmRange_self_eq_zero {r : ℕ} (hr : 1 ≤ r) : esymmRange r r = 0 := by
  have hcard : (Finset.range r).card = r := Finset.card_range r
  have hps : Finset.powersetCard r (Finset.range r) = {Finset.range r} := by
    have h := Finset.powersetCard_self (Finset.range r)
    rw [hcard] at h
    exact h
  rw [esymmRange, Finset.esymm_map_val, hps]
  simp only [Finset.sum_singleton]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < r))
  simp

theorem esymmRange_succ_self_eq_zero (r : ℕ) : esymmRange (r + 1) (r + 1) = 0 :=
  esymmRange_self_eq_zero (by omega)

theorem prod_X_sub_C_coeff (r k : ℕ) (hk : k ≤ r) :
    (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff k =
      (-1) ^ (r - k) * (esymmRange r (r - k) : ℚ) := by
  induction r generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [esymmRange_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ, Polynomial.coeff_mul]
    have hcoeff : ∀ t : ℕ, (Polynomial.X - Polynomial.C (r : ℚ)).coeff t =
        (if t = 1 then (1 : ℚ) else 0) + (if t = 0 then -(r : ℚ) else 0) := by
      intro t
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      by_cases h0 : t = 0
      · simp [h0]
      · by_cases h1 : t = 1
        · simp [h0, h1]
        · have h1' : ¬ (1 : ℕ) = t := fun h => h1 h.symm
          simp [h0, h1, h1']
    rw [Finset.sum_congr rfl (g := fun ij => (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 *
        (((if ij.2 = 1 then (1 : ℚ) else 0)) + (if ij.2 = 0 then -(r : ℚ) else 0)))
      (fun ij _ => by rw [hcoeff ij.2])]
    have hterm : ∀ ij : ℕ × ℕ,
        (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 *
        (((if ij.2 = 1 then (1 : ℚ) else 0)) + (if ij.2 = 0 then -(r : ℚ) else 0)) =
        (if ij.2 = 1 then (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0) +
        (if ij.2 = 0 then (-(r : ℚ)) * (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0) := by
      intro ij
      by_cases h1 : ij.2 = 1
      · simp only [h1, ↓reduceIte]
        have h0 : ij.2 ≠ 0 := by omega
        simp [h0]
      · by_cases h0 : ij.2 = 0
        · simp only [h0, ↓reduceIte, h1]
          simp
          ring
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun ij _ => hterm ij), Finset.sum_add_distrib]
    cases k with
    | zero =>
      have hA0 : (∑ ij ∈ Finset.antidiagonal 0,
          (if ij.2 = 1 then (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0)) = 0 := by
        simp
      have hB0 : (∑ ij ∈ Finset.antidiagonal 0,
          (if ij.2 = 0 then (-(r : ℚ)) * (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0)) =
        (-(r : ℚ)) * (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff 0 := by
        rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          have e1 : ij.1 = 0 := by omega
          have e2 : ij.2 = 0 := by omega
          exact absurd (Prod.ext e1 e2) hne
        · intro hcon
          simp at hcon
      rw [hA0, hB0]
      simp only [Nat.sub_zero, zero_add]
      rw [esymmRange_succ_self_eq_zero]
      by_cases hr : r = 0
      · subst hr; simp
      · have hrr : esymmRange r r = 0 := esymmRange_self_eq_zero (by omega)
        rw [ih 0 (Nat.zero_le r)]
        simp only [Nat.sub_zero]
        rw [hrr]
        simp
    | succ k =>
      have hA : (∑ ij ∈ Finset.antidiagonal (k + 1),
          (if ij.2 = 1 then (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0)) =
        (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff k := by
        rw [Finset.sum_eq_single (k, 1)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          by_cases h2 : ij.2 = 1
          · exfalso
            apply hne
            have e1 : ij.1 = k := by omega
            have e2 : ij.2 = 1 := h2
            exact Prod.ext e1 e2
          · simp [h2]
        · intro hcon
          simp at hcon
      have hB : (∑ ij ∈ Finset.antidiagonal (k + 1),
          (if ij.2 = 0 then (-(r : ℚ)) * (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff ij.1 else 0)) =
        (-(r : ℚ)) * (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff (k + 1) := by
        rw [Finset.sum_eq_single (k + 1, 0)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          by_cases h2 : ij.2 = 0
          · exfalso
            apply hne
            have e1 : ij.1 = k + 1 := by omega
            have e2 : ij.2 = 0 := h2
            exact Prod.ext e1 e2
          · simp [h2]
        · intro hcon
          simp at hcon
      rw [hA, hB]
      have hk1 : k ≤ r := by omega
      by_cases hkr : k + 1 ≤ r
      · rw [ih k hk1, ih (k + 1) hkr]
        have hsign : (-1 : ℚ) ^ (r - k) = -((-1) ^ (r - (k + 1))) := by
          have h1 : r - k = (r - (k + 1)) + 1 := by omega
          rw [h1, pow_succ]
          ring
        have hesy : esymmRange (r + 1) (r - k) =
            esymmRange r (r - k) + (r : ℚ) * esymmRange r (r - (k + 1)) := by
          have h2 : (r - k) = (r - (k + 1)) + 1 := by omega
          rw [h2]
          exact esymmRange_succ_succ r (r - (k + 1))
        have hgoal : r + 1 - (k + 1) = r - k := by omega
        rw [hgoal, hesy, hsign]
        ring
      · have hkeq : k = r := by omega
        rw [hkeq, ih r (le_refl r)]
        have hdeg : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree ≤ r := by
          calc
            (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
                ≤ ∑ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
              Polynomial.natDegree_prod_le (Finset.range r) (fun i => Polynomial.X - Polynomial.C (i : ℚ))
            _ ≤ ∑ _i ∈ Finset.range r, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Polynomial.natDegree_X_sub_C_le _
            _ = r := by simp
        have hcoeff0 : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff (r + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff0]
        simp [esymmRange_zero]

theorem esymmRange_eq_stirlingFirst (r m : ℕ) (hm : m ≤ r) :
    esymmRange r (r - m) = (Nat.stirlingFirst r m : ℚ) := by
  induction r generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [esymmRange_zero]
  | succ r ih =>
    cases m with
    | zero =>
      simp only [Nat.sub_zero]
      have h1 : esymmRange (r + 1) (r + 1) = 0 := esymmRange_succ_self_eq_zero r
      have h2 : Nat.stirlingFirst (r + 1) 0 = 0 := Nat.stirlingFirst_succ_zero _
      rw [h1, h2]; simp
    | succ m =>
      have hidx1 : r + 1 - (m + 1) = r - m := by omega
      rw [hidx1, Nat.stirlingFirst_succ_succ]
      by_cases hmr : m < r
      · have h2 : r - m = (r - (m + 1)) + 1 := by omega
        rw [h2, esymmRange_succ_succ]
        have hrw : r - (m + 1) + 1 = r - m := by omega
        rw [hrw, ih m (by omega), ih (m + 1) (by omega)]
        push_cast
        ring
      · have hmeq : m = r := by omega
        subst hmeq
        simp only [Nat.sub_self]
        rw [esymmRange_zero]
        rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : m < m + 1), Nat.stirlingFirst_self]
        simp

theorem choosePoly_coeff (r m : ℕ) :
    (choosePoly r).coeff m = (-1) ^ (r - m) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ) := by
  by_cases hm : m ≤ r
  · rw [choosePoly, Polynomial.coeff_smul, prod_X_sub_C_coeff r m hm,
      esymmRange_eq_stirlingFirst r m hm]
    rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · have hlt : r < m := by omega
    have hdeg : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree ≤ r := by
      calc
        (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).natDegree
            ≤ ∑ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
          Polynomial.natDegree_prod_le (Finset.range r) (fun i => Polynomial.X - Polynomial.C (i : ℚ))
        _ ≤ ∑ _i ∈ Finset.range r, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Polynomial.natDegree_X_sub_C_le _
        _ = r := by simp
    have hcoeff0 : (∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℚ))).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hs0 : Nat.stirlingFirst r m = 0 := Nat.stirlingFirst_eq_zero_of_lt hlt
    rw [choosePoly, Polynomial.coeff_smul, hcoeff0, hs0]
    simp

theorem choosePoly_natCast (r : ℕ) (w : ℕ) :
    (choosePoly r).eval (w : ℚ) = (w.choose r : ℚ) := by
  have hprod : (∏ i ∈ Finset.range r, ((w : ℚ) - (i : ℚ))) = (w.descFactorial r : ℚ) := by
    rw [descFactorial_eq_prod_range, Nat.cast_prod]
    by_cases hrw : r ≤ w
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [Nat.cast_sub (by omega : i ≤ w)]
    · have hlt : w < r := by omega
      have h1 : (∏ i ∈ Finset.range r, ((w - i : ℕ) : ℚ)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
        simp
      have h2 : (∏ i ∈ Finset.range r, ((w : ℚ) - (i : ℚ))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
        simp
      rw [h1, h2]
  rw [choosePoly]
  simp only [Polynomial.eval_smul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [inv_mul_cancel_left₀ (by positivity : (r.factorial : ℚ) ≠ 0)]

theorem choosePoly_add (K w : ℕ) :
    (choosePoly K).comp (Polynomial.X + Polynomial.C (w : ℚ)) =
      ∑ r ∈ Finset.range (K + 1), (w.choose (K - r) : ℚ) • choosePoly r := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinj : Function.Injective (fun t : ℕ => (t : ℚ)) := by
    intro a b h
    exact Nat.cast_injective (R := ℚ) h
  have hrange := Set.infinite_range_of_injective hinj
  refine hrange.mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_setOf_eq]
  rw [Polynomial.eval_comp]
  have h1 : Polynomial.eval (t : ℚ) (Polynomial.X + Polynomial.C (w : ℚ)) = ((t + w : ℕ) : ℚ) := by
    simp
  rw [h1, choosePoly_natCast, Polynomial.eval_finsetSum]
  have hterm : ∀ r ∈ Finset.range (K + 1),
      Polynomial.eval (t : ℚ) ((w.choose (K - r) : ℚ) • choosePoly r) =
        ((w.choose (K - r) : ℚ) * (t.choose r : ℚ)) := by
    intro r _
    rw [Polynomial.eval_smul, choosePoly_natCast, smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  have hvand := choose_split (t + w) K w (by omega)
  have htw : t + w - w = t := by omega
  rw [htw] at hvand
  rw [hvand]
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_range] at hr
  have hKr : K + 1 - 1 - r = K - r := by omega
  have hKr2 : K - (K - r) = r := by omega
  rw [hKr, hKr2]

theorem stepOne (n : ℕ) (hn : 1 ≤ n) (x : Polynomial ℚ) :
    (∑ j ∈ Finset.range (n + 1), Polynomial.C ((-1) ^ j * (n.choose j : ℚ)) * x ^ j *
      ((choosePoly (n - 1)).comp (Polynomial.X + Polynomial.C ((n - j : ℕ) : ℚ)))) =
    ∑ r ∈ Finset.range n, Polynomial.C ((n.choose (r + 1) : ℚ)) * (1 - x) ^ (r + 1) *
      choosePoly r := by
  have hrange : Finset.range (n - 1 + 1) = Finset.range n := by
    congr 1
    omega
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Polynomial.C ((-1) ^ j * (n.choose j : ℚ)) * x ^ j *
        ((choosePoly (n - 1)).comp (Polynomial.X + Polynomial.C ((n - j : ℕ) : ℚ))) =
      ∑ s ∈ Finset.range n, (Polynomial.C (((-1) ^ j * (n.choose j : ℚ)) *
        ((n - j).choose (n - 1 - s) : ℚ)) * x ^ j) * choosePoly s := by
    intro j _
    rw [choosePoly_add, hrange, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.qsmul_eq_C_mul]
    simp only [Polynomial.C_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hr => ?_
  simp only [Finset.mem_range] at hr
  have hr1 : s + 1 ≤ n := hr
  have hfac : ∀ j : ℕ, ((-1) ^ j * (n.choose j : ℚ)) * ((n - j).choose (n - 1 - s) : ℚ) =
      (n.choose (s + 1) : ℚ) * ((s + 1).choose j : ℚ) * (-1) ^ j := by
    intro j
    by_cases hj : j ≤ n
    · by_cases hj2 : j ≤ s + 1
      · have hsplit : n.choose (s + 1) * (s + 1).choose j =
            n.choose j * (n - j).choose (s + 1 - j) :=
          Nat.choose_mul hj2
        have hsymm : (n - j).choose (n - 1 - s) = (n - j).choose (s + 1 - j) := by
          have h := Nat.choose_symm (n := n - j) (k := n - 1 - s) (by omega)
          have hidx : n - j - (n - 1 - s) = s + 1 - j := by omega
          rw [hidx] at h
          exact h.symm
        have hsplitQ : (n.choose j : ℚ) * ((n - j).choose (s + 1 - j) : ℚ) =
            (n.choose (s + 1) : ℚ) * ((s + 1).choose j : ℚ) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← hsplit]
        calc ((-1) ^ j * (n.choose j : ℚ)) * ((n - j).choose (n - 1 - s) : ℚ)
            = ((-1) ^ j * (n.choose j : ℚ)) * ((n - j).choose (s + 1 - j) : ℚ) := by
              rw [hsymm]
          _ = ((n.choose j : ℚ) * ((n - j).choose (s + 1 - j) : ℚ)) * (-1) ^ j := by ring
          _ = ((n.choose (s + 1) : ℚ) * ((s + 1).choose j : ℚ)) * (-1) ^ j := by rw [hsplitQ]
          _ = (n.choose (s + 1) : ℚ) * ((s + 1).choose j : ℚ) * (-1) ^ j := by ring
      · have e1 : (n - j).choose (n - 1 - s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have e2 : (s + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [e1, e2]
        simp
    · have e1 : n.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e2 : (s + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [e1, e2]
      simp
  have hterm2 : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.C (((-1) ^ j * (n.choose j : ℚ)) * ((n - j).choose (n - 1 - s) : ℚ)) * x ^ j) =
      Polynomial.C ((n.choose (s + 1) : ℚ)) *
        (Polynomial.C (((s + 1).choose j : ℚ) * (-1) ^ j) * x ^ j) := by
    intro j _
    rw [hfac j]
    simp only [Polynomial.C_mul]
    ring
  have hbinom : (1 - x) ^ (s + 1) =
      ∑ j ∈ Finset.range (s + 1 + 1), Polynomial.C (((s + 1).choose j : ℚ) * (-1) ^ j) * x ^ j := by
    have h1 : (1 - x : Polynomial ℚ) = (-x) + 1 := by ring
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-x) ^ j = Polynomial.C ((-1) ^ j) * x ^ j := by
      have hx : (-x : Polynomial ℚ) = Polynomial.C (-1) * x := by simp
      rw [hx, mul_pow, ← Polynomial.C_pow]
    rw [hneg]
    simp only [one_pow, mul_one]
    have hcast : ((s + 1).choose j : Polynomial ℚ) =
        Polynomial.C (((s + 1).choose j : ℚ)) := by simp
    rw [hcast, Polynomial.C_mul]
    ring
  have hpad : (∑ j ∈ Finset.range (s + 1 + 1), Polynomial.C (((s + 1).choose j : ℚ) * (-1) ^ j) * x ^ j) =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (((s + 1).choose j : ℚ) * (-1) ^ j) * x ^ j := by
    refine Finset.sum_subset (fun j hj => ?_) fun j hj1 hj2 => ?_
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range] at hj1 hj2
      have hlt : s + 1 < j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, hbinom, hpad]






/-- Power series in v over Polynomial Q: the inverse of (1 - X_PSV) as a unit value. -/
noncomputable def invOneSubPS : PowerSeries (Polynomial ℚ) :=
  (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val

/-- The power series S(v) = sum_{k>=1} ((1+X+...+X^{k-1})/k) v^k over Q[X]. -/
noncomputable def stirlingPS : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => if k = 0 then 0 else
    (∑ i ∈ Finset.range k, Polynomial.X ^ i) * Polynomial.C (1 / (k : ℚ))

/-- L(v) = (1-X) S(v). -/
noncomputable def logPS : PowerSeries (Polynomial ℚ) :=
  (1 - PowerSeries.C Polynomial.X) * stirlingPS

/-- Y(v) = (1-X) v / (1-v). -/
noncomputable def ratioPS : PowerSeries (Polynomial ℚ) :=
  (1 - PowerSeries.C Polynomial.X) * PowerSeries.X * invOneSubPS

/-- W_m(v) coefficients: sum_r coeff k (Y^r) * ((-1)^{r-m} s(r,m)/r!). -/
noncomputable def stirlingW (m : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k =>
    finsum fun r : ℕ =>
      (PowerSeries.coeff k (ratioPS ^ r)) *
        (Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)))

theorem coeff_invOneSubPS (n : ℕ) : PowerSeries.coeff n invOneSubPS = 1 := by
  rw [invOneSubPS, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  simp

theorem invOneSub_mul_one_sub : invOneSubPS * (1 - PowerSeries.X) = 1 := by
  have h := (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  unfold invOneSubPS
  simpa using h

theorem coeff_stirlingPS (k : ℕ) :
    PowerSeries.coeff k stirlingPS =
      if k = 0 then 0 else
        (∑ i ∈ Finset.range k, Polynomial.X ^ i) * Polynomial.C (1 / (k : ℚ)) := by
  rw [stirlingPS]
  simp [PowerSeries.coeff_mk]

theorem constantCoeff_stirlingPS : PowerSeries.constantCoeff stirlingPS = 0 := by
  have h := coeff_stirlingPS 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  simp

theorem hasSubst_ratioPS : PowerSeries.HasSubst ratioPS := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [ratioPS]
  simp [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]

theorem hasSubst_stirlingPS : PowerSeries.HasSubst stirlingPS :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_stirlingPS

/-- The power series inverse of (1 - x*v): coefficients X^k. -/
noncomputable def invOneSubXvPS : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => Polynomial.X ^ n

theorem coeff_invOneSubXvPS (n : ℕ) :
    PowerSeries.coeff n invOneSubXvPS = Polynomial.X ^ n := by
  rw [invOneSubXvPS]
  simp [PowerSeries.coeff_mk]

theorem invOneSubXv_mul : invOneSubXvPS * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  have hcoeff1 : ∀ p : ℕ × ℕ, p.1 + p.2 = n →
      PowerSeries.coeff p.1 invOneSubXvPS *
        PowerSeries.coeff p.2 (1 - PowerSeries.C Polynomial.X * PowerSeries.X) =
      if p.2 = 0 then Polynomial.X ^ n else if p.2 = 1 then -(Polynomial.X ^ n) else 0 := by
    rintro ⟨a, b⟩ hab
    have hsub : PowerSeries.coeff b (1 - PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff b (1 : PowerSeries (Polynomial ℚ)) -
          PowerSeries.coeff b (PowerSeries.C Polynomial.X * PowerSeries.X) := by
      rw [map_sub]
    rw [hsub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_invOneSubXvPS]
    by_cases hb0 : b = 0
    · subst hb0
      simp at hab ⊢
      rw [hab]
    · by_cases hb1 : b = 1
      · subst hb1
        have ha : a = n - 1 := by omega
        rw [ha]
        simp only []
        have hsucc : n - 1 + 1 = n := by omega
        have hpow : (Polynomial.X : Polynomial ℚ) ^ (n - 1) * Polynomial.X = Polynomial.X ^ n := by
          rw [← pow_succ, hsucc]
        have hpow2 : (Polynomial.X : Polynomial ℚ) ^ n * Polynomial.X = Polynomial.X ^ (n + 1) := by rw [pow_succ]
        simp [hpow, hpow2]
      · simp [hb0, hb1]
  rw [Finset.sum_congr rfl (fun p hp => hcoeff1 p (Finset.mem_antidiagonal.mp hp))]
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : (∑ p ∈ Finset.antidiagonal n, (if p.2 = 0 then (Polynomial.X : Polynomial ℚ) ^ n else if p.2 = 1 then -(Polynomial.X ^ n : Polynomial ℚ) else 0)) =
        Polynomial.X ^ n + (-(Polynomial.X ^ n : Polynomial ℚ)) := by
      have hmem0 : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by simp)
      have hmem1 : (n - 1, 1) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
      have hne : (n, 0) ≠ (n - 1, 1) := by intro h; have h2 := congrArg Prod.snd h; simp at h2
      have hmem1' : (n - 1, 1) ∈ Finset.antidiagonal n := hmem1
      rw [← Finset.add_sum_erase _ _ hmem0]
      have h1mem : (n - 1, 1) ∈ (Finset.antidiagonal n).erase (n, 0) := Finset.mem_erase.mpr ⟨hne.symm, hmem1⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hzero : ∀ p ∈ ((Finset.antidiagonal n).erase (n, 0)).erase (n - 1, 1),
          (if p.2 = 0 then (Polynomial.X : Polynomial ℚ) ^ n else if p.2 = 1 then -((Polynomial.X : Polynomial ℚ) ^ n) else 0) = 0 := by
        rintro ⟨a, b⟩ hab
        have hab0 : (a, b) ∈ Finset.antidiagonal n := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hab)
        have hne0 : (a, b) ≠ (n, 0) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hab)).1
        have hne1 : (a, b) ≠ (n - 1, 1) := (Finset.mem_erase.mp hab).1
        simp only [Finset.mem_antidiagonal] at hab0
        by_cases hb0 : b = 0
        · exfalso; apply hne0; simp [hb0] at hab0 ⊢; omega
        · by_cases hb1 : b = 1
          · exfalso; apply hne1; simp [hb1] at hab0 ⊢; omega
          · simp [hb0, hb1]
      rw [Finset.sum_eq_zero hzero]
      simp
    rw [h1]
    simp [hn]


theorem one_subXv_mul_invOneSubXv : (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * invOneSubXvPS = 1 := by
  rw [mul_comm]; exact invOneSubXv_mul

theorem coeff_stirlingPS_succ (k : ℕ) :
    PowerSeries.coeff (k + 1) stirlingPS =
      (∑ i ∈ Finset.range (k + 1), Polynomial.X ^ i) * Polynomial.C (1 / ((k + 1 : ℕ) : ℚ)) := by
  rw [coeff_stirlingPS]
  simp

theorem derivative_stirlingPS_mul_one_sub :
    PowerSeries.derivative stirlingPS * (1 - PowerSeries.C Polynomial.X) =
      PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubXvPS := by
  ext n
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative stirlingPS) =
      (∑ i ∈ Finset.range (k + 1), Polynomial.X ^ i) * Polynomial.C (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : Polynomial ℚ) := by
    intro k
    rw [PowerSeries.coeff_derivative, coeff_stirlingPS_succ]
    congr 1
    · congr 1
      push_cast
      ring
  have hmul : PowerSeries.coeff n (PowerSeries.derivative stirlingPS * (1 - PowerSeries.C Polynomial.X)) =
      PowerSeries.coeff n (PowerSeries.derivative stirlingPS) * (1 - Polynomial.X) := by
    have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) = PowerSeries.C (1 - Polynomial.X) := by
      ext k; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
    rw [hC, mul_comm, PowerSeries.coeff_C_mul]
    ring
  have hRHS : PowerSeries.coeff n (PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubXvPS) =
      (1 - Polynomial.X) * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) := by
    have hCmul : PowerSeries.coeff n (PowerSeries.C (1 - Polynomial.X) * (invOneSubPS * invOneSubXvPS)) =
        (1 - Polynomial.X) * PowerSeries.coeff n (invOneSubPS * invOneSubXvPS) := by
      rw [PowerSeries.coeff_C_mul]
    have heq : PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubXvPS =
        PowerSeries.C (1 - Polynomial.X) * (invOneSubPS * invOneSubXvPS) := by ring
    rw [heq, hCmul]
    congr 1
    rw [PowerSeries.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 invOneSubPS * PowerSeries.coeff p.2 invOneSubXvPS = Polynomial.X ^ p.2 := by
      intro p _
      rw [coeff_invOneSubPS, coeff_invOneSubXvPS, one_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Polynomial.X ^ b) n]
    have hsucc : n.succ = n + 1 := rfl
    rw [hsucc, ← Finset.sum_range_reflect (fun i => Polynomial.X ^ i) (n + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hmul, hRHS, hcoeff]
  by_cases hn : n = 0
  · subst hn; simp
  · have hgeom : (∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℚ) ^ i) * (1 - (Polynomial.X : Polynomial ℚ)) = 1 - (Polynomial.X : Polynomial ℚ) ^ (n + 1) := by
      have h := geom_sum_mul_add ((Polynomial.X - 1 : Polynomial ℚ)) (n + 1)
      simp only [sub_add_cancel] at h
      rw [← h]; ring
    have hcast : (((n + 1 : ℕ) : Polynomial ℚ)) * Polynomial.C (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul]
      simp only [Nat.cast_add, Nat.cast_one, one_div]
      rw [mul_inv_cancel₀ hne, Polynomial.C_1]
    have hcomm : (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * Polynomial.C (1 / ((n + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : Polynomial ℚ)) =
        (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) := by
      have hstep : (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * Polynomial.C (1 / ((n + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : Polynomial ℚ)) =
          (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * ((((n + 1 : ℕ) : Polynomial ℚ)) * Polynomial.C (1 / ((n + 1 : ℕ) : ℚ))) := by ring
      rw [hstep, hcast, mul_one]
    rw [hcomm]
    rw [mul_comm]

/-- The log series derivative, proved coefficientwise from `derivative_stirlingPS_mul_one_sub`. -/
theorem derivative_logPS :
    PowerSeries.derivative logPS =
      PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubXvPS := by
  have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (1 - Polynomial.X) := by
    ext k; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  ext n : 1
  rw [PowerSeries.coeff_derivative]
  have hlog : PowerSeries.coeff (n + 1) logPS =
      (1 - Polynomial.X) * PowerSeries.coeff (n + 1) stirlingPS := by
    rw [logPS, hC, PowerSeries.coeff_C_mul]
  rw [hlog]
  have h := congrArg (fun φ => PowerSeries.coeff n φ) derivative_stirlingPS_mul_one_sub
  rw [hC, mul_comm (PowerSeries.derivative stirlingPS) (PowerSeries.C (1 - Polynomial.X)),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative] at h
  rw [← h]
  ring

theorem one_add_ratioPS_mul_one_sub :
    (1 + ratioPS) * (1 - PowerSeries.X) = 1 - PowerSeries.C Polynomial.X * PowerSeries.X := by
  have h1Y : (1 + ratioPS) * (1 - PowerSeries.X) = (1 - PowerSeries.X) +
      (1 - PowerSeries.C Polynomial.X) * PowerSeries.X * (invOneSubPS * (1 - PowerSeries.X)) := by
    rw [ratioPS]; ring
  rw [h1Y, invOneSub_mul_one_sub]
  ring

theorem derivative_invOneSubPS :
    PowerSeries.derivative invOneSubPS = invOneSubPS ^ 2 := by
  ext n : 1
  rw [PowerSeries.coeff_derivative, coeff_invOneSubPS]
  have hsq : PowerSeries.coeff n (invOneSubPS ^ 2) = ((n + 1 : ℕ) : Polynomial ℚ) := by
    rw [sq, PowerSeries.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 invOneSubPS * PowerSeries.coeff p.2 invOneSubPS = 1 := by
      intro p _; rw [coeff_invOneSubPS, coeff_invOneSubPS, mul_one]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hsq]
  simp

theorem derivative_ratioPS :
    PowerSeries.derivative ratioPS =
      PowerSeries.C (1 - Polynomial.X) * invOneSubPS ^ 2 := by
  have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (1 - Polynomial.X) := by
    ext k : 1; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  ext n : 1
  rw [PowerSeries.coeff_derivative]
  have hY : ∀ k : ℕ, PowerSeries.coeff k ratioPS =
      (1 - Polynomial.X) * (if k = 0 then (0 : Polynomial ℚ) else 1) := by
    intro k
    have hmul : PowerSeries.coeff k ((1 - PowerSeries.C Polynomial.X) * PowerSeries.X * invOneSubPS) =
        (1 - Polynomial.X) * (if k = 0 then (0 : Polynomial ℚ) else 1) := by
      have heq : (1 - PowerSeries.C Polynomial.X) * PowerSeries.X * invOneSubPS =
          PowerSeries.C (1 - Polynomial.X) * (PowerSeries.X * invOneSubPS) := by rw [hC]; ring
      rw [heq, PowerSeries.coeff_C_mul]
      have hh := PowerSeries.coeff_X_pow_mul' invOneSubPS 1 k
      simp only [pow_one] at hh
      rw [hh]
      by_cases hk : k = 0
      · subst hk
        simp
      · have hle : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        simp [hle, hk, coeff_invOneSubPS]
    rw [ratioPS]
    exact hmul
  rw [hY]
  have hdmul : PowerSeries.coeff n (PowerSeries.C (1 - Polynomial.X) * invOneSubPS ^ 2) =
      (1 - Polynomial.X) * ((n + 1 : ℕ) : Polynomial ℚ) := by
    rw [PowerSeries.coeff_C_mul]
    have hsq : PowerSeries.coeff n (invOneSubPS ^ 2) = ((n + 1 : ℕ) : Polynomial ℚ) := by
      rw [sq, PowerSeries.coeff_mul]
      have hterm : ∀ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 invOneSubPS * PowerSeries.coeff p.2 invOneSubPS = 1 := by
        intro p _; rw [coeff_invOneSubPS, coeff_invOneSubPS, mul_one]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hsq]
  rw [hdmul]
  by_cases hn : n = 0
  · subst hn; simp
  · have hsucc : n + 1 ≠ 0 := by omega
    rw [if_neg hsucc, mul_one]
    push_cast
    ring

/-- The key derivative comparison `Y' = (1+Y) * L'`. -/
theorem derivative_ratioPS_eq :
    PowerSeries.derivative ratioPS = (1 + ratioPS) * PowerSeries.derivative logPS := by
  have h1Y : 1 + ratioPS = invOneSubPS * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) := by
    calc 1 + ratioPS = (1 + ratioPS) * (invOneSubPS * (1 - PowerSeries.X)) := by
          rw [invOneSub_mul_one_sub, mul_one]
      _ = ((1 + ratioPS) * (1 - PowerSeries.X)) * invOneSubPS := by ring
      _ = (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * invOneSubPS := by
          rw [one_add_ratioPS_mul_one_sub]
      _ = invOneSubPS * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) := by ring
  rw [derivative_ratioPS, derivative_logPS, h1Y]
  have e : (invOneSubPS * (1 - PowerSeries.C Polynomial.X * PowerSeries.X)) *
      (PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubXvPS) =
      PowerSeries.C (1 - Polynomial.X) * invOneSubPS * invOneSubPS *
        (invOneSubXvPS * (1 - PowerSeries.C Polynomial.X * PowerSeries.X)) := by ring
  rw [e, invOneSubXv_mul]
  ring

/-- The Stirling generating series `F_m` in the v variable, before substituting `Y`. -/
noncomputable def stirlingF (m : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun r =>
    Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ))

theorem coeff_stirlingF (m r : ℕ) :
    PowerSeries.coeff r (stirlingF m) =
      Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := by
  rw [stirlingF]
  simp [PowerSeries.coeff_mk]

/-- `W_m` is the substitution of `F_m` at `Y`. -/
theorem stirlingW_eq_subst (m : ℕ) :
    stirlingW m = (stirlingF m).subst ratioPS := by
  ext k : 1
  rw [PowerSeries.coeff_subst' hasSubst_ratioPS]
  rw [stirlingW]
  simp only [PowerSeries.coeff_mk, coeff_stirlingF, smul_eq_mul, mul_comm]

/-- Coefficient form of `(1+X) * F'_m = F_{m-1}` over Q. -/
theorem stirlingCoeff_deriv_mul (m r : ℕ) (hm : 1 ≤ m) :
    (((-1) ^ (r + 1 - m) : ℚ) * (Nat.stirlingFirst (r + 1) m : ℚ) /
        ((r + 1).factorial : ℚ)) * (((r + 1 : ℕ)) : ℚ)
      + (if r = 0 then 0 else (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) /
          (r.factorial : ℚ)) * (r : ℚ))
    = ((-1) ^ (r - (m - 1)) : ℚ) * (Nat.stirlingFirst r (m - 1) : ℚ) / (r.factorial : ℚ) := by
  have hne : ((r.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hne1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  rcases Nat.lt_or_ge r (m - 1) with hlt | hge
  · have hz1 : Nat.stirlingFirst (r + 1) m = 0 :=
      Nat.stirlingFirst_eq_zero_of_lt (by omega)
    have hz2 : Nat.stirlingFirst r m = 0 :=
      Nat.stirlingFirst_eq_zero_of_lt (by omega)
    have hz3 : Nat.stirlingFirst r (m - 1) = 0 :=
      Nat.stirlingFirst_eq_zero_of_lt hlt
    simp [hz1, hz2, hz3]
  · by_cases hr : r = m - 1
    · have hz2 : Nat.stirlingFirst r m = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      have h1 : Nat.stirlingFirst (r + 1) m = 1 := by
        have hr1 : r + 1 = m := by omega
        rw [hr1]
        exact Nat.stirlingFirst_self m
      have h3 : Nat.stirlingFirst r (m - 1) = 1 := by
        rw [hr]
        exact Nat.stirlingFirst_self (m - 1)
      have e1 : r + 1 - m = 0 := by omega
      have e2 : r - (m - 1) = 0 := by omega
      rw [hz2, h1, h3, e1, e2]
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · simp only [if_neg hr0, Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.cast_one,
          pow_zero, one_mul]
        rw [Nat.factorial_succ]
        push_cast
        field_simp <;> ring
    · have hmr : m ≤ r := by omega
      have hr0 : r ≠ 0 := by omega
      have e1 : r + 1 - m = (r - m) + 1 := by omega
      have e2 : r - (m - 1) = (r - m) + 1 := by omega
      have hrec : Nat.stirlingFirst (r + 1) m =
          r * Nat.stirlingFirst r m + Nat.stirlingFirst r (m - 1) := by
        have h := Nat.stirlingFirst_succ_succ r (m - 1)
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at h
      rw [e1, e2, hrec, if_neg hr0, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      field_simp <;> ring

/-- The recurrence `(1+X) * F'_m = F_{m-1}` as power series. -/
theorem stirlingF_deriv_mul (m : ℕ) (hm : 1 ≤ m) :
    (1 + PowerSeries.X) * PowerSeries.derivative (stirlingF m) = stirlingF (m - 1) := by
  ext r : 1
  have hsplit : PowerSeries.coeff r ((1 + PowerSeries.X) * PowerSeries.derivative (stirlingF m)) =
      PowerSeries.coeff r (PowerSeries.derivative (stirlingF m)) +
        (if 1 ≤ r then PowerSeries.coeff (r - 1) (PowerSeries.derivative (stirlingF m)) else 0) := by
    rw [add_mul, one_mul, map_add]
    congr 1
    have hh := PowerSeries.coeff_X_pow_mul' (PowerSeries.derivative (stirlingF m)) 1 r
    simp only [pow_one] at hh
    exact hh
  rw [hsplit, PowerSeries.coeff_derivative, coeff_stirlingF]
  by_cases hr : r = 0
  · subst hr
    rw [if_neg (show ¬ (1 ≤ (0 : ℕ)) by omega), add_zero, coeff_stirlingF]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
    congr 1
    have h := stirlingCoeff_deriv_mul m 0 hm
    simpa using h
  · rw [if_pos (Nat.one_le_iff_ne_zero.mpr hr), PowerSeries.coeff_derivative]
    have hsucc : r - 1 + 1 = r := by omega
    rw [hsucc, coeff_stirlingF, coeff_stirlingF]
    rw [← Nat.cast_add_one, ← Nat.cast_add_one, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]
    congr 1
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
    have h := stirlingCoeff_deriv_mul m r hm
    rwa [if_neg hr] at h

theorem subst_one_ratioPS : (1 : PowerSeries (Polynomial ℚ)).subst ratioPS = 1 := by
  rw [← PowerSeries.coe_substAlgHom hasSubst_ratioPS]
  exact map_one _

theorem constantCoeff_ratioPS : PowerSeries.constantCoeff ratioPS = 0 := by
  rw [ratioPS]
  simp [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]

theorem constantCoeff_logPS : PowerSeries.constantCoeff logPS = 0 := by
  rw [logPS, map_mul, constantCoeff_stirlingPS, mul_zero]

theorem derivative_smul_rat (c : ℚ) (φ : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (c • φ) = c • PowerSeries.derivative φ := by
  ext n : 1
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_mul_assoc]

theorem rat_smul_mul_natCast (q : ℚ) (n : ℕ) (φ : PowerSeries (Polynomial ℚ)) :
    q • (((n : PowerSeries (Polynomial ℚ))) * φ) = (q * (n : ℚ)) • φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast]
  ring

/-- `F_0 = 1`: only the `r = 0` Stirling coefficient survives. -/
theorem stirlingF_zero : stirlingF 0 = 1 := by
  ext r
  rw [coeff_stirlingF, PowerSeries.coeff_one]
  cases r with
  | zero => simp
  | succ r =>
    have hz : Nat.stirlingFirst (r + 1) 0 = 0 := Nat.stirlingFirst_succ_zero r
    simp [hz]

/-- Step 3 identity: `W_m = L^m / m!`, by induction on `m` via derivatives. -/
theorem stirlingW_eq (m : ℕ) :
    stirlingW m = (m.factorial : ℚ)⁻¹ • (logPS ^ m) := by
  induction m with
  | zero =>
    rw [stirlingW_eq_subst, stirlingF_zero, subst_one_ratioPS]
    simp
  | succ m ih =>
    have hcc : PowerSeries.constantCoeff (stirlingW (m + 1)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, stirlingW_eq_subst,
        PowerSeries.coeff_subst' hasSubst_ratioPS]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      by_cases hd : d = 0
      · subst hd
        rw [coeff_stirlingF]
        have hz : Nat.stirlingFirst 0 (m + 1) = 0 := Nat.stirlingFirst_zero_succ m
        simp [hz]
      · have h0 : PowerSeries.coeff 0 (ratioPS ^ d) = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_ratioPS]
          exact zero_pow hd
        rw [h0, smul_zero]
    have hccR : PowerSeries.constantCoeff (((m + 1).factorial : ℚ)⁻¹ • (logPS ^ (m + 1))) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul]
      have hL : PowerSeries.coeff 0 (logPS ^ (m + 1)) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_logPS]
        exact zero_pow (by omega : m + 1 ≠ 0)
      rw [hL, smul_zero]
    refine PowerSeries.derivative.ext ?_ (hcc.trans hccR.symm)
    rw [stirlingW_eq_subst, PowerSeries.derivative_subst hasSubst_ratioPS, derivative_ratioPS_eq]
    have hF : (1 + PowerSeries.X) * PowerSeries.derivative (stirlingF (m + 1)) = stirlingF m := by
      have h := stirlingF_deriv_mul (m + 1) (by omega)
      rwa [Nat.add_sub_cancel] at h
    have hsubst : ((1 + PowerSeries.X) * PowerSeries.derivative (stirlingF (m + 1))).subst ratioPS =
        (1 + ratioPS) * (PowerSeries.derivative (stirlingF (m + 1))).subst ratioPS := by
      rw [PowerSeries.subst_mul hasSubst_ratioPS, PowerSeries.subst_add hasSubst_ratioPS,
        PowerSeries.subst_X hasSubst_ratioPS, subst_one_ratioPS]
    have hLHS : (PowerSeries.derivative (stirlingF (m + 1))).subst ratioPS *
        ((1 + ratioPS) * PowerSeries.derivative logPS) =
        ((1 + ratioPS) * (PowerSeries.derivative (stirlingF (m + 1))).subst ratioPS) *
          PowerSeries.derivative logPS := by ring
    rw [hLHS, ← hsubst, hF, ← stirlingW_eq_subst, ih]
    rw [derivative_smul_rat, PowerSeries.derivative_pow]
    simp only [Nat.add_sub_cancel]
    rw [mul_assoc, rat_smul_mul_natCast]
    have hscalar : (((m + 1).factorial : ℚ))⁻¹ * (((m + 1 : ℕ)) : ℚ) = ((m.factorial : ℚ))⁻¹ := by
      have hm1 : (((m + 1 : ℕ)) : ℚ) ≠ 0 := by positivity
      have hmf : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      field_simp
    rw [hscalar, smul_mul_assoc]


/-- Coefficient extraction: `C(n, r+1) = [v^(n-1)] (v^r / (1-v)^(r+2))`. -/
theorem choose_eq_coeff_invOneSubPow (n r : ℕ) (hr : r < n) :
    ((n.choose (r + 1) : ℕ) : Polynomial ℚ) =
      PowerSeries.coeff (n - 1) (PowerSeries.X ^ r *
        (PowerSeries.invOneSubPow (Polynomial ℚ) (r + 2)).val) := by
  have hh := PowerSeries.coeff_X_pow_mul' (PowerSeries.invOneSubPow (Polynomial ℚ) (r + 2)).val r (n - 1)
  rw [hh]
  rw [if_pos (by omega : r ≤ n - 1)]
  have hval : (PowerSeries.invOneSubPow (Polynomial ℚ) (r + 2)).val =
      PowerSeries.mk fun k => ((Nat.choose (r + 1 + k) (r + 1) : ℕ) : Polynomial ℚ) := by
    have h := PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := Polynomial ℚ) (d := r + 1)
    simpa using h
  rw [hval]
  simp only [PowerSeries.coeff_mk]
  have hidx : r + 1 + (n - 1 - r) = n := by omega
  rw [hidx]

/-- The extracted polynomial `Q_{n,m}(x)`: coefficient of `v^(n-1)` in `(1-v)^{-2} * S^m/m!`. -/
noncomputable def qPoly (n m : ℕ) : Polynomial ℚ :=
  PowerSeries.coeff (n - 1) (invOneSubPS ^ 2 *
    ((m.factorial : ℚ)⁻¹ • (stirlingPS ^ m)))

/-- Every coefficient of every `S`-power coefficient polynomial is nonnegative over Q. -/
theorem coeff_stirlingPS_nonneg (k t : ℕ) :
    0 ≤ (PowerSeries.coeff k stirlingPS).coeff t := by
  rw [coeff_stirlingPS]
  split_ifs with hk
  · simp
  · have hpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [Polynomial.coeff_mul_C]
    apply mul_nonneg
    · rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      apply Finset.sum_nonneg
      intro i _hi
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> simp
    · rw [one_div]
      have : (0:ℚ) ≤ (k:ℚ)⁻¹ := inv_nonneg.mpr hpos.le
      exact this

/-- Nonnegativity is preserved under products of power-series coefficient polynomials. -/
theorem coeff_pow_stirlingPS_nonneg (m k t : ℕ) :
    0 ≤ (PowerSeries.coeff k (stirlingPS ^ m)).coeff t := by
  induction m generalizing k t with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    split_ifs with hk
    · rw [Polynomial.coeff_one]
      split_ifs <;> norm_num
    · simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    apply Finset.sum_nonneg
    intro p _hp
    rw [Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro q _hq
    exact mul_nonneg (ih p.1 q.1) (coeff_stirlingPS_nonneg p.2 q.2)

/-- All coefficients of `Q_{n,m}` are nonnegative rationals. -/
theorem coeff_qPoly_nonneg (n m k : ℕ) :
    0 ≤ (qPoly n m).coeff k := by
  have hfact : (0:ℚ) ≤ ((m.factorial : ℚ))⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [qPoly, PowerSeries.coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_nonneg
  intro p _hp
  rw [Polynomial.coeff_mul, PowerSeries.coeff_smul]
  apply Finset.sum_nonneg
  intro q _hq
  apply mul_nonneg
  · have hsq : PowerSeries.coeff p.1 (invOneSubPS ^ 2) = ((p.1 + 1 : ℕ) : Polynomial ℚ) := by
      rw [sq, PowerSeries.coeff_mul]
      have hterm : ∀ x ∈ Finset.antidiagonal p.1,
          PowerSeries.coeff x.1 invOneSubPS * PowerSeries.coeff x.2 invOneSubPS = 1 := by
        intro x _hx; rw [coeff_invOneSubPS, coeff_invOneSubPS, mul_one]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hsq, Polynomial.coeff_natCast_ite]
    split_ifs <;> positivity
  · rw [Polynomial.coeff_smul, smul_eq_mul]
    exact mul_nonneg hfact (coeff_pow_stirlingPS_nonneg m p.2 q.2)
/-- `Y^r` has vanishing coefficients below order `r`: factor out `X^r`. -/
theorem coeff_ratioPS_pow_eq_zero_of_lt {r j : ℕ} (h : j < r) :
    PowerSeries.coeff j (ratioPS ^ r) = 0 := by
  have hfact : ratioPS ^ r = PowerSeries.C ((1 - Polynomial.X) ^ r) *
      (PowerSeries.X ^ r * invOneSubPS ^ r) := by
    have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) =
        PowerSeries.C (1 - Polynomial.X) := by
      ext k : 1; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
    rw [ratioPS, hC, map_pow, mul_pow, mul_pow]
    ring
  rw [hfact, PowerSeries.coeff_C_mul]
  have hh := PowerSeries.coeff_X_pow_mul' (invOneSubPS ^ r) r j
  rw [hh, if_neg (by omega : ¬ r ≤ j), mul_zero]


/-- Power of the `(1-v)^{-1}` unit value: `invOneSubPow k` value is `invOneSubPS^k`. -/
theorem invOneSubPow_val_pow (k : ℕ) :
    (PowerSeries.invOneSubPow (Polynomial ℚ) k).val = invOneSubPS ^ k := by
  induction k with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ k ih =>
    have hU : PowerSeries.invOneSubPow (Polynomial ℚ) (k + 1) =
        PowerSeries.invOneSubPow (Polynomial ℚ) k * PowerSeries.invOneSubPow (Polynomial ℚ) 1 := by
      have h := PowerSeries.invOneSubPow_add (S := Polynomial ℚ) (d := k) (e := 1)
      exact h
    rw [hU]
    simp only [Units.val_mul, ih]
    rw [pow_succ]
    rfl

/-- Coefficient of `Y^r (1-v)^{-2}` at `v^(n-1)`: the binomial coefficient times `(1-x)^r`. -/
theorem coeff_ratioPS_pow_mul_invOneSubSq (n r : ℕ) (hr : r < n) :
    PowerSeries.coeff (n - 1) (ratioPS ^ r * invOneSubPS ^ 2) =
      (1 - Polynomial.X) ^ r * ((n.choose (r + 1) : ℕ) : Polynomial ℚ) := by
  have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (1 - Polynomial.X) := by
    ext k : 1; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  have hfact : ratioPS ^ r * invOneSubPS ^ 2 =
      PowerSeries.C ((1 - Polynomial.X) ^ r) *
        (PowerSeries.X ^ r * (invOneSubPS ^ r * invOneSubPS ^ 2)) := by
    rw [ratioPS, hC, map_pow, mul_pow, mul_pow]
    ring
  rw [hfact, PowerSeries.coeff_C_mul]
  have hh := PowerSeries.coeff_X_pow_mul' (invOneSubPS ^ r * invOneSubPS ^ 2) r (n - 1)
  rw [hh, if_pos (by omega : r ≤ n - 1)]
  have hpow : invOneSubPS ^ r * invOneSubPS ^ 2 = invOneSubPS ^ (r + 2) := by
    rw [pow_add]
  rw [hpow, ← invOneSubPow_val_pow]
  have hchoose := choose_eq_coeff_invOneSubPow n r hr
  have hh2 := PowerSeries.coeff_X_pow_mul' (PowerSeries.invOneSubPow (Polynomial ℚ) (r + 2)).val r (n - 1)
  rw [hh2, if_pos (by omega : r ≤ n - 1)] at hchoose
  rw [← hchoose]


/-- Finite-sum form of `coeff j (W_m)`: only powers `r ≤ j` contribute. -/
theorem coeff_stirlingW_eq_sum (m j : ℕ) :
    PowerSeries.coeff j (stirlingW m) =
      ∑ r ∈ Finset.range (j + 1), Polynomial.C (((-1) ^ (r - m) : ℚ) *
        (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) * PowerSeries.coeff j (ratioPS ^ r) := by
  rw [stirlingW_eq_subst, PowerSeries.coeff_subst' hasSubst_ratioPS]
  rw [finsum_eq_sum_of_support_subset]
  · apply Finset.sum_congr rfl
    intro r _hr
    rw [coeff_stirlingF, smul_eq_mul, mul_comm]
  · intro r hr
    simp only [Function.mem_support, ne_eq] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    push_neg at hle
    have h0 : PowerSeries.coeff j (ratioPS ^ r) = 0 :=
      coeff_ratioPS_pow_eq_zero_of_lt hle
    rw [h0, smul_zero] at hr
    exact hr rfl

/-- Step 2 assembly: `[z^m]A` equals `(1-x)` times the `v^(n-1)` coefficient of `(1-v)^{-2} W_m`. -/
theorem coeff_A_eq (n m : ℕ) (hn : 1 ≤ n) :
    (1 - Polynomial.X) * PowerSeries.coeff (n - 1) (invOneSubPS ^ 2 * stirlingW m) =
      ∑ r ∈ Finset.range n, Polynomial.C (((-1) ^ (r - m) : ℚ) *
        (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
        ((n.choose (r + 1) : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) ^ (r + 1) := by
  have hexp : PowerSeries.coeff (n - 1) (invOneSubPS ^ 2 * stirlingW m) =
      ∑ j ∈ Finset.range n, PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
        PowerSeries.coeff j (stirlingW m) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (invOneSubPS ^ 2) * PowerSeries.coeff j (stirlingW m)) (n - 1)]
    have hpad : Finset.range (n - 1 + 1) = Finset.range n := by congr 1; omega
    rw [hpad, ← Finset.sum_range_reflect (fun j => PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
      PowerSeries.coeff j (stirlingW m)) n]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub]
  have hterm : ∀ j ∈ Finset.range n,
      (1 - Polynomial.X) * (PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
        PowerSeries.coeff j (stirlingW m)) =
      ∑ r ∈ Finset.range n, Polynomial.C (((-1) ^ (r - m) : ℚ) *
        (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
        ((1 - Polynomial.X) * (PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
          PowerSeries.coeff j (ratioPS ^ r))) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have h1 : (∑ r ∈ Finset.range (j + 1), Polynomial.C (((-1) ^ (r - m) : ℚ) *
        (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
        ((1 - Polynomial.X) * (PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
          PowerSeries.coeff j (ratioPS ^ r)))) =
        ∑ r ∈ Finset.range n, Polynomial.C (((-1) ^ (r - m) : ℚ) *
          (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
          ((1 - Polynomial.X) * (PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
            PowerSeries.coeff j (ratioPS ^ r))) := by
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro r _hr hnot
        simp only [Finset.mem_range] at hnot
        rw [coeff_ratioPS_pow_eq_zero_of_lt (show j < r by omega)]
        simp
    rw [coeff_stirlingW_eq_sum]
    simp only [Finset.mul_sum]
    rw [← h1]
    apply Finset.sum_congr rfl
    intro r _hr
    ring
  rw [hexp, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  have hinner : (∑ j ∈ Finset.range n,
      Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) /
        (r.factorial : ℚ)) *
        ((1 - Polynomial.X) * (PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
          PowerSeries.coeff j (ratioPS ^ r)))) =
      Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) /
        (r.factorial : ℚ)) * ((1 - Polynomial.X) *
        PowerSeries.coeff (n - 1) (invOneSubPS ^ 2 * ratioPS ^ r)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (invOneSubPS ^ 2) * PowerSeries.coeff j (ratioPS ^ r)) (n - 1)]
    have hpad : Finset.range (n - 1 + 1) = Finset.range n := by congr 1; omega
    rw [hpad, ← Finset.sum_range_reflect (fun j => PowerSeries.coeff (n - 1 - j) (invOneSubPS ^ 2) *
      PowerSeries.coeff j (ratioPS ^ r)) n]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hsub : n - 1 - (n - 1 - j) = j := by omega
    rw [hsub]
  rw [hinner, mul_comm (invOneSubPS ^ 2) (ratioPS ^ r),
    coeff_ratioPS_pow_mul_invOneSubSq n r hr, pow_succ]
  ring


/-- Combining Steps 2 and 3: `[z^m]A = (1-x)^(m+1) Q_{n,m}(x)`. -/
theorem coeff_A_eq_qPoly (n m : ℕ) (hn : 1 ≤ n) :
    (1 - Polynomial.X) * PowerSeries.coeff (n - 1) (invOneSubPS ^ 2 * stirlingW m) =
      (1 - Polynomial.X) ^ (m + 1) * qPoly n m := by
  have hC : (1 - PowerSeries.C Polynomial.X : PowerSeries (Polynomial ℚ)) =
      PowerSeries.C (1 - Polynomial.X) := by
    ext k : 1; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  have hLm : logPS ^ m = PowerSeries.C ((1 - Polynomial.X) ^ m) * stirlingPS ^ m := by
    rw [logPS, hC, mul_pow, map_pow]
  have e1 : invOneSubPS ^ 2 * (((m.factorial : ℚ))⁻¹ •
        (PowerSeries.C ((1 - Polynomial.X) ^ m) * stirlingPS ^ m)) =
      PowerSeries.C ((1 - Polynomial.X) ^ m) *
        (invOneSubPS ^ 2 * (((m.factorial : ℚ))⁻¹ • stirlingPS ^ m)) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [stirlingW_eq, hLm, e1, qPoly, PowerSeries.coeff_C_mul]
  rw [pow_succ]
  ring


/-- Eulerian numbers by the standard recurrence, zero-indexed. -/
noncomputable def eulerianNum : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => 1
  | m + 1, s + 1 => (s + 2) * eulerianNum m (s + 1) + (m - s) * eulerianNum m s

/-- The Eulerian polynomial `A_m(x) = ∑_s A(m,s) x^(s+1)` over Q. -/
noncomputable def eulerPoly (m : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range (m + 1), Polynomial.C ((eulerianNum m s : ℕ) : ℚ) * Polynomial.X ^ (s + 1)

theorem coeff_eulerPoly_nonneg (m t : ℕ) :
    0 ≤ (eulerPoly m).coeff t := by
  rw [eulerPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_nonneg
  intro s _hs
  rw [mul_comm, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  split_ifs <;> positivity


/-- Truncated forward-difference sum `∑_{j≤t} (-1)^j C(m+1,j) (t-j)^m` over Q. -/
noncomputable def diffSum (m t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (m + 2), (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
    (((t - j : ℕ) : ℚ) ^ m) else 0)

/-- The difference sum at exponent zero: only the j = 0 summand can survive. -/
theorem diffSum_zero (t : ℕ) :
    diffSum 0 t = (if t = 0 then 1 else 0) := by
  rw [diffSum]
  have h2 : (0 : ℕ) + 2 = 2 := rfl
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  rcases t with _ | t
  · simp
  · simp

/-- Pascal splitting step for the difference recurrence. -/
theorem diffSum_succ_split (m t : ℕ) :
    diffSum (m + 1) t = ∑ j ∈ Finset.range (m + 3), (if j ≤ t then ((-1 : ℚ) ^ j) *
      (((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1)) +
       (if 0 < j then (((m + 1).choose (j - 1) : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) else 0) := by
  rw [diffSum]
  have hnorm : m + 1 + 2 = m + 3 := rfl
  rw [hnorm]
  apply Finset.sum_congr rfl
  intro j _hj
  have hpascal : (((m + 2).choose j : ℕ) : ℚ) = ((m + 1).choose j : ℚ) +
      (if 0 < j then ((m + 1).choose (j - 1) : ℚ) else 0) := by
    cases j with
    | zero => simp
    | succ j =>
      have h := Nat.choose_succ_succ' (m + 1) j
      simp only [Nat.add_sub_cancel]
      rw [show m + 1 + 1 = m + 2 from rfl] at h ⊢
      have h2 : ((m + 2).choose (j + 1) : ℚ) = ((m + 1).choose j : ℚ) + ((m + 1).choose (j + 1) : ℚ) := by exact_mod_cast h
      rw [if_pos (by omega : 0 < j + 1)]
      linear_combination h2
  by_cases hj : j ≤ t
  · by_cases hj0 : 0 < j
    · rw [hpascal]
      simp only [if_pos hj, if_pos hj0]
      ring
    · have hj00 : j = 0 := by omega
      subst hj00
      simp [Nat.choose_zero_right]
  · rw [if_neg hj, if_neg hj]

/-- Reindexing step: the `j-1` part of the Pascal split, shifted by one. -/
theorem diffSum_succ_shift (m t : ℕ) :
    diffSum (m + 1) t =
      (∑ j ∈ Finset.range (m + 3), (if j ≤ t then ((-1 : ℚ) ^ j) *
        (((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) +
      (∑ i ∈ Finset.range (m + 3), (if i < t then ((-1 : ℚ) ^ (i + 1)) *
        (((m + 1).choose i : ℚ) * ((((t - 1 - i : ℕ)) : ℚ) ^ (m + 1))) else 0)) := by
  have hdist : ∀ j ∈ Finset.range (m + 3),
      (if j ≤ t then ((-1 : ℚ) ^ j) *
        (((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1)) +
         (if 0 < j then (((m + 1).choose (j - 1) : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) else 0) =
      (if j ≤ t then ((-1 : ℚ) ^ j) *
        (((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0) +
      (if j ≤ t then ((-1 : ℚ) ^ j) *
        ((if 0 < j then (((m + 1).choose (j - 1) : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) else 0) := by
    intro j _hj
    by_cases hj : j ≤ t <;> simp [hj, mul_add]
  have hshift : (∑ j ∈ Finset.range (m + 3),
      (if j ≤ t then ((-1 : ℚ) ^ j) *
        ((if 0 < j then (((m + 1).choose (j - 1) : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) else 0)) =
      ∑ i ∈ Finset.range (m + 3), (if i < t then ((-1 : ℚ) ^ (i + 1)) *
        (((m + 1).choose i : ℚ) * ((((t - 1 - i : ℕ)) : ℚ) ^ (m + 1))) else 0) := by
    have hrange : m + 3 = (m + 2) + 1 := rfl
    have hterm1 : ∀ i : ℕ, (if i + 1 ≤ t then ((-1 : ℚ) ^ (i + 1)) *
        ((if 0 < i + 1 then (((m + 1).choose (i + 1 - 1) : ℚ) *
          ((((t - (i + 1) : ℕ)) : ℚ) ^ (m + 1))) else 0)) else 0) =
        (if i < t then ((-1 : ℚ) ^ (i + 1)) *
          (((m + 1).choose i : ℚ) * ((((t - 1 - i : ℕ)) : ℚ) ^ (m + 1))) else 0) := by
      intro i
      by_cases hi : i < t
      · rw [if_pos (by omega : i + 1 ≤ t), if_pos hi, if_pos (by omega : 0 < i + 1)]
        have hsub : t - (i + 1) = t - 1 - i := by omega
        rw [hsub, Nat.add_sub_cancel]
      · rw [if_neg (by omega : ¬ i + 1 ≤ t), if_neg hi]
    rw [hrange, Finset.sum_range_succ']
    have h0 : (if (0 : ℕ) ≤ t then ((-1 : ℚ) ^ 0) *
        ((if 0 < 0 then (((m + 1).choose (0 - 1) : ℚ) * (((t - 0 : ℕ) : ℚ) ^ (m + 1))) else 0)) else 0) = 0 := by simp
    rw [h0, add_zero, Finset.sum_congr rfl (fun i _ => hterm1 i)]
    conv_rhs => rw [Finset.sum_range_succ]
    have hc0 : (m + 1).choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    split_ifs <;> simp [hc0]
  rw [diffSum_succ_split, Finset.sum_congr rfl hdist, Finset.sum_add_distrib, hshift]

/-- The two first Eulerian rows, used as induction base cases. -/
theorem eulerianNum_zero_row (s : ℕ) : eulerianNum 0 s = if s = 0 then 1 else 0 := by
  rcases s with _ | s
  · simp [eulerianNum]
  · simp [eulerianNum]

/-- The second Eulerian row. -/
theorem eulerianNum_one_row (s : ℕ) : eulerianNum 1 s = if s = 0 then 1 else 0 := by
  rcases s with _ | s
  · rw [eulerianNum]
    simp
  · rw [eulerianNum, eulerianNum_zero_row, eulerianNum_zero_row]
    simp

theorem diffSum_one_eq (t : ℕ) :
    diffSum 1 t = (if t = 1 then 1 else 0) := by
  rw [diffSum]
  have hnorm : (1 : ℕ) + 2 = 3 := rfl
  rw [hnorm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rcases t with _ | t
  · simp
  · rcases t with _ | t
    · norm_num
    · have hsub1 : (t + 1 + 1 : ℕ) - 1 = t + 1 := by omega
      have hsub2 : (t + 1 + 1 : ℕ) - 2 = t := by omega
      simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_one]
      rw [hsub1, hsub2]
      norm_num
      ring

/-- The difference sum satisfies the Eulerian recurrence for t at least one,
    with the signed rational coefficient (m+2-t) (valid also through truncation). -/
theorem diffSum_succ_recurrence (m t : ℕ) (ht : 1 ≤ t) :
    diffSum (m + 1) t =
      (t : ℚ) * diffSum m t + (((m : ℚ) + 2 - (t : ℚ))) * diffSum m (t - 1) := by
  rcases m with _ | m
  · rw [diffSum_zero, diffSum_zero, diffSum_one_eq]
    rcases t with _ | t
    · omega
    · rcases t with _ | t
      · norm_num
      · simp
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [diffSum_succ_shift, diffSum, diffSum]
    have hN34 : m + 1 + 3 = m + 4 := rfl
    have hN23 : m + 1 + 2 = m + 3 := rfl
    rw [hN34, hN23]
    have hpad : ∀ f : ℕ → ℚ, f (m + 3) = 0 →
        (∑ j ∈ Finset.range (m + 4), f j) = ∑ j ∈ Finset.range (m + 3), f j := by
      intro f hf
      have h4 : m + 4 = (m + 3) + 1 := rfl
      rw [h4, Finset.sum_range_succ, hf, add_zero]
    have hc0 : (m + 1 + 1).choose (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hD1 : (∑ j ∈ Finset.range (m + 3),
        (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        ∑ j ∈ Finset.range (m + 4),
        (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
      rw [hpad _ (by simp [hc0])]
    have hD0 : (∑ j ∈ Finset.range (m + 3),
        (if j ≤ t + 1 - 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        ∑ j ∈ Finset.range (m + 4),
        (if j ≤ t + 1 - 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
      rw [hpad _ (by simp [hc0])]
    rw [hD1, hD0]
    have hS1 : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * (((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - j : ℕ) : ℚ) ^ (m + 1 + 1))) else 0)) =
        ((t + 1 : ℕ) : ℚ) * (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
            (((t + 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) -
        ∑ j ∈ Finset.range (m + 4),
          (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * (j : ℚ) * (((t + 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases hj : j ≤ t + 1
      · rw [if_pos hj, if_pos hj, if_pos hj]
        have hcast : (((t + 1 - j : ℕ) : ℚ)) = ((t + 1 : ℕ) : ℚ) - (j : ℚ) := by
          rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
        rw [hcast, pow_succ]
        ring
      · rw [if_neg hj, if_neg hj, if_neg hj]
        simp
    have hS2 : (∑ j ∈ Finset.range (m + 4),
        (if j < t + 1 then ((-1 : ℚ) ^ (j + 1)) * (((m + 1 + 1).choose j : ℚ) *
          ((((t + 1 - 1 - j : ℕ)) : ℚ) ^ (m + 1 + 1))) else 0)) =
        -(((t : ℕ) : ℚ) * (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
            ((((t + 1 - 1 - j : ℕ)) : ℚ) ^ (m + 1)) else 0)) -
        ∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * ((j : ℚ) *
            ((((t + 1 - 1 - j : ℕ)) : ℚ) ^ (m + 1))) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases hj : j ≤ t
      · rw [if_pos (by omega : j < t + 1), if_pos hj, if_pos hj]
        have hcast : ((((t + 1 - 1 - j : ℕ)) : ℚ)) = ((t : ℕ) : ℚ) - (j : ℚ) := by
          have hsub : t + 1 - 1 - j = t - j := by omega
          rw [hsub, Nat.cast_sub hj]
        rw [hcast, pow_succ]
        ring
      · have hjeq : j = t + 1 ∨ t + 1 < j := by omega
        rcases hjeq with hjeq | hjeq
        · subst hjeq
          simp
        · rw [if_neg (by omega : ¬ j < t + 1), if_neg hj, if_neg hj]
          simp
    have hJ : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t + 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * (j : ℚ) * (((t + 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        -(((m + 1 + 1 : ℕ) : ℚ)) * (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1)) else 0)) := by
      have hnorm : m + 4 = (m + 3) + 1 := rfl
      rw [hnorm, Finset.sum_range_succ']
      have h0term : (if 0 ≤ t + 1 then ((-1 : ℚ) ^ 0) * ((m + 1 + 1).choose 0 : ℚ) * ((0 : ℕ) : ℚ) *
          (((t + 1 - 0 : ℕ) : ℚ) ^ (m + 1)) else 0) = 0 := by simp
      rw [h0term, add_zero]
      have hnorm3 : m + 4 = (m + 3) + 1 := rfl
      conv_rhs => rw [hnorm3, Finset.sum_range_succ]
      have hend : (if m + 3 ≤ t then ((-1 : ℚ) ^ (m + 3)) * ((m + 1).choose (m + 3) : ℚ) * (((t - (m + 3) : ℕ) : ℚ) ^ (m + 1)) else 0) = 0 := by
        have hc1 : (m + 1).choose (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc1]
      rw [hend, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases hj : j ≤ t
      · rw [if_pos (by omega : j + 1 ≤ t + 1), if_pos hj]
        have hchoose : ((j + 1 : ℚ)) * (((m + 1 + 1).choose (j + 1) : ℕ) : ℚ) =
            (((m + 1 + 1 : ℕ) : ℚ)) * (((m + 1).choose j : ℕ) : ℚ) := by
          have hnat := Nat.add_one_mul_choose_eq (m + 1) j
          have hcast : (((m + 1 + 1) * (m + 1).choose j : ℕ) : ℚ) =
              (((m + 1 + 1).choose (j + 1) * (j + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_mul] at hcast
          rw [mul_comm (((m + 1 + 1).choose (j + 1) : ℕ) : ℚ) ((j + 1 : ℕ) : ℚ)] at hcast
          have hsucc : ((j + 1 : ℕ) : ℚ) = (j + 1 : ℚ) := by simp
          rw [hsucc] at hcast
          exact hcast.symm
        have hsub : t + 1 - (j + 1) = t - j := by omega
        have hcastj : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by simp
        rw [hcastj, hsub, pow_succ]
        linear_combination -(((t - j : ℕ) : ℚ) ^ (m + 1)) * ((-1 : ℚ) ^ j) * hchoose
      · rw [if_neg (by omega : ¬ j + 1 ≤ t + 1), if_neg hj]
        simp
    have hJp : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * (j : ℚ) *
          (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        -(((m + 1 + 1 : ℕ) : ℚ)) * (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t - 1 then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
            (((t - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) := by
      have hnorm : m + 4 = (m + 3) + 1 := rfl
      rw [hnorm, Finset.sum_range_succ']
      have h0term : (if 0 ≤ t then ((-1 : ℚ) ^ 0) * ((m + 1 + 1).choose 0 : ℚ) * ((0 : ℕ) : ℚ) *
          (((t + 1 - 1 - 0 : ℕ) : ℚ) ^ (m + 1)) else 0) = 0 := by simp
      rw [h0term, add_zero]
      have hnorm3 : m + 4 = (m + 3) + 1 := rfl
      conv_rhs => rw [hnorm3, Finset.sum_range_succ]
      have hend : (if m + 3 ≤ t - 1 then ((-1 : ℚ) ^ (m + 3)) * ((m + 1).choose (m + 3) : ℚ) * (((t - 1 - (m + 3) : ℕ) : ℚ) ^ (m + 1)) else 0) = 0 := by
        have hc1 : (m + 1).choose (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc1]
      rw [hend, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases hj : j ≤ t - 1
      · by_cases ht0 : t = 0
        · subst ht0
          have hj0 : j = 0 := Nat.le_zero.mp hj
          subst hj0
          rw [if_pos (by omega : (0 : ℕ) ≤ 0 - 1)]
          simp
        · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
          have hj1 : j + 1 ≤ t := by
            have h2 : t - 1 + 1 = t := Nat.sub_add_cancel ht1
            rw [← h2]
            exact Nat.succ_le_succ hj
          rw [if_pos hj1, if_pos hj]
          have hchoose : ((j + 1 : ℚ)) * (((m + 1 + 1).choose (j + 1) : ℕ) : ℚ) =
              (((m + 1 + 1 : ℕ) : ℚ)) * (((m + 1).choose j : ℕ) : ℚ) := by
            have hnat := Nat.add_one_mul_choose_eq (m + 1) j
            have hcast : (((m + 1 + 1) * (m + 1).choose j : ℕ) : ℚ) =
                (((m + 1 + 1).choose (j + 1) * (j + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_mul] at hcast
            rw [mul_comm (((m + 1 + 1).choose (j + 1) : ℕ) : ℚ) ((j + 1 : ℕ) : ℚ)] at hcast
            have hsucc : ((j + 1 : ℕ) : ℚ) = (j + 1 : ℚ) := by simp
            rw [hsucc] at hcast
            exact hcast.symm
          have hsub : t + 1 - 1 - (j + 1) = t - 1 - j := by omega
          have hcastj : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by simp
          rw [hcastj, hsub, pow_succ]
          linear_combination -(((t - 1 - j : ℕ) : ℚ) ^ (m + 1)) * ((-1 : ℚ) ^ j) * hchoose
      · have hng : ¬ j + 1 ≤ t := by
          intro hle
          apply hj
          omega
        rw [if_neg hng, if_neg hj]
        simp
    have hE : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
          (((t - j : ℕ) : ℚ) ^ (m + 1)) else 0)) -
        (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t - 1 then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
            (((t - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        ∑ j ∈ Finset.range (m + 4),
          (if j ≤ t + 1 - 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
            (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
      have hEq0 : (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t + 1 - 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
            (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
          ∑ j ∈ Finset.range (m + 4),
            (if j ≤ t then ((-1 : ℚ) ^ j) *
              (((m + 1 + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0) := by
        apply Finset.sum_congr rfl
        intro j _hj
        have h2 : t + 1 - 1 - j = t - j := by omega
        rw [h2]
        by_cases hj2 : j ≤ t
        · have hj3 : j ≤ t + 1 - 1 := by omega
          rw [if_pos hj3, if_pos hj2]
          ring
        · have hj3 : ¬ j ≤ t + 1 - 1 := by omega
          rw [if_neg hj3, if_neg hj2]
      have hEq1 : (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) *
            (((m + 1 + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) =
          (∑ j ∈ Finset.range (m + 4),
            (if j ≤ t then ((-1 : ℚ) ^ j) *
              (((m + 1).choose j : ℚ) * (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) +
          (∑ j ∈ Finset.range (m + 4),
            (if j ≤ t then ((-1 : ℚ) ^ j) *
              (((if 0 < j then ((m + 1).choose (j - 1) : ℚ) else 0)) *
                (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _hj
        have hpascal : ((m + 1 + 1).choose j : ℚ) =
            ((m + 1).choose j : ℚ) +
              (if 0 < j then ((m + 1).choose (j - 1) : ℚ) else 0) := by
          cases j with
          | zero => simp
          | succ j =>
            have h := Nat.choose_succ_succ' (m + 1) j
            simp only [Nat.add_sub_cancel]
            rw [show m + 1 + 1 = m + 2 from rfl] at h ⊢
            have h2 : ((m + 1 + 1).choose (j + 1) : ℚ) =
                (((m + 1).choose j : ℚ) + ((m + 1).choose (j + 1) : ℚ)) := by exact_mod_cast h
            rw [if_pos (by omega : 0 < j + 1)]
            linear_combination h2
        rw [hpascal]
        by_cases hj : j ≤ t
        · simp only [if_pos hj]
          cases j with
          | zero => norm_num
          | succ j =>
            rw [if_pos (by omega : 0 < j + 1)]
            simp only [Nat.add_sub_cancel]
            ring
        · simp [if_neg hj]
      have hEq2 : (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) *
            (((if 0 < j then ((m + 1).choose (j - 1) : ℚ) else 0)) *
              (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) =
          -∑ j ∈ Finset.range (m + 4),
            (if j ≤ t - 1 then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
              (((t - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
        have hnorm : m + 4 = (m + 3) + 1 := rfl
        have hterm1 : ∀ i : ℕ,
            (if i + 1 ≤ t then ((-1 : ℚ) ^ (i + 1)) *
              (((if 0 < i + 1 then ((m + 1).choose (i + 1 - 1) : ℚ) else 0)) *
                (((t - (i + 1) : ℕ) : ℚ) ^ (m + 1))) else 0) =
            -(if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
              (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0) := by
          intro i
          by_cases hi : i ≤ t - 1
          · by_cases ht0 : t = 0
            · subst ht0
              have hi0 : i = 0 := by omega
              subst hi0
              simp
            · have ht1x : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
              have hi1 : i + 1 ≤ t := by
                have h2 : t - 1 + 1 = t := Nat.sub_add_cancel ht1x
                rw [← h2]
                exact Nat.succ_le_succ hi
              rw [if_pos hi1, if_pos (by omega : 0 < i + 1), if_pos hi]
              have hc12 : i + 1 - 1 = i := by omega
              rw [hc12]
              have hbase : t - (i + 1) = t - 1 - i := by omega
              rw [hbase]
              have hsgn : (-1 : ℚ) ^ (i + 1) = -((-1 : ℚ) ^ i) := by
                rw [pow_succ]; ring
              rw [hsgn]
              ring
          · have hi1 : ¬ i + 1 ≤ t := by
              intro hle
              apply hi
              have ht1 : 1 ≤ t := by
                by_cases ht0 : t = 0
                · subst ht0; simp at hle
                · exact Nat.one_le_iff_ne_zero.mpr ht0
              have h2 : t - 1 + 1 = t := Nat.sub_add_cancel ht1
              have hi2 : i ≤ t - 1 := by
                have hle2 : i + 1 ≤ t - 1 + 1 := by
                  have h2a : t - 1 + 1 = t := h2
                  rw [h2a]; exact hle
                exact Nat.le_of_succ_le_succ hle2
              exact hi2
            rw [if_neg hi1, if_neg hi]
            simp
        have h0term : (if 0 ≤ t then ((-1 : ℚ) ^ 0) *
            (((if 0 < 0 then ((m + 1).choose (0 - 1) : ℚ) else 0)) *
              (((t - 0 : ℕ) : ℚ) ^ (m + 1))) else 0) = 0 := by simp
        have hlast : (if m + 3 ≤ t then ((-1 : ℚ) ^ (m + 3)) *
            (((if 0 < m + 3 then ((m + 1).choose (m + 3 - 1) : ℚ) else 0)) *
              (((t - (m + 3) : ℕ) : ℚ) ^ (m + 1))) else 0) = 0 := by
          have hc0 : (m + 1).choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hidx : m + 3 - 1 = m + 2 := by omega
          rw [hidx, if_pos (by omega : 0 < m + 3)]
          simp [hc0]
        have hsumidx : (∑ j ∈ Finset.range (m + 4),
            (if j ≤ t then ((-1 : ℚ) ^ j) *
              (((if 0 < j then ((m + 1).choose (j - 1) : ℚ) else 0)) *
                (((t - j : ℕ) : ℚ) ^ (m + 1))) else 0)) =
            ∑ i ∈ Finset.range (m + 3),
              -(if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
                (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0) + 0 := by
          rw [hnorm, Finset.sum_range_succ']
          rw [h0term, add_zero]
          rw [Finset.sum_congr rfl (fun i _ => hterm1 i)]
          have hsumidx2 : (∑ i ∈ Finset.range (m + 3),
              -(if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
                (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0)) =
              ∑ i ∈ Finset.range (m + 3),
                -(if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
                  (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0) := rfl
          simpa using hsumidx2
        rw [hsumidx]
        have hend : (if m + 3 ≤ t - 1 then ((-1 : ℚ) ^ (m + 3)) * ((m + 1).choose (m + 3) : ℚ) *
            (((t - 1 - (m + 3) : ℕ) : ℚ) ^ (m + 1)) else 0) = 0 := by
          have hc1 : (m + 1).choose (m + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc1]
        have hpad2 : (∑ i ∈ Finset.range (m + 3),
            -(if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
              (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0)) =
            -(∑ i ∈ Finset.range (m + 4),
              (if i ≤ t - 1 then ((-1 : ℚ) ^ i) * ((m + 1).choose i : ℚ) *
                (((t - 1 - i : ℕ) : ℚ) ^ (m + 1)) else 0)) +
              (if m + 3 ≤ t - 1 then ((-1 : ℚ) ^ (m + 3)) * ((m + 1).choose (m + 3) : ℚ) *
                (((t - 1 - (m + 3) : ℕ) : ℚ) ^ (m + 1)) else 0) := by
          have hnorm3 : m + 4 = (m + 3) + 1 := rfl
          conv_rhs => rw [hnorm3, Finset.sum_range_succ]
          rw [Finset.sum_neg_distrib]
          ring
        rw [hpad2, hend, add_zero, add_zero]
      rw [hEq0, hEq1, hEq2]
      ring
    have hD0eq : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t + 1 - 1 then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
          (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) =
        ∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) *
            (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
      apply Finset.sum_congr rfl
      intro j _hj
      have h2 : t + 1 - 1 - j = t - j := by omega
      have hbase2 : t + 1 - 1 - j = t + 1 - 1 - j := rfl
      by_cases hj2 : j ≤ t + 1 - 1
      · have hj3 : j ≤ t := by omega
        rw [if_pos hj2, if_pos hj3]
      · have hj3 : ¬ j ≤ t := by omega
        rw [if_neg hj2, if_neg hj3]
    have hJp2 : (∑ j ∈ Finset.range (m + 4),
        (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * ((j : ℚ) *
          (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1))) else 0)) =
        -(((m + 1 + 1 : ℕ) : ℚ)) * (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t - 1 then ((-1 : ℚ) ^ j) * ((m + 1).choose j : ℚ) *
            (((t - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0)) := by
      have hEqf : (∑ j ∈ Finset.range (m + 4),
          (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * ((j : ℚ) *
            (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1))) else 0)) =
          ∑ j ∈ Finset.range (m + 4),
            (if j ≤ t then ((-1 : ℚ) ^ j) * ((m + 1 + 1).choose j : ℚ) * (j : ℚ) *
              (((t + 1 - 1 - j : ℕ) : ℚ) ^ (m + 1)) else 0) := by
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases hj2 : j ≤ t <;> simp [hj2, mul_assoc]
      rw [hEqf, hJp]
    rw [hS1, hS2, hJ, hJp2]
    have hcastt : ((t + 1 : ℕ) : ℚ) = (t : ℚ) + 1 := by simp
    rw [hcastt]
    have hcm1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by simp
    have hcm2 : ((m + 1 + 1 : ℕ) : ℚ) = (m : ℚ) + 2 := by push_cast; ring
    rw [hcm1, hcm2]
    linear_combination ((m : ℚ) + 2) * hE + (t : ℚ) * hD0eq



/-- First column of the Eulerian triangle is all ones. -/
theorem eulerianNum_zero_col (m : ℕ) : eulerianNum m 0 = 1 := by
  cases m <;> rfl

/-- Eulerian numbers vanish beyond the diagonal (positive row). -/
theorem eulerian_card (m t : ℕ) (hm : 1 ≤ m) (hmt : m ≤ t) :
    eulerianNum m t = 0 := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [eulerianNum_one_row]
      simp [show t ≠ 0 by omega]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨s, rfl⟩ : ∃ s', t = s' + 1 := ⟨t - 1, by omega⟩
      rw [eulerianNum]
      have h1 : eulerianNum m (s + 1) = 0 := ih (s + 1) hm1 (by omega)
      have h2 : eulerianNum m s = 0 := ih s hm1 (by omega)
      rw [h1, h2]
      simp

/-- Eulerian recurrence in signed rational form, valid for t at least two. -/
theorem eulerianNum_succ_cast (m t : ℕ) (ht : 2 ≤ t) :
    ((eulerianNum (m + 1) (t - 1) : ℕ) : ℚ) =
      (t : ℚ) * ((eulerianNum m (t - 1) : ℕ) : ℚ) +
        (((m : ℚ) + 2 - (t : ℚ))) * ((eulerianNum m (t - 1 - 1) : ℕ) : ℚ) := by
  obtain ⟨s, rfl⟩ : ∃ s', t = s' + 2 := ⟨t - 2, by omega⟩
  have e1 : s + 2 - 1 = s + 1 := rfl
  have e2 : s + 1 - 1 = s := rfl
  rw [e1, e2]
  have hstep : eulerianNum (m + 1) (s + 1) =
      (s + 2) * eulerianNum m (s + 1) + (m - s) * eulerianNum m s := by
    rw [eulerianNum]
  have hcast : ((eulerianNum (m + 1) (s + 1) : ℕ) : ℚ) =
      ((s + 2 : ℕ) : ℚ) * ((eulerianNum m (s + 1) : ℕ) : ℚ) +
        (((m - s : ℕ)) : ℚ) * ((eulerianNum m s : ℕ) : ℚ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℚ)) hstep
  by_cases hsm : s ≤ m
  · have hsub : ((m - s : ℕ) : ℚ) = (m : ℚ) - (s : ℚ) := Nat.cast_sub hsm
    rw [hsub] at hcast
    push_cast at hcast ⊢
    linear_combination hcast
  · have he0 : eulerianNum m s = 0 := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [eulerianNum_zero_row]
        simp [show s ≠ 0 by omega]
      · exact eulerian_card m s (Nat.pos_of_ne_zero hm0) (by omega)
    rw [he0] at hcast ⊢
    simp at hcast ⊢
    push_cast at hcast ⊢
    linear_combination hcast

/-- Difference sum at zero argument for positive exponent vanishes. -/
theorem diffSum_zero_right (m : ℕ) (hm : 1 ≤ m) : diffSum m 0 = 0 := by
  have hm0 : (0 : ℚ) ^ m = 0 := by
    rcases m with _ | m
    · omega
    · simp
  rw [diffSum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos (Nat.zero_le 0)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.cast_zero, hm0, mul_zero, mul_one]
  · rw [if_neg (by omega : ¬ j ≤ 0)]

/-- Coefficient of the shifted Eulerian polynomial. -/
theorem eulerPoly_coeff_eq (m t : ℕ) :
    (eulerPoly m).coeff t =
      (if t = 0 then 0 else ((eulerianNum m (t - 1) : ℕ) : ℚ)) := by
  rw [eulerPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  cases t with
  | zero => simp
  | succ t =>
    rw [Finset.sum_eq_single t]
    · simp
    · intro s hs hst
      rw [mul_comm, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
      rw [if_neg (by omega : ¬ t + 1 = s + 1)]
      simp
    · intro htmem
      rw [Finset.mem_range] at htmem
      by_cases htm : t < m + 1
      · exfalso; exact htmem htm
      · have he0 : eulerianNum m t = 0 := by
          by_cases hm0 : m = 0
          · subst hm0
            rw [eulerianNum_zero_row]
            simp [show t ≠ 0 by omega]
          · exact eulerian_card m t (Nat.pos_of_ne_zero hm0) (by omega)
        simp [he0]

/-- The difference sum equals the Eulerian coefficient. -/
theorem diffSum_eq_eulerPoly_coeff (m t : ℕ) (hm : 1 ≤ m) :
    diffSum m t = (eulerPoly m).coeff t := by
  rw [eulerPoly_coeff_eq]
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    by_cases ht0 : t = 0
    · subst ht0
      rw [if_pos rfl]
      exact diffSum_zero_right (m + 1) (by omega)
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      rw [if_neg ht0]
      by_cases hm0 : m = 0
      · subst hm0
        rw [diffSum_one_eq, eulerianNum_one_row]
        rcases t with _ | t
        · omega
        · rcases t with _ | t
          · simp
          · simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        by_cases ht1eq : t = 1
        · subst ht1eq
          rw [diffSum_succ_recurrence m 1 ht1]
          have h1 : diffSum m 1 = 1 := by
            have hh := ih 1 hm1
            rw [if_neg (by norm_num : (1 : ℕ) ≠ 0)] at hh
            rw [hh, eulerianNum_zero_col]
            simp
          rw [h1, diffSum_zero_right m hm1, eulerianNum_zero_col]
          simp
        · have ht2 : 2 ≤ t := by omega
          rw [diffSum_succ_recurrence m t ht1, eulerianNum_succ_cast m t ht2]
          have h1 : diffSum m t = ((eulerianNum m (t - 1) : ℕ) : ℚ) := by
            have hh := ih t hm1
            rw [if_neg ht0] at hh
            exact hh
          have h2 : diffSum m (t - 1) = ((eulerianNum m (t - 1 - 1) : ℕ) : ℚ) := by
            have hh := ih (t - 1) hm1
            rw [if_neg (by omega : t - 1 ≠ 0)] at hh
            exact hh
          rw [h1, h2]

/-- The unshifted Eulerian polynomial with coefficient `A(m,s)` at `X^s`. -/
noncomputable def eulerPolyUnshifted (m : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range (m + 1), Polynomial.C ((eulerianNum m s : ℕ) : ℚ) * Polynomial.X ^ s

/-- Nonnegativity of the unshifted Eulerian coefficients. -/
theorem coeff_eulerPolyUnshifted_nonneg (m t : ℕ) :
    0 ≤ (eulerPolyUnshifted m).coeff t := by
  rw [eulerPolyUnshifted, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_nonneg
  intro s _hs
  rw [mul_comm, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  split_ifs <;> positivity

/-- The map `t ↦ t^m` as a power series in its variable, over `Polynomial ℚ`. -/
noncomputable def powerSeriesPow (m : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => Polynomial.C (((k : ℚ)) ^ m)

theorem coeff_powerSeriesPow (m k : ℕ) :
    PowerSeries.coeff k (powerSeriesPow m) = Polynomial.C (((k : ℚ)) ^ m) := by
  rw [powerSeriesPow]
  simp [PowerSeries.coeff_mk]

/-- Auxiliary function for the binomial coefficients of `(1 - C x * X)^p`. -/
noncomputable def binomCoeffAux (p k : ℕ) : Polynomial ℚ :=
  if k ≤ p then
    Polynomial.C (((-1 : ℚ) ^ k) * (((p.choose k : ℕ)) : ℚ)) * Polynomial.X ^ k
  else 0

/-- Coefficients of powers of `(1 - C x * X)` by induction on the exponent. -/
theorem coeff_one_sub_CX_pow (p k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ p) =
      binomCoeffAux p k := by
  induction p generalizing k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one, binomCoeffAux]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg (by omega : ¬ k ≤ 0), if_neg hk]
  | succ p ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hcoeff1 : ∀ q : ℕ × ℕ, q.1 + q.2 = k →
        PowerSeries.coeff q.1 ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ p) *
          PowerSeries.coeff q.2 (1 - PowerSeries.C Polynomial.X * PowerSeries.X) =
        (if q.2 = 0 then binomCoeffAux p q.1
         else if q.2 = 1 then -(binomCoeffAux p q.1 * Polynomial.X)
         else 0) := by
      rintro ⟨a, b⟩ hab
      rw [ih a]
      have hsub : PowerSeries.coeff b (1 - PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) =
          PowerSeries.coeff b (1 : PowerSeries (Polynomial ℚ)) -
            PowerSeries.coeff b (PowerSeries.C Polynomial.X * PowerSeries.X) := by
        rw [map_sub]
      rw [hsub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      by_cases hb0 : b = 0
      · subst hb0
        simp at hab
        rw [hab]
        simp
      · by_cases hb1 : b = 1
        · subst hb1
          have hak : a = k - 1 := by omega
          rw [hak]
          simp
        · simp [hb0, hb1]
    rw [Finset.sum_congr rfl (fun q hq => hcoeff1 q (Finset.mem_antidiagonal.mp hq))]
    have hsum : (∑ q ∈ Finset.antidiagonal k,
        (if q.2 = 0 then binomCoeffAux p q.1
         else if q.2 = 1 then -(binomCoeffAux p q.1 * Polynomial.X)
         else 0)) =
        binomCoeffAux p k +
          (if k = 0 then 0 else -(binomCoeffAux p (k - 1) * Polynomial.X)) := by
      by_cases hk0 : k = 0
      · subst hk0
        simp [Finset.Nat.antidiagonal_zero]
      · have hmem0 : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (by simp)
        have hmem1 : (k - 1, 1) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (by omega)
        have hne : (k, 0) ≠ (k - 1, 1) := by
          intro h; have h2 := congrArg Prod.snd h; simp at h2
        rw [← Finset.add_sum_erase _ _ hmem0]
        have h1mem : (k - 1, 1) ∈ (Finset.antidiagonal k).erase (k, 0) :=
          Finset.mem_erase.mpr ⟨hne.symm, hmem1⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hzero : ∀ q ∈ ((Finset.antidiagonal k).erase (k, 0)).erase (k - 1, 1),
            (if q.2 = 0 then binomCoeffAux p q.1
             else if q.2 = 1 then -(binomCoeffAux p q.1 * Polynomial.X)
             else 0) = 0 := by
          rintro ⟨a, b⟩ hab
          have hab0 : (a, b) ∈ Finset.antidiagonal k :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hab)
          have hne1 : (a, b) ≠ (k - 1, 1) := (Finset.mem_erase.mp hab).1
          have hne0 : (a, b) ≠ (k, 0) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hab)).1
          simp only [Finset.mem_antidiagonal] at hab0
          by_cases hb0 : b = 0
          · exfalso; apply hne0; simp [hb0] at hab0 ⊢; omega
          · by_cases hb1 : b = 1
            · exfalso; apply hne1; simp [hb1] at hab0 ⊢; omega
            · simp [hb0, hb1]
        rw [Finset.sum_eq_zero hzero]
        simp [hk0]
    rw [hsum]
    by_cases hk0 : k = 0
    · subst hk0
      simp [binomCoeffAux]
    · have hk1 : k - 1 + 1 = k := by omega
      rw [if_neg hk0]
      unfold binomCoeffAux
      by_cases hkp : k ≤ p + 1
      · rw [if_pos hkp]
        by_cases hkp1 : k ≤ p
        · rw [if_pos hkp1, if_pos (by omega : k - 1 ≤ p)]
          have hpascal : (((p + 1).choose k : ℕ) : ℚ) =
              ((p.choose k : ℕ) : ℚ) + (((p.choose (k - 1) : ℕ)) : ℚ) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have hh := congrArg (fun n : ℕ => (n : ℚ)) (Nat.choose_succ_succ p k')
            push_cast at hh ⊢
            linear_combination hh
          have hsig : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) := by
            conv_lhs => rw [← hk1]
            rw [pow_succ]
            ring
          have hXpow : (Polynomial.X : Polynomial ℚ) ^ (k - 1) * Polynomial.X = Polynomial.X ^ k := by
            rw [← pow_succ, hk1]
          have hXpow2 : (Polynomial.X : Polynomial ℚ) ^ (k - 1) * Polynomial.X = Polynomial.X ^ k := hXpow
          rw [hsig, hpascal]
          have hterm : Polynomial.C ((-1 : ℚ) ^ (k - 1) * (((p.choose (k - 1) : ℕ)) : ℚ)) * Polynomial.X ^ (k - 1) * Polynomial.X =
              Polynomial.C ((-1 : ℚ) ^ (k - 1) * (((p.choose (k - 1) : ℕ)) : ℚ)) * Polynomial.X ^ k := by
            rw [mul_assoc, hXpow2]
          rw [hterm]
          push_cast
          have e1 : -(Polynomial.C (((-1 : ℚ) ^ (k - 1)) * (((p.choose (k - 1) : ℕ)) : ℚ)) * Polynomial.X ^ k) =
              Polynomial.C (-(((-1 : ℚ) ^ (k - 1)) * (((p.choose (k - 1) : ℕ)) : ℚ))) * Polynomial.X ^ k := by
            rw [map_neg]; ring
          rw [e1, ← add_mul, ← Polynomial.C_add]
          congr 1
          push_cast
          ring
        · have hkeq : k = p + 1 := by omega
          subst hkeq
          rw [if_neg (by omega : ¬ p + 1 ≤ p), if_pos (by omega : p + 1 - 1 ≤ p)]
          simp only [Nat.add_sub_cancel]
          have hc1 : (((p + 1).choose (p + 1) : ℕ) : ℚ) = 1 := by simp
          have hc2 : (((p.choose (p + 1) : ℕ)) : ℚ) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          rw [hc1, pow_succ]
          push_cast
          rw [zero_add, pow_succ]
          have hneg : Polynomial.C (((-1 : ℚ) ^ p) * -1 * 1) = -Polynomial.C (((-1 : ℚ) ^ p) * ((p.choose p : ℕ) : ℚ)) := by
            simp only [Nat.choose_self, Nat.cast_one, mul_one]
            rw [← Polynomial.C_neg]; congr 1; ring
          rw [hneg]
          ring
      · rw [if_neg hkp]
        have h1 : ¬ k ≤ p := by omega
        have h2 : ¬ k - 1 ≤ p := by omega
        rw [if_neg h1, if_neg h2]
        simp


/-- Generating identity, polynomial form: `(1-xv)^{m+1} ∑ t^m v^t` has Eulerian coefficients. -/
theorem coeff_one_sub_Xv_pow_mul (m t : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff t
      (((1 - PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (m + 1)) * powerSeriesPow m) =
      ∑ j ∈ Finset.range (m + 2),
        (if j ≤ t then Polynomial.C (((-1 : ℚ) ^ j) * (((m + 1).choose j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) ^ m)) * Polynomial.X ^ j else 0) := by
  have hcoeff : PowerSeries.coeff t
      (((1 - PowerSeries.C Polynomial.X * PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (m + 1)) * powerSeriesPow m) =
      ∑ j ∈ Finset.range (m + 2),
        PowerSeries.coeff j ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
          PowerSeries.coeff (t - j) (powerSeriesPow m) := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
        PowerSeries.coeff b (powerSeriesPow m)) t]
    have hN1 : (∑ j ∈ Finset.range (t + 1),
        PowerSeries.coeff j ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
          PowerSeries.coeff (t - j) (powerSeriesPow m)) =
        ∑ j ∈ Finset.range (t + m + 3),
          PowerSeries.coeff j ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
            PowerSeries.coeff (t - j) (powerSeriesPow m) := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j hj hnot
        simp only [Finset.mem_range] at hj hnot
        rw [coeff_powerSeriesPow]
        have hsub : t - j = 0 := by omega
        rw [hsub]
        have hz : (((0 : ℕ) : ℚ)) ^ m = 0 := by
          rcases m with _ | m
          · omega
          · simp
        rw [hz]
        simp
    have hN2 : (∑ j ∈ Finset.range (m + 2),
        PowerSeries.coeff j ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
          PowerSeries.coeff (t - j) (powerSeriesPow m)) =
        ∑ j ∈ Finset.range (t + m + 3),
          PowerSeries.coeff j ((1 - PowerSeries.C Polynomial.X * PowerSeries.X) ^ (m + 1)) *
            PowerSeries.coeff (t - j) (powerSeriesPow m) := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j hj hnot
        simp only [Finset.mem_range] at hj hnot
        rw [coeff_one_sub_CX_pow]
        have hgt : ¬ j ≤ m + 1 := by omega
        rw [show binomCoeffAux (m + 1) j = 0 from if_neg hgt]
        simp
    rw [hN1, hN2]
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [coeff_one_sub_CX_pow, coeff_powerSeriesPow]
  by_cases hjle : j ≤ m + 1
  · rw [show binomCoeffAux (m + 1) j =
        Polynomial.C (((-1 : ℚ) ^ j) * (((m + 1).choose j : ℕ) : ℚ)) * Polynomial.X ^ j from if_pos hjle]
    by_cases hjt : j ≤ t
    · rw [if_pos hjt]
      rw [mul_assoc, mul_comm (Polynomial.X ^ j) (Polynomial.C (((t - j : ℕ) : ℚ) ^ m)), ← mul_assoc, ← Polynomial.C_mul]
    · rw [if_neg hjt]
      have hsub : t - j = 0 := by omega
      rw [hsub]
      have hz2 : (((0 : ℕ) : ℚ)) ^ m = 0 := by
        rcases m with _ | m
        · omega
        · simp
      rw [hz2]
      simp
  · exfalso
    simp only [Finset.mem_range] at _hj
    omega

/-- Coefficient extraction: the `X^{b-1}` coefficient of `Q * Â_m` is nonnegative. -/
theorem coeff_qPoly_mul_euler_nonneg (n m k : ℕ) :
    0 ≤ (qPoly n m * eulerPolyUnshifted m).coeff k := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p _hp
  exact mul_nonneg (coeff_qPoly_nonneg n m p.1) (coeff_eulerPolyUnshifted_nonneg m p.2)


/-- Elementary symmetric sum of `s, s-1, ..., s-r+1` over `ℚ`. -/
noncomputable def esymmShiftQ (r : ℕ) (s : ℚ) (k : ℕ) : ℚ :=
  (((Finset.range r).val.map (fun i : ℕ => s - (i : ℚ)) : Multiset ℚ)).esymm k

/-- The shifted esymm at `k = 0` is `1`. -/
theorem esymmShiftQ_zero (r : ℕ) (s : ℚ) : esymmShiftQ r s 0 = 1 := by
  simp [esymmShiftQ, Multiset.esymm_zero]

/-- Recurrence for the shifted esymm: peeling off the head value `s`. -/
theorem esymmShiftQ_succ_succ (r : ℕ) (s : ℚ) (k : ℕ) :
    esymmShiftQ (r + 1) s (k + 1) =
      esymmShiftQ r (s - 1) (k + 1) + s * esymmShiftQ r (s - 1) k := by
  have hval : ((Finset.range (r + 1)).val.map (fun i : ℕ => s - (i : ℚ))) =
      s ::ₘ (((Finset.range r).val.map (fun i : ℕ => (s - 1) - (i : ℚ))) : Multiset ℚ) := by
    have h1 : ((Finset.range (r + 1)).val) = 0 ::ₘ (((Finset.range r).val.map Nat.succ)) := by
      rw [Finset.range_val, Finset.range_val, add_comm r 1, Multiset.range_add 1 r]
      simp only [Multiset.range_succ, Multiset.range_zero, Multiset.zero_add, Multiset.cons_add,
        Multiset.singleton_add]
      congr 1
      apply Multiset.map_congr rfl
      intro x _hx
      rw [add_comm]
    rw [h1, Multiset.map_cons, Multiset.map_map]
    have hcomp : (fun i : ℕ => s - (i : ℚ)) ∘ Nat.succ = (fun i : ℕ => (s - 1) - (i : ℚ)) := by
      funext i
      simp only [Function.comp_apply]
      push_cast
      ring
    rw [hcomp]
    have hhead : s - ((0 : ℕ) : ℚ) = s := by simp
    rw [hhead]
  rw [esymmShiftQ, esymmShiftQ, esymmShiftQ, hval]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
  congr 1
  have hprod : ∀ t ∈ Multiset.powersetCard k
        (((Finset.range r).val.map (fun i : ℕ => (s - 1) - (i : ℚ))) : Multiset ℚ),
      Multiset.prod (Multiset.cons s t) = s * Multiset.prod t := by
    intro t _ht
    rw [Multiset.prod_cons]
  rw [Multiset.map_map]
  rw [Multiset.map_congr rfl (fun t ht => by simp only [Function.comp_apply]; exact hprod t ht)]
  rw [Multiset.sum_map_mul_left]

/-- The shifted esymm vanishes above its cardinality. -/
theorem esymmShiftQ_eq_zero_of_lt {r k : ℕ} {s : ℚ} (h : r < k) :
    esymmShiftQ r s k = 0 := by
  rw [esymmShiftQ]
  apply Multiset.esymm_of_card_lt
  have hcard : (((Finset.range r).val.map (fun i : ℕ => s - (i : ℚ))) : Multiset ℚ).card = r := by
    simp
  rw [hcard]
  exact h

/-- Coefficient of a product of linear factors `d * X + (s - i)`. -/
theorem prod_factorQ_coeff (r m : ℕ) (d s : ℚ) (hm : m ≤ r) :
    (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
      Polynomial.C (s - (i : ℚ)))).coeff m =
    d ^ m * esymmShiftQ r s (r - m) := by
  induction r generalizing s m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [esymmShiftQ_zero]
  | succ r ih =>
    have htail : ∀ i : ℕ, s - ((i + 1 : ℕ) : ℚ) = (s - 1) - (i : ℚ) := by
      intro i
      push_cast
      ring
    have hprod : (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
        Polynomial.C (s - ((i + 1 : ℕ) : ℚ)))) =
        ∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
          Polynomial.C ((s - 1) - (i : ℚ))) :=
      Finset.prod_congr rfl fun i _ => by rw [htail i]
    have hhead0 : s - ((0 : ℕ) : ℚ) = s := by simp
    rw [Finset.prod_range_succ', hprod, Polynomial.coeff_mul]
    have hcoeff : ∀ t : ℕ, (Polynomial.C d * Polynomial.X +
        Polynomial.C (s - ((0 : ℕ) : ℚ))).coeff t =
        (if t = 1 then d else 0) + (if t = 0 then s else 0) := by
      intro t
      rw [hhead0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      by_cases h0 : t = 0
      · simp [h0]
      · by_cases h1 : t = 1
        · simp [h0, h1]
        · have h1b : ¬ (1 : ℕ) = t := fun h => h1 h.symm
          simp [h0, h1, h1b]
    rw [Finset.sum_congr rfl (g := fun ij =>
        (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
          Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 *
        (((if ij.2 = 1 then d else 0)) + (if ij.2 = 0 then s else 0)))
      (fun ij _ => by rw [hcoeff ij.2])]
    have htermPF : ∀ ij : ℕ × ℕ,
        (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
          Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 *
        (((if ij.2 = 1 then d else 0)) + (if ij.2 = 0 then s else 0)) =
        (if ij.2 = 1 then d *
          (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0) +
        (if ij.2 = 0 then s *
          (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0) := by
      intro ij
      by_cases h1 : ij.2 = 1
      · simp only [h1, ↓reduceIte]
        have h0 : ij.2 ≠ 0 := by omega
        simp [h0] <;> ring
      · by_cases h0 : ij.2 = 0
        · simp only [h0, ↓reduceIte, h1]
          simp
          ring
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun ij _ => htermPF ij), Finset.sum_add_distrib]
    cases m with
    | zero =>
      have hA0 : (∑ ij ∈ Finset.antidiagonal 0,
          (if ij.2 = 1 then d *
            (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
              Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0)) = 0 := by simp
      have hB0 : (∑ ij ∈ Finset.antidiagonal 0,
          (if ij.2 = 0 then s *
            (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
              Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0)) =
          s * (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff 0 := by
        rw [Finset.sum_eq_single (0, 0)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          have e1 : ij.1 = 0 := by omega
          have e2 : ij.2 = 0 := by omega
          exact absurd (Prod.ext e1 e2) hne
        · intro hcon
          simp at hcon
      rw [hA0, hB0, ih 0 (s - 1) (Nat.zero_le r)]
      have hrr : r + 1 - 0 = r + 1 := by simp
      have htop : esymmShiftQ (r + 1) s (r + 1) = s * esymmShiftQ r (s - 1) r := by
        rw [esymmShiftQ_succ_succ r s r, esymmShiftQ_eq_zero_of_lt (show r < r + 1 by omega)]
        simp
      rw [hrr, htop]
      simp
    | succ kk =>
      have hA : (∑ ij ∈ Finset.antidiagonal (kk + 1),
          (if ij.2 = 1 then d *
            (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
              Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0)) =
          d * (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff kk := by
        rw [Finset.sum_eq_single (kk, 1)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          by_cases h2 : ij.2 = 1
          · exfalso
            apply hne
            have e1 : ij.1 = kk := by omega
            have e2 : ij.2 = 1 := h2
            exact Prod.ext e1 e2
          · simp [h2]
        · intro hcon
          simp at hcon
      have hB : (∑ ij ∈ Finset.antidiagonal (kk + 1),
          (if ij.2 = 0 then s *
            (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
              Polynomial.C ((s - 1) - (i : ℚ)))).coeff ij.1 else 0)) =
          s * (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff (kk + 1) := by
        rw [Finset.sum_eq_single (kk + 1, 0)]
        · simp
        · intro ij hij hne
          simp only [Finset.mem_antidiagonal] at hij
          by_cases h2 : ij.2 = 0
          · exfalso
            apply hne
            have e1 : ij.1 = kk + 1 := by omega
            have e2 : ij.2 = 0 := h2
            exact Prod.ext e1 e2
          · simp [h2]
        · intro hcon
          simp at hcon
      rw [hA, hB]
      have hk1 : kk ≤ r := by omega
      by_cases hkr : kk + 1 ≤ r
      · rw [ih kk (s - 1) hk1, ih (kk + 1) (s - 1) hkr]
        have hidx : r + 1 - (kk + 1) = r - kk := by omega
        have hidx2 : r - kk = (r - (kk + 1)) + 1 := by omega
        rw [hidx, hidx2, esymmShiftQ_succ_succ r s (r - (kk + 1))]
        ring
      · have hkeq : kk = r := by omega
        rw [ih kk (s - 1) hk1]
        have hE1 : esymmShiftQ r (s - 1) (r - kk) = 1 := by
          rw [show r - kk = 0 by omega]
          exact esymmShiftQ_zero r (s - 1)
        have hdeg : (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).natDegree ≤ r := by
          calc
            (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
                Polynomial.C ((s - 1) - (i : ℚ)))).natDegree
                ≤ ∑ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
                    Polynomial.C ((s - 1) - (i : ℚ))).natDegree :=
              Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ Finset.range r, 1 := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine le_trans (Polynomial.natDegree_add_le _ _) ?_
                rw [max_le_iff]
                constructor
                · exact le_trans (Polynomial.natDegree_C_mul_le d Polynomial.X) Polynomial.natDegree_X_le
                · exact le_trans (le_of_eq (Polynomial.natDegree_C (s - 1 - (i : ℚ)))) (Nat.zero_le 1)
            _ = r := by simp
        have hcoeff0 : (∏ i ∈ Finset.range r, (Polynomial.C d * Polynomial.X +
            Polynomial.C ((s - 1) - (i : ℚ)))).coeff (kk + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff0, hE1, show r + 1 - (kk + 1) = 0 by omega, esymmShiftQ_zero]
        simp
        ring






/-- The `m`-th coefficient of the shifted binomial polynomial equals the shifted
    elementary symmetric sum divided by `(n - 1)!`. -/
theorem choosePoly_comp_coeff (n m j : ℕ) (hm : m ≤ n - 1) (hn : 1 ≤ n) (hj : j ≤ n) :
    (((choosePoly (n - 1)).comp
      (Polynomial.X + Polynomial.C ((n - j : ℕ) : ℚ)))).coeff m =
    (((n - 1).factorial : ℚ))⁻¹ *
      esymmShiftQ (n - 1) (((n : ℚ) - (j : ℚ))) (n - 1 - m) := by
  have hcast : (((n - j : ℕ)) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub hj
  rw [choosePoly, Polynomial.smul_comp, Polynomial.prod_comp]
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hfac : ∀ i : ℕ, ((Polynomial.X - Polynomial.C (i : ℚ)).comp
      (Polynomial.X + Polynomial.C (((n - j : ℕ)) : ℚ))) =
      Polynomial.C (1 : ℚ) * Polynomial.X +
        Polynomial.C (((n : ℚ) - (j : ℚ)) - (i : ℚ)) := by
    intro i
    rw [hcast, Polynomial.sub_comp]
    simp only [Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
    rw [show Polynomial.C (1 : ℚ) = 1 by simp, one_mul]
    rw [add_sub_assoc]
  rw [Finset.prod_congr rfl (fun i _ => hfac i)]
  rw [prod_factorQ_coeff (n - 1) m (1 : ℚ) ((n : ℚ) - (j : ℚ)) hm]
  simp only [one_pow, one_mul]


/-- Coefficients of `(1 - X)^p`. -/
theorem coeff_one_sub_X_pow_eq (p k : ℕ) :
    (((1 - Polynomial.X) ^ p : Polynomial ℚ)).coeff k =
      if k ≤ p then (-1 : ℚ) ^ k * (((p.choose k : ℕ)) : ℚ) else 0 := by
  induction p generalizing k with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · rw [if_neg hk0]
      have hlt : 0 < k := Nat.pos_of_ne_zero hk0
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  | succ p ih =>
    have hpeel : ((1 - Polynomial.X) ^ (p + 1) : Polynomial ℚ) =
        (1 - Polynomial.X) ^ p - (1 - Polynomial.X) ^ p * Polynomial.X := by
      rw [pow_succ, mul_sub, mul_one]
    rw [hpeel, Polynomial.coeff_sub]
    cases k with
    | zero =>
      simp [ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X, ih, ih]
      by_cases h1 : k + 1 ≤ p
      · rw [if_pos h1, if_pos (by omega : k ≤ p), if_pos (by omega : k + 1 ≤ p + 1)]
        have hch : (((p + 1).choose (k + 1) : ℕ) : ℚ) =
            (((p.choose k : ℕ)) : ℚ) + (((p.choose (k + 1) : ℕ)) : ℚ) := by
          rw [Nat.choose_succ_succ']
          push_cast
          ring
        rw [hch, pow_succ]
        ring
      · by_cases h2 : k = p
        · have e1 : ¬ (k + 1 ≤ p) := by omega
          have e2 : k ≤ p := by omega
          have e3 : k + 1 ≤ p + 1 := by omega
          subst h2
          rw [if_neg e1, if_pos e2, if_pos e3]
          simp
          ring
        · rw [if_neg h1, if_neg (by omega : ¬ (k ≤ p)),
            if_neg (by omega : ¬ (k + 1 ≤ p + 1))]
          simp

/-- Coefficient of the unshifted Eulerian polynomial. -/
theorem coeff_eulerPolyUnshifted_eq (m s : ℕ) :
    (eulerPolyUnshifted m).coeff s = ((eulerianNum m s : ℕ) : ℚ) := by
  have hX : eulerPoly m = Polynomial.X * eulerPolyUnshifted m := by
    rw [eulerPoly, eulerPolyUnshifted, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_succ']
    ring
  have h := eulerPoly_coeff_eq m (s + 1)
  rw [hX, Polynomial.coeff_X_mul] at h
  rw [if_neg (by omega : ¬ (s + 1 = 0)), show s + 1 - 1 = s by omega] at h
  exact h

/-- The difference sum without the `if`: terms with `j > t` vanish since `m ≥ 1`. -/
theorem diffSum_eq_sum_aux (m t : ℕ) (hm : 1 ≤ m) :
    diffSum m t = ∑ j ∈ Finset.range (m + 2),
      (-1 : ℚ) ^ j * (((m + 1).choose j : ℕ) : ℚ) * (((t - j : ℕ) : ℚ) ^ m) := by
  rw [diffSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ t
  · rw [if_pos hj]
  · rw [if_neg hj]
    have h0 : (((t - j : ℕ)) : ℚ) = 0 := by
      rw [show t - j = 0 by omega]
      simp
    rw [h0, zero_pow (by omega : m ≠ 0)]
    simp

/-- Shifting a sum over `range N` by `k`, dropping the initial segment. -/
theorem sum_range_shift_aux (N k : ℕ) (hk : k ≤ N) (f w : ℕ → ℚ)
    (hf : ∀ u : ℕ, N - k ≤ u → f u * w (k + u) = 0) :
    (∑ j ∈ Finset.range N, (if k ≤ j then f (j - k) * w j else 0)) =
      ∑ u ∈ Finset.range N, f u * w (k + u) := by
  have h1 : (∑ j ∈ Finset.range N, (if k ≤ j then f (j - k) * w j else 0)) =
      ∑ j ∈ Finset.Ico k N, (if k ≤ j then f (j - k) * w j else 0) := by
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_range]
      omega
    · intro x hx hxI
      simp only [Finset.mem_range] at hx
      simp only [Finset.mem_Ico] at hxI
      rw [if_neg (by omega : ¬ (k ≤ x))]
  rw [h1, Finset.sum_Ico_eq_sum_range]
  have h2 : (∑ u ∈ Finset.range (N - k),
        (if k ≤ k + u then f (k + u - k) * w (k + u) else 0)) =
      ∑ u ∈ Finset.range (N - k), f u * w (k + u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [if_pos (by omega : k ≤ k + u)]
    have e : k + u - k = u := by omega
    rw [e]
  rw [h2]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x hx hxR
    simp only [Finset.mem_range] at hx hxR
    exact hf x (by omega)


/-- The shifted elementary symmetric sum as a polynomial coefficient. -/
theorem esymmShiftQ_eq_comp_coeff_mul (n j m : ℕ) (hm : m ≤ n - 1) (hn : 1 ≤ n) (hj : j ≤ n) :
    esymmShiftQ (n - 1) (((n : ℚ) - (j : ℚ))) (n - 1 - m) =
    ((n - 1).factorial : ℚ) *
      (((choosePoly (n - 1)).comp
        (Polynomial.X + Polynomial.C ((n - j : ℕ) : ℚ)))).coeff m := by
  rw [choosePoly_comp_coeff n m j hm hn hj]
  have hfact : ((n - 1).factorial : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.factorial_pos _ |>.ne'
  field_simp



/-- The `[z^m]`-extracted polynomial from `stepOne`. -/
noncomputable def pmPoly (n m : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (((-1 : ℚ) ^ j) * (((n.choose j : ℕ)) : ℚ) *
    (((n - 1).factorial : ℚ))⁻¹ * esymmShiftQ (n - 1) (((n : ℚ) - (j : ℚ))) (n - 1 - m)) *
    Polynomial.X ^ j

/-- Coefficients of `pmPoly`. -/
theorem coeff_pmPoly (n m k : ℕ) :
    (pmPoly n m).coeff k =
      if k ≤ n then (-1 : ℚ) ^ k * (((n.choose k : ℕ)) : ℚ) *
        (((n - 1).factorial : ℚ))⁻¹ * esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m) else 0 := by
  rw [pmPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega : ¬ k = j)]
    · intro hkmem
      simp only [Finset.mem_range] at hkmem
      omega
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega : ¬ k = j)]

/-- Binomial coefficient interchange: `C(n,k) C(n-k, n-1-r) = C(n, r+1) C(r+1, k)`. -/
theorem choose_interchange (n k r : ℕ) (hr : r < n) (hk : k ≤ n) :
    (n.choose k) * ((n - k).choose (n - 1 - r)) = (n.choose (r + 1)) * ((r + 1).choose k) := by
  by_cases hkr : k ≤ r + 1
  · have h1 := Nat.choose_mul (n := n) (k := r + 1) (s := k) hkr
    have hsymm : (n - k).choose (r + 1 - k) = (n - k).choose (n - 1 - r) := by
      have hle : r + 1 - k ≤ n - k := by omega
      rw [← Nat.choose_symm hle]
      congr 1
      omega
    rw [hsymm] at h1
    exact h1.symm
  · have h1 : (r + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : (n - k).choose (n - 1 - r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h3, mul_zero, mul_zero]

/-- `[z^m]` of `stepOne` at `x = X`: the `r`-sum equals `pmPoly`. -/
theorem coeff_A_eq_pmPoly (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    (∑ r ∈ Finset.range n, Polynomial.C (((-1) ^ (r - m) : ℚ) *
      (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
      ((n.choose (r + 1) : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) ^ (r + 1)) = pmPoly n m := by
  ext k
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [coeff_pmPoly]
  have hterm : ∀ r : ℕ, (Polynomial.C (((-1) ^ (r - m) : ℚ) *
      (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
      ((n.choose (r + 1) : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) ^ (r + 1)).coeff k =
      (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
        (((n.choose (r + 1) : ℕ)) : ℚ) * (if k ≤ r + 1 then (-1 : ℚ) ^ k * (((r + 1).choose k : ℕ) : ℚ) else 0) := by
    intro r
    have e1 : (Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
        ((n.choose (r + 1) : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) ^ (r + 1)) =
        Polynomial.C (((n.choose (r + 1) : ℕ) : ℚ)) *
          (Polynomial.C (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
            (1 - Polynomial.X) ^ (r + 1)) := by
      rw [Polynomial.C_eq_natCast]
      ring
    rw [e1, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_one_sub_X_pow_eq]
    ring
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    have hcomp := choosePoly_comp_coeff n m k hm hn hk
    have hcoeff : (((choosePoly (n - 1)).comp
          (Polynomial.X + Polynomial.C ((n - k : ℕ) : ℚ)))).coeff m =
        ∑ r ∈ Finset.range n, (((n - k).choose (n - 1 - r) : ℕ) : ℚ) *
          (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := by
      have hadd := choosePoly_add (n - 1) (n - k)
      rw [hadd]
      have hrange : Finset.range (n - 1 + 1) = Finset.range n := by congr 1; omega
      rw [hrange, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.coeff_smul, choosePoly_coeff r m]
      simp only [smul_eq_mul]
    rw [hcoeff] at hcomp
    have hfac : (((n.choose k : ℕ)) : ℚ) * (((n - 1).factorial : ℚ))⁻¹ *
        esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m) =
        ∑ r ∈ Finset.range n, (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) *
          (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := by
      rw [show (((n.choose k : ℕ)) : ℚ) * (((n - 1).factorial : ℚ))⁻¹ *
          esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m) =
          (((n.choose k : ℕ)) : ℚ) * ((((n - 1).factorial : ℚ))⁻¹ *
            esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m)) by ring, ← hcomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hgoal : ∀ r ∈ Finset.range n,
        (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
          (((n.choose (r + 1) : ℕ)) : ℚ) *
            (if k ≤ r + 1 then (-1 : ℚ) ^ k * (((r + 1).choose k : ℕ) : ℚ) else 0) =
        ((-1 : ℚ) ^ k) * (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) *
          (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := by
      intro r hr
      simp only [Finset.mem_range] at hr
      have hch := choose_interchange n k r hr hk
      have hchQ : (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) =
          (((n.choose (r + 1) : ℕ)) : ℚ) * ((((r + 1).choose k : ℕ)) : ℚ) := by
        exact_mod_cast congrArg (fun t : ℕ => (t : ℚ)) hch
      by_cases hkr : k ≤ r + 1
      · rw [if_pos hkr]
        have hw : (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) =
            (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := rfl
        calc (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
              (((n.choose (r + 1) : ℕ)) : ℚ) * ((-1 : ℚ) ^ k * (((r + 1).choose k : ℕ) : ℚ))
            = ((-1 : ℚ) ^ k) * (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
              ((((n.choose (r + 1) : ℕ)) : ℚ) * ((((r + 1).choose k : ℕ)) : ℚ)) := by ring
          _ = ((-1 : ℚ) ^ k) * (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) *
              ((((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ)) := by rw [← hchQ]
          _ = ((-1 : ℚ) ^ k) * (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) *
              (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ)) := by ring
      · rw [if_neg hkr]
        have hz2 : ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (show n - k < n - 1 - r by omega)]
          simp
        rw [hz2]
        simp
    rw [Finset.sum_congr rfl hgoal]
    have hcalc1 : (∑ r ∈ Finset.range n, ((-1 : ℚ) ^ k) * (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) * (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ))) =
        ((-1 : ℚ) ^ k) * (∑ r ∈ Finset.range n, (((n.choose k : ℕ)) : ℚ) * ((((n - k).choose (n - 1 - r) : ℕ)) : ℚ) * (((-1) ^ (r - m) : ℚ) * (Nat.stirlingFirst r m : ℚ) / (r.factorial : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hcalc1, ← hfac]
    have hcalc2 : ((-1 : ℚ) ^ k) * ((((n.choose k : ℕ)) : ℚ) * (((n - 1).factorial : ℚ))⁻¹ * esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m)) =
        (-1 : ℚ) ^ k * (((n.choose k : ℕ)) : ℚ) * (((n - 1).factorial : ℚ))⁻¹ * esymmShiftQ (n - 1) (((n : ℚ) - (k : ℚ))) (n - 1 - m) := by ring
    rw [hcalc2]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_range] at hr
    rw [if_neg (by omega : ¬ k ≤ r + 1)]
    simp

/-- `pmPoly = (1-X)^(m+1) Q_{n,m}`. -/
theorem pmPoly_eq (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    pmPoly n m = (1 - Polynomial.X) ^ (m + 1) * qPoly n m := by
  have hA := coeff_A_eq n m hn
  have hB := coeff_A_eq_qPoly n m hn
  rw [← coeff_A_eq_pmPoly n m hn hm, ← hA, hB]

/-- Scalar extraction: `∑_j Pm_j (b-j)^m = (Q * Â_m).coeff (b-1)`. -/
theorem extraction_identity (n m b : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hmb : m ≤ n - 1) (hb : 1 ≤ b) :
    (∑ j ∈ Finset.range b, ((pmPoly n m).coeff j) * (((b - j : ℕ) : ℚ) ^ m)) =
      (qPoly n m * eulerPolyUnshifted m).coeff (b - 1) := by
  have hpm : pmPoly n m = (1 - Polynomial.X) ^ (m + 1) * qPoly n m := pmPoly_eq n m hn hmb
  have hdiff : ∀ k : ℕ, (∑ i ∈ Finset.range (m + 2),
      ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (((b - k - i : ℕ) : ℚ) ^ m)) = diffSum m (b - k) := by
    intro k
    rw [diffSum_eq_sum_aux m (b - k) hm]
  have hPm : ∀ j : ℕ, ((pmPoly n m).coeff j) =
      ∑ i ∈ Finset.range (m + 2), (if i ≤ j then ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) *
        (qPoly n m).coeff (j - i) else 0) := by
    intro j
    have hanti : ((pmPoly n m).coeff j) =
        ∑ k ∈ Finset.range (j + 1), (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) := by
      rw [hpm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i k => (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff i * (qPoly n m).coeff k) j]
    rw [hanti]
    have htwo : (∑ k ∈ Finset.range (m + 2), (if k ≤ j then ((-1 : ℚ) ^ k) * (((m + 1).choose k : ℕ) : ℚ) * (qPoly n m).coeff (j - k) else 0)) =
        ∑ k ∈ Finset.range (j + 1), (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) := by
      have hpad : (∑ k ∈ Finset.range (j + 1), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0)) =
          ∑ k ∈ Finset.range (j + m + 3), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0) := by
        have hleft0 : (∑ k ∈ Finset.range (j + 1), (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k)) =
            ∑ k ∈ Finset.range (j + 1), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [if_pos (by omega : k ≤ j)]
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x hx hxR
          simp only [Finset.mem_range] at hxR
          rw [if_neg (by omega : ¬ x ≤ j)]
      have htrunc : (∑ k ∈ Finset.range (m + 2), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0)) =
          ∑ k ∈ Finset.range (j + m + 3), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0) := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x hx hxR
          simp only [Finset.mem_range] at hxR
          by_cases hkj : x ≤ j
          · rw [if_pos hkj, coeff_one_sub_X_pow_eq, if_neg (by omega : ¬ x ≤ m + 1)]
            simp
          · rw [if_neg hkj]
      have hleft : (∑ k ∈ Finset.range (j + 1), (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k)) =
          ∑ k ∈ Finset.range (j + 1), (if k ≤ j then (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℚ)).coeff k * (qPoly n m).coeff (j - k) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hk
        rw [if_pos (by omega : k ≤ j)]
      rw [← hleft] at hpad
      rw [hpad, ← htrunc]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, coeff_one_sub_X_pow_eq, if_pos (by omega : k ≤ m + 1), if_pos hkj]
      · rw [if_neg hkj, if_neg hkj]
    rw [← htwo]

  have hstep : (∑ j ∈ Finset.range b, ((pmPoly n m).coeff j) * (((b - j : ℕ) : ℚ) ^ m)) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range (m + 2),
        (if i ≤ j then ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (qPoly n m).coeff (j - i) * (((b - j : ℕ) : ℚ) ^ m) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPm j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i ≤ j
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij]; simp only [zero_mul, mul_zero]
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range b, (if i ≤ j then ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (qPoly n m).coeff (j - i) * (((b - j : ℕ) : ℚ) ^ m) else 0)) =
      ∑ k ∈ Finset.range b, (if i ≤ k + i then (qPoly n m).coeff k * (((b - (k + i) : ℕ) : ℚ) ^ m) * (((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ)) else 0) := by
    intro i
    by_cases hi : i ≤ b
    · have hsh := sum_range_shift_aux b i hi (fun k => (qPoly n m).coeff k)
        (fun j => (((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (((b - j : ℕ) : ℚ) ^ m)))
        (by intro u hu; simp only [show b - (i + u) = 0 by omega, Nat.cast_zero, zero_pow (by omega : m ≠ 0), mul_zero, zero_mul])
      -- hsh LHS has `(if i ≤ j then Q_{j-i} * w j else 0)`; our summand has the `c_i` outside.
      have hform : ∀ j : ℕ, (if i ≤ j then ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (qPoly n m).coeff (j - i) * (((b - j : ℕ) : ℚ) ^ m) else 0) =
          (if i ≤ j then (qPoly n m).coeff (j - i) * (((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (((b - j : ℕ) : ℚ) ^ m)) else 0) := by
        intro j
        by_cases hij : i ≤ j
        · rw [if_pos hij, if_pos hij]; ring
        · rw [if_neg hij, if_neg hij]
      rw [Finset.sum_congr rfl (fun j _ => hform j), hsh]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      rw [if_pos (by omega : i ≤ k + i)]
      ring
    · -- i > b: every j < b < i, so all terms vanish; RHS terms have b-(k+i) truncated with (0)^m = 0 since k+i ≥ b... careful: term is Q_k * c_i * ((b-k-i) Nat)^m; b-k-i = 0 since i+k ≥ b+1 > b-k... Nat subtraction gives 0, 0^m = 0 (m≥1).
      have hL : (∑ j ∈ Finset.range b, (if i ≤ j then ((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ) * (qPoly n m).coeff (j - i) * (((b - j : ℕ) : ℚ) ^ m) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_neg (by omega : ¬ i ≤ j)]
      have hR : (∑ k ∈ Finset.range b, (if i ≤ k + i then (qPoly n m).coeff k * (((b - (k + i) : ℕ) : ℚ) ^ m) * (((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ)) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_range] at hk
        rw [if_pos (by omega : i ≤ k + i)]
        have hz : b - (k + i) = 0 := by omega
        rw [hz]
        simp [zero_pow (by omega : m ≠ 0)]
      rw [hL, hR]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_comm]
  have hfinal : ∀ k : ℕ, (∑ i ∈ Finset.range (m + 2),
      (if i ≤ k + i then (qPoly n m).coeff k * (((b - (k + i) : ℕ) : ℚ) ^ m) * (((-1 : ℚ) ^ i) * (((m + 1).choose i : ℕ) : ℚ)) else 0)) =
      (qPoly n m).coeff k * (diffSum m (b - k)) := by
    intro k
    rw [← hdiff k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (by omega : i ≤ k + i)]
    have e : b - (k + i) = b - k - i := by omega
    rw [e]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hfinal k)]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun s t => (qPoly n m).coeff s * (eulerPolyUnshifted m).coeff t) (b - 1)]
  have hpad2 : (∑ t ∈ Finset.range (b - 1 + 1), (qPoly n m).coeff t * (eulerPolyUnshifted m).coeff (b - 1 - t)) =
      ∑ t ∈ Finset.range b, (qPoly n m).coeff t * (eulerPolyUnshifted m).coeff (b - 1 - t) := by
    have hr : b - 1 + 1 = b := by omega
    rw [hr]
  rw [hpad2]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  have hA : (eulerPolyUnshifted m).coeff (b - 1 - k) = ((eulerianNum m (b - 1 - k) : ℕ) : ℚ) := coeff_eulerPolyUnshifted_eq m (b - 1 - k)
  have hD : diffSum m (b - k) = (eulerPoly m).coeff (b - k) := diffSum_eq_eulerPoly_coeff m (b - k) hm
  rw [eulerPoly_coeff_eq] at hD
  have hbk : b - k ≠ 0 := by omega
  rw [if_neg hbk] at hD
  have hsub : b - k - 1 = b - 1 - k := by omega
  rw [hsub] at hD
  rw [hA, ← hD]

end CfGf


