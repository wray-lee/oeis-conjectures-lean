import Proofs.LehmerPi
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Divisibility by `prodU * ePoly` from vanishing at resonant points

Fix the last index `l`.  Write `e' = Σ_{i≠l} Π_{j≠i,l} U_j` and
`π' = Π_{j≠l} U_j`, so `ePoly = U_l * e' + π'`.  Eliminating `U_l`
modulo `ePoly` reduces any `P` to a power `e'^d * P` minus a remainder
`R` not involving `U_l`.  The resonant vanishing, propagated along the
scaling `ξ ↦ t * ξ`, forces `R` to vanish on a product of infinite sets,
hence `R = 0`.  Coprimality of the factors then removes `e'^d` and joins
`prodU` with `ePoly`.
-/

open Finset MvPolynomial

namespace LehmerPi

noncomputable section

open scoped ComplexOrder

/-- `e' = Σ_{i≠l} Π_{j≠i,l} U_j`. -/
def ePrime {r : ℕ} (l : Fin r) : MvPolynomial (Fin (2 * r)) ℂ :=
  ∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, X (uIdx j)

/-- `π' = Π_{j≠l} U_j`. -/
def piPrime {r : ℕ} (l : Fin r) : MvPolynomial (Fin (2 * r)) ℂ :=
  ∏ j ∈ univ \ {l}, X (uIdx j)

/-- `ePoly = U_l * e' + π'`. -/
theorem ePoly_eq {r : ℕ} (l : Fin r) :
    (ePoly (r := r)) = X (uIdx l) * ePrime l + piPrime l := by
  have hterm : ∀ i ∈ (univ \ {l} : Finset (Fin r)),
      (∏ j ∈ univ \ {i}, X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ) =
        X (uIdx l) * ∏ j ∈ univ \ {i, l}, X (uIdx j) := by
    intro i hi
    simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hi
    have hset : ((univ \ {i}) \ {l} : Finset (Fin r)) = univ \ {i, l} := by
      ext j
      simp only [mem_sdiff, mem_univ, mem_singleton, mem_insert, true_and, not_or]
    have hl : l ∈ (univ \ {i} : Finset (Fin r)) := by
      simp only [mem_sdiff, mem_univ, mem_singleton, true_and]
      exact fun h => hi h.symm
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hl, hset]
  unfold ePoly ePrime piPrime
  have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ l)
    (f := fun i : Fin r => (∏ j ∈ univ \ {i}, X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ))
  rw [hsplit, Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_comm]

/-- `e'` is a sum of monomials in variables other than `U_l`, hence it is
supported on the complement of `uIdx l`. -/
theorem ePrime_supported {r : ℕ} (l : Fin r) :
    ePrime l ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l} := by
  rw [mem_supported]
  classical
  intro c hc
  by_cases h : c = uIdx l
  · subst h
    rw [ePrime] at hc
    have hi0 : uIdx l ∈ (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ).vars := hc
    have hi1 := vars_sum_subset (t := univ \ {l})
      (φ := fun i : Fin r => (∏ j ∈ univ \ {i, l}, X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ)) hi0
    rw [Finset.mem_biUnion] at hi1
    obtain ⟨i, hi, hci⟩ := hi1
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    have hci2 := vars_prod (s := univ \ {i, l}) (f := fun j : Fin r => X (uIdx j)) hci
    simp only [Finset.mem_biUnion, vars_X, Finset.mem_singleton] at hci2
    obtain ⟨j, hj, hcj⟩ := hci2
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
    have hju : uIdx j ≠ uIdx l := fun hh => hj.2 (Or.inr (uIdx_injective hh))
    exact absurd hcj.symm hju
  · exact h

/-- A supported polynomial does not see the value at the excluded variable. -/
theorem eval_supported_eq_update {r : ℕ} (l : Fin r)
    (R : MvPolynomial (Fin (2 * r)) ℂ) (hR : R ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l})
    (x : Fin (2 * r) → ℂ) (a : ℂ) :
    eval (Function.update x (uIdx l) a) R = eval x R := by
  obtain ⟨R', hR'⟩ : ∃ R' : MvPolynomial {x : Fin (2 * r) // x ≠ uIdx l} ℂ,
      rename (fun y : {x : Fin (2 * r) // x ≠ uIdx l} => (y : Fin (2 * r))) R' = R := by
    have h : R ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l} := hR
    rw [supported_eq_range_rename] at h
    exact h
  rw [← hR']
  simp only [eval_rename]
  have hev : (Function.update x (uIdx l) a) ∘ (fun y : {x : Fin (2 * r) // x ≠ uIdx l} => (y : Fin (2 * r))) =
      x ∘ (fun y : {x : Fin (2 * r) // x ≠ uIdx l} => (y : Fin (2 * r))) := by
    funext y
    exact Function.update_of_ne y.2 a x
  rw [hev]

/-- Evaluation is insensitive to the `U_l` coordinate for supported polynomials. -/
theorem evalYU_supported_eq {r : ℕ} (l : Fin r)
    (R : MvPolynomial (Fin (2 * r)) ℂ) (hR : R ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l})
    (y U : Fin r → ℂ) (a : ℂ) :
    eval (evalYU y (Function.update U l a)) R = eval (evalYU y U) R := by
  have hup : evalYU y (Function.update U l a) =
      Function.update (evalYU y U) (uIdx l) a := by
    funext c
    by_cases hc : c = uIdx l
    · subst hc
      have h1 : evalYU y (Function.update U l a) (uIdx l) = a := by
        rw [evalYU_uIdx]
        exact Function.update_self l a U
      have h2 : Function.update (evalYU y U) (uIdx l) a (uIdx l) = a :=
        Function.update_self _ _ _
      rw [h1, h2]
    · have h2 : c.val % 2 = 0 ∨ c.val % 2 ≠ 0 := Classical.em _
      rw [Function.update_of_ne hc]
      rcases h2 with h2 | h2
      · simp only [evalYU, dif_pos h2]
      · simp only [evalYU, dif_neg h2]
        congr 1
        have hcl : (⟨c.val / 2, by omega⟩ : Fin r) ≠ l ∨ (⟨c.val / 2, by omega⟩ : Fin r) = l :=
          (Classical.em ((⟨c.val / 2, by omega⟩ : Fin r) = l)).symm
        rcases hcl with hne | heq
        · rw [Function.update_of_ne hne]
        · exfalso
          apply hc
          apply Fin.ext
          have hval := congrArg Fin.val heq
          have hlt := c.isLt
          have hpar : c.val % 2 = 1 := by omega
          simp only [Fin.val_mk] at hval
          show c.val = (uIdx l).val
          rw [uIdx_val]
          omega
  rw [hup]
  exact eval_supported_eq_update l R hR (evalYU y U) a

/-- Evaluation of `e'` at a point given by `U`. -/
theorem eval_ePrime {r : ℕ} (l : Fin r) (y U : Fin r → ℂ) :
    eval (evalYU y U) (ePrime l) =
      ∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U j := by
  rw [ePrime, eval_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [eval_X, evalYU_uIdx]

/-- Evaluation of `π'` at a point given by `U`. -/
theorem eval_piPrime {r : ℕ} (l : Fin r) (y U : Fin r → ℂ) :
    eval (evalYU y U) (piPrime l) = ∏ j ∈ univ \ {l}, U j := by
  rw [piPrime, eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [eval_X, evalYU_uIdx]

/-- Evaluation of `ePoly` at a point given by `U`. -/
theorem eval_ePoly {r : ℕ} (y U : Fin r → ℂ) :
    eval (evalYU y U) (ePoly (r := r)) = ∑ i : Fin r, ∏ j ∈ univ \ {i}, U j := by
  rw [ePoly, eval_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [eval_X, evalYU_uIdx]

/-- `X_i` does not divide `e'`: at `U_i = 0`, the other `U_j = 1`, the value is `1`. -/
theorem not_dvd_ePrime {r : ℕ} (l i : Fin r) (hi : i ≠ l) :
    ¬ (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ∣ ePrime l := by
  classical
  intro hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have heval := congrArg (eval (evalYU (fun _ => 0)
    (Function.update (fun _ => 1) i 0))) hQ
  simp only [map_mul, eval_X, evalYU_uIdx, Function.update_self] at heval
  rw [eval_ePrime] at heval
  have hsum : (∑ k ∈ univ \ {l}, ∏ j ∈ univ \ {k, l}, (Function.update (fun _ => (1 : ℂ)) i 0) j) = 1 := by
    have hterm : ∀ k ∈ univ \ {l}, (∏ j ∈ univ \ {k, l}, (Function.update (fun _ => (1 : ℂ)) i 0) j) =
        if k = i then 1 else 0 := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl]
        apply Finset.prod_eq_one
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
        have hji : j ≠ k := fun hh => hj.2 (Or.inl hh)
        rw [Function.update_of_ne hji]
      · rw [if_neg hki]
        have hkl : k ≠ l := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hk
          exact hk
        have hil : i ≠ l := hi
        apply Finset.prod_eq_zero (i := i)
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
          exact ⟨fun hh => hki hh.symm, fun hh => hil hh⟩
        · rw [Function.update_self]
    rw [Finset.sum_congr rfl hterm]
    have hmem : i ∈ univ \ {l} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact hi
    rw [Finset.sum_eq_single_of_mem i hmem]
    · rw [if_pos rfl]
    · intro k hk hki
      rw [if_neg hki]
  rw [hsum] at heval
  simp at heval

/-- `X_i` does not divide `ePoly`: at `U_i = 0`, the other `U_j = 1`, the value is `1`. -/
theorem not_dvd_ePoly {r : ℕ} (i : Fin r) :
    ¬ (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ∣ ePoly := by
  classical
  intro hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have heval := congrArg (eval (evalYU (fun _ => 0)
    (Function.update (fun _ => 1) i 0))) hQ
  simp only [map_mul, eval_X, evalYU_uIdx, Function.update_self] at heval
  rw [eval_ePoly] at heval
  have hsum : (∑ k : Fin r, ∏ j ∈ univ \ {k}, (Function.update (fun _ => (1 : ℂ)) i 0) j) = 1 := by
    have hterm : ∀ k : Fin r, (∏ j ∈ univ \ {k}, (Function.update (fun _ => (1 : ℂ)) i 0) j) =
        if k = i then 1 else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl]
        apply Finset.prod_eq_one
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
        have hji : j ≠ k := fun hh => hj.2 hh
        rw [Function.update_of_ne hji]
      · rw [if_neg hki]
        apply Finset.prod_eq_zero (i := i)
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
          exact fun hh => hki hh.symm
        · rw [Function.update_self]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [if_pos rfl]
    · intro k _ hki
      rw [if_neg hki]
  rw [hsum] at heval
  simp at heval

/-- A prime variable and a polynomial it does not divide are relatively prime. -/
theorem isRelPrime_X_of_not_dvd {r : ℕ} (i : Fin r) (Q : MvPolynomial (Fin (2 * r)) ℂ)
    (hQ : ¬ (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ∣ Q) :
    IsRelPrime (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) Q := by
  intro d hd1 hd2
  have hprime := prime_X (i := uIdx i) (σ := Fin (2 * r)) (R := ℂ)
  obtain ⟨c, hc⟩ : d ∣ X (uIdx i) := hd1
  have hdvd : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ∣ d * c := ⟨1, by rw [hc]; ring⟩
  rcases hprime.2.2 _ _ hdvd with h | h
  · obtain ⟨u, hu⟩ := h
    obtain ⟨t, ht⟩ := hd2
    obtain ⟨e, he⟩ : X (uIdx i) ∣ Q := ⟨u * t, by rw [ht, hu]; ring⟩
    exact (hQ ⟨e, he⟩).elim
  · obtain ⟨u, hu⟩ := h
    have hXi0 : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := hprime.ne_zero
    have hcancel : d * u = 1 := by
      have heq : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) =
          (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) * (d * u) := by
        conv_lhs => rw [hc, hu]
        ring
      have h2 : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) * 1 =
          (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) * (d * u) := by
        rw [← heq]; ring
      have := mul_left_cancel₀ hXi0 h2
      exact this.symm
    exact ⟨⟨d, u, hcancel, mul_comm u d ▸ hcancel⟩, rfl⟩

theorem isRelPrime_ePoly_ePrime {r : ℕ} (l : Fin r) :
    IsRelPrime (ePoly (r := r)) (ePrime l) := by
  rw [ePoly_eq l]
  have hpi : IsRelPrime (piPrime l) (ePrime l) := by
    rw [piPrime]
    apply IsRelPrime.prod_left
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact isRelPrime_X_of_not_dvd j (ePrime l) (not_dvd_ePrime l j hj.2)
  have hgoal : IsRelPrime (piPrime l + ePrime l * X (uIdx l)) (ePrime l) := by
    intro d hd1 hd2
    have hpi' : d ∣ piPrime l := by
      have hsub : d ∣ (piPrime l + ePrime l * X (uIdx l)) - ePrime l * X (uIdx l) :=
        dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)
      simpa using hsub
    exact hpi hpi' hd2
  have heq : (X (uIdx l) * ePrime l + piPrime l) = piPrime l + ePrime l * X (uIdx l) := by ring
  rw [heq]
  exact hgoal

/-- `prodU` and `ePoly` are relatively prime. -/
theorem isRelPrime_prodU_ePoly {r : ℕ} :
    IsRelPrime (prodU (r := r)) (ePoly (r := r)) := by
  rw [prodU]
  apply IsRelPrime.prod_left
  intro i _
  exact isRelPrime_X_of_not_dvd i (ePoly) (not_dvd_ePoly i)

/-- Existence of the elimination remainder: `ePoly ∣ e'^d * P - R` with `R`
supported away from `U_l`. -/
theorem exists_elim {r : ℕ} (l : Fin r) (P : MvPolynomial (Fin (2 * r)) ℂ) :
    ∃ (d : ℕ) (R : MvPolynomial (Fin (2 * r)) ℂ),
      R ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l} ∧
      (ePoly : MvPolynomial (Fin (2 * r)) ℂ) ∣ ePrime l ^ d * P - R := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_, ?_⟩
    · exact Subalgebra.algebraMap_mem _ _
    · simp
  | add P Q hP hQ =>
    obtain ⟨d₁, R₁, hR₁, h₁⟩ := hP
    obtain ⟨d₂, R₂, hR₂, h₂⟩ := hQ
    refine ⟨d₁ + d₂, ePrime l ^ d₂ * R₁ + ePrime l ^ d₁ * R₂, ?_, ?_⟩
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (ePrime_supported l) _) hR₁)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (ePrime_supported l) _) hR₂)
    · obtain ⟨Q₁, hQ₁⟩ := h₁
      obtain ⟨Q₂, hQ₂⟩ := h₂
      refine ⟨ePrime l ^ d₂ * Q₁ + ePrime l ^ d₁ * Q₂, ?_⟩
      have hexp : ePrime l ^ (d₁ + d₂) * (P + Q) - (ePrime l ^ d₂ * R₁ + ePrime l ^ d₁ * R₂) =
          ePrime l ^ d₂ * (ePrime l ^ d₁ * P - R₁) + ePrime l ^ d₁ * (ePrime l ^ d₂ * Q - R₂) := by
        rw [pow_add]
        ring
      rw [hexp, hQ₁, hQ₂]
      ring
  | mul_X P i hP =>
    obtain ⟨d, R, hR, hd⟩ := hP
    by_cases hi : i = uIdx l
    · subst hi
      refine ⟨d + 1, -piPrime l * R, ?_, ?_⟩
      · have hpi : piPrime l ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l} := by
          rw [mem_supported]
          intro c hc
          rw [piPrime] at hc
          have hc2 := vars_prod (s := univ \ {l}) (f := fun j : Fin r => (X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ)) hc
          simp only [Finset.mem_biUnion, vars_X, Finset.mem_singleton] at hc2
          obtain ⟨j, hj, hcj⟩ := hc2
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
          have hju : uIdx j ≠ uIdx l := fun hh => hj.2 (uIdx_injective hh)
          exact fun hh => hju (hh ▸ hcj.symm)
        have hneg : (-piPrime l * R : MvPolynomial (Fin (2 * r)) ℂ) = -(piPrime l * R) := by ring
        rw [hneg]
        exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ hpi hR)
      · obtain ⟨Q, hQ⟩ := hd
        refine ⟨R + X (uIdx l) * ePrime l * Q, ?_⟩
        have hQ' : ePrime l ^ d * P - R = ePoly * Q := by
          rw [show ePrime l ^ d * P - R = ePoly * Q from by rw [hQ]]
        rw [ePoly_eq l] at hQ' ⊢
        have hcalc : ePrime l ^ (d + 1) * (P * X (uIdx l)) - (-piPrime l * R) =
            (X (uIdx l) * ePrime l + piPrime l) * R +
            (X (uIdx l) * ePrime l) * (ePrime l ^ d * P - R) := by
          ring
        rw [hcalc, hQ']; ring
    · refine ⟨d, R * X i, ?_, ?_⟩
      · have hXi : (X i : MvPolynomial (Fin (2 * r)) ℂ) ∈
            supported ℂ {x : Fin (2 * r) | x ≠ uIdx l} := by
          rw [X_mem_supported]
          exact hi
        exact Subalgebra.mul_mem _ hR hXi
      · obtain ⟨Q, hQ⟩ := hd
        refine ⟨Q * X i, ?_⟩
        have hQ' : ePrime l ^ d * P - R = ePoly * Q := by
          rw [hQ]
        have : ePrime l ^ d * (P * X i) - R * X i = (ePrime l ^ d * P - R) * X i := by ring
        rw [this, hQ']; ring

/-- Scaling a resonant point: if `P` vanishes at points with `U_i = y_i/(2πi ξ_i)`
for scalings `ξ ↦ t ξ_D`, then the univariate polynomial in the scaling
parameter is zero, hence its value at `μ = 1` vanishes. -/
theorem eval_eq_zero_of_resonant {r : ℕ} (P : MvPolynomial (Fin (2 * r)) ℂ)
    (y : Fin r → ℚ) (ξD : Fin r → ℤ)
    (hP : ∀ t : ℕ, 0 < t → eval (evalYU (fun i => (y i : ℂ))
      (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i))) P = 0)
    (μ : ℂ) :
    eval (evalYU (fun i => (y i : ℂ))
      (fun i => μ * (y i : ℂ) / (ξD i : ℂ))) P = 0 := by
  classical
  -- The univariate polynomial obtained by substituting `μ * y_i / ξD_i` for `U_i`.
  let sub : Fin (2 * r) → Polynomial ℂ := fun c =>
    if h : c.val % 2 = 0 then Polynomial.C ((y ⟨c.val / 2, by omega⟩ : ℚ) : ℂ)
    else Polynomial.X * Polynomial.C (((y ⟨c.val / 2, by omega⟩ : ℚ) : ℂ) /
      ((ξD ⟨c.val / 2, by omega⟩ : ℤ) : ℂ))
  set Q : Polynomial ℂ := aeval sub P with hQdef
  have hcomp : ∀ μ : ℂ, Polynomial.eval μ ∘ sub =
      evalYU (fun i => (y i : ℂ)) (fun i => μ * (y i : ℂ) / (ξD i : ℂ)) := by
    intro μ
    funext c
    by_cases hc : c.val % 2 = 0
    · simp only [Function.comp_apply, sub, dif_pos hc]
      rw [Polynomial.eval_C]
      simp only [evalYU, dif_pos hc]
    · simp only [Function.comp_apply, sub, dif_neg hc]
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      simp only [evalYU, dif_neg hc]
      ring
  have hQeval : ∀ μ : ℂ, Polynomial.eval μ Q =
      eval (evalYU (fun i => (y i : ℂ)) (fun i => μ * (y i : ℂ) / (ξD i : ℂ))) P := by
    intro μ
    have hind : ∀ R : MvPolynomial (Fin (2 * r)) ℂ,
        Polynomial.eval μ (aeval sub R) = aeval (Polynomial.eval μ ∘ sub) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp [Polynomial.eval_C]
      | add R₁ R₂ ih₁ ih₂ =>
        have e1 : aeval sub (R₁ + R₂) = aeval sub R₁ + aeval sub R₂ := map_add _ _ _
        have e2 : aeval (Polynomial.eval μ ∘ sub) (R₁ + R₂) =
            aeval (Polynomial.eval μ ∘ sub) R₁ + aeval (Polynomial.eval μ ∘ sub) R₂ := map_add _ _ _
        rw [e1, Polynomial.eval_add, e2, ih₁, ih₂]
      | mul_X R₁ i ih₁ =>
        have e1 : (aeval sub) (R₁ * X i) = (aeval sub) R₁ * (aeval sub) (X i) := map_mul _ _ _
        have e2 : (aeval sub) (X i) = sub i := aeval_X (σ := Fin (2 * r)) (R := ℂ)
          (S₁ := Polynomial ℂ) (f := sub) i
        have e3 : aeval (Polynomial.eval μ ∘ sub) (R₁ * X i) =
            aeval (Polynomial.eval μ ∘ sub) R₁ *
              aeval (Polynomial.eval μ ∘ sub) (X i) := map_mul _ _ _
        have e4 : aeval (Polynomial.eval μ ∘ sub) (X i) =
            (Polynomial.eval μ ∘ sub) i := aeval_X (σ := Fin (2 * r)) (R := ℂ)
          (S₁ := ℂ) (f := Polynomial.eval μ ∘ sub) i
        rw [e1, e2, Polynomial.eval_mul, e3, e4, ih₁]
        rfl
    rw [hQdef, hind P, hcomp μ, aeval_eq_eval]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have h2 : ((2 : ℂ) * Real.pi) ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero h2 Complex.I_ne_zero
  have hinj : Function.Injective
      (fun t : ℕ => (2 * Real.pi * Complex.I * (t : ℂ))⁻¹) := by
    intro a b hab
    simp only at hab
    by_cases ha : a = 0
    · subst ha
      simp only [Nat.cast_zero, mul_zero, inv_zero] at hab
      have hb : (b : ℂ) = 0 := by
        by_contra hbne
        have h2 : (2 * Real.pi * Complex.I * (b : ℂ))⁻¹ ≠ 0 := by
          apply inv_ne_zero
          exact mul_ne_zero hpi (by exact_mod_cast hbne)
        exact h2 hab.symm
      have hb0 : b = 0 := by exact_mod_cast hb
      exact hb0.symm
    · have hb : b ≠ 0 := by
        intro hb
        subst hb
        simp only [Nat.cast_zero, mul_zero, inv_zero] at hab
        have h2 : (2 * Real.pi * Complex.I * (a : ℂ))⁻¹ ≠ 0 := by
          apply inv_ne_zero
          exact mul_ne_zero hpi (by exact_mod_cast ha)
        exact h2 hab
      have h2 := inv_inj.mp hab
      have h5 := mul_left_cancel₀ hpi h2
      have h6 : (a : ℂ) = (b : ℂ) := h5
      have h7 : a = b := by exact_mod_cast h6
      exact h7
  have hsubset : Set.range (fun t : ℕ => (2 * Real.pi * Complex.I * (t : ℂ))⁻¹) ⊆
      {μ : ℂ | Polynomial.IsRoot Q μ} ∪ {0} := by
    rintro μ ⟨t, rfl⟩
    by_cases ht : t = 0
    · subst ht
      simp
    · have ht0 : 0 < t := Nat.pos_of_ne_zero ht
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      left
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def]
      rw [hQeval]
      have hscale : ∀ i : Fin r,
          (2 * Real.pi * Complex.I * (t : ℂ))⁻¹ * (y i : ℂ) / (ξD i : ℂ) =
            (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i) := by
        intro i
        field_simp
      have hev : evalYU (fun i => (y i : ℂ))
          (fun i => (2 * Real.pi * Complex.I * (t : ℂ))⁻¹ * (y i : ℂ) / (ξD i : ℂ)) =
          evalYU (fun i => (y i : ℂ))
            (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i)) := by
        funext c
        by_cases hc : c.val % 2 = 0
        · simp only [evalYU, dif_pos hc]
        · simp only [evalYU, dif_neg hc]
          exact hscale _
      rw [hev]
      exact hP t ht0
  have hroots : Set.Infinite {μ : ℂ | Polynomial.IsRoot Q μ} := by
    have hinf : (Set.range (fun t : ℕ => (2 * Real.pi * Complex.I * (t : ℂ))⁻¹)).Infinite :=
      Set.infinite_range_of_injective hinj
    by_contra hfin
    have hfin' : {μ : ℂ | Polynomial.IsRoot Q μ}.Finite := Set.not_infinite.mp hfin
    have hsub := Set.Finite.subset (Set.finite_union.2 ⟨hfin', Set.finite_singleton 0⟩) hsubset
    exact hinf.not_finite hsub
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hroots
  have := hQeval μ
  rw [hQ0, Polynomial.eval_zero] at this
  exact this.symm

/-- From resonant vanishing to vanishing at a point with `ePoly = 0`:
given rational `y` (strictly antitone, in `(0,1)`), rational `U_j ≠ 0` for
`j ≠ l` with `e'(U) ≠ 0`, and `U_l = -π'/e'`, the value of `P` is zero. -/
theorem eval_eq_zero_at_ePoly {r : ℕ} (l : Fin r)
    (P : MvPolynomial (Fin (2 * r)) ℂ)
    (hP : ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), StrictAnti y → (∀ i, 0 < y i ∧ y i < 1) → (∀ i, ξ i ≠ 0) →
      ∑ i, (ξ i : ℚ) / y i = 0 →
      eval (evalYU (fun i => (y i : ℂ)) (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * ξ i))) P = 0)
    (y : Fin r → ℚ) (hyanti : StrictAnti y) (hy01 : ∀ i, 0 < y i ∧ y i < 1)
    (U : Fin r → ℚ) (hU : ∀ j, j ≠ l → U j ≠ 0)
    (he' : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U j : ℚ) ≠ 0)
    (hUl : U l = -(∏ j ∈ univ \ {l}, U j) / (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U j)) :
    eval (evalYU (fun i => (y i : ℂ)) (fun i => (U i : ℂ))) P = 0 := by
  classical
  -- v_j = 1/U_j for j ≠ l, v_l = -∑_{j≠l} 1/U_j.
  have hpi' : (∏ j ∈ univ \ {l}, U j : ℚ) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact hU j hj.2
  set S : ℚ := ∑ j ∈ univ \ {l}, (U j)⁻¹ with hSdef
  have hSne : S ≠ 0 := by
    have hSeq : S = (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U j) / (∏ j ∈ univ \ {l}, U j) := by
      rw [hSdef, eq_div_iff hpi']
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      have hprod : (∏ j ∈ univ \ {l}, U j) = U i * ∏ j ∈ univ \ {i, l}, U j := by
        have hset : ((univ \ {l}) \ {i} : Finset (Fin r)) = univ \ {i, l} := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, mem_insert, true_and, not_or]
          tauto
        have hmem : i ∈ (univ \ {l} : Finset (Fin r)) := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
          exact hi.2
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem, hset]
      rw [hprod]
      have hUi : U i ≠ 0 := hU i hi.2
      field_simp
    rw [hSeq]
    exact div_ne_zero he' hpi'
  -- v : Fin r → ℚ
  set v : Fin r → ℚ := Function.update (fun j => (U j)⁻¹) l (-S) with hvdef
  have hv : ∀ j, v j ≠ 0 := by
    intro j
    by_cases hjl : j = l
    · subst hjl
      rw [hvdef, Function.update_self]
      exact neg_ne_zero.mpr hSne
    · rw [hvdef, Function.update_of_ne hjl]
      exact inv_ne_zero (hU j hjl)
  have hvsum : ∑ j, v j = 0 := by
    have hsplit : ∑ j : Fin r, v j = v l + ∑ j ∈ univ \ {l}, v j := by
      have h := Finset.add_sum_erase univ v (mem_univ l)
      have hset : (univ \ {l} : Finset (Fin r)) = univ.erase l :=
        Finset.sdiff_singleton_eq_erase l univ
      rw [hset]
      exact h.symm
    rw [hsplit]
    have hvl : v l = -S := by rw [hvdef, Function.update_self]
    rw [hvl]
    have hrest : ∑ j ∈ univ \ {l}, v j = S := by
      rw [hSdef]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
      rw [hvdef, Function.update_of_ne hj.2]
    rw [hrest, neg_add_cancel]
  -- D: common denominator, product of all denominators of v_i and y_i.
  classical
  set D : ℕ := ∏ i : Fin r, (v i).den * (y i).den with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    apply Finset.prod_pos
    intro i _
    exact Nat.mul_pos (v i).den_pos (y i).den_pos
  have hDint : ∀ i : Fin r, ∃ k : ℤ, (D : ℚ) * v i * y i = k := by
    intro i
    have hden_i : (v i).den ∣ D := by
      rw [hDdef]
      exact dvd_mul_right _ _ |>.trans
        (Finset.dvd_prod_of_mem (fun j => (v j).den * (y j).den) (mem_univ i))
    have hden_y : (y i).den ∣ D := by
      rw [hDdef]
      exact dvd_mul_left _ _ |>.trans
        (Finset.dvd_prod_of_mem (fun j => (v j).den * (y j).den) (mem_univ i))
    obtain ⟨rest, hrest⟩ : (v i).den * (y i).den ∣ D := by
      rw [hDdef]
      exact Finset.dvd_prod_of_mem (fun j => (v j).den * (y j).den) (mem_univ i)
    refine ⟨(rest : ℤ) * (v i).num * (y i).num, ?_⟩
    have hv_eq : (v i : ℚ) = ((v i).num : ℚ) / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
    have hy_eq : (y i : ℚ) = ((y i).num : ℚ) / ((y i).den : ℚ) := (Rat.num_div_den (y i)).symm
    have hD_eq : (D : ℚ) = ((v i).den : ℚ) * ((y i).den : ℚ) * (rest : ℚ) := by
      rw [hrest]; push_cast; ring
    have hdenne : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    have hdenne2 : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast (y i).den_ne_zero
    have step1 : (D : ℚ) * v i * y i =
        (D : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) *
          (((y i).num : ℚ) / ((y i).den : ℚ)) := by
      conv_lhs => rw [hv_eq, hy_eq]
    rw [step1, hD_eq]
    field_simp
    push_cast
    ring
  choose ξD hξD using hDint
  -- ξ_t i = t * ξD i; resonant vanishing applies.
  have hscale : ∀ t : ℕ, 0 < t → eval (evalYU (fun i => (y i : ℂ))
      (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i))) P = 0 := by
    intro t ht
    have hξ0 : ∀ i, (t : ℤ) * ξD i ≠ 0 := by
      intro i
      apply mul_ne_zero
      · exact_mod_cast (Nat.pos_iff_ne_zero.mp ht)
      · have hvi : v i ≠ 0 := hv i
        have hyi : y i ≠ 0 := ne_of_gt (hy01 i).1
        intro hxi
        have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
        have h1 : v i * y i = 0 := by
          have h := hξD i
          have h2 : (ξD i : ℚ) = 0 := by exact_mod_cast hxi
          rw [h2] at h
          have h3 : (D : ℚ) * (v i * y i) = 0 := by
            calc (D : ℚ) * (v i * y i) = (D : ℚ) * v i * y i := by ring
              _ = ((0 : ℤ) : ℚ) := h
              _ = 0 := by simp
          exact (mul_eq_zero.mp h3).resolve_left hDne
        exact (mul_ne_zero hvi hyi) h1
    have hsum0 : ∑ i, ((fun j => (t : ℤ) * ξD j) i : ℚ) / y i = 0 := by
      have hterm : ∀ i : Fin r, ((fun j => (t : ℤ) * ξD j) i : ℚ) / y i = (t : ℚ) * (D : ℚ) * v i := by
        intro i
        have hyi : y i ≠ 0 := ne_of_gt (hy01 i).1
        have h := hξD i
        have h2 : (D : ℚ) * v i * y i = (ξD i : ℚ) := h
        have hcast : (((t : ℤ) * ξD i : ℤ) : ℚ) = (t : ℚ) * (ξD i : ℚ) := by push_cast; ring
        have hbeta : ((fun j => (t : ℤ) * ξD j) i : ℚ) = (((t : ℤ) * ξD i : ℤ) : ℚ) := rfl
        rw [hbeta, hcast]
        field_simp
        have h3 : (ξD i : ℚ) = (D : ℚ) * v i * y i := h2.symm
        rw [h3]
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [← Finset.mul_sum]
      have : (∑ i : Fin r, v i) = 0 := hvsum
      rw [this, mul_zero]
    have hcast : ∀ i, ((t : ℤ) * ξD i : ℂ) = (t : ℂ) * ξD i := by
      intro i
      push_cast
      ring
    have hev : evalYU (fun i => (y i : ℂ))
        (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i)) =
        evalYU (fun i => (y i : ℂ))
          (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * ((t : ℤ) * ξD i : ℂ))) := by
      funext c
      by_cases hc : c.val % 2 = 0
      · simp only [evalYU, dif_pos hc]
      · simp only [evalYU, dif_neg hc]
        have hidx : (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) =
            ⟨c.val / 2, by omega⟩ := rfl
        rw [hidx] at *
        have hcast' := hcast ⟨c.val / 2, by have := c.isLt; omega⟩
        rw [hcast']
        congr 1
        push_cast
        ring
    set ξt : Fin r → ℤ := fun i => (t : ℤ) * ξD i with hξtdef
    have hres_t : eval (evalYU (fun i => (y i : ℂ))
        (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (ξt i : ℂ)))) P = 0 :=
      hP y ξt hyanti hy01 (fun i => hξ0 i) hsum0
    have hev2 : evalYU (fun i => (y i : ℂ))
        (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (ξt i : ℂ))) =
        evalYU (fun i => (y i : ℂ))
          (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * (t : ℂ) * ξD i)) := by
      funext c
      by_cases hc : c.val % 2 = 0
      · simp only [evalYU, dif_pos hc]
      · simp only [evalYU, dif_neg hc]
        have hidx : (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) =
            ⟨c.val / 2, by omega⟩ := rfl
        rw [hidx]
        have hcast' := hcast ⟨c.val / 2, by have := c.isLt; omega⟩
        have hξtc : (ξt ⟨c.val / 2, by have := c.isLt; omega⟩ : ℂ) =
            ((t : ℤ) * ξD ⟨c.val / 2, by have := c.isLt; omega⟩ : ℂ) := by
          simp only [hξtdef]
          push_cast
          ring
        rw [hξtc, hcast']
        congr 1
        push_cast
        ring
    rw [hev2] at hres_t
    exact hres_t
  -- U_i = μ * y_i / ξD_i with μ = D (as a complex number): for i ≠ l,
  -- ξD_i = D * y_i / U_i; for i = l this encodes U_l = -π'/e'.
  have hres := eval_eq_zero_of_resonant P y ξD hscale (D : ℂ)
  have hUeq : ∀ i : Fin r, (U i : ℂ) = (D : ℂ) * (y i : ℂ) / (ξD i : ℂ) := by
    intro i
    have hξ : (ξD i : ℚ) = (D : ℚ) * v i * y i := (hξD i).symm
    have hyne : (y i : ℚ) ≠ 0 := ne_of_gt (hy01 i).1
    have hξC : (ξD i : ℂ) = (D : ℂ) * (v i : ℂ) * (y i : ℂ) := by
      have h := congrArg (fun q : ℚ => (q : ℂ)) hξ
      push_cast at h
      exact h
    have hyC : ((y i : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hyne
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    by_cases hil : i = l
    · subst hil
      have hvl : v i = -S := by rw [hvdef, Function.update_self]
      have hSeq : S = (∑ k ∈ univ \ {i}, ∏ j ∈ univ \ {k, i}, U j) /
          (∏ j ∈ univ \ {i}, U j) := by
        rw [hSdef, eq_div_iff hpi']
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
        have hprod : (∏ j ∈ univ \ {i}, U j) = U k * ∏ j ∈ univ \ {k, i}, U j := by
          have hset : ((univ \ {i}) \ {k} : Finset (Fin r)) = univ \ {k, i} := by
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, mem_insert, true_and, not_or]
            tauto
          have hmem : k ∈ (univ \ {i} : Finset (Fin r)) := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
            exact hk.2
          rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem, hset]
        rw [hprod]
        have hUk : U k ≠ 0 := hU k hk.2
        field_simp
      have hUlC : ((U i : ℚ) : ℂ) =
          -((∏ j ∈ univ \ {i}, U j : ℚ) : ℂ) /
            ((∑ k ∈ univ \ {i}, ∏ j ∈ univ \ {k, i}, U j : ℚ) : ℂ) := by
        rw [hUl]; push_cast; ring
      have hvC : (v i : ℂ) = -(S : ℂ) := by
        have h := congrArg (fun q : ℚ => (q : ℂ)) hvl
        push_cast at h
        exact h
      have hSC2 : (S : ℂ) = ((∑ k ∈ univ \ {i}, ∏ j ∈ univ \ {k, i}, U j : ℚ) : ℂ) /
          ((∏ j ∈ univ \ {i}, U j : ℚ) : ℂ) := by
        have h := congrArg (fun q : ℚ => (q : ℂ)) hSeq
        push_cast at h ⊢
        exact h
      rw [hξC, hvC, hSC2, hUlC]
      have hpiC : ((∏ j ∈ univ \ {i}, U j : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hpi'
      have heC : ((∑ k ∈ univ \ {i}, ∏ j ∈ univ \ {k, i}, U j : ℚ) : ℂ) ≠ 0 := by
        exact_mod_cast he'
      field_simp
    · have hvi : v i = (U i)⁻¹ := by
        rw [hvdef, Function.update_of_ne hil]
      have hvC : (v i : ℂ) = ((U i : ℚ) : ℂ)⁻¹ := by
        have h := congrArg (fun q : ℚ => (q : ℂ)) hvi
        push_cast at h
        exact h
      have hUi : ((U i : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hU i hil
      rw [hξC, hvC]
      field_simp
  have hev : evalYU (fun i => (y i : ℂ)) (fun i => (U i : ℂ)) =
      evalYU (fun i => (y i : ℂ)) (fun i => (D : ℂ) * (y i : ℂ) / (ξD i : ℂ)) := by
    funext c
    by_cases hc : c.val % 2 = 0
    · simp only [evalYU, dif_pos hc]
    · simp only [evalYU, dif_neg hc]
      exact hUeq _
  rw [hev]
  exact hres

/-- The remainder `R * e' * π'` vanishes on a product of infinite sets, hence
`R = 0`. -/
theorem remainder_eq_zero {r : ℕ} (hr : 2 ≤ r) (l : Fin r)
    (P R : MvPolynomial (Fin (2 * r)) ℂ) (d : ℕ)
    (hR : R ∈ supported ℂ {x : Fin (2 * r) | x ≠ uIdx l})
    (hdvd : (ePoly : MvPolynomial (Fin (2 * r)) ℂ) ∣ ePrime l ^ d * P - R)
    (hP : ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), StrictAnti y → (∀ i, 0 < y i ∧ y i < 1) → (∀ i, ξ i ≠ 0) →
      ∑ i, (ξ i : ℚ) / y i = 0 →
      eval (evalYU (fun i => (y i : ℂ)) (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * ξ i))) P = 0) :
    R = 0 := by
  classical
  -- y-intervals: y_i ∈ ((r-1-i)*h, (r-i)*h) with h = 1/(r+1), as complex numbers
  -- from rationals in those intervals; U_j arbitrary rationals ≠ 0 (j ≠ l), U_l arbitrary.
  -- Define the box sets s : Fin (2*r) → Set ℂ.
  set h : ℚ := 1 / (r + 1 : ℚ) with hhdef
  have hhpos : 0 < h := by rw [hhdef]; positivity
  let sU : Fin r → Set ℂ := fun j =>
    if j = l then Set.univ else (fun q : ℚ => (q : ℂ)) '' {q : ℚ | q ≠ 0}
  let sy : Fin r → Set ℂ := fun i =>
    (fun q : ℚ => (q : ℂ)) '' {q : ℚ |
      (r - 1 - i.val : ℚ) * h < q ∧ q < (r - i.val : ℚ) * h}
  let s : Fin (2 * r) → Set ℂ := fun c =>
    if hc : c.val % 2 = 0 then sy ⟨c.val / 2, by have := c.isLt; omega⟩
    else sU ⟨c.val / 2, by have := c.isLt; omega⟩
  have hcastinj : Function.Injective (fun q : ℚ => (q : ℂ)) := by
    intro a b hab
    have h : (a : ℂ) = (b : ℂ) := hab
    exact_mod_cast h
  have hsUinf : ∀ j, (sU j).Infinite := by
    intro j
    by_cases hjl : j = l
    · subst hjl
      simp only [sU, if_pos rfl]
      exact Set.infinite_univ
    · simp only [sU, if_neg hjl]
      have hsrc : {q : ℚ | q ≠ 0}.Infinite := by
        have h1 : ({q : ℚ | q ≠ 0} : Set ℚ) = Set.univ \ {0} := by
          ext q
          simp
        rw [h1]
        exact Set.Infinite.diff (Set.infinite_univ) (Set.finite_singleton 0)
      exact (Set.infinite_image_iff hcastinj.injOn).mpr hsrc
  have hsyinf : ∀ i, (sy i).Infinite := by
    intro i
    simp only [sy]
    have hlt : (r - 1 - i.val : ℚ) * h < (r - i.val : ℚ) * h := by
      have h1 : ((r - 1 - i.val : ℕ) : ℚ) = (r : ℚ) - 1 - i.val := by
        rw [Nat.cast_sub (show i.val ≤ r - 1 by omega),
          Nat.cast_sub (show 1 ≤ r by omega)]
        simp
      have h2 : ((r - i.val : ℕ) : ℚ) = (r : ℚ) - i.val := by
        rw [Nat.cast_sub (show i.val ≤ r by omega)]
      have hgap : (r - 1 - i.val : ℚ) < (r - i.val : ℚ) := by
        have e1 : (r - 1 - i.val : ℚ) = ((r - 1 - i.val : ℕ) : ℚ) := by
          rw [h1]
        have e2 : (r - i.val : ℚ) = ((r - i.val : ℕ) : ℚ) := by
          rw [h2]
        rw [e1, e2, h1, h2]
        linarith
      exact mul_lt_mul_of_pos_right hgap hhpos
    have himg : ((fun q : ℚ => (q : ℂ)) '' {q : ℚ |
        (r - 1 - i.val : ℚ) * h < q ∧ q < (r - i.val : ℚ) * h}).Infinite := by
      apply (Set.infinite_image_iff hcastinj.injOn).mpr
      have hseteq : {q : ℚ | (r - 1 - i.val : ℚ) * h < q ∧ q < (r - i.val : ℚ) * h} =
          Set.Ioo ((r - 1 - i.val : ℚ) * h) ((r - i.val : ℚ) * h) := rfl
      rw [hseteq]
      exact Set.Ioo_infinite hlt
    exact himg
  have hsinf : ∀ c, (s c).Infinite := by
    intro c
    by_cases hc : c.val % 2 = 0
    · simp only [s, dif_pos hc]
      exact hsyinf _
    · simp only [s, dif_neg hc]
      exact hsUinf _
  -- Key vanishing: for x in the box, eval x (R * e' * π') = 0.
  have hvan : ∀ x ∈ Set.pi Set.univ s,
      eval x (R * ePrime l * piPrime l) = 0 := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hx
    -- Extract y, U from x.
    set yC : Fin r → ℂ := fun i => x (yIdx i) with hyCdef
    set UC : Fin r → ℂ := fun i => x (uIdx i) with hUCdef
    have hx_eq : x = evalYU yC UC := by
      funext c
      by_cases hc : c.val % 2 = 0
      · simp only [evalYU, dif_pos hc]
        have hyIdx : yIdx (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) = c := by
          apply Fin.ext
          show 2 * (c.val / 2) = c.val
          omega
        have hgoal : x c = yC ⟨c.val / 2, by have := c.isLt; omega⟩ := by
          rw [hyCdef]
          congr 1
          exact hyIdx.symm
        exact hgoal
      · simp only [evalYU, dif_neg hc]
        have huIdx : uIdx (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) = c := by
          apply Fin.ext
          show 2 * (c.val / 2) + 1 = c.val
          omega
        have hgoal : x c = UC ⟨c.val / 2, by have := c.isLt; omega⟩ := by
          rw [hUCdef]
          congr 1
          exact huIdx.symm
        exact hgoal
    -- yC i are rationals in the intervals; UC j rationals ≠ 0 for j ≠ l.
    have hyrat : ∀ i, ∃ q : ℚ, yC i = (q : ℂ) ∧
        (r - 1 - i.val : ℚ) * h < q ∧ q < (r - i.val : ℚ) * h ∧ 0 < q ∧ q < 1 := by
      intro i
      have hmem := hx (yIdx i)
      have hpar : (yIdx i).val % 2 = 0 := by simp [yIdx_val]
      simp only [s, dif_pos hpar] at hmem
      have hidx : (⟨(yIdx i).val / 2, by have := i.isLt; omega⟩ : Fin r) = i := by
        apply Fin.ext
        simp [yIdx_val]
      rw [hidx] at hmem
      obtain ⟨q, hq, hqq⟩ := hmem
      simp only [Set.mem_setOf_eq] at hq
      refine ⟨q, ?_, hq.1, hq.2, ?_, ?_⟩
      · rw [hyCdef]
        exact hqq.symm
      · have hi_lt : i.val < r := i.isLt
        have hnonneg : (0 : ℚ) ≤ (r - 1 - i.val : ℚ) * h := by
          rw [hhdef]
          have h1 : (0 : ℚ) ≤ ((r - 1 - i.val : ℕ) : ℚ) := by positivity
          have h2 : (0 : ℚ) ≤ 1 / ((r : ℚ) + 1) := by positivity
          have h3 : ((r - 1 - i.val : ℕ) : ℚ) = (r - 1 - i.val : ℚ) := by
            rw [Nat.cast_sub (show i.val ≤ r - 1 by omega),
              Nat.cast_sub (show 1 ≤ r by omega)]
            push_cast
            ring
          rw [h3] at h1
          exact mul_nonneg h1 h2
        linarith [hq.1, hnonneg]
      · have hi_lt : i.val < r := i.isLt
        have hcast2 : ((r - i.val : ℕ) : ℚ) = (r : ℚ) - i.val := by
          rw [Nat.cast_sub (by omega : i.val ≤ r)]
        have hupper : (r - i.val : ℚ) * h ≤ 1 := by
          have h5 : (r - i.val : ℚ) * h = ((r : ℚ) - i.val) / ((r : ℚ) + 1) := by
            rw [hhdef, ← hcast2]
            rw [mul_one_div]
          rw [h5]
          rw [div_le_one (by positivity)]
          have h4 : (i.val : ℚ) ≤ (r : ℚ) := by exact_mod_cast le_of_lt hi_lt
          linarith
        linarith [hq.2, hupper]
    -- choose rational representatives
    choose yQ hyQ using hyrat
    have hyanti : StrictAnti yQ := by
      intro a b hab
      have h1low : (r - 1 - a.val : ℚ) * h < yQ a := (hyQ a).2.1
      have h2up : yQ b < (r - b.val : ℚ) * h := (hyQ b).2.2.1
      have habv : a.val < b.val := by exact hab
      have hle : (r - b.val : ℚ) ≤ (r - 1 - a.val : ℚ) := by
        have h1 : ((a.val : ℚ)) < (b.val : ℚ) := by exact_mod_cast habv
        have hcast1 : ((r - 1 - a.val : ℕ) : ℚ) = (r : ℚ) - 1 - a.val := by
          rw [Nat.cast_sub (show a.val ≤ r - 1 by omega),
            Nat.cast_sub (show 1 ≤ r by omega)]
          simp
        have hcast2 : ((r - b.val : ℕ) : ℚ) = (r : ℚ) - b.val := by
          rw [Nat.cast_sub (show b.val ≤ r by omega)]
        have e1 : ((r - 1 - a.val : ℕ) : ℚ) = (r - 1 - a.val : ℚ) := by
          rw [hcast1]
        have e2 : ((r - b.val : ℕ) : ℚ) = (r - b.val : ℚ) := by
          rw [hcast2]
        have hle_nat : (r - b.val : ℕ) ≤ (r - 1 - a.val : ℕ) := by omega
        have hle_cast : ((r - b.val : ℕ) : ℚ) ≤ ((r - 1 - a.val : ℕ) : ℚ) := by
          exact_mod_cast hle_nat
        rw [e1, e2] at hle_cast
        exact hle_cast
      have hmid : (r - b.val : ℚ) * h ≤ (r - 1 - a.val : ℚ) * h :=
        mul_le_mul_of_nonneg_right hle (le_of_lt hhpos)
      linarith [h1low, h2up, hmid]
    have hy01 : ∀ i, 0 < yQ i ∧ yQ i < 1 := fun i => ⟨(hyQ i).2.2.2.1, (hyQ i).2.2.2.2⟩
    have hyQspec : ∀ i, (r - 1 - i.val : ℚ) * h < yQ i ∧ yQ i < (r - i.val : ℚ) * h :=
      fun i => ⟨(hyQ i).2.1, (hyQ i).2.2.1⟩
    have hyCeq : ∀ i, yC i = (yQ i : ℂ) := fun i => (hyQ i).1
    -- U representatives for j ≠ l
    have hUrat : ∀ j, j ≠ l → ∃ q : ℚ, UC j = (q : ℂ) ∧ q ≠ 0 := by
      intro j hjl
      have hmem := hx (uIdx j)
      have hpar : (uIdx j).val % 2 ≠ 0 := by
        show (2 * j.val + 1) % 2 ≠ 0
        omega
      simp only [s, dif_neg hpar] at hmem
      have hidx : (⟨(uIdx j).val / 2, by have := j.isLt; omega⟩ : Fin r) = j := by
        apply Fin.ext
        show (2 * j.val + 1) / 2 = j.val
        omega
      rw [hidx] at hmem
      simp only [sU, if_neg hjl] at hmem
      obtain ⟨q, hq, hqq⟩ := hmem
      refine ⟨q, ?_, hq⟩
      rw [hUCdef]
      exact hqq.symm
    -- Cases on e'(UC) and pi'(UC)
    have hcase : eval x (R * ePrime l * piPrime l) = 0 := by
      by_cases he'0 : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, UC j) = 0
      · have hev : eval x (ePrime l) = 0 := by
          rw [hx_eq, eval_ePrime]
          exact he'0
        simp only [map_mul, hev, zero_mul, mul_zero]
      · by_cases hpi0 : (∏ j ∈ univ \ {l}, UC j) = 0
        · have hev : eval x (piPrime l) = 0 := by
            rw [hx_eq, eval_piPrime]
            exact hpi0
          simp only [map_mul, hev, mul_zero]
        · -- generic case: U_j (j≠l) are nonzero rationals, e'(U) ≠ 0.
          choose U0 hU0 using hUrat
          -- Extend U0 to a total rational function by 1 at l, then overwrite l.
          set Utmp : Fin r → ℚ := fun j => if hjl : j = l then 1 else U0 j hjl with hUtmpdef
          have hUtmp_eq : ∀ j (hjl : j ≠ l), Utmp j = U0 j hjl := by
            intro j hjl
            rw [hUtmpdef]
            simp only [dif_neg hjl]
          have hUtmp_ne : ∀ j, j ≠ l → Utmp j ≠ 0 := by
            intro j hjl
            rw [hUtmp_eq j hjl]
            exact (hU0 j hjl).2
          have hUCeq : ∀ j, j ≠ l → UC j = (Utmp j : ℂ) := by
            intro j hjl
            rw [hUtmp_eq j hjl]
            exact (hU0 j hjl).1
          -- e' over Utmp (as rationals) is nonzero, since it equals e'(UC) casted.
          have he'Qne : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j : ℚ) ≠ 0 := by
            intro h0
            apply he'0
            have hcast : ((∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j : ℚ) : ℂ) = 0 := by
              rw [h0]; simp
            push_cast at hcast
            have hprod_eq : ∀ i ∈ univ \ {l}, (∀ j ∈ univ \ {i, l}, (Utmp j : ℂ) = UC j) := by
              intro i hi j hj
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
              have hjl : j ≠ l := fun hh => hj.2 (Or.inr hh)
              exact (hUCeq j hjl).symm
            have hsum_eq : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, (Utmp j : ℂ)) =
                ∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, UC j := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.prod_congr rfl
              intro j hj
              exact hprod_eq i hi j hj
            rw [hsum_eq] at hcast
            exact hcast
          -- Define U' with U'_l = -pi'/e'.
          set pi'Q : ℚ := ∏ j ∈ univ \ {l}, Utmp j with hpi'def
          set e'Q : ℚ := ∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j with he'def
          set U' : Fin r → ℚ := Function.update Utmp l (-pi'Q / e'Q) with hU'def
          have hU'ne : ∀ j, j ≠ l → U' j ≠ 0 := by
            intro j hjl
            rw [hU'def, Function.update_of_ne hjl]
            exact hUtmp_ne j hjl
          have hU'l : U' l = -pi'Q / e'Q := by
            rw [hU'def, Function.update_self]
          have he'Qne' : e'Q ≠ 0 := he'Qne
          have hpi'Qne : pi'Q ≠ 0 := by
            rw [hpi'def]
            apply Finset.prod_ne_zero_iff.mpr
            intro j hj
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
            exact hUtmp_ne j hj.2
          -- Apply eval_eq_zero_at_ePoly at yQ, U'.
          have he'U'ne : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U' j : ℚ) ≠ 0 := by
            have heq : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U' j : ℚ) = e'Q := by
              rw [he'def]
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.prod_congr rfl
              intro j hj
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
              have hjl : j ≠ l := fun hh => hj.2 (Or.inr hh)
              rw [hU'def, Function.update_of_ne hjl]
            rw [heq]
            exact he'Qne'
          have hP0 : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) P = 0 := by
            have hUl_eq : U' l = -(∏ j ∈ univ \ {l}, U' j) /
                (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, U' j) := by
              rw [hU'l, hpi'def, he'def]
              congr 1
              · congr 1
                apply Finset.prod_congr rfl
                intro j hj
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
                rw [hU'def, Function.update_of_ne hj.2]
              · apply Finset.sum_congr rfl
                intro i hi
                apply Finset.prod_congr rfl
                intro j hj
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
                have hjl : j ≠ l := fun hh => hj.2 (Or.inr hh)
                rw [hU'def, Function.update_of_ne hjl]
            have h := eval_eq_zero_at_ePoly l P hP yQ hyanti hy01 U' hU'ne he'U'ne hUl_eq
            exact h
          -- Also ePoly vanishes there, so e'^d * P - R vanishes; R is supported.
          have hPR : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ)))
              (ePrime l ^ d * P - R) = 0 := by
            obtain ⟨Q, hQ⟩ := hdvd
            have hev : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) (ePoly) = 0 := by
              rw [ePoly_eq l, map_add, map_mul, eval_ePrime, eval_piPrime, eval_X, evalYU_uIdx]
              -- goal here: (U' l) * e' + pi' = 0, proved by the field_simp below
              have hUlC : (U' l : ℂ) = -((∏ j ∈ univ \ {l}, Utmp j : ℚ) : ℂ) /
                  ((∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j : ℚ) : ℂ) := by
                have h : ((U' l : ℚ) : ℂ) = -((pi'Q : ℚ) : ℂ) / ((e'Q : ℚ) : ℂ) := by
                  have hc := congrArg (fun q : ℚ => (q : ℂ)) hU'l
                  push_cast at hc
                  exact hc
                rw [h, hpi'def, he'def]
              have hpiC : ((∏ j ∈ univ \ {l}, Utmp j : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hpi'Qne
              have heC : ((∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j : ℚ) : ℂ) ≠ 0 := by
                exact_mod_cast he'Qne'
              have hsumC : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, (U' j : ℂ)) =
                  ((∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, Utmp j : ℚ) : ℂ) := by
                push_cast
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.prod_congr rfl
                intro j hj
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
                have hjl : j ≠ l := fun hh => hj.2 (Or.inr hh)
                rw [hU'def, Function.update_of_ne hjl]
              have hprodC : (∏ j ∈ univ \ {l}, (U' j : ℂ)) =
                  ((∏ j ∈ univ \ {l}, Utmp j : ℚ) : ℂ) := by
                push_cast
                apply Finset.prod_congr rfl
                intro j hj
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
                rw [hU'def, Function.update_of_ne hj.2]
              rw [hUlC, hsumC, hprodC]
              field_simp
              simp
            rw [hQ]
            simp only [map_mul, hev, zero_mul]
          have hPR2 : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ)))
              (ePrime l ^ d * P) - eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) R = 0 := by
            rw [map_sub] at hPR
            exact hPR
          have hRval : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) R =
              eval x R := by
            have h1 : evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ)) =
                evalYU yC (Function.update UC l (U' l : ℂ)) := by
              funext c
              by_cases hc : c.val % 2 = 0
              · simp only [evalYU, dif_pos hc]
                have hidx : (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) =
                    ⟨c.val / 2, by omega⟩ := rfl
                rw [hidx]
                exact (hyCeq ⟨c.val / 2, by have := c.isLt; omega⟩).symm
              · simp only [evalYU, dif_neg hc]
                by_cases hcl : (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) = l
                · have hidxl : (⟨c.val / 2, by have := c.isLt; omega⟩ : Fin r) = l := hcl
                  rw [hidxl, Function.update_self]
                · have h1c : Function.update UC l (U' l : ℂ)
                      ⟨c.val / 2, by have := c.isLt; omega⟩ =
                      UC ⟨c.val / 2, by have := c.isLt; omega⟩ :=
                    Function.update_of_ne hcl _ _
                  rw [h1c]
                  have hUCeq' : (U' ⟨c.val / 2, by have := c.isLt; omega⟩ : ℂ) =
                      UC ⟨c.val / 2, by have := c.isLt; omega⟩ := by
                    have h1u : (U' ⟨c.val / 2, by have := c.isLt; omega⟩ : ℂ) =
                        ((Utmp ⟨c.val / 2, by have := c.isLt; omega⟩ : ℚ) : ℂ) := by
                      rw [hU'def, Function.update_of_ne hcl]
                    rw [h1u]
                    exact (hUCeq ⟨c.val / 2, by have := c.isLt; omega⟩ hcl).symm
                  exact hUCeq'
            rw [h1, hx_eq]
            exact evalYU_supported_eq l R hR yC UC (U' l : ℂ)
          have hPR3 : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ)))
              (ePrime l ^ d * P) = 0 := by
            have h1 : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ)))
                (ePrime l ^ d * P) =
                eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) (ePrime l) ^ d *
                  eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) P := by
              rw [map_mul, map_pow]
            rw [h1, hP0, mul_zero]
          have hRx : eval x R = 0 := by
            have h1 : eval (evalYU (fun i => (yQ i : ℂ)) (fun i => (U' i : ℂ))) R = 0 := by
              have h := hPR2
              rw [hPR3] at h
              simp only [zero_sub] at h
              exact neg_eq_zero.mp h
            rw [hRval] at h1
            exact h1
          simp only [map_mul, hRx, zero_mul, mul_zero]
    exact hcase
  -- funext
  have hfun : R * ePrime l * piPrime l = 0 := by
    have h := MvPolynomial.funext_set (p := R * ePrime l * piPrime l) (q := 0) s hsinf
      (fun x hx => by
        have hv := hvan x hx
        simp only [map_zero] at hv ⊢
        exact hv)
    exact h
  have he'ne : ePrime l ≠ 0 := by
    intro h0
    have hev := congrArg (eval (evalYU (fun _ => 0) (fun _ => 1))) h0
    simp only [map_zero] at hev
    rw [eval_ePrime] at hev
    have hcard : (univ \ {l} : Finset (Fin r)).card = r - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp
    have hsum : (∑ i ∈ univ \ {l}, ∏ j ∈ univ \ {i, l}, (1 : ℂ)) = ((r - 1 : ℕ) : ℂ) := by
      simp only [Finset.prod_const_one]
      rw [Finset.sum_const, hcard]
      simp
    rw [hsum] at hev
    have hr1 : ((r - 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (by omega : 0 < r - 1))
    have hev2 : ((r - 1 : ℕ) : ℂ) = 0 := by
      have hcast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ r by omega)]
        simp
      rw [hcast] at hev ⊢
      exact hev
    exact hr1 hev2
  have hpine : piPrime l ≠ 0 := by
    rw [piPrime]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact X_ne_zero (uIdx j)
  rcases mul_eq_zero.mp hfun with h1 | h1
  · rcases mul_eq_zero.mp h1 with hR0 | he0
    · exact hR0
    · exact absurd he0 he'ne
  · exact absurd h1 hpine

theorem prodU_mul_ePoly_dvd {r : ℕ} (hr : 2 ≤ r) (P : MvPolynomial (Fin (2 * r)) ℂ) (hU : prodU ∣ P)
    (hP : ∀ (y : Fin r → ℚ) (ξ : Fin r → ℤ), StrictAnti y → (∀ i, 0 < y i ∧ y i < 1) → (∀ i, ξ i ≠ 0) →
      ∑ i, (ξ i : ℚ) / y i = 0 →
      eval (evalYU (fun i => (y i : ℂ)) (fun i => (y i : ℂ) / (2 * Real.pi * Complex.I * ξ i))) P = 0) :
    prodU * ePoly ∣ P := by
  classical
  -- Choose l = last index.
  obtain ⟨l, hl⟩ : ∃ l : Fin r, ∀ j : Fin r, j ≠ l → j.val < l.val := by
    refine ⟨⟨r - 1, by omega⟩, ?_⟩
    intro j hj
    have hjlt : j.val < r := j.isLt
    have hne : j.val ≠ r - 1 := by
      intro hh
      apply hj
      apply Fin.ext
      exact hh
    have h1 : j.val < r - 1 ∨ j.val = r - 1 := by omega
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 hne
  obtain ⟨d, R, hRsupp, hdvd⟩ := exists_elim l P
  have hR0 : R = 0 := remainder_eq_zero hr l P R d hRsupp hdvd hP
  have hdvd2 : (ePoly : MvPolynomial (Fin (2 * r)) ℂ) ∣ ePrime l ^ d * P := by
    rw [hR0] at hdvd
    simpa using hdvd
  have hrel : IsRelPrime (ePoly (r := r)) (ePrime l ^ d) :=
    (isRelPrime_ePoly_ePrime l).pow_right
  have hdvd3 : (ePoly : MvPolynomial (Fin (2 * r)) ℂ) ∣ P * ePrime l ^ d := by
    obtain ⟨Q, hQ⟩ := hdvd2
    refine ⟨Q, ?_⟩
    calc P * ePrime l ^ d = ePrime l ^ d * P := by ring
      _ = ePoly * Q := hQ
  have heP : (ePoly : MvPolynomial (Fin (2 * r)) ℂ) ∣ P :=
    hrel.dvd_of_dvd_mul_right hdvd3
  exact (isRelPrime_prodU_ePoly).mul_dvd hU heP

end

end LehmerPi
