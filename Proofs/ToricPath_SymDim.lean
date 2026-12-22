import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Dimension of the space of symmetric combinations of `d ↦ C(d-1,e) C(n-d,k-1-e)`.
Centre the variable at `c = (n-1)/2`. A symmetric polynomial is `R((X-c)^2)`; the combinations are exactly the
polynomials of degree `< k` vanishing at `n-1` and `n`, so `R` has degree `< (k+1)/2` and vanishes at two points. -/

open Polynomial

namespace ToricPromotionPath

/-- Evaluation at two points on polynomials of degree `< m`. -/
noncomputable def evalPair (m : ℕ) (a b : ℚ) : degreeLT ℚ m →ₗ[ℚ] ℚ × ℚ :=
  ((leval a).prod (leval b)).comp (degreeLT ℚ m).subtype

theorem mem_ker_evalPair {m : ℕ} {a b : ℚ} (p : degreeLT ℚ m) :
    p ∈ LinearMap.ker (evalPair m a b) ↔ p.1.eval a = 0 ∧ p.1.eval b = 0 := by
  rw [LinearMap.mem_ker]
  change ((p.1.eval a, p.1.eval b) : ℚ × ℚ) = 0 ↔ _
  rw [Prod.mk_eq_zero]

theorem finrank_degreeLT (m : ℕ) : Module.finrank ℚ (degreeLT ℚ m) = m := by
  rw [(degreeLTEquiv ℚ m).finrank_eq, Module.finrank_fin_fun]

instance (m : ℕ) : Module.Finite ℚ (degreeLT ℚ m) :=
  Module.Finite.equiv (degreeLTEquiv ℚ m).symm

theorem finrank_ker_evalPair {m : ℕ} (hm : 2 ≤ m) {a b : ℚ} (hab : a ≠ b) :
    Module.finrank ℚ (LinearMap.ker (evalPair m a b)) = m - 2 := by
  have hdeg : ∀ s : ℚ, ∀ u : ℚ, C u * (X - C s) ∈ degreeLT ℚ m := by
    intro s u
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ u ?_
    rw [mem_degreeLT, degree_X_sub_C]
    exact_mod_cast hm
  have hsurj : LinearMap.range (evalPair m a b) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨x, y⟩
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨⟨_, hdeg b (x / (a - b))⟩ + ⟨_, hdeg a (y / (b - a))⟩, ?_⟩
    change (((C (x / (a - b)) * (X - C b) + C (y / (b - a)) * (X - C a) : ℚ[X]).eval a,
      (C (x / (a - b)) * (X - C b) + C (y / (b - a)) * (X - C a) : ℚ[X]).eval b) : ℚ × ℚ) = (x, y)
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero, zero_add]
    rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]
  have h := LinearMap.finrank_range_add_finrank_ker (evalPair m a b)
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, finrank_degreeLT] at h
  omega

/-- The polynomial `d ↦ C(d - 1, e) C(n - d, f)`. -/
noncomputable def gapPoly (n e f : ℕ) : ℚ[X] :=
  C (((e.factorial : ℚ) * f.factorial)⁻¹) *
    ((descPochhammer ℚ e).comp (X - C 1) * (descPochhammer ℚ f).comp (C (n : ℚ) - X))

theorem eval_gapPoly {n e f d : ℕ} (h1 : 1 ≤ d) (hd : d ≤ n) :
    (gapPoly n e f).eval (d : ℚ) = ((d - 1).choose e * (n - d).choose f : ℕ) := by
  unfold gapPoly
  have e1 : ((d : ℚ) - 1) = ((d - 1 : ℕ) : ℚ) := by push_cast [h1]; ring
  have e2 : ((n : ℚ) - d) = ((n - d : ℕ) : ℚ) := by push_cast [hd]; ring
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [e1, e2, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have := Nat.factorial_ne_zero e
  have := Nat.factorial_ne_zero f
  push_cast
  field_simp

theorem natDegree_gapPoly (n e f : ℕ) : (gapPoly n e f).natDegree ≤ e + f := by
  unfold gapPoly
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add ?_ ?_))
  · refine natDegree_comp_le.trans ?_
    rw [descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  · refine natDegree_comp_le.trans ?_
    rw [descPochhammer_natDegree]
    have : (C (n : ℚ) - X : ℚ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    simpa using Nat.mul_le_mul_left f this

theorem mem_degreeLT_of_natDegree {p : ℚ[X]} {m : ℕ} (h : p.natDegree < m) : p ∈ degreeLT ℚ m := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

theorem natDegree_lt_of_mem {p : ℚ[X]} {m : ℕ} (hm : 0 < m) (h : p ∈ degreeLT ℚ m) : p.natDegree < m := by
  by_cases hp : p = 0
  · simpa [hp] using hm
  · rw [mem_degreeLT] at h
    exact (natDegree_lt_iff_degree_lt hp).mpr h

/-- The combination `∑ A_e g_e` as a polynomial of degree `< k`. -/
noncomputable def comb (n k : ℕ) : (Fin (k - 2) → ℚ) →ₗ[ℚ] degreeLT ℚ k :=
  Fintype.linearCombination ℚ (fun e : Fin (k - 2) =>
    (⟨gapPoly n e (k - 1 - e), mem_degreeLT_of_natDegree
      (lt_of_le_of_lt (natDegree_gapPoly _ _ _) (by have := e.2; omega))⟩ : degreeLT ℚ k))

theorem eval_comb {n k d : ℕ} (A : Fin (k - 2) → ℚ) (h1 : 1 ≤ d) (hd : d ≤ n) :
    (comb n k A).1.eval (d : ℚ) = ∑ e : Fin (k - 2), A e * ((d - 1).choose e * (n - d).choose (k - 1 - e) : ℕ) := by
  unfold comb
  rw [Fintype.linearCombination_apply, Submodule.coe_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Submodule.coe_smul, eval_smul, smul_eq_mul, eval_gapPoly h1 hd]

theorem comb_injective {n k : ℕ} (hn : k ≤ n) : Function.Injective (comb n k) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  have key : ∀ m : ℕ, ∀ e : Fin (k - 2), e.1 = m → A e = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro e he
      have hlt := e.2
      have h := eval_comb (n := n) A (d := e.1 + 1) (by omega) (by omega)
      rw [hA, Finset.sum_eq_single e] at h
      · have hpos : 0 < (e.1 + 1 - 1).choose e.1 * (n - (e.1 + 1)).choose (k - 1 - e.1) :=
          Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        have h0 : A e * (((e.1 + 1 - 1).choose e.1 * (n - (e.1 + 1)).choose (k - 1 - e.1) : ℕ) : ℚ) = 0 := by
          rw [← h]; simp
        rcases mul_eq_zero.mp h0 with h' | h'
        · exact h'
        · exact absurd (by exact_mod_cast h') hpos.ne'
      · intro b _ hb
        rcases Nat.lt_or_gt_of_ne (fun hh => hb (Fin.ext hh)) with hb' | hb'
        · rw [ih b.1 (by omega) b rfl, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (show e.1 + 1 - 1 < b.1 by omega)]; simp
      · intro hh; exact absurd (Finset.mem_univ _) hh
  funext e
  exact key e.1 e rfl

theorem range_comb {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    LinearMap.range (comb n k) = LinearMap.ker (evalPair k ((n - 1 : ℕ) : ℚ) (n : ℚ)) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨A, rfl⟩
    rw [mem_ker_evalPair, eval_comb A (by omega) (by omega), eval_comb A (by omega) le_rfl]
    constructor <;> refine Finset.sum_eq_zero fun e _ => ?_ <;> have := e.2
    · rw [Nat.choose_eq_zero_of_lt (show n - (n - 1) < k - 1 - e.1 by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show n - n < k - 1 - e.1 by omega)]; simp
  · rw [LinearMap.finrank_range_of_inj (comb_injective hn), Module.finrank_fin_fun,
      finrank_ker_evalPair (by omega)]
    intro h
    have : n - 1 = n := by exact_mod_cast h
    omega

/-- Substitution `R ↦ R((X - c)^2)`. -/
noncomputable def sq (k : ℕ) (hk : 0 < k) (c : ℚ) : degreeLT ℚ ((k + 1) / 2) →ₗ[ℚ] degreeLT ℚ k where
  toFun R := ⟨R.1.comp ((X - C c) ^ 2), mem_degreeLT_of_natDegree (by
    have h := natDegree_lt_of_mem (by omega) R.2
    rw [natDegree_comp, natDegree_pow, natDegree_X_sub_C]
    omega)⟩
  map_add' R R' := Subtype.ext (by simp [add_comp])
  map_smul' a R := Subtype.ext (by simp [smul_comp])

theorem sq_injective {k : ℕ} (hk : 0 < k) (c : ℚ) : Function.Injective (sq k hk c) := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  have h : R.1.comp ((X - C c) ^ 2) = 0 := congrArg Subtype.val hR
  apply Subtype.ext
  rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_C] at this
    omega

theorem coeff_comp_neg_X' (p : ℚ[X]) (m : ℕ) : (p.comp (-X)).coeff m = (-1) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add]; ring
  | monomial j a =>
    rw [monomial_comp, neg_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : m = j
    · subst h; simp; ring
    · simp [Finsupp.single_apply, h, Ne.symm h]

/-- A polynomial symmetric about `c` is a polynomial in `(X - c)^2`. -/
theorem mem_range_sq {k : ℕ} (hk : 0 < k) (c : ℚ) (p : degreeLT ℚ k)
    (h : p.1.comp (C (2 * c) - X) = p.1) : p ∈ LinearMap.range (sq k hk c) := by
  set g := p.1.comp (X + C c) with hg
  have hgsymm : g.comp (-X) = g := by
    rw [hg]
    conv_rhs => rw [← h]
    rw [comp_assoc, comp_assoc]
    congr 1
    simp only [add_comp, sub_comp, X_comp, C_comp]
    rw [show (2 * c) = c + c by ring, C_add]; ring
  have hodd : ∀ m, ¬ 2 ∣ m → g.coeff m = 0 := by
    intro m hm
    have h1 := coeff_comp_neg_X' g m
    rw [hgsymm, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at h1
    linarith
  have hexp : expand ℚ 2 (contract 2 g) = g := by
    ext m
    rw [coeff_expand (by norm_num)]
    split_ifs with hm
    · rw [coeff_contract (by norm_num), Nat.div_mul_cancel hm]
    · exact (hodd m hm).symm
  have hgdeg : g.natDegree < k := by
    rw [hg, natDegree_comp, natDegree_X_add_C, mul_one]
    exact natDegree_lt_of_mem hk p.2
  have hcdeg : (contract 2 g).natDegree < (k + 1) / 2 := by
    have := natDegree_expand 2 (contract 2 g)
    rw [hexp] at this
    omega
  refine ⟨⟨contract 2 g, mem_degreeLT_of_natDegree hcdeg⟩, Subtype.ext ?_⟩
  change (contract 2 g).comp ((X - C c) ^ 2) = p.1
  have h2 : ((X - C c) ^ 2 : ℚ[X]) = (X ^ 2 : ℚ[X]).comp (X - C c) := by simp
  rw [h2, ← comp_assoc, ← expand_eq_comp_X_pow, hexp, hg, comp_assoc]
  simp

/-- The space of admissible coefficient vectors has dimension `(k - 3) / 2`. -/
theorem symmetric_finrank {n k : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) :
    ∃ S : Submodule ℚ (Fin (k - 2) → ℚ),
      (∀ A, A ∈ S ↔ ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        ∑ e : Fin (k - 2), A e * ((d - 1).choose e * (n - d).choose (k - 1 - e) : ℕ) =
          ∑ e : Fin (k - 2), A e * ((n - 1 - d - 1).choose e * (n - (n - 1 - d)).choose (k - 1 - e) : ℕ)) ∧
      Module.finrank ℚ S = (k - 3) / 2 := by
  have hk0 : 0 < k := by omega
  set c : ℚ := ((n : ℚ) - 1) / 2 with hc
  have hn1 : ((n - 1 : ℕ) : ℚ) = n - 1 := by push_cast [show 1 ≤ n by omega]; ring
  have hnpos : (5 : ℚ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  set K := LinearMap.ker (evalPair ((k + 1) / 2) (c ^ 2) ((c + 1) ^ 2)) with hK
  refine ⟨((K.map (sq k hk0 c)).comap (comb n k)), ?_, ?_⟩
  · intro A
    -- membership is the polynomial identity `p (2c - X) = p`
    have hsym : A ∈ (K.map (sq k hk0 c)).comap (comb n k) ↔
        (comb n k A).1.comp (C (2 * c) - X) = (comb n k A).1 := by
      rw [Submodule.mem_comap]
      constructor
      · rintro ⟨R, -, hR⟩
        rw [← hR]
        change (R.1.comp ((X - C c) ^ 2)).comp (C (2 * c) - X) = R.1.comp ((X - C c) ^ 2)
        rw [comp_assoc]
        congr 1
        simp only [pow_comp, sub_comp, X_comp, C_comp]
        rw [show (2 * c) = c + c by ring, C_add]; ring
      · intro h
        obtain ⟨R, hR⟩ := mem_range_sq hk0 c _ h
        refine ⟨R, ?_, hR⟩
        have hv : comb n k A ∈ LinearMap.ker (evalPair k ((n - 1 : ℕ) : ℚ) (n : ℚ)) := by
          rw [← range_comb hk (by omega)]; exact ⟨A, rfl⟩
        rw [mem_ker_evalPair, ← hR] at hv
        change (R.1.comp ((X - C c) ^ 2)).eval _ = 0 ∧ (R.1.comp ((X - C c) ^ 2)).eval _ = 0 at hv
        simp only [eval_comp, eval_pow, eval_sub, eval_X, eval_C] at hv
        change R ∈ K
        rw [hK, mem_ker_evalPair]
        rw [hn1, show ((n : ℚ) - 1 - c) = c by rw [hc]; ring, show ((n : ℚ) - c) = c + 1 by rw [hc]; ring] at hv
        exact hv
    rw [hsym]
    have hev : ∀ d : ℕ, 1 ≤ d → d ≤ n - 2 →
        (((comb n k A).1.comp (C (2 * c) - X)).eval (d : ℚ) =
          ∑ e : Fin (k - 2), A e * ((n - 1 - d - 1).choose e * (n - (n - 1 - d)).choose (k - 1 - e) : ℕ)) := by
      intro d h1 h2
      rw [← eval_comb A (show 1 ≤ n - 1 - d by omega) (by omega), eval_comp]
      congr 1
      simp only [eval_sub, eval_C, eval_X]
      rw [hc]
      push_cast [show 1 ≤ n by omega, show d ≤ n - 1 by omega]
      ring
    constructor
    · intro h d h1 h2
      rw [← hev d h1 h2, h, eval_comb A h1 (by omega)]
    · intro h
      rw [← sub_eq_zero]
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (ι := Fin (n - 2))
        (f := fun i => ((i.1 + 1 : ℕ) : ℚ)) ?_ ?_ ?_
      · intro i j hij
        have hij' : ((i.1 + 1 : ℕ) : ℚ) = ((j.1 + 1 : ℕ) : ℚ) := hij
        have := Nat.cast_injective hij'
        exact Fin.ext (by omega)
      · intro i
        have hi := i.2
        rw [eval_sub, hev _ (by omega) (by omega), eval_comb A (by omega) (by omega),
          h (i.1 + 1) (by omega) (by omega), sub_self]
      · rw [Fintype.card_fin]
        have hp := natDegree_lt_of_mem hk0 (comb n k A).2
        have hq : (C (2 * c) - X : ℚ[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) natDegree_X_le)
        have h1 : ((comb n k A).1.comp (C (2 * c) - X)).natDegree ≤ (comb n k A).1.natDegree := by
          refine natDegree_comp_le.trans ?_
          simpa using Nat.mul_le_mul_left (comb n k A).1.natDegree hq
        have h2 := natDegree_sub_le ((comb n k A).1.comp (C (2 * c) - X)) (comb n k A).1
        have h3 := max_le h1 (le_refl (comb n k A).1.natDegree)
        omega
  · have hle : K.map (sq k hk0 c) ≤ LinearMap.range (comb n k) := by
      rw [range_comb hk (by omega)]
      rintro _ ⟨R, hR, rfl⟩
      have hR' : R ∈ K := hR
      rw [hK, mem_ker_evalPair] at hR'
      rw [mem_ker_evalPair]
      change (R.1.comp ((X - C c) ^ 2)).eval _ = 0 ∧ (R.1.comp ((X - C c) ^ 2)).eval _ = 0
      simp only [eval_comp, eval_pow, eval_sub, eval_X, eval_C]
      rw [hn1, show ((n : ℚ) - 1 - c) = c by rw [hc]; ring, show ((n : ℚ) - c) = c + 1 by rw [hc]; ring]
      exact hR'
    have e1 := (Submodule.equivMapOfInjective (comb n k) (comb_injective (by omega : k ≤ n))
      ((K.map (sq k hk0 c)).comap (comb n k))).finrank_eq
    rw [Submodule.map_comap_eq, inf_eq_right.mpr hle] at e1
    rw [e1, ← (Submodule.equivMapOfInjective (sq k hk0 c) (sq_injective hk0 c) K).finrank_eq, hK,
      finrank_ker_evalPair (by omega)]
    · omega
    · rw [hc]; intro h; nlinarith

end ToricPromotionPath
