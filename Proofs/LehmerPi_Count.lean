import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Proofs.LehmerPi

/-!
# Linear independence of the `PiOmega` factors and the dimension count

The one-variable factors of `PiOmega` have a triangular coefficient pattern:
at `U`-degree `b` the coefficient is nonzero exactly at `y`-degrees `≤ a`,
and at `y`-degree `a`, `U`-degree `b` it is `(-1)^a * (-b!) ≠ 0`.  Taking the
coefficient of the product monomial of a maximal pair `(Σ b, Σ a)` gives
linear independence.  The dimension count embeds any submodule of
polynomials divisible by `prodU * ePoly` of degree `≤ k - r` into the
polynomials of degree `≤ k + 1 - 3*r` by dividing by `prodU * ePoly`.
-/

open Finset MvPolynomial

namespace LehmerPi

noncomputable section

/-- The exponent combining the `y`- and `U`-exponents of one factor per index. -/
def monIdx {r : ℕ} (a' b' : Fin r → ℕ) : Fin (2 * r) →₀ ℕ :=
  ∑ i : Fin r, (Finsupp.single (yIdx i) (a' i) + Finsupp.single (uIdx i) (b' i))

theorem mapDomain_fin2 {r : ℕ} (i : Fin r) (m : Fin 2 →₀ ℕ) :
    m.mapDomain (fun c : Fin 2 => if c = 0 then yIdx i else uIdx i) =
      Finsupp.single (yIdx i) (m 0) + Finsupp.single (uIdx i) (m 1) := by
  classical
  have hm : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
    ext c
    fin_cases c
    · change m (0 : Fin 2) =
        (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1)) (0 : Fin 2)
      simp
    · change m (1 : Fin 2) =
        (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1)) (1 : Fin 2)
      simp
  rw [hm, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  congr 1 <;> congr 1 <;> simp

theorem coeff_PiOmega {r : ℕ} (a b a' b' : Fin r → ℕ) :
    (PiOmega a b).coeff (monIdx a' b') =
      ∏ i : Fin r, (fpoly (a i) (b i)).coeff
        (Finsupp.single 0 (a' i) + Finsupp.single 1 (b' i)) := by
  classical
  have hfactor : ∀ i : Fin r,
      rename (fun c : Fin 2 => if c = 0 then yIdx i else uIdx i) (fpoly (a i) (b i)) =
        ∑ m ∈ (fpoly (a i) (b i)).support,
          monomial (m.mapDomain (fun c : Fin 2 =>
            if c = 0 then yIdx i else uIdx i)) ((fpoly (a i) (b i)).coeff m) := by
    intro i
    calc rename (fun c : Fin 2 => if c = 0 then yIdx i else uIdx i) (fpoly (a i) (b i))
        = rename (fun c : Fin 2 => if c = 0 then yIdx i else uIdx i)
            (∑ m ∈ (fpoly (a i) (b i)).support,
              monomial m ((fpoly (a i) (b i)).coeff m)) := by
          conv_lhs => rw [as_sum (fpoly (a i) (b i))]
      _ = ∑ m ∈ (fpoly (a i) (b i)).support,
            monomial (m.mapDomain (fun c : Fin 2 =>
              if c = 0 then yIdx i else uIdx i)) ((fpoly (a i) (b i)).coeff m) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [rename_monomial]
  unfold PiOmega monIdx
  rw [Finset.prod_congr rfl (fun i _ => hfactor i),
    Finset.prod_univ_sum (fun i => (fpoly (a i) (b i)).support)
      (fun i m => monomial (m.mapDomain (fun c : Fin 2 =>
        if c = 0 then yIdx i else uIdx i)) ((fpoly (a i) (b i)).coeff m))]
  rw [coeff_sum]
  have hmain : ∀ x : Fin r → (Fin 2 →₀ ℕ),
      (∑ i, (x i).mapDomain (fun c : Fin 2 =>
          if c = 0 then yIdx i else uIdx i)) =
        (∑ i : Fin r, (Finsupp.single (yIdx i) (a' i) +
          Finsupp.single (uIdx i) (b' i))) →
      x = (fun i => Finsupp.single 0 (a' i) + Finsupp.single 1 (b' i)) := by
    intro x hx
    funext i
    have hval := congrFun (congrArg DFunLike.coe hx) (uIdx i)
    rw [Finsupp.finsetSum_apply] at hval
    have hval2 := congrFun (congrArg DFunLike.coe hx) (yIdx i)
    rw [Finsupp.finsetSum_apply] at hval2
    have hterm_u : ∀ j : Fin r,
        ((x j).mapDomain (fun c : Fin 2 =>
          if c = 0 then yIdx j else uIdx j)) (uIdx i) =
        if j = i then x j 1 else 0 := by
      intro j
      rw [mapDomain_fin2]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, if_neg (yIdx_ne_uIdx j j), if_pos rfl, zero_add]
      · have hne1 : uIdx j ≠ uIdx i := fun h => hji (uIdx_injective h)
        have hne2 : yIdx j ≠ uIdx i := yIdx_ne_uIdx j i
        rw [if_neg hne1, if_neg hne2, if_neg hji, add_zero]
    have hterm_y : ∀ j : Fin r,
        ((x j).mapDomain (fun c : Fin 2 =>
          if c = 0 then yIdx j else uIdx j)) (yIdx i) =
        if j = i then x j 0 else 0 := by
      intro j
      rw [mapDomain_fin2]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, if_neg (fun h => yIdx_ne_uIdx j j h.symm), if_pos rfl, add_zero]
      · have hne1 : yIdx j ≠ yIdx i := fun h => hji (yIdx_injective h)
        have hne2 : uIdx j ≠ yIdx i := fun h => yIdx_ne_uIdx i j h.symm
        rw [if_neg hne1, if_neg hne2, if_neg hji, add_zero]
    rw [Finset.sum_congr rfl (fun j _ => hterm_u j)] at hval
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj])
      (by simp)] at hval
    rw [Finset.sum_congr rfl (fun j _ => hterm_y j)] at hval2
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj])
      (by simp)] at hval2
    rw [if_pos rfl] at hval hval2
    have hrhs_u : (∑ j : Fin r, (Finsupp.single (yIdx j) (a' j) +
        Finsupp.single (uIdx j) (b' j))) (uIdx i) = b' i := by
      rw [Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · simp [yIdx_ne_uIdx i i]
      · intro j _ hj
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        have hne1 : uIdx j ≠ uIdx i := fun h => hj (uIdx_injective h)
        have hne2 : yIdx j ≠ uIdx i := yIdx_ne_uIdx j i
        rw [if_neg hne1, if_neg hne2, add_zero]
      · simp
    have hrhs_y : (∑ j : Fin r, (Finsupp.single (yIdx j) (a' j) +
        Finsupp.single (uIdx j) (b' j))) (yIdx i) = a' i := by
      rw [Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i]
      · simp [show uIdx i ≠ yIdx i from fun h => yIdx_ne_uIdx i i h.symm]
      · intro j _ hj
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        have hne1 : yIdx j ≠ yIdx i := fun h => hj (yIdx_injective h)
        have hne2 : uIdx j ≠ yIdx i := fun h => yIdx_ne_uIdx i j h.symm
        rw [if_neg hne1, if_neg hne2, add_zero]
      · simp
    rw [hrhs_u] at hval
    rw [hrhs_y] at hval2
    ext c
    fin_cases c
    · simp only [Finsupp.add_apply, Finsupp.single_apply] at *
      simp at hval2 ⊢
      exact hval2
    · simp only [Finsupp.add_apply, Finsupp.single_apply] at *
      simp at hval ⊢
      exact hval
  rw [Finset.sum_eq_single (fun i => Finsupp.single 0 (a' i) +
      Finsupp.single 1 (b' i))]
  · rw [← monomial_sum_prod]
    have hexp : (∑ i, ((Finsupp.single 0 (a' i) +
        Finsupp.single 1 (b' i)) : Fin 2 →₀ ℕ).mapDomain (fun c : Fin 2 =>
          if c = 0 then yIdx i else uIdx i)) =
        ∑ i : Fin r, (Finsupp.single (yIdx i) (a' i) +
          Finsupp.single (uIdx i) (b' i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDomain_fin2]
      simp
    rw [hexp]
    simp only [coeff_monomial, if_true]
  · intro x hx hxne
    rw [← monomial_sum_prod]
    simp only [coeff_monomial]
    rw [if_neg]
    intro hEq
    apply hxne
    exact hmain x hEq
  · intro hnot
    rw [← monomial_sum_prod]
    have hexp : (∑ i, ((Finsupp.single 0 (a' i) +
        Finsupp.single 1 (b' i)) : Fin 2 →₀ ℕ).mapDomain (fun c : Fin 2 =>
          if c = 0 then yIdx i else uIdx i)) =
        ∑ i : Fin r, (Finsupp.single (yIdx i) (a' i) +
          Finsupp.single (uIdx i) (b' i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDomain_fin2]
      simp
    rw [hexp]
    simp only [coeff_monomial, if_true]
    rw [Fintype.mem_piFinset] at hnot
    push_neg at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [mem_support_iff] at hi
    push_neg at hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem coeff_fpoly_eq_zero_of_lt {a b s t : ℕ} (hs : b < s) :
    (fpoly a b).coeff (Finsupp.single 0 t + Finsupp.single 1 s) = 0 := by
  classical
  unfold fpoly
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_gpoly]
  have h1 := congrFun (congrArg DFunLike.coe hx) 1
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
  simp at h1
  have hx1 : x.1 1 + x.2 1 = s := by
    have h := congrFun (congrArg DFunLike.coe hx) 1
    simp only [Finsupp.add_apply] at h
    rw [h]
    simp
  by_cases hcond : x.2 1 ≥ 1 ∧ x.2 1 ≤ b ∧ x.2 0 + x.2 1 = b
  · obtain ⟨hge, hle, heq⟩ := hcond
    have hx10 : x.1 1 ≠ 0 := by
      intro hzero
      rw [hzero, zero_add] at hx1
      omega
    rw [coeff_one_sub_X_pow]
    simp [hx10]
  · rw [if_neg hcond, mul_zero]

theorem coeff_fpoly_ne_top {a b : ℕ} (hb : 1 ≤ b) :
    (fpoly a b).coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0 := by
  classical
  rw [coeff_fpoly_Udeg hb a, if_pos le_rfl]
  have hfact : (b.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_pos b |>.ne'
  simp [hfact]

/-- The polynomials `PiOmega a b` with `b_i ≥ 1` are linearly independent. -/
theorem linearIndependent_PiOmega (r : ℕ) :
    LinearIndependent ℂ
      (fun w : {p : (Fin r → ℕ) × (Fin r → ℕ) // ∀ i, 1 ≤ p.2 i} =>
        PiOmega w.1.1 w.1.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg wmax hwmax
  by_contra hne
  have hsupp : (s.filter (fun w => g w ≠ 0)).Nonempty :=
    ⟨wmax, Finset.mem_filter.mpr ⟨hwmax, hne⟩⟩
  obtain ⟨ω, hωmax⟩ := Finset.exists_maximalFor
    (fun w : {p : (Fin r → ℕ) × (Fin r → ℕ) // ∀ i, 1 ≤ p.2 i} =>
      toLex ((∑ i, w.1.2 i), (∑ i, w.1.1 i)))
    _ hsupp
  obtain ⟨hωmem, hωle⟩ := hωmax
  rw [Finset.mem_filter] at hωmem
  obtain ⟨hωs, hωg⟩ := hωmem
  have hωb : ∀ i, 1 ≤ ω.1.2 i := ω.2
  have hcoeff0 : (∑ w ∈ s, g w • PiOmega w.1.1 w.1.2).coeff
      (monIdx ω.1.1 ω.1.2) = 0 := by rw [hg]; simp
  rw [coeff_sum] at hcoeff0
  simp only [coeff_smul, smul_eq_mul] at hcoeff0
  have hterm : ∀ w ∈ s, w ≠ ω →
      g w * (PiOmega w.1.1 w.1.2).coeff (monIdx ω.1.1 ω.1.2) = 0 := by
    intro w hw hwne
    by_cases hg0 : g w = 0
    · rw [hg0, zero_mul]
    · have hmem : w ∈ s.filter (fun w => g w ≠ 0) :=
        Finset.mem_filter.mpr ⟨hw, hg0⟩
      have hle : toLex ((∑ i, w.1.2 i), (∑ i, w.1.1 i)) ≤
          toLex ((∑ i, ω.1.2 i), (∑ i, ω.1.1 i)) := by
        rcases le_total (toLex ((∑ i, w.1.2 i), (∑ i, w.1.1 i)))
          (toLex ((∑ i, ω.1.2 i), (∑ i, ω.1.1 i))) with h | h
        · exact h
        · exact hωle hmem h
      rw [Prod.Lex.toLex_le_toLex] at hle
      have hωb' : ∀ i, 1 ≤ ω.1.2 i := ω.2
      have hwb' : ∀ i, 1 ≤ w.1.2 i := w.2
      have hprod0 : (PiOmega w.1.1 w.1.2).coeff (monIdx ω.1.1 ω.1.2) = 0 := by
        rw [coeff_PiOmega]
        by_contra hne0
        have hall : ∀ i, (fpoly (w.1.1 i) (w.1.2 i)).coeff
            (Finsupp.single 0 (ω.1.1 i) + Finsupp.single 1 (ω.1.2 i)) ≠ 0 := by
          intro i hi
          apply hne0
          exact Finset.prod_eq_zero (Finset.mem_univ i) hi
        have hb_le : ∀ i, ω.1.2 i ≤ w.1.2 i := by
          intro i
          by_contra hlt
          push_neg at hlt
          have hz := coeff_fpoly_eq_zero_of_lt (a := w.1.1 i) (b := w.1.2 i)
            (s := ω.1.2 i) (t := ω.1.1 i) hlt
          exact hall i hz
        have ha_le : ∀ i, ω.1.2 i = w.1.2 i → ω.1.1 i ≤ w.1.1 i := by
          intro i hbeq
          by_contra hlt
          push_neg at hlt
          have hz : (fpoly (w.1.1 i) (w.1.2 i)).coeff
              (Finsupp.single 0 (ω.1.1 i) + Finsupp.single 1 (ω.1.2 i)) = 0 := by
            have h := coeff_fpoly_Udeg (a := w.1.1 i) (b := w.1.2 i) (hwb' i) (ω.1.1 i)
            rw [if_neg (by omega : ¬ ω.1.1 i ≤ w.1.1 i)] at h
            exact hbeq.symm ▸ h
          exact hall i hz
        have hsum_b : (∑ i, ω.1.2 i) ≤ ∑ i, w.1.2 i :=
          Finset.sum_le_sum (fun i _ => hb_le i)
        have hsum_b_eq_or_lt : (∑ i, ω.1.2 i) = ∑ i, w.1.2 i ∨
            (∑ i, ω.1.2 i) < ∑ i, w.1.2 i := by omega
        rcases hle with hlt | ⟨heq_b, hle_a⟩
        · have : (∑ i, w.1.2 i) < ∑ i, ω.1.2 i := hlt
          omega
        · have hb_eq : ∀ i, ω.1.2 i = w.1.2 i := by
            intro i
            by_contra hne_i
            have hlt_i : ω.1.2 i < w.1.2 i := by
              have := hb_le i
              omega
            have hsum_lt : (∑ i, ω.1.2 i) < ∑ i, w.1.2 i := by
              apply Finset.sum_lt_sum (fun j _ => hb_le j)
              exact ⟨i, Finset.mem_univ i, hlt_i⟩
            omega
          have ha_eq : ∀ i, ω.1.1 i = w.1.1 i := by
            intro i
            have h1 := ha_le i (hb_eq i)
            have hsum_a : (∑ i, ω.1.1 i) ≤ ∑ i, w.1.1 i :=
              Finset.sum_le_sum (fun j _ => ha_le j (hb_eq j))
            by_contra hne_i
            have hlt_i : ω.1.1 i < w.1.1 i := by omega
            have hsum_lt : (∑ i, ω.1.1 i) < ∑ i, w.1.1 i := by
              apply Finset.sum_lt_sum (fun j _ => ha_le j (hb_eq j))
              exact ⟨i, Finset.mem_univ i, hlt_i⟩
            omega
          apply hwne
          apply Subtype.ext
          apply Prod.ext
          · funext i
            exact (ha_eq i).symm
          · funext i
            exact (hb_eq i).symm
      rw [hprod0, mul_zero]
  rw [Finset.sum_eq_single_of_mem ω hωs hterm] at hcoeff0
  rw [coeff_PiOmega] at hcoeff0
  have hprod_ne : (∏ i : Fin r, (fpoly (ω.1.1 i) (ω.1.2 i)).coeff
      (Finsupp.single 0 (ω.1.1 i) + Finsupp.single 1 (ω.1.2 i))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact coeff_fpoly_ne_top (ω.2 i)
  exact hωg (by
    have h0 : g ω * (∏ i : Fin r, (fpoly (ω.1.1 i) (ω.1.2 i)).coeff
        (Finsupp.single 0 (ω.1.1 i) + Finsupp.single 1 (ω.1.2 i))) = 0 := hcoeff0
    exact (mul_eq_zero.mp h0).resolve_right hprod_ne)

theorem totalDegree_prod_X_uIdx {r : ℕ} (s : Finset (Fin r)) :
    (∏ i ∈ s, X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hXne : (X (uIdx i) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := X_ne_zero _
      have hprod_ne : (∏ j ∈ s, X (uIdx j) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        exact X_ne_zero _
      rw [totalDegree_mul_of_isDomain hXne hprod_ne, totalDegree_X, ih, add_comm]

theorem prodU_ne_zero {r : ℕ} : (prodU (r := r) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := by
  unfold prodU
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact X_ne_zero _

theorem ePoly_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    (ePoly (r := r) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := by
  intro h0
  have hev : eval (fun _ : Fin (2 * r) => 1) (ePoly (r := r)) = 0 := by
    rw [h0]
    simp
  unfold ePoly at hev
  rw [eval_sum] at hev
  simp only [eval_prod, eval_X] at hev
  have hsum : (∑ i : Fin r, ∏ _j ∈ Finset.univ \ {i}, (1 : ℂ)) = r := by
    simp
  rw [hsum] at hev
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  exact hr0 hev

theorem totalDegree_ePoly {r : ℕ} (hr : 1 ≤ r) :
    (ePoly (r := r) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree = r - 1 := by
  classical
  apply le_antisymm
  · unfold ePoly
    apply totalDegree_finsetSum_le
    intro i _
    have h := totalDegree_prod_X_uIdx (Finset.univ \ {i})
    rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton, Fintype.card_fin]
  · obtain ⟨i₀⟩ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    have hcoeff : (ePoly (r := r)).coeff
        (∑ j ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx j) 1) = 1 := by
      unfold ePoly
      rw [coeff_sum]
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
      · have hprod : (∏ j ∈ Finset.univ \ {i₀}, X (uIdx j) :
            MvPolynomial (Fin (2 * r)) ℂ) =
            monomial (∑ j ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx j) 1) 1 := by
          rw [monomial_sum_one]
          apply Finset.prod_congr rfl
          intro j _
          rw [← X_pow_eq_monomial]
          simp
        rw [hprod]
        simp only [coeff_monomial, if_true]
      · intro j _ hjne
        have hprod : (∏ k ∈ Finset.univ \ {j}, X (uIdx k) :
            MvPolynomial (Fin (2 * r)) ℂ) =
            monomial (∑ k ∈ Finset.univ \ {j}, Finsupp.single (uIdx k) 1) 1 := by
          rw [monomial_sum_one]
          apply Finset.prod_congr rfl
          intro k _
          rw [← X_pow_eq_monomial]
          simp
        rw [hprod]
        simp only [coeff_monomial]
        rw [if_neg]
        intro hEq
        have hval := congrFun (congrArg DFunLike.coe hEq) (uIdx i₀)
        have hi0mem : i₀ ∈ Finset.univ \ {j} := by
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, by
            simp only [Finset.mem_singleton]
            exact fun h => hjne h.symm⟩
        have hleft : (∑ k ∈ Finset.univ \ {j}, Finsupp.single (uIdx k) 1)
            (uIdx i₀) = 1 := by
          rw [Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single_of_mem i₀ hi0mem]
          · simp
          · intro k hk hkne
            simp only [Finsupp.single_apply]
            rw [if_neg (fun h => hkne (uIdx_injective h))]
        have hright : (∑ k ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx k) 1)
            (uIdx i₀) = 0 := by
          rw [Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finsupp.single_apply]
          rw [Finset.mem_sdiff] at hk
          rw [if_neg (fun h => hk.2 (by
            rw [Finset.mem_singleton] at *
            exact uIdx_injective h))]
        rw [hleft, hright] at hval
        exact one_ne_zero hval
    have hle := le_totalDegree (p := (ePoly (r := r)))
      (s := ∑ j ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx j) 1)
      (mem_support_iff.mpr (by simp [hcoeff]))
    rw [show (∑ j ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx j) 1).sum
        (fun _ e => e) = r - 1 from by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have happly : ∀ c : Fin (2 * r),
          (∑ j ∈ Finset.univ \ {i₀}, Finsupp.single (uIdx j) 1) c =
            ∑ j ∈ Finset.univ \ {i₀}, (Finsupp.single (uIdx j) 1 : Fin (2 * r) →₀ ℕ) c :=
        fun c => Finsupp.finsetSum_apply _ _ _
      simp_rw [happly]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin r,
          (∑ c : Fin (2 * r), (Finsupp.single (uIdx j) 1 : Fin (2 * r) →₀ ℕ) c) = 1 := by
        intro j
        simp
      simp_rw [hinner]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton, Fintype.card_fin]
      rfl] at hle
    exact hle

theorem finrank_restrictTotalDegree_le (N d : ℕ) :
    Module.finrank ℂ (restrictTotalDegree (Fin N) ℂ d) ≤ (d + N).choose N := by
  classical
  haveI : Finite {f : Fin N →₀ ℕ | ∀ a, f a ≤ d} :=
    ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage
      DFunLike.coe_injective.injOn).to_subtype
  haveI : Finite {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} := by
    have hsub : {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} ⊆
        {f : Fin N →₀ ℕ | ∀ a, f a ≤ d} := by
      intro n hn a
      by_cases hna : n a = 0
      · rw [hna]; exact Nat.zero_le _
      · have hle : n a ≤ n.sum (fun _ e => e) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            <| Finsupp.mem_support_iff.mpr hna
        exact hle.trans hn
    exact (Set.toFinite _).subset hsub
  haveI : Fintype {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} := Fintype.ofFinite _
  have hEq : restrictTotalDegree (Fin N) ℂ d =
      restrictSupport ℂ {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} := rfl
  rw [hEq, Module.finrank_eq_card_basis (basisRestrictSupport ℂ _)]
  have hcard : Fintype.card {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} =
      ∑ t ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin N)).finsuppAntidiag t).card := by
    have hset : {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} =
        ((Finset.range (d + 1)).biUnion
          (fun t => (Finset.univ : Finset (Fin N)).finsuppAntidiag t) :
          Set (Fin N →₀ ℕ)) := by
      ext n
      constructor
      · intro hn
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨n.sum (fun _ e => e), ?_, ?_⟩
        · rw [Finset.mem_range]
          have hnn : n.sum (fun _ e => e) ≤ d := hn
          omega
        · rw [Finset.mem_finsuppAntidiag']
          exact ⟨rfl, Finset.subset_univ _⟩
      · intro hn
        rw [Finset.mem_coe, Finset.mem_biUnion] at hn
        obtain ⟨t, ht, hmem⟩ := hn
        rw [Finset.mem_range] at ht
        rw [Finset.mem_finsuppAntidiag'] at hmem
        have h1 : n.sum (fun _ e => e) = t := hmem.1
        have h2 : t ≤ d := by omega
        show n.sum (fun _ e => e) ≤ d
        omega
    have hcard' : Fintype.card {n : Fin N →₀ ℕ | (n.sum fun _ e => e) ≤ d} =
        (((Finset.range (d + 1)).biUnion
          (fun t => (Finset.univ : Finset (Fin N)).finsuppAntidiag t) :
          Set (Fin N →₀ ℕ))).toFinset.card := by
      simp only [hset]
      simp
    rw [hcard']
    simp only [Finset.toFinset_coe]
    rw [Finset.card_biUnion]
    · intro t ht s hs hts
      rw [Function.onFun]
      apply Finset.disjoint_left.mpr
      intro n hn1 hn2
      rw [Finset.mem_finsuppAntidiag'] at hn1 hn2
      exact hts (hn1.1.symm.trans hn2.1)
  rw [hcard]
  apply le_of_eq
  have hterm : ∀ t : ℕ, ((Finset.univ : Finset (Fin N)).finsuppAntidiag t).card =
      (N + t - 1).choose t := by
    intro t
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm]
  by_cases hN : N = 0
  · subst hN
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht0
      simp only [zero_add]
      rw [Nat.choose_eq_zero_of_lt (by omega : t - 1 < t)]
    · simp
  · have hNpos : 1 ≤ N := by omega
    have hrewrite : ∀ t : ℕ, (N + t - 1).choose t = (t + (N - 1)).choose (N - 1) := by
      intro t
      have heq : t + (N - 1) = t + (N - 1) := rfl
      have hsum : t + (N - 1) = N + t - 1 := by omega
      rw [← hsum]
      exact Nat.choose_symm_of_eq_add rfl
    simp_rw [hrewrite]
    have hgoal : (d + N).choose N = (d + (N - 1) + 1).choose (N - 1 + 1) := by
      have e1 : d + N = d + (N - 1) + 1 := by omega
      rw [e1]
      congr 2
      omega
    rw [hgoal]
    exact Nat.sum_range_add_choose d (N - 1)

/-- Any submodule of multiples of `prodU * ePoly` of degree `≤ k - r` has
finrank at most `(k + 1 - r).choose (2 * r)`. -/
theorem finrank_le_choose {k r : ℕ} (hr : 1 ≤ r) (W : Submodule ℂ (MvPolynomial (Fin (2 * r)) ℂ))
    (hW : ∀ P ∈ W, prodU * ePoly ∣ P ∧ P.totalDegree ≤ k - r) :
    Module.finrank ℂ W ≤ (k + 1 - r).choose (2 * r) := by
  classical
  have hdeg_prod : (prodU (r := r) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree = r := by
    unfold prodU
    exact totalDegree_prod_X_uIdx Finset.univ ▸ by simp [Fintype.card_fin]
  have hdeg_e : (ePoly (r := r) : MvPolynomial (Fin (2 * r)) ℂ).totalDegree = r - 1 :=
    totalDegree_ePoly hr
  have hne_prod : (prodU (r := r) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := prodU_ne_zero
  have hne_e : (ePoly (r := r) : MvPolynomial (Fin (2 * r)) ℂ) ≠ 0 := ePoly_ne_zero hr
  have hdeg_mul : ((prodU * ePoly : MvPolynomial (Fin (2 * r)) ℂ)).totalDegree = 2 * r - 1 := by
    rw [totalDegree_mul_of_isDomain hne_prod hne_e, hdeg_prod, hdeg_e]
    omega
  by_cases hk : k - r < 2 * r - 1
  · have hWbot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro P hP
      obtain ⟨hdvd, hdegP⟩ := hW P hP
      by_contra hP0
      obtain ⟨H, hH⟩ := hdvd
      have hHne : H ≠ 0 := by
        intro hH0
        apply hP0
        rw [hH, hH0, mul_zero]
      have hdegH : H.totalDegree + (2 * r - 1) ≤ k - r := by
        have h1 : (prodU * ePoly * H).totalDegree =
            (prodU * ePoly).totalDegree + H.totalDegree :=
          totalDegree_mul_of_isDomain (mul_ne_zero hne_prod hne_e) hHne
        have h2 : P.totalDegree = (prodU * ePoly * H).totalDegree := by rw [hH]
        omega
      omega
    rw [hWbot, finrank_bot]
    exact Nat.zero_le _
  · have hdegH_bound : ∀ P ∈ W, ∀ H : MvPolynomial (Fin (2 * r)) ℂ,
        prodU * ePoly * H = P → H.totalDegree ≤ k + 1 - 3 * r := by
      intro P hP H hH
      obtain ⟨hdvd, hdegP⟩ := hW P hP
      have hk' : 2 * r - 1 ≤ k - r := by omega
      have hdeg_mul' : (prodU * ePoly : MvPolynomial (Fin (2 * r)) ℂ).totalDegree =
          2 * r - 1 := hdeg_mul
      by_cases hP0 : P = 0
      · by_cases hH0 : H = 0
        · rw [hH0]
          simp
        · have h1 : (prodU * ePoly * H).totalDegree =
              (prodU * ePoly).totalDegree + H.totalDegree :=
            totalDegree_mul_of_isDomain (mul_ne_zero hne_prod hne_e) hH0
          have hprod0 : (prodU * ePoly * H).totalDegree = 0 := by
            rw [hH, hP0]
            simp
          omega
      · have hHne : H ≠ 0 := by
          intro hH0
          apply hP0
          rw [← hH, hH0, mul_zero]
        have h1 : (prodU * ePoly * H).totalDegree =
            (prodU * ePoly).totalDegree + H.totalDegree :=
          totalDegree_mul_of_isDomain (mul_ne_zero hne_prod hne_e) hHne
        have hprodP : (prodU * ePoly * H).totalDegree = P.totalDegree := by rw [hH]
        omega
    let f : MvPolynomial (Fin (2 * r)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * r)) ℂ :=
      LinearMap.mulLeft ℂ (prodU * ePoly)
    have hWle : W ≤ Submodule.map f
        (restrictTotalDegree (Fin (2 * r)) ℂ (k + 1 - 3 * r)) := by
      intro P hP
      obtain ⟨hdvd, hdegP⟩ := hW P hP
      obtain ⟨H, hH⟩ := hdvd
      rw [Submodule.mem_map]
      refine ⟨H, ?_, ?_⟩
      · rw [mem_restrictTotalDegree]
        exact hdegH_bound P hP H (by rw [hH])
      · show f H = P
        rw [hH]
        rfl
    have hfin1 : Module.finrank ℂ W ≤
        Module.finrank ℂ (Submodule.map f
          (restrictTotalDegree (Fin (2 * r)) ℂ (k + 1 - 3 * r))) :=
      Submodule.finrank_mono hWle
    have hfin2 : Module.finrank ℂ (Submodule.map f
        (restrictTotalDegree (Fin (2 * r)) ℂ (k + 1 - 3 * r))) ≤
        Module.finrank ℂ (restrictTotalDegree (Fin (2 * r)) ℂ (k + 1 - 3 * r)) :=
      Submodule.finrank_map_le f _
    have hfin3 := finrank_restrictTotalDegree_le (2 * r) (k + 1 - 3 * r)
    have hchoose : (k + 1 - 3 * r + 2 * r).choose (2 * r) = (k + 1 - r).choose (2 * r) := by
      congr 2
      omega
    omega

end

end LehmerPi
