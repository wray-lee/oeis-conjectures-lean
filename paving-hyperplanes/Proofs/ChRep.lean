import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# A real curve on which dependence is governed by the sum in a cyclic group

For `z` on the unit circle let `w z = (1 + z ^ r, z, …, z ^ (r - 1))`. Distinct `z₁, …, z_r` give
dependent vectors if and only if `(-1) ^ r ∏ z_i = 1`. After a rescaling, complex conjugation
permutes the coordinates of these vectors, so real and complex dependence agree.
-/

namespace CH

open Polynomial Finset

/-- The vector `(1 + z ^ r, z, …, z ^ (r - 1))` with `r = m + 1`. -/
def w (m : ℕ) (z : ℂ) : Fin (m + 1) → ℂ :=
  fun k => if (k : ℕ) = 0 then 1 + z ^ (m + 1) else z ^ (k : ℕ)

/-- The polynomial with coefficient vector `v`. -/
noncomputable def P {m : ℕ} (v : Fin (m + 1) → ℂ) : ℂ[X] :=
  C (v 0) * (1 + X ^ (m + 1)) + ∑ k : Fin m, C (v k.succ) * X ^ ((k : ℕ) + 1)

theorem eval_P {m : ℕ} (v : Fin (m + 1) → ℂ) (z : ℂ) : (P v).eval z = ∑ k, w m z k * v k := by
  rw [Fin.sum_univ_succ, P, eval_add, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, w, Fin.val_zero, Fin.val_succ,
    Nat.succ_ne_zero, ite_true, ite_false]
  exact congrArg₂ _ (mul_comm _ _) (sum_congr rfl fun k _ => mul_comm _ _)

theorem coeff_P {m : ℕ} (v : Fin (m + 1) → ℂ) (j : ℕ) : (P v).coeff j =
    v 0 * ((if j = 0 then 1 else 0) + if j = m + 1 then 1 else 0) +
      ∑ k : Fin m, if j = (k : ℕ) + 1 then v k.succ else 0 := by
  simp [P, coeff_one, coeff_X_pow]

theorem coeff_P_zero {m : ℕ} (v : Fin (m + 1) → ℂ) : (P v).coeff 0 = v 0 := by
  rw [coeff_P]; simp

theorem coeff_P_top {m : ℕ} (v : Fin (m + 1) → ℂ) : (P v).coeff (m + 1) = v 0 := by
  rw [coeff_P, sum_eq_zero]
  · simp
  · intro k _
    rw [ite_eq_right (by have := k.2; omega)]

theorem coeff_P_mid {m : ℕ} (v : Fin (m + 1) → ℂ) (k : Fin m) :
    (P v).coeff ((k : ℕ) + 1) = v k.succ := by
  rw [coeff_P, sum_eq_single k]
  · have := k.2
    simp
    omega
  · intro b _ hb
    rw [ite_eq_right]
    intro h
    exact hb (Fin.ext (by omega))
  · simp

theorem coeff_P_high {m : ℕ} (v : Fin (m + 1) → ℂ) {j : ℕ} (hj : m + 1 < j) :
    (P v).coeff j = 0 := by
  rw [coeff_P, sum_eq_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · intro k _
    rw [ite_eq_right (by have := k.2; omega)]

/-- The product of the linear factors. -/
noncomputable def L {m : ℕ} (z : Fin (m + 1) → ℂ) : ℂ[X] := ∏ i, (X - C (z i))

theorem L_natDegree {m : ℕ} (z : Fin (m + 1) → ℂ) : (L z).natDegree = m + 1 := by
  rw [L, natDegree_finsetProd_X_sub_C_eq_card]; simp

theorem L_monic {m : ℕ} (z : Fin (m + 1) → ℂ) : (L z).Monic := monic_prod_X_sub_C _ _

theorem L_coeff_top {m : ℕ} (z : Fin (m + 1) → ℂ) : (L z).coeff (m + 1) = 1 := by
  have := (L_monic z).coeff_natDegree
  rwa [L_natDegree] at this

theorem L_coeff_zero {m : ℕ} (z : Fin (m + 1) → ℂ) :
    (L z).coeff 0 = (-1) ^ (m + 1) * ∏ i, z i := by
  rw [coeff_zero_eq_eval_zero, L, eval_prod]
  simp [prod_neg]

theorem L_root {m : ℕ} (z : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : (L z).eval (z i) = 0 := by
  rw [L, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

/-- The matrix with rows `w (z i)`. -/
def W {m : ℕ} (z : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i => w m (z i)

theorem det_W {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : Function.Injective z) :
    (W z).det = 0 ↔ (-1) ^ (m + 1) * ∏ i, z i = 1 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    have hroot : ∀ i, (P v).eval (z i) = 0 := fun i => by
      rw [eval_P]; exact congrFun h i
    have hQ : P v - C (v 0) * L z = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ (v := z) hz.injOn ?_ ?_
      · rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
        intro j hj
        rw [coeff_sub, coeff_C_mul]
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [coeff_P_top, L_coeff_top, mul_one, sub_self]
        · rw [coeff_P_high v hj, coeff_eq_zero_of_natDegree_lt (by rw [L_natDegree]; exact hj),
            mul_zero, sub_self]
      · intro i _
        rw [eval_sub, hroot, eval_mul, L_root, mul_zero, sub_self]
    have hPL := sub_eq_zero.1 hQ
    have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      rw [h0, C_0, zero_mul] at hPL
      ext k
      refine Fin.cases h0 (fun k => ?_) k
      rw [← coeff_P_mid v k, hPL]; simp
    have h1 := congrArg (fun p => p.coeff 0) hPL
    simp only [coeff_C_mul, coeff_P_zero, L_coeff_zero] at h1
    exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h1)).symm
  · intro h
    refine ⟨fun k => (L z).coeff k, fun h0 => ?_, ?_⟩
    · have := congrFun h0 0
      simp only [Fin.val_zero, L_coeff_zero, h, Pi.zero_apply] at this
      exact one_ne_zero this
    · have hP : P (fun k : Fin (m + 1) => (L z).coeff k) = L z := by
        ext j
        rcases Nat.lt_trichotomy j (m + 1) with hj | rfl | hj
        · rcases j with _ | j
          · rw [coeff_P_zero]; rfl
          · exact coeff_P_mid _ (⟨j, by omega⟩ : Fin m)
        · rw [coeff_P_top, L_coeff_top]
          simp only [Fin.val_zero, L_coeff_zero, h]
        · rw [coeff_P_high _ hj, coeff_eq_zero_of_natDegree_lt (by rw [L_natDegree]; exact hj)]
      ext i
      have := eval_P (fun k : Fin (m + 1) => (L z).coeff k) (z i)
      rw [hP, L_root] at this
      exact this.symm

theorem indep_top {m : ℕ} {z : Fin (m + 1) → ℂ} (hz : Function.Injective z) :
    LinearIndependent ℂ (fun i => w m (z i)) ↔ (-1) ^ (m + 1) * ∏ i, z i ≠ 1 := by
  rw [Ne, ← det_W hz]
  have h : LinearIndependent ℂ (W z).row ↔ (W z).det ≠ 0 := by
    rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact h

/-- At most `m` distinct nonzero numbers give independent vectors. -/
theorem indep_small {m k : ℕ} (hk : k ≤ m) {z : Fin k → ℂ} (hz : Function.Injective z)
    (h0 : ∀ i, z i ≠ 0) : LinearIndependent ℂ (fun i => w m (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : (fun i => g i * z i) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz fun j => ?_
    have h2 := congrFun hg (⟨(j : ℕ) + 1, by have := j.2; omega⟩ : Fin (m + 1))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, Nat.succ_ne_zero, ite_false,
      Pi.zero_apply] at h2
    rw [← h2]
    exact sum_congr rfl fun i _ => by ring
  intro i
  exact (mul_eq_zero.1 (congrFun h1 i)).resolve_right (h0 i)

/-! ### Descent to the reals -/

/-- The rescaled vector; `s` is a square root of `z`. -/
noncomputable def u (m : ℕ) (s : ℂ) : Fin (m + 1) → ℂ := (starRingEnd ℂ s) ^ (m + 1) • w m (s ^ 2)

theorem conj_mul {s : ℂ} (hs : ‖s‖ = 1) : starRingEnd ℂ s * s = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; simp

theorem u_conj (m : ℕ) (k : Fin (m + 1)) : ∃ k' : Fin (m + 1), ∀ s : ℂ, ‖s‖ = 1 →
    starRingEnd ℂ (u m s k) = u m s k' := by
  by_cases hk : (k : ℕ) = 0
  · refine ⟨k, fun s hs => ?_⟩
    have h := conj_mul hs
    simp only [u, w, Pi.smul_apply, smul_eq_mul, hk, ite_true, map_mul, map_pow, map_add, map_one,
      Complex.conj_conj]
    generalize starRingEnd ℂ s = t at *
    have h1 : t ^ (m + 1) * s ^ (m + 1) = 1 := by rw [← mul_pow, h, one_pow]
    have e1 : (t ^ 2) ^ (m + 1) = t ^ (m + 1) * t ^ (m + 1) := by ring
    have e2 : (s ^ 2) ^ (m + 1) = s ^ (m + 1) * s ^ (m + 1) := by ring
    rw [e1, e2]
    linear_combination (t ^ (m + 1) - s ^ (m + 1)) * h1
  · have hk2 := k.2
    refine ⟨⟨m + 1 - k, by omega⟩, fun s hs => ?_⟩
    have h := conj_mul hs
    have hne : m + 1 - (k : ℕ) ≠ 0 := by omega
    simp only [u, w, Pi.smul_apply, smul_eq_mul, hk, hne, ite_false, map_mul, map_pow,
      Complex.conj_conj]
    generalize starRingEnd ℂ s = t at *
    obtain ⟨j, hj⟩ : ∃ j, m + 1 = (k : ℕ) + j := ⟨m + 1 - k, by omega⟩
    have hp : ∀ x : ℂ, x ^ (m + 1) = x ^ (k : ℕ) * x ^ j := fun x =>
      (congrArg (x ^ ·) hj).trans (pow_add _ _ _)
    rw [show m + 1 - (k : ℕ) = j by omega, hp s, hp t]
    have h1 : t ^ (k : ℕ) * s ^ (k : ℕ) = 1 := by rw [← mul_pow, h, one_pow]
    have h2 : t ^ j * s ^ j = 1 := by rw [← mul_pow, h, one_pow]
    have e1 : s ^ (k : ℕ) * s ^ j * (t ^ 2) ^ (k : ℕ) =
      (t ^ (k : ℕ) * s ^ (k : ℕ)) * (s ^ j * t ^ (k : ℕ)) := by ring
    have e2 : t ^ (k : ℕ) * t ^ j * (s ^ 2) ^ j =
      (t ^ j * s ^ j) * (s ^ j * t ^ (k : ℕ)) := by ring
    rw [e1, e2, h1, h2]

theorem real_iff {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    LinearIndependent ℝ (fun i => u m (s i)) ↔ LinearIndependent ℂ (fun i => u m (s i)) := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    have h1 : ∀ k, ∑ i, g i * u m (s i) k = 0 := fun k => by
      have := congrFun hg k
      simpa [Finset.sum_apply] using this
    have h2 : ∀ k, ∑ i, starRingEnd ℂ (g i) * u m (s i) k = 0 := fun k => by
      obtain ⟨k', hk'⟩ := u_conj m k
      have := congrArg (starRingEnd ℂ) (h1 k')
      rw [map_sum, map_zero] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hk' (s i) (hs i), Complex.conj_conj]
    have hre : ∀ i, (g i).re = 0 := by
      refine h (fun i => (g i).re) ?_
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
      have : ∀ i, (((g i).re : ℝ) : ℂ) = (g i + starRingEnd ℂ (g i)) / 2 := fun i => by
        rw [Complex.add_conj]; push_cast; ring
      simp only [this, add_div, add_mul, sum_add_distrib, div_mul_eq_mul_div, ← sum_div, h1, h2]
      simp
    have him : ∀ i, (g i).im = 0 := by
      refine h (fun i => (g i).im) ?_
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
      have : ∀ i, (((g i).im : ℝ) : ℂ) = (g i - starRingEnd ℂ (g i)) / (2 * Complex.I) :=
        fun i => by
          rw [Complex.sub_conj]
          field_simp
          push_cast; ring
      simp only [this, sub_div, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div, h1, h2]
      simp
    exact fun i => Complex.ext (hre i) (him i)
  · exact fun h => h.restrict_scalars (by
      intro a b hab
      simpa using hab)

theorem u_iff_w {ι : Type*} {m : ℕ} {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    LinearIndependent ℂ (fun i => u m (s i)) ↔ LinearIndependent ℂ (fun i => w m (s i ^ 2)) := by
  have hne : ∀ i, (starRingEnd ℂ (s i)) ^ (m + 1) ≠ 0 := fun i =>
    pow_ne_zero _ (left_ne_zero_of_mul (by rw [conj_mul (hs i)]; exact one_ne_zero))
  exact LinearIndependent.units_smul_iff (fun i => w m (s i ^ 2)) fun i => Units.mk0 _ (hne i)

/-! ### The matroid -/

theorem toCircle_sum {α : Type*} {n : ℕ} [NeZero n] (f : α → ZMod n) (I : Finset α) :
    (ZMod.toCircle (∑ a ∈ I, f a) : ℂ) = ∏ a ∈ I, (ZMod.toCircle (f a) : ℂ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

theorem exists_points {α : Type*} {n : ℕ} [NeZero n] (e : α ≃ ZMod n) (m : ℕ) (c : ZMod n) :
    ∃ s : α → ℂ, (∀ a, ‖s a‖ = 1) ∧ (Function.Injective fun a => s a ^ 2) ∧
      ∀ I : Finset α, #I = m + 1 →
        ((-1) ^ (m + 1) * ∏ a ∈ I, s a ^ 2 = 1 ↔ ∑ a ∈ I, e a = c) := by
  have hnorm : ∀ x : ZMod n, ‖(ZMod.toCircle x : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  have hroot : ∀ z : ℂ, ‖z‖ = 1 → ∀ k, 0 < k → ∃ y : ℂ, ‖y‖ = 1 ∧ y ^ k = z := by
    intro z hz k hk
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hk
    refine ⟨y, ?_, hy⟩
    have : ‖y‖ ^ k = 1 := by rw [← norm_pow, hy, hz]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) hk.ne').1 this
  obtain ⟨o, ho1, ho2⟩ := hroot ((-1) ^ (m + 1) * (ZMod.toCircle (-c) : ℂ))
    (by rw [norm_mul, hnorm]; simp) (m + 1) (Nat.succ_pos m)
  have ho0 : o ≠ 0 := by intro h; rw [h] at ho1; simp at ho1
  have hs : ∀ a, ∃ y : ℂ, ‖y‖ = 1 ∧ y ^ 2 = o * (ZMod.toCircle (e a) : ℂ) := fun a =>
    hroot _ (by rw [norm_mul, ho1, hnorm, one_mul]) 2 (by norm_num)
  choose s hs1 hs2 using hs
  refine ⟨s, hs1, ?_, ?_⟩
  · intro a b hab
    simp only [hs2] at hab
    have h1 := mul_left_cancel₀ ho0 hab
    exact e.injective (ZMod.injective_toCircle (Circle.ext h1))
  · intro I hI
    have h1 : ∏ a ∈ I, s a ^ 2 = o ^ (m + 1) * (ZMod.toCircle (∑ a ∈ I, e a) : ℂ) := by
      simp only [hs2, prod_mul_distrib, prod_const, hI]
      rw [toCircle_sum]
    have h2 : (-1 : ℂ) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
    have h3 : (-1) ^ (m + 1) * ∏ a ∈ I, s a ^ 2 =
        (ZMod.toCircle (-c + ∑ a ∈ I, e a) : ℂ) := by
      rw [h1, ho2, AddChar.map_add_eq_mul, Circle.coe_mul]
      linear_combination ((ZMod.toCircle (-c) : ℂ) * (ZMod.toCircle (∑ a ∈ I, e a) : ℂ)) * h2
    rw [h3]
    constructor
    · intro h
      have h4 : ZMod.toCircle (-c + ∑ a ∈ I, e a) = ZMod.toCircle (0 : ZMod n) := by
        rw [AddChar.map_zero_eq_one]; exact Circle.ext (by rw [h]; simp)
      have := ZMod.injective_toCircle h4
      rwa [neg_add_eq_zero, eq_comm] at this
    · intro h
      rw [h, neg_add_cancel, AddChar.map_zero_eq_one]; simp

/-- For all `n`, `m` and `c` there is a real vector matroid whose independent sets are the sets
with at most `m` elements and the `(m + 1)`-subsets whose sum is not `c`. -/
theorem exists_matroid {α : Type*} {n : ℕ} [NeZero n] (e : α ≃ ZMod n) (m : ℕ) (c : ZMod n) :
    ∃ M : Matroid α, M.E = Set.univ ∧ M.IsRepresentableOver ℝ ∧ ∀ I : Finset α,
      M.Indep (I : Set α) ↔ #I ≤ m ∨ (#I = m + 1 ∧ ∑ a ∈ I, e a ≠ c) := by
  classical
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_points e m c
  refine ⟨Matroid.vectorMatroid ℝ (fun a => u m (s a)) Set.univ, rfl,
    Matroid.vectorMatroid_isRepresentableOver ℝ _ _, fun I => ?_⟩
  rw [Matroid.vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _)]
  have h1 : LinearIndependent ℝ (fun x : (I : Set α) => u m (s x)) ↔
      LinearIndependent ℂ (fun x : I => w m (s x ^ 2)) := by
    rw [← u_iff_w fun x : I => hs1 x]
    exact real_iff (ι := I) fun x => hs1 x
  rw [h1]
  have h2 : ∀ {k : ℕ}, #I = k → ∃ t : Fin k ≃ I,
      (LinearIndependent ℂ (fun x : I => w m (s x ^ 2)) ↔
        LinearIndependent ℂ (fun i : Fin k => w m (s (t i) ^ 2))) := by
    rintro k rfl
    exact ⟨I.equivFin.symm, (linearIndependent_equiv I.equivFin.symm).symm⟩
  have hinj : ∀ {k : ℕ} (t : Fin k ≃ I), Function.Injective fun i => s (t i) ^ 2 :=
    fun t i j h => t.injective (Subtype.ext (hs2 h))
  rcases Nat.lt_trichotomy #I (m + 1) with h | h | h
  · obtain ⟨t, ht⟩ := h2 rfl
    rw [ht]
    refine iff_of_true (indep_small (by omega) (hinj t) fun i => ?_) (Or.inl (by omega))
    refine pow_ne_zero _ fun h0 => ?_
    have := hs1 (t i)
    rw [h0] at this
    simp at this
  · obtain ⟨t, ht⟩ := h2 h
    rw [ht, indep_top (hinj t)]
    have h3 : ∏ i, s (t i) ^ 2 = ∏ a ∈ I, s a ^ 2 := by
      rw [← prod_coe_sort I fun a => s a ^ 2]
      exact Equiv.prod_comp t fun x : I => s x ^ 2
    rw [h3, Ne, hs3 I h]
    constructor
    · exact fun h4 => Or.inr ⟨h, h4⟩
    · rintro (h4 | h4)
      · omega
      · exact h4.2
  · refine iff_of_false (fun h3 => ?_) (by omega)
    have := h3.fintype_card_le_finrank
    simp at this
    omega

end CH
