import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring

/-!
# The rank of bicomplex matrices (Problem 1 of arXiv:2412.05682)

The bicomplex numbers are isomorphic to `ℂ × ℂ` through the two idempotent components. The set
`O₂` of the paper consists of the elements that are not invertible, so "`ξ ∉ O₂`" is `IsUnit ξ`,
and a square matrix is non-singular if its determinant is invertible.

The rank `rho A` of the paper is the largest `r` such that there is a chain
`B₁ ≼ B₂ ≼ ⋯ ≼ B_r` of non-singular submatrices of `A`, where `B_k` has order `k`. The paper proves
that `rho A = n` if `A` is a non-singular `n × n` matrix without entries in `O₂` and `n ≤ 3`, and asks
if this is true for all `n`. We show that it is false for every `n ≥ 4`.
-/

namespace BicoRank

open Matrix

/-- Bicomplex numbers in idempotent components. -/
abbrev C2 := ℂ × ℂ

/-- There is a chain `B₁ ≼ ⋯ ≼ B_r` of non-singular submatrices of `A`, with `B_{k+1}` given by the
rows `f k` and the columns `g k`. -/
def HasChain {n : ℕ} (A : Matrix (Fin n) (Fin n) C2) (r : ℕ) : Prop :=
  ∃ f g : ∀ k : Fin r, Fin (k + 1) ↪o Fin n,
    (∀ k, IsUnit (A.submatrix (f k) (g k)).det) ∧
    ∀ k l, k ≤ l → Set.range (f k) ⊆ Set.range (f l) ∧ Set.range (g k) ⊆ Set.range (g l)

open Classical in
/-- The rank of the paper. -/
noncomputable def rho {n : ℕ} (A : Matrix (Fin n) (Fin n) C2) : ℕ :=
  Nat.findGreatest (HasChain A) n

/-- A strictly increasing map `Fin n → Fin (n + 1)` leaves out exactly one value. -/
theorem exists_succAbove {n : ℕ} (r : Fin n ↪o Fin (n + 1)) :
    ∃ a : Fin (n + 1), (r : Fin n → Fin (n + 1)) = a.succAbove := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range r := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective r h
    simp at this
  refine ⟨a, (StrictMono.range_inj r.strictMono (Fin.strictMono_succAbove a)).1 ?_⟩
  have h : Finset.univ.image r = Finset.univ.image a.succAbove := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (x := r y) (y := a) (fun h => ha ⟨y, h⟩)
      exact Finset.mem_image.2 ⟨z, Finset.mem_univ _, hz⟩
    · rw [Finset.card_image_of_injective _ r.injective,
        Finset.card_image_of_injective _ Fin.succAbove_right_injective]
  simpa using congrArg (fun s : Finset (Fin (n + 1)) => (s : Set (Fin (n + 1)))) h

/-- If `A` has a non-singular submatrix of order `n`, then its inverse has an invertible entry. -/
theorem exists_isUnit_entry {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : A * B = 1) (r c : Fin n ↪o Fin (n + 1))
    (hd : IsUnit (A.submatrix r c).det) : ∃ i j, IsUnit (B i j) := by
  obtain ⟨a, ha⟩ := exists_succAbove r
  obtain ⟨b, hb⟩ := exists_succAbove c
  rw [ha, hb] at hd
  have h1 : A.adjugate = A.det • B := by
    calc A.adjugate = A.adjugate * (A * B) := by rw [h, Matrix.mul_one]
      _ = A.det • B := by rw [← Matrix.mul_assoc, adjugate_mul, smul_mul, Matrix.one_mul]
  have h2 : IsUnit (A.adjugate b a) := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact (IsUnit.pow _ (isUnit_one.neg)).mul hd
  rw [h1, Matrix.smul_apply, smul_eq_mul] at h2
  exact ⟨b, a, isUnit_of_mul_isUnit_right h2⟩

section Construction

variable (m : ℕ)

/-- `X = I + 2S`, where `S` is the matrix of the `n`-cycle, `n = m + 4`. -/
def X : Matrix (Fin (m + 4)) (Fin (m + 4)) ℂ :=
  fun i j => (if j = i then 1 else 0) + (if j = i + 1 then 2 else 0)

/-- The inverse of `X`. -/
noncomputable def P : Matrix (Fin (m + 4)) (Fin (m + 4)) ℂ :=
  fun i j => (1 - (-2) ^ (m + 4))⁻¹ * (-2) ^ (j - i).val

theorem den_ne_zero : (1 - (-2) ^ (m + 4) : ℂ) ≠ 0 := by
  intro h
  have h1 : ((-2 : ℤ) ^ (m + 4)) = 1 := by
    have h2 : ((-2 : ℂ) ^ (m + 4)) = 1 := (sub_eq_zero.1 h).symm
    exact_mod_cast h2
  have h3 := congrArg Int.natAbs h1
  rw [Int.natAbs_pow] at h3
  have : 1 < 2 ^ (m + 4) := Nat.one_lt_two_pow (by omega)
  simp at h3

theorem P_ne_zero (i j : Fin (m + 4)) : P m i j ≠ 0 :=
  mul_ne_zero (inv_ne_zero (den_ne_zero m)) (pow_ne_zero _ (by norm_num))

theorem X_mul_P : X m * P m = 1 := by
  ext i j
  have h1 : (X m * P m) i j = P m i j + 2 * P m (i + 1) j := by
    simp [Matrix.mul_apply, X, add_mul, Finset.sum_add_distrib, ite_mul]
  rw [h1, Matrix.one_apply]
  have h2 : j - (i + 1) = (j - i) - 1 := by abel
  have h0 := den_ne_zero m
  unfold P
  rw [h2]
  by_cases hij : i = j
  · subst hij
    have h3 : ((i - i - 1 : Fin (m + 4))).val = m + 3 := by
      rw [sub_self, zero_sub]
      exact Fin.coe_neg_one
    rw [h3, sub_self, if_pos rfl]
    simp only [Fin.val_zero, pow_zero, mul_one]
    field_simp
    ring
  · have hd : j - i ≠ 0 := fun h => hij (sub_eq_zero.1 h).symm
    have h3 : (j - i).val = (j - i - 1).val + 1 := by
      have h4 := Fin.val_sub_one_of_ne_zero hd
      have h5 : (j - i).val ≠ 0 := fun h => hd (Fin.ext h)
      omega
    rw [h3, if_neg hij, pow_succ]
    ring

/-- The matrix of the counterexample: the components are `X⁻¹` and `(X S²)⁻¹`. -/
noncomputable def A : Matrix (Fin (m + 4)) (Fin (m + 4)) C2 :=
  fun i j => (P m i j, P m (i - 2) j)

/-- The inverse of `A`. -/
def B : Matrix (Fin (m + 4)) (Fin (m + 4)) C2 := fun i j => (X m i j, X m i (j - 2))

theorem B_mul_A : B m * A m = 1 := by
  have h : ∀ i j, ∑ k, X m i k * P m k j = (1 : Matrix (Fin (m + 4)) (Fin (m + 4)) ℂ) i j := by
    intro i j
    rw [← X_mul_P, Matrix.mul_apply]
  ext i j
  · simp only [Matrix.mul_apply, B, A, Prod.fst_sum, Prod.mk_mul_mk, h]
    simp only [Matrix.one_apply]
    split_ifs <;> rfl
  · simp only [Matrix.mul_apply, B, A, Prod.snd_sum, Prod.mk_mul_mk]
    refine ((Equiv.sum_comp (Equiv.subRight (2 : Fin (m + 4)))
      (fun k => X m i k * P m k j)).trans (h i j)).trans ?_
    simp only [Matrix.one_apply]
    split_ifs <;> rfl

theorem A_mul_B : A m * B m = 1 := mul_eq_one_comm.1 (B_mul_A m)

theorem B_not_isUnit (i j : Fin (m + 4)) : ¬ IsUnit (B m i j) := by
  have e1 : (1 : Fin (m + 4)).val = 1 := Fin.val_one _
  have e2 : (2 : Fin (m + 4)).val = 2 := Fin.val_two
  have n2 : (2 : Fin (m + 4)) ≠ 0 := fun h => by
    have h3 := congrArg Fin.val h
    rw [e2] at h3
    simp at h3
  have n12 : (1 : Fin (m + 4)) ≠ 2 := fun h => by
    have h3 := congrArg Fin.val h
    rw [e1, e2] at h3
    simp at h3
  have n3 : (1 + 2 : Fin (m + 4)) ≠ 0 := fun h => by
    have h3 := congrArg Fin.val h
    rw [Fin.val_add, e1, e2, Nat.mod_eq_of_lt (by omega)] at h3
    simp at h3
  have key : ∀ k, X m i k ≠ 0 → k = i ∨ k = i + 1 := by
    intro k hk
    by_contra h
    push Not at h
    exact hk (by simp [X, h.1, h.2])
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  rintro ⟨h1, h2⟩
  rcases key _ h1 with h | h <;> rcases key _ h2 with h' | h' <;>
    rw [h, sub_eq_iff_eq_add] at h'
  · exact n2 (left_eq_add.1 h')
  · rw [add_assoc] at h'
    exact n3 (left_eq_add.1 h')
  · exact n12 (add_left_cancel h')
  · exact n2 (left_eq_add.1 h')

theorem no_minor (r c : Fin (m + 3) ↪o Fin (m + 4)) : ¬ IsUnit ((A m).submatrix r c).det := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_isUnit_entry (A_mul_B m) r c h
  exact B_not_isUnit m i j hij

end Construction

/-- For every `n ≥ 4` there is a non-singular bicomplex `n × n` matrix without entries in `O₂` whose
rank is at most `n - 2`. So the answer to Problem 1 of arXiv:2412.05682 is negative. -/
theorem exists_rho_le (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) C2,
      IsUnit A.det ∧ (∀ i j, IsUnit (A i j)) ∧ rho A ≤ n - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨A m, Matrix.isUnit_det_of_right_inverse (A_mul_B m), fun i j => ?_, ?_⟩
  · exact Prod.isUnit_iff.2 ⟨(P_ne_zero m _ _).isUnit, (P_ne_zero m _ _).isUnit⟩
  · by_contra h
    have h1 : m + 2 < rho (A m) := by omega
    obtain ⟨f, g, hu, -⟩ : HasChain (A m) (rho (A m)) := by
      classical
      exact Nat.findGreatest_of_ne_zero rfl (by unfold rho at h1; omega)
    exact no_minor m (f ⟨m + 2, h1⟩) (g ⟨m + 2, h1⟩) (hu ⟨m + 2, h1⟩)

end BicoRank
