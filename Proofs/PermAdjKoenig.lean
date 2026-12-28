import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# König's theorem for nonnegative integer matrices

A square nonnegative integer matrix whose row sums and column sums are all
equal to k is a sum of k permutation matrices. The proof is by induction
on k: Hall's theorem produces a permutation supported on the entries of
the matrix, and subtracting it leaves a matrix with all line sums k - 1.
Matrices here are plain functions Fin n -> Fin n -> Nat, and a permutation
is a bijection f (row -> column).
-/

open Finset

namespace PermAdjKoenig

variable {n : ℕ}

/-- The indicator matrix of a bijection f (row -> column): the 1 in row i
sits in column f i. -/
def permInd (f : Fin n → Fin n) : Fin n → Fin n → ℕ :=
  fun r c => if f r = c then 1 else 0

theorem permInd_le {D : Fin n → Fin n → ℕ} {f : Fin n → Fin n}
    (hf : ∀ i, D i (f i) ≠ 0) (i j : Fin n) : permInd f i j ≤ D i j := by
  unfold permInd
  by_cases h : f i = j
  · rw [if_pos h, ← h]
    exact Nat.one_le_iff_ne_zero.2 (hf i)
  · rw [if_neg h]
    exact Nat.zero_le _

/-- Row sums of permInd f are all 1 when f is injective. -/
theorem sum_permInd_row {f : Fin n → Fin n} (hf : Function.Injective f) (i : Fin n) :
    ∑ j : Fin n, permInd f i j = 1 := by
  unfold permInd
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (by rw [← h])
  · simp

/-- Column sums of permInd f are all 1 when f is surjective. -/
theorem sum_permInd_col {f : Fin n → Fin n} (hn : Function.Bijective f) (j : Fin n) :
    ∑ i : Fin n, permInd f i j = 1 := by
  obtain ⟨i, hi⟩ := hn.2 j
  unfold permInd
  rw [Finset.sum_eq_single i]
  · rw [if_pos hi]
  · intro i' _ hi'
    rw [if_neg]
    intro h
    apply hi'
    have h1 : f i' = f i := by rw [h, hi]
    have hinj : Function.Injective f := hn.injective
    exact hinj h1
  · simp

/-- If every row of D sums to k and every column sums to k, with k positive,
then every set s of rows has at least #s columns meeting the union of the
supports of its rows. -/
theorem card_le_biUnion_card {D : Fin n → Fin n → ℕ} {k : ℕ} (hk : 0 < k)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, D i j = k)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, D i j = k) (s : Finset (Fin n)) :
    #s ≤ #(s.biUnion fun i => {j : Fin n | D i j ≠ 0}) := by
  classical
  have key : #s * k ≤ #(s.biUnion fun i => {j : Fin n | D i j ≠ 0}) * k := by
    have h1 : (∑ i ∈ s, ∑ j : Fin n, D i j) = #s * k := by
      simp [hrow]
    have h2 : (∑ j ∈ s.biUnion (fun i => {j : Fin n | D i j ≠ 0}), ∑ i : Fin n, D i j)
        = #(s.biUnion fun i => {j : Fin n | D i j ≠ 0}) * k := by
      simp [hcol]
    rw [← h1, ← h2]
    have hsub : ∀ i ∈ s, ∀ j ∉ s.biUnion (fun i => {j : Fin n | D i j ≠ 0}), D i j = 0 := by
      intro i hi j hj
      by_contra hne
      exact hj (Finset.mem_biUnion.2 ⟨i, hi, by simp [hne]⟩)
    calc (∑ i ∈ s, ∑ j : Fin n, D i j)
        = ∑ i ∈ s, ∑ j ∈ s.biUnion (fun i => {j : Fin n | D i j ≠ 0}), D i j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (Finset.sum_subset (Finset.subset_univ _)
            (fun j _ hj => hsub i hi j hj)).symm
      _ ≤ ∑ j ∈ s.biUnion (fun i => {j : Fin n | D i j ≠ 0}), ∑ i : Fin n, D i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => Nat.zero_le _)
  exact Nat.le_of_mul_le_mul_right key hk

/-- A matrix with all line sums equal to a positive k has a permutation
supported on its nonzero entries. -/
theorem exists_bijective_supported {D : Fin n → Fin n → ℕ} {k : ℕ} (hk : 0 < k)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, D i j = k)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, D i j = k) :
    ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ i, D i (f i) ≠ 0 := by
  classical
  obtain ⟨g, hg, hg'⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => {j : Fin n | D i j ≠ 0})).1
        (fun s => card_le_biUnion_card hk hrow hcol s)
  refine ⟨g, ?_, fun i => by simpa using hg' i⟩
  exact Finite.injective_iff_bijective.1 hg

/-- König's theorem: D is a sum of k permutation matrices. -/
theorem exists_list_permInd_sum : ∀ {k : ℕ} {D : Fin n → Fin n → ℕ},
    (∀ i : Fin n, ∑ j : Fin n, D i j = k) →
    (∀ j : Fin n, ∑ i : Fin n, D i j = k) →
    ∃ L : List (Fin n → Fin n), (∀ σ ∈ L, Function.Bijective σ) ∧ L.length = k ∧
      ∀ i j, (L.map (fun σ => permInd σ i j)).sum = D i j := by
  intro k
  induction k with
  | zero =>
    intro D hrow _
    refine ⟨[], by simp, rfl, fun i j => ?_⟩
    simp only [List.map_nil, List.sum_nil]
    have h := hrow i
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)] at h
    exact (h j (Finset.mem_univ j)).symm
  | succ k ih =>
    intro D hrow hcol
    obtain ⟨f, hf, hfsupp⟩ := exists_bijective_supported (Nat.succ_pos k) hrow hcol
    have hle : ∀ i j, permInd f i j ≤ D i j := fun i j => permInd_le hfsupp i j
    have hsplit : ∀ i j, D i j = permInd f i j + (D i j - permInd f i j) := by
      intro i j
      exact (Nat.add_sub_cancel' (hle i j)).symm
    have hrow' : ∀ i : Fin n, ∑ j : Fin n, (D i j - permInd f i j) = k := by
      intro i
      have hsum : (∑ j : Fin n, D i j) = (∑ j : Fin n, permInd f i j)
          + ∑ j : Fin n, (D i j - permInd f i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hsplit i j)
      rw [hrow i, sum_permInd_row hf.1 i] at hsum
      omega
    have hcol' : ∀ j : Fin n, ∑ i : Fin n, (D i j - permInd f i j) = k := by
      intro j
      have hsum : (∑ i : Fin n, D i j) = (∑ i : Fin n, permInd f i j)
          + ∑ i : Fin n, (D i j - permInd f i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hsplit i j)
      rw [hcol j, sum_permInd_col hf j] at hsum
      omega
    obtain ⟨L, hLbij, hLlen, hLsum⟩ :=
      ih (D := fun i j => D i j - permInd f i j) hrow' hcol'
    refine ⟨f :: L, ?_, ?_, fun i j => ?_⟩
    · intro σ hσ
      simp only [List.mem_cons] at hσ
      rcases hσ with rfl | hσ
      · exact hf
      · exact hLbij σ hσ
    · simp [hLlen]
    · simp only [List.map_cons, List.sum_cons]
      rw [hLsum i j]
      exact (hsplit i j).symm

end PermAdjKoenig
