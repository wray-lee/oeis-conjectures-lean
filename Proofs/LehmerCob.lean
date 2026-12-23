import Proofs.LehmerCob_Span
import Proofs.LehmerCob_Count
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A lower bound for the dimension of the space of homomesic pattern combinations

`homSpace k n` is the space of rational vectors `c` indexed by the patterns of length `k` such that
`∑ c α * [α]` has the same average on every orbit of Lehmer code rotation on `S_n`. For
`n ≥ (k + 2) ^ 2` its dimension is at least `∑ r, (k + 1 - r).choose (2 * r)`.
-/

open Finset

namespace LehmerHomomesy

/-- The rational combination of pattern counts with coefficients `c`. -/
noncomputable def patComb {k n : ℕ} (c : Equiv.Perm (Fin k) → ℚ) (σ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ pat, c pat * (occClassical pat σ : ℚ)

/-- The coefficient vectors whose combination has the same average on every orbit. -/
noncomputable def homSpace (k n : ℕ) : Submodule ℚ (Equiv.Perm (Fin k) → ℚ) where
  carrier := {c | ∀ σ τ : Equiv.Perm (Fin n),
    (∑ x ∈ orbitFinset σ, patComb c x) / (orbitFinset σ).card =
      (∑ x ∈ orbitFinset τ, patComb c x) / (orbitFinset τ).card}
  zero_mem' := fun σ τ => by simp [patComb]
  add_mem' := fun {c d} hc hd σ τ => by
    have h : ∀ x : Equiv.Perm (Fin n), patComb (c + d) x = patComb c x + patComb d x := fun x => by
      simp [patComb, add_mul, sum_add_distrib]
    simp only [h, sum_add_distrib, add_div, hc σ τ, hd σ τ]
  smul_mem' := fun q c hc σ τ => by
    have h : ∀ x : Equiv.Perm (Fin n), patComb (q • c) x = q * patComb c x := fun x => by
      simp [patComb, mul_sum, mul_assoc]
    simp only [h, ← mul_sum, mul_div_assoc, hc σ τ]

/-- An integer vector lies in `homSpace` exactly when its combination is homomesic. -/
theorem intCast_mem_homSpace {k n : ℕ} (c : Equiv.Perm (Fin k) → ℤ) :
    (fun p => (c p : ℚ)) ∈ homSpace k n ↔
      IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => ∑ pat, c pat * (occClassical pat σ : ℤ)) := by
  have hpos : ∀ σ : Equiv.Perm (Fin n), ((orbitFinset σ).card : ℚ) ≠ 0 := fun σ => by
    rw [orbitFinset_card]
    exact_mod_cast (orbitPeriod_pos n).ne'
  have hcast : ∀ σ : Equiv.Perm (Fin n),
      ∑ x ∈ orbitFinset σ, patComb (fun p => (c p : ℚ)) x =
        ((∑ x ∈ orbitFinset σ, ∑ pat, c pat * (occClassical pat x : ℤ) : ℤ) : ℚ) := fun σ => by
    push_cast [patComb]; rfl
  refine forall_congr' fun σ => forall_congr' fun τ => ?_
  rw [hcast, hcast, div_eq_div_iff (hpos σ) (hpos τ)]
  exact_mod_cast Iff.rfl

/-- Every permutation of `Fin n` contains exactly `n.choose k` patterns of length `k`. -/
theorem sum_occClassical {k n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ pat : Equiv.Perm (Fin k), occClassical pat σ = n.choose k := by
  classical
  have h := LehmerProduct.card_super (n := n) (k := k) ∅ (by simp)
  simp only [empty_subset, and_true, card_empty, Nat.sub_zero] at h
  rw [← h]
  unfold occClassical occGen
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun idx _ => ?_
  by_cases hidx : StrictMono idx
  · simp only [isOccGen_classical_iff σ _ hidx, hidx, sum_ite_eq', mem_univ, ite_true]
  · rw [if_neg hidx]
    exact sum_eq_zero fun τ _ => if_neg fun ho => hidx ho.1

/-- The vector of a coboundary, or the constant vector for `none`. -/
noncomputable def cobVec {k n : ℕ} (hkn : k ≤ n) : Option (CobIndex k) → Equiv.Perm (Fin k) → ℤ
  | none => fun _ => 1
  | some j => (cob_mem_pattern_span j.a j.b j.hb j.hsum hkn).choose_spec.choose

theorem cobVec_mem {k n : ℕ} (hkn : k ≤ n) (o : Option (CobIndex k)) :
    (fun p => (cobVec hkn o p : ℚ)) ∈ homSpace k n := by
  rw [intCast_mem_homSpace]
  cases o with
  | none =>
    refine isHomomesicZ_congr (f := fun _ => (n.choose k : ℤ)) (fun σ => ?_) (isHomomesicZ_const _)
    simp only [cobVec, one_mul]
    exact_mod_cast (sum_occClassical (k := k) σ).symm
  | some j =>
    have h := (cob_mem_pattern_span j.a j.b j.hb j.hsum hkn).choose_spec.choose_spec.2
    exact isHomomesicZ_congr (fun σ => (h σ).symm) (isHomomesicZ_smul (cob_homomesic j.a j.b) _)

theorem cobVec_linearIndependent {k n : ℕ} (hkn : k ≤ n) (hn : (k + 2) ^ 2 ≤ n) :
    LinearIndependent ℚ (fun o : Option (CobIndex k) => fun p => (cobVec hkn o p : ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- evaluate the relation on `S_n`
  let D : CobIndex k → ℤ := fun j => (cob_mem_pattern_span j.a j.b j.hb j.hsum hkn).choose
  have hD : ∀ j, D j ≠ 0 := fun j =>
    (cob_mem_pattern_span j.a j.b j.hb j.hsum hkn).choose_spec.choose_spec.1
  have hcob : ∀ j (σ : Equiv.Perm (Fin n)),
      patComb (fun p => (cobVec hkn (some j) p : ℚ)) σ = D j * cob j.a j.b σ := fun j σ => by
    have h := (cob_mem_pattern_span j.a j.b j.hb j.hsum hkn).choose_spec.choose_spec.2 σ
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at h'
    exact h'
  have hone : ∀ σ : Equiv.Perm (Fin n),
      patComb (fun p => (cobVec hkn none p : ℚ)) σ = n.choose k := fun σ => by
    simp only [patComb, cobVec, Int.cast_one, one_mul]
    exact_mod_cast sum_occClassical (k := k) σ
  have hrel : ∀ σ : Equiv.Perm (Fin n), g none * n.choose k +
      ∑ j, g (some j) * D j * cob j.a j.b σ = 0 := fun σ => by
    have h0 : patComb (∑ o, g o • fun p => (cobVec hkn o p : ℚ)) σ = 0 := by
      rw [hg]; simp [patComb]
    have h1 : patComb (∑ o, g o • fun p => (cobVec hkn o p : ℚ)) σ =
        ∑ o, g o * patComb (fun p => (cobVec hkn o p : ℚ)) σ := by
      simp only [patComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    rw [h1, Fintype.sum_option, hone] at h0
    simpa only [hcob, mul_assoc] using h0
  obtain ⟨h1, h2⟩ := cob_indep hn (fun j => g (some j) * D j) (-(g none * n.choose k))
    fun σ => by linarith [hrel σ]
  have hch : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  intro o
  cases o with
  | none => simpa [hch] using h2
  | some j =>
    have h := congrFun h1 j
    simpa [hD j] using h

/-- **Lower bound.** For `n ≥ (k + 2) ^ 2` the space of homomesic combinations of patterns of
length `k` has dimension at least `∑ r ≤ k, (k + 1 - r).choose (2 * r)`. -/
theorem le_finrank_homSpace {k n : ℕ} (hn : (k + 2) ^ 2 ≤ n) :
    ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r) ≤ Module.finrank ℚ (homSpace k n) := by
  have hkn : k ≤ n := by nlinarith
  have hcard : Fintype.card (Option (CobIndex k)) =
      ∑ r ∈ range (k + 1), (k + 1 - r).choose (2 * r) := by
    rw [Fintype.card_option, card_elems, sum_range_eq_add_Ico _ (Nat.succ_pos k), add_comm]
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.choose_zero_right]
    congr 1
  rw [← hcard]
  let v : Option (CobIndex k) → homSpace k n := fun o => ⟨_, cobVec_mem hkn o⟩
  have hv : LinearIndependent ℚ v :=
    LinearIndependent.of_comp (homSpace k n).subtype (cobVec_linearIndependent hkn hn)
  exact hv.fintype_card_le_finrank

end LehmerHomomesy
