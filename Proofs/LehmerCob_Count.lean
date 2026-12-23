import Proofs.LehmerCob_Indep
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of coboundary indices

`CobIndex k` has `∑ r ∈ Icc 1 k, (k + 1 - r).choose (2 * r)` elements.
-/

open Finset

namespace LehmerHomomesy

/-- The number of functions `ι → ℕ` with sum at most `N`. -/
theorem card_simplex (ι : Type) [Fintype ι] (N : ℕ) :
    Nat.card {w : ι → ℕ // ∑ i, w i ≤ N} = (N + Fintype.card ι).choose (Fintype.card ι) := by
  classical
  let e : {w : ι → ℕ // ∑ i, w i ≤ N} ≃ ↥(finsuppAntidiag (univ : Finset (Option ι)) N) :=
    { toFun := fun w => ⟨Finsupp.equivFunOnFinite.symm fun o => o.elim (N - ∑ i, w.1 i) w.1, by
        rw [mem_finsuppAntidiag]
        refine ⟨?_, subset_univ _⟩
        rw [Fintype.sum_option]
        simpa using Nat.sub_add_cancel w.2⟩
      invFun := fun f => ⟨fun i => f.1 (some i), by
        have h := (mem_finsuppAntidiag.mp f.2).1
        rw [Fintype.sum_option] at h
        change ∑ i, f.1 (some i) ≤ N
        omega⟩
      left_inv := fun w => Subtype.ext (funext fun i => by simp)
      right_inv := fun f => Subtype.ext (Finsupp.ext fun o => by
        have h := (mem_finsuppAntidiag.mp f.2).1
        rw [Fintype.sum_option] at h
        cases o with
        | none => change N - ∑ i, f.1 (some i) = f.1 none; omega
        | some i => rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option,
    show Fintype.card ι + 1 + N - 1 = N + Fintype.card ι by omega]
  exact Nat.choose_symm_add

/-- An index is a length `r` together with `2 r` free natural numbers `a i` and `b i - 2`. -/
def cobIndexEquiv (k : ℕ) : CobIndex k ≃
    Σ r : ↥(Icc 1 k), {w : Fin r.1 ⊕ Fin r.1 → ℕ // ∑ i, w i + 3 * r.1 ≤ k + 1} where
  toFun j := by
    have h : ∑ i, (j.b i - 2) + 2 * j.r = ∑ i, j.b i := by
      have h1 : ∑ i, (j.b i - 2) + ∑ _i : Fin j.r, 2 = ∑ i, j.b i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (j.hb i)
      simpa [mul_comm] using h1
    refine ⟨⟨j.r, mem_Icc.mpr ⟨j.hr, ?_⟩⟩, ⟨Sum.elim j.a fun i => j.b i - 2, ?_⟩⟩
    · have := j.hsum; have := j.hr; omega
    · have := j.hsum
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      omega
  invFun x :=
    { r := x.1.1
      a := fun i => x.2.1 (.inl i)
      b := fun i => x.2.1 (.inr i) + 2
      hr := (mem_Icc.mp x.1.2).1
      hb := fun i => Nat.le_add_left _ _
      hsum := by
        have h := x.2.2
        rw [Fintype.sum_sum_type] at h
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        omega }
  left_inv j := by
    obtain ⟨r, a, b, hr, hb, hs⟩ := j
    have h : (fun i => b i - 2 + 2) = b := funext fun i => Nat.sub_add_cancel (hb i)
    simp only [Sum.elim_inl, Sum.elim_inr, h]
  right_inv x := by
    obtain ⟨⟨r, hr⟩, w, hw⟩ := x
    have h : Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i) + 2 - 2) = w :=
      funext fun i => by cases i <;> simp
    simp only [h]

theorem card_elems (k : ℕ) :
    Fintype.card (CobIndex k) = ∑ r ∈ Icc 1 k, (k + 1 - r).choose (2 * r) := by
  classical
  have hW : ∀ r : ℕ, 1 ≤ r →
      Nat.card {w : Fin r ⊕ Fin r → ℕ // ∑ i, w i + 3 * r ≤ k + 1} =
        (k + 1 - r).choose (2 * r) := by
    intro r hr
    by_cases h : 3 * r ≤ k + 1
    · have h1 := card_simplex (Fin r ⊕ Fin r) (k + 1 - 3 * r)
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul,
        show k + 1 - 3 * r + 2 * r = k + 1 - r by omega] at h1
      rw [← h1]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun w => by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      have : IsEmpty {w : Fin r ⊕ Fin r → ℕ // ∑ i, w i + 3 * r ≤ k + 1} :=
        ⟨fun w => by have := w.2; omega⟩
      exact Nat.card_of_isEmpty
  have : Finite (Σ r : ↥(Icc 1 k), {w : Fin r.1 ⊕ Fin r.1 → ℕ // ∑ i, w i + 3 * r.1 ≤ k + 1}) :=
    Finite.of_equiv _ (cobIndexEquiv k)
  have : ∀ r : ↥(Icc 1 k), Finite {w : Fin r.1 ⊕ Fin r.1 → ℕ // ∑ i, w i + 3 * r.1 ≤ k + 1} :=
    fun r => Finite.of_injective
      (Sigma.mk (β := fun r : ↥(Icc 1 k) =>
        {w : Fin r.1 ⊕ Fin r.1 → ℕ // ∑ i, w i + 3 * r.1 ≤ k + 1}) r) sigma_mk_injective
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (cobIndexEquiv k), Nat.card_sigma]
  rw [← sum_coe_sort (Icc 1 k)]
  exact sum_congr rfl fun r _ => hW r.1 (mem_Icc.mp r.2).1

end LehmerHomomesy
