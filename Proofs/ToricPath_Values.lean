import Proofs.ToricPath_Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi

/-! Values form of the classical pattern count sums.

For a permutation `q` of `Fin k`, `patternCount q σ` counts the occurrences of the
pattern `q` in `σ`. Summing a function `H` of the left-to-right order over all
patterns with weight `patternCount q σ` counts, for each increasing value tuple
`v`, the order in which `σ` lists the entries of `v`. The theorem `values_formula`
is that recounting identity: occurrences `(q, p)` correspond bijectively to
increasing value tuples `v = σ ∘ p ∘ q.symm`. -/

namespace ToricPromotionPath

open Finset Function

variable {n : ℕ} [NeZero n]

/-- Number of occurrences of the classical pattern `q` in `σ`. -/
def patternCount {k : ℕ} (q : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin k → Fin n =>
    StrictMono p ∧ ∀ a b : Fin k, σ (p a) < σ (p b) ↔ q a < q b).card

-- The finset of occurrences for a fixed pattern `q` and labelling `σ`.
def occFinset {k : ℕ} (q : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) :=
  Finset.univ.filter (fun p : Fin k → Fin n =>
    StrictMono p ∧ ∀ a b : Fin k, σ (p a) < σ (p b) ↔ q a < q b)

/-- The values form: `∑ q, H (order induced by q⁻¹) * patternCount q σ` equals the sum
of `H` of the order in which `σ` lists the entries of each increasing value tuple `v`. -/
theorem values_formula {k : ℕ} (H : (Fin k → Fin k → Prop) → ℚ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ q : Equiv.Perm (Fin k),
        H (fun i j => q.symm i < q.symm j) * (patternCount q σ : ℚ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        H (fun i j => Before (v i) (v j) σ) := by
  classical
  -- The finset of occurrences, as a sigma type over the pattern `q`.
  set occSet : Finset (Σ _ : Equiv.Perm (Fin k), Fin k → Fin n) :=
    Finset.univ.sigma (fun q : Equiv.Perm (Fin k) => occFinset q σ) with hoccSet
  -- The left-hand side is the sum over occurrences `(q, p)` of `H` of the `q`-order.
  have hLHS : ∑ q : Equiv.Perm (Fin k),
        H (fun i j => q.symm i < q.symm j) * (patternCount q σ : ℚ) =
      ∑ x ∈ occSet, H (fun i j => x.1.symm i < x.1.symm j) := by
    rw [hoccSet, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Sigma.fst]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [hLHS]
  -- Bijection `(q, p) ↦ v := σ ∘ p ∘ q.symm`, inverse from sorting `σ.symm ∘ v`.
  -- The summand on the `occSet` side is `H (fun i j => q.symm i < q.symm j)`
  -- for `x = ⟨q, p⟩`; summand equality in `sum_bij'` is stated with `x.1`.
  refine Finset.sum_bij'
    (i := fun x _ => (σ ∘ x.2 ∘ x.1.symm : Fin k → Fin n))
    (j := fun v _ => ⟨Tuple.sort (σ.symm ∘ v),
      (σ.symm ∘ v) ∘ Tuple.sort (σ.symm ∘ v)⟩) ?hi ?hj ?left ?right ?h
  · -- forward maps occurrences to increasing tuples
    intro x hx
    obtain ⟨q, p⟩ := x
    simp only [hoccSet, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    simp only [occFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hpSM, hocc⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b hab
    have h := (hocc (q.symm a) (q.symm b)).mpr (by simpa using hab)
    simpa using h
  · -- backward maps increasing tuples to occurrences
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [hoccSet, Finset.mem_sigma, Finset.mem_univ, true_and]
    simp only [occFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsrtSM : StrictMono ((σ.symm ∘ v) ∘ Tuple.sort (σ.symm ∘ v)) := by
      apply (Tuple.monotone_sort (σ.symm ∘ v)).strictMono_iff_injective.mpr
      exact ((Equiv.injective σ.symm).comp hv.injective).comp
        (Equiv.injective (Tuple.sort (σ.symm ∘ v)))
    refine ⟨hsrtSM, ?_⟩
    intro a b
    have ea : σ (((σ.symm ∘ v) ∘ Tuple.sort (σ.symm ∘ v)) a) = v (Tuple.sort (σ.symm ∘ v) a) := by
      simp
    have eb : σ (((σ.symm ∘ v) ∘ Tuple.sort (σ.symm ∘ v)) b) = v (Tuple.sort (σ.symm ∘ v) b) := by
      simp
    rw [ea, eb]
    exact hv.lt_iff_lt
  · -- left inverse: sorting `σ.symm ∘ (σ ∘ p ∘ q.symm) = p ∘ q.symm` recovers `q`
    intro x hx
    obtain ⟨q, p⟩ := x
    simp only [hoccSet, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    simp only [occFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hpSM, hocc⟩ := hx
    have hcomp : (σ.symm ∘ (σ ∘ p ∘ q.symm : Fin k → Fin n)) = (p ∘ q.symm : Fin k → Fin n) := by
      funext t
      simp
    have hsort : Tuple.sort (p ∘ q.symm : Fin k → Fin n) = q := by
      rw [eq_comm, Tuple.eq_sort_iff]
      constructor
      · have e : ((p ∘ q.symm : Fin k → Fin n) ∘ q) = p := by
          funext t
          simp
        rw [e]
        exact hpSM.monotone
      · intro a b hab heq
        simp only [Function.comp_apply] at heq
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
        have hab' : a = b := hpSM.injective heq
        subst hab'
        exact le_rfl
    have hfst : Tuple.sort (σ.symm ∘ (σ ∘ p ∘ q.symm : Fin k → Fin n)) = q := by
      rw [hcomp]
      exact hsort
    have hsnd : ((σ.symm ∘ (σ ∘ p ∘ q.symm : Fin k → Fin n)) ∘
        Tuple.sort (σ.symm ∘ (σ ∘ p ∘ q.symm : Fin k → Fin n))) = p := by
      rw [hcomp, hsort]
      funext t
      simp
    exact Sigma.ext hfst (heq_of_eq hsnd)
  · -- right inverse: `σ ∘ ((σ.symm ∘ v) ∘ s) ∘ s.symm = v`
    intro v _
    funext t
    simp
  · -- the summand matches: `Before` of the value tuple is the `q.symm`-order
    intro x hx
    obtain ⟨q, p⟩ := x
    simp only [hoccSet, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
    simp only [occFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hpSM, hocc⟩ := hx
    congr 1
    funext i j
    apply propext
    show q.symm i < q.symm j ↔ Before ((σ ∘ p ∘ q.symm) i) ((σ ∘ p ∘ q.symm) j) σ
    unfold Before
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact hpSM.lt_iff_lt.symm

end ToricPromotionPath
