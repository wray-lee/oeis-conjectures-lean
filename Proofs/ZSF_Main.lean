import Proofs.ZSF_StrongSmall
import Mathlib.Tactic.IntervalCases

/-!
# Main theorems, assembled from the constructions

The four theorem statements below are proved here from the upstream
skeleton lemmas: exactness of `flowNumber` is
the general `le_antisymm` argument on `sInf` (proved), the two lower bounds
come from `ZSF_Lower`, and the upper bounds from `ZSF_Cat`,
`ZSF_StrongBig`, `ZSF_StrongSmall`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- If `k` is admissible (`∃ f, IsZeroSumFlow G k f`) and no `j < k` is, then
`flowNumber G = ↑k`. -/
theorem flowNumber_eq_of_isMin {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : ∃ f : Sym2 V → ℤ, IsZeroSumFlow G k f)
    (hmin : ¬ ∃ j : ℕ, j < k ∧ ∃ f : Sym2 V → ℤ, IsZeroSumFlow G j f) :
    flowNumber G = ((k : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · apply sInf_le
    obtain ⟨f, hf⟩ := hk
    exact ⟨k, rfl, f, hf⟩
  · apply le_sInf
    rintro x ⟨j, rfl, f, hf⟩
    by_contra hlt
    apply hmin
    refine ⟨j, ?_, f, hf⟩
    by_contra hge
    push_neg at hge
    exact hlt (WithTop.coe_le_coe.mpr hge)

/-- Categorical exactness: a 2-flow exists and no `k ≤ 1` flow exists. -/
theorem flowNumber_eq_two_of {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p)
    (h2 : ∃ f : Sym2 (Fin n × Fin m × Fin p) → ℤ,
      IsZeroSumFlow (catProd n m p) 2 f) :
    flowNumber (catProd n m p) = ((2 : ℕ) : WithTop ℕ) := by
  apply flowNumber_eq_of_isMin _ 2 h2
  rintro ⟨j, hj, f, hf⟩
  exact no_flow_le_one _ (by omega) (catProd_has_edge hn hm hp) hf

/-- Strong exactness: a 3-flow exists, no `k ≤ 1` flow exists (edge), and no
2-flow exists (odd endpoint degree). -/
theorem flowNumber_eq_three_of {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p)
    (h3 : ∃ f : Sym2 (Fin n × Fin m × Fin p) → ℤ,
      IsZeroSumFlow (strongProd n m p) 3 f) :
    flowNumber (strongProd n m p) = ((3 : ℕ) : WithTop ℕ) := by
  apply flowNumber_eq_of_isMin _ 3 h3
  rintro ⟨j, hj, f, hf⟩
  interval_cases j
  · exact no_flow_le_one _ (by omega) (strongProd_has_edge hn hm hp) hf
  · exact no_flow_le_one _ (by omega) (strongProd_has_edge hn hm hp) hf
  · -- `j = 2`: the endpoint vertex `(0, 0, 0)` has odd degree `6p - 1`.
    obtain ⟨v, hv⟩ : ∃ v : Fin n × Fin m × Fin p, v.1.val = 0 := by
      refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩
    apply no_two_flow_of_odd_degree (strongProd n m p) v _ hf
    rw [strong_degree_endpoint hm hn v hv]
    exact endpoint_degree_odd (by omega)

/-- Main theorem (a) (categorical; generalization of Open Problem 1):
for `2 ≤ n`, `3 ≤ m`, `2 ≤ p`, the zero-sum flow number of
`P_n × C_m × K_p` is `2`. -/
theorem flowNumber_catProd (n m p : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    flowNumber (catProd n m p) = ((2 : ℕ) : WithTop ℕ) :=
  flowNumber_eq_two_of hn hm hp ⟨catFlow, cat_isFlow hn hm hp⟩

/-- Main theorem (b) (strong; generalization of Open Problem 2):
for `2 ≤ n`, `3 ≤ m`, `2 ≤ p`, the zero-sum flow number of
`P_n ⊠ C_m ⊠ K_p` is `3`. -/
theorem flowNumber_strongProd (n m p : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    flowNumber (strongProd n m p) = ((3 : ℕ) : WithTop ℕ) := by
  apply flowNumber_eq_three_of hn hm hp
  by_cases hp4 : 4 ≤ p
  · exact ⟨strongBigFlow, strongBig_isFlow hn hm hp4⟩
  · interval_cases p
    · exact ⟨smallFlow2, small2_isFlow hn hm⟩
    · exact ⟨smallFlow3, small3_isFlow hn hm⟩

/-- Specialization of Open Problem 1: for `n ≥ 3`, the categorical product
`P_n × C_n × K_n` has flow number `2`. -/
theorem openProblem1 (n : ℕ) (hn : 3 ≤ n) :
    flowNumber (catProd n n n) = ((2 : ℕ) : WithTop ℕ) :=
  flowNumber_catProd n n n (by omega) (by omega) (by omega)

/-- Specialization of Open Problem 2: for `n ≥ 3`, the strong product
`P_n ⊠ C_n ⊠ K_n` has flow number `3`. -/
theorem openProblem2 (n : ℕ) (hn : 3 ≤ n) :
    flowNumber (strongProd n n n) = ((3 : ℕ) : WithTop ℕ) :=
  flowNumber_strongProd n n n (by omega) (by omega) (by omega)

/-- Conjunction of the four main theorems. -/
theorem mainTheorems :
    (∀ n m p : ℕ, 2 ≤ n → 3 ≤ m → 2 ≤ p →
      flowNumber (catProd n m p) = ((2 : ℕ) : WithTop ℕ)) ∧
    (∀ n m p : ℕ, 2 ≤ n → 3 ≤ m → 2 ≤ p →
      flowNumber (strongProd n m p) = ((3 : ℕ) : WithTop ℕ)) ∧
    (∀ n : ℕ, 3 ≤ n → flowNumber (catProd n n n) = ((2 : ℕ) : WithTop ℕ)) ∧
    (∀ n : ℕ, 3 ≤ n → flowNumber (strongProd n n n) = ((3 : ℕ) : WithTop ℕ)) :=
  ⟨flowNumber_catProd, flowNumber_strongProd, openProblem1, openProblem2⟩

end ZSFlow
