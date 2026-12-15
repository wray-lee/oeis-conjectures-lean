import Proofs.ZSF_Nbhd
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum.Basic

/-!
# Lower bounds for the flow numbers

`k ≤ 1` admits no zero-sum flow on any graph with an edge: `f ≠ 0` and
`|f| < k ≤ 1` contradict each other for integers. The strong product has an
endpoint vertex of odd degree `6p - 1`, so
it admits no zero-sum 2-flow either; both `flowNumber` values are therefore
at least 2 (categorical) and at least 3 (strong). The exact values then
follow from the constructions (`ZSF_Cat`, `ZSF_StrongBig`, `ZSF_StrongSmall`)
via `ZSF_Main.flowNumber_eq_two_of` / `flowNumber_eq_three_of`.
-/

namespace ZSFlow

open Finset SimpleGraph

/-- No zero-sum `k`-flow with `k ≤ 1` on a graph with an edge: `f ≠ 0` and
`|f| < k` are incompatible. -/
theorem no_flow_le_one {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ 1)
    (hedge : ∃ v w : V, G.Adj v w) {f : Sym2 V → ℤ}
    (hf : IsZeroSumFlow G k f) : False := by
  obtain ⟨v, w, hadj⟩ := hedge
  obtain ⟨hne, hlt⟩ := hf.1 v w hadj
  have hk1 : (k : ℤ) ≤ 1 := by
    have h1 : ((1 : ℕ) : ℤ) = 1 := by norm_num
    rw [← h1]
    exact Int.ofNat_le.mpr hk
  have habs := abs_lt.mp hlt
  omega

/-- The categorical product has an edge whenever its factors do
(`2 ≤ n`, `3 ≤ m`, `2 ≤ p`). -/
theorem catProd_has_edge {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    ∃ v w : Fin n × Fin m × Fin p, (catProd n m p).Adj v w := by
  refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
    (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [catProd_adj]
  refine ⟨by
    intro he
    have hv := congrArg Prod.fst he
    simp only at hv
    have := congrArg Fin.val hv
    simp only at this
    omega, ?_, ?_, ?_⟩
  · rw [pathG_adj]
    exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
  · rw [cycleG_adj]
    exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
  · rw [completeG_adj]
    intro he
    have := congrArg Fin.val he
    simp only at this
    omega

/-- The strong product has an edge whenever its factors do
(`2 ≤ n`, `3 ≤ m`, `2 ≤ p`). -/
theorem strongProd_has_edge {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    ∃ v w : Fin n × Fin m × Fin p, (strongProd n m p).Adj v w := by
  refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
    (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [strongProd_adj]
  refine ⟨by
    intro he
    have hv := congrArg Prod.fst he
    simp only at hv
    have := congrArg Fin.val hv
    simp only at this
    omega, ?_, ?_, ?_⟩
  · right
    rw [pathG_adj]
    exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
  · right
    rw [cycleG_adj]
    exact ⟨by intro he; have := congrArg Fin.val he; simp only at this; omega, Or.inl rfl⟩
  · right
    rw [completeG_adj]
    intro he
    have := congrArg Fin.val he
    simp only at this
    omega

/-- `flowNumber` of the categorical product is at least `2`. -/
theorem le_flowNumber_cat {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    ((2 : ℕ) : WithTop ℕ) ≤ flowNumber (catProd n m p) := by
  unfold flowNumber
  apply le_sInf
  rintro x ⟨j, rfl, f, hf⟩
  by_contra hlt
  have hj : j ≤ 1 := by
    by_contra hge
    push_neg at hge
    exact hlt (WithTop.coe_le_coe.mpr hge)
  exact no_flow_le_one _ hj (catProd_has_edge hn hm hp) hf

/-- `flowNumber` of the strong product is at least `3`: `k ≤ 1` is excluded
above, and `k = 2` is excluded by the odd endpoint degree. -/
theorem le_flowNumber_strong {n m p : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hp : 2 ≤ p) :
    ((3 : ℕ) : WithTop ℕ) ≤ flowNumber (strongProd n m p) := by
  unfold flowNumber
  apply le_sInf
  rintro x ⟨j, rfl, f, hf⟩
  by_contra hlt
  have hj : j ≤ 2 := by
    by_contra hge
    push_neg at hge
    exact hlt (WithTop.coe_le_coe.mpr hge)
  by_cases hj2 : j = 2
  · subst hj2
    obtain ⟨v, hv⟩ : ∃ v : Fin n × Fin m × Fin p, v.1.val = 0 := by
      refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩
    apply no_two_flow_of_odd_degree (strongProd n m p) v _ hf
    rw [strong_degree_endpoint hm hn v hv]
    exact endpoint_degree_odd (by omega)
  · have hj1 : j ≤ 1 := by omega
    exact no_flow_le_one _ hj1 (strongProd_has_edge hn hm hp) hf

end ZSFlow
