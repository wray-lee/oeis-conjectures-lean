import Proofs.LehmerProduct_Fail
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tuple counts as pattern combinations

A statistic that counts tuples `z : Fin d → Fin n` satisfying a predicate depending only on the
relative order of the entries and of their values under `σ` is, up to a positive scalar, a
combination of classical pattern counts of any length `k ≥ d`. The scalar is the product over
`u ≤ d` of the numbers of `k`-subsets of an `n`-set containing a given `u`-subset.
-/

namespace LehmerHomomesy

open Finset LehmerProduct

/-- Number of `k`-subsets of an `n`-set containing a given `u`-subset. -/
def cntG (n k u : ℕ) : ℕ := (n - u).choose (k - u)

/-- The common scalar for tuple counts of length at most `d`. -/
def DG (n k d : ℕ) : ℕ := ∏ u ∈ range (d + 1), cntG n k u

/-- The scalar with the `u`-th factor omitted. -/
def WG (n k d u : ℕ) : ℕ := ∏ v ∈ (range (d + 1)).erase u, cntG n k v

theorem cntG_WG {n k d u : ℕ} (hu : u < d + 1) : cntG n k u * WG n k d u = DG n k d :=
  mul_prod_erase _ _ (mem_range.mpr hu)

theorem DG_pos {n k d : ℕ} (hkn : k ≤ n) (hkd : d ≤ k) : 0 < DG n k d :=
  prod_pos fun u hu => Nat.choose_pos (by have := mem_range.mp hu; omega)

/-- A predicate on tuples of length `d`, for every ambient size, that is invariant under
standardization: its truth after moving along a strictly monotone map is read off from the
standardized permutation. -/
structure GoodPred (d : ℕ) where
  P : ∀ (m : ℕ), Equiv.Perm (Fin m) → (Fin d → Fin m) → Prop
  std : ∀ {k m : ℕ} (σ : Equiv.Perm (Fin m)) {idx : Fin k → Fin m} (h : StrictMono idx)
    (z : Fin d → Fin k), P m σ (idx ∘ z) ↔ P k (stdPerm ⟨idx, h.injective⟩ σ) z

open Classical in
/-- The number of tuples satisfying the predicate, as an integer. -/
noncomputable def tupCount {d n : ℕ} (G : GoodPred d) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ z : Fin d → Fin n, if G.P n σ z then 1 else 0

theorem card_image_univ_le {d n : ℕ} (z : Fin d → Fin n) : (univ.image z).card ≤ d := by
  refine (Finset.card_image_le (s := (univ : Finset (Fin d))) (f := z)).trans ?_
  rw [card_univ, Fintype.card_fin]

open Classical in
/-- A length-`d` tuple count with a standardization-invariant predicate
is `DG n k d` times a combination of classical patterns of length `k`. -/
theorem exists_coef_eq_tupCount {d k : ℕ} (hkd : d ≤ k) {n : ℕ} (hkn : k ≤ n)
    (G : GoodPred d) :
    ∃ c : Equiv.Perm (Fin k) → ℤ, ∀ σ : Equiv.Perm (Fin n),
      (∑ pat, c pat * (occClassical pat σ : ℤ)) = (DG n k d : ℤ) * tupCount G σ := by
  classical
  refine ⟨fun τ => ∑ z : Fin d → Fin k,
    if G.P k τ z then (WG n k d (univ.image z).card : ℤ) else 0, fun σ => ?_⟩
  let H : (Fin d → Fin n) → ℤ := fun z =>
    if G.P n σ z then (WG n k d (univ.image z).card : ℤ) else 0
  have hstd : ∀ {idx : Fin k → Fin n} (h : StrictMono idx),
      (∑ z : Fin d → Fin k, if G.P k (stdPerm ⟨idx, h.injective⟩ σ) z then
        (WG n k d (univ.image z).card : ℤ) else 0) =
      ∑ z : Fin d → Fin k, H (idx ∘ z) := by
    intro idx h
    refine sum_congr rfl fun z _ => ?_
    have hP : G.P k (stdPerm ⟨idx, h.injective⟩ σ) z ↔ G.P n σ (idx ∘ z) :=
      (G.std σ h z).symm
    dsimp only [H]
    have hcard : (univ.image (idx ∘ z)).card = (univ.image z).card := by
      rw [Finset.image_comp, Finset.card_image_of_injective _ h.injective]
    rw [hcard]
    exact if_congr hP rfl rfl
  have hT : ∀ {idx : Fin k → Fin n} (h : StrictMono idx),
      (∑ z : Fin d → Fin k, H (idx ∘ z)) =
      ∑ z : Fin d → Fin n, if univ.image z ⊆ univ.image idx then H z else 0 := by
    intro idx h
    have e : ∀ z : Fin d → Fin n, univ.image z ⊆ univ.image idx →
        ∃ w : Fin d → Fin k, idx ∘ w = z := by
      intro z hz
      have hcho : ∀ i, ∃ j, idx j = z i := fun i => by
        have hmem := hz (mem_image_of_mem z (mem_univ i))
        simpa only [mem_image, mem_univ, true_and] using hmem
      choose w hw using hcho
      exact ⟨w, funext fun i => hw i⟩
    have hbij : (∑ z : Fin d → Fin n, if univ.image z ⊆ univ.image idx then H z else 0) =
        ∑ w : Fin d → Fin k, H (idx ∘ w) := by
      conv_lhs => rw [← sum_filter]
      refine sum_bij' (s := univ.filter (fun z : Fin d → Fin n => univ.image z ⊆ univ.image idx))
        (t := (univ : Finset (Fin d → Fin k))) (f := fun z => H z) (g := fun w => H (idx ∘ w))
        (fun z hz => Classical.choose (e z (mem_filter.mp hz).2)) (fun w _ => idx ∘ w)
        (fun z hz => ?_) (fun w _ => ?_) (fun z hz => ?_) (fun w _ => ?_) (fun z hz => ?_)
      · exact mem_univ _
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [Finset.image_comp]
        exact Finset.image_subset_image (Finset.subset_univ _)
      · have hca := Classical.choose_spec (e z (mem_filter.mp hz).2)
        exact hca
      · have hmem : univ.image (idx ∘ w) ⊆ univ.image idx := by
          rw [Finset.image_comp]
          exact Finset.image_subset_image (Finset.subset_univ _)
        have hca := Classical.choose_spec (e (idx ∘ w) hmem)
        funext i
        exact h.injective (congrFun hca i)
      · exact congrArg H (Classical.choose_spec (e z (mem_filter.mp hz).2)).symm
    exact hbij.symm
  have hold : ∀ τ : Equiv.Perm (Fin k),
      (∑ z : Fin d → Fin k, if G.P k τ z then (WG n k d (univ.image z).card : ℤ) else 0) *
        (occClassical τ σ : ℤ) =
      ∑ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx),
        if isOccGen τ (fun _ => false) σ idx then
          (∑ z : Fin d → Fin k, if G.P k τ z then (WG n k d (univ.image z).card : ℤ) else 0)
        else 0 := by
    intro τ
    rw [mul_comm]
    conv_rhs => rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    unfold occClassical occGen
    congr 1
    ext idx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  rw [sum_congr rfl fun τ _ => hold τ, sum_comm]
  have h2 : ∀ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx),
      (∑ τ : Equiv.Perm (Fin k), if isOccGen τ (fun _ => false) σ idx then
        (∑ z : Fin d → Fin k, if G.P k τ z then (WG n k d (univ.image z).card : ℤ) else 0)
      else 0) =
        ∑ z : Fin d → Fin n, if univ.image z ⊆ univ.image idx then H z else 0 := by
    intro idx hidx
    have h := (mem_filter.mp hidx).2
    simp only [isOccGen_classical_iff σ _ h, sum_ite_eq', mem_univ, ite_true]
    rw [hstd h, hT h]
  rw [sum_congr rfl h2, sum_comm]
  have hDG : (DG n k d : ℤ) * tupCount G σ =
      ∑ z : Fin d → Fin n, (DG n k d : ℤ) * (if G.P n σ z then (1 : ℤ) else 0) := by
    unfold tupCount
    rw [Finset.mul_sum]
  rw [hDG]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, filter_filter, card_super _ (by have := card_image_univ_le z; omega),
    nsmul_eq_mul]
  dsimp only [H]
  split_ifs
  · rw [mul_one, ← cntG_WG (show (univ.image z).card < d + 1 from by
      have := card_image_univ_le z; omega)]
    push_cast; rfl
  · rw [mul_zero, mul_zero]

end LehmerHomomesy
