import Proofs.ToricPath_Values
import Proofs.ToricPath_Pairs
import Proofs.ToricPath_SymDim
import Proofs.ToricPath_GapCount
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-! Dimension of the space of homomesic combinations of the pair pattern statistics.
A coefficient vector `a` on pairs `(i, j)` gives a pair combination whose coefficient at difference `d` is
`∑_e (gapMap a) e * C(d-1, e) C(n-d, k-1-e)`, where `gapMap` adds the coefficients with `j - i - 1 = e`.
The classification of pair combinations reduces the question to `symmetric_finrank`. -/

namespace ToricPromotionPath

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- Pairs of pattern values that avoid the smallest value. -/
abbrev PosPair (k : ℕ) := {p : Fin k × Fin k // 0 < p.1.1 ∧ p.1 < p.2}

theorem PosPair.lt (p : PosPair k) : p.1.1.1 < p.1.2.1 := p.2.2

/-- Exchange a double sum with a double sum. -/
theorem sum_comm₂ {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ) (w : Finset δ)
    (f : α → β → γ → δ → ℚ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ w, f a b c d = ∑ c ∈ u, ∑ d ∈ w, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc _ = ∑ x ∈ s ×ˢ t, ∑ y ∈ u ×ˢ w, f x.1 x.2 y.1 y.2 := by simp only [Finset.sum_product]
    _ = ∑ y ∈ u ×ˢ w, ∑ x ∈ s ×ˢ t, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_product]

open Classical in
/-- The coefficient of `[x left of y]` in the statistic of `a`. -/
noncomputable def pairCoeff (n : ℕ) (a : PosPair k → ℚ) (x y : Fin n) : ℚ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
    ∑ p, a p * if v p.1.1 = x ∧ v p.1.2 = y then 1 else 0

open Classical in
theorem sum_pairCoeff (a : PosPair k → ℚ) (P : Fin n → Fin n → Prop) :
    (∑ x, ∑ y, if P x y then pairCoeff n a x y else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        ∑ p, a p * if P (v p.1.1) (v p.1.2) then 1 else 0 := by
  have h1 : ∀ x y, (if P x y then pairCoeff n a x y else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        ∑ p, a p * if v p.1.1 = x ∧ v p.1.2 = y then (if P x y then 1 else 0) else 0 := by
    intro x y
    by_cases h : P x y
    · simp only [h, if_true]; rfl
    · simp [h]
  simp only [h1]
  rw [sum_comm₂]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (v p.1.1), Finset.sum_eq_single (v p.1.2)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro hh; exact absurd (Finset.mem_univ _) hh
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem first_pos {v : Fin k → Fin n} (hv : StrictMono v) (p : PosPair k) : 0 < v p.1.1 := by
  have hk : 0 < k := by have := p.1.1.2; omega
  exact lt_of_le_of_lt (Fin.zero_le _) (hv (show (⟨0, hk⟩ : Fin k) < p.1.1 from p.2.1))

theorem pair_statistic_eq (a : PosPair k → ℚ) (σ : Equiv.Perm (Fin n)) :
    (∑ q : Equiv.Perm (Fin k),
      (∑ p, a p * if q.symm p.1.1 < q.symm p.1.2 then (1 : ℚ) else 0) * patternCount q σ) =
      ∑ x, ∑ y, if 0 < x ∧ x < y ∧ Before x y σ then pairCoeff n a x y else 0 := by
  classical
  have h1 := values_formula (n := n) (k := k)
    (fun R => ∑ p : PosPair k, a p * if R p.1.1 p.1.2 then (1 : ℚ) else 0) σ
  have h2 := sum_pairCoeff a (fun x y => 0 < x ∧ x < y ∧ Before x y σ)
  refine Eq.trans ?_ (h1.trans (Eq.trans ?_ (h2.symm.trans ?_)))
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    by_cases hc : q.symm p.1.1 < q.symm p.1.2 <;> simp [hc]
  · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun p _ => ?_
    have hv' : StrictMono v := (Finset.mem_filter.mp hv).2
    have h3 := first_pos hv' p
    have h4 : v p.1.1 < v p.1.2 := hv' p.2.2
    congr 1
    by_cases hc : Before (v p.1.1) (v p.1.2) σ <;> simp [hc, h3, h4]
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : 0 < x ∧ x < y ∧ Before x y σ
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]

/-- The gap class `j - i - 1` of a pair. -/
def gapIdx (p : PosPair k) : Fin (k - 2) :=
  ⟨p.1.2.1 - p.1.1.1 - 1, by have := p.lt; have := p.1.2.2; have := p.2.1; omega⟩

/-- Add the coefficients of the pairs with the same gap. -/
def gapMap (k : ℕ) : (PosPair k → ℚ) →ₗ[ℚ] (Fin (k - 2) → ℚ) where
  toFun a e := ∑ p, if gapIdx p = e then a p else 0
  map_add' a b := by
    funext e
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : gapIdx p = e <;> simp [h]
  map_smul' c a := by
    funext e
    rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : gapIdx p = e <;> simp [h]

theorem sum_gapMap (a : PosPair k → ℚ) (G : Fin (k - 2) → ℚ) :
    ∑ e, gapMap k a e * G e = ∑ p, a p * G (gapIdx p) := by
  change ∑ e, (∑ p, if gapIdx p = e then a p else 0) * G e = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (gapIdx p)]
  · rw [if_pos rfl]
  · intro e _ he; rw [if_neg (Ne.symm he), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem gapMap_surjective : Function.Surjective (gapMap k) := by
  intro A
  refine ⟨fun p => if p.1.1.1 = 1 then A (gapIdx p) else 0, funext fun e => ?_⟩
  have he := e.2
  let p₀ : PosPair k := ⟨(⟨1, by omega⟩, ⟨e.1 + 2, by omega⟩), Nat.one_pos,
    show 1 < e.1 + 2 by omega⟩
  have hp₀ : gapIdx p₀ = e := Fin.ext (show e.1 + 2 - 1 - 1 = e.1 by omega)
  change (∑ p : PosPair k, if gapIdx p = e then (if p.1.1.1 = 1 then A (gapIdx p) else 0) else 0) = A e
  rw [Finset.sum_eq_single p₀]
  · rw [if_pos hp₀, hp₀, if_pos rfl]
  · intro p _ hp
    by_cases h1 : gapIdx p = e
    · rw [if_pos h1]
      refine if_neg fun h2 => hp (Subtype.ext (Prod.ext (Fin.ext h2) (Fin.ext ?_)))
      have h3 : p.1.2.1 - p.1.1.1 - 1 = e.1 := congrArg Fin.val h1
      have h4 := p.lt
      have h5 : p.1.1.1 = 1 := h2
      have h6 : p.1.2.1 = e.1 + 2 := by omega
      exact h6
    · exact if_neg h1
  · intro hh; exact absurd (Finset.mem_univ _) hh

theorem pairCoeff_diff (hk : 3 ≤ k) (a : PosPair k → ℚ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    (∑ x : Fin n, ∑ y : Fin n, if 0 < x ∧ x.1 + d = y.1 then pairCoeff n a x y else 0) =
      ∑ e : Fin (k - 2), gapMap k a e * ((d - 1).choose e * (n - d).choose (k - 1 - e) : ℕ) := by
  classical
  have h2 := sum_pairCoeff a (fun x y : Fin n => 0 < x ∧ x.1 + d = y.1)
  rw [sum_gapMap a (fun e => (((d - 1).choose e * (n - d).choose (k - 1 - e) : ℕ) : ℚ))]
  refine Eq.trans ?_ (h2.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hc : 0 < x ∧ x.1 + d = y.1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hg := gap_count (n := n) p.1.1 p.1.2 p.lt hd1 hd2
    have h3 : k - 1 - (gapIdx p).1 = k - (p.1.2.1 - p.1.1.1) := by
      have := p.lt
      have := p.1.2.2
      change k - 1 - (p.1.2.1 - p.1.1.1 - 1) = _
      omega
    rw [h3]
    change _ = (((d - 1).choose (p.1.2.1 - p.1.1.1 - 1) * (n - d).choose (k - (p.1.2.1 - p.1.1.1)) : ℕ) : ℚ)
    have h4 : ∀ v ∈ Finset.univ.filter (fun v : Fin k → Fin n => StrictMono v),
        (if 0 < v p.1.1 ∧ (v p.1.1).1 + d = (v p.1.2).1 then (1 : ℚ) else 0) =
          if (v p.1.2).1 = (v p.1.1).1 + d then 1 else 0 := by
      intro v hv
      have h5 := first_pos (Finset.mem_filter.mp hv).2 p
      by_cases h6 : (v p.1.2).1 = (v p.1.1).1 + d
      · rw [if_pos ⟨h5, h6.symm⟩, if_pos h6]
      · rw [if_neg fun h => h6 h.2.symm, if_neg h6]
    rw [← hg, ← Finset.filter_filter, ← Finset.sum_boole]
    refine Eq.trans ?_ (Finset.sum_congr rfl h4)
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h7 : 0 < v p.1.1 ∧ (v p.1.1).1 + d = (v p.1.2).1
    · rw [if_pos h7, if_pos h7]
    · rw [if_neg h7, if_neg h7]

theorem card_posPair (k : ℕ) : Fintype.card (PosPair k) = (k - 1).choose 2 := by
  let e : PosPair k ≃ Σ j : Fin (k - 1), Fin j.1 :=
    { toFun := fun p => ⟨⟨p.1.2.1 - 1, by have := p.lt; have := p.1.2.2; omega⟩,
        ⟨p.1.1.1 - 1, by have := p.lt; have := p.2.1; change p.1.1.1 - 1 < p.1.2.1 - 1; omega⟩⟩
      invFun := fun s => ⟨(⟨s.2.1 + 1, by have := s.2.2; have := s.1.2; omega⟩,
        ⟨s.1.1 + 1, by have := s.1.2; omega⟩), Nat.succ_pos _,
        show s.2.1 + 1 < s.1.1 + 1 by have := s.2.2; omega⟩
      left_inv := fun p => by
        have := p.lt
        have := p.2.1
        refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · change p.1.1.1 - 1 + 1 = p.1.1.1; omega
        · change p.1.2.1 - 1 + 1 = p.1.2.1; omega
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) (k - 1), Finset.sum_range_id, Nat.choose_two_right]

/-- Dimension of the space of homomesic combinations of the pair pattern statistics. -/
theorem pattern_pair_finrank {k : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n) :
    ∃ S : Submodule ℚ ({p : Fin k × Fin k // 0 < p.1.1 ∧ p.1 < p.2} → ℚ),
      (∀ a, a ∈ S ↔ ∃ μ, IsHomomesic toric (fun σ : Equiv.Perm (Fin n) => ∑ q : Equiv.Perm (Fin k),
        (∑ p, a p * if q.symm p.1.1 < q.symm p.1.2 then (1 : ℚ) else 0) * patternCount q σ) μ) ∧
      Module.finrank ℚ S = (k - 1).choose 2 - (k - 2) + (k - 3) / 2 := by
  obtain ⟨S, hS, hdim⟩ := symmetric_finrank hk hn
  refine ⟨S.comap (gapMap k), fun a => ?_, ?_⟩
  · rw [Submodule.mem_comap, hS]
    simp only [pair_statistic_eq a]
    rw [pair_combination_homomesic_iff (by omega) (pairCoeff n a)]
    refine forall_congr' fun d => forall_congr' fun h1 => forall_congr' fun h2 => ?_
    rw [pairCoeff_diff hk a h1 (by omega), pairCoeff_diff hk a (d := n - 1 - d) (by omega) (by omega)]
  · have hs : Function.Surjective (S.mkQ ∘ₗ gapMap k) := S.mkQ_surjective.comp gapMap_surjective
    have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ ∘ₗ gapMap k)
    have h2 := LinearMap.finrank_range_add_finrank_ker (gapMap k)
    have h3 := Submodule.finrank_quotient_add_finrank S
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, LinearMap.ker_comp, Submodule.ker_mkQ,
      Module.finrank_fintype_fun_eq_card, card_posPair] at h1
    rw [LinearMap.range_eq_top.mpr gapMap_surjective, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, card_posPair, Fintype.card_fin] at h2
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim] at h3
    have h4 : ∀ f, Module.finrank ℚ ((Fin (k - 2) → ℚ) ⧸ S) + f = (k - 1).choose 2 →
        f = (k - 1).choose 2 - (k - 2) + (k - 3) / 2 := by
      intro f hf
      omega
    exact h4 _ h1

end ToricPromotionPath
