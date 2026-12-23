import Proofs.LehmerDen_Swap

/-!
# Coefficient vectors in the limit space satisfy the swap condition
-/

open Finset MeasureTheory Filter Topology

namespace LehmerLim

variable {k : ℕ}

lemma vO_congr {r r' : Fin k → ℕ} (h : ∀ i j, r i < r j ↔ r' i < r' j) : vO r = vO r' := by
  classical
  unfold vO
  refine integral_congr_ae (cube_ae.mono fun t ht => if_congr ?_ rfl rfl)
  have key : ∀ (r : Fin k → ℕ) i j, (r j : ℝ) + t j < r i + t i ↔
      r j < r i ∨ r j = r i ∧ t j < t i := by
    intro r i j
    rcases lt_trichotomy (r j) (r i) with h1 | h1 | h1
    · have : (r j : ℝ) + 1 ≤ r i := by exact_mod_cast h1
      exact ⟨fun _ => Or.inl h1, fun _ => by linarith [(ht j).2, (ht i).1]⟩
    · rw [h1, add_lt_add_iff_left]
      simp
    · have : (r i : ℝ) + 1 ≤ r j := by exact_mod_cast h1
      exact ⟨fun h2 => by linarith [(ht i).2, (ht j).1], fun h2 => by omega⟩
  simp only [key, h, eq_iff_of_lt (h _ _) (h _ _)]

section Fix

variable (π : Equiv.Perm (Fin k)) {i s : Fin k} (his : i < s) {μ μ' : Equiv.Perm (Fin k)}

lemma Ordr.lt_iff_lt (h : Ordr i s μ) {u v : Fin k} (hu : u ≠ s) (hv : v ≠ s) :
    μ.symm u < μ.symm v ↔ u < v := by
  refine ⟨fun h1 => ?_, h.mono u v hu hv⟩
  rcases lt_trichotomy u v with h2 | h2 | h2
  · exact h2
  · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd h1 (lt_asymm (h.mono v u hv hu h2))

/-- The placements with the lower atom contribute the same for all orders. -/
lemma cf_atom (h : Ordr i s μ) (h' : Ordr i s μ') (c : Equiv.Perm (Fin k) → ℂ) {p q : Fin k}
    (hpq : p ≠ q) {f : Fin k → Pl k} (hf : mon f = mon (plF i s)) (hq : f q ≠ Sum.inr 2) :
    (layP π his μ).cf c p q f = (layP π his μ').cf c p q f := by
  by_cases h0 : ∏ u, (sgn p q u (f u) : ℂ) = 0
  · simp [Lay.cf, h0]
  obtain ⟨h1, h2, h3⟩ := sgn_ne hpq h0
  have h2 := h2.resolve_right hq
  have hcl : ∀ u, (∃ n, k ≤ n ∧ (layP π his μ).rr (f u) = n ∧ (layP π his μ').rr (f u) = n) ∨
      ∃ v, v ≠ s ∧ (layP π his μ).rr (f u) = k - 1 - (μ.symm v : ℕ) ∧
        (layP π his μ').rr (f u) = k - 1 - (μ'.symm v : ℕ) := by
    intro u
    by_cases hp : u = p
    · exact Or.inl ⟨k + 1, by omega, by rw [hp, h1]; rfl, by rw [hp, h1]; rfl⟩
    by_cases hq : u = q
    · exact Or.inl ⟨k, le_rfl, by rw [hq, h2]; rfl, by rw [hq, h2]; rfl⟩
    obtain ⟨x, hx⟩ := h3 u hp hq
    obtain ⟨v, hv, hvs, _, rfl⟩ := mon_mem hf hx
    rw [hx]
    by_cases hvi : v < i
    · refine Or.inl ⟨k + 2 + (k - 1 - (v : ℕ)), by omega, ?_, ?_⟩
      · simp [side, hvi, Lay.rr, layP, h.symm_fix hvi.le]
      · simp [side, hvi, Lay.rr, layP, h'.symm_fix hvi.le]
    · exact Or.inr ⟨v, hvs, by simp [side, hvi, Lay.rr, layP], by simp [side, hvi, Lay.rr, layP]⟩
  unfold Lay.cf
  congr 2
  refine vO_congr fun u v => ?_
  have hk := u.2
  rcases hcl u with ⟨n, hn, e1, e2⟩ | ⟨w, hw, e1, e2⟩ <;>
    rcases hcl v with ⟨n', hn', f1, f2⟩ | ⟨w', hw', f1, f2⟩ <;> rw [e1, e2, f1, f2]
  · omega
  · omega
  · have a1 := h.lt_iff_lt hw' hw
    have a2 := h'.lt_iff_lt hw' hw
    rw [Fin.lt_def] at a1 a2
    have b1 := (μ.symm w).2; have b2 := (μ.symm w').2
    have b3 := (μ'.symm w).2; have b4 := (μ'.symm w').2
    constructor
    · intro h5; have := a2.mpr (a1.mp (by omega)); omega
    · intro h5; have := a1.mpr (a2.mp (by omega)); omega

/-- The coefficient of the placement in the order of the letters. -/
lemma cf_word (h : Ordr i s μ) (c : Equiv.Perm (Fin k) → ℂ) (hπ : (π i : ℕ) = π s + 1) :
    (layP π his μ).cf c i (μ.symm s) (plF i s ∘ μ) =
      -(c (π * μ) - c (Equiv.swap (π i) (π s) * (π * μ))) := by
  classical
  have hqi : μ.symm s ≠ i := fun h1 => his.ne' (by
    rw [Equiv.symm_apply_eq, h.fix i le_rfl] at h1; exact h1)
  have hs : ∏ u, (sgn i (μ.symm s) u ((plF i s ∘ μ) u) : ℂ) = -1 := by
    rw [prod_two hqi.symm, prod_eq_one]
    · simp only [Function.comp_apply, h.fix i le_rfl, Equiv.apply_symm_apply, plF, if_true,
        if_neg his.ne']
      simp [sgn, hqi]
    · intro u hu
      simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu
      have h1 : μ u ≠ i := fun h1 => hu.1 ((h.eq_iff u).mp h1)
      have h2 : μ u ≠ s := fun h2 => hu.2 ((Equiv.eq_symm_apply _).mpr h2)
      simp [plF, h1, h2, sgn, hu.1, hu.2]
  have hv : vO (fun u => (layP π his μ).rr ((plF i s ∘ μ) u)) = 1 := by
    have h1 := rr_anti π his h
    exact (vO_inj (r := fun u => (layP π his μ).rr (plF i s (μ u))) h1.injective).trans (if_pos h1)
  unfold Lay.cf
  rw [hs, hv]
  simp only [Function.comp_apply]
  rw [mO_val π his h c hπ]
  ring

include his in
/-- The difference at the letters `i`, `s` does not depend on the order. -/
lemma diff_eq (h : Ordr i s μ) (h' : Ordr i s μ') {c : Equiv.Perm (Fin k) → ℂ} (hc : InLim k c)
    (hπ : (π i : ℕ) = π s + 1) :
    c (π * μ) - c (Equiv.swap (π i) (π s) * (π * μ)) =
      c (π * μ') - c (Equiv.swap (π i) (π s) * (π * μ')) := by
  classical
  have hs2 : plF i s s = Sum.inr 2 := by unfold plF; rw [if_neg his.ne', if_pos rfl]
  -- the part with the cell in the lower slot
  have cellp : ∀ {ν : Equiv.Perm (Fin k)}, Ordr i s ν →
      ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, (if mon f = mon (plF i s) ∧ f q = Sum.inr 2 then
        (layP π his ν).cf c p q f else 0) =
        -(c (π * ν) - c (Equiv.swap (π i) (π s) * (π * ν))) := by
    intro ν hν
    have hqi : ν.symm s ≠ i := fun h1 => his.ne' (by
      rw [Equiv.symm_apply_eq, hν.fix i le_rfl] at h1; exact h1)
    have hz : ∀ q, ∀ p ∈ univ \ {q}, ∀ f : Fin k → Pl k, ¬ (p = i ∧ q = ν.symm s ∧ f = plF i s ∘ ν) →
        (if mon f = mon (plF i s) ∧ f q = Sum.inr 2 then (layP π his ν).cf c p q f else 0) = 0 := by
      intro q p hp f hn
      split_ifs with h1
      · by_contra h2
        exact hn (cell_place π his hν c (by simpa using hp) h1.1 h1.2 h2)
      · rfl
    rw [sum_eq_single_of_mem (ν.symm s) (mem_univ _) fun q _ hq =>
        sum_eq_zero fun p hp => sum_eq_zero fun f _ => hz q p hp f fun h1 => hq h1.2.1,
      sum_eq_single_of_mem i (by simpa using hqi.symm) fun p hp hpi =>
        sum_eq_zero fun f _ => hz _ p hp f fun h1 => hpi h1.1,
      sum_eq_single_of_mem (plF i s ∘ ν) (mem_univ _) fun f _ hfn =>
        hz _ i (by simpa using hqi.symm) f fun h1 => hfn h1.2.2,
      if_pos ⟨mon_comp ν, by rw [Function.comp_apply, Equiv.apply_symm_apply, hs2]⟩,
      cf_word π his hν c hπ]
  have split : ∀ {ν : Equiv.Perm (Fin k)}, Ordr i s ν →
      ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k, (if mon f = mon (plF i s) then
        (layP π his ν).cf c p q f else 0) =
        -(c (π * ν) - c (Equiv.swap (π i) (π s) * (π * ν))) +
        ∑ q, ∑ p ∈ univ \ {q}, ∑ f : Fin k → Pl k,
          if mon f = mon (plF i s) ∧ f q ≠ Sum.inr 2 then (layP π his μ).cf c p q f else 0 := by
    intro ν hν
    rw [← cellp hν, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    by_cases h1 : mon f = mon (plF i s) <;> by_cases h2 : f q = Sum.inr 2 <;> simp only [h1, h2,
      true_and, false_and, if_true, if_false, ne_eq, not_true_eq_false, not_false_eq_true, add_zero,
      zero_add]
    exact cf_atom π his hν h c (by simpa using hp) h1 h2
  have key := coef_eq hc (layP π his μ) (layP π his μ') rfl rfl (mon (plF i s))
  rw [split h, split h'] at key
  exact neg_injective (add_right_cancel key)

end Fix

lemma ordr_one (i s : Fin k) : Ordr i s 1 := ⟨fun _ _ => rfl, fun _ _ _ _ h => h⟩

lemma ordr_move {m : ℕ} {i s s' : Fin (m + 1)} (h : i < s) (h' : i < s') :
    Ordr i s (LehmerSwap.move s s') := by
  refine ⟨fun w hw => ?_, fun u v hu hv huv => ?_⟩
  · have h1 := hw.trans_lt h
    have h2 := hw.trans_lt h'
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (h1.trans_le (Fin.le_last s)).ne
    simp only [LehmerSwap.move, Equiv.trans_apply]
    rw [finSuccEquiv'_below h2, finSuccEquiv'_symm_some_below h1]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hv
    have e : ∀ j, (LehmerSwap.move s s').symm (s.succAbove j) = s'.succAbove j := fun j => by
      simp [LehmerSwap.move]
    rw [e, e]
    exact (Fin.strictMono_succAbove s') ((Fin.strictMono_succAbove s).lt_iff_lt.mp huv)

/-- Coefficient vectors in the limit space satisfy the swap condition. -/
theorem swapCond_of_inLim {m : ℕ} {c : Equiv.Perm (Fin (m + 1)) → ℂ} (hc : InLim (m + 1) c) :
    LehmerSwap.SwapCond c := by
  intro π i s s' h h' hπ
  have := diff_eq π h (ordr_one i s) (ordr_move h h') hc hπ
  simpa only [mul_one] using this

end LehmerLim
