import Proofs.LehmerEdge_Count
import Proofs.LehmerChar_RootBound

/-!
The window sum of a vincular pattern as an explicit finite expression.

Homomesy forces the sum of all placement coefficients to vanish. Exchanging the
last two positions changes the sign of a coefficient, so only placements ending
with a final pair at `n - 2, n - 1`, or, for an adjacent final pair, at
`n - 3, n - 2`, remain. They are grouped by the number of letters left of the
window and by the use of its first position.
-/

namespace LehmerHomomesy

open Finset

theorem tailCoeffD_swap {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n)
    (pat : Equiv.Perm (Fin k)) (idx idx' : Fin k → Fin n)
    (h : ∀ a, idx' a = Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ (idx a)) :
    tailCoeffD hD (by omega) hn pat idx' = -tailCoeffD hD (by omega) hn pat idx := by
  classical
  unfold tailCoeffD
  rw [← neg_div]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hm : Matches pat (σ * Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) idx' ↔
      Matches pat σ idx := by
    unfold Matches
    simp only [Equiv.Perm.mul_apply, h, Equiv.swap_apply_self]
  rw [Equiv.coe_mulRight, phiD_mul_swap_last_two hD hD4 hn σ]
  by_cases hh : Matches pat σ idx
  · rw [if_pos hh, if_pos (hm.2 hh)]; push_cast; ring
  · rw [if_neg hh, if_neg (mt hm.1 hh), neg_zero]

section

variable {n k D : ℕ} (hD : Even D) (hD4 : 4 ≤ D) (hn : D ≤ n) (hk : 4 ≤ k)
  (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)

/-- With a free last gap the placements without the final pair `n - 2, n - 1`
cancel. -/
theorem sum_cancel (hy : adj ⟨k - 2, by omega⟩ = false)
    [DecidablePred fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx] :
    ∑ idx ∈ (univ.filter fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx).filter
        (fun idx => ¬ ((idx ⟨k - 2, by omega⟩).1 = n - 2 ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1)),
      tailCoeffD hD (by omega) hn pat idx = 0 := by
  classical
  set s := Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ with hs
  have hfix : ∀ x : Fin n, x.1 < n - 2 → s x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp only at this; omega)
      (fun h => by have := congrArg Fin.val h; simp only at this; omega)
  have hge : ∀ x : Fin n, n - 2 ≤ x.1 → n - 2 ≤ (s x).1 := by
    intro x hx
    rcases (by have := x.2; omega : x.1 = n - 2 ∨ x.1 = n - 1) with h | h
    · rw [show x = ⟨n - 2, by omega⟩ from Fin.ext h, hs, Equiv.swap_apply_left]
      simp only; omega
    · rw [show x = ⟨n - 1, by omega⟩ from Fin.ext h, hs, Equiv.swap_apply_right]
  have hbelow : ∀ idx : Fin k → Fin n, StrictMono idx →
      ¬ ((idx ⟨k - 2, by omega⟩).1 = n - 2 ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1) →
      ∀ i : Fin k, i.1 < k - 1 → (idx i).1 < n - 2 := by
    intro idx hmono hnot i hi
    have h1 : (idx ⟨k - 2, by omega⟩).1 < (idx ⟨k - 1, by omega⟩).1 :=
      hmono (by rw [Fin.lt_def]; simp only; omega)
    have h2 := (idx ⟨k - 1, by omega⟩).2
    have h3 := hmono.monotone (show i ≤ ⟨k - 2, by omega⟩ by rw [Fin.le_def]; simp only; omega)
    rw [Fin.le_def] at h3
    by_contra hcon
    exact hnot ⟨by omega, by omega⟩
  refine sum_involution (fun idx _ a => s (idx a)) ?_ ?_ ?_ ?_
  · intro idx _
    rw [tailCoeffD_swap hD hD4 hn pat idx (fun a => s (idx a)) fun a => rfl]
    ring
  · intro idx hidx hne heq
    rw [mem_filter, mem_filter] at hidx
    have h1 := tailCoeffD_swap hD hD4 hn pat idx (fun a => s (idx a)) fun a => rfl
    rw [heq] at h1
    exact hne (by linarith)
  · intro idx hidx
    rw [mem_filter, mem_filter] at hidx ⊢
    obtain ⟨⟨-, hmono, hres⟩, hnot⟩ := hidx
    have hb := hbelow idx hmono hnot
    refine ⟨⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · intro a b hab
      have hab' := hmono hab
      have ha : (idx a).1 < n - 2 := hb a (by rw [Fin.lt_def] at hab; have := b.2; omega)
      show s (idx a) < s (idx b)
      rw [hfix _ ha]
      by_cases h : (idx b).1 < n - 2
      · rw [hfix _ h]; exact hab'
      · rw [Fin.lt_def]
        exact lt_of_lt_of_le ha (hge _ (not_lt.1 h))
    · intro i hi
      have hi2 : i.1 ≠ k - 2 := fun h => by
        rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h, hy] at hi
        exact Bool.false_ne_true hi
      have := i.2
      show (s (idx ⟨i.1 + 1, by omega⟩)).1 = (s (idx ⟨i.1, by omega⟩)).1 + 1
      rw [hfix _ (hb _ (by simp only; omega)), hfix _ (hb _ (by simp only; omega))]
      exact hres i hi
    · rintro ⟨h1, -⟩
      have h2 := hb ⟨k - 2, by omega⟩ (by simp only; omega)
      have h3 : (s (idx ⟨k - 2, by omega⟩)).1 = n - 2 := h1
      rw [hfix _ h2] at h3
      omega
  · intro idx _
    funext a
    exact Equiv.swap_apply_self _ _ _

/-- With an adjacent final pair only two positions of that pair contribute. -/
theorem sum_two_ends (hy : adj ⟨k - 2, by omega⟩ = true)
    [DecidablePred fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx] :
    ∑ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
        tailCoeffD hD (by omega) hn pat idx =
      ∑ w ∈ range 2, ∑ idx ∈ (univ.filter fun idx : Fin k → Fin n =>
          StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨k - 2, by omega⟩).1 = n - 2 - w ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1 - w),
        tailCoeffD hD (by omega) hn pat idx := by
  classical
  rw [sum_range_succ, sum_range_one, sum_filter (s := univ.filter _), sum_filter (s := univ.filter _),
    ← sum_add_distrib]
  refine sum_congr rfl fun idx hidx => ?_
  rw [mem_filter] at hidx
  obtain ⟨-, hmono, hres⟩ := hidx
  have h3 := hres ⟨k - 2, by omega⟩ hy
  have h3' : (idx ⟨k - 1, by omega⟩).1 = (idx ⟨k - 2, by omega⟩).1 + 1 := by
    rw [← h3]; exact congrArg (fun b => (idx b).1) (Fin.ext (by simp only; omega))
  have h4 := (idx ⟨k - 1, by omega⟩).2
  by_cases h1 : (idx ⟨k - 2, by omega⟩).1 = n - 2
  · rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), add_zero]
  · by_cases h2 : (idx ⟨k - 2, by omega⟩).1 = n - 3
    · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      have hle : ∀ a : Fin k, (idx a).1 < n - 2 := by
        intro a
        have := hmono.monotone (show a ≤ ⟨k - 1, by omega⟩ by
          rw [Fin.le_def]; simp only; have := a.2; omega)
        rw [Fin.le_def] at this
        omega
      refine tailCoeffD_eq_zero_of_not_use hD hD4 hn pat idx hmono ?_ ?_
      · rintro ⟨a, ha⟩
        have := hle a
        omega
      · rintro ⟨a, ha⟩
        have := hle a
        omega

/-- Homomesy in terms of the placements with a prescribed end. -/
theorem sum_ends_eq_zero (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)))
    [DecidablePred fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx] :
    ∑ w ∈ range (if adj ⟨k - 2, by omega⟩ then 2 else 1),
      ∑ idx ∈ (univ.filter fun idx : Fin k → Fin n =>
          StrictMono idx ∧ Respects adj idx).filter
        (fun idx => (idx ⟨k - 2, by omega⟩).1 = n - 2 - w ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1 - w),
        tailCoeffD hD (by omega) hn pat idx = 0 := by
  classical
  have h0 := sum_tailCoeffD_eq_zero_of_homomesic hD hD4 hn pat adj hhom
  have h0' : ∑ idx ∈ univ.filter (fun idx : Fin k → Fin n => StrictMono idx ∧ Respects adj idx),
      tailCoeffD hD (by omega) hn pat idx = 0 := by
    rw [← h0]; exact sum_congr (by ext; simp) fun _ _ => rfl
  cases hy : adj ⟨k - 2, by omega⟩ with
  | true =>
    rw [if_pos rfl, ← sum_two_ends hD hD4 hn hk pat adj hy, h0']
  | false =>
    rw [if_neg (by simp), sum_range_one]
    have h1 := sum_cancel hD hD4 hn hk pat adj hy
    rw [← sum_filter_add_sum_filter_not _ (fun idx : Fin k → Fin n =>
      (idx ⟨k - 2, by omega⟩).1 = n - 2 ∧ (idx ⟨k - 1, by omega⟩).1 = n - 1), h1, add_zero] at h0'
    simpa using h0'

end

end LehmerHomomesy
