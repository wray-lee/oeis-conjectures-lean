import Mathlib.Tactic

/-!
# A combinatorial lemma on increasing integer sequences

This is Lemma 4.1 of the proof of the Albert--Tannock conjecture
(see `.scratch/r324/proof.md`).  Let `x₀ < x₁ < … < x_{M-1}` be integers with `M ≥ 3` and
`k ≥ 1`.  Write `d(i,j) = x_j - x_i - 1`.  If there are `2 ≤ i < j ≤ M` (1-indexed) with
`d(i,j) ≥ k`, and `d(1,M-1) ≥ k`, then either there are `i < j < l` with
`d(i,j) ≥ k` and `d(j,l) ≥ k`, or there are `i < j < l < m` with
`min (d(i,j)) (d(l,m)) + d(j,l) ≥ k - 1`.

The statement is over `ℤ` so that all arithmetic is linear and `omega` can handle it.
-/

namespace Prol

/-- Lemma 4.1 of the proof.  Indices are 0-indexed `Fin M`; the hypotheses are
`∃ 1 ≤ i < j, d(i,j) ≥ k` and `d(0, M-2) ≥ k`. -/
theorem comb_lemma {k M : ℕ} (hk : 1 ≤ k) (hM : 3 ≤ M) (x : Fin M → ℤ) (hx : StrictMono x)
    (h1 : ∃ i j : Fin M, 1 ≤ i.1 ∧ i < j ∧ (k : ℤ) ≤ x j - x i - 1)
    (h2 : (k : ℤ) ≤ x ⟨M - 2, by omega⟩ - x ⟨0, by omega⟩ - 1) :
    (∃ i j l : Fin M, i < j ∧ j < l ∧ (k : ℤ) ≤ x j - x i - 1 ∧ (k : ℤ) ≤ x l - x j - 1) ∨
    (∃ i j l m : Fin M, i < j ∧ j < l ∧ l < m ∧
      (k : ℤ) - 1 ≤ min (x j - x i - 1) (x m - x l - 1) + (x l - x j - 1)) := by
  by_cases hM3 : M = 3
  · subst hM3
    obtain ⟨i, j, hi1, hij, hkij⟩ := h1
    have hi : i = ⟨1, by omega⟩ := Fin.ext (by
      have := i.isLt; have := j.isLt
      change i.1 = 1
      omega)
    have hj : j = ⟨2, by omega⟩ := Fin.ext (by
      have := i.isLt; have := j.isLt
      change j.1 = 2
      omega)
    refine Or.inl ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, ?_, ?_⟩
    · simpa using h2
    · simpa [← hi, ← hj] using hkij
  · have hM4 : 4 ≤ M := by omega
    let a0 : Fin M := ⟨0, by omega⟩
    let a1 : Fin M := ⟨1, by omega⟩
    let a2 : Fin M := ⟨M - 2, by omega⟩
    let a3 : Fin M := ⟨M - 1, by omega⟩
    have h01 : a0 < a1 := by simp [a0, a1]
    have h12 : a1 < a2 := by simp [a1, a2]; omega
    have h23 : a2 < a3 := by simp [a2, a3]; omega
    have h02 : a0 < a2 := lt_trans h01 h12
    have h13 : a1 < a3 := lt_trans h12 h23
    have h03 : a0 < a3 := lt_trans h02 h23
    by_cases hk1 : k = 1
    · subst hk1
      refine Or.inr ⟨a0, a1, a2, a3, h01, h12, h23, ?_⟩
      have hA : 0 ≤ x a1 - x a0 - 1 := by have := hx h01; omega
      have hZ : 0 ≤ x a3 - x a2 - 1 := by have := hx h23; omega
      have hB : 0 ≤ x a2 - x a1 - 1 := by have := hx h12; omega
      have hmin : 0 ≤ min (x a1 - x a0 - 1) (x a3 - x a2 - 1) := le_min hA hZ
      omega
    · have hk2 : (2 : ℤ) ≤ (k : ℤ) := by omega
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hnoG1, hnoG2⟩ := hcon
      have h4 : min (x a1 - x a0 - 1) (x a3 - x a2 - 1) + (x a2 - x a1 - 1) ≤ (k : ℤ) - 2 := by
        by_contra hlt
        have hlt' : (k : ℤ) - 1 ≤
            min (x a1 - x a0 - 1) (x a3 - x a2 - 1) + (x a2 - x a1 - 1) := by omega
        exact hnoG2 ⟨a0, a1, a2, a3, h01, h12, h23, hlt'⟩
      have hsum : (k : ℤ) ≤ x a2 - x a0 - 1 := by simpa [a2, a0] using h2
      have hza : x a3 - x a2 - 1 < x a1 - x a0 - 1 := by
        by_contra hle
        have hle' : x a1 - x a0 - 1 ≤ x a3 - x a2 - 1 := by omega
        have hmin : min (x a1 - x a0 - 1) (x a3 - x a2 - 1) = x a1 - x a0 - 1 :=
          min_eq_left hle'
        omega
      have hzb : x a3 - x a2 - 1 + (x a2 - x a1 - 1) ≤ (k : ℤ) - 2 := by
        have hmin : min (x a1 - x a0 - 1) (x a3 - x a2 - 1) = x a3 - x a2 - 1 :=
          min_eq_right hza.le
        omega
      have hj_top : ∀ i j : Fin M, 1 ≤ i.1 → i < j → (k : ℤ) ≤ x j - x i - 1 → j = a3 := by
        intro i j hi1 hij hkij
        by_contra hne
        have hne' : j.1 ≠ M - 1 := by
          intro h
          exact hne (Fin.ext h)
        have hjle : j ≤ a2 := by
          rw [Fin.le_def]; change j.1 ≤ M - 2
          have := j.isLt; omega
        have hxi : x a1 ≤ x i :=
          hx.monotone (by rw [Fin.le_def]; change (1 : ℕ) ≤ i.1; exact hi1)
        have hxj : x j ≤ x a2 := hx.monotone hjle
        have hb : (k : ℤ) ≤ x a2 - x a1 - 1 := by omega
        have hmin0 : 0 ≤ min (x a1 - x a0 - 1) (x a3 - x a2 - 1) := by
          apply le_min <;> (have h1' := hx h01; have h3' := hx h23; omega)
        omega
      obtain ⟨i, j, hi1, hij, hkij⟩ := h1
      have hj : j = a3 := hj_top i j hi1 hij hkij
      have hkij3 : (k : ℤ) ≤ x a3 - x i - 1 := by rw [← hj]; exact hkij
      have hilt3 : i < a3 := by rw [← hj]; exact hij
      have hb0 : 0 ≤ x a2 - x a1 - 1 := by have := hx h12; omega
      have hia2 : i < a2 := by
        have hi_lt : i.1 < M - 1 := hilt3
        have hne : i.1 ≠ M - 2 := by
          intro heq
          have hia2' : i = a2 := Fin.ext heq
          rw [hia2'] at hkij3
          omega
        rw [Fin.lt_def]; change i.1 < M - 2
        have := i.isLt
        omega
      have hno : ¬ (k : ℤ) ≤ x a2 - x i - 1 := by
        intro hk2'
        have h := hj_top i a2 hi1 hia2 hk2'
        exact absurd (congrArg Fin.val h) (by change M - 2 ≠ M - 1; omega)
      have hxi : x a1 ≤ x i :=
        hx.monotone (by rw [Fin.le_def]; change (1 : ℕ) ≤ i.1; exact hi1)
      omega

end Prol
