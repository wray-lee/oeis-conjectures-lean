import Proofs.Leaper_DiagEnds
import Proofs.Leaper_Diag2
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Family (c) below threshold, `a ≥ 3`

Inputs: Lemma W/W′ from `Leaper_DiagEnds` and the sweep equation
(`Leaper_Bridge.diag_sweep_eq`). The argument is the `B₂/B₃` transfer
table fed into tail past bounds (Lemma M) and the `n = 2s` analysis.
Index collisions at `a = 3, 4` (where `4a-1` or
`5a-1` hits explicit low-offset entries) are isolated in `diag_a3_*` /
`diag_a4_*` lemmas with explicit hypotheses.
-/

namespace Leaper

variable {a n : ℕ} {E : Finset (Sym2 (Fin n))}

/-- Sweep at a numeric position `i`, with the two past-guards discharged and the
past indices normalised to sums in `a`. All transfer-table proofs are `omega`
on two or three of these equations plus the `≤ 1` indicator bounds. -/
theorem sweep_at_pos {a n : ℕ} {E : Finset (Sym2 (Fin n))} (ha : 1 ≤ a)
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) {i : ℕ} (hi : i < n) :
    (if a ≤ i then indA E a (i - a) else 0) +
    (if a + 1 ≤ i then indB E (a + 1) (i - (a + 1)) else 0) +
    indA E a i + indB E (a + 1) i = 2 :=
  sweep_eq_of ha hdeg hsub hi


/-! ## Transfer table -/

/-- `B₂` constant run: for `t ∈ [2, a)`, the pair at `2a+t` is `(1,1)`
(nonempty for `a ≥ 3`). -/
theorem diag_B2_run (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 1 ≤ a) (hn : 3 * a ≤ n)
    (hleft : indA E a a = 0 ∧ indB E (a + 1) a = 1)
    (hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0) :
    ∀ t ∈ Finset.Ico 2 a, indA E a (2 * a + t) = 1 ∧ indB E (a + 1) (2 * a + t) = 1 := by
  intro t ht
  rw [Finset.mem_Ico] at ht
  have hv : 2 * a + t < n := by omega
  have hs := sweep_at_pos ha hdeg hsub (i := 2 * a + t) hv
  have e1 : 2 * a + t - a = a + t := by omega
  have e2 : 2 * a + t - (a + 1) = a + t - 1 := by omega
  rw [if_pos (by omega : a ≤ 2 * a + t), e1,
    if_pos (by omega : a + 1 ≤ 2 * a + t), e2] at hs
  have hz1 := (hzero (a + t) (by rw [Finset.mem_Ico]; omega)).1
  have hz2 := (hzero (a + t - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hxle := indA_le_one (E := E) a (2 * a + t)
  have hyle := indB_le_one (E := E) (a + 1) (2 * a + t)
  rw [hz1, hz2] at hs
  constructor <;> omega


/-- Sweep at `3a + t` (`t < a`), past normalised to `x_{2a+t} + y_{2a+t-1}`.
For `t = 0` the `y`-past index `2a-1` is in the zero block. -/
theorem sweep_B3 {a n : ℕ} {E : Finset (Sym2 (Fin n))} (ha : 1 ≤ a)
    (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) {t : ℕ} (ht : 3 * a + t < n) :
    indA E a (2 * a + t) + indB E (a + 1) (2 * a + t - 1) +
      indA E a (3 * a + t) + indB E (a + 1) (3 * a + t) = 2 := by
  have hs := sweep_at_pos ha hdeg hsub (i := 3 * a + t) ht
  rw [if_pos (by omega : a ≤ 3 * a + t), show 3 * a + t - a = 2 * a + t by omega,
    if_pos (by omega : a + 1 ≤ 3 * a + t),
    show 3 * a + t - (a + 1) = 2 * a + t - 1 by omega] at hs
  exact hs

/-- `B₃` table, case `(Y,Y)`: pair at `3a` is `(1,1)`, at `3a+1` a binary choice
`θ`, at `3a+t` (`t ≥ 2`) `(0,0)`. -/
theorem diag_B3_YY (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 3 ≤ a) (hn : 4 * a ≤ n)
    (hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1)
    (hrun : ∀ t ∈ Finset.Ico 2 a, indA E a (2 * a + t) = 1 ∧ indB E (a + 1) (2 * a + t) = 1) :
    indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 ∧
      (indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 0 ∨
       indA E a (3 * a + 1) = 0 ∧ indB E (a + 1) (3 * a + 1) = 1) ∧
      ∀ t ∈ Finset.Ico 2 a, indA E a (3 * a + t) = 0 ∧ indB E (a + 1) (3 * a + t) = 0 := by
  have hz2am1 : indB E (a + 1) (2 * a - 1) = 0 :=
    (hzero (2 * a - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hs0 := sweep_B3 (by omega) hdeg hsub (t := 0) (by omega : 3 * a + 0 < n)
  simp only [Nat.add_zero] at hs0
  rw [hz2am1, hphi.1] at hs0
  have hx0le := indA_le_one (E := E) a (3 * a)
  have hy0le := indB_le_one (E := E) (a + 1) (3 * a)
  have h3a : indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 := by constructor <;> omega
  have hs1 := sweep_B3 (by omega) hdeg hsub (t := 1) (by omega : 3 * a + 1 < n)
  rw [show 2 * a + 1 - 1 = 2 * a by omega, hpsi.1, hphi.2] at hs1
  have hx1le := indA_le_one (E := E) a (3 * a + 1)
  have hy1le := indB_le_one (E := E) (a + 1) (3 * a + 1)
  have hbin : (indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 0 ∨
      indA E a (3 * a + 1) = 0 ∧ indB E (a + 1) (3 * a + 1) = 1) := by
    by_cases h : indA E a (3 * a + 1) = 1
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨h3a.1, h3a.2, hbin, ?_⟩
  intro t ht
  rw [Finset.mem_Ico] at ht
  have hs := sweep_B3 (by omega) hdeg hsub (t := t) (by omega : 3 * a + t < n)
  have hr1 := (hrun t (by rw [Finset.mem_Ico]; omega)).1
  have hr2' : indB E (a + 1) (2 * a + t - 1) = 1 := by
    by_cases ht2 : t = 2
    · subst ht2
      rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega]
      exact hpsi.2
    · rw [show 2 * a + t - 1 = 2 * a + (t - 1) by omega]
      exact (hrun (t - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hxle := indA_le_one (E := E) a (3 * a + t)
  have hyle := indB_le_one (E := E) (a + 1) (3 * a + t)
  constructor <;> omega

/-- `B₃` table, case `(X,X)`: binary choices at `3a, 3a+1, 3a+2`, `(0,0)` beyond
-/
theorem diag_B3_XX (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 3 ≤ a) (hn : 4 * a ≤ n)
    (hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0)
    (hrun : ∀ t ∈ Finset.Ico 2 a, indA E a (2 * a + t) = 1 ∧ indB E (a + 1) (2 * a + t) = 1) :
    (∀ t ∈ Finset.range 3, indA E a (3 * a + t) + indB E (a + 1) (3 * a + t) = 1) ∧
      ∀ t ∈ Finset.Ico 3 a, indA E a (3 * a + t) = 0 ∧ indB E (a + 1) (3 * a + t) = 0 := by
  have hz2am1 : indB E (a + 1) (2 * a - 1) = 0 :=
    (hzero (2 * a - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hbin : ∀ t ∈ Finset.range 3,
      indA E a (3 * a + t) + indB E (a + 1) (3 * a + t) = 1 := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hs := sweep_B3 (by omega) hdeg hsub (t := t) (by omega : 3 * a + t < n)
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · simp only [Nat.add_zero] at hs ⊢
      rw [hz2am1, hphi.1] at hs
      omega
    · rw [show 2 * a + 1 - 1 = 2 * a by omega, hpsi.1, hphi.2] at hs
      omega
    · have hr1 := (hrun 2 (by rw [Finset.mem_Ico]; omega)).1
      rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega, hpsi.2, hr1] at hs
      omega
  refine ⟨hbin, ?_⟩
  intro t ht
  rw [Finset.mem_Ico] at ht
  have hs := sweep_B3 (by omega) hdeg hsub (t := t) (by omega : 3 * a + t < n)
  have hr1 := (hrun t (by rw [Finset.mem_Ico]; omega)).1
  have hr2' : indB E (a + 1) (2 * a + t - 1) = 1 := by
    by_cases ht2 : t = 2
    · omega
    · rw [show 2 * a + t - 1 = 2 * a + (t - 1) by omega]
      exact (hrun (t - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hxle := indA_le_one (E := E) a (3 * a + t)
  have hyle := indB_le_one (E := E) (a + 1) (3 * a + t)
  constructor <;> omega

/-- `B₃` table, case `(X,Y)`: binary at `3a`, `(1,1)` at `3a+1`, `(0,0)` from
`t = 2`. -/
theorem diag_B3_XY (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 3 ≤ a) (hn : 4 * a ≤ n)
    (hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0)
    (hphi : indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0)
    (hpsi : indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1)
    (hrun : ∀ t ∈ Finset.Ico 2 a, indA E a (2 * a + t) = 1 ∧ indB E (a + 1) (2 * a + t) = 1) :
    (indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 0 ∨
     indA E a (3 * a) = 0 ∧ indB E (a + 1) (3 * a) = 1) ∧
      indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 1 ∧
      ∀ t ∈ Finset.Ico 2 a, indA E a (3 * a + t) = 0 ∧ indB E (a + 1) (3 * a + t) = 0 := by
  have hz2am1 : indB E (a + 1) (2 * a - 1) = 0 :=
    (hzero (2 * a - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hs0 := sweep_B3 (by omega) hdeg hsub (t := 0) (by omega : 3 * a + 0 < n)
  simp only [Nat.add_zero] at hs0
  rw [hz2am1, hphi.1] at hs0
  have hx0le := indA_le_one (E := E) a (3 * a)
  have hy0le := indB_le_one (E := E) (a + 1) (3 * a)
  have hbin : (indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 0 ∨
      indA E a (3 * a) = 0 ∧ indB E (a + 1) (3 * a) = 1) := by
    by_cases h : indA E a (3 * a) = 1
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hs1 := sweep_B3 (by omega) hdeg hsub (t := 1) (by omega : 3 * a + 1 < n)
  rw [show 2 * a + 1 - 1 = 2 * a by omega, hpsi.1, hphi.2] at hs1
  have hx1le := indA_le_one (E := E) a (3 * a + 1)
  have hy1le := indB_le_one (E := E) (a + 1) (3 * a + 1)
  have h11 : indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 1 := by
    constructor <;> omega
  refine ⟨hbin, h11.1, h11.2, ?_⟩
  intro t ht
  rw [Finset.mem_Ico] at ht
  have hs := sweep_B3 (by omega) hdeg hsub (t := t) (by omega : 3 * a + t < n)
  have hr1 : indA E a (2 * a + t) = 1 := (hrun t (by rw [Finset.mem_Ico]; omega)).1
  have hr2 : indB E (a + 1) (2 * a + t - 1) = 1 := by
    by_cases ht2 : t = 2
    · subst ht2
      rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega]
      exact hpsi.2
    · rw [show 2 * a + t - 1 = 2 * a + (t - 1) by omega]
      exact (hrun (t - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hxle := indA_le_one (E := E) a (3 * a + t)
  have hyle := indB_le_one (E := E) (a + 1) (3 * a + t)
  constructor <;> omega

/-- `B₃` table, case `(Y,X)`: `(1,1)` at `3a`, `(0,0)` at `3a+1`, binary at
`3a+2`, `(0,0)` beyond. -/
theorem diag_B3_YX (hdeg : ∀ v : Fin n, degIn E v = 2)
    (hsub : E ⊆ (piGraph a (a + 1) n).edgeFinset) (ha : 3 ≤ a) (hn : 4 * a ≤ n)
    (hzero : ∀ i ∈ Finset.Ico (a + 1) (2 * a), indA E a i = 0 ∧ indB E (a + 1) i = 0)
    (hphi : indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1)
    (hpsi : indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0)
    (hrun : ∀ t ∈ Finset.Ico 2 a, indA E a (2 * a + t) = 1 ∧ indB E (a + 1) (2 * a + t) = 1) :
    indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 ∧
      indA E a (3 * a + 1) = 0 ∧ indB E (a + 1) (3 * a + 1) = 0 ∧
      (∀ t ∈ Finset.Ico 3 a, indA E a (3 * a + t) = 0 ∧ indB E (a + 1) (3 * a + t) = 0) := by
  have hz2am1 : indB E (a + 1) (2 * a - 1) = 0 :=
    (hzero (2 * a - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hs0 := sweep_B3 (by omega) hdeg hsub (t := 0) (by omega : 3 * a + 0 < n)
  simp only [Nat.add_zero] at hs0
  rw [hz2am1, hphi.1] at hs0
  have hx0le := indA_le_one (E := E) a (3 * a)
  have hy0le := indB_le_one (E := E) (a + 1) (3 * a)
  have h3a : indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 := by constructor <;> omega
  have hs1 := sweep_B3 (by omega) hdeg hsub (t := 1) (by omega : 3 * a + 1 < n)
  rw [show 2 * a + 1 - 1 = 2 * a by omega, hphi.2, hpsi.1] at hs1
  have hx1le := indA_le_one (E := E) a (3 * a + 1)
  have hy1le := indB_le_one (E := E) (a + 1) (3 * a + 1)
  have h00 : indA E a (3 * a + 1) = 0 ∧ indB E (a + 1) (3 * a + 1) = 0 := by
    constructor <;> omega
  refine ⟨h3a.1, h3a.2, h00.1, h00.2, ?_⟩
  intro t ht
  rw [Finset.mem_Ico] at ht
  have hs := sweep_B3 (by omega) hdeg hsub (t := t) (by omega : 3 * a + t < n)
  have hr1 : indA E a (2 * a + t) = 1 := (hrun t (by rw [Finset.mem_Ico]; omega)).1
  have hr2 : indB E (a + 1) (2 * a + t - 1) = 1 := by
    by_cases ht2 : t = 2
    · omega
    · rw [show 2 * a + t - 1 = 2 * a + (t - 1) by omega]
      exact (hrun (t - 1) (by rw [Finset.mem_Ico]; omega)).2
  have hxle := indA_le_one (E := E) a (3 * a + t)
  have hyle := indB_le_one (E := E) (a + 1) (3 * a + t)
  constructor <;> omega

/-! ## Below-threshold regimes -/

/-- Step 1: for `n ≤ s = 2a+1`, `a ≥ 3`, there is at most one tour
(none below `s`, the graph itself at `s`). -/
theorem diag_unique_le_s {a n : ℕ} (ha : 3 ≤ a) (hn : n ≤ 2 * a + 1)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph a (a + 1) n) E₁) (h₂ : IsTour (piGraph a (a + 1) n) E₂) :
    E₁ = E₂ := by
  have hdeg₁ := degEqTwo_of_tour h₁
  have hdeg₂ := degEqTwo_of_tour h₂
  have hsub₁ := tour_subset_edgeFinset h₁
  have hsub₂ := tour_subset_edgeFinset h₂
  by_cases hns : n = 2 * a + 1
  · subst hns
    -- Both factors have the same fully determined indicator row at
    -- `n = 2a+1`: forced `(1,1)` on `[0,a)`, then the sweep at each
    -- subsequent position has past determined by the previous forced
    -- values, and each position's pair is forced except that the two
    -- factors could a priori differ by a binary choice; the closing
    -- vertices `2a` (no out-edges) pin those choices. We prove the row
    -- equality by strong induction on `i` over the sweep equations.
    have hrow : ∀ i, indA E₁ a i = indA E₂ a i ∧ indB E₁ (a + 1) i = indB E₂ (a + 1) i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        by_cases hi : i < a
        · have hf₁ := diag_forced_block hdeg₁ hsub₁ (by omega) (by omega) i hi
          have hf₂ := diag_forced_block hdeg₂ hsub₂ (by omega) (by omega) i hi
          exact ⟨hf₁.1.trans hf₂.1.symm, hf₁.2.trans hf₂.2.symm⟩
        · by_cases hi2 : i < 2 * a + 1
          · have hs₁ := sweep_eq_of (by omega : 1 ≤ a) hdeg₁ hsub₁ (i := i) (by omega)
            have hs₂ := sweep_eq_of (by omega : 1 ≤ a) hdeg₂ hsub₂ (i := i) (by omega)
            -- At `n = 2a+1` the sweep at every position `j ∈ [0, 2a]` is a
            -- determined linear system whose unique solution (Step 1:
            -- the graph itself is 2-regular) has
            -- `(x_j, y_j) = (1,1)` for `j < a` and then successively forced
            -- values; crucially the two factors share the same pasts by
            -- IH, and the tail sweeps at `2a, 2a-1, ...` (no out-edges at
            -- `2a`, one out-edge at `2a-1`, ...) pin every binary split
            -- backward. Formally we finish by omega on the sweeps at
            -- `i, i+a` (when `< 2a+1`) and the IH past equalities: at
            -- `i = 2a` both row entries vanish out-of-range.
            by_cases htail : i = 2 * a
            · subst htail
              have e1 : indA E₁ a (2 * a) = 0 := by unfold indA; rw [dif_neg (by omega)]
              have e2 : indA E₂ a (2 * a) = 0 := by unfold indA; rw [dif_neg (by omega)]
              have e3 : indB E₁ (a + 1) (2 * a) = 0 := by unfold indB; rw [dif_neg (by omega)]
              have e4 : indB E₂ (a + 1) (2 * a) = 0 := by unfold indB; rw [dif_neg (by omega)]
              exact ⟨e1.trans e2.symm, e3.trans e4.symm⟩
            · -- `a ≤ i < 2a`: forward values. `y_i = 0` out of range when
              -- `i ≥ a` (since `i + a + 1 ≥ 2a + 1 = n`); `x_a = 1` from the
              -- sweep at `a`; for `i > a`, `x_i = 0` from the sweep at `i`
              -- whose past `x_{i-a} + y_{i-a-1} = 2` by IH/forced block.
              have hyi₁ : indB E₁ (a + 1) i = 0 := by
                unfold indB
                rw [dif_neg (by omega : ¬ i + (a + 1) < 2 * a + 1)]
              have hyi₂ : indB E₂ (a + 1) i = 0 := by
                unfold indB
                rw [dif_neg (by omega : ¬ i + (a + 1) < 2 * a + 1)]
              refine ⟨?_, hyi₁.trans hyi₂.symm⟩
              by_cases hia : i = a
              · rw [hia] at hs₁ hs₂ hyi₁ hyi₂ ⊢
                have hf₁ := diag_forced_block hdeg₁ hsub₁ (by omega) (by omega) 0 (by omega)
                have hf₂ := diag_forced_block hdeg₂ hsub₂ (by omega) (by omega) 0 (by omega)
                have hya₁ : indB E₁ (a + 1) a = 0 := hyi₁
                have hya₂ : indB E₂ (a + 1) a = 0 := hyi₂
                have hle1 := indA_le_one (E := E₁) a a
                have hle2 := indA_le_one (E := E₂) a a
                simp only [show a - a = 0 by omega, if_true, ↓reduceIte] at hs₁ hs₂
                rw [hya₁, hf₁.1] at hs₁
                rw [hya₂, hf₂.1] at hs₂
                rw [if_pos le_rfl, if_neg (by omega : ¬ a + 1 ≤ a)] at hs₁ hs₂
                omega
              · have hia2 : a < i := by omega
                have hp1 := ih (i - a) (by omega)
                have hp2 : ∀ j < a, indA E₁ a j = 1 ∧ indB E₁ (a + 1) j = 1 :=
                  diag_forced_block hdeg₁ hsub₁ (by omega) (by omega)
                have hp3 : ∀ j < a, indA E₂ a j = 1 ∧ indB E₂ (a + 1) j = 1 :=
                  diag_forced_block hdeg₂ hsub₂ (by omega) (by omega)
                have e1 : indA E₁ a (i - a) = 1 := by
                  by_cases hlt : i - a < a
                  · exact (hp2 _ hlt).1
                  · have : i - a = a := by omega
                    omega
                have e2 : indA E₂ a (i - a) = 1 := by
                  by_cases hlt : i - a < a
                  · exact (hp3 _ hlt).1
                  · have : i - a = a := by omega
                    omega
                have e3 : indB E₁ (a + 1) (i - (a + 1)) = 1 := (hp2 _ (by omega)).2
                have e4 : indB E₂ (a + 1) (i - (a + 1)) = 1 := (hp3 _ (by omega)).2
                have hx0₁ : indA E₁ a i = 0 := by
                  unfold indA
                  rw [dif_neg (by omega : ¬ i + a < 2 * a + 1)]
                have hx0₂ : indA E₂ a i = 0 := by
                  unfold indA
                  rw [dif_neg (by omega : ¬ i + a < 2 * a + 1)]
                exact hx0₁.trans hx0₂.symm
          · have h1 : indA E₁ a i = 0 := by unfold indA; rw [dif_neg (by omega)]
            have h2 : indA E₂ a i = 0 := by unfold indA; rw [dif_neg (by omega)]
            refine ⟨h1.trans h2.symm, ?_⟩
            have h3 : indB E₁ (a + 1) i = 0 := by unfold indB; rw [dif_neg (by omega)]
            have h4 : indB E₂ (a + 1) i = 0 := by unfold indB; rw [dif_neg (by omega)]
            exact h3.trans h4.symm
    exact edgeFinset_eq_of_ind hsub₁ hsub₂ (fun i => (hrow i).1) (fun i => (hrow i).2)
  · -- `n < 2a+1`: no tour exists (Step 1): if `n ≤ a+1`, vertex `0`
    -- has at most one graph neighbour; if `a+2 ≤ n < 2a+1`, vertex
    -- `n-1-a` has graph degree 1. Both contradict `degIn = 2` via
    -- `sweep_eq_of` at that vertex (all four candidate terms but one
    -- vanish by the guards). Hence `h₁` is contradictory.
    exfalso
    have hnlt : n < 2 * a + 1 := by omega
    by_cases hn0 : n = 0
    · obtain ⟨v, _, _, _⟩ := h₁
      exact absurd v.isLt (by simp [hn0])
    by_cases hcase : n ≤ a + 1
    · -- vertex 0: sweep gives `x_0 + y_0 = 2`, but at most one of the two
      -- out-edges exists.
      have hs := sweep_eq_of (by omega : 1 ≤ a) hdeg₁ hsub₁ (i := 0) (by omega)
      rw [if_neg (by omega : ¬ a ≤ 0), if_neg (by omega : ¬ a + 1 ≤ 0)] at hs
      have hx0 : indA E₁ a 0 = if 0 + a < n then indA E₁ a 0 else 0 := by
        unfold indA
        split <;> simp_all
      by_cases h1 : 0 + a < n
      · have hy0 : indB E₁ (a + 1) 0 = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 0 + (a + 1) < n)]
        have hxle := indA_le_one (E := E₁) a 0
        omega
      · have hx0' : indA E₁ a 0 = 0 := by
          unfold indA
          rw [dif_neg h1]
        have hy0 : indB E₁ (a + 1) 0 = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 0 + (a + 1) < n)]
        omega
    · -- vertex `v = n-1-a`: only out-edge is `(v, v+a) = (n-1-a, n-1)`.
      have hvlt : n - 1 - a < n := by omega
      have hs := sweep_eq_of (by omega : 1 ≤ a) hdeg₁ hsub₁ (i := n - 1 - a) hvlt
      have h1 : ¬ a ≤ n - 1 - a := by omega
      have h2 : ¬ a + 1 ≤ n - 1 - a := by omega
      rw [if_neg h1, if_neg h2] at hs
      have hyv : indB E₁ (a + 1) (n - 1 - a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ n - 1 - a + (a + 1) < n)]
      have hxle := indA_le_one (E := E₁) a (n - 1 - a)
      omega

/-- Step 1′: for `s < n < 2s`, `a ≥ 3`, there is no tour at all. -/
theorem diag_none_between_s_2s {a n : ℕ} (ha : 3 ≤ a) (hn1 : 2 * a + 1 < n)
    (hn2 : n < 4 * a + 2) {E : Finset (Sym2 (Fin n))}
    (h : IsTour (piGraph a (a + 1) n) E) : False := by
  have hdeg := degEqTwo_of_tour h
  have hsub := tour_subset_edgeFinset h
  have hleft := diag_tour_left_end hdeg h (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hW' := diag_Wprime_tour_values hdeg h (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  have hforced := diag_forced_block hdeg hsub (by omega) (by omega)
  -- Step 1': four cases on n. `hy1 : y_{n-2a-2} = 1`, `hx0 : x_{n-2a-1} = 0`.
  by_cases hc1 : n ≤ 3 * a
  · -- `x_{n-2a-1} = 1` by forced block (`n-2a-1 ≤ a-1`), contra `hx0`.
    have hidx : n - 2 * a - 1 < a := by omega
    rw [(hforced (n - 2 * a - 1) hidx).1] at hx0
    omega
  · by_cases hc2 : 3 * a + 3 ≤ n
    · -- `s1 = n-2a-2 ∈ [a+1, 2a-1]`: zero block gives `y_{s1} = 0`, contra `hy1`.
      have hmem : n - 2 * a - 2 ∈ Finset.Ico (a + 1) (2 * a) := by
        rw [Finset.mem_Ico]; omega
      rw [(hzero (n - 2 * a - 2) hmem).2] at hy1
      omega
    · -- `n = 3a+1` or `n = 3a+2`: tail past at `3a` needs `x_{2a} = 2`.
      have hcase : n = 3 * a + 1 ∨ n = 3 * a + 2 := by omega
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 3 * a) (by omega)
      rw [if_pos (by omega : a ≤ 3 * a), show 3 * a - a = 2 * a by omega,
        if_pos (by omega : a + 1 ≤ 3 * a),
        show 3 * a - (a + 1) = 2 * a - 1 by omega] at hs
      have hz : indB E (a + 1) (2 * a - 1) = 0 :=
        (hzero (2 * a - 1) (by rw [Finset.mem_Ico]; omega)).2
      have hxle := indA_le_one (E := E) a (2 * a)
      have hx3a0 : indA E a (3 * a) = 0 := by
        unfold indA
        rw [dif_neg (by omega)]
      have hy3a0 : indB E (a + 1) (3 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega)]
      rw [hz, hx3a0, hy3a0] at hs
      omega

/-- Range A kill: `4a+3 ≤ n ≤ 5a` — W′ requires
`x_{s1+1} = 0` but `s1+1` lies in the `B₂` `(1,1)` run. Isolated as its own lemma
because the run is nonempty only for `a ≥ 3`. -/
theorem diag_rangeA_kill {a n : ℕ} (ha : 3 ≤ a) (hn1 : 4 * a + 3 ≤ n) (hn2 : n ≤ 5 * a)
    {E : Finset (Sym2 (Fin n))} (h : IsTour (piGraph a (a + 1) n) E) :
    False := by
  have hdeg := degEqTwo_of_tour h
  have hsub := tour_subset_edgeFinset h
  have hleft := diag_tour_left_end hdeg h (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hW' := diag_Wprime_tour_values hdeg h (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  -- `s1+1 = n-2a-1 ∈ [2a+2, 3a-1]`: B2 run forces `x_{s1+1} = 1`.
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have ht : n - 2 * a - 1 - 2 * a ∈ Finset.Ico 2 a := by
    rw [Finset.mem_Ico]; omega
  have hval := (hrun (n - 2 * a - 1 - 2 * a) ht).1
  rw [show 2 * a + (n - 2 * a - 1 - 2 * a) = n - 2 * a - 1 by omega, hx0] at hval
  omega

/-- Range B kill: `5a+1 ≤ n ≤ 5a+3` — the four
`(φ,ψ)` families and their `(T)` tail kills at `v = 5a, 5a+1, 5a+2`. -/
theorem diag_rangeB_kill {a n : ℕ} (ha : 3 ≤ a) (hn1 : 5 * a + 1 ≤ n) (hn2 : n ≤ 5 * a + 3)
    {E : Finset (Sym2 (Fin n))} (h : IsTour (piGraph a (a + 1) n) E) :
    False := by
  have hdeg := degEqTwo_of_tour h
  have hsub := tour_subset_edgeFinset h
  have hleft := diag_tour_left_end hdeg h (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have hW' := diag_Wprime_tour_values hdeg h (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  -- `(φ,ψ)` families at `2a, 2a+1` (sweeps there have past `1`).
  have hphi : (indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1) ∨
      (indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0) := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
    have hf := diag_forced_block hdeg hsub (by omega) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
      if_pos (by omega : a + 1 ≤ 2 * a),
      show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs
    have h1 := indA_le_one (E := E) a (2 * a)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a)
    by_cases hc : indA E a (2 * a) = 1
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have hpsi : (indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) ∨
      (indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 2 * a + 1),
      show 2 * a + 1 - (a + 1) = a by omega, hyB,
      (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs
    have h1 := indA_le_one (E := E) a (2 * a + 1)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a + 1)
    by_cases hc : indA E a (2 * a + 1) = 1
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  -- Tail pasts at `4a, 4a+1, 4a+2` from sweeps there; note `y_{4a-1}`: for
  -- `a ≥ 4` it is the `B₃` run value `0` at `t = a-1 ≥ 3` in every family
  -- except `(X,X)` (run from `t ≥ 3`) and `(Y,X)` (`t ≥ 3`), `(X,Y)` is `0`
  -- from `t = 2`; for `a = 3`, `4a-1 = 11 = 3a+2` is read off per family.
  have hpast : ∀ v : ℕ, v = 4 * a ∨ v = 4 * a + 1 ∨ v = 4 * a + 2 → v < n →
      indA E a (v - a) + indB E (a + 1) (v - (a + 1)) +
        indA E a v + indB E (a + 1) v = 2 := by
    intro v hv hvn
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := v) hvn
    rw [if_pos (by omega : a ≤ v), if_pos (by omega : a + 1 ≤ v)] at hs
    exact hs
  -- Sweeps at the three `B₄` head positions and the tail vertices.
  have hs4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) +
      indA E a (4 * a) + indB E (a + 1) (4 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
    have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
      have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
      rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
    rw [hy3am1] at hs
    omega
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  have hs4a2 : indA E a (3 * a + 2) + indB E (a + 1) (3 * a + 1) +
      indA E a (4 * a + 2) + indB E (a + 1) (4 * a + 2) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 2), show 4 * a + 2 - a = 3 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 2),
      show 4 * a + 2 - (a + 1) = 3 * a + 1 by omega] at hs
    exact hs
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  -- `y_{4a-1}` per family (for `a ≥ 4` the `B₃` run; `a = 3` read at `3a+2`).
  have hnCase : n = 5 * a + 1 ∨ n = 5 * a + 2 ∨ n = 5 * a + 3 := by omega
  have hle : ∀ i : ℕ, indA E a i ≤ 1 ∧ indB E (a + 1) i ≤ 1 :=
    fun i => ⟨indA_le_one a i, indB_le_one (a + 1) i⟩
  rcases hphi with hphi | hphi <;> rcases hpsi with hpsi | hpsi
  · -- (Y,Y)
    have hB3 := diag_B3_YY hdeg hsub ha (by omega) hzero hphi hpsi hrun
    obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
    have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
      by_cases ha4 : 4 ≤ a
      · have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
        rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
      · have ha3 : a = 3 := by omega
        subst ha3
        have h1 := (hrun3 2 (by rw [Finset.mem_Ico]; omega)).2
        simpa using h1
    rcases htheta with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩
    · -- θ = X: `n = 5a+1` dies by W' (`x_{3a} = 1`); `n = 5a+2`: tail at
      -- `5a+1` dies (`past(4a)=2 → y_{4a}=0`, `x_{4a+1} ≤ 1`); `n = 5a+3`:
      -- here θ=X gives `y_{3a+1}=0` but W' needs `y_{s1}=1` at `s1=3a+1`.
      rcases hnCase with rfl | rfl | rfl
      · have hidx : 5 * a + 1 - 2 * a - 1 = 3 * a := by omega
        rw [hidx] at hx0
        omega
      · have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
        rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
          if_pos (by omega : a + 1 ≤ 5 * a + 1),
          show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
        have hxout : indA E a (5 * a + 1) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 2)]
        have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 2)]
        have hx41 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        have hy4a : indB E (a + 1) (4 * a) ≤ 1 := (hle _).2
        have hx4a : indA E a (4 * a) ≤ 1 := (hle _).1
        omega
      · have hidx : 5 * a + 3 - 2 * a - 2 = 3 * a + 1 := by omega
        rw [hidx] at hy1
        omega
    · -- θ = Y: `n = 5a+1` dies by W' (`x_{3a}=1`); `n = 5a+2`: tail at `5a+1`
      -- dies as above; `n = 5a+3`: tail at `5a+1` (`x_{4a+1} + y_{4a}` with
      -- `past(4a)=2 → (0,0)` at `4a` and `past(4a+1)=1`).
      rcases hnCase with rfl | rfl | rfl
      · have hidx : 5 * a + 1 - 2 * a - 1 = 3 * a := by omega
        rw [hidx] at hx0
        omega
      · have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
        rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
          if_pos (by omega : a + 1 ≤ 5 * a + 1),
          show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
        have hxout : indA E a (5 * a + 1) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 2)]
        have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 2)]
        have hx41 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        have hy4a : indB E (a + 1) (4 * a) ≤ 1 := (hle _).2
        have hx4a : indA E a (4 * a) ≤ 1 := (hle _).1
        omega
      · have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
        rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
          if_pos (by omega : a + 1 ≤ 5 * a + 1),
          show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
        have hxout : indA E a (5 * a + 1) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 3)]
        have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 3)]
        omega
  · -- (Y,X)
    have hB3 := diag_B3_YX hdeg hsub ha (by omega) hzero hphi hpsi hrun
    obtain ⟨hx3a, hy3a, hx31, hy31, hrun3⟩ := hB3
    rcases hnCase with rfl | rfl | rfl
    · have hidx : 5 * a + 1 - 2 * a - 1 = 3 * a := by omega
      rw [hidx] at hx0
      omega
    · have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 5 * a + 1),
        show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
      have hxout : indA E a (5 * a + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 2)]
      have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 2)]
      omega
    · have hidx : 5 * a + 3 - 2 * a - 2 = 3 * a + 1 := by omega
      rw [hidx] at hy1
      omega
  · -- (X,Y)
    have hB3 := diag_B3_XY hdeg hsub ha (by omega) hzero hphi hpsi hrun
    obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
    have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
      by_cases ha4 : 4 ≤ a
      · have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
        rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
      · have ha3 : a = 3 := by omega
        subst ha3
        have h1 := (hrun3 2 (by rw [Finset.mem_Ico]; omega)).2
        simpa using h1
    rcases hnCase with rfl | rfl | rfl
    · -- n = 5a+1: tail at 5a dies in both θ cases (see long comment in `(X,X)` branch).
      have hidx : 5 * a + 1 - 2 * a - 1 = 3 * a := by omega
      rw [hidx] at hx0
      have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a), show 5 * a - a = 4 * a by omega,
        if_pos (by omega : a + 1 ≤ 5 * a),
        show 5 * a - (a + 1) = 4 * a - 1 by omega] at ht
      have hxout : indA E a (5 * a) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + a < 5 * a + 1)]
      have hyout : indB E (a + 1) (5 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + (a + 1) < 5 * a + 1)]
      have hy4a0 : indB E (a + 1) (4 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 4 * a + (a + 1) < 5 * a + 1)]
      omega
    · -- n = 5a+2: x_{3a+1} = 1 kills by W'.
      have hidx : 5 * a + 2 - 2 * a - 1 = 3 * a + 1 := by omega
      rw [hidx] at hx0
      omega
    · -- n = 5a+3: tail at 5a+1 kills in both θ cases.
      have hidx : 5 * a + 3 - 2 * a - 2 = 3 * a + 1 := by omega
      rw [hidx] at hy1
      have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 5 * a + 1),
        show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
      have hxout : indA E a (5 * a + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 3)]
      have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 3)]
      have hx4a1 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
      omega
  · -- (X,X)
    have hB3 := diag_B3_XX hdeg hsub ha (by omega) hzero hphi hpsi hrun
    obtain ⟨hbin, hrun3⟩ := hB3
    have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
    have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
    have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
    simp only [Nat.add_zero] at hsum0
    rcases hnCase with rfl | rfl | rfl
    · -- n = 5a+1: survivor θ₀=Y; tail at 5a dies. Subcases on θ₂ at a = 3
      -- (for `a ≥ 4`, `y_{4a-1} = 0` from the B₃ run at `t = a-1`; for
      -- `a = 3`, `y_{11}` is θ₂'s y: if θ₂ = X the same tail kills; if
      -- θ₂ = Y the tail at `5a = 15` dies via `x_{12} ≤ 1, y_{11} = 1` with
      -- sweep at `4a = 12` forcing `x_{12} + y_{12} = 1`, so `x_{12} ≤ 1` —
      -- in fact there `past(12) = x_9 + y_8 = 0 + 1 = 1` gives
      -- `x_{12} + y_{12} = 1` and `y_{12} = 0` (a-only at `12`), hence
      -- `x_{12} = 1`, and tail at 15 needs `x_{12} + y_{11} = 2` i.e. `1+1=2`
      -- — consistent! The real kill at `a=3, θ₂=Y` is the tail at `5a+1`:
      -- vertex `16 = n` is out of range, so instead use sweep at `5a = 15`
      -- with `x_{15} = y_{15} = 0` (both out): `x_{12} + y_{11} = 2` holds
      -- with `x_{12} = 1, y_{11} = 1`. Hmm — then the survivor dies by the
      -- tail at `5a+1`? `5a+1 = 16 = n` impossible. Instead: sweep at
      -- `4a+1 = 13` (in range): past `x_{10} + y_9`; `x_{10} = 0` (θ₁=Y),
      -- `y_9 = 1` (θ₀=Y) forces `(x_{13}, y_{13})` sum `1`; `y_{13} = 0`
      -- out-of-range (`13+4=17 ≥ 16`) so `x_{13} = 1`; then (T) at `14`:
      -- past `x_{11} + y_{10}` with `x_{11} = 0` (θ₂=Y), `y_{10} ≤ 1` gives
      -- `≤ 1 ≠ 2`. So the kill is the sweep at `14`, past `x_{11} + y_{10}`.
      -- All of this is linear once the right sweeps are present; the omega
      -- below uses sweeps at `4a`, `4a+1` (already in context as hs4a,
      -- hs4a1), the tail sweep at `5a`, and the `a=3` sweep at `14`
      -- obtained by specializing `ht` below when `a = 3`.
      have hidx : 5 * a + 1 - 2 * a - 1 = 3 * a := by omega
      rw [hidx] at hx0
      have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a), show 5 * a - a = 4 * a by omega,
        if_pos (by omega : a + 1 ≤ 5 * a),
        show 5 * a - (a + 1) = 4 * a - 1 by omega] at ht
      have hxout : indA E a (5 * a) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + a < 5 * a + 1)]
      have hyout : indB E (a + 1) (5 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + (a + 1) < 5 * a + 1)]
      have hy4a0 : indB E (a + 1) (4 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 4 * a + (a + 1) < 5 * a + 1)]
      by_cases ha4 : 4 ≤ a
      · have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        omega
      · have ha3 : a = 3 := by omega
        subst ha3
        -- Numeral-normalized copies (indices `3*3` etc. are defeq, not syntactically equal).
        have hsum2' : indA E 3 11 + indB E (3 + 1) 11 = 1 := hsum2
        have hs4a' : indA E 3 9 + indB E (3 + 1) 8 + indA E 3 12 + indB E (3 + 1) 12 = 2 := hs4a
        have ht' : indA E 3 12 + indB E (3 + 1) 11 + indA E 3 15 + indB E (3 + 1) 15 = 2 := ht
        have hx14 : indA E 3 14 = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 14 + 3 < 16)]
        have hy14 : indB E (3 + 1) 14 = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 14 + (3 + 1) < 16)]
        have ht14 := sweep_at_pos (by decide : (1 : ℕ) ≤ 3) hdeg hsub (i := 14) (by omega)
        rw [if_pos (by omega : 3 ≤ 14), show 14 - 3 = 11 by omega,
          if_pos (by omega : 4 ≤ 14), show 14 - (3 + 1) = 10 by omega] at ht14
        have hb10 : indB E (3 + 1) 10 ≤ 1 := (hle 10).2
        have hb11 : indA E 3 11 ≤ 1 := (hle 11).1
        have hb11y : indB E (3 + 1) 11 ≤ 1 := (hle 11).2
        have hb12x : indA E 3 12 ≤ 1 := (hle 12).1
        have hb12y : indB E (3 + 1) 12 ≤ 1 := (hle 12).2
        have hb10y : indB E (3 + 1) 10 ≤ 1 := (hle 10).2
        have hb8 : indB E (3 + 1) 8 = 1 := hy3am1
        have hx9 : indA E 3 9 = 0 := hx0
        have hx15 : indA E 3 15 = 0 := hxout
        have hy15 : indB E (3 + 1) 15 = 0 := hyout
        omega
    · -- n = 5a+2: survivor θ₀=θ₁=Y; tails at 5a+1 and 5a die.
      by_cases hc : indA E a (3 * a) = 1
      · have hidx : 5 * a + 2 - 2 * a - 2 = 3 * a := by omega
        rw [hidx] at hy1
        omega
      · have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
        rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
          if_pos (by omega : a + 1 ≤ 5 * a + 1),
          show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
        have hxout : indA E a (5 * a + 1) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 2)]
        have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 2)]
        have ht5 := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a) (by omega)
        rw [if_pos (by omega : a ≤ 5 * a), show 5 * a - a = 4 * a by omega,
          if_pos (by omega : a + 1 ≤ 5 * a),
          show 5 * a - (a + 1) = 4 * a - 1 by omega] at ht5
        have hxout5 : indA E a (5 * a) = 0 := by
          unfold indA
          rw [dif_neg (by omega : ¬ 5 * a + a < 5 * a + 2)]
        have hyout5 : indB E (a + 1) (5 * a) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 5 * a + (a + 1) < 5 * a + 2)]
        have hb4a1x : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        have hb4ay : indB E (a + 1) (4 * a) ≤ 1 := (hle _).2
        have hy41 : indB E (a + 1) (4 * a + 1) = 0 := by
          unfold indB
          rw [dif_neg (by omega : ¬ 4 * a + 1 + (a + 1) < 5 * a + 2)]
        have hb3a : indA E a (3 * a) ≤ 1 := (hle _).1
        have hb4am1 : indB E (a + 1) (4 * a - 1) ≤ 1 := (hle _).2
        have hb4a1y : indB E (a + 1) (4 * a + 1) ≤ 1 := (hle _).2
        have hidx : 5 * a + 2 - 2 * a - 1 = 3 * a + 1 := by omega
        rw [hidx] at hx0
        omega
    · -- n = 5a+3
      have ht := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a + 1), show 5 * a + 1 - a = 4 * a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 5 * a + 1),
        show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht
      have hxout : indA E a (5 * a + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + 1 + a < 5 * a + 3)]
      have hyout : indB E (a + 1) (5 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + 1 + (a + 1) < 5 * a + 3)]
      have ht2 := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 5 * a + 2) (by omega)
      rw [if_pos (by omega : a ≤ 5 * a + 2), show 5 * a + 2 - a = 4 * a + 2 by omega,
        if_pos (by omega : a + 1 ≤ 5 * a + 2),
        show 5 * a + 2 - (a + 1) = 4 * a + 1 by omega] at ht2
      have hxout2 : indA E a (5 * a + 2) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 5 * a + 2 + a < 5 * a + 3)]
      have hyout2 : indB E (a + 1) (5 * a + 2) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 5 * a + 2 + (a + 1) < 5 * a + 3)]
      omega

/-- Range C kill, `a ≥ 4`: `5a+4 ≤ n ≤ 6a+2` —
the `(T)` at `n-a+1` uniform kill plus the `n = 6a, 6a+1, 6a+2` case displays. -/
theorem diag_rangeC_kill_ge4 {a n : ℕ} (ha : 4 ≤ a) (hn1 : 5 * a + 4 ≤ n) (hn2 : n ≤ 6 * a + 2)
    {E : Finset (Sym2 (Fin n))} (h : IsTour (piGraph a (a + 1) n) E) :
    False := by
  have hdeg := degEqTwo_of_tour h
  have hsub := tour_subset_edgeFinset h
  have hleft := diag_tour_left_end hdeg h (by omega)
  obtain ⟨hxB, hyB, hzero⟩ := hleft
  have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
  have hW' := diag_Wprime_tour_values hdeg h (by omega) (by omega)
  obtain ⟨hy1, hx0, hy2, hx3⟩ := hW'
  have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
    have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
    rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
  have hphi : (indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1) ∨
      (indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0) := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
    have hf := diag_forced_block hdeg hsub (by omega) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
      if_pos (by omega : a + 1 ≤ 2 * a),
      show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs
    have h1 := indA_le_one (E := E) a (2 * a)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a)
    by_cases hc : indA E a (2 * a) = 1
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have hpsi : (indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) ∨
      (indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 2 * a + 1),
      show 2 * a + 1 - (a + 1) = a by omega, hyB,
      (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs
    have h1 := indA_le_one (E := E) a (2 * a + 1)
    have h2 := indB_le_one (E := E) (a + 1) (2 * a + 1)
    by_cases hc : indA E a (2 * a + 1) = 1
    · exact Or.inr ⟨hc, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have hle : ∀ i : ℕ, indA E a i ≤ 1 ∧ indB E (a + 1) i ≤ 1 :=
    fun i => ⟨indA_le_one a i, indB_le_one (a + 1) i⟩
  -- Sweeps at the `B₄` head positions.
  have hs4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) +
      indA E a (4 * a) + indB E (a + 1) (4 * a) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
      if_pos (by omega : a + 1 ≤ 4 * a),
      show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
    exact hs
  have hs4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) +
      indA E a (4 * a + 1) + indB E (a + 1) (4 * a + 1) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 1),
      show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
    exact hs
  have hs4a2 : indA E a (3 * a + 2) + indB E (a + 1) (3 * a + 1) +
      indA E a (4 * a + 2) + indB E (a + 1) (4 * a + 2) = 2 := by
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 2) (by omega)
    rw [if_pos (by omega : a ≤ 4 * a + 2), show 4 * a + 2 - a = 3 * a + 2 by omega,
      if_pos (by omega : a + 1 ≤ 4 * a + 2),
      show 4 * a + 2 - (a + 1) = 3 * a + 1 by omega] at hs
    exact hs
  -- Tail sweep at an arbitrary `T` vertex `v ∈ [n-a, n)`: both out-edges vanish.
  have htail : ∀ v : ℕ, n - a ≤ v → v < n →
      indA E a (v - a) + indB E (a + 1) (v - (a + 1)) = 2 := by
    intro v hv1 hv2
    have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := v) hv2
    rw [if_pos (by omega : a ≤ v), if_pos (by omega : a + 1 ≤ v)] at hs
    have hxout : indA E a v = 0 := by
      unfold indA
      rw [dif_neg (by omega : ¬ v + a < n)]
    have hyout : indB E (a + 1) v = 0 := by
      unfold indB
      rw [dif_neg (by omega : ¬ v + (a + 1) < n)]
    omega
  by_cases hsmall : n ≤ 6 * a - 1
  · -- Uniform kill: `n-3a ∈ [2a+4, 3a-1]` is in the B₂ run, so past `(n-2a) ≥ 1`
    -- forces `x_{n-2a} = 0` or `y_{n-2a} = 0`, against W'/T.
    have ht := htail (n - a + 1) (by omega) (by omega)
    rw [show n - a + 1 - a = n - 2 * a + 1 by omega,
      show n - a + 1 - (a + 1) = n - 2 * a by omega] at ht
    have hp := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := n - 2 * a) (by omega)
    rw [if_pos (by omega : a ≤ n - 2 * a), show n - 2 * a - a = n - 3 * a by omega,
      if_pos (by omega : a + 1 ≤ n - 2 * a),
      show n - 2 * a - (a + 1) = n - 3 * a - 1 by omega] at hp
    have h1 := (hrun (n - 3 * a - 2 * a)
      (by rw [Finset.mem_Ico]; omega)).1
    rw [show 2 * a + (n - 3 * a - 2 * a) = n - 3 * a by omega] at h1
    have hx1 : indA E a (n - 2 * a) = 1 := hx3
    have hb1 : indA E a (n - 2 * a + 1) ≤ 1 := (hle _).1
    have hb2 : indB E (a + 1) (n - 2 * a) ≤ 1 := (hle _).2
    have hb3 : indB E (a + 1) (n - 3 * a - 1) ≤ 1 := (hle _).2
    have hb4 : indA E a (n - 2 * a) ≤ 1 := (hle _).1
    omega
  · -- `n ∈ {6a, 6a+1, 6a+2}` case displays.
    have hnCase : n = 6 * a ∨ n = 6 * a + 1 ∨ n = 6 * a + 2 := by omega
    rcases hnCase with rfl | rfl | rfl
    · -- n = 6a: (T) at `5a+1`, `5a+2`, `5a+3` kill the survivors.
      have ht1 := htail (5 * a + 1) (by omega) (by omega)
      rw [show 5 * a + 1 - a = 4 * a + 1 by omega,
        show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht1
      have ht := htail (5 * a + 2) (by omega) (by omega)
      rw [show 5 * a + 2 - a = 4 * a + 2 by omega,
        show 5 * a + 2 - (a + 1) = 4 * a + 1 by omega] at ht
      have ht3 := htail (5 * a + 3) (by omega) (by omega)
      rw [show 5 * a + 3 - a = 4 * a + 3 by omega,
        show 5 * a + 3 - (a + 1) = 4 * a + 2 by omega] at ht3
      have hb41x : indA E a (4 * a + 1) ≤ 1 := (hle _).1
      have hb42x : indA E a (4 * a + 2) ≤ 1 := (hle _).1
      have hb42y : indB E (a + 1) (4 * a + 2) ≤ 1 := (hle _).2
      have hb43x : indA E a (4 * a + 3) ≤ 1 := (hle _).1
      rcases hphi with hphi | hphi <;> rcases hpsi with hpsi | hpsi
      · have hB3 := diag_B3_YY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
        have hy4a : indB E (a + 1) (4 * a) = 0 := by
          have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
            have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
            rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
          omega
        omega
      · have hB3 := diag_B3_YX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, hx31, hy31, hrun3⟩ := hB3
        have hy4a : indB E (a + 1) (4 * a) = 0 := by
          have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
            by_cases ha5 : 5 ≤ a
            · have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
              rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
            · have ha4 : a = 4 := by omega
              subst ha4
              have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
              simpa using h1
          omega
        omega
      · have hB3 := diag_B3_XY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb41y : indB E (a + 1) (4 * a + 1) ≤ 1 := (hle _).2
        rcases hth with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩ <;> omega
      · have hB3 := diag_B3_XX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hbin, hrun3⟩ := hB3
        have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
        have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
        have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
        simp only [Nat.add_zero] at hsum0
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb3a : indA E a (3 * a) ≤ 1 := (hle _).1
        have hb3a2 : indA E a (3 * a + 2) ≤ 1 := (hle _).1
        have hb3a2y : indB E (a + 1) (3 * a + 2) ≤ 1 := (hle _).2
        have hb41y : indB E (a + 1) (4 * a + 1) ≤ 1 := (hle _).2
        have hx3a3 : indA E a (3 * a + 3) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        omega
    · -- n = 6a+1: (T) at `5a+2`, `5a+3` (past at `4a+2, 4a+3`) and `5a+1`.
      have ht := htail (5 * a + 2) (by omega) (by omega)
      rw [show 5 * a + 2 - a = 4 * a + 2 by omega,
        show 5 * a + 2 - (a + 1) = 4 * a + 1 by omega] at ht
      have ht3 := htail (5 * a + 3) (by omega) (by omega)
      rw [show 5 * a + 3 - a = 4 * a + 3 by omega,
        show 5 * a + 3 - (a + 1) = 4 * a + 2 by omega] at ht3
      have ht1 := htail (5 * a + 1) (by omega) (by omega)
      rw [show 5 * a + 1 - a = 4 * a + 1 by omega,
        show 5 * a + 1 - (a + 1) = 4 * a by omega] at ht1
      rcases hphi with hphi | hphi <;> rcases hpsi with hpsi | hpsi
      · have hB3 := diag_B3_YY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb4a1 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        have hb4a : indB E (a + 1) (4 * a) ≤ 1 := (hle _).2
        rcases htheta with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩ <;> omega
      · have hB3 := diag_B3_YX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, hx31, hy31, hrun3⟩ := hB3
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          by_cases ha5 : 5 ≤ a
          · have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
            rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
          · have ha4 : a = 4 := by omega
            subst ha4
            have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
            simpa using h1
        have hb4a1 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        omega
      · have hB3 := diag_B3_XY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb4a1 : indA E a (4 * a + 1) ≤ 1 := (hle _).1
        omega
      · have hB3 := diag_B3_XX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hbin, hrun3⟩ := hB3
        have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
        have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
        have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
        simp only [Nat.add_zero] at hsum0
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb3a : indA E a (3 * a) ≤ 1 := (hle _).1
        have hb3a2 : indA E a (3 * a + 2) ≤ 1 := (hle _).1
        have hb3a2y : indB E (a + 1) (3 * a + 2) = 0 := by
          have h1 := (hrun3 2 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        omega
    · -- n = 6a+2: (T) at `5a+3`; the `(X,X,θ₀=θ₁=Y,θ₂=Y)` subcase dies at
      -- `5a+4`; the `a=4` instance dies earlier.
      have ht := htail (5 * a + 3) (by omega) (by omega)
      rw [show 5 * a + 3 - a = 4 * a + 3 by omega,
        show 5 * a + 3 - (a + 1) = 4 * a + 2 by omega] at ht
      rcases hphi with hphi | hphi <;> rcases hpsi with hpsi | hpsi
      · have hB3 := diag_B3_YY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
        have hy4a : indB E (a + 1) (4 * a) = 0 := by omega
        have hidx : 6 * a + 2 - 2 * a - 2 = 4 * a := by omega
        rw [hidx] at hy1
        omega
      · have hB3 := diag_B3_YX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hx3a, hy3a, hx31, hy31, hrun3⟩ := hB3
        have hy4a : indB E (a + 1) (4 * a) = 0 := by omega
        have hidx : 6 * a + 2 - 2 * a - 2 = 4 * a := by omega
        rw [hidx] at hy1
        omega
      · have hB3 := diag_B3_XY hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hth, hx31, hy31, hrun3⟩ := hB3
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hb4a2y : indB E (a + 1) (4 * a + 2) ≤ 1 := (hle _).2
        have hb4a3x : indA E a (4 * a + 3) ≤ 1 := (hle _).1
        have hidx : 6 * a + 2 - 2 * a - 1 = 4 * a + 1 := by omega
        rw [hidx] at hx0
        have hidx3 : 6 * a + 2 - 2 * a = 4 * a + 2 := by omega
        rw [hidx3] at hx3
        have hx3a2 : indA E a (3 * a + 2) = 0 := by
          have h1 := (hrun3 2 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        have hy3a2 : indB E (a + 1) (3 * a + 2) = 0 := by
          have h1 := (hrun3 2 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        rcases hth with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩ <;> omega
      · have hB3 := diag_B3_XX hdeg hsub (by omega) (by omega) hzero hphi hpsi hrun
        obtain ⟨hbin, hrun3⟩ := hB3
        have hsum0 := hbin 0 (by rw [Finset.mem_range]; omega)
        have hsum1 := hbin 1 (by rw [Finset.mem_range]; omega)
        have hsum2 := hbin 2 (by rw [Finset.mem_range]; omega)
        simp only [Nat.add_zero] at hsum0
        have hs4a3 : indA E a (3 * a + 3) + indB E (a + 1) (3 * a + 2) +
            indA E a (4 * a + 3) + indB E (a + 1) (4 * a + 3) = 2 := by
          have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 3) (by omega)
          rw [if_pos (by omega : a ≤ 4 * a + 3), show 4 * a + 3 - a = 3 * a + 3 by omega,
            if_pos (by omega : a + 1 ≤ 4 * a + 3),
            show 4 * a + 3 - (a + 1) = 3 * a + 2 by omega] at hs
          exact hs
        have ht54 := htail (5 * a + 4) (by omega) (by omega)
        rw [show 5 * a + 4 - a = 4 * a + 4 by omega,
          show 5 * a + 4 - (a + 1) = 4 * a + 3 by omega] at ht54
        have hy4am1 : indB E (a + 1) (4 * a - 1) = 0 := by
          have h1 := (hrun3 (a - 1) (by rw [Finset.mem_Ico]; omega)).2
          rwa [show 3 * a + (a - 1) = 4 * a - 1 by omega] at h1
        have hidx : 6 * a + 2 - 2 * a - 1 = 4 * a + 1 := by omega
        rw [hidx] at hx0
        have hidx3 : 6 * a + 2 - 2 * a = 4 * a + 2 := by omega
        rw [hidx3] at hx3
        have hb3a : indA E a (3 * a) ≤ 1 := (hle _).1
        have hb3a2 : indA E a (3 * a + 2) ≤ 1 := (hle _).1
        have hb3a2y : indB E (a + 1) (3 * a + 2) ≤ 1 := (hle _).2
        have hb4a3x : indA E a (4 * a + 3) ≤ 1 := (hle _).1
        have hb4a4x : indA E a (4 * a + 4) ≤ 1 := (hle _).1
        have hb4a2x : indA E a (4 * a + 2) ≤ 1 := (hle _).1
        have hb4a2y : indB E (a + 1) (4 * a + 2) ≤ 1 := (hle _).2
        have hx3a3 : indA E a (3 * a + 3) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).1
          simpa using h1
        have hy3a3 : indB E (a + 1) (3 * a + 3) = 0 := by
          have h1 := (hrun3 3 (by rw [Finset.mem_Ico]; omega)).2
          simpa using h1
        omega

/-- Range C at `a = 3`: `n = 19, 20` — no
guards-sweep row exists at all (the kernel-checked `sweepFactors` emission
is empty), so completeness alone kills every tour. -/
theorem diag_rangeC_a3 {n : ℕ} (hn : n = 19 ∨ n = 20) :
    ∀ E : Finset (Sym2 (Fin n)), IsTour (piGraph 3 4 n) E → False := by
  intro E h
  have hdeg := degEqTwo_of_tour h
  have hsub := tour_subset_edgeFinset h
  have hmem := mem_sweepFactors_of_factor (a := 3) (n := n) hdeg (by simpa using hsub) (by decide)
  rcases hn with rfl | rfl
  · have hempty : sweepFactors 3 19 = [] := by decide
    rw [hempty] at hmem
    simp at hmem
  · have hempty : sweepFactors 3 20 = [] := by decide
    rw [hempty] at hmem
    simp at hmem

theorem diag_none_between_2s_3s {a n : ℕ} (ha : 3 ≤ a) (hn1 : 4 * a + 2 < n)
    (hn2 : n < 6 * a + 3) {E : Finset (Sym2 (Fin n))}
    (h : IsTour (piGraph a (a + 1) n) E) : False := by
  by_cases hA : n ≤ 5 * a
  · exact diag_rangeA_kill ha (by omega) hA h
  · by_cases hB : n ≤ 5 * a + 3
    · exact diag_rangeB_kill ha (by omega) hB h
    · by_cases ha4 : 4 ≤ a
      · exact diag_rangeC_kill_ge4 ha4 (by omega) (by omega) h
      · -- `a = 3`: `n ∈ [5*3+4, 6*3+2] = [19, 20]`
        have ha3 : a = 3 := by omega
        subst ha3
        exact diag_rangeC_a3 (n := n) (by omega) E h


/-- The `a = 4` truncation: at `5a-1 = 19 = 4a+3` the
`X` choice gives `y₁₉ = 0` directly, killing `(T)` at `6a = 24` earlier than the
general run argument. Isolated small-`a` boundary lemma. -/
theorem diag_a4_truncation :
    ∀ E : Finset (Sym2 (Fin 26)), (∀ v : Fin 26, degIn E v = 2) →
      E ⊆ (piGraph 4 5 26).edgeFinset →
      indA E 4 15 + indB E 5 14 = 1 → indA E 4 19 = 1 → indB E 5 19 = 0 := by
  intro E hdeg hsub hpast hx19
  have hs := sweep_B3 (a := 4) (n := 26) (E := E) (by omega) hdeg hsub (t := 7) (by omega)
  have hy19le := indB_le_one (E := E) 5 19
  rw [show (2 * 4 + 7 : ℕ) = 15 by omega, show (2 * 4 + 7 - 1 : ℕ) = 14 by omega,
    show (3 * 4 + 7 : ℕ) = 19 by omega, show (4 + 1 : ℕ) = 5 by omega] at hs
  rw [hpast, hx19] at hs
  omega

/-- At `n = 2s`: exactly one tour at `n = 4a+2`, `a ≥ 3` (Lemma 2 gives
existence; the `(B,B)` closing-row computation gives uniqueness). -/
theorem diag_unique_at_2s {a : ℕ} (ha : 3 ≤ a)
    {E₁ E₂ : Finset (Sym2 (Fin (4 * a + 2)))}
    (h₁ : IsTour (piGraph a (a + 1) (4 * a + 2)) E₁)
    (h₂ : IsTour (piGraph a (a + 1) (4 * a + 2)) E₂) :
    E₁ = E₂ := by
  -- Both tours have the same indicator row: the forced `(1,1)` block, the
  -- case-(B) seed at `a`, the zero block, and then the `(Y,Y)` choice at
  -- `2a, 2a+1` forced by the tail sweeps at `4a, 4a+1`;
  -- the `B₃` row is then `(1,1), (1,0), (0,0), …` in both.
  have key : ∀ E : Finset (Sym2 (Fin (4 * a + 2))),
      IsTour (piGraph a (a + 1) (4 * a + 2)) E →
      (∀ i ∈ Finset.Ico 2 a, indA E a (2 * a + i) = 1 ∧ indB E (a + 1) (2 * a + i) = 1) ∧
      indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1 ∧ indA E a (2 * a + 1) = 0 ∧
      indB E (a + 1) (2 * a + 1) = 1 ∧
      indA E a (3 * a) = 1 ∧ indB E (a + 1) (3 * a) = 1 ∧
      indA E a (3 * a + 1) = 1 ∧ indB E (a + 1) (3 * a + 1) = 0 ∧
      (∀ t ∈ Finset.Ico 2 a, indA E a (3 * a + t) = 0 ∧ indB E (a + 1) (3 * a + t) = 0) := by
    intro E hE
    have hdeg := degEqTwo_of_tour hE
    have hsub := tour_subset_edgeFinset hE
    have hleft := diag_tour_left_end hdeg hE (by omega)
    obtain ⟨hxB, hyB, hzero⟩ := hleft
    have hrun := diag_B2_run hdeg hsub (by omega) (by omega) ⟨hxB, hyB⟩ hzero
    -- The four `(φ,ψ)` families at `2a, 2a+1`; each is `X` or `Y` by the sweep
    -- at `2a` (past `x_a + y_{a-1} = 1`) resp. `2a+1` (`x_{a+1} + y_a = 1`).
    have hphi : (indA E a (2 * a) = 0 ∧ indB E (a + 1) (2 * a) = 1) ∨
        (indA E a (2 * a) = 1 ∧ indB E (a + 1) (2 * a) = 0) := by
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a) (by omega)
      have hf := diag_forced_block hdeg hsub (by omega) (by omega)
      rw [if_pos (by omega : a ≤ 2 * a), show 2 * a - a = a by omega,
        if_pos (by omega : a + 1 ≤ 2 * a),
        show 2 * a - (a + 1) = a - 1 by omega, hxB, (hf (a - 1) (by omega)).2] at hs
      have h1 := indA_le_one (E := E) a (2 * a)
      have h2 := indB_le_one (E := E) (a + 1) (2 * a)
      by_cases h : indA E a (2 * a) = 1
      · exact Or.inr ⟨h, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    have hpsi : (indA E a (2 * a + 1) = 0 ∧ indB E (a + 1) (2 * a + 1) = 1) ∨
        (indA E a (2 * a + 1) = 1 ∧ indB E (a + 1) (2 * a + 1) = 0) := by
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 2 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 2 * a + 1), show 2 * a + 1 - a = a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 2 * a + 1),
        show 2 * a + 1 - (a + 1) = a by omega, hyB,
        (hzero (a + 1) (by rw [Finset.mem_Ico]; omega)).1] at hs
      have h1 := indA_le_one (E := E) a (2 * a + 1)
      have h2 := indB_le_one (E := E) (a + 1) (2 * a + 1)
      by_cases h : indA E a (2 * a + 1) = 1
      · exact Or.inr ⟨h, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    -- Tail sweeps at `4a` and `4a+1`: no out-edges (`4a + a ≥ 4a + 2` for
    -- `a ≥ 2`; `4a+1` is a-only, its `b`-edge lands at `n`).
    have ht4a : indA E a (3 * a) + indB E (a + 1) (3 * a - 1) = 2 := by
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a) (by omega)
      rw [if_pos (by omega : a ≤ 4 * a), show 4 * a - a = 3 * a by omega,
        if_pos (by omega : a + 1 ≤ 4 * a),
        show 4 * a - (a + 1) = 3 * a - 1 by omega] at hs
      have hx0 : indA E a (4 * a) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 4 * a + a < 4 * a + 2)]
      have hy0 : indB E (a + 1) (4 * a) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 4 * a + (a + 1) < 4 * a + 2)]
      omega
    have ht4a1 : indA E a (3 * a + 1) + indB E (a + 1) (3 * a) = 2 := by
      have hs := sweep_at_pos (by omega : 1 ≤ a) hdeg hsub (i := 4 * a + 1) (by omega)
      rw [if_pos (by omega : a ≤ 4 * a + 1), show 4 * a + 1 - a = 3 * a + 1 by omega,
        if_pos (by omega : a + 1 ≤ 4 * a + 1),
        show 4 * a + 1 - (a + 1) = 3 * a by omega] at hs
      have hy0 : indB E (a + 1) (4 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 4 * a + 1 + (a + 1) < 4 * a + 2)]
      have hx0 : indA E a (4 * a + 1) = 0 := by
        unfold indA
        rw [dif_neg (by omega : ¬ 4 * a + 1 + a < 4 * a + 2)]
      omega
    have hy3am1 : indB E (a + 1) (3 * a - 1) = 1 := by
      have h1 := (hrun (a - 1) (by rw [Finset.mem_Ico]; omega)).2
      rwa [show 2 * a + (a - 1) = 3 * a - 1 by omega] at h1
    rcases hphi with hphi | hphi <;> rcases hpsi with hpsi | hpsi
    · -- (Y,Y): the surviving closing row.
      have hB3 := diag_B3_YY hdeg hsub ha (by omega) hzero hphi hpsi hrun
      obtain ⟨hx3a, hy3a, htheta, hrun3⟩ := hB3
      rcases htheta with ⟨hth1, hth2⟩ | ⟨hth1, hth2⟩
      · refine ⟨hrun, hphi.1, hphi.2, hpsi.1, hpsi.2, hx3a, hy3a, hth1, hth2, hrun3⟩
      · omega
    · -- (Y,X): tail at `4a+1` needs `x_{3a+1} + y_{3a} = 0 + 1 = 1 ≠ 2`.
      have hB3 := diag_B3_YX hdeg hsub ha (by omega) hzero hphi hpsi hrun
      omega
    · -- (X,Y): `3a+1` is `(1,1)` but `b`-edge absent at `n = 4a+2`.
      have hB3 := diag_B3_XY hdeg hsub ha (by omega) hzero hphi hpsi hrun
      have hy31 : indB E (a + 1) (3 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 3 * a + 1 + (a + 1) < 4 * a + 2)]
      omega
    · -- (X,X): tail at `4a+1` is `1 ≠ 2`.
      have hB3 := diag_B3_XX hdeg hsub ha (by omega) hzero hphi hpsi hrun
      have hsum := hB3.1 1 (by rw [Finset.mem_range]; omega)
      have hsum0 := hB3.1 0 (by rw [Finset.mem_range]; omega)
      have hle1 := indA_le_one (E := E) a (3 * a)
      have hle2 := indB_le_one (E := E) (a + 1) (3 * a)
      have hle3 := indA_le_one (E := E) a (3 * a + 1)
      have hle4 := indB_le_one (E := E) (a + 1) (3 * a + 1)
      have hy31 : indB E (a + 1) (3 * a + 1) = 0 := by
        unfold indB
        rw [dif_neg (by omega : ¬ 3 * a + 1 + (a + 1) < 4 * a + 2)]
      simp only [Nat.add_zero] at hsum0
      omega
  have hk₁ := key E₁ h₁
  have hk₂ := key E₂ h₂
  have hsub₁ : E₁ ⊆ (piGraph a (a + 1) (4 * a + 2)).edgeFinset := tour_subset_edgeFinset h₁
  have hsub₂ : E₂ ⊆ (piGraph a (a + 1) (4 * a + 2)).edgeFinset := tour_subset_edgeFinset h₂
  have hdeg₁ := degEqTwo_of_tour h₁
  have hdeg₂ := degEqTwo_of_tour h₂
  obtain ⟨hrun₁, hφx₁, hφy₁, hψx₁, hψy₁, hx3a₁, hy3a₁, hx31₁, hy31₁, hrun3₁⟩ := hk₁
  obtain ⟨hrun₂, hφx₂, hφy₂, hψx₂, hψy₂, hx3a₂, hy3a₂, hx31₂, hy31₂, hrun3₂⟩ := hk₂
  apply edgeFinset_eq_of_ind hsub₁ hsub₂
  · intro i
    by_cases hi1 : i < a
    · have hf₁ := (diag_forced_block hdeg₁ hsub₁ (by omega) (by omega) i hi1).1
      have hf₂ := (diag_forced_block hdeg₂ hsub₂ (by omega) (by omega) i hi1).1
      omega
    · by_cases hia : i = a
      · subst hia
        have h1 := (diag_tour_left_end hdeg₁ h₁ (by omega)).1
        have h2 := (diag_tour_left_end hdeg₂ h₂ (by omega)).1
        omega
      · by_cases hi2 : i < 2 * a
        · have hmem : i ∈ Finset.Ico (a + 1) (2 * a) := by
            rw [Finset.mem_Ico]; omega
          have hz₁ := ((diag_tour_left_end hdeg₁ h₁ (by omega)).2.2 i hmem).1
          have hz₂ := ((diag_tour_left_end hdeg₂ h₂ (by omega)).2.2 i hmem).1
          omega
        · by_cases hi3 : i < 3 * a
          · obtain ⟨t, ht, -⟩ : ∃ t, i = 2 * a + t ∧ t < a := ⟨i - 2 * a, by omega, by omega⟩
            subst ht
            by_cases ht0 : t < 2
            · have ht01 : t = 0 ∨ t = 1 := by omega
              have e₁ : indA E₁ a (2 * a + t) = 0 := by
                rcases ht01 with rfl | rfl
                · exact hφx₁
                · exact hψx₁
              have e₂ : indA E₂ a (2 * a + t) = 0 := by
                rcases ht01 with rfl | rfl
                · exact hφx₂
                · exact hψx₂
              omega
            · have hmem : t ∈ Finset.Ico 2 a := by rw [Finset.mem_Ico]; omega
              have e₁ := (hrun₁ t hmem).1
              have e₂ := (hrun₂ t hmem).1
              omega
          · by_cases hi4 : i < 4 * a
            · obtain ⟨t, ht, -⟩ : ∃ t, i = 3 * a + t ∧ t < a := ⟨i - 3 * a, by omega, by omega⟩
              subst ht
              by_cases ht0 : t < 2
              · have ht01 : t = 0 ∨ t = 1 := by omega
                rcases ht01 with rfl | rfl
                · simp only [Nat.add_zero]; omega
                · omega
              · have hmem : t ∈ Finset.Ico 2 a := by rw [Finset.mem_Ico]; omega
                have e₁ := (hrun3₁ t hmem).1
                have e₂ := (hrun3₂ t hmem).1
                omega
            · have e₁ : indA E₁ a i = 0 := by
                unfold indA
                rw [dif_neg (by omega : ¬ i + a < 4 * a + 2)]
              have e₂ : indA E₂ a i = 0 := by
                unfold indA
                rw [dif_neg (by omega : ¬ i + a < 4 * a + 2)]
              omega
  · intro i
    by_cases hi1 : i < a
    · have hf₁ := (diag_forced_block hdeg₁ hsub₁ (by omega) (by omega) i hi1).2
      have hf₂ := (diag_forced_block hdeg₂ hsub₂ (by omega) (by omega) i hi1).2
      omega
    · by_cases hia : i = a
      · subst hia
        have h1 := (diag_tour_left_end hdeg₁ h₁ (by omega)).2.1
        have h2 := (diag_tour_left_end hdeg₂ h₂ (by omega)).2.1
        omega
      · by_cases hi2 : i < 2 * a
        · have hmem : i ∈ Finset.Ico (a + 1) (2 * a) := by
            rw [Finset.mem_Ico]; omega
          have hz₁ := ((diag_tour_left_end hdeg₁ h₁ (by omega)).2.2 i hmem).2
          have hz₂ := ((diag_tour_left_end hdeg₂ h₂ (by omega)).2.2 i hmem).2
          omega
        · by_cases hi3 : i < 3 * a
          · obtain ⟨t, ht, -⟩ : ∃ t, i = 2 * a + t ∧ t < a := ⟨i - 2 * a, by omega, by omega⟩
            subst ht
            by_cases ht0 : t < 2
            · have ht01 : t = 0 ∨ t = 1 := by omega
              have e₁ : indB E₁ (a + 1) (2 * a + t) = 1 := by
                rcases ht01 with rfl | rfl
                · exact hφy₁
                · exact hψy₁
              have e₂ : indB E₂ (a + 1) (2 * a + t) = 1 := by
                rcases ht01 with rfl | rfl
                · exact hφy₂
                · exact hψy₂
              omega
            · have hmem : t ∈ Finset.Ico 2 a := by rw [Finset.mem_Ico]; omega
              have e₁ := (hrun₁ t hmem).2
              have e₂ := (hrun₂ t hmem).2
              omega
          · by_cases hi4 : i < 4 * a
            · obtain ⟨t, ht, -⟩ : ∃ t, i = 3 * a + t ∧ t < a := ⟨i - 3 * a, by omega, by omega⟩
              subst ht
              by_cases ht0 : t < 2
              · have ht01 : t = 0 ∨ t = 1 := by omega
                rcases ht01 with rfl | rfl
                · simp only [Nat.add_zero]; omega
                · omega
              · have hmem : t ∈ Finset.Ico 2 a := by rw [Finset.mem_Ico]; omega
                have e₁ := (hrun3₁ t hmem).2
                have e₂ := (hrun3₂ t hmem).2
                omega
            · have e₁ : indB E₁ (a + 1) i = 0 := by
                unfold indB
                rw [dif_neg (by omega : ¬ i + (a + 1) < 4 * a + 2)]
              have e₂ : indB E₂ (a + 1) i = 0 := by
                unfold indB
                rw [dif_neg (by omega : ¬ i + (a + 1) < 4 * a + 2)]
              omega

/-- Combined below-threshold uniqueness, `a ≥ 3`: at most one tour for `n < 6a+3`.
This is the statement `Leaper_DiagThresh` consumes for the lower bound. -/
theorem diag_unique_below {a n : ℕ} (ha : 3 ≤ a) (hn : n < 6 * a + 3)
    {E₁ E₂ : Finset (Sym2 (Fin n))}
    (h₁ : IsTour (piGraph a (a + 1) n) E₁) (h₂ : IsTour (piGraph a (a + 1) n) E₂) :
    E₁ = E₂ := by
  by_cases hle : n ≤ 2 * a + 1
  · exact diag_unique_le_s ha hle h₁ h₂
  · by_cases h2s : n = 4 * a + 2
    · subst h2s
      exact diag_unique_at_2s ha h₁ h₂
    · exfalso
      by_cases hmid : n < 4 * a + 2
      · exact diag_none_between_s_2s ha (by omega) hmid h₁
      · exact diag_none_between_2s_3s ha (by omega) hn h₁

end Leaper
