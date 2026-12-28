import Proofs.PermAdjKoenig
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The bordered matrix and its permutation restrictions

Given a matrix D on Fin N with all line sums N - 1, form the bordered
matrix D+ on Fin (N+1) = Fin N plus a new last index, with 1s in the new
row and new column except the corner. D+ has all line sums N, so by
Koenig's theorem it is a sum of N permutation matrices.
-/

open Finset

namespace PermAdjBorder

variable {N : ℕ}

/-- The bordered matrix: values at (castSucc i, castSucc j) are D i j,
the new column and new row are 1 except the corner which is 0. -/
def border (D : Fin N → Fin N → ℕ) : Fin (N + 1) → Fin (N + 1) → ℕ :=
  fun r c => Fin.lastCases (motive := fun r => Fin (N + 1) → ℕ)
    (fun c => Fin.lastCases (motive := fun c => ℕ) 0 (fun j => 1) c)
    (fun i c => Fin.lastCases (motive := fun c => ℕ) 1 (fun j => D i j) c)
    r c

theorem border_last_last (D : Fin N → Fin N → ℕ) :
    border D (Fin.last N) (Fin.last N) = 0 := by simp [border]

theorem border_castSucc_castSucc (D : Fin N → Fin N → ℕ) (i j : Fin N) :
    border D i.castSucc j.castSucc = D i j := by simp [border]

theorem border_castSucc_last (D : Fin N → Fin N → ℕ) (i : Fin N) :
    border D i.castSucc (Fin.last N) = 1 := by simp [border]

theorem border_last_castSucc (D : Fin N → Fin N → ℕ) (j : Fin N) :
    border D (Fin.last N) j.castSucc = 1 := by simp [border]



/-- Row sums of the bordered matrix. -/
theorem border_row_sum {D : Fin N → Fin N → ℕ}
    (hrow : ∀ i : Fin N, ∑ j : Fin N, D i j = N - 1) (r : Fin (N + 1)) :
    ∑ c : Fin (N + 1), border D r c = N := by
  induction r using Fin.lastCases with
  | last =>
    rw [Fin.sum_univ_castSucc]
    simp [border_last_castSucc, border_last_last]
  | cast i =>
    rw [Fin.sum_univ_castSucc]
    simp only [border_castSucc_castSucc, border_castSucc_last]
    have h := hrow i
    have hN : 0 < N := by
      rcases N with _ | N'
      · exact i.elim0
      · exact Nat.succ_pos _
    omega

/-- Column sums of the bordered matrix. -/
theorem border_col_sum {D : Fin N → Fin N → ℕ}
    (hcol : ∀ j : Fin N, ∑ i : Fin N, D i j = N - 1) (c : Fin (N + 1)) :
    ∑ r : Fin (N + 1), border D r c = N := by
  induction c using Fin.lastCases with
  | last =>
    rw [Fin.sum_univ_castSucc]
    simp [border_castSucc_last, border_last_last]
  | cast j =>
    rw [Fin.sum_univ_castSucc]
    simp only [border_castSucc_castSucc, border_last_castSucc]
    have h := hcol j
    have hN : 0 < N := by
      rcases N with _ | N'
      · exact j.elim0
      · exact Nat.succ_pos _
    omega

/-- No permutation in the Koenig decomposition of D+ maps the last row to
the last column, since the corner entry is 0. -/
theorem perm_ne_last {D : Fin N → Fin N → ℕ}
    {L : List (Fin (N + 1) → Fin (N + 1))}
    (hLsum : ∀ i j, (L.map (fun σ => PermAdjKoenig.permInd σ i j)).sum
      = border D i j)
    {σ : Fin (N + 1) → Fin (N + 1)} (hσ : σ ∈ L) :
    σ (Fin.last N) ≠ Fin.last N := by
  intro hlast
  have h := hLsum (Fin.last N) (Fin.last N)
  rw [border_last_last] at h
  have hterm : PermAdjKoenig.permInd σ (Fin.last N) (Fin.last N) = 1 := by
    unfold PermAdjKoenig.permInd
    rw [if_pos hlast]
  have hmem : PermAdjKoenig.permInd σ (Fin.last N) (Fin.last N) ∈
      L.map (fun σ => PermAdjKoenig.permInd σ (Fin.last N) (Fin.last N)) :=
    List.mem_map.2 ⟨σ, hσ, rfl⟩
  have hle := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  rw [hterm] at hle
  omega

/-- The old row missed by a permutation avoiding the corner. -/
noncomputable def missedRow {σ : Fin (N + 1) → Fin (N + 1)} (hσ : Function.Bijective σ)
    (havoid : σ (Fin.last N) ≠ Fin.last N) : Fin N :=
  Fin.castPred (Classical.choose (hσ.2 (Fin.last N))) (by
    have hr := Classical.choose_spec (hσ.2 (Fin.last N))
    intro hrr
    rw [hrr] at hr
    exact havoid hr)

theorem missedRow_spec {σ : Fin (N + 1) → Fin (N + 1)} (hσ : Function.Bijective σ)
    (havoid : σ (Fin.last N) ≠ Fin.last N) :
    σ (missedRow hσ havoid).castSucc = Fin.last N := by
  unfold missedRow
  have hr := Classical.choose_spec (hσ.2 (Fin.last N))
  have hne : Classical.choose (hσ.2 (Fin.last N)) ≠ Fin.last N := by
    intro hrr
    rw [hrr] at hr
    exact havoid hr
  have hcast : ((Fin.castPred (Classical.choose (hσ.2 (Fin.last N))) hne).castSucc)
      = Classical.choose (hσ.2 (Fin.last N)) :=
    Fin.castSucc_castPred _ hne
  rw [hcast]
  exact hr

/-- The old column missed by sigma. -/
def missedCol {σ : Fin (N + 1) → Fin (N + 1)} (havoid : σ (Fin.last N) ≠ Fin.last N) :
    Fin N :=
  Fin.castPred (σ (Fin.last N)) (fun h => havoid h)

theorem missedCol_spec {σ : Fin (N + 1) → Fin (N + 1)}
    (havoid : σ (Fin.last N) ≠ Fin.last N) :
    σ (Fin.last N) = (missedCol havoid).castSucc := by
  unfold missedCol
  exact (Fin.castSucc_castPred _ _).symm

/-- The restriction of sigma to old rows is a partial bijection of Fin N
missing row missedRow sigma and column missedCol sigma. -/
theorem restrict_spec {σ : Fin (N + 1) → Fin (N + 1)} (hσ : Function.Bijective σ)
    (havoid : σ (Fin.last N) ≠ Fin.last N) :
    (∀ i : Fin N, i ≠ missedRow hσ havoid →
      ∃ j : Fin N, σ i.castSucc = j.castSucc) ∧
    (∀ j : Fin N, j ≠ missedCol havoid →
      ∃ i : Fin N, σ i.castSucc = j.castSucc) := by
  constructor
  · intro i hi
    have hne : σ i.castSucc ≠ Fin.last N := by
      intro h
      have h1 := missedRow_spec hσ havoid
      have hinj : Function.Injective σ := hσ.1
      have hcast : i.castSucc = (missedRow hσ havoid).castSucc :=
        hinj (by rw [h, h1])
      exact hi (Fin.castSucc_injective N hcast)
    rcases Fin.eq_castSucc_or_eq_last (σ i.castSucc) with ⟨j, hj⟩ | hj
    · exact ⟨j, hj⟩
    · exact absurd hj hne
  · intro j hj
    have hne : σ (Fin.last N) ≠ j.castSucc := by
      intro h
      have h1 := missedCol_spec havoid
      have hcast : (missedCol havoid).castSucc = j.castSucc := by rw [← h1, h]
      exact hj (Fin.castSucc_injective N hcast.symm)
    obtain ⟨i, hi⟩ := hσ.2 j.castSucc
    have hine : i ≠ Fin.last N := by
      intro hrr
      rw [hrr] at hi
      exact hne hi
    exact ⟨Fin.castPred i hine, by rw [Fin.castSucc_castPred i hine]; exact hi⟩


end PermAdjBorder
