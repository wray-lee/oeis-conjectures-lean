import Proofs.MBonacciClosedC_Basic
import Proofs.MBonacciClosedC
import Mathlib.Data.Nat.Fib.Basic

/-!
# Definition layer for the Fibonacci-word closed c-factorization

The Fibonacci word below is `hw 2` from `Proofs.MBonacciClosedC_Basic`.
This module adds the no-overlap reading (EarlierNO, etc.) and spells out
the Fibonacci-number convention: paper F satisfies F 1 = F 2 = 1 hence
F n = Nat.fib n for every n ≥ 1 (Nat.fib 1 = 1, Nat.fib 2 = 1).

Paper correspondence (main-proof.md §4, blueprint §0/§4):

- `EarlierNO` / `ClosedCStepNO` / `IsClosedCFactNO`: the no-overlap
  (Earlier) analogue. The overlap-allowed `Earlier` / `ClosedCStep` /
  `IsClosedCFact` come from `MBonacciClosedC_Basic`. In the paper this
  is the `EarlierNO` of Lemma 4.3 (EarlierNO(p,·) is downward closed,
  hence EarlierNO(p, L) ↔ L ≤ M0(p); see blueprint §4
  `cstepNO_eq_max_4_3`).
- `earlierNO_mono`: Lemma 4.3 first half (downward closedness of
  EarlierNO), proved like `Earlier_mono` in `MBonacciClosedC`.
- `ClosedCStepNO_unique`: the no-overlap analogue of
  `ClosedCStep_unique` (uniqueness of the c-step length, Lemma 4.3).
- `earlierNO_imp_earlier`: bridge EarlierNO → Earlier for positive
  lengths (j + L ≤ p with L > 0 gives j < p). Used in §5 to compare
  M0(p) ≤ M(p) (e.g. §5.1 M0(p_k) = X + Y ≤ 2X = M(p_k)).
-/

namespace MBonacciCC

/-- No-overlap "earlier" predicate: the factor at p occurred strictly before
with a gap (j + L ≤ p). -/
def EarlierNO (m p L : ℕ) : Prop := ∃ j, j + L ≤ p ∧ fac m j L = fac m p L

/-- No-overlap Crochemore step at position p with length L. -/
def ClosedCStepNO (m p L : ℕ) : Prop :=
  0 < L ∧ ((EarlierNO m p L ∧ IsClosed (fac m p L)) ∨
    (L = 1 ∧ ∀ L', 0 < L' → ¬ (EarlierNO m p L' ∧ IsClosed (fac m p L')))) ∧
    ∀ L', L < L' → ¬ (EarlierNO m p L' ∧ IsClosed (fac m p L'))

/-- Closed c-factorization under the no-overlap reading. -/
def IsClosedCFactNO (m : ℕ) (P : ℕ → ℕ) : Prop := P 0 = 0 ∧ ∀ i,
  P i < P (i + 1) ∧ ClosedCStepNO m (P i) (P (i + 1) - P i)

/-- EarlierNO is downward closed in the length (Lemma 4.3, first half).
Same proof as `Earlier_mono` in `MBonacciClosedC`, via `fac_take`. -/
theorem earlierNO_mono {m p L L' : ℕ} (h : L ≤ L') (hE : EarlierNO m p L') :
    EarlierNO m p L := by
  obtain ⟨j, hj, he⟩ := hE
  exact ⟨j, by omega, by rw [← fac_take h, he, fac_take h]⟩

/-- Bridge EarlierNO → Earlier for positive lengths: j + L ≤ p with L > 0
gives j < p. -/
theorem earlierNO_imp_earlier {m p L : ℕ} (hL : 0 < L) (hE : EarlierNO m p L) :
    Earlier m p L := by
  obtain ⟨j, hj, he⟩ := hE
  exact ⟨j, by omega, he⟩

/-- The no-overlap c-step length is unique (Lemma 4.3, no-overlap version),
same proof as `ClosedCStep_unique`. -/
theorem ClosedCStepNO_unique {m p L L' : ℕ} (h1 : ClosedCStepNO m p L)
    (h2 : ClosedCStepNO m p L') : L = L' := by
  obtain ⟨hL, hA, hB⟩ := h1
  obtain ⟨hL', hA', hB'⟩ := h2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases hA' with h | ⟨h, _⟩
    · exact hB L' hlt h
    · omega
  · rcases hA with h | ⟨h, _⟩
    · exact hB' L hlt h
    · omega

end MBonacciCC
