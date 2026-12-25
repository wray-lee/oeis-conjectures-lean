import Proofs.ShIn
import Proofs.ShDev
import Mathlib.Data.List.Permutation
import Mathlib.Data.Set.Finite.List

/-!
# The in-shuffle and the Monge shuffle are Wilf-pop-equivalent

Conjecture 5.11 of S. Dimitrov, *Sorting by shuffling methods and a queue* (arXiv:2103.04332,
Electron. J. Combin. 29(3) (2022), P3.23).
-/

namespace ShQ

/-- The in-shuffle `(k+1) 1 (k+2) 2 ⋯ (2k) k`, followed by `2k+1` when the size is odd. -/
def inShuffle (m : ℕ) : List ℕ := (List.range m).map fun i =>
  if i < 2 * (m / 2) then (if i % 2 = 0 then m / 2 + i / 2 + 1 else i / 2 + 1) else i + 1

/-- The Monge shuffle `⋯ 6 4 2 1 3 5 ⋯`. -/
def mongeShuffle (m : ℕ) : List ℕ := (List.range m).map fun i =>
  if i < m / 2 then 2 * (m / 2 - i) else 2 * (i - m / 2) + 1

example : inShuffle 8 = [5, 1, 6, 2, 7, 3, 8, 4] := by decide
example : inShuffle 9 = [5, 1, 6, 2, 7, 3, 8, 4, 9] := by decide
example : mongeShuffle 8 = [8, 6, 4, 2, 1, 3, 5, 7] := by decide
example : mongeShuffle 9 = [8, 6, 4, 2, 1, 3, 5, 7, 9] := by decide
example : inShuffle 2 = [2, 1] ∧ inShuffle 3 = [2, 1, 3] := by decide
example : rearr (inShuffle 4) [10, 20, 30, 40] = [30, 10, 40, 20] := by decide

lemma fits_in : Fits inShuffle inPos := by
  intro m hm
  refine ⟨by simp [inShuffle], fun i h1 h2 => ?_⟩
  have key : ∀ j, j < m → (if j < 2 * (m / 2) then (if j % 2 = 0 then m / 2 + j / 2 + 1
      else j / 2 + 1) else j + 1) = i → (inShuffle m)[j]? = some i := by
    intro j hj h
    rw [inShuffle, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, h]
  apply key
  · simp only [ext, inPos, D]; split_ifs <;> omega
  · simp only [ext, inPos, D]; split_ifs <;> omega

lemma fits_mo : Fits mongeShuffle moPos := by
  intro m hm
  refine ⟨by simp [mongeShuffle], fun i h1 h2 => ?_⟩
  have key : ∀ j, j < m → (if j < m / 2 then 2 * (m / 2 - j) else 2 * (j - m / 2) + 1) = i →
      (mongeShuffle m)[j]? = some i := by
    intro j hj h
    rw [mongeShuffle, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, h]
  apply key
  · simp only [ext, moPos]; split_ifs <;> omega
  · simp only [ext, moPos]; split_ifs <;> omega

lemma sortSet_finite (σ : ℕ → List ℕ) (n : ℕ) : (SortSet σ n).Finite :=
  (List.finite_toSet (List.range' 1 n).permutations).subset fun _ h => List.mem_permutations.2 h.1

/-- **Dimitrov's conjecture.** For every `n`, the pop shuffle queues of the in-shuffle and of the
Monge shuffle sort the same number of permutations of `1, …, n`. -/
theorem wilf_pop_equivalent (n : ℕ) :
    (SortSet inShuffle n).ncard = (SortSet mongeShuffle n).ncard :=
  (ncard_sortSet inPos_meth lastEq_in fits_in n).trans
    (ncard_sortSet moPos_meth lastEq_mo fits_mo n).symm

end ShQ
