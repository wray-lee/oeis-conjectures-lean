import Proofs.SnowMain

/-!
# Checks for the snow leopard permutations
-/

open Snow T

/-- The first Motzkin numbers. -/
example : (List.range 10).map motzkin = [1, 1, 2, 4, 9, 21, 51, 127, 323, 835] := by
  decide +kernel

/-- The snow leopard permutations of lengths one and three. -/
example : IsSnow (some [1]) := isSnow_iff.2 ⟨node leaf leaf, rfl⟩
example : IsSnow (some [1, 2, 3]) := isSnow_iff.2 ⟨node (node leaf leaf) leaf, rfl⟩
example : IsSnow (some [3, 2, 1]) := isSnow_iff.2 ⟨node leaf (node leaf leaf), rfl⟩

/-- Example 3.7 of the paper: the permutation 587694321 and its threads. -/
example : IsSnow (some [5, 8, 7, 6, 9, 4, 3, 2, 1]) :=
  isSnow_iff.2 ⟨node (node (node leaf leaf) leaf) (node leaf (node leaf leaf)), by decide⟩
example : evenThread (some [5, 8, 7, 6, 9, 4, 3, 2, 1]) = some [4, 3, 2, 1] := by decide
example : oddThread (some [5, 8, 7, 6, 9, 4, 3, 2, 1]) = [3, 4, 5, 2, 1] := by decide

#check @card_odd_threads
#check @card_even_threads
#print axioms card_odd_threads
#print axioms card_even_threads
#print axioms card_e_node
#print axioms card_o_node
