import Proofs.LehmerChar_Except

/-!
Chaining lemma and rotated codes shared by the `n = 9` orbit sums.
-/

set_option Elab.async false

namespace LehmerCharExcept

open LehmerHomomesy

/-- Prepend a block of `a` rotation steps to an orbit sum. -/
theorem orbitOccSum_cons {n b N q s t S : Nat} {a₀ a₁ a₂ : Bool} {c c' : List Nat} (a : Nat)
    (h₁ : orbitOccSum n a a₀ a₁ a₂ q c = s) (hr : rotN n a c = c')
    (h₂ : orbitOccSum n b a₀ a₁ a₂ q c' = t)
    (hN : a + b = N) (hS : s + t = S) :
    orbitOccSum n N a₀ a₁ a₂ q c = S := by
  subst hN hS hr h₁ h₂
  exact sumScalarOverOrbit_orbitPerms_add _ n a b c

theorem n9_zero_code : zeroCode 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem n9_zero_rot0 : rotN 9 120 [0, 0, 0, 0, 0, 0, 0, 0, 0] =
    [3, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot1 : rotN 9 120 [3, 0, 1, 0, 0, 0, 0, 0, 0] =
    [6, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot2 : rotN 9 120 [6, 0, 2, 0, 0, 0, 0, 0, 0] =
    [0, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot3 : rotN 9 120 [0, 0, 3, 0, 0, 0, 0, 0, 0] =
    [3, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot4 : rotN 9 120 [3, 0, 4, 0, 0, 0, 0, 0, 0] =
    [6, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot5 : rotN 9 120 [6, 0, 5, 0, 0, 0, 0, 0, 0] =
    [0, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot6 : rotN 9 120 [0, 0, 6, 0, 0, 0, 0, 0, 0] =
    [3, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot7 : rotN 9 120 [3, 0, 0, 0, 0, 0, 0, 0, 0] =
    [6, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot8 : rotN 9 120 [6, 0, 1, 0, 0, 0, 0, 0, 0] =
    [0, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot9 : rotN 9 120 [0, 0, 2, 0, 0, 0, 0, 0, 0] =
    [3, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot10 : rotN 9 120 [3, 0, 3, 0, 0, 0, 0, 0, 0] =
    [6, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot11 : rotN 9 120 [6, 0, 4, 0, 0, 0, 0, 0, 0] =
    [0, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot12 : rotN 9 120 [0, 0, 5, 0, 0, 0, 0, 0, 0] =
    [3, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot13 : rotN 9 120 [3, 0, 6, 0, 0, 0, 0, 0, 0] =
    [6, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot14 : rotN 9 120 [6, 0, 0, 0, 0, 0, 0, 0, 0] =
    [0, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot15 : rotN 9 120 [0, 0, 1, 0, 0, 0, 0, 0, 0] =
    [3, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot16 : rotN 9 120 [3, 0, 2, 0, 0, 0, 0, 0, 0] =
    [6, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot17 : rotN 9 120 [6, 0, 3, 0, 0, 0, 0, 0, 0] =
    [0, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot18 : rotN 9 120 [0, 0, 4, 0, 0, 0, 0, 0, 0] =
    [3, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_zero_rot19 : rotN 9 120 [3, 0, 5, 0, 0, 0, 0, 0, 0] =
    [6, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_code : unitCode 9 0 = [1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem n9_unit_rot0 : rotN 9 120 [1, 0, 0, 0, 0, 0, 0, 0, 0] =
    [4, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot1 : rotN 9 120 [4, 0, 1, 0, 0, 0, 0, 0, 0] =
    [7, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot2 : rotN 9 120 [7, 0, 2, 0, 0, 0, 0, 0, 0] =
    [1, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot3 : rotN 9 120 [1, 0, 3, 0, 0, 0, 0, 0, 0] =
    [4, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot4 : rotN 9 120 [4, 0, 4, 0, 0, 0, 0, 0, 0] =
    [7, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot5 : rotN 9 120 [7, 0, 5, 0, 0, 0, 0, 0, 0] =
    [1, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot6 : rotN 9 120 [1, 0, 6, 0, 0, 0, 0, 0, 0] =
    [4, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot7 : rotN 9 120 [4, 0, 0, 0, 0, 0, 0, 0, 0] =
    [7, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot8 : rotN 9 120 [7, 0, 1, 0, 0, 0, 0, 0, 0] =
    [1, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot9 : rotN 9 120 [1, 0, 2, 0, 0, 0, 0, 0, 0] =
    [4, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot10 : rotN 9 120 [4, 0, 3, 0, 0, 0, 0, 0, 0] =
    [7, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot11 : rotN 9 120 [7, 0, 4, 0, 0, 0, 0, 0, 0] =
    [1, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot12 : rotN 9 120 [1, 0, 5, 0, 0, 0, 0, 0, 0] =
    [4, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot13 : rotN 9 120 [4, 0, 6, 0, 0, 0, 0, 0, 0] =
    [7, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot14 : rotN 9 120 [7, 0, 0, 0, 0, 0, 0, 0, 0] =
    [1, 0, 1, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot15 : rotN 9 120 [1, 0, 1, 0, 0, 0, 0, 0, 0] =
    [4, 0, 2, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot16 : rotN 9 120 [4, 0, 2, 0, 0, 0, 0, 0, 0] =
    [7, 0, 3, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot17 : rotN 9 120 [7, 0, 3, 0, 0, 0, 0, 0, 0] =
    [1, 0, 4, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot18 : rotN 9 120 [1, 0, 4, 0, 0, 0, 0, 0, 0] =
    [4, 0, 5, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem n9_unit_rot19 : rotN 9 120 [4, 0, 5, 0, 0, 0, 0, 0, 0] =
    [7, 0, 6, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end LehmerCharExcept
