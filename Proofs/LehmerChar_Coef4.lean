import Proofs.LehmerChar_Basic
import Proofs.LehmerChar_Avg
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
Tail coefficients for pattern length four: the 24 patterns in lexicographic
order (`pat4c`, with the same swap words as `pat4` in
`LehmerHomomesy_Bridge`, which is not imported because `LehmerChar_Basic`
does not reach it) and the six last-four usage classes
`S = {0,1,2,3}, {0,2,3}, {1,2,3}, {2,3}, {0,1,2}, {1,2}`.

Each class is evaluated at its minimal representative (`n0 = 8 - |S|`)
through `tailCoeff_congr`; the representative sums are kernel computations
classified by `decide +kernel` that was cheap at `n = 5` (about a second),
so no list mirror and no bridge is needed. The integer arrays below store
`720 * tailCoeff` (`720 = 6!`); the six class lemmas `tailCoeff_*` are the
exact rational values, and `tailCoeff4` packages them for
arbitrary `n` and `StrictMono idx`.
-/

set_option Elab.async false

namespace LehmerHomomesy

/-- The 24 permutations of `Fin 4` in lexicographic order, with the same
swap words as `pat4` in `LehmerHomomesy_Bridge`. Pattern `q` is the
lexicographic rank: `0` is `0123`, `6` is `1023` (human `2134`), `23` is
`3210`. -/
def pat4c : Fin 24 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 2 3
  | ⟨2, _⟩ => Equiv.swap 1 2
  | ⟨3, _⟩ => Equiv.swap 1 3 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 1 3
  | ⟨5, _⟩ => Equiv.swap 1 3
  | ⟨6, _⟩ => Equiv.swap 0 1
  | ⟨7, _⟩ => Equiv.swap 0 1 * Equiv.swap 2 3
  | ⟨8, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1
  | ⟨9, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1
  | ⟨10, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 1
  | ⟨11, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 1
  | ⟨12, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 2
  | ⟨13, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 2
  | ⟨14, _⟩ => Equiv.swap 0 2
  | ⟨15, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 2
  | ⟨16, _⟩ => Equiv.swap 0 2 * Equiv.swap 1 3
  | ⟨17, _⟩ => Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2
  | ⟨18, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
  | ⟨19, _⟩ => Equiv.swap 0 1 * Equiv.swap 0 3
  | ⟨20, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 3
  | ⟨21, _⟩ => Equiv.swap 0 3
  | ⟨22, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 3
  | ⟨23, _⟩ => Equiv.swap 0 3 * Equiv.swap 1 2
  | ⟨_ + 24, h⟩ => absurd h (by omega)

/-- Representative index for class `{0,1,2,3}` at `n = 4`. -/
def idx0123 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

/-- Representative index for class `{0,2,3}` at `n = 5`. -/
def idx023 : Fin 4 → Fin 5 := ![0, 1, 3, 4]

/-- Representative index for class `{1,2,3}` at `n = 5`. -/
def idx123 : Fin 4 → Fin 5 := ![0, 2, 3, 4]

/-- Representative index for class `{2,3}` at `n = 6`. -/
def idx23 : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- Representative index for class `{0,1,2}` at `n = 5`. -/
def idx012 : Fin 4 → Fin 5 := ![0, 1, 2, 3]

/-- Representative index for class `{1,2}` at `n = 6`. -/
def idx12 : Fin 4 → Fin 6 := ![0, 1, 3, 4]

/-- Computable form of `chi`, from the last four values. -/
def chiQ {m : ℕ} (hm : 4 ≤ m) (σ : Equiv.Perm (Fin m)) : ℚ :=
  (-1 : ℚ) ^ ((if σ ⟨m - 1, by omega⟩ < σ ⟨m - 2, by omega⟩ then 1 else 0) +
    ((if σ ⟨m - 3, by omega⟩ < σ ⟨m - 4, by omega⟩ then 1 else 0) +
      (if σ ⟨m - 2, by omega⟩ < σ ⟨m - 4, by omega⟩ then 1 else 0) +
      (if σ ⟨m - 1, by omega⟩ < σ ⟨m - 4, by omega⟩ then 1 else 0)))

/-- Computable summand of `tailCoeff`: decidable matching condition. -/
def termAt {m : ℕ} (hm : 4 ≤ m) (pat : Equiv.Perm (Fin 4)) (idx : Fin 4 → Fin m)
    (σ : Equiv.Perm (Fin m)) : ℚ :=
  if (∀ a b : Fin 4, σ (idx a) < σ (idx b) ↔ pat a < pat b) then chiQ hm σ else 0

/-! ### Integer coefficient arrays: entry `q` is `720` times the class value -/

/-- `720 * tailCoeff` for class `{0,1,2,3}`, by pattern index. -/
def coef0123 : Fin 24 → ℤ := ![30, -30, 30, -30, 30, -30, -30, 30, -30, 30, -30, 30, 30, -30, 30, -30, 30, -30, -30, 30, -30, 30, -30, 30]

/-- `720 * tailCoeff` for class `{0,2,3}`, by pattern index. -/
def coef023 : Fin 24 → ℤ := ![6, -6, 6, -6, -18, 18, 18, -18, 6, -6, -18, 18, 18, -18, -6, 6, -18, 18, 18, -18, -6, 6, -6, 6]

/-- `720 * tailCoeff` for class `{1,2,3}`, by pattern index. -/
def coef123 : Fin 24 → ℤ := ![6, -6, 6, -6, 6, -6, -6, 6, -6, 6, -6, 6, 6, -6, 6, -6, 6, -6, -6, 6, -6, 6, -6, 6]

/-- `720 * tailCoeff` for class `{2,3}`, by pattern index. -/
def coef23 : Fin 24 → ℤ := ![4, -4, 4, -4, 0, 0, 4, -4, 0, 0, -4, 4, 4, -4, 0, 0, -4, 4, 0, 0, -4, 4, -4, 4]

/-- `720 * tailCoeff` for class `{0,1,2}`, by pattern index. -/
def coef012 : Fin 24 → ℤ := ![6, 18, -18, -18, 18, 6, -6, 6, -18, -6, 18, -6, -6, 18, -6, -18, 6, -6, 6, 18, -18, -18, 18, 6]

/-- `720 * tailCoeff` for class `{1,2}`, by pattern index. -/
def coef12 : Fin 24 → ℤ := ![0, 4, -4, 0, 4, 4, 0, 4, -4, -4, 0, -4, -4, 0, -4, -4, 4, 0, 4, 4, 0, -4, 4, 0]

/-! ### Representative sums by kernel computation (144 values) -/

theorem sum0123_0 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 0) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_1 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 1) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_2 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 2) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_3 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 3) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_4 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 4) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_5 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 5) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_6 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 6) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_7 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 7) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_8 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 8) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_9 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 9) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_10 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 10) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_11 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 11) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_12 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 12) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_13 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 13) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_14 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 14) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_15 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 15) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_16 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 16) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_17 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 17) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_18 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 18) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_19 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 19) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_20 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 20) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_21 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 21) idx0123 σ) = 1 := by decide +kernel
theorem sum0123_22 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 22) idx0123 σ) = -1 := by decide +kernel
theorem sum0123_23 : (∑ σ : Equiv.Perm (Fin 4), termAt (by omega) (pat4c 23) idx0123 σ) = 1 := by decide +kernel

theorem sum023_0 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 0) idx023 σ) = 1 := by decide +kernel
theorem sum023_1 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 1) idx023 σ) = -1 := by decide +kernel
theorem sum023_2 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 2) idx023 σ) = 1 := by decide +kernel
theorem sum023_3 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 3) idx023 σ) = -1 := by decide +kernel
theorem sum023_4 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 4) idx023 σ) = -3 := by decide +kernel
theorem sum023_5 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 5) idx023 σ) = 3 := by decide +kernel
theorem sum023_6 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 6) idx023 σ) = 3 := by decide +kernel
theorem sum023_7 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 7) idx023 σ) = -3 := by decide +kernel
theorem sum023_8 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 8) idx023 σ) = 1 := by decide +kernel
theorem sum023_9 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 9) idx023 σ) = -1 := by decide +kernel
theorem sum023_10 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 10) idx023 σ) = -3 := by decide +kernel
theorem sum023_11 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 11) idx023 σ) = 3 := by decide +kernel
theorem sum023_12 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 12) idx023 σ) = 3 := by decide +kernel
theorem sum023_13 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 13) idx023 σ) = -3 := by decide +kernel
theorem sum023_14 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 14) idx023 σ) = -1 := by decide +kernel
theorem sum023_15 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 15) idx023 σ) = 1 := by decide +kernel
theorem sum023_16 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 16) idx023 σ) = -3 := by decide +kernel
theorem sum023_17 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 17) idx023 σ) = 3 := by decide +kernel
theorem sum023_18 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 18) idx023 σ) = 3 := by decide +kernel
theorem sum023_19 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 19) idx023 σ) = -3 := by decide +kernel
theorem sum023_20 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 20) idx023 σ) = -1 := by decide +kernel
theorem sum023_21 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 21) idx023 σ) = 1 := by decide +kernel
theorem sum023_22 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 22) idx023 σ) = -1 := by decide +kernel
theorem sum023_23 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 23) idx023 σ) = 1 := by decide +kernel

theorem sum123_0 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 0) idx123 σ) = 1 := by decide +kernel
theorem sum123_1 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 1) idx123 σ) = -1 := by decide +kernel
theorem sum123_2 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 2) idx123 σ) = 1 := by decide +kernel
theorem sum123_3 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 3) idx123 σ) = -1 := by decide +kernel
theorem sum123_4 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 4) idx123 σ) = 1 := by decide +kernel
theorem sum123_5 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 5) idx123 σ) = -1 := by decide +kernel
theorem sum123_6 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 6) idx123 σ) = -1 := by decide +kernel
theorem sum123_7 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 7) idx123 σ) = 1 := by decide +kernel
theorem sum123_8 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 8) idx123 σ) = -1 := by decide +kernel
theorem sum123_9 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 9) idx123 σ) = 1 := by decide +kernel
theorem sum123_10 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 10) idx123 σ) = -1 := by decide +kernel
theorem sum123_11 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 11) idx123 σ) = 1 := by decide +kernel
theorem sum123_12 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 12) idx123 σ) = 1 := by decide +kernel
theorem sum123_13 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 13) idx123 σ) = -1 := by decide +kernel
theorem sum123_14 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 14) idx123 σ) = 1 := by decide +kernel
theorem sum123_15 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 15) idx123 σ) = -1 := by decide +kernel
theorem sum123_16 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 16) idx123 σ) = 1 := by decide +kernel
theorem sum123_17 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 17) idx123 σ) = -1 := by decide +kernel
theorem sum123_18 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 18) idx123 σ) = -1 := by decide +kernel
theorem sum123_19 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 19) idx123 σ) = 1 := by decide +kernel
theorem sum123_20 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 20) idx123 σ) = -1 := by decide +kernel
theorem sum123_21 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 21) idx123 σ) = 1 := by decide +kernel
theorem sum123_22 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 22) idx123 σ) = -1 := by decide +kernel
theorem sum123_23 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 23) idx123 σ) = 1 := by decide +kernel

theorem sum23_0 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 0) idx23 σ) = 4 := by decide +kernel
theorem sum23_1 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 1) idx23 σ) = -4 := by decide +kernel
theorem sum23_2 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 2) idx23 σ) = 4 := by decide +kernel
theorem sum23_3 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 3) idx23 σ) = -4 := by decide +kernel
theorem sum23_4 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 4) idx23 σ) = 0 := by decide +kernel
theorem sum23_5 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 5) idx23 σ) = 0 := by decide +kernel
theorem sum23_6 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 6) idx23 σ) = 4 := by decide +kernel
theorem sum23_7 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 7) idx23 σ) = -4 := by decide +kernel
theorem sum23_8 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 8) idx23 σ) = 0 := by decide +kernel
theorem sum23_9 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 9) idx23 σ) = 0 := by decide +kernel
theorem sum23_10 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 10) idx23 σ) = -4 := by decide +kernel
theorem sum23_11 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 11) idx23 σ) = 4 := by decide +kernel
theorem sum23_12 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 12) idx23 σ) = 4 := by decide +kernel
theorem sum23_13 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 13) idx23 σ) = -4 := by decide +kernel
theorem sum23_14 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 14) idx23 σ) = 0 := by decide +kernel
theorem sum23_15 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 15) idx23 σ) = 0 := by decide +kernel
theorem sum23_16 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 16) idx23 σ) = -4 := by decide +kernel
theorem sum23_17 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 17) idx23 σ) = 4 := by decide +kernel
theorem sum23_18 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 18) idx23 σ) = 0 := by decide +kernel
theorem sum23_19 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 19) idx23 σ) = 0 := by decide +kernel
theorem sum23_20 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 20) idx23 σ) = -4 := by decide +kernel
theorem sum23_21 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 21) idx23 σ) = 4 := by decide +kernel
theorem sum23_22 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 22) idx23 σ) = -4 := by decide +kernel
theorem sum23_23 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 23) idx23 σ) = 4 := by decide +kernel

theorem sum012_0 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 0) idx012 σ) = 1 := by decide +kernel
theorem sum012_1 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 1) idx012 σ) = 3 := by decide +kernel
theorem sum012_2 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 2) idx012 σ) = -3 := by decide +kernel
theorem sum012_3 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 3) idx012 σ) = -3 := by decide +kernel
theorem sum012_4 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 4) idx012 σ) = 3 := by decide +kernel
theorem sum012_5 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 5) idx012 σ) = 1 := by decide +kernel
theorem sum012_6 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 6) idx012 σ) = -1 := by decide +kernel
theorem sum012_7 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 7) idx012 σ) = 1 := by decide +kernel
theorem sum012_8 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 8) idx012 σ) = -3 := by decide +kernel
theorem sum012_9 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 9) idx012 σ) = -1 := by decide +kernel
theorem sum012_10 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 10) idx012 σ) = 3 := by decide +kernel
theorem sum012_11 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 11) idx012 σ) = -1 := by decide +kernel
theorem sum012_12 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 12) idx012 σ) = -1 := by decide +kernel
theorem sum012_13 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 13) idx012 σ) = 3 := by decide +kernel
theorem sum012_14 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 14) idx012 σ) = -1 := by decide +kernel
theorem sum012_15 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 15) idx012 σ) = -3 := by decide +kernel
theorem sum012_16 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 16) idx012 σ) = 1 := by decide +kernel
theorem sum012_17 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 17) idx012 σ) = -1 := by decide +kernel
theorem sum012_18 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 18) idx012 σ) = 1 := by decide +kernel
theorem sum012_19 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 19) idx012 σ) = 3 := by decide +kernel
theorem sum012_20 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 20) idx012 σ) = -3 := by decide +kernel
theorem sum012_21 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 21) idx012 σ) = -3 := by decide +kernel
theorem sum012_22 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 22) idx012 σ) = 3 := by decide +kernel
theorem sum012_23 : (∑ σ : Equiv.Perm (Fin 5), termAt (by omega) (pat4c 23) idx012 σ) = 1 := by decide +kernel

theorem sum12_0 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 0) idx12 σ) = 0 := by decide +kernel
theorem sum12_1 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 1) idx12 σ) = 4 := by decide +kernel
theorem sum12_2 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 2) idx12 σ) = -4 := by decide +kernel
theorem sum12_3 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 3) idx12 σ) = 0 := by decide +kernel
theorem sum12_4 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 4) idx12 σ) = 4 := by decide +kernel
theorem sum12_5 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 5) idx12 σ) = 4 := by decide +kernel
theorem sum12_6 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 6) idx12 σ) = 0 := by decide +kernel
theorem sum12_7 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 7) idx12 σ) = 4 := by decide +kernel
theorem sum12_8 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 8) idx12 σ) = -4 := by decide +kernel
theorem sum12_9 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 9) idx12 σ) = -4 := by decide +kernel
theorem sum12_10 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 10) idx12 σ) = 0 := by decide +kernel
theorem sum12_11 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 11) idx12 σ) = -4 := by decide +kernel
theorem sum12_12 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 12) idx12 σ) = -4 := by decide +kernel
theorem sum12_13 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 13) idx12 σ) = 0 := by decide +kernel
theorem sum12_14 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 14) idx12 σ) = -4 := by decide +kernel
theorem sum12_15 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 15) idx12 σ) = -4 := by decide +kernel
theorem sum12_16 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 16) idx12 σ) = 4 := by decide +kernel
theorem sum12_17 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 17) idx12 σ) = 0 := by decide +kernel
theorem sum12_18 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 18) idx12 σ) = 4 := by decide +kernel
theorem sum12_19 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 19) idx12 σ) = 4 := by decide +kernel
theorem sum12_20 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 20) idx12 σ) = 0 := by decide +kernel
theorem sum12_21 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 21) idx12 σ) = -4 := by decide +kernel
theorem sum12_22 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 22) idx12 σ) = 4 := by decide +kernel
theorem sum12_23 : (∑ σ : Equiv.Perm (Fin 6), termAt (by omega) (pat4c 23) idx12 σ) = 0 := by decide +kernel

/-! ### Bridge from the computable sums to `tailCoeff` -/

theorem chiQ_eq {m : ℕ} (hm : 4 ≤ m) (σ : Equiv.Perm (Fin m)) :
    chiQ hm σ = (chi hm σ : ℚ) := by
  unfold chiQ
  rw [chi_eq_lastFour hm σ]
  push_cast
  rfl

open Classical in
theorem termAt_eq {m : ℕ} (hm : 4 ≤ m) (pat : Equiv.Perm (Fin 4)) (idx : Fin 4 → Fin m)
    (σ : Equiv.Perm (Fin m)) :
    termAt hm pat idx σ =
      (if Matches pat σ idx then (chi hm σ : ℚ) else 0) := by
  classical
  unfold termAt
  by_cases hmatch : Matches pat σ idx
  · have hdec : (∀ a b : Fin 4, σ (idx a) < σ (idx b) ↔ pat a < pat b) := hmatch
    rw [if_pos hdec, if_pos hmatch, chiQ_eq hm σ]
  · have hdec : ¬ (∀ a b : Fin 4, σ (idx a) < σ (idx b) ↔ pat a < pat b) := hmatch
    rw [if_neg hdec, if_neg hmatch]

/-- The representative sum for a class equals `tailCoeff` times `n0!`. -/
theorem sum_eq_tailCoeff_mul {m : ℕ} (hm : 4 ≤ m) (q : Fin 24) (idx : Fin 4 → Fin m) :
    (∑ σ : Equiv.Perm (Fin m), termAt hm (pat4c q) idx σ) =
      tailCoeff hm (pat4c q) idx * (m.factorial : ℚ) := by
  classical
  have hfact : ((m.factorial : ℚ)) ≠ 0 := by
    have hpos : 0 < m.factorial := Nat.factorial_pos m
    exact_mod_cast hpos.ne'
  unfold tailCoeff
  rw [div_mul_cancel₀ _ hfact]
  exact Finset.sum_congr rfl (fun σ _ => termAt_eq hm (pat4c q) idx σ)

/-- `pat4c` is a bijection onto all patterns of length four. -/
theorem pat4c_injective : Function.Injective pat4c := by
  have h : ∀ i j : Fin 24, (∀ x : Fin 4, pat4c i x = pat4c j x) → i = j := by decide
  intro i j hij
  exact h i j (fun x => congrFun (congrArg DFunLike.coe hij) x)

theorem pat4c_surjective : Function.Surjective pat4c := by
  have hcard : Fintype.card (Fin 24) = Fintype.card (Equiv.Perm (Fin 4)) := by
    simp only [Fintype.card_perm, Fintype.card_fin]
    decide
  exact ((Fintype.bijective_iff_injective_and_card pat4c).mpr ⟨pat4c_injective, hcard⟩).2

/-! ### Class values at the representatives -/

theorem tailCoeff0123 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 4) (pat4c q) idx0123 = (coef0123 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 4 : ℕ) : ℚ) = 24 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (0 : Fin 24) idx0123
    rw [hfact, sum0123_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (1 : Fin 24) idx0123
    rw [hfact, sum0123_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (2 : Fin 24) idx0123
    rw [hfact, sum0123_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (3 : Fin 24) idx0123
    rw [hfact, sum0123_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (4 : Fin 24) idx0123
    rw [hfact, sum0123_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (5 : Fin 24) idx0123
    rw [hfact, sum0123_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (6 : Fin 24) idx0123
    rw [hfact, sum0123_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (7 : Fin 24) idx0123
    rw [hfact, sum0123_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (8 : Fin 24) idx0123
    rw [hfact, sum0123_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (9 : Fin 24) idx0123
    rw [hfact, sum0123_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (10 : Fin 24) idx0123
    rw [hfact, sum0123_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (11 : Fin 24) idx0123
    rw [hfact, sum0123_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (12 : Fin 24) idx0123
    rw [hfact, sum0123_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (13 : Fin 24) idx0123
    rw [hfact, sum0123_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (14 : Fin 24) idx0123
    rw [hfact, sum0123_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (15 : Fin 24) idx0123
    rw [hfact, sum0123_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (16 : Fin 24) idx0123
    rw [hfact, sum0123_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (17 : Fin 24) idx0123
    rw [hfact, sum0123_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (18 : Fin 24) idx0123
    rw [hfact, sum0123_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (19 : Fin 24) idx0123
    rw [hfact, sum0123_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (20 : Fin 24) idx0123
    rw [hfact, sum0123_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (21 : Fin 24) idx0123
    rw [hfact, sum0123_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (22 : Fin 24) idx0123
    rw [hfact, sum0123_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 4) (23 : Fin 24) idx0123
    rw [hfact, sum0123_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


theorem tailCoeff023 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 5) (pat4c q) idx023 = (coef023 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 5 : ℕ) : ℚ) = 120 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (0 : Fin 24) idx023
    rw [hfact, sum023_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (1 : Fin 24) idx023
    rw [hfact, sum023_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (2 : Fin 24) idx023
    rw [hfact, sum023_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (3 : Fin 24) idx023
    rw [hfact, sum023_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (4 : Fin 24) idx023
    rw [hfact, sum023_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (5 : Fin 24) idx023
    rw [hfact, sum023_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (6 : Fin 24) idx023
    rw [hfact, sum023_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (7 : Fin 24) idx023
    rw [hfact, sum023_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (8 : Fin 24) idx023
    rw [hfact, sum023_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (9 : Fin 24) idx023
    rw [hfact, sum023_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (10 : Fin 24) idx023
    rw [hfact, sum023_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (11 : Fin 24) idx023
    rw [hfact, sum023_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (12 : Fin 24) idx023
    rw [hfact, sum023_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (13 : Fin 24) idx023
    rw [hfact, sum023_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (14 : Fin 24) idx023
    rw [hfact, sum023_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (15 : Fin 24) idx023
    rw [hfact, sum023_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (16 : Fin 24) idx023
    rw [hfact, sum023_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (17 : Fin 24) idx023
    rw [hfact, sum023_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (18 : Fin 24) idx023
    rw [hfact, sum023_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (19 : Fin 24) idx023
    rw [hfact, sum023_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (20 : Fin 24) idx023
    rw [hfact, sum023_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (21 : Fin 24) idx023
    rw [hfact, sum023_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (22 : Fin 24) idx023
    rw [hfact, sum023_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (23 : Fin 24) idx023
    rw [hfact, sum023_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


theorem tailCoeff123 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 5) (pat4c q) idx123 = (coef123 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 5 : ℕ) : ℚ) = 120 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (0 : Fin 24) idx123
    rw [hfact, sum123_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (1 : Fin 24) idx123
    rw [hfact, sum123_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (2 : Fin 24) idx123
    rw [hfact, sum123_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (3 : Fin 24) idx123
    rw [hfact, sum123_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (4 : Fin 24) idx123
    rw [hfact, sum123_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (5 : Fin 24) idx123
    rw [hfact, sum123_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (6 : Fin 24) idx123
    rw [hfact, sum123_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (7 : Fin 24) idx123
    rw [hfact, sum123_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (8 : Fin 24) idx123
    rw [hfact, sum123_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (9 : Fin 24) idx123
    rw [hfact, sum123_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (10 : Fin 24) idx123
    rw [hfact, sum123_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (11 : Fin 24) idx123
    rw [hfact, sum123_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (12 : Fin 24) idx123
    rw [hfact, sum123_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (13 : Fin 24) idx123
    rw [hfact, sum123_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (14 : Fin 24) idx123
    rw [hfact, sum123_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (15 : Fin 24) idx123
    rw [hfact, sum123_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (16 : Fin 24) idx123
    rw [hfact, sum123_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (17 : Fin 24) idx123
    rw [hfact, sum123_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (18 : Fin 24) idx123
    rw [hfact, sum123_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (19 : Fin 24) idx123
    rw [hfact, sum123_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (20 : Fin 24) idx123
    rw [hfact, sum123_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (21 : Fin 24) idx123
    rw [hfact, sum123_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (22 : Fin 24) idx123
    rw [hfact, sum123_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (23 : Fin 24) idx123
    rw [hfact, sum123_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


theorem tailCoeff23 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 6) (pat4c q) idx23 = (coef23 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 6 : ℕ) : ℚ) = 720 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (0 : Fin 24) idx23
    rw [hfact, sum23_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (1 : Fin 24) idx23
    rw [hfact, sum23_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (2 : Fin 24) idx23
    rw [hfact, sum23_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (3 : Fin 24) idx23
    rw [hfact, sum23_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (4 : Fin 24) idx23
    rw [hfact, sum23_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (5 : Fin 24) idx23
    rw [hfact, sum23_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (6 : Fin 24) idx23
    rw [hfact, sum23_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (7 : Fin 24) idx23
    rw [hfact, sum23_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (8 : Fin 24) idx23
    rw [hfact, sum23_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (9 : Fin 24) idx23
    rw [hfact, sum23_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (10 : Fin 24) idx23
    rw [hfact, sum23_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (11 : Fin 24) idx23
    rw [hfact, sum23_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (12 : Fin 24) idx23
    rw [hfact, sum23_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (13 : Fin 24) idx23
    rw [hfact, sum23_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (14 : Fin 24) idx23
    rw [hfact, sum23_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (15 : Fin 24) idx23
    rw [hfact, sum23_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (16 : Fin 24) idx23
    rw [hfact, sum23_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (17 : Fin 24) idx23
    rw [hfact, sum23_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (18 : Fin 24) idx23
    rw [hfact, sum23_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (19 : Fin 24) idx23
    rw [hfact, sum23_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (20 : Fin 24) idx23
    rw [hfact, sum23_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (21 : Fin 24) idx23
    rw [hfact, sum23_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (22 : Fin 24) idx23
    rw [hfact, sum23_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (23 : Fin 24) idx23
    rw [hfact, sum23_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


theorem tailCoeff012 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 5) (pat4c q) idx012 = (coef012 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 5 : ℕ) : ℚ) = 120 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (0 : Fin 24) idx012
    rw [hfact, sum012_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (1 : Fin 24) idx012
    rw [hfact, sum012_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (2 : Fin 24) idx012
    rw [hfact, sum012_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (3 : Fin 24) idx012
    rw [hfact, sum012_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (4 : Fin 24) idx012
    rw [hfact, sum012_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (5 : Fin 24) idx012
    rw [hfact, sum012_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (6 : Fin 24) idx012
    rw [hfact, sum012_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (7 : Fin 24) idx012
    rw [hfact, sum012_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (8 : Fin 24) idx012
    rw [hfact, sum012_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (9 : Fin 24) idx012
    rw [hfact, sum012_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (10 : Fin 24) idx012
    rw [hfact, sum012_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (11 : Fin 24) idx012
    rw [hfact, sum012_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (12 : Fin 24) idx012
    rw [hfact, sum012_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (13 : Fin 24) idx012
    rw [hfact, sum012_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (14 : Fin 24) idx012
    rw [hfact, sum012_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (15 : Fin 24) idx012
    rw [hfact, sum012_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (16 : Fin 24) idx012
    rw [hfact, sum012_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (17 : Fin 24) idx012
    rw [hfact, sum012_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (18 : Fin 24) idx012
    rw [hfact, sum012_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (19 : Fin 24) idx012
    rw [hfact, sum012_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (20 : Fin 24) idx012
    rw [hfact, sum012_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (21 : Fin 24) idx012
    rw [hfact, sum012_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (22 : Fin 24) idx012
    rw [hfact, sum012_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 5) (23 : Fin 24) idx012
    rw [hfact, sum012_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


theorem tailCoeff12 (q : Fin 24) :
    tailCoeff (by omega : 4 ≤ 6) (pat4c q) idx12 = (coef12 q : ℚ) / 720 := by
  have hfact : ((Nat.factorial 6 : ℕ) : ℚ) = 720 := by decide
  fin_cases q
  · have hmul0 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (0 : Fin 24) idx12
    rw [hfact, sum12_0] at hmul0
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul0 ⊢
    linarith [hmul0]
  · have hmul1 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (1 : Fin 24) idx12
    rw [hfact, sum12_1] at hmul1
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul1 ⊢
    linarith [hmul1]
  · have hmul2 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (2 : Fin 24) idx12
    rw [hfact, sum12_2] at hmul2
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul2 ⊢
    linarith [hmul2]
  · have hmul3 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (3 : Fin 24) idx12
    rw [hfact, sum12_3] at hmul3
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul3 ⊢
    linarith [hmul3]
  · have hmul4 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (4 : Fin 24) idx12
    rw [hfact, sum12_4] at hmul4
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul4 ⊢
    linarith [hmul4]
  · have hmul5 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (5 : Fin 24) idx12
    rw [hfact, sum12_5] at hmul5
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul5 ⊢
    linarith [hmul5]
  · have hmul6 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (6 : Fin 24) idx12
    rw [hfact, sum12_6] at hmul6
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul6 ⊢
    linarith [hmul6]
  · have hmul7 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (7 : Fin 24) idx12
    rw [hfact, sum12_7] at hmul7
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul7 ⊢
    linarith [hmul7]
  · have hmul8 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (8 : Fin 24) idx12
    rw [hfact, sum12_8] at hmul8
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul8 ⊢
    linarith [hmul8]
  · have hmul9 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (9 : Fin 24) idx12
    rw [hfact, sum12_9] at hmul9
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul9 ⊢
    linarith [hmul9]
  · have hmul10 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (10 : Fin 24) idx12
    rw [hfact, sum12_10] at hmul10
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul10 ⊢
    linarith [hmul10]
  · have hmul11 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (11 : Fin 24) idx12
    rw [hfact, sum12_11] at hmul11
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul11 ⊢
    linarith [hmul11]
  · have hmul12 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (12 : Fin 24) idx12
    rw [hfact, sum12_12] at hmul12
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul12 ⊢
    linarith [hmul12]
  · have hmul13 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (13 : Fin 24) idx12
    rw [hfact, sum12_13] at hmul13
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul13 ⊢
    linarith [hmul13]
  · have hmul14 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (14 : Fin 24) idx12
    rw [hfact, sum12_14] at hmul14
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul14 ⊢
    linarith [hmul14]
  · have hmul15 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (15 : Fin 24) idx12
    rw [hfact, sum12_15] at hmul15
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul15 ⊢
    linarith [hmul15]
  · have hmul16 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (16 : Fin 24) idx12
    rw [hfact, sum12_16] at hmul16
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul16 ⊢
    linarith [hmul16]
  · have hmul17 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (17 : Fin 24) idx12
    rw [hfact, sum12_17] at hmul17
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul17 ⊢
    linarith [hmul17]
  · have hmul18 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (18 : Fin 24) idx12
    rw [hfact, sum12_18] at hmul18
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul18 ⊢
    linarith [hmul18]
  · have hmul19 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (19 : Fin 24) idx12
    rw [hfact, sum12_19] at hmul19
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul19 ⊢
    linarith [hmul19]
  · have hmul20 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (20 : Fin 24) idx12
    rw [hfact, sum12_20] at hmul20
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul20 ⊢
    linarith [hmul20]
  · have hmul21 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (21 : Fin 24) idx12
    rw [hfact, sum12_21] at hmul21
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul21 ⊢
    linarith [hmul21]
  · have hmul22 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (22 : Fin 24) idx12
    rw [hfact, sum12_22] at hmul22
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul22 ⊢
    linarith [hmul22]
  · have hmul23 := sum_eq_tailCoeff_mul (by omega : 4 ≤ 6) (23 : Fin 24) idx12
    rw [hfact, sum12_23] at hmul23
    simp only [coef0123, coef023, coef123, coef23, coef012, coef12]
    norm_num at hmul23 ⊢
    linarith [hmul23]


/-! ### General `n` through `tailCoeff_congr` -/

theorem idx0123_strictMono : StrictMono idx0123 := by decide

theorem idx023_strictMono : StrictMono idx023 := by decide

theorem idx123_strictMono : StrictMono idx123 := by decide

theorem idx23_strictMono : StrictMono idx23 := by decide

theorem idx012_strictMono : StrictMono idx012 := by decide

theorem idx12_strictMono : StrictMono idx12 := by decide

theorem usesTail_idx0123 (t : ℕ) (ht : t < 4) :
    UsesTail idx0123 t ↔ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  unfold UsesTail idx0123
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail] <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩

theorem usesTail_idx023 (t : ℕ) (ht : t < 4) :
    UsesTail idx023 t ↔ t = 0 ∨ t = 2 ∨ t = 3 := by
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail, idx023] <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩


theorem usesTail_idx123 (t : ℕ) (ht : t < 4) :
    UsesTail idx123 t ↔ t = 1 ∨ t = 2 ∨ t = 3 := by
  unfold UsesTail idx123
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail] <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩


theorem usesTail_idx23 (t : ℕ) (ht : t < 4) :
    UsesTail idx23 t ↔ t = 2 ∨ t = 3 := by
  unfold UsesTail idx23
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail] <;> omega
  · rintro (rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩


theorem usesTail_idx012 (t : ℕ) (ht : t < 4) :
    UsesTail idx012 t ↔ t = 0 ∨ t = 1 ∨ t = 2 := by
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail, idx012] <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩


theorem usesTail_idx12 (t : ℕ) (ht : t < 4) :
    UsesTail idx12 t ↔ t = 1 ∨ t = 2 := by
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp_all [UsesTail, idx12] <;> omega
  · rintro (rfl | rfl)
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩


/-- Combined table value for a pattern index and a class. -/
def tailCoeff4 (q : Fin 24) (c : Fin 6) : ℚ :=
  match c with
  | ⟨0, _⟩ => (coef0123 q : ℚ) / 720
  | ⟨1, _⟩ => (coef023 q : ℚ) / 720
  | ⟨2, _⟩ => (coef123 q : ℚ) / 720
  | ⟨3, _⟩ => (coef23 q : ℚ) / 720
  | ⟨4, _⟩ => (coef012 q : ℚ) / 720
  | ⟨5, _⟩ => (coef12 q : ℚ) / 720
  | ⟨_ + 6, h⟩ => absurd h (by omega)

/-- Class `{0,1,2,3}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_0123 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) :
    tailCoeff hn (pat4c q) idx = (coef0123 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx0123 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx0123 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 4) (pat4c q) idx idx0123 h idx0123_strictMono hiff]
  exact tailCoeff0123 q

/-- Class `{0,2,3}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_023 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 0 ∨ t = 2 ∨ t = 3) :
    tailCoeff hn (pat4c q) idx = (coef023 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx023 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx023 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 5) (pat4c q) idx idx023 h idx023_strictMono hiff]
  exact tailCoeff023 q

/-- Class `{1,2,3}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_123 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 1 ∨ t = 2 ∨ t = 3) :
    tailCoeff hn (pat4c q) idx = (coef123 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx123 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx123 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 5) (pat4c q) idx idx123 h idx123_strictMono hiff]
  exact tailCoeff123 q

/-- Class `{2,3}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_23 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 2 ∨ t = 3) :
    tailCoeff hn (pat4c q) idx = (coef23 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx23 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx23 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 6) (pat4c q) idx idx23 h idx23_strictMono hiff]
  exact tailCoeff23 q

/-- Class `{0,1,2}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_012 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 0 ∨ t = 1 ∨ t = 2) :
    tailCoeff hn (pat4c q) idx = (coef012 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx012 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx012 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 5) (pat4c q) idx idx012 h idx012_strictMono hiff]
  exact tailCoeff012 q

/-- Class `{1,2}`: `tailCoeff` at arbitrary `n`. -/
theorem tailCoeff4_12 {n : ℕ} (hn : 4 ≤ n) (q : Fin 24) (idx : Fin 4 → Fin n)
    (h : StrictMono idx) (ht : ∀ t < 4, UsesTail idx t ↔ t = 1 ∨ t = 2) :
    tailCoeff hn (pat4c q) idx = (coef12 q : ℚ) / 720 := by
  have hiff : ∀ t < 4, UsesTail idx t ↔ UsesTail idx12 t := by
    intro t ht4
    rw [ht t ht4, usesTail_idx12 t ht4]
  rw [tailCoeff_congr hn (by omega : 4 ≤ 6) (pat4c q) idx idx12 h idx12_strictMono hiff]
  exact tailCoeff12 q

/-- Coverage over all patterns: every length-four pattern is `pat4c q` for
some `q`, so the six class lemmas above give its coefficient in each class. -/
theorem exists_pat4c (pat : Equiv.Perm (Fin 4)) : ∃ q : Fin 24, pat4c q = pat :=
  pat4c_surjective pat

/-- The six class values for one pattern index, as `tailCoeff4`: class `0`
is `{0,1,2,3}`, `1` is `{0,2,3}`, `2` is `{1,2,3}`, `3` is `{2,3}`,
`4` is `{0,1,2}`, `5` is `{1,2}`. -/
theorem tailCoeff4_apply (q : Fin 24) :
    tailCoeff4 q 0 = (coef0123 q : ℚ) / 720 ∧
    tailCoeff4 q 1 = (coef023 q : ℚ) / 720 ∧
    tailCoeff4 q 2 = (coef123 q : ℚ) / 720 ∧
    tailCoeff4 q 3 = (coef23 q : ℚ) / 720 ∧
    tailCoeff4 q 4 = (coef012 q : ℚ) / 720 ∧
    tailCoeff4 q 5 = (coef12 q : ℚ) / 720 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end LehmerHomomesy
