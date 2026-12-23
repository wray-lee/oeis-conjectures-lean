import Proofs.LehmerLim_Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Limit functionals as integrals against product densities

`Tc c χ` is the integral over the unit cube of `c` at the order of the coordinates times the product
of the densities `χ i`. The value of a word of limit operators is a combination of such integrals:
an insertion adds a density, and a motion replaces one density `χ` by `opA ξ χ`.
-/

open Finset MeasureTheory

namespace LehmerLim

/-- The rank permutation (index to rank) of a tuple. -/
def ordOf {k : ℕ} {α : Type*} [LinearOrder α] (w : Fin k → α) : Equiv.Perm (Fin k) :=
  (Tuple.sort w)⁻¹

/-- The unit cube. -/
def cube (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1

/-- The integral of `c (order of w)` against the product density. -/
noncomputable def Tc {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (χ : Fin k → ℝ → ℂ) : ℂ :=
  ∫ w in cube k, c (ordOf w) * ∏ i, χ i (w i)

/-- The order of `w` after `q` is moved immediately above (`t = 1`) or below (`t = -1`) `p`. -/
noncomputable def ordAdj {k : ℕ} (p q : Fin k) (t : ℤ) (w : Fin k → ℝ) : Equiv.Perm (Fin k) :=
  ordOf fun i => if i = q then toLex (w p, t) else toLex (w i, (0 : ℤ))

/-- The integral with the letters `p` and `q` merged with the density `f`: the difference of `c` with
`p` above `q` and `c` with `p` below `q`. The coordinate `w q` is a dummy. -/
noncomputable def Mg {k : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (p q : Fin k) (f : ℝ → ℂ)
    (χ : Fin k → ℝ → ℂ) : ℂ :=
  ∫ w in cube k, (c (ordAdj p q (-1) w) - c (ordAdj p q 1 w)) * f (w p) *
    ∏ i ∈ univ \ {p, q}, χ i (w i)

/-- The character `exp (-2 π i ξ x)`. -/
noncomputable def ch (ξ : ℤ) (x : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ξ) * x)

/-- The primitive of `ch ξ` that vanishes at `0`. -/
noncomputable def kap (ξ : ℤ) (x : ℝ) : ℂ := (1 - ch ξ x) / (2 * Real.pi * Complex.I * ξ)

/-- The effect of a motion with frequency `ξ` on a density. -/
noncomputable def opA (ξ : ℤ) (χ : ℝ → ℂ) : ℝ → ℂ := fun x => -deriv (fun t => χ t * kap ξ t) x

/-- Functionals of finite sequences of densities. -/
abbrev DFun : Type := (j : ℕ) → (Fin j → ℝ → ℂ) → ℂ

/-- The functional of a coefficient vector. -/
noncomputable def dfunOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : DFun := fun j χ =>
  if h : j = k then Tc c (fun i => χ (h ▸ i)) else 0

/-- Insertion of a letter with constant density. -/
def dI0 (F : DFun) : DFun := fun j χ => F (j + 1) (Fin.cons (fun _ => 1) χ)

/-- A position `y` with frequency `ξ`: insertion of a letter, or motion of one of the letters. -/
noncomputable def dU (ξ : ℤ) (y : ℝ) (F : DFun) : DFun := fun j χ =>
  F (j + 1) (Fin.cons (ch ξ) χ) +
    (y : ℂ)⁻¹ * ∑ u : Fin j, F j (Function.update χ u (opA ξ (χ u)))

/-- The operator `exp (s I₀)` on functionals. -/
noncomputable def dExp (k : ℕ) (s : ℝ) (F : DFun) : DFun := fun j χ =>
  ∑ h ∈ range (k + 1), (s : ℂ) ^ h / (h.factorial : ℂ) * (dI0^[h] F) j χ

/-- The word of operators for the list of pairs (frequency, position), starting at `y₀`. -/
noncomputable def dRun (k : ℕ) : ℝ → List (ℤ × ℝ) → DFun → DFun
  | y₀, [], F => dExp k y₀ F
  | y₀, (ξ, y) :: l, F => dRun k y l (dU ξ y (dExp k (y₀ - y) F))

/-- The widths of the `j + 1` gaps between `0`, the sorted coordinates of `w`, and `1`. -/
noncomputable def gapsOf {j : ℕ} (w : Fin j → ℝ) : Fin (j + 1) → ℝ := fun i =>
  (if h : i.1 < j then w (Tuple.sort w ⟨i.1, h⟩) else 1) -
    (if h : 0 < i.1 then w (Tuple.sort w ⟨i.1 - 1, by omega⟩) else 0)

/-- The sum of a power series in the widths of the gaps. -/
noncomputable def evP {j : ℕ} (a : Arr j) (x : Fin (j + 1) → ℝ) : ℂ :=
  ∑' b : Fin (j + 1) → ℕ, a b * ∏ i, (x i : ℂ) ^ b i

/-- The functional of a family. -/
noncomputable def dfunF (Φ : Fam) : DFun := fun j χ =>
  ∑ s : Slots j, ∫ w in cube j, (if ordOf w = patOf j s then evP (Φ j s) (gapsOf w) else 0) *
    ∏ i, χ i (w i)

end LehmerLim
