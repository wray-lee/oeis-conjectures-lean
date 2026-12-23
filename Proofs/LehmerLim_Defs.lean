import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The limit operators and the limit space

A state consists of `j` letters and is described by the word of insertion ranks of the letters
(`Slots j`) and by a power series in the `j + 1` widths of the gaps between the values of the
letters. A family assigns a power series to every state. The operator `opI ξ` inserts a new leftmost
letter with the density `exp (-2 π i ξ x)`, and `opD ξ` moves the letters that are present.
`limM k c l` is the limit functional for the list `l` of frequencies and positions, and `limSpace k`
is the space of coefficient vectors on which it vanishes at all resonances.
-/

open Finset

namespace LehmerLim

/-- Words of insertion ranks: the first entry is the number of smaller letters among the others. -/
def Slots : ℕ → Type
  | 0 => Unit
  | j + 1 => Fin (j + 1) × Slots j

instance instFintypeSlots : (j : ℕ) → Fintype (Slots j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 => @instFintypeProd (Fin (j + 1)) (Slots j) _ (instFintypeSlots j)

/-- The permutation (place to value) with the given insertion ranks. -/
def patOf : (j : ℕ) → Slots j → Equiv.Perm (Fin j)
  | 0, _ => 1
  | j + 1, (i, s) =>
    (finSuccEquiv' 0).trans ((Equiv.optionCongr (patOf j s)).trans (finSuccEquiv' i).symm)

/-- Coefficients of a power series in the widths of the `j + 1` gaps. -/
abbrev Arr (j : ℕ) : Type := (Fin (j + 1) → ℕ) → ℂ

/-- Replace the entry `e i` by the two entries `b`, `b'`. -/
def split {j : ℕ} (i : Fin (j + 1)) (b b' : ℕ) (e : Fin (j + 1) → ℕ) : Fin (j + 2) → ℕ :=
  Fin.insertNth (α := fun _ => ℕ) i.castSucc b (Function.update e i b')

/-- Integration over the place of a new letter in the gap `i`. -/
noncomputable def insG {j : ℕ} (i : Fin (j + 1)) (a : Arr (j + 1)) : Arr j := fun e =>
  if e i = 0 then 0 else
    ∑ p ∈ antidiagonal (e i - 1),
      ((p.1.factorial * p.2.factorial : ℕ) : ℂ) / ((e i).factorial : ℂ) * a (split i p.1 p.2 e)

/-- The product of two power series. -/
noncomputable def mulA {j : ℕ} (a a' : Arr j) : Arr j := fun e =>
  ∑ d ∈ Iic e, a d * a' (e - d)

/-- The derivative with respect to the width of the gap `i`. -/
def derA {j : ℕ} (i : Fin (j + 1)) (a : Arr j) : Arr j := fun e =>
  ((e i : ℂ) + 1) * a (Function.update e i (e i + 1))

/-- The constant series `1`. -/
noncomputable def oneA (j : ℕ) : Arr j := fun d => if d = 0 then 1 else 0

/-- The series of `exp (-2 π i ξ (x_0 + ⋯ + x_{t-1}))`. -/
noncomputable def chiA {j : ℕ} (ξ : ℤ) (t : ℕ) : Arr j := fun d =>
  if ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0 then
    (-(2 * Real.pi * Complex.I * ξ)) ^ (∑ l, d l) / ((∏ l, (d l).factorial : ℕ) : ℂ)
  else 0

/-- The series of the integral of `exp (-2 π i ξ x)` over the gap `i`; the total width is `1`, so
the last exponential is `1`. -/
noncomputable def gapA {j : ℕ} (ξ : ℤ) (i : Fin (j + 1)) : Arr j := fun d =>
  (chiA ξ i.1 d - (if i = Fin.last j then oneA j d else chiA ξ (i.1 + 1) d)) /
    (2 * Real.pi * Complex.I * ξ)

/-- A power series for every state. -/
abbrev Fam : Type := (j : ℕ) → Slots j → Arr j

/-- Insertion of a new leftmost letter without a character. -/
noncomputable def opI0 (Φ : Fam) : Fam := fun j s =>
  ∑ i : Fin (j + 1), insG i (Φ (j + 1) (i, s))

/-- Insertion of a new leftmost letter with the character of frequency `ξ`. -/
noncomputable def opI (ξ : ℤ) (Φ : Fam) : Fam := fun j s =>
  ∑ i : Fin (j + 1), insG i (mulA (chiA ξ (i.1 + 1)) (Φ (j + 1) (i, s)))

/-- Motion of the letters that are present. -/
noncomputable def opD (ξ : ℤ) (Φ : Fam) : Fam := fun j s =>
  ∑ i : Fin (j + 1), mulA (gapA ξ i) (derA i (Φ j s))

/-- The operator of a position `y` with the character of frequency `ξ`. -/
noncomputable def opU (ξ : ℤ) (y : ℝ) (Φ : Fam) : Fam :=
  opI ξ Φ + ((y : ℂ)⁻¹) • opD ξ Φ

/-- The operator `exp (s I₀)` on families with at most `k` letters. -/
noncomputable def expI0 (k : ℕ) (s : ℝ) (Φ : Fam) : Fam :=
  ∑ h ∈ range (k + 1), ((s : ℂ) ^ h / (h.factorial : ℂ)) • opI0^[h] Φ

/-- The initial family of the coefficient vector `c`. -/
noncomputable def famOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : Fam := fun j s d =>
  if h : j = k then (if d = 0 then c (h ▸ patOf j s) else 0) else 0

/-- The word of operators for the list of pairs (frequency, position), starting at `y₀`. -/
noncomputable def runL (k : ℕ) : ℝ → List (ℤ × ℝ) → Fam → Fam
  | y₀, [], Φ => expI0 k y₀ Φ
  | y₀, (ξ, y) :: l, Φ => runL k y l (opU ξ y (expI0 k (y₀ - y) Φ))

/-- The value of a family at the empty state with one gap of width `1`. -/
noncomputable def valE (Φ : Fam) : ℂ := ∑' b, Φ 0 () b

/-- The limit functional. -/
noncomputable def limM (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) (l : List (ℤ × ℝ)) : ℂ :=
  valE (runL k 1 l (famOf k c))

/-- Decreasing positions in `(0, 1)` with nonzero frequencies and `∑ ξ / y = 0`. -/
structure Resonant {r : ℕ} (ξ : Fin r → ℤ) (y : Fin r → ℚ) : Prop where
  anti : StrictAnti y
  pos : ∀ i, 0 < y i
  lt_one : ∀ i, y i < 1
  ne_zero : ∀ i, ξ i ≠ 0
  sum_eq : ∑ i, (ξ i : ℚ) / y i = 0

end LehmerLim
