import Proofs.LehmerLim_Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The finite recursion

A permutation of `Fin n` is built from right to left. With `N` letters present, `j` of them marked,
the state is the word of insertion ranks of the marked letters and the vector `g` of the numbers of
unmarked letters in the `j + 1` gaps. `stepOne ℓ` is the effect of a new leftmost letter with `ℓ`
smaller letters on functions of the state, and `stepC ξ m` is the corresponding average on the
coefficients of the expansion `ev`.
-/

open Finset

namespace LehmerLim

/-- Functions of the state. -/
abbrev FFam : Type := (j : ℕ) → Slots j → (Fin (j + 1) → ℕ) → ℂ

/-- The number of insertion ranks below the gap `i`. -/
def below {j : ℕ} (g : Fin (j + 1) → ℕ) (i : Fin (j + 1)) : ℕ := ∑ l ∈ Iio i, (g l + 1)

/-- A new leftmost letter with `ℓ` smaller letters: it is unmarked or marked. -/
def stepOne (ℓ : ℕ) (Φ : FFam) : FFam := fun j s g =>
  ∑ i : Fin (j + 1), if below g i ≤ ℓ ∧ ℓ ≤ below g i + g i then
    Φ j s (Function.update g i (g i + 1)) +
      Φ (j + 1) (i, s) (split i (ℓ - below g i) (below g i + g i - ℓ) g)
  else 0

/-- The value of a function of the state on a word of insertion ranks. -/
def valF : (n : ℕ) → Slots n → FFam → ℂ
  | 0, _, Φ => Φ 0 () 0
  | n + 1, (ℓ, s), Φ => valF n s (stepOne ℓ.1 Φ)

/-- The initial function of the coefficient vector `c`. -/
def ffamOf (k : ℕ) (c : Equiv.Perm (Fin k) → ℂ) : FFam := fun j s _ =>
  if h : j = k then c (h ▸ patOf j s) else 0

/-- The basic function of the exponent vector `b`. -/
noncomputable def EB {j : ℕ} (b g : Fin (j + 1) → ℕ) : ℂ :=
  ((∏ i, (g i + 1).ascFactorial (b i) : ℕ) : ℂ) / (((∑ i, (g i + 1)).ascFactorial (∑ i, b i) : ℕ) : ℂ)

/-- The function with the given coefficients. -/
noncomputable def ev {j : ℕ} (a : Arr j) (g : Fin (j + 1) → ℕ) : ℂ := ∑' b, a b * EB b g

/-- The coefficients of a product when the state has `M` insertion ranks. -/
noncomputable def mulF {j : ℕ} (M : ℕ) (a a' : Arr j) : Arr j := fun e =>
  ∑ p ∈ Iic e ×ˢ Iic e, if p.1 + p.2 ≤ e then
    a (p.1 + p.2) * a' (e - p.1) * (-1) ^ (∑ l, p.2 l) *
      ((∏ l, (p.2 l).factorial * (p.1 l + p.2 l).choose (p.2 l) * (e l - p.1 l).choose (p.2 l) :
        ℕ) : ℂ) *
      ((M.ascFactorial (∑ l, e l) : ℕ) : ℂ) /
        (((M.ascFactorial (∑ l, (p.1 l + p.2 l)) * M.ascFactorial (∑ l, (e l - p.1 l)) : ℕ)) : ℂ)
  else 0

/-- The root of unity `exp (-2 π i ξ / m)`. -/
noncomputable def zeta (ξ : ℤ) (m : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ξ) / m)

/-- The coefficients of `ζ ^ (∑ l < t, (g l + 1))` when the state has `M` insertion ranks. -/
noncomputable def chiF {j : ℕ} (ζ : ℂ) (M t : ℕ) : Arr j := fun d =>
  if ∀ l : Fin (j + 1), t ≤ l.1 → d l = 0 then
    (1 - ζ⁻¹) ^ (∑ l, d l) * ((M.ascFactorial (∑ l, d l) : ℕ) : ℂ) /
      ((∏ l, (d l).factorial : ℕ) : ℂ)
  else 0

/-- The coefficients of `m⁻¹` times the character sum over the gap `i`. -/
noncomputable def gapF {j : ℕ} (ξ : ℤ) (m : ℕ) (i : Fin (j + 1)) : Arr j := fun d =>
  (chiF (zeta ξ m) m i.1 d -
      (if i = Fin.last j then oneA j d else chiF (zeta ξ m) m (i.1 + 1) d)) /
    (m * (1 - zeta ξ m))

/-- The coefficients of `m` times the difference in the direction of the gap `i`. -/
noncomputable def derF {j : ℕ} (m : ℕ) (i : Fin (j + 1)) (a : Arr j) : Arr j := fun e =>
  ∑' t : ℕ, a (Function.update e i (e i + 1 + t)) *
    (((m * (e i + 1 + t) * ((e i + t).factorial * m.ascFactorial (∑ l, e l)) : ℕ) : ℂ) /
      (((e i).factorial * (m + 1).ascFactorial (∑ l, e l + 1 + t) : ℕ) : ℂ))

/-- Insertion of a marked letter with a character at a position with `m` insertion ranks. -/
noncomputable def opIF (ξ : ℤ) (m : ℕ) (Φ : Fam) : Fam := fun j s =>
  ∑ i : Fin (j + 1), insG i ((zeta ξ m)⁻¹ •
    mulF (m + 1) (chiF (zeta ξ m) (m + 1) (i.1 + 1)) (Φ (j + 1) (i, s)))

/-- `m` times the insertion of an unmarked letter with a character. -/
noncomputable def opDF (ξ : ℤ) (m : ℕ) (Φ : Fam) : Fam := fun j s =>
  ∑ i : Fin (j + 1), mulF m (gapF ξ m i) (derF m i (Φ j s))

/-- A position without a character. -/
noncomputable def stepC0 (Φ : Fam) : Fam := Φ + opI0 Φ

/-- A position with `m` insertion ranks and the character of frequency `ξ`. -/
noncomputable def stepC (ξ : ℤ) (m : ℕ) (Φ : Fam) : Fam :=
  opIF ξ m Φ + ((m : ℂ)⁻¹) • opDF ξ m Φ

/-- Convergence of coefficient arrays: pointwise, with a bound of every geometric rate. -/
def Conv {j : ℕ} (A : ℕ → Arr j) (a : Arr j) : Prop :=
  (∀ b, Filter.Tendsto (fun n => A n b) Filter.atTop (nhds (a b))) ∧
    ∀ R : ℝ, 1 ≤ R → ∃ K : ℝ, ∀ᶠ n in Filter.atTop, ∀ b, ‖A n b‖ ≤ K * (R⁻¹) ^ (∑ i, b i)

/-- Convergence of families. -/
def ConvF (Φ : ℕ → Fam) (Ψ : Fam) : Prop := ∀ j s, Conv (fun n => Φ n j s) (Ψ j s)

/-- A bound of every geometric rate for a single array. -/
def Dec {j : ℕ} (a : Arr j) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ K : ℝ, ∀ b, ‖a b‖ ≤ K * (R⁻¹) ^ (∑ i, b i)

end LehmerLim
