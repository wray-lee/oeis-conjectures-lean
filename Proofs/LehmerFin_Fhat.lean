import Proofs.LehmerFin_Defs
import Proofs.LehmerCob

/-!
# Fourier coefficients of pattern counts in the digits

`Fhat c p ξ` is the average over `S_n` of the pattern combination with coefficients `c` times the
product of the characters of frequency `ξ i` of the digits at the places `p i`. `HasLim` states that
the normalized coefficients converge for positions `p i = n - m i` with `m i / n → y i`.
-/

open Finset Filter

namespace LehmerLim

/-- The digit of the Lehmer code at the place `p` (`0` outside the range). -/
def digit {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ℕ) : ℕ :=
  if h : p < n then (LehmerHomomesy.lehmerCodeOf σ ⟨p, h⟩).1 else 0

/-- The product of the characters. -/
noncomputable def charP {n r : ℕ} (m : Fin r → ℕ) (ξ : Fin r → ℤ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ i, zeta (ξ i) (m i) ^ digit σ (n - m i)

/-- The Fourier coefficient at the digits with `m i` possible values. -/
noncomputable def Fhat {k : ℕ} (n : ℕ) {r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (m : Fin r → ℕ)
    (ξ : Fin r → ℤ) : ℂ :=
  ((n.factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (∑ pat, c pat * (LehmerHomomesy.occClassical pat σ : ℂ)) * charP m ξ σ

/-- Positions with limits `y`: decreasing, between `1` and `n`, with `m n i / n → y i`. -/
structure PosSeq {r : ℕ} (y : Fin r → ℝ) (m : ℕ → Fin r → ℕ) : Prop where
  anti : ∀ᶠ n in atTop, StrictAnti (m n)
  pos : ∀ᶠ n in atTop, ∀ i, 1 ≤ m n i
  lt : ∀ᶠ n in atTop, ∀ i, m n i < n
  lim : ∀ i, Tendsto (fun n => (m n i : ℝ) / n) atTop (nhds (y i))

/-- The normalized Fourier coefficients of `c` converge to `v`. -/
def HasLim {k r : ℕ} (c : Equiv.Perm (Fin k) → ℂ) (m : ℕ → Fin r → ℕ) (ξ : Fin r → ℤ) (v : ℂ) :
    Prop :=
  Tendsto (fun n : ℕ => (n : ℂ) ^ ((r : ℤ) - k) * Fhat n c (m n) ξ) atTop (nhds v)

end LehmerLim
