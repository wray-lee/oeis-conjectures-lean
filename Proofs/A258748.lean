import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# OEIS A258748: a term not divisible by 24

A258748 lists the numbers `k` such that `σ(k)` divides `Fibonacci(k)`.
Comment by Robert Israel, Jun 09 2015: "It appears that a(n) is divisible by 24 for n > 1."

This is false: `k = 12005000 = 2^3 * 5^4 * 7^4` is a term (`σ(k) = 32813715`), and `24 ∤ k`
(indeed `3 ∤ k`).

Proof: `σ` is multiplicative, so `σ(k) = 15 * 781 * 2801`. For `F(k) mod σ(k)` we compute
`(F(n), F(n+1))` in `ZMod m` by binary fast doubling (`fib_two_mul`, `fib_two_mul_add_one`),
proved correct for all `n < 2^f`, and evaluate it for `n = k` with `decide`.
-/

namespace A258748

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `(F(n), F(n+1))` in `ZMod m` by fast doubling, with fuel `f` (valid for `n < 2^f`). -/
def fp (m : ℕ) : ℕ → ℕ → ZMod m × ZMod m
  | 0, _ => (0, 1)
  | f + 1, n =>
    let p := fp m f (n / 2)
    let c := p.1 * (2 * p.2 - p.1)
    let d := p.1 ^ 2 + p.2 ^ 2
    if n % 2 = 0 then (c, d) else (d, c + d)

theorem fib_two_mul_cast {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.fib (2 * n) : R) = Nat.fib n * (2 * Nat.fib (n + 1) - Nat.fib n) := by
  rw [Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub, Nat.cast_mul, Nat.cast_ofNat]
  have := Nat.fib_le_fib_succ (n := n)
  omega

theorem fp_spec (m : ℕ) : ∀ f n, n < 2 ^ f →
    fp m f n = ((Nat.fib n : ZMod m), (Nat.fib (n + 1) : ZMod m))
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [fp]
  | f + 1, n, h => by
    have hn2 : n / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have ih := fp_spec m f (n / 2) hn2
    simp only [fp, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hn : n = 2 * (n / 2) := by omega
      simp only [h0, ↓reduceIte]
      rw [hn, Nat.mul_div_cancel_left _ (by norm_num), fib_two_mul_cast,
        Nat.fib_two_mul_add_one]
      push_cast; ring_nf
    · have hn : n = 2 * (n / 2) + 1 := by omega
      simp only [h1, one_ne_zero, ↓reduceIte]
      rw [hn]
      have e : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
      rw [e, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by ring, fib_two_mul_cast,
        Nat.fib_two_mul_add_one]
      have h2 : Nat.fib (n / 2 + 2) = Nat.fib (n / 2) + Nat.fib (n / 2 + 1) := Nat.fib_add_two
      rw [show n / 2 + 1 + 1 = n / 2 + 2 by ring, h2]
      push_cast; ring_nf

/-- The counterexample. -/
def k : ℕ := 12005000

theorem k_eq : k = 2 ^ 3 * 5 ^ 4 * 7 ^ 4 := by norm_num [k]

theorem sigma_k : σ 1 k = 32813715 := by
  have h1 : Nat.Coprime (2 ^ 3 * 5 ^ 4) (7 ^ 4) := by norm_num [Nat.coprime_iff_gcd_eq_one]
  have h2 : Nat.Coprime (2 ^ 3) (5 ^ 4) := by norm_num [Nat.coprime_iff_gcd_eq_one]
  rw [k_eq, isMultiplicative_sigma.map_mul_of_coprime h1,
    isMultiplicative_sigma.map_mul_of_coprime h2,
    sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num),
    sigma_one_apply_prime_pow (by norm_num)]
  simp [Finset.sum_range_succ]

theorem fp_k : (fp 32813715 24 12005000).1 = 0 := by decide +kernel

theorem sigma_dvd_fib : σ 1 k ∣ Nat.fib k := by
  rw [sigma_k, ← ZMod.natCast_eq_zero_iff]
  have := fp_spec 32813715 24 12005000 (by norm_num)
  rw [← fp_k, this]; rfl

theorem not_dvd : ¬ 24 ∣ k := by decide

/-- Robert Israel's observation "a(n) is divisible by 24 for n > 1" is false. -/
theorem not_conjecture : ¬ ∀ n, 1 < n → σ 1 n ∣ Nat.fib n → 24 ∣ n :=
  fun h => not_dvd (h k (by decide) sigma_dvd_fib)

end A258748

#print axioms A258748.not_conjecture
