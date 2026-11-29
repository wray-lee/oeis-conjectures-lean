import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# OEIS A230032: a term not divisible by 6

A230032 lists the numbers `n` with `phi(sigma(n)) + sigma(phi(n)) < n`. The entry asks:
"Is it true that 6 divides each term of the sequence?"

No: `n = 3569485918 = 2 * p` with `p = 1784742959` a safe prime (`(p - 1)/2 = 892371479` is prime) and
`p + 1 = 2^4 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23`. Then `sigma(n) = 3 (p + 1)`, `phi(sigma(n)) = 875888640`,
`phi(n) = p - 1`, `sigma(phi(n)) = 3 (q + 1) = 2677114440`, and the sum `3553003080` is less than `n`,
while `3 ∤ n`.
-/

namespace A230032

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def p : ℕ := 1784742959
def q : ℕ := 892371479
def n : ℕ := 3569485918

set_option maxRecDepth 100000 in
theorem p_prime : p.Prime := by norm_num [p]
set_option maxRecDepth 100000 in
theorem q_prime : q.Prime := by norm_num [q]

theorem sigma_prime {r : ℕ} (hr : r.Prime) : σ 1 r = r + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hr.divisors, Finset.sum_pair (Ne.symm hr.ne_one)]
  ring

theorem sigma_two_mul_prime {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : σ 1 (2 * r) = 3 * (r + 1) := by
  have hc : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm h2)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime Nat.prime_two, sigma_prime hr]

theorem totient_two_mul_prime {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : Nat.totient (2 * r) = r - 1 := by
  have hc : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm h2)
  rw [Nat.totient_mul hc, Nat.totient_prime Nat.prime_two, Nat.totient_prime hr]
  simp

theorem sigma_n : σ 1 n = 5354228880 := by
  rw [show n = 2 * p by norm_num [n, p], sigma_two_mul_prime p_prime (by norm_num [p])]
  norm_num [p]

theorem phi_sigma_n : Nat.totient (σ 1 n) = 875888640 := by
  rw [sigma_n]
  have e : (5354228880 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 * 7 * 11 * 13 * 17 * 19 * 23 := by norm_num
  rw [e]
  rw [Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]), Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]),
    Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]), Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]),
    Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]), Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]),
    Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]), Nat.totient_mul (by norm_num [Nat.coprime_iff_gcd_eq_one]),
    Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]
  norm_num

theorem phi_n : Nat.totient n = 2 * q := by
  rw [show n = 2 * p by norm_num [n, p], totient_two_mul_prime p_prime (by norm_num [p])]
  norm_num [p, q]

theorem sigma_phi_n : σ 1 (Nat.totient n) = 2677114440 := by
  rw [phi_n, sigma_two_mul_prime q_prime (by norm_num [q])]
  norm_num [q]

theorem n_mem : Nat.totient (σ 1 n) + σ 1 (Nat.totient n) < n := by
  rw [phi_sigma_n, sigma_phi_n]; norm_num [n]

theorem not_dvd : ¬ 6 ∣ n := by norm_num [n]

/-- The answer to "Is it true that 6 divides each term of the sequence?" is no. -/
theorem not_all_div_six : ¬ ∀ m, Nat.totient (σ 1 m) + σ 1 (Nat.totient m) < m → 6 ∣ m :=
  fun h => not_dvd (h n n_mem)

end A230032

#print axioms A230032.not_all_div_six
