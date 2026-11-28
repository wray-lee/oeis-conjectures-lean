import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# OEIS A001110: an odd-indexed square triangular number that is abundant

A001110 lists the square triangular numbers, with the formula `a(n) = A001109(n)^2`, where
A001109 is given by `s 0 = 0`, `s 1 = 1`, `s (n+2) = 6 s (n+1) - s n`.

Two comments in A001110:
* Ivan N. Ianakiev, Sep 30 2014: "I conjecture that for n=2k+1 a(n) is deficient
  [true for k up to 43 incl.]."
* Muniru A Asiru, Apr 13 2016: "The conjecture is true for all k > 0 because: For n=2k+1, k > 0,
  a(n) is odd. If a(n) is a prime number, it is deficient; otherwise a(n) has one or two distinct
  prime factors and is therefore deficient again."

* Scott M. Foltz, Nov 16 2026: Asiru's argument does not cover all odd n (a(9) has four distinct
  prime factors); the conjecture "remains open" beyond odd n <= 121.

The conjecture is false: `a N` is abundant for the odd index `N = 77224455` below (25 distinct
prime factors are used in the certificate). `N` is not claimed to be the least such index.

Proof: `s` is a divisibility sequence (`s m ∣ s (m * k)`). For each listed prime `p` with listed
`z`, `p ∣ s z` and `z ∣ N` are checked by `decide`, so `p ^ 2 ∣ a N`. The squares are pairwise
coprime, so their product `D` divides `a N`. `σ` is multiplicative, so `σ D = ∏ (1 + p + p ^ 2)`,
and `2 * D < σ D` is a numeral check. Mathlib's `Nat.Abundant.of_dvd` then shows `a N` is
abundant.
-/

namespace A001110

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A001109 over `ℤ` (used for the algebra). -/
def sZ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * sZ (n + 1) - sZ n

/-- A001109 over `ℕ`: `s 0 = 0`, `s 1 = 1`, `s (n+2) = 6 s (n+1) - s n`. -/
def s : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * s (n + 1) - s n

/-- A001110: `a n = A001109(n) ^ 2`. -/
def a (n : ℕ) : ℕ := s n ^ 2

theorem s_cast_mono : ∀ n, (s n : ℤ) = sZ n ∧ s n ≤ s (n + 1)
  | 0 => by simp [s, sZ]
  | 1 => by norm_num [s, sZ]
  | n + 2 => by
    obtain ⟨h0, h01⟩ := s_cast_mono n
    obtain ⟨h1, h12⟩ := s_cast_mono (n + 1)
    have e2 : s (n + 2) = 6 * s (n + 1) - s n := rfl
    have e3 : s (n + 3) = 6 * s (n + 2) - s (n + 1) := rfl
    have ez : sZ (n + 2) = 6 * sZ (n + 1) - sZ n := rfl
    refine ⟨?_, ?_⟩
    · rw [e2, Nat.cast_sub (by omega), ez, ← h0, ← h1]; push_cast; ring
    · rw [e3]; omega

theorem s_cast (n : ℕ) : (s n : ℤ) = sZ n := (s_cast_mono n).1

theorem one_le_s {n : ℕ} (hn : 1 ≤ n) : 1 ≤ s n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [s]
    · exact (ih hk).trans (s_cast_mono k).2

/-- Addition formula `s (m + n + 1) = s (m + 1) s (n + 1) - s m s n` (over `ℤ`). -/
theorem add_formula (m : ℕ) : ∀ n, sZ (m + n + 1) = sZ (m + 1) * sZ (n + 1) - sZ m * sZ n
  | 0 => by simp [sZ]
  | 1 => by
    have : sZ (m + 1 + 1) = 6 * sZ (m + 1) - sZ m := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at this ⊢
    rw [this]; simp [sZ]; ring
  | n + 2 => by
    have h1 := add_formula m (n + 1)
    have h0 := add_formula m n
    have e1 : sZ (m + (n + 2) + 1) = 6 * sZ (m + (n + 1) + 1) - sZ (m + n + 1) := by
      rw [show m + (n + 2) + 1 = (m + n + 1) + 2 by omega,
        show m + (n + 1) + 1 = (m + n + 1) + 1 by omega]; rfl
    have e2 : sZ (n + 2 + 1) = 6 * sZ (n + 1 + 1) - sZ (n + 1) := rfl
    rw [e1, h1, h0, e2]
    simp only [show sZ (n + 2) = 6 * sZ (n + 1) - sZ n from rfl]
    ring

/-- `s` is a divisibility sequence. -/
theorem sZ_dvd_mul (m : ℕ) : ∀ k, sZ m ∣ sZ (m * k)
  | 0 => by simp [sZ]
  | k + 1 => by
    rcases m with _ | m'
    · simp
    · have h := add_formula ((m' + 1) * k) m'
      rw [show (m' + 1) * (k + 1) = (m' + 1) * k + m' + 1 by ring, h]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (sZ_dvd_mul (m' + 1) k) _)

theorem s_dvd_of_dvd {m n : ℕ} (h : m ∣ n) : s m ∣ s n := by
  obtain ⟨k, rfl⟩ := h
  have := sZ_dvd_mul m k
  rw [← s_cast, ← s_cast] at this
  exact Int.natCast_dvd_natCast.mp this

/-- `decide`-able check that every element is coprime to the product of the later ones. -/
def coprimeChain : List ℕ → Bool
  | [] => true
  | x :: t => Nat.gcd x t.prod == 1 && coprimeChain t

theorem prod_dvd_of_chain {z : ℕ} : ∀ l : List ℕ, coprimeChain l = true → (∀ x ∈ l, x ∣ z) →
    l.prod ∣ z
  | [], _, _ => by simp
  | x :: t, h, hd => by
    simp only [coprimeChain, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.prod_cons]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x (by simp))
      (prod_dvd_of_chain t h.2 fun y hy => hd y (by simp [hy]))

theorem sigma_prod_of_chain : ∀ l : List ℕ, coprimeChain l = true →
    σ 1 l.prod = (l.map (σ 1)).prod
  | [], _ => by simp
  | x :: t, h => by
    simp only [coprimeChain, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime h.1, sigma_prod_of_chain t h.2]
    simp

theorem sigma_sq_prime {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ]

/-! ## The certificate -/

/-- The odd index. -/
def N : ℕ := 77224455

/-- Pairs `(p, z)`: `p` prime, `p ∣ s z`, `z ∣ N`. -/
def PZ : List (ℕ × ℕ) :=
  [(5, 3), (7, 3), (29, 5), (41, 5), (13, 7), (239, 7), (197, 9), (199, 9), (23, 11), (353, 11),
   (5741, 11), (31, 15), (269, 15), (103, 17), (137, 17), (8297, 17), (15607, 17), (37, 19),
   (179057, 19), (4663, 21), (45697, 21), (47, 23), (229, 23), (53, 27), (146449, 27)]

theorem PZ_prime : ∀ q ∈ PZ, q.1.Prime := by
  intro q hq
  simp only [PZ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem PZ_check : (PZ.all fun q => s q.2 % q.1 == 0 && N % q.2 == 0) = true := by decide +kernel

theorem chain_ok : coprimeChain (PZ.map fun q => q.1 ^ 2) = true := by decide +kernel

theorem bound_ok :
    2 * (PZ.map fun q => q.1 ^ 2).prod < (PZ.map fun q => 1 + q.1 + q.1 ^ 2).prod := by
  decide +kernel

theorem N_odd : N % 2 = 1 := by decide

theorem D_dvd : (PZ.map fun q => q.1 ^ 2).prod ∣ a N := by
  apply prod_dvd_of_chain _ chain_ok
  intro x hx
  rw [a]
  simp only [List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hc := List.all_eq_true.mp PZ_check q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hp : q.1 ∣ s q.2 := Nat.dvd_of_mod_eq_zero hc.1
  have hz : q.2 ∣ N := Nat.dvd_of_mod_eq_zero hc.2
  exact pow_dvd_pow_of_dvd (hp.trans (s_dvd_of_dvd hz)) 2

theorem D_abundant : Nat.Abundant (PZ.map fun q => q.1 ^ 2).prod := by
  rw [Nat.abundant_iff_sum_divisors, ← sigma_one_apply, sigma_prod_of_chain _ chain_ok]
  have : ((PZ.map fun q => q.1 ^ 2).map (σ 1)) = PZ.map fun q => 1 + q.1 + q.1 ^ 2 := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq => by simpa using sigma_sq_prime (PZ_prime q hq)
  rw [this]; exact bound_ok

theorem a_N_ne_zero : a N ≠ 0 := by
  rw [a]
  exact pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp (one_le_s (by decide)))

/-- `a N` (with `N` odd) is abundant. -/
theorem a_N_abundant : Nat.Abundant (a N) := D_abundant.of_dvd D_dvd a_N_ne_zero

/-- Ianakiev's conjecture "a(2k+1) is deficient" is false. -/
theorem not_conjecture : ¬ ∀ k, Nat.Deficient (a (2 * k + 1)) := by
  intro h
  have hk : 2 * (N / 2) + 1 = N := by have := N_odd; omega
  have hd := h (N / 2)
  rw [hk] at hd
  exact ((Nat.deficient_iff_not_abundant_and_not_perfect a_N_ne_zero).mp hd).1 a_N_abundant

end A001110

#print axioms A001110.a_N_abundant
#print axioms A001110.not_conjecture
