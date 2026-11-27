import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Cast.Field

/-!
# OEIS A390815: the two conjectures

Source (https://oeis.org/A390815, Claude H. R. Dequatre, 2026-02-17):

* Sequence: "Denominators > 1 of ratio n!/sigma(n)".
* "Conjecture: all terms are prime (verified for n <= 10^5)."
* "Conjecture: for n >= 4 if sigma(n) does not divide n!, then n is a square.
  (verified for n <= 10^5)."

Both follow from the characterization `not_dvd_iff`:
for `n ≥ 1`, `σ(n) ∤ n!` iff `n = 3` or `σ(n)` is prime.
-/

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.sigma

namespace A390815

/-! ### Elementary lemmas -/

lemma le_sigma (n : ℕ) : n ≤ σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

lemma lt_sigma {n : ℕ} (h : 1 < n) : n < σ 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have : 1 ≤ ∑ i ∈ n.properDivisors, i :=
    Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.2 h)
  omega

/-- `a < b ≤ n` with `a > 0` gives `a * b ∣ n!`. -/
lemma mul_dvd_factorial {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hbn : b ≤ n) : a * b ∣ n ! := by
  have h1 : a ∣ (b - 1)! := Nat.dvd_factorial ha (by omega)
  calc a * b ∣ b * (b - 1)! := by rw [mul_comm a b]; exact mul_dvd_mul_left b h1
    _ = b ! := Nat.mul_factorial_pred (by omega)
    _ ∣ n ! := Nat.factorial_dvd_factorial hbn

/-- `σ(p^k) = 1 + p + ... + p^k` is at most `2p^k - 1`, and at most `(3p^k - 1)/2` when `p ≥ 3`. -/
lemma geom_bounds {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (∑ i ∈ range (k + 1), p ^ i) + 1 ≤ 2 * p ^ k ∧
      (3 ≤ p → 2 * (∑ i ∈ range (k + 1), p ^ i) + 1 ≤ 3 * p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    obtain ⟨h1, h2⟩ := ih
    have hp2 := Nat.mul_le_mul_left (p ^ k) hp
    exact ⟨by linarith, fun h3 => by linarith [h2 h3, Nat.mul_le_mul_left (p ^ k) h3]⟩

/-- For odd exponent `2j+1`, `p + 1 ∣ 1 + p + ... + p^(2j+1)`. -/
lemma geom_odd_dvd (p j : ℕ) : p + 1 ∣ ∑ i ∈ range (2 * j + 2), p ^ i := by
  induction j with
  | zero => simp [sum_range_succ, add_comm]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      add_assoc]
    exact dvd_add ih ⟨p ^ (2 * j + 2), by ring⟩

/-! ### Main invariant, proved by induction over coprime factorizations -/

/-- `Good m`: some `s` has `σ(m) ∣ s!`, `s < 2m`, `2s < 3m` for odd `m`, and either `m` is a
prime power, or `m = 6`, or `s ≤ m`. -/
def Good (m : ℕ) : Prop :=
  ∃ s, σ 1 m ∣ s ! ∧ s + 1 ≤ 2 * m ∧ (m % 2 = 1 → 2 * s + 1 ≤ 3 * m) ∧
    ((∃ p k, p.Prime ∧ 0 < k ∧ m = p ^ k) ∨ m = 6 ∨ s ≤ m)

lemma good : ∀ m, 0 < m → Good m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    have hb := geom_bounds hp.two_le k
    rw [← sigma_one_apply_prime_pow hp] at hb
    have hpos : 0 < σ 1 (p ^ k) := by
      have := le_sigma (p ^ k); have := Nat.one_le_pow k p hp.pos; omega
    refine ⟨σ 1 (p ^ k), Nat.dvd_factorial hpos le_rfl, hb.1, fun hodd => hb.2 ?_,
      Or.inl ⟨p, k, hp, hk, rfl⟩⟩
    rcases hp.eq_two_or_odd with h2 | h2
    · subst h2
      rw [show k = (k - 1) + 1 by omega, pow_succ] at hodd
      omega
    · have := hp.two_le; omega
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; exact ⟨1, by simp, by norm_num, by norm_num, Or.inr (Or.inr le_rfl)⟩
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨sa, hda, ha1, ha2, -⟩ := iha (by omega)
    obtain ⟨sb, hdb, hb1, hb2, -⟩ := ihb (by omega)
    refine ⟨sa + sb, ?_, by nlinarith, ?_, ?_⟩
    · rw [isMultiplicative_sigma.map_mul_of_coprime hab]
      exact (mul_dvd_mul hda hdb).trans (Nat.factorial_mul_factorial_dvd_factorial_add sa sb)
    · intro hodd
      have ho : Odd (a * b) := Nat.odd_iff.2 hodd
      rw [Nat.odd_mul] at ho
      have h1 := ha2 (Nat.odd_iff.1 ho.1)
      have h2 := hb2 (Nat.odd_iff.1 ho.2)
      nlinarith
    · right
      rcases (show a = 2 ∨ b = 2 ∨ (3 ≤ a ∧ 3 ≤ b) by omega) with h | h | ⟨h3a, h3b⟩
      · subst h
        have hbo : b % 2 = 1 := Nat.odd_iff.1 ((Nat.coprime_two_left).1 hab)
        have := hb2 hbo
        by_cases hb3 : b = 3
        · left; omega
        · right; omega
      · subst h
        have hao : a % 2 = 1 := Nat.odd_iff.1 ((Nat.coprime_two_right).1 hab)
        have := ha2 hao
        by_cases ha3 : a = 3
        · left; omega
        · right; omega
      · right
        have hne : a ≠ b := by
          rintro rfl
          rw [Nat.coprime_self] at hab
          omega
        rcases (show 4 ≤ a ∨ 4 ≤ b by omega) with h4 | h4
        · nlinarith
        · nlinarith

/-! ### Characterization -/

lemma not_dvd_small (n : ℕ) (hn : 0 < n) (h8 : n < 8) :
    (¬ σ 1 n ∣ n ! ↔ n = 3 ∨ (σ 1 n).Prime) := by
  interval_cases n <;> decide +kernel

/-- For `n ≥ 1`: `σ(n) ∤ n!` iff `n = 3` or `σ(n)` is prime. -/
theorem not_dvd_iff (n : ℕ) (hn : 0 < n) : ¬ σ 1 n ∣ n ! ↔ n = 3 ∨ (σ 1 n).Prime := by
  by_cases h8 : n < 8
  · exact not_dvd_small n hn h8
  push Not at h8
  constructor
  · intro hnd
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hds, hs1, -, hcase⟩ := good n hn
    rcases hcase with ⟨p, k, hpp, -, rfl⟩ | h6 | hsn
    · have hSb := (geom_bounds hpp.two_le k).1
      rw [← sigma_one_apply_prime_pow hpp] at hSb
      set S := σ 1 (p ^ k) with hSdef
      have hS : p ^ k < S := lt_sigma (by omega)
      have hmin := Nat.minFac_prime (show S ≠ 1 by omega)
      have hsq : S.minFac ^ 2 ≤ S := Nat.minFac_sq_le_self (by omega) hcon.2
      obtain ⟨b, hb⟩ := Nat.minFac_dvd S
      set a := S.minFac
      have ha2 := hmin.two_le
      have hab : a ≤ b := by nlinarith
      have hbn : b < p ^ k := by nlinarith [Nat.mul_le_mul_right b ha2]
      apply hnd
      rw [hb]
      rcases hab.lt_or_eq with hlt | heq
      · exact mul_dvd_factorial (by omega) hlt hbn.le
      · subst heq
        have h2a : 2 * a ≤ p ^ k := by
          by_contra hc
          have h' : p ^ k + 1 ≤ 2 * a := by omega
          have := Nat.mul_le_mul h' h'
          nlinarith
        exact (mul_dvd_mul_left a (dvd_mul_left a 2)).trans
          (mul_dvd_factorial (by omega) (by omega) h2a)
    · omega
    · exact hnd (hds.trans (Nat.factorial_dvd_factorial hsn))
  · rintro (h3 | hpr)
    · omega
    · intro hd
      have := hpr.dvd_factorial.1 hd
      have := lt_sigma (show 1 < n by omega)
      omega

/-- If `σ(n)` is prime then `n = 2` or `n` is a perfect square. -/
theorem sq_of_sigma_prime (n : ℕ) (hn : 0 < n) (hp : (σ 1 n).Prime) : n = 2 ∨ IsSquare n := by
  have hn1 : 1 < n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    simp at hp
    exact Nat.not_prime_one hp
  obtain ⟨s, hds, -, -, hcase⟩ := good n hn
  rcases hcase with ⟨p, k, hpp, hk, rfl⟩ | h6 | hsn
  · rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · right; exact ⟨p ^ j, by rw [hj, pow_add]⟩
    · have hdvd : p + 1 ∣ σ 1 (p ^ k) := by
        rw [sigma_one_apply_prime_pow hpp, hj, show 2 * j + 1 + 1 = 2 * j + 2 by ring]
        exact geom_odd_dvd p j
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
      · have := hpp.two_le; omega
      · have hlt := lt_sigma hn1
        rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
        · rw [pow_one] at h hlt hp ⊢
          rcases hpp.eq_two_or_odd with h2 | h2
          · left; exact h2
          · have he : Even (σ 1 p) := by rw [← h]; exact Nat.even_add_one.2 (by
              rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.2 h2)
            have := (hp.even_iff).1 he
            have := hpp.two_le
            omega
        · have : p < p ^ k := by
            calc p = p ^ 1 := (pow_one p).symm
              _ < p ^ k := Nat.pow_lt_pow_right hpp.one_lt (by omega)
          omega
  · subst h6
    exact absurd hp (by decide +kernel)
  · have := hp.dvd_factorial.1 (hds.trans (Nat.factorial_dvd_factorial hsn))
    have := lt_sigma hn1
    omega

/-! ### The two conjectures of A390815 -/

/-- Conjecture 1: every denominator `> 1` of `n!/σ(n)` is prime. -/
theorem terms_prime (n : ℕ) (h : 1 < ((n ! : ℚ) / (σ 1 n : ℚ)).den) :
    ((n ! : ℚ) / (σ 1 n : ℚ)).den.Prime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  have hσ : 0 < σ 1 n := lt_of_lt_of_le hn (le_sigma n)
  by_cases hd : σ 1 n ∣ (n !)
  · exfalso
    rw [← Nat.cast_div hd (by exact_mod_cast hσ.ne'), Rat.den_natCast] at h
    exact lt_irrefl 1 h
  rcases (not_dvd_iff n hn).1 hd with rfl | hpr
  · decide +kernel
  · have hcop : Nat.Coprime (n !) (σ 1 n) := ((Nat.Prime.coprime_iff_not_dvd hpr).2 hd).symm
    have key := Rat.den_div_eq_of_coprime (a := (n ! : ℤ)) (b := (σ 1 n : ℤ))
      (by exact_mod_cast hσ) (by simpa using hcop)
    have : ((n ! : ℚ) / (σ 1 n : ℚ)).den = σ 1 n := by
      simp only [Int.cast_natCast] at key; omega
    rw [this]; exact hpr

/-- Conjecture 2: for `n ≥ 4`, if `σ(n) ∤ n!` then `n` is a square. -/
theorem square_of_not_dvd (n : ℕ) (hn : 4 ≤ n) (h : ¬ σ 1 n ∣ n !) : IsSquare n := by
  rcases (not_dvd_iff n (by omega)).1 h with h3 | hpr
  · omega
  · rcases sq_of_sigma_prime n (by omega) hpr with h2 | hsq
    · omega
    · exact hsq

end A390815
