/-
OEIS A045590 (numbers k dividing 5^k + 4^k): Robert Israel asked in 2025 whether
1 is the only term not divisible by 3. It is.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

namespace A045590

/-- If `a`, `b` are coprime and `k > 1` divides `a ^ k + b ^ k`, then the least prime
factor of `k` divides `a + b`. -/
theorem minFac_dvd_add {a b k : ℕ} (hab : Nat.Coprime a b) (hk : 1 < k)
    (h : k ∣ a ^ k + b ^ k) : k.minFac ∣ a + b := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have : Fact k.minFac.Prime := ⟨hp⟩
  have h0 : (a : ZMod k.minFac) ^ k + (b : ZMod k.minFac) ^ k = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 ((Nat.minFac_dvd k).trans h)
    exact_mod_cast this
  have hk0 : k ≠ 0 := by omega
  have hb : (b : ZMod k.minFac) ≠ 0 := by
    intro hb
    rw [hb, zero_pow hk0, add_zero] at h0
    have ha := pow_eq_zero_iff hk0 |>.1 h0
    rw [ZMod.natCast_eq_zero_iff] at ha hb
    exact hp.not_dvd_one (hab ▸ Nat.dvd_gcd ha hb)
  have ha : (a : ZMod k.minFac) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hk0, zero_add] at h0
    exact hb (pow_eq_zero_iff hk0 |>.1 h0)
  set r : ZMod k.minFac := a / b with hr
  have hr0 : r ≠ 0 := div_ne_zero ha hb
  have hrk : r ^ k = -1 := by
    rw [hr, div_pow, div_eq_iff (pow_ne_zero _ hb)]
    linear_combination h0
  have h1 : orderOf r ∣ 2 * k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hrk, neg_one_sq]
  have h2 : orderOf r ∣ k.minFac - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr0)
  have hco : Nat.Coprime (orderOf r) k := by
    apply Nat.coprime_of_dvd
    intro q hq hqo hqk
    have h3 : q ≤ k.minFac - 1 :=
      Nat.le_of_dvd (by have := hp.two_le; omega) (hqo.trans h2)
    have h4 : k.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqk
    have := hp.two_le
    omega
  have h5 : r ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (hco.dvd_of_dvd_mul_right h1)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  rcases sq_eq_one_iff.1 h5 with h | h
  · have he : (a : ZMod k.minFac) = b := (div_eq_one_iff_eq hb).1 h
    rw [he, ← two_mul, mul_eq_zero, pow_eq_zero_iff hk0, or_iff_left hb] at h0
    rw [he, ← two_mul, h0, zero_mul]
  · rw [hr, div_eq_iff hb, neg_one_mul] at h
    rw [h, neg_add_cancel]

/-- If moreover `a + b` is a power of a prime `q`, then `q` divides `k`. -/
theorem prime_dvd_of_add_eq_pow {a b k q m : ℕ} (hab : Nat.Coprime a b) (hq : q.Prime)
    (habq : a + b = q ^ m) (hk : 1 < k) (h : k ∣ a ^ k + b ^ k) : q ∣ k := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have h1 := hp.dvd_of_dvd_pow (habq ▸ minFac_dvd_add hab hk h)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h1 ▸ Nat.minFac_dvd k

/-- Every term of A045590 greater than 1 is divisible by 3. -/
theorem three_dvd {k : ℕ} (hk : 1 < k) (h : k ∣ 5 ^ k + 4 ^ k) : 3 ∣ k :=
  prime_dvd_of_add_eq_pow (m := 2) (by decide) Nat.prime_three (by norm_num) hk h

end A045590
