import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Meštrović, *On a Congruence Modulo n^3 Involving Two Consecutive Sums of Powers*,
J. Integer Seq. 17 (2014), Article 14.8.4, Conjecture 19 (label `c2.17` in the arXiv source)

With `S_k(n) = 1^k + 2^k + ... + (n-1)^k` (the definition in the body of the article; the
abstract's `1^k + ... + n^k` is a typo), the congruence
`∑_{i=0}^k (1 + n(k+1-i)) C(2k+2, 2i) S_{2i}(n) ≡ -1 (mod n^3)`
holds for all `k ≥ 1` and even `n ≥ 2` (`conjecture`, the open case).
For odd `n` it is already in the article (Proposition 17 with Remark 18); `congr_all` merges
both cases for all `n ≥ 1` (`n = 1` is the trivial congruence modulo 1, and the article only
defines `S_k(n)` for `n ≥ 2`). Since `(k+1-i) C(2k+2, 2i) = (k+1) C(2k+1, 2i)`, the sum in the
article's second congruence (2.16) is the same sum, so its halved form holds too (`congr_216`).

Proof: the telescoping identity `∑_{i ≤ 2k+1} C(2k+2, i) S_i(n) = n^{2k+2} - 1` gives
`2X + 2 = 2n^{2k+2} - ∑_i C(2k+2, 2i+1) D_i` with `D_i = 2S_{2i+1} - (2i+1) n S_{2i}`.
Pairing `j` with `n - j` gives `D_i ≡ -C(2i+1, 2) n^2 S_{2i-1} (mod n^3)` and `n ∣ 2 S_{2i-1}`,
and `(k+1) C(2k+1, 2i) i` is even (Lucas's theorem modulo 2), so `2n^3 ∣ C(2k+2, 2i+1) D_i`.
The article's Proposition 17 already gives `2X + 2 ≡ 0 (mod n^3)`; the new ingredient for even
`n` is this 2-adic step (for odd `i`, `4 ∣ C(2k+2, 2i+1)`).
-/

namespace JIS1484

open Finset

/-- `S k n = 1^k + 2^k + ... + (n-1)^k`. -/
def S (k n : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 n, j ^ k

lemma S_cast (k n : ℕ) : (S k n : ℤ) = ∑ j ∈ Ico 1 n, (j : ℤ) ^ k := by simp [S]

/-- `∑_{i ≤ m} C(m+1, i) S_i(n) = n^{m+1} - 1`. -/
lemma power_sum_id (m n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range (m + 1), ((m + 1).choose i : ℤ) * S i n = (n : ℤ) ^ (m + 1) - 1 := by
  simp_rw [S_cast, mul_sum]
  rw [sum_comm]
  have hj : ∀ j : ℤ, ∑ i ∈ range (m + 1), ((m + 1).choose i : ℤ) * j ^ i = (j + 1) ^ (m + 1) - j ^ (m + 1) := by
    intro j
    rw [add_pow, sum_range_succ _ (m + 1)]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [hj]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    push_cast; ring

/-- Sum over `range (2(k+1))` split into even and odd indices. -/
lemma sum_even_odd (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range (2 * k + 2), f i = ∑ i ∈ range (k + 1), (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := k + 1)]
    ring_nf

/-- `(a + x)^(m+2) ≡ x^(m+2) + (m+2) a x^(m+1) + C(m+2, 2) a^2 x^m (mod a^3)`. -/
lemma expand3 (a x : ℤ) (m : ℕ) :
    a ^ 3 ∣ (a + x) ^ (m + 2) -
      (x ^ (m + 2) + (m + 2 : ℕ) * a * x ^ (m + 1) + ((m + 2).choose 2 : ℤ) * a ^ 2 * x ^ m) := by
  rw [add_pow, sum_range_succ', sum_range_succ', sum_range_succ']
  have e : ∑ l ∈ range m, a ^ (l + 1 + 1 + 1) * x ^ (m + 2 - (l + 1 + 1 + 1)) *
      ((m + 2).choose (l + 1 + 1 + 1) : ℤ) =
      a ^ 3 * ∑ l ∈ range m, a ^ l * x ^ (m + 2 - (l + 1 + 1 + 1)) *
        ((m + 2).choose (l + 1 + 1 + 1) : ℤ) := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  rw [e]
  refine ⟨∑ l ∈ range m, a ^ l * x ^ (m + 2 - (l + 1 + 1 + 1)) *
    ((m + 2).choose (l + 1 + 1 + 1) : ℤ), ?_⟩
  simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, pow_one, Nat.choose_one_right, show m + 2 - (1 + 1) = m by omega,
    show m + 2 - 1 = m + 1 by omega]
  push_cast; ring

lemma reflect (n e : ℕ) :
    ∑ j ∈ Ico 1 n, ((n : ℤ) + -(j : ℤ)) ^ e = ∑ j ∈ Ico 1 n, (j : ℤ) ^ e := by
  have h := sum_Ico_reflect (fun j => ((j : ℕ) : ℤ) ^ e) 1 (show n ≤ n + 1 by omega)
  simp only [show n + 1 - n = 1 by omega, Nat.add_sub_cancel] at h
  rw [← h]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Ico] at hj
  rw [Nat.cast_sub (by omega)]; ring

/-- Pairing modulo `n^3`: `2 S_{2i+3} - (2i+3) n S_{2i+2} + C(2i+3, 2) n^2 S_{2i+1} ≡ 0`. -/
lemma pair3 (n i : ℕ) :
    (n : ℤ) ^ 3 ∣ 2 * (S (2 * i + 3) n : ℤ) - (2 * i + 3 : ℕ) * n * S (2 * i + 2) n +
      ((2 * i + 3).choose 2 : ℤ) * n ^ 2 * S (2 * i + 1) n := by
  have h : ∀ j : ℤ, (n : ℤ) ^ 3 ∣ ((n : ℤ) + -j) ^ (2 * i + 3) + j ^ (2 * i + 3) -
      (2 * i + 3 : ℕ) * n * j ^ (2 * i + 2) + ((2 * i + 3).choose 2 : ℤ) * n ^ 2 * j ^ (2 * i + 1) := by
    intro j
    have := expand3 (n : ℤ) (-j) (2 * i + 1)
    have o3 : (-j) ^ (2 * i + 1 + 2) = -j ^ (2 * i + 3) := by
      rw [show 2 * i + 1 + 2 = 2 * i + 3 by ring]; exact Odd.neg_pow ⟨i + 1, by ring⟩ _
    have o2 : (-j) ^ (2 * i + 1 + 1) = j ^ (2 * i + 2) := by
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring]; exact Even.neg_pow ⟨i + 1, by ring⟩ _
    have o1 : (-j) ^ (2 * i + 1) = -j ^ (2 * i + 1) := Odd.neg_pow ⟨i, rfl⟩ _
    rw [o3, o2, o1, show 2 * i + 1 + 2 = 2 * i + 3 by ring] at this
    convert this using 1; ring
  have hs := dvd_sum fun j (_ : j ∈ Ico 1 n) => h j
  convert hs using 1
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, reflect, S_cast]
  ring

/-- Pairing modulo `n`: `n ∣ 2 S_{2i+1}`. -/
lemma pair1 (n i : ℕ) : (n : ℤ) ∣ 2 * (S (2 * i + 1) n : ℤ) := by
  have h : ∀ j : ℤ, (n : ℤ) ∣ ((n : ℤ) + -j) ^ (2 * i + 1) + j ^ (2 * i + 1) := by
    intro j
    have := sub_dvd_pow_sub_pow ((n : ℤ) + -j) (-j) (2 * i + 1)
    rw [Odd.neg_pow ⟨i, rfl⟩, show (n : ℤ) + -j - -j = n by ring] at this
    simpa [sub_neg_eq_add] using this
  have hs := dvd_sum fun j (_ : j ∈ Ico 1 n) => h j
  convert hs using 1
  rw [sum_add_distrib, reflect, S_cast]; ring

/-- `(k+1) C(2k+1, 2i) i` is even. -/
lemma even_factor (k i : ℕ) : 2 ∣ (k + 1) * (2 * k + 1).choose (2 * i) * i := by
  rcases Nat.even_or_odd i with ⟨r, hr⟩ | hi
  · exact Dvd.dvd.mul_left ⟨r, by omega⟩ _
  rcases Nat.even_or_odd k with ⟨s, hs⟩ | hk
  · -- k even, i odd: C(2k+1, 2i) ≡ C(k, i) (mod 2), and C(k, i) is even
    apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_left
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k + 1) (k := 2 * i)
      (p := 2)
    rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * i) % 2 = 0 by omega,
      show (2 * k + 1) / 2 = k by omega, show 2 * i / 2 = i by omega, Nat.choose_zero_right,
      one_mul] at hl
    rw [Nat.dvd_iff_mod_eq_zero, hl]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by obtain ⟨t, ht⟩ := hi; omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e := Nat.add_one_mul_choose_eq k' i'
    have h2 : 2 ∣ (k' + 1).choose (i' + 1) * (i' + 1) := by rw [← e]; exact ⟨s * k'.choose i', by rw [hs]; ring⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
    · exact Nat.dvd_iff_mod_eq_zero.1 h
    · exfalso; obtain ⟨t, ht⟩ := hi; omega
  · obtain ⟨t, ht⟩ := hk
    have : 2 ∣ k + 1 := ⟨t + 1, by rw [ht]; ring⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this _) _

lemma choose_two_odd (i : ℕ) : (2 * i + 1).choose 2 = i * (2 * i + 1) := by
  rw [Nat.choose_two_right, show 2 * i + 1 - 1 = 2 * i by omega,
    show (2 * i + 1) * (2 * i) = 2 * (i * (2 * i + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]

/-- `2 n^3 ∣ C(2k+2, 2i+1) D_i` for `i ≥ 1`. -/
lemma term_dvd (n k i : ℕ) (hi : 1 ≤ i) :
    2 * (n : ℤ) ^ 3 ∣ ((2 * k + 2).choose (2 * i + 1) : ℤ) *
      (2 * (S (2 * i + 1) n : ℤ) - (2 * i + 1 : ℕ) * n * S (2 * i) n) := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨t, ht⟩ := pair3 n i
  obtain ⟨s', hs'⟩ := pair1 n i
  obtain ⟨w, hw⟩ := even_factor k (i + 1)
  have hcc := Nat.add_one_mul_choose_eq (2 * k + 1) (2 * (i + 1))
  have hc2 := choose_two_odd (i + 1)
  have hcev : 2 ∣ (2 * k + 2).choose (2 * (i + 1) + 1) := by
    have : 2 ∣ (2 * k + 2).choose (2 * (i + 1) + 1) * (2 * (i + 1) + 1) := by
      rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, ← hcc]; exact ⟨(k + 1) * (2 * k + 1).choose (2 * (i + 1)), by ring⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
    · exact h
    · exfalso; omega
  obtain ⟨c', hc'⟩ := hcev
  refine ⟨c' * t - w * s', ?_⟩
  simp only [show 2 * (i + 1) = 2 * i + 2 by ring]
    at hcc hc2 hc' hw ⊢
  have hcc' : (((2 * k + 2).choose (2 * i + 3) : ℕ) : ℤ) * (2 * i + 3) =
      (2 * k + 2) * ((2 * k + 1).choose (2 * i + 2) : ℤ) := by
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring]; exact_mod_cast hcc.symm
  have hc2' : (((2 * i + 3).choose 2 : ℕ) : ℤ) = (i + 1) * (2 * i + 3) := by
    rw [hc2]; push_cast; ring
  have hw' : ((k + 1 : ℕ) : ℤ) * ((2 * k + 1).choose (2 * i + 2) : ℤ) * ((i + 1 : ℕ) : ℤ) =
      2 * w := by exact_mod_cast hw
  have hc'' : (((2 * k + 2).choose (2 * i + 3) : ℕ) : ℤ) = 2 * c' := by exact_mod_cast hc'
  push_cast at ht hw' hs' ⊢
  rw [hc2'] at ht
  linear_combination ((2 * k + 2).choose (2 * i + 3) : ℤ) * ht + (n : ℤ) ^ 3 * t * hc''
    - (i + 1) * (n : ℤ) ^ 2 * (S (2 * i + 1) n : ℤ) * hcc'
    - 2 * (n : ℤ) ^ 2 * (S (2 * i + 1) n : ℤ) * hw' - 2 * w * (n : ℤ) ^ 2 * hs'

/-- The congruence holds for every `n ≥ 1`. -/
theorem congr_all (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (k + 1),
      (((1 + n * (k + 1 - i)) * Nat.choose (2 * k + 2) (2 * i) * S (2 * i) n : ℕ) : ℤ)) ≡ -1
      [ZMOD (n : ℤ) ^ 3] := by
  set X : ℤ := ∑ i ∈ Finset.range (k + 1),
      (((1 + n * (k + 1 - i)) * Nat.choose (2 * k + 2) (2 * i) * S (2 * i) n : ℕ) : ℤ)
  have hid := power_sum_id (2 * k + 1) n hn
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, sum_even_odd] at hid
  -- 2X + 2 = 2 n^{2k+2} - ∑ c_i D_i
  set D : ℕ → ℤ := fun i => ((2 * k + 2).choose (2 * i + 1) : ℤ) *
      (2 * (S (2 * i + 1) n : ℤ) - (2 * i + 1 : ℕ) * n * S (2 * i) n)
  have hkey : 2 * X + 2 = 2 * (n : ℤ) ^ (2 * k + 2) - ∑ i ∈ range (k + 1), D i := by
    have : 2 * X + ∑ i ∈ range (k + 1), D i = 2 * ∑ i ∈ range (k + 1),
        (((2 * k + 2).choose (2 * i) : ℕ) * (S (2 * i) n : ℤ) +
          ((2 * k + 2).choose (2 * i + 1) : ℕ) * S (2 * i + 1) n) := by
      simp only [X, D, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hr := Nat.choose_succ_right_eq (2 * k + 2) (2 * i)
      have hr' : ((2 * k + 2).choose (2 * i + 1) : ℤ) * (2 * i + 1) =
          ((2 * k + 2).choose (2 * i) : ℤ) * (2 * k + 2 - 2 * i) := by
        rw [show (2 * k + 2 : ℤ) - 2 * i = ((2 * k + 2 - 2 * i : ℕ) : ℤ) by push_cast [Nat.cast_sub (show 2 * i ≤ 2 * k + 2 by omega)]; ring]
        exact_mod_cast hr
      push_cast [Nat.cast_sub (show i ≤ k + 1 by omega)]
      linear_combination -(n : ℤ) * (S (2 * i) n : ℤ) * hr'
    rw [hid] at this; linarith
  have hD0 : D 0 = 0 := by
    have g1 : (∑ j ∈ Ico 1 n, j) * 2 = n * (n - 1) := by
      have g := sum_range_id_mul_two n
      rwa [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n), zero_add] at g
    have hS1 : (S 1 n : ℤ) * 2 = n * (n - 1) := by
      have : ((S 1 n * 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
        rw [show S 1 n = ∑ j ∈ Ico 1 n, j by simp [S], g1]
      push_cast [Nat.cast_sub hn] at this; linarith
    have hS0 : (S 0 n : ℤ) = n - 1 := by
      have : S 0 n = n - 1 := by simp [S]
      rw [this]; push_cast [Nat.cast_sub hn]; ring
    show ((2 * k + 2).choose (2 * 0 + 1) : ℤ) *
      (2 * (S (2 * 0 + 1) n : ℤ) - (2 * 0 + 1 : ℕ) * n * S (2 * 0) n) = 0
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [hS0]; push_cast
    linear_combination ((2 * k + 2).choose 1 : ℤ) * hS1
  have hDs : 2 * (n : ℤ) ^ 3 ∣ ∑ i ∈ range (k + 1), D i := by
    rw [sum_range_succ', hD0, add_zero]
    exact dvd_sum fun i _ => by
      have := term_dvd n k (i + 1) (by omega); simpa [D] using this
  have hpow : 2 * (n : ℤ) ^ 3 ∣ 2 * (n : ℤ) ^ (2 * k + 2) :=
    mul_dvd_mul_left 2 (pow_dvd_pow _ (by omega))
  have h2 : 2 * (n : ℤ) ^ 3 ∣ 2 * (-1 - X) := by
    have := dvd_sub hpow hDs
    rw [← hkey] at this
    rw [show 2 * (-1 - X) = -(2 * X + 2) by ring]
    exact (dvd_neg).2 this
  rw [Int.modEq_iff_dvd]
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h2

/-- Conjecture 19 of the article (even `n`). -/
theorem conjecture (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) (he : Even n) :
    (∑ i ∈ Finset.range (k + 1),
      (((1 + n * (k + 1 - i)) * Nat.choose (2 * k + 2) (2 * i) * S (2 * i) n : ℕ) : ℤ)) ≡ -1
      [ZMOD (n : ℤ) ^ 3] :=
  congr_all k n hk (by omega)

/-- `(k+1-i) C(2k+2, 2i) = (k+1) C(2k+1, 2i)`. -/
lemma choose_rel (k i : ℕ) (hi : i ≤ k + 1) :
    (k + 1 - i) * (2 * k + 2).choose (2 * i) = (k + 1) * (2 * k + 1).choose (2 * i) := by
  have h := Nat.choose_mul_succ_eq (2 * k + 1) (2 * i)
  rw [show 2 * k + 1 + 1 - 2 * i = 2 * (k + 1 - i) by omega,
    show 2 * k + 1 + 1 = 2 * k + 2 by ring] at h
  apply Nat.eq_of_mul_eq_mul_left two_pos
  calc 2 * ((k + 1 - i) * (2 * k + 2).choose (2 * i))
      = (2 * k + 2).choose (2 * i) * (2 * (k + 1 - i)) := by ring
    _ = (2 * k + 1).choose (2 * i) * (2 * k + 2) := h.symm
    _ = 2 * ((k + 1) * (2 * k + 1).choose (2 * i)) := by ring

/-- The halved form of the article's second congruence (2.16): its sum equals the sum in
`congr_all` term by term, so it also holds for every `n ≥ 1`. -/
theorem congr_216 (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (k + 1),
      ((((2 * k + 2).choose (2 * i) + n * (k + 1) * (2 * k + 1).choose (2 * i)) *
        S (2 * i) n : ℕ) : ℤ)) ≡ -1 [ZMOD (n : ℤ) ^ 3] := by
  have hsum : (∑ i ∈ Finset.range (k + 1),
      ((((2 * k + 2).choose (2 * i) + n * (k + 1) * (2 * k + 1).choose (2 * i)) *
        S (2 * i) n : ℕ) : ℤ)) = ∑ i ∈ Finset.range (k + 1),
      (((1 + n * (k + 1 - i)) * Nat.choose (2 * k + 2) (2 * i) * S (2 * i) n : ℕ) : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    congr 1
    rw [mul_assoc n (k + 1), ← choose_rel k i (by omega)]
    ring
  rw [hsum]
  exact congr_all k n hk hn

example : S 2 6 = 55 := by decide

end JIS1484
