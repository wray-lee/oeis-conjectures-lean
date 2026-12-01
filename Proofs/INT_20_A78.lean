import Proofs.INT_20_A78.Comb
import Proofs.INT_20_A78.Phi3
import Proofs.INT_20_A78.Phi9
import Proofs.INT_20_A78.Mod2

/-!
# INTEGERS 20 (2020) #A78: Keith's Conjectures 1 and 2

Source: W. J. Keith, "A note on partitions with short profile steps", INTEGERS 20 (2020), #A78.

`gf N` (see `Comb.lean`) is `P^{3,3;≤N}_{D,F}(q)`, the generating function of partitions whose
nonzero parts are repeated fewer than 3 times and whose consecutive parts (including the
smallest part and `0`) differ by less than 3, with largest part at most `N`. Divisibility is
in `ℤ[q]`.

* Theorem 1 of the source (proved there) is `theorem1`.
* Conjecture 1 (§4): "The divisibilities in Theorem 1 are strict, and in fact
  `P^{3,3;3k} ≡ (-2)^{k-1}(3(1-q³)·C(k+1,2) - 2)` and
  `P^{3,3;3k+1} ≡ (1+q+q²) Σ_{j=0}^{k} (3j+1)(-2)^j (mod (1+q+q²)²)`."
  This is `keith_conjecture1_three_mul`, `keith_conjecture1_three_mul_add_one` and, for the
  strictness of the three divisibilities of Theorem 1, `keith_conjecture1_strict` and
  `keith_conjecture1_strict_three_mul` (the latter needs `k ≥ 1`: `P_0 - 1 = 0`).
* Conjecture 2 (§4): "We have `(1+q³+q⁶) ∥ P^{3,3;N}(q)` if and only if `N ≡ 7 (mod 9)`, and
  for any `k ≥ 0`, `P^{3,3;3k} ≡ P^{3,3;3k+3} ≡ P^{3,3;3k+6} (mod 1+q³+q⁶)`."
  The first sentence is `keith_conjecture2_first`. The second sentence fails for `k = 1`
  (`keith_conjecture2_second_false`); it holds whenever `k ≡ 0 (mod 3)`
  (`keith_conjecture2_corrected`).

`gf N` counts partitions with largest part *at most* `N`, as in Theorem 1 and the recurrence of
the source. (The value `P^{3,3;18}(1) = 110771 · 2^9` quoted in §3.1 of the source counts
partitions with largest part exactly 18, i.e. `gf 18 - gf 17` at `q = 1`.)
-/

open Polynomial

namespace INT20A78

/-- Theorem 1 of the source. -/
theorem keith_theorem1 (k : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) ∣ gf (3 * k + 1) ∧ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 2) ∧
      (1 + X + X ^ 2 : ℤ[X]) ∣ gf (3 * k) - C ((-2) ^ k) := by
  simp only [gf_eq_P]; exact theorem1 k

/-- Conjecture 1, `N = 3k` with `k ≥ 1`. -/
theorem keith_conjecture1_three_mul (k : ℕ) (hk : 1 ≤ k) :
    (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣
      gf (3 * k) - C ((-2) ^ (k - 1)) * (C (3 * ((k + 1).choose 2 : ℤ)) * (1 - X ^ 3) - 2) := by
  rw [gf_eq_P]; exact conjecture1_three_mul k hk

/-- Conjecture 1, `N = 3k + 1`. -/
theorem keith_conjecture1_three_mul_add_one (k : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 1) -
      (1 + X + X ^ 2) * C (∑ j ∈ Finset.range (k + 1), (3 * j + 1 : ℤ) * (-2) ^ j) := by
  rw [gf_eq_P]; exact conjecture1_three_mul_add_one k

/-- Conjecture 1, strictness of the divisibilities of Theorem 1. -/
theorem keith_conjecture1_strict (k : ℕ) :
    ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k + 1) ∧ ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 3 ∣ gf (3 * k + 2) := by
  simp only [gf_eq_P]; exact conjecture1_strict k

/-- Conjecture 1, strictness of `P_{3k} ≡ (-2)^k (mod Φ₃)` for `k ≥ 1`. -/
theorem keith_conjecture1_strict_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ¬ (1 + X + X ^ 2 : ℤ[X]) ^ 2 ∣ gf (3 * k) - C ((-2) ^ k) := by
  rw [gf_eq_P]; exact conjecture1_strict_three_mul k hk

/-- Conjecture 2, first sentence: `Φ₉ ∥ P_N ↔ N ≡ 7 (mod 9)`. -/
theorem keith_conjecture2_first (N : ℕ) :
    ((1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf N ∧ ¬ (1 + X ^ 3 + X ^ 6 : ℤ[X]) ^ 2 ∣ gf N) ↔ N % 9 = 7 := by
  rw [gf_eq_P]
  constructor
  · rintro ⟨h, -⟩
    by_contra hN
    exact Mod2.not_dvd N hN h
  · intro hN
    refine ⟨?_, Mod2.not_sq_dvd N hN⟩
    rw [← Nat.div_add_mod N 9, hN]
    exact dvd_nine_mul_add_seven (N / 9)

/-- Conjecture 2, second sentence, is false: it fails for `k = 1`. -/
theorem keith_conjecture2_second_false :
    ¬ ∀ k : ℕ, (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k) - gf (3 * k + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (3 * k + 3) - gf (3 * k + 6) := by
  intro h
  have := (h 1).2
  simp only [gf_eq_P] at this
  exact Mod2.not_dvd_six_nine this

/-- The second sentence of Conjecture 2 holds for `k = 3j`. -/
theorem keith_conjecture2_corrected (j : ℕ) :
    (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (9 * j) - gf (9 * j + 3) ∧
      (1 + X ^ 3 + X ^ 6 : ℤ[X]) ∣ gf (9 * j + 3) - gf (9 * j + 6) := by
  simp only [gf_eq_P]
  obtain ⟨h1, h2⟩ := corrected_period j
  exact ⟨dvd_sub_comm.mp h1, dvd_sub_comm.mp h2⟩

end INT20A78

#print axioms INT20A78.keith_theorem1
#print axioms INT20A78.keith_conjecture1_three_mul
#print axioms INT20A78.keith_conjecture1_three_mul_add_one
#print axioms INT20A78.keith_conjecture1_strict
#print axioms INT20A78.keith_conjecture1_strict_three_mul
#print axioms INT20A78.keith_conjecture2_first
#print axioms INT20A78.keith_conjecture2_second_false
#print axioms INT20A78.keith_conjecture2_corrected
