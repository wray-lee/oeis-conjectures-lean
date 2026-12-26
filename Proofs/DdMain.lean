import Proofs.DdCount
import Proofs.DdSign
import Mathlib.Algebra.Group.Nat.Even

/-!
# The Down-Up-Down-Up conjecture for double descents

For a permutation `σ` of `n` letters, written in one line notation `σ₁ σ₂ ... σₙ`, the double
descent set consists of the places `i` with `σ_{i-1} > σ_i > σ_{i+1}`.  Let `dd i n` be the number
of permutations with double descent set `{i}`.  We prove a conjecture of Zhu:
for `2 ≤ i < n / 2` one has `dd i n > dd (i + 1) n` for even `i` and `dd i n < dd (i + 1) n` for
odd `i`.
-/

namespace DoubleDescent

open Finset Equiv

/-- The double descent set, with places counted from one. -/
def ddSet {n : ℕ} (σ : Perm (Fin n)) : Finset ℕ :=
  (range n).filter fun i => ∃ x y z : Fin n,
    (x : ℕ) + 2 = i ∧ (y : ℕ) + 1 = i ∧ (z : ℕ) = i ∧ σ y < σ x ∧ σ z < σ y

/-- The number of permutations of `n` letters with double descent set `{i}`. -/
def dd (i n : ℕ) : ℕ := (univ.filter fun σ : Perm (Fin n) => ddSet σ = {i}).card

theorem mem_ddSet {n : ℕ} (σ : Perm (Fin n)) (a : ℕ) : a + 2 ∈ ddSet σ ↔ a + 2 < n ∧
    Ds (fun i => (σ i : ℕ)) a ∧ Ds (fun i => (σ i : ℕ)) (a + 1) := by
  unfold ddSet
  rw [mem_filter, mem_range]
  refine and_congr_right fun h => ?_
  unfold Ds
  rw [ext_of_lt _ (show a + 1 + 1 < n by omega), ext_of_lt _ (show a + 1 < n by omega),
    ext_of_lt _ (show a < n by omega)]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3
    obtain rfl : x = a := by omega
    obtain rfl : y = x + 1 := by omega
    subst h3
    exact ⟨h4, h5⟩
  · rintro ⟨h4, h5⟩
    exact ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, h⟩, rfl, rfl, rfl, h4, h5⟩

theorem ddSet_eq {a q : ℕ} (σ : Perm (Fin (a + 3 + q))) : ddSet σ = {a + 2} ↔
    Ds (fun i => (σ i : ℕ)) a ∧ Ds (fun i => (σ i : ℕ)) (a + 1) ∧ ∀ i, i + 2 < a + 3 + q →
      Ds (fun i => (σ i : ℕ)) i → Ds (fun i => (σ i : ℕ)) (i + 1) → i = a := by
  constructor
  · intro h
    have h1 := (mem_ddSet σ a).1 (by rw [h]; exact mem_singleton_self _)
    refine ⟨h1.2.1, h1.2.2, fun i h2 h3 h4 => ?_⟩
    have := (mem_ddSet σ i).2 ⟨h2, h3, h4⟩
    rw [h, mem_singleton] at this
    omega
  · rintro ⟨h1, h2, h3⟩
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      have h4 : ∃ j, i = j + 2 := by
        obtain ⟨x, -, -, hx, -⟩ := (mem_filter.1 hi).2
        exact ⟨x, hx.symm⟩
      obtain ⟨j, rfl⟩ := h4
      obtain ⟨h5, h6, h7⟩ := (mem_ddSet σ j).1 hi
      rw [h3 j h5 h6 h7]
    · rintro rfl
      exact (mem_ddSet σ a).2 ⟨by omega, h1, h2⟩

/-- The value of `dd (a + 2) (a + 3 + q) / (a + 3 + q)!`. -/
def S (a q : ℕ) : ℚ := ∑ j ∈ range (a + 1), ∑ k ∈ range (q + 1), w j k * (f (a - j) * f (q - k))

theorem dd_eq (a q : ℕ) : (dd (a + 2) (a + 3 + q) : ℚ) = (a + 3 + q).factorial * S a q := by
  have h := Pr_single a q
  unfold Pr at h
  rw [div_eq_iff (by positivity)] at h
  unfold S w
  rw [mul_comm, ← h, dd, card_filter]
  push_cast
  refine sum_congr rfl fun σ _ => ?_
  by_cases hσ : ddSet σ = {a + 2}
  · rw [ind_true ((ddSet_eq σ).1 hσ)]; simp [hσ]
  · rw [ind_false (fun h' => hσ ((ddSet_eq σ).2 h'))]; simp [hσ]

theorem E_split (a q : ℕ) : E (a + 1) (q + 1) = S a (q + 1) - S (a + 1) q := by
  have h1 : ∑ j ∈ range (a + 1 + 1), ∑ k ∈ range (q + 1 + 1),
      w j k * (f (a + 1 - j) * s (a + 1 - j) * f (q + 1 - k)) = S a (q + 1) := by
    unfold S
    rw [sum_range_succ, Nat.sub_self, show s 0 = 0 from rfl]
    simp only [mul_zero, zero_mul, sum_const_zero, add_zero]
    refine sum_congr rfl fun j hj => sum_congr rfl fun k _ => ?_
    have := mem_range.1 hj
    rw [show a + 1 - j = a - j + 1 by omega, f_mul_s _ (f_pos _).ne']
  have h2 : ∑ j ∈ range (a + 1 + 1), ∑ k ∈ range (q + 1 + 1),
      w j k * (f (a + 1 - j) * (f (q + 1 - k) * s (q + 1 - k))) = S (a + 1) q := by
    unfold S
    refine sum_congr rfl fun j _ => ?_
    rw [sum_range_succ, Nat.sub_self, show s 0 = 0 from rfl]
    simp only [mul_zero, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show q + 1 - k = q - k + 1 by omega, f_mul_s _ (f_pos _).ne']
  rw [← h1, ← h2, E, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem dd_sub (i n : ℕ) (hi : 2 ≤ i) (hn : 2 * i < n) :
    0 < (-1 : ℚ) ^ i * ((dd i n : ℚ) - dd (i + 1) n) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨q, rfl⟩ : ∃ q, n = a + 3 + (q + 1) := ⟨n - a - 4, by omega⟩
  have h1 := dd_eq a (q + 1)
  have h2 := dd_eq (a + 1) q
  rw [show a + 1 + 3 + q = a + 3 + (q + 1) by ring, show a + 1 + 2 = a + 2 + 1 by ring] at h2
  have h3 := sign (a + 1) (q + 1) (by omega) (by omega)
  rw [E_split] at h3
  rw [h1, h2, ← mul_sub, mul_left_comm]
  exact mul_pos (by positivity) h3

/-- **Zhu's Down-Up-Down-Up conjecture.** -/
theorem down_up_down_up (i n : ℕ) (hi : 2 ≤ i) (hn : 2 * i < n) :
    (Even i → dd (i + 1) n < dd i n) ∧ (Odd i → dd i n < dd (i + 1) n) := by
  have h := dd_sub i n hi hn
  constructor
  · intro he
    rw [he.neg_one_pow, one_mul, sub_pos] at h
    exact_mod_cast h
  · intro ho
    rw [ho.neg_one_pow, neg_one_mul, neg_sub, sub_pos] at h
    exact_mod_cast h

end DoubleDescent
