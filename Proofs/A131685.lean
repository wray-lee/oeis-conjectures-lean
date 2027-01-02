import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Lattice

/-!
# OEIS A131685: the first term divisible by 3

`a n` is the smallest positive `m` such that `m * ∏_{k=1}^n (i ^ k + k) / n!` is an integer for
every `i ≥ 0`. A comment in the entry (2007) says that no term appears to be divisible by `3`.
This is false: the smallest `n` with `3 ∣ a n` is `246`.

At `i = 2` the product for `n = 246` is not divisible by `3 ^ 122`, while `246!` is. Below `246` the
factors divisible by `3, 9, 27, 81, 243` already supply the full power of `3` in `n!`, and these
divisibilities depend on `i` only modulo `243`.
-/

namespace A131685

open Finset Nat

/-- The product `∏_{k=1}^n (i ^ k + k)`. -/
def P (n i : ℕ) : ℕ := ∏ k ∈ Icc 1 n, (i ^ k + k)

/-- `m` makes every value of the product divided by `n!` an integer. -/
def Good (n m : ℕ) : Prop := 0 < m ∧ ∀ i, n ! ∣ m * P n i

/-- OEIS A131685. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m | Good n m}

theorem good_a (n : ℕ) : Good n (a n) :=
  Nat.sInf_mem (s := {m | Good n m}) ⟨n !, factorial_pos n, fun _ => dvd_mul_right _ _⟩

/-- The exponent of the largest of `1, 3, …, 243` dividing `w`. -/
def lev (w : ℕ) : ℕ :=
  if w % 243 = 0 then 5 else if w % 81 = 0 then 4 else if w % 27 = 0 then 3
  else if w % 9 = 0 then 2 else if w % 3 = 0 then 1 else 0

theorem pow_lev_dvd (w : ℕ) : 3 ^ lev w ∣ w % 243 := by
  refine (Nat.dvd_mod_iff ?_).2 ?_
  · unfold lev
    split_ifs <;> norm_num
  · unfold lev
    split_ifs <;> omega

/-- Legendre's sum for the exponent of `3` in `n!`, for `n < 729`. -/
def leg (n : ℕ) : ℕ := n / 3 + n / 9 + n / 27 + n / 81 + n / 243

/-- Running state: `r ^ n % 243`, the sum of the levels, and whether the bound has held so far. -/
def run (r : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (1, 0, true)
  | n + 1 =>
    let s := run r n
    let p := s.1 * r % 243
    let c := s.2.1 + lev ((p + (n + 1)) % 243)
    (p, c, s.2.2 && Nat.ble (leg (n + 1)) c)

theorem run_fst (r n : ℕ) : (run r n).1 = r ^ n % 243 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run r n).1 * r % 243 = _
    rw [ih, pow_succ, Nat.mod_mul_mod]

theorem run_sum (r n : ℕ) :
    (run r n).2.1 = ∑ k ∈ Icc 1 n, lev ((r ^ k % 243 + k) % 243) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run r n).2.1 + lev (((run r n).1 * r % 243 + (n + 1)) % 243) = _
    have e : (run r n).1 * r % 243 = r ^ (n + 1) % 243 := by
      rw [run_fst, pow_succ, Nat.mod_mul_mod]
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), ih, e]

theorem run_ok (r N : ℕ) (h : (run r N).2.2 = true) : ∀ n ≤ N, leg n ≤ (run r n).2.1 := by
  induction N with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact Nat.zero_le _
  | succ N ih =>
    have h' : ((run r N).2.2 && Nat.ble (leg (N + 1)) (run r (N + 1)).2.1) = true := h
    rw [Bool.and_eq_true] at h'
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact Nat.le_of_ble_eq_true h'.2
    · exact ih h'.1 n (by omega)

theorem all_ok : ∀ r < 243, (run r 245).2.2 = true := by decide +kernel

theorem factorization_three {n : ℕ} (hn : n < 729) : (n !).factorization 3 = leg n := by
  rw [factorization_factorial prime_three (b := 6)
    (Nat.log_lt_of_lt_pow' (by norm_num) (by omega))]
  simp only [sum_Ico_succ_top, Nat.reduceLeDiff, Ico_self, sum_empty, zero_add, le_refl, leg]
  norm_num

/-- Below `246` every product carries the full power of `3` in `n!`. -/
theorem pow_dvd_P {n : ℕ} (hn : n < 246) (i : ℕ) : 3 ^ (n !).factorization 3 ∣ P n i := by
  have hr : i % 243 < 243 := Nat.mod_lt _ (by norm_num)
  have low := run_ok _ _ (all_ok _ hr) n (by omega)
  rw [run_sum] at low
  rw [factorization_three (by omega)]
  refine (pow_dvd_pow 3 low).trans ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun k _ => ?_
  have e : ((i % 243) ^ k % 243 + k) % 243 = (i ^ k + k) % 243 := by
    rw [← Nat.pow_mod, Nat.mod_add_mod]
  rw [e]
  have h243 : 3 ^ lev ((i ^ k + k) % 243) ∣ 243 := by
    unfold lev
    split_ifs <;> norm_num
  have := pow_lev_dvd ((i ^ k + k) % 243)
  rw [Nat.mod_mod] at this
  exact (Nat.dvd_mod_iff h243).1 this

theorem not_three_dvd {n : ℕ} (hn : n < 246) : ¬3 ∣ a n := by
  rintro ⟨m, hm⟩
  obtain ⟨pos, h⟩ := good_a n
  have good : Good n m := by
    refine ⟨by omega, fun i => ?_⟩
    have n0 : n ! ≠ 0 := (factorial_pos n).ne'
    rw [← ordProj_mul_ordCompl_eq_self (n !) 3]
    refine Coprime.mul_dvd_of_dvd_of_dvd ?_ ((pow_dvd_P hn i).mul_left m) ?_
    · exact Coprime.pow_left _ (coprime_ordCompl prime_three n0)
    · have c : Coprime (ordCompl[3] (n !)) 3 := (coprime_ordCompl prime_three n0).symm
      refine c.dvd_of_dvd_mul_left ?_
      rw [← mul_assoc, ← hm]
      exact (ordCompl_dvd _ _).trans (h i)
  have : a n ≤ m := Nat.sInf_le good
  omega

theorem not_dvd_246 : ¬3 ^ 122 ∣ P 246 2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  decide +kernel

theorem three_dvd_246 : 3 ∣ a 246 := by
  by_contra h3
  have h := (good_a 246).2 2
  have e : 3 ^ 122 ∣ 246 ! := by
    have : (246 !).factorization 3 = 122 := by
      rw [factorization_three (by norm_num)]
      rfl
    exact this ▸ ordProj_dvd _ _
  have c : Coprime (3 ^ 122) (a 246) :=
    Coprime.pow_left _ ((prime_three.coprime_iff_not_dvd).2 h3)
  exact not_dvd_246 (c.dvd_of_dvd_mul_left (e.trans h))

/-- The smallest `n` for which the term `a n` of A131685 is divisible by `3` is `246`. -/
theorem isLeast_three_dvd : IsLeast {n | 3 ∣ a n} 246 :=
  ⟨three_dvd_246, fun _ hn => Nat.le_of_not_lt fun h => not_three_dvd h hn⟩

end A131685
