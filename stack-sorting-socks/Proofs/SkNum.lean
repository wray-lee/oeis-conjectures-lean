import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The numbers behind the conjectured generating function

`B s n` bounds the number of preimages of a word of length `n` whose last run starts at
position `s`. We show that `B s n` is largest at `s = n / 3` and that `a n = B (n / 3) n`
satisfies `a (n+2) = a (n+1) + a n`, minus a Catalan number when `3 ∣ n`.
-/

namespace Sock

open Finset

/-- The upper bound for words of length `n` whose last run starts at position `s`. -/
def B (s n : ℕ) : ℕ := ∑ t ∈ range s, (n - 2 - t).choose t + (n - 1 - s).choose s

/-- The maximum of `B s n` over `s`. -/
def a (n : ℕ) : ℕ := B (n / 3) n

theorem B_rec {s n : ℕ} (h : s < n) : B (s + 1) (n + 2) = B (s + 1) (n + 1) + B s n := by
  unfold B
  rw [sum_range_succ' _ s, sum_range_succ' _ s]
  have h1 : ∑ k ∈ range s, (n + 2 - 2 - (k + 1)).choose (k + 1) =
      ∑ k ∈ range s, (n + 1 - 2 - (k + 1)).choose (k + 1) +
        ∑ k ∈ range s, (n - 2 - k).choose k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + k := ⟨n - 2 - k, by omega⟩
    rw [show m + 2 + k + 2 - 2 - (k + 1) = m + 1 by omega,
      show m + 2 + k + 1 - 2 - (k + 1) = m by omega, show m + 2 + k - 2 - k = m by omega,
      Nat.choose_succ_succ', Nat.add_comm]
  have h2 : (n + 2 - 1 - (s + 1)).choose (s + 1) =
      (n + 1 - 1 - (s + 1)).choose (s + 1) + (n - 1 - s).choose s := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + s := ⟨n - 1 - s, by omega⟩
    rw [show m + 1 + s + 2 - 1 - (s + 1) = m + 1 by omega,
      show m + 1 + s + 1 - 1 - (s + 1) = m by omega, show m + 1 + s - 1 - s = m by omega,
      Nat.choose_succ_succ', Nat.add_comm]
  rw [h1, h2]
  simp only [Nat.choose_zero_right]
  omega

theorem B_step {r n : ℕ} (h : r + 2 < n) :
    B (r + 2) n + (n - r - 3).choose r = B (r + 1) n + (n - r - 3).choose (r + 2) := by
  unfold B
  rw [sum_range_succ _ (r + 1)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + r + 3 := ⟨n - r - 3, by omega⟩
  rw [show m + r + 3 - 2 - (r + 1) = m by omega, show m + r + 3 - 1 - (r + 2) = m by omega,
    show m + r + 3 - 1 - (r + 1) = m + 1 by omega, show m + r + 3 - r - 3 = m by omega,
    Nat.choose_succ_succ' m r]
  omega

theorem choose_two_step (N r : ℕ) :
    N.choose (r + 2) * ((r + 2) * (r + 1)) = N.choose r * ((N - r) * (N - r - 1)) := by
  have h1 := Nat.choose_succ_right_eq N r
  have h2 := Nat.choose_succ_right_eq N (r + 1)
  rw [show N - (r + 1) = N - r - 1 by omega] at h2
  calc N.choose (r + 2) * ((r + 2) * (r + 1))
      = (N.choose (r + 1 + 1) * (r + 1 + 1)) * (r + 1) := by ring
    _ = (N.choose (r + 1) * (r + 1)) * (N - r - 1) := by rw [h2]; ring
    _ = _ := by rw [h1]; ring

theorem choose_le_up {N r : ℕ} (h : 2 * (r + 1) ≤ N) : N.choose r ≤ N.choose (r + 2) := by
  have h1 := choose_two_step N r
  have h2 : (r + 2) * (r + 1) ≤ (N - r) * (N - r - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right (c := (r + 2) * (r + 1)) ?_ (by positivity)
  rw [h1]
  exact Nat.mul_le_mul_left _ h2

theorem choose_le_down {N r : ℕ} (h : N ≤ 2 * (r + 1)) : N.choose (r + 2) ≤ N.choose r := by
  have h1 := choose_two_step N r
  have h2 : (N - r) * (N - r - 1) ≤ (r + 2) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_right (c := (r + 2) * (r + 1)) ?_ (by positivity)
  rw [h1]
  exact Nat.mul_le_mul_left _ h2

theorem B_zero (n : ℕ) : B 0 n = 1 := by simp [B]

theorem B_one (n : ℕ) : B 1 n = 1 + (n - 2) := by
  simp [B, show n - 1 - 1 = n - 2 by omega]

theorem B_up {s n : ℕ} (hs : 3 * (s + 1) ≤ n) : B s n ≤ B (s + 1) n := by
  rcases s with _ | r
  · rw [B_zero, B_one]; omega
  · have h1 : B (r + 1 + 1) n + _ = _ := B_step (r := r) (n := n) (by omega)
    have h2 := choose_le_up (N := n - r - 3) (r := r) (by omega)
    omega

theorem B_down {s n : ℕ} (h : s + 1 < n) (hs : n ≤ 3 * s + 2) : B (s + 1) n ≤ B s n := by
  rcases s with _ | r
  · rw [B_zero, B_one]; omega
  · have h1 : B (r + 1 + 1) n + _ = _ := B_step (r := r) (n := n) (by omega)
    have h2 := choose_le_down (N := n - r - 3) (r := r) (by omega)
    omega

theorem B_tie {s n : ℕ} (hn : n = 3 * s + 2) (h : s + 1 < n) : B (s + 1) n = B s n := by
  refine le_antisymm (B_down h (by omega)) ?_
  rcases s with _ | r
  · rw [B_zero, B_one]; omega
  · have h1 : B (r + 1 + 1) n + _ = _ := B_step (r := r) (n := n) (by omega)
    have h2 := choose_le_up (N := n - r - 3) (r := r) (by omega)
    omega

theorem B_le_a {s n : ℕ} (h : s < n) : B s n ≤ a n := by
  unfold a
  rcases le_total s (n / 3) with hs | hs
  · have key : ∀ d, ∀ s, s + d = n / 3 → B s n ≤ B (n / 3) n := by
      intro d
      induction d with
      | zero => intro s hs; rw [Nat.add_zero] at hs; rw [hs]
      | succ d ih =>
        intro s hs
        exact (B_up (by omega)).trans (ih (s + 1) (by omega))
    exact key (n / 3 - s) s (by omega)
  · have key : ∀ d, n / 3 + d < n → B (n / 3 + d) n ≤ B (n / 3) n := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (B_down (s := n / 3 + d) (by omega) (by omega)).trans (ih (by omega))
    have := key (s - n / 3) (by omega)
    rwa [Nat.add_sub_cancel' hs] at this

theorem B_small_lt {s n : ℕ} (hs : s ≤ 3) (hn : 12 ≤ n) : B s n < a n := by
  have h01 : B 0 n ≤ B 1 n := B_up (s := 0) (n := n) (by omega)
  have h12 : B 1 n ≤ B 2 n := B_up (s := 1) (n := n) (by omega)
  have h23 : B 2 n ≤ B 3 n := B_up (s := 2) (n := n) (by omega)
  have h34 := B_step (r := 2) (n := n) (by omega)
  have h5 := choose_two_step (n - 2 - 3) 2
  have hpos : 0 < (n - 2 - 3).choose 2 := Nat.choose_pos (by omega)
  have h6 : (2 + 2) * (2 + 1) < (n - 2 - 3 - 2) * (n - 2 - 3 - 2 - 1) :=
    lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul (show 5 ≤ _ by omega) (show 4 ≤ _ by omega))
  have h7 : (n - 2 - 3).choose 2 < (n - 2 - 3).choose (2 + 2) := by
    refine Nat.lt_of_mul_lt_mul_right (a := (2 + 2) * (2 + 1)) ?_
    rw [h5]
    exact Nat.mul_lt_mul_of_pos_left h6 hpos
  have h4 : B 4 n ≤ a n := B_le_a (by omega)
  have h34' : B (2 + 2) n = B 4 n := rfl
  have h33' : B (2 + 1) n = B 3 n := rfl
  have : B 3 n < a n := by omega
  interval_cases s <;> omega

theorem a_zero : a 0 = 1 := by decide
theorem a_one : a 1 = 1 := by decide

theorem a_rec_one (m : ℕ) : a (3 * m + 3) = a (3 * m + 2) + a (3 * m + 1) := by
  unfold a
  rw [show (3 * m + 3) / 3 = m + 1 by omega, show (3 * m + 2) / 3 = m by omega,
    show (3 * m + 1) / 3 = m by omega, B_rec (n := 3 * m + 1) (by omega),
    ← B_tie (s := m) (n := 3 * m + 1 + 1) (by omega) (by omega)]

theorem a_rec_two (m : ℕ) : a (3 * m + 4) = a (3 * m + 3) + a (3 * m + 2) := by
  unfold a
  rw [show (3 * m + 4) / 3 = m + 1 by omega, show (3 * m + 2) / 3 = m by omega,
    show (3 * m + 3) / 3 = m + 1 by omega, B_rec (n := 3 * m + 2) (by omega)]

theorem choose_catalan (r : ℕ) :
    (2 * r + 3).choose (r + 2) = (2 * r + 3).choose r + catalan (r + 2) := by
  have h1 : (2 * r + 3).choose (r + 1) = (2 * r + 3).choose (r + 2) := by
    rw [← Nat.choose_symm_of_eq_add (show 2 * r + 3 = (r + 1) + (r + 2) by omega)]
  have h2 := Nat.choose_succ_right_eq (2 * r + 3) r
  have h3 := succ_mul_catalan_eq_centralBinom (r + 2)
  have h4 : (r + 2).centralBinom = (2 * r + 3).choose (r + 1) + (2 * r + 3).choose (r + 2) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (r + 2) = 2 * r + 3 + 1 by ring,
      Nat.choose_succ_succ']
  rw [show 2 * r + 3 - r = r + 3 by omega] at h2
  refine Nat.eq_of_mul_eq_mul_right (show 0 < r + 3 by omega) ?_
  rw [h4] at h3
  rw [h1] at h2 h3
  nlinarith

theorem a_rec_zero (m : ℕ) : a (3 * m + 2) + catalan m = a (3 * m + 1) + a (3 * m) := by
  rcases m with _ | _ | r
  · simp only [catalan_zero]; decide
  · rw [show catalan (0 + 1) = 1 from catalan_one]; decide
  · unfold a
    rw [show (3 * (r + 1 + 1) + 2) / 3 = r + 1 + 1 by omega,
      show (3 * (r + 1 + 1) + 1) / 3 = r + 1 + 1 by omega,
      show 3 * (r + 1 + 1) / 3 = r + 1 + 1 by omega,
      B_rec (s := r + 1) (n := 3 * (r + 1 + 1)) (by omega)]
    have h1 := B_step (r := r) (n := 3 * (r + 1 + 1)) (by omega)
    rw [show 3 * (r + 1 + 1) - r - 3 = 2 * r + 3 by omega, choose_catalan r] at h1
    have h2 : B (r + 1 + 1) (3 * (r + 1 + 1)) = B (r + 2) (3 * (r + 1 + 1)) := rfl
    have h3 : catalan (r + 1 + 1) = catalan (r + 2) := rfl
    omega

/-- The uniform recurrence. -/
theorem a_rec (n : ℕ) :
    a (n + 2) + (if 3 ∣ n then catalan (n / 3) else 0) = a (n + 1) + a n := by
  obtain ⟨m, hm | hm | hm⟩ : ∃ m, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 :=
    ⟨n / 3, by omega⟩
  · subst hm
    rw [ite_eq_left (Nat.dvd_mul_right 3 m), Nat.mul_div_cancel_left _ (by norm_num)]
    exact a_rec_zero m
  · subst hm
    rw [ite_eq_right (by omega)]
    exact a_rec_one m
  · subst hm
    rw [ite_eq_right (by omega)]
    exact a_rec_two m

theorem a_le_fib : ∀ n, 1 ≤ n → a n ≤ Nat.fib n
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have h := a_rec (n + 1)
    have h1 := a_le_fib (n + 1) (by omega)
    have h2 := a_le_fib (n + 2) (by omega)
    have h3 := Nat.fib_add_two (n := n + 1)
    have e1 : a (n + 1 + 2) = a (n + 3) := rfl
    have e2 : a (n + 1 + 1) = a (n + 2) := rfl
    have e3 : Nat.fib (n + 1 + 2) = Nat.fib (n + 3) := rfl
    have e4 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    omega

end Sock
