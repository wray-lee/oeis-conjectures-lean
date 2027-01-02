import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Lattice
import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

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

/-- If every product carries the full power of the prime `p` in `n!`, then `p` does not divide `a n`. -/
theorem not_dvd_a {p n : ℕ} (hp : p.Prime) (H : ∀ i, p ^ (n !).factorization p ∣ P n i) :
    ¬p ∣ a n := by
  rintro ⟨m, hm⟩
  obtain ⟨pos, h⟩ := good_a n
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hm; omega
  have good : Good n m := by
    refine ⟨m0, fun i => ?_⟩
    have n0 : n ! ≠ 0 := (factorial_pos n).ne'
    rw [← ordProj_mul_ordCompl_eq_self (n !) p]
    refine Coprime.mul_dvd_of_dvd_of_dvd ?_ ((H i).mul_left m) ?_
    · exact Coprime.pow_left _ (coprime_ordCompl hp n0)
    · have c : Coprime (ordCompl[p] (n !)) p := (coprime_ordCompl hp n0).symm
      refine c.dvd_of_dvd_mul_left ?_
      rw [← mul_assoc, ← hm]
      exact (ordCompl_dvd _ _).trans (h i)
  have le : a n ≤ m := Nat.sInf_le good
  have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt m0
  omega

theorem not_three_dvd {n : ℕ} (hn : n < 246) : ¬3 ∣ a n :=
  not_dvd_a prime_three (pow_dvd_P hn)

theorem not_dvd_246 : ¬3 ^ 122 ∣ P 246 2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  decide +kernel

/-- So the exponent of `3` in the product at `i = 2` is exactly `121`. -/
theorem dvd_246 : 3 ^ 121 ∣ P 246 2 := by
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

/-! ### Infinitely many terms are divisible by 3

For E ≥ 6 one has 3 ∣ a (3 ^ E). The number i is chosen one 3-adic digit at a time, so that on
most levels 3 ^ m at most one k ≤ 3 ^ m solves 3 ^ m ∣ i ^ k + k. -/

/-- The number of k ∈ [1, n] with 3 ^ m ∣ i ^ k + k. -/
def G (i m n : ℕ) : ℕ := ((Icc 1 n).filter fun x => 3 ^ m ∣ i ^ x + x).card

/-- The solutions of parity s at level m form the class of A modulo 2 * 3 ^ m. -/
def Rep (i m s A : ℕ) : Prop :=
  A < 2 * 3 ^ m ∧ A % 2 = s ∧ ∀ x, (x % 2 = s ∧ 3 ^ m ∣ i ^ x + x) ↔ x % (2 * 3 ^ m) = A

theorem period {i : ℕ} (hi : i % 3 = 2) (m : ℕ) : i ^ (2 * 3 ^ m) ≡ 1 [MOD 3 ^ (m + 1)] := by
  have h1 : i ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hi]
  have q : i ^ 2 = 3 * (i ^ 2 / 3) + 1 := by omega
  generalize i ^ 2 / 3 = k at q
  have h2 : ((3 : ℕ) : ℤ) ∣ (i : ℤ) ^ 2 - 1 := by
    refine ⟨(k : ℤ), ?_⟩
    have := congrArg (Nat.cast : ℕ → ℤ) q
    push_cast at this ⊢
    linear_combination this
  have h3 := dvd_sub_pow_of_dvd_sub h2 m
  rw [one_pow] at h3
  refine Nat.ModEq.symm ((Nat.modEq_iff_dvd).2 ?_)
  rw [pow_mul]
  push_cast at h3 ⊢
  exact h3

theorem rep_one {i : ℕ} (hi : i % 3 = 2) {s : ℕ} (hs : s < 2) : Rep i 1 s (2 - s) := by
  refine ⟨by omega, by omega, fun x => ?_⟩
  have h : i ^ x % 3 = 2 ^ (x % 2) % 3 := by
    rw [Nat.pow_mod, hi]
    conv_lhs => rw [← Nat.div_add_mod x 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have e : (i ^ x + x) % 3 = (2 ^ (x % 2) + x) % 3 := by omega
  rw [pow_one, Nat.dvd_iff_mod_eq_zero, e]
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> rw [h2] <;> norm_num <;> omega

theorem rep_succ {i m s A r : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) (h : Rep i m s A)
    (hr : i ^ A + A = 3 ^ m * r) : Rep i (m + 1) s (A + 2 * 3 ^ m * (r % 3)) := by
  obtain ⟨lt, par, iff⟩ := h
  set M := 2 * 3 ^ m with hM
  have M3 : 2 * 3 ^ (m + 1) = M * 3 := by rw [hM, pow_succ]; ring
  have Me : M % 2 = 0 := by omega
  have rl : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have key : ∀ x, x % M = A → (3 ^ (m + 1) ∣ i ^ x + x ↔ x / M % 3 = r % 3) := by
    intro x hx
    set t := x / M
    have xe : x = A + M * t := by rw [← hx]; exact (Nat.mod_add_div x M).symm
    have p : i ^ x ≡ i ^ A [MOD 3 ^ (m + 1)] := by
      rw [xe, pow_add i, pow_mul i, hM]
      have := ((period hi m).pow t).mul_left (i ^ A)
      rwa [one_pow, mul_one] at this
    have q : i ^ x + x ≡ 3 ^ m * (r + 2 * t) [MOD 3 ^ (m + 1)] := by
      have e : i ^ A + x = 3 ^ m * (r + 2 * t) := by
        have e2 : i ^ A + x = (i ^ A + A) + M * t := by omega
        rw [e2, hr, hM]
        ring
      exact e ▸ p.add_right x
    rw [q.dvd_iff dvd_rfl, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
    omega
  have modA : (A + M * (r % 3)) % M = A := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have split : ∀ x, x % (M * 3) = x % M + M * (x / M % 3) := fun x => Nat.mod_mul
  have bound : A + M * (r % 3) < M * 3 := by
    have : M * (r % 3) ≤ M * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨M3 ▸ bound, ?_, fun x => ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, Me]
    simpa using par
  rw [M3, split]
  constructor
  · rintro ⟨h2, h3⟩
    have hx := (iff x).1 ⟨h2, (pow_dvd_pow 3 (Nat.le_succ m)).trans h3⟩
    rw [hx, (key x hx).1 h3]
  · intro hx
    have xM : x % M = A := by
      have := congrArg (· % M) hx
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod, modA] at this
      exact this
    have tr : x / M % 3 = r % 3 := by
      rw [xM] at hx
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel hx)
    exact ⟨((iff x).2 xM).1, (key x xM).2 tr⟩

theorem Rep.dvd {i m s A : ℕ} (h : Rep i m s A) : 3 ^ m ∣ i ^ A + A :=
  ((h.2.2 A).2 (Nat.mod_eq_of_lt h.1)).2

theorem rep_exists {i : ℕ} (hi : i % 3 = 2) {s : ℕ} (hs : s < 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ A, Rep i m s A := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨_, rep_one hi hs⟩
  | succ m hm ih =>
    obtain ⟨A, h⟩ := ih
    obtain ⟨r, hr⟩ := h.dvd
    exact ⟨_, rep_succ hi hm h hr⟩

theorem modEq_shift (i c x m : ℕ) : (i + 3 ^ m * c) ^ x + x ≡ i ^ x + x [MOD 3 ^ m] := by
  refine (Nat.ModEq.pow x ?_).add_right x
  exact (Nat.add_mul_mod_self_left i (3 ^ m) c)

theorem rep_shift {i m s A : ℕ} (c : ℕ) (h : Rep i m s A) : Rep (i + 3 ^ m * c) m s A :=
  ⟨h.1, h.2.1, fun x => by rw [(modEq_shift i c x m).dvd_iff dvd_rfl]; exact h.2.2 x⟩

theorem G_shift (i c m d n : ℕ) : G (i + 3 ^ (m + d) * c) m n = G i m n := by
  unfold G
  congr 1
  refine filter_congr fun x _ => ?_
  rw [pow_add, mul_assoc]
  exact (modEq_shift i (3 ^ d * c) x m).dvd_iff dvd_rfl

theorem shift_mod {i m : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) (c : ℕ) : (i + 3 ^ m * c) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left, hi]

/-- Changing the digit of i at 3 ^ m moves the representative of level m + 1 by one step. -/
theorem rep_lift {i m s A : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) (hs : s < 2) (h : Rep i m s A) :
    ∃ r, ∀ c, Rep (i + 3 ^ m * c) (m + 1) s (A + 2 * 3 ^ m * ((r + c) % 3)) := by
  obtain ⟨r, hr⟩ := h.dvd
  refine ⟨r, fun c => ?_⟩
  have unit : A * i ^ (A - 1) % 3 = 1 := by
    have l1 : A % (2 * 3 ^ 1) = 2 - s :=
      ((rep_one hi hs).2.2 A).1 ⟨h.2.1, (pow_dvd_pow 3 hm).trans h.dvd⟩
    rw [pow_one] at l1
    have e : i ^ (A - 1) % 3 = 2 ^ ((A - 1) % 2) % 3 := by
      rw [Nat.pow_mod, hi]
      conv_lhs => rw [← Nat.div_add_mod (A - 1) 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [Nat.mul_mod, e]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [show (A - 1) % 2 = 1 by omega, show A % 3 = 2 by omega]
      rfl
    · rw [show (A - 1) % 2 = 0 by omega, show A % 3 = 1 by omega]
      rfl
  obtain ⟨q, hq⟩ : ∃ q, A * i ^ (A - 1) = 3 * q + 1 := ⟨A * i ^ (A - 1) / 3, by omega⟩
  have cong : (i + 3 ^ m * c) ^ A + A ≡ 3 ^ m * (r + c) [MOD 3 ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have sq : ((3 ^ m * c : ℕ) : ZMod (3 ^ (m + 1))) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow, ← pow_mul]
      exact (pow_dvd_pow 3 (by omega)).mul_right _
    have taylor := Polynomial.eval_add_of_sq_eq_zero (Polynomial.X ^ A)
      (i : ZMod (3 ^ (m + 1))) _ sq
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C] at taylor
    have z : ((3 : ZMod (3 ^ (m + 1))) ^ (m + 1)) = 0 := by
      exact_mod_cast ZMod.natCast_self (3 ^ (m + 1))
    have hr' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hr
    have hq' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hq
    push_cast at taylor hr' hq' ⊢
    linear_combination taylor + hr' + (3 : ZMod (3 ^ (m + 1))) ^ m * (c : ZMod (3 ^ (m + 1))) * hq'
      + (c : ZMod (3 ^ (m + 1))) * (q : ZMod (3 ^ (m + 1))) * z
  obtain ⟨r', hr'⟩ : 3 ^ m ∣ (i + 3 ^ m * c) ^ A + A := (rep_shift c h).dvd
  have : r' % 3 = (r + c) % 3 := by
    have := hr' ▸ cong
    rw [pow_succ] at this
    exact Nat.ModEq.mul_left_cancel' (by positivity) this
  exact this ▸ rep_succ (shift_mod hi hm c) hm (rep_shift c h) hr'

theorem card_class {M A : ℕ} (hA : 0 < A) (hAM : A < M) (n : ℕ) :
    ((Icc 1 n).filter fun x => x % M = A).card = (n + M - A) / M := by
  have M0 : 0 < M := by omega
  have e : (Icc 1 n).filter (fun x => x % M = A)
      = (range ((n + M - A) / M)).image fun j => A + M * j := by
    have key : ∀ j, j < (n + M - A) / M ↔ A + M * j ≤ n := fun j => by
      rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le M0, add_mul, one_mul, mul_comm]
      omega
    ext x
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨-, hn⟩, hx⟩
      have xe : A + M * (x / M) = x := by rw [← hx]; exact Nat.mod_add_div x M
      exact ⟨x / M, (key _).2 (by omega), xe⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨by omega, (key j).1 hj⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAM]
  rw [e, Finset.card_image_of_injective, card_range]
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left M0 (Nat.add_left_cancel h)

theorem Rep.pos {i m s A : ℕ} (h : Rep i m s A) (hm : 1 ≤ m) : 0 < A := by
  refine Nat.pos_of_ne_zero fun e => ?_
  have := h.dvd
  rw [e, pow_zero, add_zero, Nat.dvd_one] at this
  have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

theorem G_eq {i m A B : ℕ} (hm : 1 ≤ m) (h0 : Rep i m 0 A) (h1 : Rep i m 1 B) (n : ℕ) :
    G i m n = (n + 2 * 3 ^ m - A) / (2 * 3 ^ m) + (n + 2 * 3 ^ m - B) / (2 * 3 ^ m) := by
  unfold G
  rw [← card_filter_add_card_filter_not (fun x => x % 2 = 0), filter_filter, filter_filter,
    ← card_class (h0.pos hm) h0.1, ← card_class (h1.pos hm) h1.1]
  congr 2
  · exact filter_congr fun x _ => by rw [and_comm]; exact h0.2.2 x
  · refine filter_congr fun x _ => ?_
    rw [and_comm, Nat.mod_two_not_eq_zero]
    exact h1.2.2 x

theorem G_pow {i m E : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) (hE : m ≤ E) :
    G i m (3 ^ E) + 1 = 3 ^ (E - m) + G i m (3 ^ m) := by
  obtain ⟨A, h0⟩ := rep_exists hi (s := 0) (by norm_num) hm
  obtain ⟨B, h1⟩ := rep_exists hi (s := 1) (by norm_num) hm
  obtain ⟨h, hh⟩ : Odd (3 ^ (E - m)) := Odd.pow (by decide)
  have e : 3 ^ E = 3 ^ m + h * (2 * 3 ^ m) := by
    have : 3 ^ E = 3 ^ m * 3 ^ (E - m) := by rw [← pow_add, Nat.add_sub_cancel' hE]
    rw [this, hh]
    ring
  have one : ∀ C < 2 * 3 ^ m,
      (3 ^ E + 2 * 3 ^ m - C) / (2 * 3 ^ m) = h + (3 ^ m + 2 * 3 ^ m - C) / (2 * 3 ^ m) := by
    intro C hC
    rw [show 3 ^ E + 2 * 3 ^ m - C = (3 ^ m + 2 * 3 ^ m - C) + h * (2 * 3 ^ m) by omega,
      Nat.add_mul_div_right _ _ (by positivity), add_comm]
  rw [G_eq hm h0 h1, G_eq hm h0 h1, one A h0.1, one B h1.1]
  omega

theorem exists_small_level {i m : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) :
    ∃ c, G (i + 3 ^ m * c) (m + 1) (3 ^ (m + 1)) ≤ 1 := by
  obtain ⟨A, h0⟩ := rep_exists hi (s := 0) (by norm_num) hm
  obtain ⟨r, hr⟩ := rep_lift hi hm (by norm_num) h0
  obtain ⟨c, hc⟩ : ∃ c, (r + c) % 3 = 2 := ⟨(5 - r % 3) % 3, by omega⟩
  have a := hr c
  rw [hc] at a
  obtain ⟨B, b⟩ := rep_exists (shift_mod hi hm c) (s := 1) (by norm_num) (show 1 ≤ m + 1 by omega)
  refine ⟨c, ?_⟩
  have p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have pos : 0 < 3 ^ m := by positivity
  rw [G_eq (by omega) a b,
    Nat.div_eq_of_lt (show 3 ^ (m + 1) + 2 * 3 ^ (m + 1) - (A + 2 * 3 ^ m * 2) < 2 * 3 ^ (m + 1)
      by omega), zero_add]
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))

theorem exists_no_high {i m : ℕ} (hi : i % 3 = 2) (hm : 1 ≤ m) :
    ∃ c, ∀ e, m < e → G (i + 3 ^ m * c) e (3 ^ m) = 0 := by
  obtain ⟨A, h0⟩ := rep_exists hi (s := 0) (by norm_num) hm
  obtain ⟨B, h1⟩ := rep_exists hi (s := 1) (by norm_num) hm
  obtain ⟨r, hr⟩ := rep_lift hi hm (by norm_num) h0
  obtain ⟨u, hu⟩ := rep_lift hi hm (by norm_num) h1
  obtain ⟨c, c1, c2⟩ : ∃ c, (r + c) % 3 ≠ 0 ∧ (u + c) % 3 ≠ 0 := by
    by_cases h : (r + 1) % 3 ≠ 0 ∧ (u + 1) % 3 ≠ 0
    · exact ⟨1, h⟩
    by_cases h' : (r + 2) % 3 ≠ 0 ∧ (u + 2) % 3 ≠ 0
    · exact ⟨2, h'⟩
    exact ⟨0, by omega, by omega⟩
  refine ⟨c, fun e he => ?_⟩
  rw [G, Finset.card_eq_zero, filter_eq_empty_iff]
  intro x hx h
  rw [mem_Icc] at hx
  have h' : 3 ^ (m + 1) ∣ (i + 3 ^ m * c) ^ x + x := (pow_dvd_pow 3 he).trans h
  have p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have no : ∀ s D, D % 3 ≠ 0 → ∀ C, Rep (i + 3 ^ m * c) (m + 1) s (C + 2 * 3 ^ m * (D % 3)) →
      x % 2 ≠ s := by
    intro s D hD C rep par
    have := (rep.2.2 x).1 ⟨par, h'⟩
    rw [Nat.mod_eq_of_lt (by omega)] at this
    have : 2 * 3 ^ m * 1 ≤ 2 * 3 ^ m * (D % 3) := Nat.mul_le_mul_left _ (by omega)
    have : 0 < 3 ^ m := by positivity
    omega
  have n0 := no 0 _ c1 A (hr c)
  have n1 := no 1 _ c2 B (hu c)
  omega

theorem base_levels : ∑ m ∈ Icc 1 6, G 2 m (3 ^ m) < 6 := by decide +kernel

theorem exists_deficient (E : ℕ) (hE : 6 ≤ E) :
    ∃ i, i % 3 = 2 ∧ ∑ m ∈ Icc 1 E, G i m (3 ^ m) < E := by
  induction E, hE using Nat.le_induction with
  | base => exact ⟨2, rfl, base_levels⟩
  | succ E hE ih =>
    obtain ⟨i, hi, lt⟩ := ih
    obtain ⟨c, hc⟩ := exists_small_level hi (show 1 ≤ E by omega)
    refine ⟨i + 3 ^ E * c, shift_mod hi (show 1 ≤ E by omega) c, ?_⟩
    have same : ∑ m ∈ Icc 1 E, G (i + 3 ^ E * c) m (3 ^ m) = ∑ m ∈ Icc 1 E, G i m (3 ^ m) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      have := G_shift i c m (E - m) (3 ^ m)
      rwa [Nat.add_sub_cancel' hm.2] at this
    rw [sum_Icc_succ_top (by omega), same]
    omega

/-- The exponent of 3 in the product, level by level. -/
theorem factorization_P {n i B : ℕ} (hB : ∀ k ∈ Icc 1 n, i ^ k + k ≤ 3 ^ B) :
    (P n i).factorization 3 = ∑ e ∈ Icc 1 B, G i e n := by
  have nz : ∀ k ∈ Icc 1 n, i ^ k + k ≠ 0 := fun k hk => by
    rw [mem_Icc] at hk
    omega
  have one : ∀ k ∈ Icc 1 n, (i ^ k + k).factorization 3
      = ((Icc 1 B).filter fun e => 3 ^ e ∣ i ^ k + k).card := by
    intro k hk
    have le : (i ^ k + k).factorization 3 ≤ B := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (nz k hk)) (ordProj_dvd (i ^ k + k) 3)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (this.trans (hB k hk))
    have e : (Icc 1 B).filter (fun e => 3 ^ e ∣ i ^ k + k)
        = Icc 1 ((i ^ k + k).factorization 3) := by
      ext e
      rw [mem_filter, mem_Icc, mem_Icc, prime_three.pow_dvd_iff_le_factorization (nz k hk)]
      omega
    rw [e, Nat.card_Icc, Nat.add_sub_cancel]
  rw [P, factorization_prod_apply nz, sum_congr rfl one]
  unfold G
  simp only [card_filter]
  exact sum_comm

theorem three_dvd_pow (E : ℕ) (hE : 6 ≤ E) : 3 ∣ a (3 ^ E) := by
  obtain ⟨i, hi, lt⟩ := exists_deficient E hE
  obtain ⟨c, hc⟩ := exists_no_high hi (show 1 ≤ E by omega)
  set j := i + 3 ^ E * c with hj
  have hj3 : j % 3 = 2 := shift_mod hi (by omega) c
  have same : ∑ m ∈ Icc 1 E, G j m (3 ^ m) = ∑ m ∈ Icc 1 E, G i m (3 ^ m) := by
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    have := G_shift i c m (E - m) (3 ^ m)
    rwa [Nat.add_sub_cancel' hm.2] at this
  set n := 3 ^ E with hn
  set B := E + ∑ k ∈ Icc 1 n, (j ^ k + k) with hBdef
  have hB : ∀ k ∈ Icc 1 n, j ^ k + k ≤ 3 ^ B := fun k hk => by
    have h1 : j ^ k + k ≤ B :=
      (single_le_sum (f := fun k => j ^ k + k) (fun _ _ => Nat.zero_le _) hk).trans
        (Nat.le_add_left _ _)
    exact h1.trans (Nat.lt_pow_self (by norm_num)).le
  have fac : (n !).factorization 3 = ∑ e ∈ Icc 1 E, 3 ^ (E - e) := by
    rw [factorization_factorial prime_three (b := E + 1)
      (Nat.log_lt_of_lt_pow' (by omega) (Nat.pow_lt_pow_succ (by norm_num)))]
    refine sum_congr rfl fun e he => ?_
    have : e ≤ E := by
      simp only [mem_Ico, mem_Icc] at he
      omega
    exact Nat.pow_div this (by norm_num)
  have low : (P n j).factorization 3 = ∑ e ∈ Icc 1 E, G j e n := by
    rw [factorization_P hB]
    refine (sum_subset (Icc_subset_Icc_right (by omega)) fun e he hne => ?_).symm
    rw [mem_Icc] at he hne
    exact hc e (by omega)
  have count : (P n j).factorization 3 + E
      = (n !).factorization 3 + ∑ m ∈ Icc 1 E, G j m (3 ^ m) := by
    have : ∑ e ∈ Icc 1 E, (G j e n + 1) = ∑ e ∈ Icc 1 E, (3 ^ (E - e) + G j e (3 ^ e)) :=
      sum_congr rfl fun e he => by
        rw [mem_Icc] at he
        exact G_pow hj3 he.1 he.2
    rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      Nat.add_sub_cancel] at this
    rw [low, fac]
    exact this
  by_contra h3
  have h := (good_a n).2 j
  have cop : Coprime (3 ^ (n !).factorization 3) (a n) :=
    Coprime.pow_left _ ((prime_three.coprime_iff_not_dvd).2 h3)
  have d := cop.dvd_of_dvd_mul_left ((ordProj_dvd (n !) 3).trans h)
  have nz : P n j ≠ 0 := by
    refine prod_ne_zero_iff.2 fun k hk => ?_
    rw [mem_Icc] at hk
    omega
  rw [prime_three.pow_dvd_iff_le_factorization nz] at d
  omega

/-- Infinitely many terms of A131685 are divisible by 3. -/
theorem infinite_three_dvd : {n | 3 ∣ a n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ⟨3 ^ (N + 6), three_dvd_pow _ (by omega), ?_⟩
  exact (show N < N + 6 by omega).trans (Nat.lt_pow_self (by norm_num))

/-! ### Every term is odd -/

theorem two_pow_modEq {i : ℕ} (hi : i % 2 = 1) (e : ℕ) : i ^ 2 ^ e ≡ 1 [MOD 2 ^ (e + 1)] := by
  induction e with
  | zero => simpa [Nat.ModEq] using hi
  | succ e ih =>
    have h1 : i ^ 2 ^ e % 2 ^ (e + 1) = 1 :=
      (show i ^ 2 ^ e % 2 ^ (e + 1) = 1 % 2 ^ (e + 1) from ih).trans
        (Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero e)))
    have h2 := Nat.mod_add_div (i ^ 2 ^ e) (2 ^ (e + 1))
    rw [h1] at h2
    generalize i ^ 2 ^ e / 2 ^ (e + 1) = c at h2
    have h3 : i ^ 2 ^ (e + 1) = 1 + 2 ^ (e + 1 + 1) * (c + 2 ^ e * c ^ 2) := by
      rw [pow_succ 2 e, pow_mul, ← h2]
      ring
    rw [h3]
    exact Nat.add_mul_mod_self_left 1 _ _

theorem two_period {i : ℕ} (hi : i % 2 = 1) (m x j : ℕ) :
    i ^ (x + 2 ^ m * j) + (x + 2 ^ m * j) ≡ i ^ x + x [MOD 2 ^ m] := by
  have h1 : i ^ (x + 2 ^ m * j) ≡ i ^ x [MOD 2 ^ m] := by
    rw [pow_add, pow_mul]
    have := (((two_pow_modEq hi m).of_dvd (pow_dvd_pow 2 (Nat.le_succ m))).pow j).mul_left (i ^ x)
    rwa [one_pow, mul_one] at this
  have h2 : x + 2 ^ m * j ≡ x [MOD 2 ^ m] := Nat.add_mul_mod_self_left x (2 ^ m) j
  exact h1.add h2

theorem two_inj {i m x y : ℕ} (hi : i % 2 = 1) (hxy : x < y) (hy : y < 2 ^ m) :
    ¬i ^ x + x ≡ i ^ y + y [MOD 2 ^ m] := by
  intro h
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  have d0 : d ≠ 0 := by omega
  set e := d.factorization 2 with he
  have ed : 2 ^ e ∣ d := ordProj_dvd d 2
  have em : e + 1 ≤ m := by
    have : 2 ^ e < 2 ^ m := (Nat.le_of_dvd (by omega) ed).trans_lt (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have h1 : i ^ d ≡ 1 [MOD 2 ^ (e + 1)] := by
    obtain ⟨u, hu⟩ := ed
    have := (two_pow_modEq hi e).pow u
    rwa [one_pow, ← pow_mul, ← hu] at this
  have h2 : i ^ (x + d) + (x + d) ≡ i ^ x + x + d [MOD 2 ^ (e + 1)] := by
    rw [pow_add i, add_assoc (i ^ x) x d]
    have := (h1.mul_left (i ^ x)).add_right (x + d)
    rwa [mul_one] at this
  have h3 : i ^ x + x + 0 ≡ i ^ x + x + d [MOD 2 ^ (e + 1)] :=
    (h.of_dvd (pow_dvd_pow 2 em)).trans h2
  have h4 : 2 ^ (e + 1) ∣ d := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h3).symm
  have := (prime_two.pow_dvd_iff_le_factorization d0).1 h4
  omega

theorem two_solution {i : ℕ} (hi : i % 2 = 1) (m : ℕ) : ∃ x < 2 ^ m, 2 ^ m ∣ i ^ x + x := by
  have pos : 0 < 2 ^ m := by positivity
  have inj : Set.InjOn (fun x => (i ^ x + x) % 2 ^ m) (range (2 ^ m)) := by
    intro x hx y hy h
    rw [coe_range, Set.mem_Iio] at hx hy
    rcases lt_trichotomy x y with l | l | l
    · exact absurd h (two_inj hi l hy)
    · exact l
    · exact absurd h.symm (two_inj hi l hx)
  have sub : (range (2 ^ m)).image (fun x => (i ^ x + x) % 2 ^ m) ⊆ range (2 ^ m) := by
    intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    exact mem_range.2 (Nat.mod_lt _ pos)
  have all := eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj])
  obtain ⟨x, hx, h0⟩ := mem_image.1 (all.symm ▸ mem_range.2 pos :
    0 ∈ (range (2 ^ m)).image (fun x => (i ^ x + x) % 2 ^ m))
  exact ⟨x, mem_range.1 hx, Nat.dvd_of_mod_eq_zero h0⟩

theorem two_count {i : ℕ} (hi : i % 2 = 1) (m n : ℕ) :
    n / 2 ^ m ≤ ((Icc 1 n).filter fun k => 2 ^ m ∣ i ^ k + k).card := by
  have pos : 0 < 2 ^ m := by positivity
  obtain ⟨x, hx, hd⟩ := two_solution hi m
  obtain ⟨x0, x1, x2, hd0⟩ : ∃ x0, 1 ≤ x0 ∧ x0 ≤ 2 ^ m ∧ 2 ^ m ∣ i ^ x0 + x0 := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · refine ⟨2 ^ m, pos, le_rfl, ?_⟩
      have p := two_period hi m 0 1
      rw [zero_add, mul_one] at p
      exact (p.dvd_iff dvd_rfl).2 hd
    · exact ⟨x, h, hx.le, hd⟩
  have maps : ∀ j ∈ range (n / 2 ^ m),
      x0 + 2 ^ m * j ∈ (Icc 1 n).filter fun k => 2 ^ m ∣ i ^ k + k := by
    intro j hj
    rw [mem_range] at hj
    have le : 2 ^ m * (j + 1) ≤ n :=
      (Nat.mul_le_mul_left _ hj).trans (Nat.mul_div_le n (2 ^ m))
    rw [mul_add, mul_one] at le
    refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    exact ((two_period hi m x0 j).dvd_iff dvd_rfl).2 hd0
  have := card_le_card_of_injOn (fun j => x0 + 2 ^ m * j) maps
    (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h))
  rwa [card_range] at this

theorem two_pow_dvd_P (n i : ℕ) : 2 ^ (n !).factorization 2 ∣ P n i := by
  have k0 : ∀ k ∈ Icc 1 n, k ≠ 0 := fun k hk => by
    rw [mem_Icc] at hk
    omega
  have nz : ∀ k ∈ Icc 1 n, i ^ k + k ≠ 0 := fun k hk => by
    have := k0 k hk
    omega
  have Pz : P n i ≠ 0 := prod_ne_zero_iff.2 nz
  rw [prime_two.pow_dvd_iff_le_factorization Pz]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have fac : (n !).factorization 2 = ∑ k ∈ Icc 1 n, k.factorization 2 := by
      rw [← prod_Ico_id_eq_factorial, factorization_prod_apply]
      · rfl
      · intro x hx
        rw [mem_Ico] at hx
        omega
    rw [fac, P, factorization_prod_apply nz]
    refine sum_le_sum fun k hk => ?_
    rw [← prime_two.pow_dvd_iff_le_factorization (nz k hk)]
    refine dvd_add ?_ (ordProj_dvd k 2)
    exact (pow_dvd_pow 2 (factorization_lt 2 (k0 k hk)).le).trans
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hi) k)
  · set B := n + ∑ k ∈ Icc 1 n, (i ^ k + k) with hBdef
    have one : ∀ k ∈ Icc 1 n, (i ^ k + k).factorization 2
        = ((Icc 1 B).filter fun e => 2 ^ e ∣ i ^ k + k).card := by
      intro k hk
      have le : (i ^ k + k).factorization 2 ≤ B := by
        have h1 : i ^ k + k ≤ B :=
          (single_le_sum (f := fun k => i ^ k + k) (fun _ _ => Nat.zero_le _) hk).trans
            (Nat.le_add_left _ _)
        exact (factorization_lt 2 (nz k hk)).le.trans h1
      have e : (Icc 1 B).filter (fun e => 2 ^ e ∣ i ^ k + k)
          = Icc 1 ((i ^ k + k).factorization 2) := by
        ext e
        rw [mem_filter, mem_Icc, mem_Icc, prime_two.pow_dvd_iff_le_factorization (nz k hk)]
        omega
      rw [e, Nat.card_Icc, Nat.add_sub_cancel]
    have levels : (P n i).factorization 2
        = ∑ e ∈ Icc 1 B, ((Icc 1 n).filter fun k => 2 ^ e ∣ i ^ k + k).card := by
      rw [P, factorization_prod_apply nz, sum_congr rfl one]
      simp only [card_filter]
      exact sum_comm
    rw [factorization_factorial prime_two (b := n + 1)
      (Nat.lt_succ_of_le (Nat.log_le_self 2 n)), levels]
    refine (sum_le_sum fun e _ => two_count hi e n).trans (sum_le_sum_of_subset fun e he => ?_)
    rw [mem_Ico] at he
    rw [mem_Icc]
    omega

/-- Every term of A131685 is odd. -/
theorem odd_a (n : ℕ) : Odd (a n) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact not_dvd_a prime_two (two_pow_dvd_P n)

end A131685
