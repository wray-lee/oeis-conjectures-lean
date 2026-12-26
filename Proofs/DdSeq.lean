import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sequence `f n = a n / n!`

`a n` is the number of permutations of `n` letters without double descents.  Here `f` is defined by
the recurrence `∑ v j * f (n - j) = 0`, where `v j = c j / j!` and `c = 1, -1, 0, 1, -1, 0, ...`.
We show that the differences `d n` of `s n = f (n - 1) / f n` satisfy
`d (n + 1) = - κ * d n` with `0.47 ≤ κ ≤ 0.53` for all `n ≥ 18`.
All computations are over `ℚ`.
-/

namespace DoubleDescent

open Finset

/-- The period three sequence `1, -1, 0`. -/
def c (j : ℕ) : ℚ := if j % 3 = 0 then 1 else if j % 3 = 1 then -1 else 0

/-- Coefficients of the reciprocal of the generating function of `f`. -/
def v (j : ℕ) : ℚ := c j / (j.factorial : ℚ)

/-- `conv i [x₀, x₁, ...] = v i * x₀ + v (i + 1) * x₁ + ...`. -/
def conv : ℕ → List ℚ → ℚ
  | _, [] => 0
  | i, x :: l => v i * x + conv (i + 1) l

/-- The list `[f n, ..., f 0]`. -/
def fl : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => -(conv 1 (fl n)) :: fl n

/-- The normalized number of permutations without double descents. -/
def f (n : ℕ) : ℚ := (fl n).headD 0

/-- `s n = f (n - 1) / f n`, with `s 0 = 0`. -/
def s : ℕ → ℚ
  | 0 => 0
  | n + 1 => f n / f (n + 1)

/-- Differences of `s`. -/
def d (n : ℕ) : ℚ := s n - s (n - 1)

theorem conv_fl (n : ℕ) : ∀ i, conv i (fl n) = ∑ j ∈ range (n + 1), v (i + j) * f (n - j) := by
  induction n with
  | zero => intro i; simp [fl, conv, f]
  | succ n ih =>
    intro i
    have : fl (n + 1) = f (n + 1) :: fl n := rfl
    have e : ∑ j ∈ range (n + 1), v (i + 1 + j) * f (n - j) =
        ∑ j ∈ range (n + 1), v (i + (j + 1)) * f (n + 1 - (j + 1)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j by ring, show n + 1 - (j + 1) = n - j by omega]
    rw [this, conv, ih, e, sum_range_succ' _ (n + 1), add_comm, add_zero, Nat.sub_zero]

theorem f_zero : f 0 = 1 := rfl

theorem f_rec (n : ℕ) (hn : 1 ≤ n) : ∑ j ∈ range (n + 1), v j * f (n - j) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := conv_fl (n + 1) 0
  simp only [zero_add] at h
  rw [← h]
  have : fl (n + 1) = f (n + 1) :: fl n := rfl
  have hf : f (n + 1) = -(conv 1 (fl n)) := rfl
  rw [this, conv, hf]
  simp [v, c]

/-- Numerators of a polynomial multiplier with denominator `10 ^ 11`. -/
def Nl : List ℤ := [100000000000, 58621732432, 24449468105, 7782801439, 2179179367, 546840200,
  129545576, 29054605, 6387414, 1347558, 286436, 54131, 9337, 1265, 124]

def Nv (i : ℕ) : ℚ := (Nl.getD i 0 : ℤ) / 10 ^ 11

/-- Coefficients of the product of the multiplier with `∑ v j x ^ j`. -/
def g (j : ℕ) : ℚ := ∑ i ∈ range 15, Nv i * (if i ≤ j then v (j - i) else 0)

theorem g_rec (m : ℕ) (hm : 15 ≤ m) : ∑ j ∈ range (m + 1), g j * f (m - j) = 0 := by
  simp only [g, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hi : i < 15 := mem_range.1 hi
  rw [show m + 1 = i + (m - i + 1) by omega, sum_range_add]
  have h1 : ∑ x ∈ range i, Nv i * (if i ≤ x then v (x - i) else 0) * f (m - x) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have := mem_range.1 hx
    rw [ite_eq_right (by omega)]; ring
  rw [h1, zero_add]
  have h2 := f_rec (m - i) (by omega)
  calc _ = Nv i * ∑ j ∈ range (m - i + 1), v j * f (m - i - j) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [ite_eq_left (by omega), show i + x - i = x by omega, show m - (i + x) = m - i - x by omega]
        ring
    _ = 0 := by rw [h2, mul_zero]

theorem f_mul_s (n : ℕ) (h : f (n + 1) ≠ 0) : f (n + 1) * s (n + 1) = f n := by
  simp only [s]; field_simp

theorem g_rec' (m : ℕ) (hm : 16 ≤ m) (h : ∀ k ≤ m, f k ≠ 0) :
    ∑ j ∈ range (m + 1), g j * (f (m - j) * s (m - j)) = 0 := by
  rw [sum_range_succ]
  have h0 : s (m - m) = 0 := by rw [Nat.sub_self]; rfl
  rw [h0, mul_zero, mul_zero, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  rw [← g_rec m (by omega)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [show m + 1 - j = (m - j) + 1 by omega, f_mul_s _ (h _ (by omega))]

/-- Comparison of partial sums with a geometric tail. -/
theorem tail_bound (a : ℕ → ℚ) (J : ℕ) (A r : ℚ) (ha : ∀ j, 0 ≤ a j) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hr1 : r < 1) (h : ∀ j, J ≤ j → a j ≤ A * r ^ j) (M : ℕ) :
    ∑ j ∈ range M, a j ≤ ∑ j ∈ range J, a j + A * r ^ J / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  have key : ∀ K, ∑ j ∈ range (J + K), a j ≤
      ∑ j ∈ range J, a j + A * r ^ J * (1 - r ^ K) / (1 - r) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← add_assoc, sum_range_succ]
      have h2 := h (J + K) (by omega)
      have h3 : A * r ^ J * (1 - r ^ (K + 1)) / (1 - r) =
          A * r ^ J * (1 - r ^ K) / (1 - r) + A * r ^ (J + K) := by
        field_simp; ring
      linarith
  calc _ ≤ ∑ j ∈ range (J + M), a j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => ha _
    _ ≤ _ := key M
    _ ≤ _ := by
      have : A * r ^ J * (1 - r ^ M) / (1 - r) ≤ A * r ^ J / (1 - r) := by
        apply div_le_div_of_nonneg_right _ h1.le
        have : 0 ≤ A * r ^ J := by positivity
        have : 0 ≤ r ^ M := by positivity
        nlinarith
      linarith

theorem abs_c_le (j : ℕ) : |c j| ≤ 1 := by
  unfold c; split_ifs <;> simp

theorem abs_v_le (j : ℕ) : |v j| ≤ 1 / (j.factorial : ℚ) := by
  unfold v
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_c_le j) (by positivity)

theorem inv_fact_le (k : ℕ) :
    1 / ((12 + k).factorial : ℚ) ≤ (12 ^ 12 / (Nat.factorial 12 : ℚ)) * (1 / 12) ^ (12 + k) := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ (1 / 12 : ℚ), ← mul_assoc]
    push_cast
    have h1 : (1 : ℚ) / ((12 + k + 1) * ((12 + k).factorial : ℚ)) =
        1 / ((12 + k).factorial : ℚ) * (1 / (12 + k + 1)) := by field_simp
    rw [h1]
    have h2 : (1 : ℚ) / (12 + k + 1) ≤ 1 / 12 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℚ) ≤ k := by positivity
      linarith
    exact mul_le_mul ih h2 (by positivity) (by positivity)

def gK : ℚ := (12 ^ 12 / (Nat.factorial 12 : ℚ)) * ∑ i ∈ range 15, |Nv i| * 12 ^ i

theorem abs_g_le (j : ℕ) (hj : 26 ≤ j) : |g j| ≤ gK * (1 / 12) ^ j := by
  unfold g gK
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi : i < 15 := mem_range.1 hi
  rw [ite_eq_left (by omega), abs_mul]
  obtain ⟨k, rfl⟩ : ∃ k, j = i + (12 + k) := ⟨j - i - 12, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h := (abs_v_le (12 + k)).trans (inv_fact_le k)
  have e : (12 ^ 12 / (Nat.factorial 12 : ℚ)) * (|Nv i| * 12 ^ i) * (1 / 12) ^ (i + (12 + k)) =
      |Nv i| * ((12 ^ 12 / (Nat.factorial 12 : ℚ)) * (1 / 12) ^ (12 + k)) := by
    rw [pow_add]
    have : (12 : ℚ) ^ i * (1 / 12) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc _ = |Nv i| * ((12 ^ 12 / (Nat.factorial 12 : ℚ)) * (1 / 12) ^ (12 + k)) *
          (12 ^ i * (1 / 12) ^ i) := by ring
      _ = _ := by rw [this, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The weighted tail of `g`. -/
def t : ℚ := 85 / 28

theorem gK_nonneg : 0 ≤ gK := by
  unfold gK
  have : 0 ≤ ∑ i ∈ range 15, |Nv i| * (12 : ℚ) ^ i :=
    sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)
  positivity

theorem g_num : ∑ i ∈ range 23, |g (i + 3)| * t ^ (i + 3) +
    gK * (t / 12) ^ 3 * (t / 12) ^ 23 / (1 - t / 12) ≤ 5653 / 100000 := by
  decide +kernel

theorem g_tail (M : ℕ) : ∑ i ∈ range M, |g (i + 3)| * t ^ (i + 3) ≤ 5653 / 100000 := by
  refine (tail_bound (fun i => |g (i + 3)| * t ^ (i + 3)) 23 (gK * (t / 12) ^ 3) (t / 12)
    (fun j => mul_nonneg (abs_nonneg _) (by unfold t; positivity))
    (mul_nonneg gK_nonneg (by unfold t; positivity)) (by unfold t; norm_num)
    (by unfold t; norm_num) ?_ M).trans g_num
  intro j hj
  have h := mul_le_mul_of_nonneg_right (abs_g_le (j + 3) (by omega))
    (show 0 ≤ t ^ (j + 3) by unfold t; positivity)
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, ← mul_pow, mul_assoc, ← pow_add, add_comm 3 j]
  congr 2; ring

theorem g_zero : g 0 = 1 := by decide +kernel
theorem g_one : -(41378268 / 100000000) ≤ g 1 ∧ g 1 ≤ -(41378267 / 100000000) := by
  decide +kernel
theorem g_two : -(34172265 / 100000000) ≤ g 2 ∧ g 2 ≤ -(34172264 / 100000000) := by
  decide +kernel

/-- The invariant. -/
structure Inv (n : ℕ) : Prop where
  near : |s n - s 18| + 2 * |d n| ≤ 7 / 1000000
  pos : ∀ m < n + 1, 0 < f m
  le : ∀ m < n + 1, s m ≤ 17 / 14
  nz : d n ≠ 0
  dom : ∀ m < n + 1, |s n - s m| ≤ 11 / 10 * (5 / 2) ^ (n - m) * |d n|

theorem inv_base : Inv 18 where
  near := by decide +kernel
  pos := by decide +kernel
  le := by decide +kernel
  nz := by decide +kernel
  dom := by decide +kernel

theorem s18 : 120919 / 100000 ≤ s 18 ∧ s 18 ≤ 120920 / 100000 := by decide +kernel

theorem f_ratio (n : ℕ) (hp : ∀ m < n + 1, 0 < f m) (hl : ∀ m < n + 1, s m ≤ 17 / 14) :
    ∀ i ≤ n, f (n - i) ≤ (17 / 14) ^ i * f n := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := f_mul_s (n - (i + 1)) (hp _ (by omega)).ne'
    have h3 := hl (n - (i + 1) + 1) (by omega)
    have h4 := hp (n - (i + 1) + 1) (by omega)
    rw [show n - (i + 1) + 1 = n - i by omega] at h2 h3 h4
    rw [← h2, pow_succ]
    calc f (n - i) * s (n - i) ≤ f (n - i) * (17 / 14) := mul_le_mul_of_nonneg_left h3 h4.le
      _ ≤ ((17 / 14) ^ i * f n) * (17 / 14) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = _ := by ring

theorem split3 (F : ℕ → ℚ) (n : ℕ) (hn : 1 ≤ n) : ∑ j ∈ range (n + 1 + 1), F j =
    F 0 + F 1 + F 2 + ∑ i ∈ range (n - 1), F (i + 3) := by
  rw [show n + 1 + 1 = 3 + (n - 1) by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [add_comm]

set_option maxHeartbeats 2000000 in
-- one long proof: all estimates of the induction step share the same local facts
theorem Inv.step {n : ℕ} (hn : 18 ≤ n) (H : Inv n) :
    Inv (n + 1) ∧ ∃ k : ℚ, 47 / 100 ≤ k ∧ k ≤ 53 / 100 ∧ d (n + 1) = -k * d n := by
  obtain ⟨near, pos, le, nz, dom⟩ := H
  have fn := pos n (by omega)
  have fn1 := pos (n - 1) (by omega)
  have hs18 := s18
  have hg1 := g_one
  have hg2 := g_two
  have dpos : 0 < |d n| := abs_pos.2 nz
  have sn := abs_le.1 (show |s n - s 18| ≤ 7 / 1000000 by linarith)
  have hsn : f n * s n = f (n - 1) := by
    have := f_mul_s (n - 1) (pos _ (by omega)).ne'
    rwa [show n - 1 + 1 = n by omega] at this
  -- first estimate of the ratio
  have r1 := g_rec (n + 1) (by omega)
  rw [split3 _ n (by omega), g_zero] at r1
  have b1 : |∑ i ∈ range (n - 1), g (i + 3) * f (n + 1 - (i + 3))| ≤ 299 / 100000 * f n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ range (n - 1), |g (i + 3)| * t ^ (i + 3) * (f n * (14 / 17 * (2 / 5) ^ 3)) := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          have h1 := f_ratio n pos le (i + 2) (by omega)
          rw [show n - (i + 2) = n + 1 - (i + 3) by omega] at h1
          rw [abs_mul, abs_of_pos (pos _ (by omega)), mul_assoc]
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
          have e : t ^ (i + 3) * (f n * (14 / 17 * (2 / 5) ^ 3)) =
              (17 / 14) ^ (i + 2) * f n * (5 / 2) ^ i := by
            rw [show t = 17 / 14 * (5 / 2) by unfold t; norm_num, mul_pow, pow_add (5 / 2 : ℚ) i 3,
              show i + 3 = i + 2 + 1 by ring, pow_succ (17 / 14 : ℚ) (i + 2)]
            ring
          rw [e]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ 5653 / 100000 * (f n * (14 / 17 * (2 / 5) ^ 3)) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (g_tail _) (by positivity)
      _ ≤ _ := by nlinarith
  have b1' := abs_le.1 b1
  rw [show n + 1 - 0 = n + 1 by omega, show n + 1 - 1 = n by omega,
    show n + 1 - 2 = n - 1 by omega, ← hsn] at r1
  have lo : 14 / 17 * f n ≤ f (n + 1) := by
    have h1 : g 1 * f n ≤ -(41378267 / 100000000) * f n := mul_le_mul_of_nonneg_right hg1.2 fn.le
    have h2 : g 2 * (f n * s n) ≤ -(34172264 / 100000000) * (f n * (120918 / 100000)) := by
      have h3 : f n * (120918 / 100000) ≤ f n * s n :=
        mul_le_mul_of_nonneg_left (by linarith) fn.le
      nlinarith
    linarith
  have hi : f (n + 1) ≤ 83 / 100 * f n := by
    have h1 : -(41378268 / 100000000) * f n ≤ g 1 * f n := mul_le_mul_of_nonneg_right hg1.1 fn.le
    have h2 : -(34172265 / 100000000) * (f n * (120921 / 100000)) ≤ g 2 * (f n * s n) := by
      have h3 : f n * s n ≤ f n * (120921 / 100000) :=
        mul_le_mul_of_nonneg_left (by linarith) fn.le
      have h4 : 0 ≤ f n * s n := by rw [hsn]; exact fn1.le
      nlinarith
    linarith
  have fN : 0 < f (n + 1) := by linarith
  have pos' : ∀ m < n + 1 + 1, 0 < f m := by
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact pos m h
    · exact fN
  have sN : s (n + 1) = f n / f (n + 1) := rfl
  have sup : s (n + 1) ≤ 17 / 14 := by rw [sN, div_le_iff₀ fN]; linarith
  have slo : 100 / 83 ≤ s (n + 1) := by rw [sN, le_div_iff₀ fN]; linarith
  have le' : ∀ m < n + 1 + 1, s m ≤ 17 / 14 := by
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact le m h
    · exact sup
  -- the relation for the differences
  have r2 := g_rec' (n + 1) (by omega) (fun k hk => (pos' k (by omega)).ne')
  have r3 : ∑ j ∈ range (n + 1 + 1), g j * (f (n + 1 - j) * (s (n + 1 - j) - s n)) = 0 := by
    have r1' := g_rec (n + 1) (by omega)
    calc _ = ∑ j ∈ range (n + 1 + 1), g j * (f (n + 1 - j) * s (n + 1 - j)) -
          s n * ∑ j ∈ range (n + 1 + 1), g j * f (n + 1 - j) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [r2, r1']; ring
  rw [split3 _ n (by omega), g_zero] at r3
  have b2 : |∑ i ∈ range (n - 1), g (i + 3) * (f (n + 1 - (i + 3)) * (s (n + 1 - (i + 3)) - s n))|
      ≤ 249 / 10000 * (f (n + 1) * |d n|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ range (n - 1), |g (i + 3)| * t ^ (i + 3) *
          (11 / 25 * (f (n + 1) * |d n|)) := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          have h1 := f_ratio (n + 1) pos' le' (i + 3) (by omega)
          have h2 := dom (n + 1 - (i + 3)) (by omega)
          rw [show n - (n + 1 - (i + 3)) = i + 2 by omega, abs_sub_comm] at h2
          rw [abs_mul, abs_mul, abs_of_pos (pos _ (by omega)), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
          rw [show t = 17 / 14 * (5 / 2) by unfold t; norm_num, mul_pow,
            pow_succ (5 / 2 : ℚ) (i + 2)]
          ring
      _ ≤ 5653 / 100000 * (11 / 25 * (f (n + 1) * |d n|)) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (g_tail _) (by positivity)
      _ ≤ _ := by
          have : 0 < f (n + 1) * |d n| := by positivity
          nlinarith
  set R := ∑ i ∈ range (n - 1), g (i + 3) * (f (n + 1 - (i + 3)) * (s (n + 1 - (i + 3)) - s n))
    with hR
  rw [show n + 1 - 0 = n + 1 by omega, show n + 1 - 1 = n by omega,
    show n + 1 - 2 = n - 1 by omega, sub_self, mul_zero, mul_zero, add_zero] at r3
  have hd1 : d (n + 1) = s (n + 1) - s n := rfl
  have hd0 : d n = s n - s (n - 1) := rfl
  have fs : f (n - 1) = f (n + 1) * (s (n + 1) * s n) := by
    rw [← hsn, sN]; field_simp
  have key : d (n + 1) = g 2 * (s (n + 1) * s n) * d n - R / f (n + 1) := by
    have : f (n + 1) * d (n + 1) = f (n + 1) * (g 2 * (s (n + 1) * s n) * d n) - R := by
      rw [hd1, hd0]; rw [fs] at r3; linarith
    field_simp; linarith
  have hq : |R / f (n + 1) / d n| ≤ 249 / 10000 := by
    rw [abs_div, abs_div, abs_of_pos fN, div_div, div_le_iff₀ (by positivity)]
    exact b2
  have hq' := abs_le.1 hq
  have p1 : 1456 / 1000 ≤ s (n + 1) * s n := by nlinarith
  have p2 : s (n + 1) * s n ≤ 14685 / 10000 := by nlinarith
  refine and_comm.1 ⟨⟨-(g 2) * (s (n + 1) * s n) + R / f (n + 1) / d n, by nlinarith, by nlinarith,
    by rw [key]; field_simp; ring⟩, ?_⟩
  obtain ⟨k, k1, k2, hk⟩ : ∃ k : ℚ, 47 / 100 ≤ k ∧ k ≤ 53 / 100 ∧ d (n + 1) = -k * d n :=
    ⟨-(g 2) * (s (n + 1) * s n) + R / f (n + 1) / d n, by nlinarith, by nlinarith,
      by rw [key]; field_simp; ring⟩
  have ak : |d (n + 1)| = k * |d n| := by
    rw [hk, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
  have nz' : d (n + 1) ≠ 0 := by rw [← abs_pos, ak]; exact mul_pos (by linarith) dpos
  refine ⟨?_, pos', le', nz', ?_⟩
  · have h1 : |s (n + 1) - s 18| ≤ |d (n + 1)| + |s n - s 18| := by
      rw [show s (n + 1) - s 18 = d (n + 1) + (s n - s 18) by rw [hd1]; ring]
      exact abs_add_le _ _
    nlinarith
  · intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · have h1 : |s (n + 1) - s m| ≤ |d (n + 1)| + |s n - s m| := by
        rw [show s (n + 1) - s m = d (n + 1) + (s n - s m) by rw [hd1]; ring]
        exact abs_add_le _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
      · have h2 := dom m h
        obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 := ⟨n - m - 1, by omega⟩
        rw [hj] at h2
        rw [show n + 1 - m = j + 1 + 1 by omega, pow_succ _ (j + 1)]
        have hB : (5 / 2 : ℚ) ≤ (5 / 2) ^ (j + 1) := by
          rw [pow_succ]
          have : (1 : ℚ) ≤ (5 / 2) ^ j := one_le_pow₀ (by norm_num)
          linarith
        generalize (5 / 2 : ℚ) ^ (j + 1) = B at h2 hB ⊢
        rw [ak] at h1 ⊢
        have : k + 11 / 10 * B ≤ 11 / 10 * (B * (5 / 2)) * k := by nlinarith
        nlinarith
      · rw [sub_self, abs_zero, add_zero] at h1
        rw [show m + 1 - m = 1 by omega]
        have := abs_nonneg (d (m + 1))
        linarith
    · rw [sub_self, abs_zero]; positivity

theorem inv_all (n : ℕ) (hn : 18 ≤ n) : Inv n :=
  Nat.le_induction inv_base (fun _ h ih => (ih.step h).1) n hn

end DoubleDescent
