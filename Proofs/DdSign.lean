import Proofs.DdSeq
import Mathlib.Tactic.IntervalCases

/-!
# The sign of the antisymmetric double sum

`E p q = ∑ j ≤ p, ∑ k ≤ q, c j * c k / (j + k + 3)! * f (p - j) * f (q - k) * (s (p - j) - s (q - k))`.
We prove `0 < (-1) ^ (p + 1) * E p q` for `1 ≤ p < q`.
-/

namespace DoubleDescent

open Finset

/-- The weights. -/
def w (j k : ℕ) : ℚ := c j * c k / ((j + k + 3).factorial : ℚ)

def E (p q : ℕ) : ℚ := ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1),
  w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k)))

theorem f_pos (m : ℕ) : 0 < f m := (inv_all (max m 18) (by omega)).pos m (by omega)

theorem s_le (m : ℕ) : s m ≤ 17 / 14 := (inv_all (max m 18) (by omega)).le m (by omega)

theorem small_facts : ∀ n < 18, 9 ≤ n → 47 / 100 ≤ -d (n + 1) / d n ∧ -d (n + 1) / d n ≤ 53 / 100 ∧
    d n ≠ 0 ∧ 1208 / 1000 ≤ s n ∧ s n ≤ 12115 / 10000 ∧
    ∀ j < n + 1, |s (n - j) - s n| ≤ 11 / 10 * (5 / 2) ^ j * |d n| := by
  decide +kernel

theorem d_ne (n : ℕ) (hn : 9 ≤ n) : d n ≠ 0 := by
  rcases Nat.lt_or_ge n 18 with h | h
  · exact (small_facts n h hn).2.2.1
  · exact (inv_all n h).nz

theorem kap (n : ℕ) (hn : 9 ≤ n) : ∃ k : ℚ, 47 / 100 ≤ k ∧ k ≤ 53 / 100 ∧ d (n + 1) = -k * d n := by
  rcases Nat.lt_or_ge n 18 with h | h
  · have H := small_facts n h hn
    refine ⟨_, H.1, H.2.1, ?_⟩
    have := H.2.2.1
    field_simp
  · exact ((inv_all n h).step h).2

theorem s_mem (n : ℕ) (hn : 9 ≤ n) : 1208 / 1000 ≤ s n ∧ s n ≤ 12115 / 10000 := by
  rcases Nat.lt_or_ge n 18 with h | h
  · exact ⟨(small_facts n h hn).2.2.2.1, (small_facts n h hn).2.2.2.2.1⟩
  · have h1 := (inv_all n h).near
    have h2 := abs_nonneg (d n)
    have h3 := abs_le.1 (show |s n - s 18| ≤ 7 / 1000000 by linarith)
    have h4 := s18
    constructor <;> linarith

theorem dom' (n : ℕ) (hn : 9 ≤ n) (j : ℕ) (hj : j ≤ n) :
    |s (n - j) - s n| ≤ 11 / 10 * (5 / 2) ^ j * |d n| := by
  rcases Nat.lt_or_ge n 18 with h | h
  · exact (small_facts n h hn).2.2.2.2.2 j (by omega)
  · have := (inv_all n h).dom (n - j) (by omega)
    rwa [show n - (n - j) = j by omega, abs_sub_comm] at this

theorem d_sign (n : ℕ) (hn : 9 ≤ n) : 0 < (-1) ^ (n + 1) * d n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    obtain ⟨k, k1, k2, hk⟩ := kap n hn
    rw [hk, pow_succ]
    have : (-1) ^ (n + 1) * -1 * (-k * d n) = k * ((-1) ^ (n + 1) * d n) := by ring
    rw [this]
    exact mul_pos (by linarith) ih

theorem z_bound (r : ℕ) : ∀ n, 9 ≤ n → ∃ z : ℚ, 0 ≤ z ∧ z ≤ 53 / 100 ∧
    (1 ≤ r → 2209 / 10000 ≤ z) ∧ s n - s (n + r) = z * d n := by
  induction r with
  | zero => intro n _; exact ⟨0, le_rfl, by norm_num, by omega, by simp⟩
  | succ r ih =>
    intro n hn
    obtain ⟨z, z0, z1, -, hz⟩ := ih (n + 1) (by omega)
    obtain ⟨k, k1, k2, hk⟩ := kap n hn
    have hd : d (n + 1) = s (n + 1) - s n := rfl
    refine ⟨k * (1 - z), by nlinarith, by nlinarith, fun _ => by nlinarith, ?_⟩
    rw [show n + (r + 1) = n + 1 + r by ring]
    have : s n - s (n + 1 + r) = -d (n + 1) + (s (n + 1) - s (n + 1 + r)) := by rw [hd]; ring
    rw [this, hz, hk]; ring

theorem d_le (r : ℕ) (n : ℕ) (hn : 9 ≤ n) : |d (n + 1 + r)| ≤ 53 / 100 * |d n| := by
  induction r with
  | zero =>
    obtain ⟨k, k1, k2, hk⟩ := kap n hn
    rw [add_zero, hk, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
  | succ r ih =>
    obtain ⟨k, k1, k2, hk⟩ := kap (n + 1 + r) (by omega)
    rw [← add_assoc, hk, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    have := abs_nonneg (d (n + 1 + r))
    nlinarith

/-- Bounds for `|s (n - j) - s n| / |d n|`. -/
def U (j : ℕ) : ℚ := if j = 0 then 0 else if j = 1 then 1 else if j = 3 then 36 / 10 else
  if j = 4 then 65 / 10 else 11 / 10 * (5 / 2) ^ j

theorem U_small : ∀ n < 12, 9 ≤ n → |s (n - 3) - s n| ≤ 36 / 10 * |d n| ∧
    |s (n - 4) - s n| ≤ 65 / 10 * |d n| := by decide +kernel

theorem inv_kap (n : ℕ) (hn : 9 ≤ n) :
    ∃ x : ℚ, 188 / 100 ≤ x ∧ x ≤ 213 / 100 ∧ d n = -x * d (n + 1) := by
  obtain ⟨k, k1, k2, hk⟩ := kap n hn
  have k0 : 0 < k := by linarith
  refine ⟨1 / k, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ k0]; linarith
  · rw [div_le_iff₀ k0]; linarith
  · rw [hk]; field_simp

theorem U_big (n : ℕ) (hn : 12 ≤ n) : |s (n - 3) - s n| ≤ 36 / 10 * |d n| ∧
    |s (n - 4) - s n| ≤ 65 / 10 * |d n| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x, x1, x2, hx⟩ := inv_kap (n + 11) (by omega)
  obtain ⟨y, y1, y2, hy⟩ := inv_kap (n + 10) (by omega)
  obtain ⟨u, u1, u2, hu⟩ := inv_kap (n + 9) (by omega)
  have e1 : d (n + 12) = s (n + 12) - s (n + 11) := rfl
  have e2 : d (n + 11) = s (n + 11) - s (n + 10) := rfl
  have e3 : d (n + 10) = s (n + 10) - s (n + 9) := rfl
  have e4 : d (n + 9) = s (n + 9) - s (n + 8) := rfl
  simp only [show n + 11 + 1 = n + 12 from rfl, show n + 10 + 1 = n + 11 from rfl,
    show n + 9 + 1 = n + 10 from rfl] at hx hy hu
  have xy1 : 188 / 100 * (188 / 100) ≤ x * y := by nlinarith
  have xy2 : x * y - x ≤ 213 / 100 * (113 / 100) := by nlinarith
  have xy0 : 0 ≤ x * (y - 1) := mul_nonneg (by linarith) (by linarith)
  constructor
  · rw [show n + 12 - 3 = n + 9 by omega,
      show s (n + 9) - s (n + 12) = -(1 + (x * y - x)) * d (n + 12) by
        rw [show s (n + 9) - s (n + 12) = -(d (n + 12) + d (n + 11) + d (n + 10)) by
          rw [e1, e2, e3]; ring, hy, hx]; ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_neg, abs_of_nonneg (by nlinarith)]; linarith
  · rw [show n + 12 - 4 = n + 8 by omega,
      show s (n + 8) - s (n + 12) = (x * (1 + (u * y - y)) - 1) * d (n + 12) by
        rw [show s (n + 8) - s (n + 12) = -(d (n + 12) + d (n + 11) + d (n + 10) + d (n + 9)) by
          rw [e1, e2, e3, e4]; ring, hu, hy, hx]; ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have a1 : 0 ≤ u * y - y := by nlinarith
    have a2 : u * y - y ≤ 113 / 100 * (213 / 100) := by nlinarith
    rw [abs_of_nonneg (by nlinarith)]; nlinarith

theorem U_bound (n : ℕ) (hn : 9 ≤ n) (j : ℕ) (hj : j ≤ n) :
    |s (n - j) - s n| ≤ U j * |d n| := by
  have H : |s (n - 3) - s n| ≤ 36 / 10 * |d n| ∧ |s (n - 4) - s n| ≤ 65 / 10 * |d n| := by
    rcases Nat.lt_or_ge n 12 with h | h
    · exact U_small n h hn
    · exact U_big n h
  unfold U
  split_ifs with h0 h1 h3 h4
  · subst h0; simp
  · subst h1; rw [abs_sub_comm, one_mul]; exact le_rfl
  · subst h3; exact H.1
  · subst h4; exact H.2
  · exact dom' n hn j hj

theorem U_nonneg (j : ℕ) : 0 ≤ U j := by unfold U; split_ifs <;> positivity

theorem U_le (j : ℕ) : U j ≤ 11 / 10 * (5 / 2) ^ j := by
  unfold U
  split_ifs with h0 h1 h3 h4
  · positivity
  · subst h1; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · exact le_rfl

/-- Majorant of the terms outside the leading block. -/
def M (j k : ℕ) : ℚ := if j < 2 ∧ k < 2 then 0 else
  |w j k| * ((17 / 14) ^ (j + k) * (U j + 53 / 100 + 53 / 100 * U k))

theorem M_nonneg (j k : ℕ) : 0 ≤ M j k := by
  unfold M
  have := U_nonneg j
  have := U_nonneg k
  split_ifs
  · exact le_rfl
  · positivity

theorem t_pow (m : ℕ) (hm : 10 ≤ m) : t ^ m / ((m + 3).factorial : ℚ) ≤ (1 / 3) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [show m + 1 + 3 = m + 3 + 1 by ring, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have h1 : t ^ m * t / (((m : ℚ) + 3 + 1) * ((m + 3).factorial : ℚ)) =
        t ^ m / ((m + 3).factorial : ℚ) * (t / (m + 3 + 1)) := by field_simp
    rw [h1]
    have hm' : (10 : ℚ) ≤ m := by exact_mod_cast hm
    have h2 : t / ((m : ℚ) + 3 + 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith)]; unfold t; linarith
    exact mul_le_mul ih h2 (by unfold t; positivity) (by positivity)

theorem abs_w_le (j k : ℕ) : |w j k| ≤ 1 / ((j + k + 3).factorial : ℚ) := by
  unfold w
  rw [abs_div, Nat.abs_cast, abs_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_one₀ (abs_c_le j) (abs_nonneg _) (abs_c_le k)) (by positivity)

theorem M_tail (j k : ℕ) (h : 10 ≤ j + k) : M j k ≤ 9 / 4 * (1 / 3) ^ j * (1 / 3) ^ k := by
  unfold M
  rw [ite_eq_right (by omega)]
  have h1 := U_le j
  have h2 := U_le k
  have b1 : (5 / 2 : ℚ) ^ j ≤ (5 / 2) ^ (j + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : (5 / 2 : ℚ) ^ k ≤ (5 / 2) ^ (j + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b3 : (1 : ℚ) ≤ (5 / 2) ^ (j + k) := one_le_pow₀ (by norm_num)
  have h3 : U j + 53 / 100 + 53 / 100 * U k ≤ 9 / 4 * (5 / 2) ^ (j + k) := by linarith
  have h4 := U_nonneg j
  have h5 := U_nonneg k
  calc _ ≤ 1 / ((j + k + 3).factorial : ℚ) *
        ((17 / 14) ^ (j + k) * (9 / 4 * (5 / 2) ^ (j + k))) :=
        mul_le_mul (abs_w_le j k) (mul_le_mul_of_nonneg_left h3 (by positivity))
          (by positivity) (by positivity)
    _ = 9 / 4 * (t ^ (j + k) / ((j + k + 3).factorial : ℚ)) := by
        rw [show t = 17 / 14 * (5 / 2) by unfold t; norm_num, mul_pow]; ring
    _ ≤ 9 / 4 * (1 / 3) ^ (j + k) := mul_le_mul_of_nonneg_left (t_pow _ h) (by norm_num)
    _ = _ := by rw [pow_add]; ring

theorem M_num : ∑ j ∈ range 10, (∑ k ∈ range 10, M j k +
      9 / 4 * (1 / 3) ^ j * (1 / 3) ^ 10 / (1 - 1 / 3)) +
    27 / 8 * (1 / 3) ^ 10 / (1 - 1 / 3) ≤ 32 / 1000 := by decide +kernel

theorem M_sum (P Q : ℕ) : ∑ j ∈ range P, ∑ k ∈ range Q, M j k ≤ 32 / 1000 := by
  have h1 : ∀ j, ∑ k ∈ range Q, M j k ≤ ∑ k ∈ range 10, M j k +
      9 / 4 * (1 / 3) ^ j * (1 / 3) ^ 10 / (1 - 1 / 3) := fun j =>
    tail_bound (M j) 10 (9 / 4 * (1 / 3) ^ j) (1 / 3) (M_nonneg j) (by positivity) (by norm_num)
      (by norm_num) (fun k hk => M_tail j k (by omega)) Q
  refine (sum_le_sum fun j _ => h1 j).trans ((tail_bound _ 10 (27 / 8) (1 / 3) (fun j => ?_)
    (by norm_num) (by norm_num) (by norm_num) (fun j hj => ?_) P).trans M_num)
  · have : 0 ≤ ∑ k ∈ range 10, M j k := sum_nonneg fun k _ => M_nonneg j k
    have : (0 : ℚ) ≤ 9 / 4 * (1 / 3) ^ j * (1 / 3) ^ 10 / (1 - 1 / 3) := by
      apply div_nonneg (by positivity) (by norm_num)
    linarith
  · have h2 : ∑ k ∈ range 10, M j k ≤ ∑ k ∈ range 10, 9 / 4 * (1 / 3 : ℚ) ^ j * (1 / 3) ^ k :=
      sum_le_sum fun k _ => M_tail j k (by omega)
    rw [← mul_sum] at h2
    have h3 : ∑ k ∈ range 10, (1 / 3 : ℚ) ^ k + (1 / 3) ^ 10 / (1 - 1 / 3) = 3 / 2 := by
      norm_num [sum_range_succ]
    have h4 : (0 : ℚ) ≤ (1 / 3) ^ j := by positivity
    calc _ ≤ 9 / 4 * (1 / 3 : ℚ) ^ j *
          (∑ k ∈ range 10, (1 / 3 : ℚ) ^ k + (1 / 3) ^ 10 / (1 - 1 / 3)) := by
          rw [mul_add, mul_div_assoc]; linarith
      _ = _ := by rw [h3]; ring

theorem f_ratio' (n i : ℕ) (hi : i ≤ n) : f (n - i) ≤ (17 / 14) ^ i * f n :=
  f_ratio n (fun m _ => f_pos m) (fun m _ => s_le m) i hi

theorem split_block (F : ℕ → ℕ → ℚ) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), F j k = F 0 0 + F 0 1 + F 1 0 + F 1 1 +
      ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j < 2 ∧ k < 2 then 0 else F j k := by
  have h : ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), (if j < 2 ∧ k < 2 then F j k else 0) =
      F 0 0 + F 0 1 + F 1 0 + F 1 1 := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [show p + 1 + 1 = 2 + p by ring, show q + 1 + 1 = 2 + q by ring, sum_range_add]
    have e1 : ∀ x, ¬ 2 + x ≤ 1 := fun x => by omega
    have e2 : ∀ x, ¬ 2 + x < 2 := fun x => by omega
    simp [sum_range_add, sum_range_succ, e1, e2]
    ring
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem core (a b z y : ℚ) (a1 : 1208 / 1000 ≤ a) (a2 : a ≤ 12115 / 10000)
    (b1 : 1208 / 1000 ≤ b) (b2 : b ≤ 12115 / 10000) (z1 : 2209 / 10000 ≤ z)
    (y0 : 0 ≤ y) (y1 : y ≤ 53 / 100) :
    43 / 1000 ≤
      1 / 6 * z - 1 / 24 * b * y - 1 / 24 * a * (z - 1) + 1 / 120 * (a * b) * (y - 1) := by
  have h1 : a * b ≤ 12115 / 10000 * (12115 / 10000) := by nlinarith
  have h2 : 0 ≤ a * b := by nlinarith
  have h3 : a * b * (1 - y) ≤ 12115 / 10000 * (12115 / 10000) * (1 - y) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : b * y ≤ 12115 / 10000 * y := mul_le_mul_of_nonneg_right b2 y0
  have h5 : 0 ≤ (4 - a) * (z - 2209 / 10000) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem sign_large (p q : ℕ) (hp : 9 ≤ p) (hq : p < q) : 0 < (-1) ^ (p + 1) * E p q := by
  have fp := f_pos p
  have fq := f_pos q
  have D0 : 0 < |d p| := abs_pos.2 (d_ne p hp)
  have hs := d_sign p hp
  obtain ⟨r, rfl⟩ : ∃ r, q = p + 1 + r := ⟨q - p - 1, by omega⟩
  obtain ⟨z, -, z2, z1, hz⟩ := z_bound (r + 1) p hp
  obtain ⟨y, y0, y1, -, hy⟩ := z_bound r p hp
  have z1 := z1 (by omega)
  rw [show p + (r + 1) = p + 1 + r by ring] at hz
  have dq := d_le r p hp
  set q := p + 1 + r with hqd
  have hq1 : q - 1 = p + r := by omega
  have fp1 : f (p - 1) = f p * s p := by
    have := f_mul_s (p - 1) (f_pos _).ne'
    rw [show p - 1 + 1 = p by omega] at this; exact this.symm
  have fq1 : f (q - 1) = f q * s q := by
    have := f_mul_s (q - 1) (f_pos _).ne'
    rw [show q - 1 + 1 = q by omega] at this; exact this.symm
  have hd : d p = s p - s (p - 1) := rfl
  have rest : |∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j < 2 ∧ k < 2 then 0 else
      w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k)))| ≤
      32 / 1000 * (f p * f q * |d p|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), M j k * (f p * f q * |d p|) := by
          refine sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          have hj := mem_range.1 hj
          have hk := mem_range.1 hk
          unfold M
          split_ifs
          · simp
          · rw [abs_mul, mul_assoc |w j k|]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have u1 := U_bound p hp j (by omega)
            have u2 := U_bound q (by omega) k (by omega)
            have g1 := f_ratio' p j (by omega)
            have g2 := f_ratio' q k (by omega)
            have p1 := f_pos (p - j)
            have p2 := f_pos (q - k)
            have hU := U_nonneg k
            have e : s (p - j) - s (q - k) = (s (p - j) - s p) + z * d p - (s (q - k) - s q) := by
              rw [← hz]; ring
            have h1 : |s (p - j) - s (q - k)| ≤ (U j + 53 / 100 + 53 / 100 * U k) * |d p| := by
              rw [e]
              rw [sub_eq_add_neg]
              refine (abs_add_le _ _).trans ?_
              rw [abs_neg]
              have h2 := abs_add_le (s (p - j) - s p) (z * d p)
              have h3 : |z * d p| ≤ 53 / 100 * |d p| := by
                rw [abs_mul, abs_of_nonneg (by linarith)]
                exact mul_le_mul_of_nonneg_right z2 D0.le
              have h4 : U k * |d q| ≤ U k * (53 / 100 * |d p|) := mul_le_mul_of_nonneg_left dq hU
              linarith
            rw [abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2]
            calc _ ≤ ((17 / 14) ^ j * f p) * ((17 / 14) ^ k * f q) *
                  ((U j + 53 / 100 + 53 / 100 * U k) * |d p|) :=
                  mul_le_mul (mul_le_mul g1 g2 p2.le (by positivity)) h1 (abs_nonneg _)
                    (by positivity)
              _ = _ := by rw [pow_add]; ring
      _ = (∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), M j k) * (f p * f q * |d p|) := by
          simp only [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (M_sum _ _) (by positivity)
  have main := core (s p) (s q) z y (s_mem p hp).1 (s_mem p hp).2 (s_mem q (by omega)).1
    (s_mem q (by omega)).2 z1 y0 y1
  unfold E
  rw [split_block _ p q (by omega) (by omega)]
  set R := ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j < 2 ∧ k < 2 then (0 : ℚ) else
      w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k)))
  have w00 : w 0 0 = 1 / 6 := by decide +kernel
  have w01 : w 0 1 = -(1 / 24) := by decide +kernel
  have w10 : w 1 0 = -(1 / 24) := by decide +kernel
  have w11 : w 1 1 = 1 / 120 := by decide +kernel
  have e01 : s p - s (q - 1) = y * d p := by rw [hq1]; exact hy
  have e10 : s (p - 1) - s q = (z - 1) * d p := by
    rw [sub_mul, ← hz, hd]; ring
  have e11 : s (p - 1) - s (q - 1) = (y - 1) * d p := by
    rw [sub_mul, ← e01, hd]; ring
  simp only [Nat.sub_zero, w00, w01, w10, w11, e01, e10, e11, hz, fp1, fq1]
  have hσ : (-1) ^ (p + 1) * d p = |d p| := by
    rw [← abs_of_pos hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hR : -(32 / 1000 * (f p * f q * |d p|)) ≤ (-1) ^ (p + 1) * R := by
    have : |(-1) ^ (p + 1) * R| ≤ 32 / 1000 * (f p * f q * |d p|) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact rest
    exact (abs_le.1 this).1
  have P : 0 < f p * f q * |d p| := by positivity
  have := mul_le_mul_of_nonneg_right main P.le
  calc 0 < (43 / 1000 - 32 / 1000) * (f p * f q * |d p|) := by positivity
    _ ≤ (1 / 6 * z - 1 / 24 * s q * y - 1 / 24 * s p * (z - 1) + 1 / 120 * (s p * s q) * (y - 1)) *
        (f p * f q * |d p|) + (-1) ^ (p + 1) * R := by linarith
    _ = _ := by rw [← hσ]; ring

/-! ### Small values of `p` -/

def lo : ℚ := 1209191 / 1000000
def hi : ℚ := 1209206 / 1000000

theorem s_lohi (n : ℕ) (hn : 18 ≤ n) : lo ≤ s n ∧ s n ≤ hi := by
  have h1 := (inv_all n hn).near
  have h2 := abs_nonneg (d n)
  have h3 := abs_le.1 (show |s n - s 18| ≤ 7 / 1000000 by linarith)
  have h4 : lo + 7 / 1000000 ≤ s 18 ∧ s 18 + 7 / 1000000 ≤ hi := by decide +kernel
  constructor <;> linarith

theorem f_lohi (q : ℕ) : ∀ k, k + 17 ≤ q →
    lo ^ k * f q ≤ f (q - k) ∧ f (q - k) ≤ hi ^ k * f q := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := s_lohi (q - k) (by omega)
    have h5 := f_mul_s (q - (k + 1)) (f_pos _).ne'
    rw [show q - (k + 1) + 1 = q - k by omega] at h5
    have h6 := f_pos (q - k)
    have l0 : 0 < lo := by unfold lo; norm_num
    have fq := f_pos q
    rw [← h5, pow_succ, pow_succ]
    constructor
    · calc lo ^ k * lo * f q = lo ^ k * f q * lo := by ring
        _ ≤ f (q - k) * s (q - k) := mul_le_mul h1 h3 l0.le h6.le
    · calc f (q - k) * s (q - k) ≤ hi ^ k * f q * hi :=
            mul_le_mul h2 h4 (l0.le.trans h3) (by have : 0 < hi := by unfold hi; norm_num
                                                  positivity)
        _ = _ := by ring

/-- Coefficients of `f (q - k)` and of `f (q - k) * s (q - k)` in `E p q`. -/
def ca (p k : ℕ) : ℚ := ∑ j ∈ range (p + 1), w j k * (f (p - j) * s (p - j))
def cb (p k : ℕ) : ℚ := ∑ j ∈ range (p + 1), w j k * f (p - j)

theorem E_eq (p q : ℕ) : E p q =
    ∑ k ∈ range (q + 1), (ca p k * f (q - k) - cb p k * (f (q - k) * s (q - k))) := by
  unfold E ca cb
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Lower bound of the `k`-th term. -/
def val (p k : ℕ) : ℚ := (-1) ^ (p + 1) * (ca p k * lo ^ k - cb p k * lo ^ (k + 1)) -
  |ca p k| * (hi ^ k - lo ^ k) - |cb p k| * (hi ^ (k + 1) - lo ^ (k + 1))

theorem small_num : ∀ p < 9, 1 ≤ p →
    1 / 100000 < ∑ k ∈ range 9, val p k := by decide +kernel

theorem fs_le_one : ∀ m < 9, f m ≤ 1 ∧ 0 ≤ f m * s m ∧ f m * s m ≤ 1 := by decide +kernel

theorem abs_wsum_le (p k : ℕ) (hp : p < 9) (F : ℕ → ℚ) (hF : ∀ m < 9, 0 ≤ F m ∧ F m ≤ 1) :
    |∑ j ∈ range (p + 1), w j k * F (p - j)| ≤ 9 / ((k + 3).factorial : ℚ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ j ∈ range (p + 1), 1 / ((k + 3).factorial : ℚ) := by
        refine sum_le_sum fun j _ => ?_
        have h := hF (p - j) (by omega)
        rw [abs_mul, abs_of_nonneg h.1]
        have h1 : 1 / ((j + k + 3).factorial : ℚ) ≤ 1 / ((k + 3).factorial : ℚ) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.factorial_le (by omega))
        calc _ ≤ |w j k| * 1 := mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact (abs_w_le j k).trans h1
    _ = (p + 1) * (1 / ((k + 3).factorial : ℚ)) := by simp
    _ ≤ 9 * (1 / ((k + 3).factorial : ℚ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((p + 1 : ℕ) : ℚ) ≤ (9 : ℕ) := by exact_mod_cast hp
        exact_mod_cast this
    _ = _ := by ring

theorem sh_pow (m : ℕ) (hm : 9 ≤ m) :
    (17 / 14 : ℚ) ^ m / ((m + 3).factorial : ℚ) ≤ 1 / 4000 * (1 / 3) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [show m + 1 + 3 = m + 3 + 1 by ring, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have h1 : (17 / 14 : ℚ) ^ m * (17 / 14) / (((m : ℚ) + 3 + 1) * ((m + 3).factorial : ℚ)) =
        (17 / 14) ^ m / ((m + 3).factorial : ℚ) * ((17 / 14) / (m + 3 + 1)) := by field_simp
    rw [h1, ← mul_assoc]
    have hm' : (9 : ℚ) ≤ m := by exact_mod_cast hm
    have h2 : (17 / 14 : ℚ) / ((m : ℚ) + 3 + 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul ih h2 (by positivity) (by positivity)

theorem sign_small_large (p q : ℕ) (hp : p < 9) (hp1 : 1 ≤ p) (hq : 26 ≤ q) :
    0 < (-1) ^ (p + 1) * E p q := by
  have fq := f_pos q
  rw [E_eq, show q + 1 = 9 + (q - 8) by omega, sum_range_add, mul_add]
  have hσ : |(-1 : ℚ) ^ (p + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have h1 : (∑ k ∈ range 9, val p k) * f q ≤ (-1) ^ (p + 1) *
      ∑ k ∈ range 9, (ca p k * f (q - k) - cb p k * (f (q - k) * s (q - k))) := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.1 hk
    have a1 := f_lohi q k (by omega)
    have a2 := f_lohi q (k + 1) (by omega)
    have h5 := f_mul_s (q - (k + 1)) (f_pos _).ne'
    rw [show q - (k + 1) + 1 = q - k by omega] at h5
    rw [h5]
    have b1 : -(|ca p k| * ((hi ^ k - lo ^ k) * f q)) ≤
        (-1) ^ (p + 1) * (ca p k * (f (q - k) - lo ^ k * f q)) := by
      refine (abs_le.1 ?_).1
      rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 a1.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [a1.2]) (abs_nonneg _)
    have b2 : (-1) ^ (p + 1) * (cb p k * (f (q - (k + 1)) - lo ^ (k + 1) * f q)) ≤
        |cb p k| * ((hi ^ (k + 1) - lo ^ (k + 1)) * f q) := by
      refine (abs_le.1 ?_).2
      rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 a2.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [a2.2]) (abs_nonneg _)
    unfold val
    linarith
  have h2 : |(-1) ^ (p + 1) * ∑ i ∈ range (q - 8), (ca p (9 + i) * f (q - (9 + i)) -
      cb p (9 + i) * (f (q - (9 + i)) * s (q - (9 + i))))| ≤ 1 / 100000 * f q := by
    rw [abs_mul, hσ, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ range (q - 8), 1 / 200 * (1 / 3) ^ (9 + i) * f q := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          have c1 : |ca p (9 + i)| ≤ 9 / ((9 + i + 3).factorial : ℚ) :=
            abs_wsum_le p (9 + i) hp (fun m => f m * s m) fun m hm => (fs_le_one m hm).2
          have c2 : |cb p (9 + i)| ≤ 9 / ((9 + i + 3).factorial : ℚ) :=
            abs_wsum_le p (9 + i) hp f fun m hm => ⟨(f_pos m).le, (fs_le_one m hm).1⟩
          have c3 := f_ratio' q (9 + i) (by omega)
          have c4 := f_pos (q - (9 + i))
          have c5 := s_le (q - (9 + i))
          have c6 : 0 ≤ s (q - (9 + i)) := by
            cases h : q - (9 + i) with
            | zero => exact le_rfl
            | succ m => exact (div_pos (f_pos _) (f_pos _)).le
          have c7 := sh_pow (9 + i) (by omega)
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos c4, abs_of_nonneg (mul_nonneg c4.le c6)]
          have c8 : f (q - (9 + i)) * s (q - (9 + i)) ≤ f (q - (9 + i)) * (17 / 14) :=
            mul_le_mul_of_nonneg_left c5 c4.le
          have F0 : (0 : ℚ) ≤ 9 / ((9 + i + 3).factorial : ℚ) := by positivity
          calc _ ≤ 9 / ((9 + i + 3).factorial : ℚ) * f (q - (9 + i)) +
                9 / ((9 + i + 3).factorial : ℚ) * (f (q - (9 + i)) * (17 / 14)) :=
                add_le_add (mul_le_mul_of_nonneg_right c1 c4.le)
                  (mul_le_mul c2 c8 (mul_nonneg c4.le c6) F0)
            _ = 9 * (31 / 14) / ((9 + i + 3).factorial : ℚ) * f (q - (9 + i)) := by ring
            _ ≤ 9 * (31 / 14) / ((9 + i + 3).factorial : ℚ) * ((17 / 14) ^ (9 + i) * f q) :=
                mul_le_mul_of_nonneg_left c3 (by positivity)
            _ = 9 * (31 / 14) * f q * ((17 / 14) ^ (9 + i) / ((9 + i + 3).factorial : ℚ)) := by
                ring
            _ ≤ 9 * (31 / 14) * f q * (1 / 4000 * (1 / 3) ^ (9 + i)) :=
                mul_le_mul_of_nonneg_left c7 (by positivity)
            _ ≤ _ := by
                have : 0 ≤ f q * (1 / 3) ^ (9 + i) := by positivity
                nlinarith
      _ = (∑ i ∈ range (q - 8), (1 / 200 * (1 / 3) ^ 9) * (1 / 3 : ℚ) ^ i) * f q := by
          rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ fq.le
          refine (tail_bound _ 0 (1 / 200 * (1 / 3) ^ 9) (1 / 3) (fun j => by positivity)
            (by norm_num) (by norm_num) (by norm_num) (fun j _ => le_rfl) _).trans ?_
          norm_num
  have h3 := mul_lt_mul_of_pos_right (small_num p hp hp1) fq
  have h4 := (abs_le.1 h2).1
  linarith

theorem sign_small_small : ∀ p < 9, 1 ≤ p → ∀ q < 26, p < q → 0 < (-1) ^ (p + 1) * E p q := by
  decide +kernel

theorem sign (p q : ℕ) (hp : 1 ≤ p) (hq : p < q) : 0 < (-1) ^ (p + 1) * E p q := by
  rcases Nat.lt_or_ge p 9 with h | h
  · rcases Nat.lt_or_ge q 26 with h' | h'
    · exact sign_small_small p h hp q h' hq
    · exact sign_small_large p q h hp h'
  · exact sign_large p q h hq

end DoubleDescent
