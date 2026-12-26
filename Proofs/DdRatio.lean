import Proofs.DdMain

/-!
# Zhu's conjecture on the quotients of singleton double descent numbers

Let `r i = dd i n / dd (i + 1) n`.  Zhu conjectured that `r i > r (i + 2)` for even `i` and
`r i < r (i + 2)` for odd `i`, if `2 (i + 1) < n`.  We show that this holds for all `i ≥ 2` except
`(i, n) = (2, 7)`, where it is false.  The statements are cross-multiplied.
-/

namespace DoubleDescent

open Finset

/-! ### Better control of far differences -/

def V (j : ℕ) : ℚ := 47 / 53 * ((100 / 47) ^ j - 1)

theorem V_base : ∀ j < 10, |s (9 - j) - s 9| ≤ V j * |d 9| := by decide +kernel

theorem V_nonneg (j : ℕ) : 0 ≤ V j := by
  unfold V
  have : (1 : ℚ) ≤ (100 / 47) ^ j := one_le_pow₀ (by norm_num)
  exact mul_nonneg (by norm_num) (by linarith)

theorem V_bound (n : ℕ) (hn : 9 ≤ n) : ∀ j ≤ n, |s (n - j) - s n| ≤ V j * |d n| := by
  induction n, hn using Nat.le_induction with
  | base => intro j hj; exact V_base j (by omega)
  | succ n hn ih =>
    intro j hj
    cases j with
    | zero => simp [V]
    | succ j =>
      obtain ⟨k, k1, k2, hk⟩ := kap n hn
      have h1 := ih j (by omega)
      have hd : d (n + 1) = s (n + 1) - s n := rfl
      rw [show n + 1 - (j + 1) = n - j by omega]
      have h2 : |s (n - j) - s (n + 1)| ≤ |s (n - j) - s n| + |d (n + 1)| := by
        rw [show s (n - j) - s (n + 1) = (s (n - j) - s n) + -d (n + 1) by rw [hd]; ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      have h3 : |d (n + 1)| = k * |d n| := by
        rw [hk, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      have h4 := abs_nonneg (d n)
      have h5 : |d n| ≤ 100 / 47 * |d (n + 1)| := by rw [h3]; nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 (V_nonneg j)
      have h7 : V (j + 1) = V j * (100 / 47) + 1 := by unfold V; rw [pow_succ]; ring
      rw [h7]; linarith

theorem V_le (j : ℕ) : V j ≤ (5 / 2) ^ j := by
  unfold V
  have h1 : (100 / 47 : ℚ) ^ j ≤ (5 / 2) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h2 : (0 : ℚ) ≤ (100 / 47) ^ j := by positivity
  linarith

/-- Double sums with a geometric tail. -/
theorem double_tail (F : ℕ → ℕ → ℚ) (hF : ∀ j k, 0 ≤ F j k)
    (h : ∀ j k, 10 ≤ j + k → F j k ≤ 9 / 4 * (1 / 3) ^ j * (1 / 3) ^ k) (P Q : ℕ) :
    ∑ j ∈ range P, ∑ k ∈ range Q, F j k ≤
      ∑ j ∈ range 10, ∑ k ∈ range 10, F j k + 1 / 5000 := by
  have h1 : ∀ j, ∑ k ∈ range Q, F j k ≤ ∑ k ∈ range 10, F j k +
      9 / 4 * (1 / 3) ^ j * (1 / 3) ^ 10 / (1 - 1 / 3) := fun j =>
    tail_bound (F j) 10 (9 / 4 * (1 / 3) ^ j) (1 / 3) (hF j) (by positivity) (by norm_num)
      (by norm_num) (fun k hk => h j k (by omega)) Q
  have hg : ∀ j : ℕ, (0 : ℚ) ≤ 9 / 4 * (1 / 3) ^ j * (1 / 3) ^ 10 / (1 - 1 / 3) := fun j =>
    div_nonneg (by positivity) (by norm_num)
  refine (sum_le_sum fun j _ => h1 j).trans ((tail_bound _ 10 (27 / 8) (1 / 3) (fun j => ?_)
    (by norm_num) (by norm_num) (by norm_num) (fun j hj => ?_) P).trans ?_)
  · exact add_nonneg (sum_nonneg fun k _ => hF j k) (hg j)
  · have h2 : ∑ k ∈ range 10, F j k ≤ ∑ k ∈ range 10, 9 / 4 * (1 / 3 : ℚ) ^ j * (1 / 3) ^ k :=
      sum_le_sum fun k _ => h j k (by omega)
    rw [← mul_sum] at h2
    have h3 : ∑ k ∈ range 10, (1 / 3 : ℚ) ^ k + (1 / 3) ^ 10 / (1 - 1 / 3) = 3 / 2 := by
      norm_num [sum_range_succ]
    calc _ ≤ 9 / 4 * (1 / 3 : ℚ) ^ j *
          (∑ k ∈ range 10, (1 / 3 : ℚ) ^ k + (1 / 3) ^ 10 / (1 - 1 / 3)) := by
          rw [mul_add, mul_div_assoc]; linarith
      _ = _ := by rw [h3]; ring
  · rw [sum_add_distrib, add_assoc]
    refine add_le_add le_rfl ?_
    norm_num [sum_range_succ]

/-- Majorant of the terms with `j + k ≥ 5`. -/
def M3 (j k : ℕ) : ℚ := if j + k < 5 then 0 else
  |w j k| * ((17 / 14) ^ (j + k) * (V j + 53 / 100 + 53 / 100 * V k))

theorem M3_sum (P Q : ℕ) : ∑ j ∈ range P, ∑ k ∈ range Q, M3 j k ≤ 39 / 10000 := by
  refine (double_tail M3 (fun j k => ?_) (fun j k h => ?_) P Q).trans (by decide +kernel)
  · unfold M3
    have := V_nonneg j
    have := V_nonneg k
    split_ifs
    · exact le_rfl
    · positivity
  · unfold M3
    rw [ite_eq_right (by omega)]
    have h1 := V_le j
    have h2 := V_le k
    have b1 : (5 / 2 : ℚ) ^ j ≤ (5 / 2) ^ (j + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have b2 : (5 / 2 : ℚ) ^ k ≤ (5 / 2) ^ (j + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have b3 : (1 : ℚ) ≤ (5 / 2) ^ (j + k) := one_le_pow₀ (by norm_num)
    have h3 : V j + 53 / 100 + 53 / 100 * V k ≤ 9 / 4 * (5 / 2) ^ (j + k) := by linarith
    have h4 := V_nonneg j
    have h5 := V_nonneg k
    calc _ ≤ 1 / ((j + k + 3).factorial : ℚ) *
          ((17 / 14) ^ (j + k) * (9 / 4 * (5 / 2) ^ (j + k))) :=
          mul_le_mul (abs_w_le j k) (mul_le_mul_of_nonneg_left h3 (by positivity))
            (by positivity) (by positivity)
      _ = 9 / 4 * (t ^ (j + k) / ((j + k + 3).factorial : ℚ)) := by
          rw [show t = 17 / 14 * (5 / 2) by unfold t; norm_num, mul_pow]; ring
      _ ≤ 9 / 4 * (1 / 3) ^ (j + k) := mul_le_mul_of_nonneg_left (t_pow _ h) (by norm_num)
      _ = _ := by rw [pow_add]; ring

/-- Majorant for the terms of `S` outside the leading block. -/
def M0 (j k : ℕ) : ℚ := if j < 2 ∧ k < 2 then 0 else |w j k| * (17 / 14) ^ (j + k)

theorem M0_sum (P Q : ℕ) : ∑ j ∈ range P, ∑ k ∈ range Q, M0 j k ≤ 73 / 10000 := by
  refine (double_tail M0 (fun j k => ?_) (fun j k h => ?_) P Q).trans (by decide +kernel)
  · unfold M0; split_ifs <;> positivity
  · unfold M0
    rw [ite_eq_right (by omega)]
    have h1 : (17 / 14 : ℚ) ^ (j + k) ≤ t ^ (j + k) :=
      pow_le_pow_left₀ (by norm_num) (by unfold t; norm_num) _
    calc _ ≤ 1 / ((j + k + 3).factorial : ℚ) * t ^ (j + k) :=
          mul_le_mul (abs_w_le j k) h1 (by positivity) (by positivity)
      _ = t ^ (j + k) / ((j + k + 3).factorial : ℚ) := by ring
      _ ≤ (1 / 3) ^ (j + k) := t_pow _ h
      _ ≤ 9 / 4 * (1 / 3) ^ (j + k) := by
          have : (0 : ℚ) ≤ (1 / 3) ^ (j + k) := by positivity
          linarith
      _ = _ := by rw [pow_add]; ring

/-! ### Local data at a place `n ≥ 9` -/

theorem loc_small : ∀ n < 12, 9 ≤ n →
    (1762 / 1000 ≤ f (n - 3) / f n ∧ f (n - 3) / f n ≤ 1779 / 1000) ∧
    (212 / 100 ≤ f (n - 4) / f n ∧ f (n - 4) / f n ≤ 2155 / 1000) ∧
    (-(355 / 100) ≤ (s (n - 3) - s n) / d n ∧ (s (n - 3) - s n) / d n ≤ -(26 / 10)) ∧
    (25 / 10 ≤ (s (n - 4) - s n) / d n ∧ (s (n - 4) - s n) / d n ≤ 645 / 100) := by
  decide +kernel

theorem f_pred (n : ℕ) : f n = s (n + 1) * f (n + 1) := by
  rw [mul_comm, f_mul_s _ (f_pos _).ne']

theorem loc (n : ℕ) (hn : 9 ≤ n) : ∃ A3 A4 u3 u4 : ℚ,
    (1762 / 1000 ≤ A3 ∧ A3 ≤ 1779 / 1000) ∧ (212 / 100 ≤ A4 ∧ A4 ≤ 2155 / 1000) ∧
    (-(355 / 100) ≤ u3 ∧ u3 ≤ -(26 / 10)) ∧ (25 / 10 ≤ u4 ∧ u4 ≤ 645 / 100) ∧
    f (n - 3) = A3 * f n ∧ f (n - 4) = A4 * f n ∧
    s (n - 3) - s n = u3 * d n ∧ s (n - 4) - s n = u4 * d n := by
  have fn := (f_pos n).ne'
  have dn := d_ne n hn
  rcases Nat.lt_or_ge n 12 with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := loc_small n h hn
    exact ⟨_, _, _, _, h1, h2, h3, h4, by field_simp, by field_simp, by field_simp,
      by field_simp⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨x, x1, x2, hx⟩ := inv_kap (n + 11) (by omega)
  obtain ⟨y, y1, y2, hy⟩ := inv_kap (n + 10) (by omega)
  obtain ⟨u, u1, u2, hu⟩ := inv_kap (n + 9) (by omega)
  have e1 : d (n + 12) = s (n + 12) - s (n + 11) := rfl
  have e2 : d (n + 11) = s (n + 11) - s (n + 10) := rfl
  have e3 : d (n + 10) = s (n + 10) - s (n + 9) := rfl
  have e4 : d (n + 9) = s (n + 9) - s (n + 8) := rfl
  simp only [show n + 11 + 1 = n + 12 from rfl, show n + 10 + 1 = n + 11 from rfl,
    show n + 9 + 1 = n + 10 from rfl] at hx hy hu
  obtain ⟨a1, a2⟩ := s_mem (n + 12) (by omega)
  obtain ⟨b1, b2⟩ := s_mem (n + 11) (by omega)
  obtain ⟨c1, c2⟩ := s_mem (n + 10) (by omega)
  obtain ⟨d1, d2⟩ := s_mem (n + 9) (by omega)
  have ab1 : 1208 / 1000 * (1208 / 1000) ≤ s (n + 12) * s (n + 11) :=
    mul_le_mul a1 b1 (by norm_num) (by linarith)
  have ab2 : s (n + 12) * s (n + 11) ≤ 12115 / 10000 * (12115 / 10000) :=
    mul_le_mul a2 b2 (by linarith) (by norm_num)
  have abc1 := mul_le_mul ab1 c1 (by norm_num) (by linarith)
  have abc2 := mul_le_mul ab2 c2 (by linarith) (by norm_num)
  have abcd1 := mul_le_mul abc1 d1 (by norm_num) (by linarith)
  have abcd2 := mul_le_mul abc2 d2 (by linarith) (by norm_num)
  have p1 : 188 / 100 * (88 / 100) ≤ x * (y - 1) :=
    mul_le_mul x1 (by linarith) (by norm_num) (by linarith)
  have p2 : x * (y - 1) ≤ 213 / 100 * (113 / 100) :=
    mul_le_mul x2 (by linarith) (by linarith) (by norm_num)
  have q1 : 188 / 100 * (88 / 100) ≤ y * (u - 1) :=
    mul_le_mul y1 (by linarith) (by norm_num) (by linarith)
  have q2 : y * (u - 1) ≤ 213 / 100 * (113 / 100) :=
    mul_le_mul y2 (by linarith) (by linarith) (by norm_num)
  have r1 : 188 / 100 * (1 + 188 / 100 * (88 / 100)) ≤ x * (1 + y * (u - 1)) :=
    mul_le_mul x1 (by linarith) (by norm_num) (by linarith)
  have r2 : x * (1 + y * (u - 1)) ≤ 213 / 100 * (1 + 213 / 100 * (113 / 100)) :=
    mul_le_mul x2 (by linarith) (by linarith) (by norm_num)
  have g1 := f_pred (n + 11)
  have g2 := f_pred (n + 10)
  have g3 := f_pred (n + 9)
  have g4 := f_pred (n + 8)
  simp only [show n + 11 + 1 = n + 12 from rfl, show n + 10 + 1 = n + 11 from rfl,
    show n + 9 + 1 = n + 10 from rfl, show n + 8 + 1 = n + 9 from rfl] at g1 g2 g3 g4
  refine ⟨s (n + 12) * s (n + 11) * s (n + 10), s (n + 12) * s (n + 11) * s (n + 10) * s (n + 9),
    -(1 + x * (y - 1)), x * (1 + y * (u - 1)) - 1, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [show n + 12 - 3 = n + 9 by omega, g3, g2, g1]; ring
  · rw [show n + 12 - 4 = n + 8 by omega, g4, g3, g2, g1]; ring
  · rw [show n + 12 - 3 = n + 9 by omega,
      show s (n + 9) - s (n + 12) = -(d (n + 12) + d (n + 11) + d (n + 10)) by
        rw [e1, e2, e3]; ring, hy, hx]; ring
  · rw [show n + 12 - 4 = n + 8 by omega,
      show s (n + 8) - s (n + 12) = -(d (n + 12) + d (n + 11) + d (n + 10) + d (n + 9)) by
        rw [e1, e2, e3, e4]; ring, hu, hy, hx]; ring

/-! ### Two-sided bounds for `E p q` -/

theorem split_tri (F : ℕ → ℕ → ℚ) (p q : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (h2 : ∀ k, F 2 k = 0) (h2' : ∀ j, F j 2 = 0) :
    ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), F j k =
      (F 0 0 + F 0 1 + F 1 0 + F 1 1 + F 3 0 + F 0 3 + F 4 0 + F 0 4 + F 3 1 + F 1 3) +
      ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j + k < 5 then 0 else F j k := by
  have h : ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), (if j + k < 5 then F j k else 0) =
      F 0 0 + F 0 1 + F 1 0 + F 1 1 + F 3 0 + F 0 3 + F 4 0 + F 0 4 + F 3 1 + F 1 3 := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [show 4 + p + 1 = 5 + p by ring, show 4 + q + 1 = 5 + q by ring, sum_range_add]
    have e1 : ∀ j, ∀ x ∈ range q, (if j + (5 + x) < 5 then F j (5 + x) else 0) = 0 :=
      fun j x _ => ite_eq_right (by omega)
    have e2 : ∀ x ∈ range p, ∑ k ∈ range (5 + q), (if 5 + x + k < 5 then F (5 + x) k else 0) = 0 :=
      fun x _ => sum_eq_zero fun k _ => ite_eq_right (by omega)
    rw [sum_eq_zero e2]
    simp only [sum_range_add, sum_eq_zero (e1 _), add_zero]
    simp only [sum_range_succ, sum_range_zero]
    norm_num [h2, h2']
    ring
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem neg_bd {A X A1 A2 X1 X2 : ℚ} (h1 : A1 ≤ A) (h2 : A ≤ A2) (h0 : 0 ≤ A1) (h3 : X1 ≤ X)
    (h4 : X ≤ X2) (h5 : X2 ≤ 0) : A2 * X1 ≤ A * X ∧ A * X ≤ A1 * X2 := by
  constructor <;> nlinarith

theorem mid_bd {A X A0 e m δ W : ℚ} (h0 : 0 ≤ A0) (h1 : |A - A0| ≤ e) (h2 : |X - m| ≤ δ)
    (h3 : |X| ≤ W) : A0 * m - (A0 * δ + e * W) ≤ A * X ∧ A * X ≤ A0 * m + (A0 * δ + e * W) := by
  have h : |A * X - A0 * m| ≤ A0 * δ + e * W := by
    rw [show A * X - A0 * m = A0 * (X - m) + (A - A0) * X by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h2 h0
    · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have := abs_le.1 h
  constructor <;> linarith

/-- The ten leading terms, divided by `f p * f q * d p`. -/
def B (z y a b A3 B3 A4 B4 u3 v3 u4 v4 : ℚ) : ℚ :=
  1 / 6 * z - 1 / 24 * (b * (z + y)) - 1 / 24 * (a * (z - 1)) + 1 / 120 * (a * b * (z - 1 + y)) +
    1 / 720 * (A3 * (u3 + z)) + 1 / 720 * (B3 * (z - v3 * y)) - 1 / 5040 * (A4 * (u4 + z)) -
    1 / 5040 * (B4 * (z - v4 * y)) - 1 / 5040 * (A3 * b * (u3 + z + y)) -
    1 / 5040 * (a * B3 * (z - 1 - v3 * y))

set_option maxHeartbeats 2000000 in
-- many linear facts about one ten-term expression
theorem B_bd {z y Y a b A3 B3 A4 B4 u3 v3 u4 v4 : ℚ}
    (a1 : 1208 / 1000 ≤ a) (a2 : a ≤ 12115 / 10000) (b1 : 1208 / 1000 ≤ b)
    (b2 : b ≤ 12115 / 10000) (hA3 : 1762 / 1000 ≤ A3 ∧ A3 ≤ 1779 / 1000)
    (hB3 : 1762 / 1000 ≤ B3 ∧ B3 ≤ 1779 / 1000) (hA4 : 212 / 100 ≤ A4 ∧ A4 ≤ 2155 / 1000)
    (hB4 : 212 / 100 ≤ B4 ∧ B4 ≤ 2155 / 1000) (hu3 : -(355 / 100) ≤ u3 ∧ u3 ≤ -(26 / 10))
    (hv3 : -(355 / 100) ≤ v3 ∧ v3 ≤ -(26 / 10)) (hu4 : 25 / 10 ≤ u4 ∧ u4 ≤ 645 / 100)
    (hv4 : 25 / 10 ≤ v4 ∧ v4 ≤ 645 / 100) (z0 : 0 ≤ z) (z1 : z ≤ 53 / 100) (zy : 0 ≤ z + y)
    (hY : |y| ≤ Y) (Y1 : Y ≤ 53 / 100) (y1 : y ≤ 31 / 100) :
    2809 / 100000 + 8129 / 100000 * z - 30518 / 1000000 * y - 229 / 100000 * Y ≤
      B z y a b A3 B3 A4 B4 u3 v3 u4 v4 ∧
    B z y a b A3 B3 A4 B4 u3 v3 u4 v4 ≤
      3286 / 100000 + 8125 / 100000 * z - 30448 / 1000000 * y + 229 / 100000 * Y := by
  have hy := abs_le.1 hY
  have Y0 : 0 ≤ Y := (abs_nonneg y).trans hY
  have s1 : 1208 / 1000 * (z + y) ≤ b * (z + y) ∧ b * (z + y) ≤ 12115 / 10000 * (z + y) :=
    ⟨mul_le_mul_of_nonneg_right b1 zy, mul_le_mul_of_nonneg_right b2 zy⟩
  have s2 : 1208 / 1000 * (1 - z) ≤ a * (1 - z) ∧ a * (1 - z) ≤ 12115 / 10000 * (1 - z) :=
    ⟨mul_le_mul_of_nonneg_right a1 (by linarith), mul_le_mul_of_nonneg_right a2 (by linarith)⟩
  have ab1 : 1208 / 1000 * (1208 / 1000) ≤ a * b := mul_le_mul a1 b1 (by norm_num) (by linarith)
  have ab2 : a * b ≤ 12115 / 10000 * (12115 / 10000) :=
    mul_le_mul a2 b2 (by linarith) (by norm_num)
  have w0 : 0 ≤ 1 - z - y := by linarith
  have s3 := mul_le_mul_of_nonneg_right ab1 w0
  have s4 := mul_le_mul_of_nonneg_right ab2 w0
  have t1 := neg_bd hA3.1 hA3.2 (by norm_num) (show -(355 / 100) + z ≤ u3 + z by linarith [hu3.1])
    (show u3 + z ≤ -(26 / 10) + z by linarith [hu3.2]) (by linarith)
  have t3 := mul_le_mul hA4.1 (show 25 / 10 + z ≤ u4 + z by linarith [hu4.1]) (by linarith)
    (by linarith [hA4.1])
  have t3' := mul_le_mul hA4.2 (show u4 + z ≤ 645 / 100 + z by linarith [hu4.2])
    (by linarith [hu4.1]) (by norm_num)
  have Ab1 : 2128 / 1000 ≤ A3 * b :=
    (by norm_num : (2128 / 1000 : ℚ) ≤ 1762 / 1000 * (1208 / 1000)).trans
      (mul_le_mul hA3.1 b1 (by norm_num) (by linarith [hA3.1]))
  have Ab2 : A3 * b ≤ 2156 / 1000 :=
    (mul_le_mul hA3.2 b2 (by linarith) (by norm_num)).trans (by norm_num)
  have aB1 : 2128 / 1000 ≤ a * B3 :=
    (by norm_num : (2128 / 1000 : ℚ) ≤ 1208 / 1000 * (1762 / 1000)).trans
      (mul_le_mul a1 hB3.1 (by norm_num) (by linarith))
  have aB2 : a * B3 ≤ 2156 / 1000 :=
    (mul_le_mul a2 hB3.2 (by linarith [hB3.1]) (by norm_num)).trans (by norm_num)
  have t5 := neg_bd Ab1 Ab2 (by norm_num)
    (show -(355 / 100) + z + y ≤ u3 + z + y by linarith [hu3.1])
    (show u3 + z + y ≤ -(26 / 10) + z + y by linarith [hu3.2]) (by linarith)
  -- the products with `y`
  have v3a : |v3 * y + 3075 / 1000 * y| ≤ 475 / 1000 * Y := by
    rw [← add_mul, abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hv3.1], by linarith [hv3.2]⟩) hY (abs_nonneg _)
      (by norm_num)
  have v3b : |v3 * y| ≤ 355 / 100 * Y := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hv3.1], by linarith [hv3.2]⟩) hY (abs_nonneg _)
      (by norm_num)
  have v4a : |v4 * y - 4475 / 1000 * y| ≤ 1975 / 1000 * Y := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hv4.1], by linarith [hv4.2]⟩) hY (abs_nonneg _)
      (by norm_num)
  have v4b : |v4 * y| ≤ 645 / 100 * Y := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [hv4.1], by linarith [hv4.2]⟩) hY (abs_nonneg _)
      (by norm_num)
  rw [abs_le] at v3a v3b v4a v4b
  have t2 := mid_bd (A := B3) (X := z - v3 * y) (A0 := 17705 / 10000) (e := 85 / 10000)
    (m := z + 3075 / 1000 * y) (δ := 475 / 1000 * Y) (W := z + 355 / 100 * Y) (by norm_num)
    (abs_le.2 ⟨by linarith [hB3.1], by linarith [hB3.2]⟩)
    (abs_le.2 ⟨by linarith [v3a.2], by linarith [v3a.1]⟩)
    (abs_le.2 ⟨by linarith [v3b.2], by linarith [v3b.1]⟩)
  have t4 := mid_bd (A := B4) (X := z - v4 * y) (A0 := 21375 / 10000) (e := 175 / 10000)
    (m := z - 4475 / 1000 * y) (δ := 1975 / 1000 * Y) (W := z + 645 / 100 * Y) (by norm_num)
    (abs_le.2 ⟨by linarith [hB4.1], by linarith [hB4.2]⟩)
    (abs_le.2 ⟨by linarith [v4a.2], by linarith [v4a.1]⟩)
    (abs_le.2 ⟨by linarith [v4b.2], by linarith [v4b.1]⟩)
  have t6 := mid_bd (A := a * B3) (X := z - 1 - v3 * y) (A0 := 2142 / 1000) (e := 14 / 1000)
    (m := z - 1 + 3075 / 1000 * y) (δ := 475 / 1000 * Y) (W := 1 + z + 355 / 100 * Y)
    (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith [v3a.2], by linarith [v3a.1]⟩)
    (abs_le.2 ⟨by linarith [v3b.2], by linarith [v3b.1]⟩)
  unfold B
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, t1.1, t1.2, t2.1, t2.2, t4.1, t4.2, t5.1,
    t5.2, t6.1, t6.2]

theorem w_vals : w 0 0 = 1 / 6 ∧ w 0 1 = -(1 / 24) ∧ w 1 0 = -(1 / 24) ∧ w 1 1 = 1 / 120 ∧
    w 3 0 = 1 / 720 ∧ w 0 3 = 1 / 720 ∧ w 4 0 = -(1 / 5040) ∧ w 0 4 = -(1 / 5040) ∧
    w 3 1 = -(1 / 5040) ∧ w 1 3 = -(1 / 5040) := by decide +kernel

theorem E_bd (p q : ℕ) (hp : 9 ≤ p) (hq : p < q) (z y Y : ℚ) (hz : s p - s q = z * d p)
    (hy : d q = y * d p) (z0 : 0 ≤ z) (z1 : z ≤ 53 / 100) (zy : 0 ≤ z + y) (hY : |y| ≤ Y)
    (Y1 : Y ≤ 53 / 100) (y1 : y ≤ 31 / 100) :
    (2809 / 100000 + 8129 / 100000 * z - 30518 / 1000000 * y - 229 / 100000 * Y - 39 / 10000) *
      (f p * f q * |d p|) ≤ (-1) ^ (p + 1) * E p q ∧
    (-1) ^ (p + 1) * E p q ≤
      (3286 / 100000 + 8125 / 100000 * z - 30448 / 1000000 * y + 229 / 100000 * Y + 39 / 10000) *
      (f p * f q * |d p|) := by
  have fp := f_pos p
  have fq := f_pos q
  have D0 : 0 < |d p| := abs_pos.2 (d_ne p hp)
  have hs := d_sign p hp
  have dq : |d q| ≤ 53 / 100 * |d p| := by
    rw [hy, abs_mul]; exact mul_le_mul_of_nonneg_right (hY.trans Y1) D0.le
  have rest : |∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j + k < 5 then 0 else
      w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k)))| ≤
      39 / 10000 * (f p * f q * |d p|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), M3 j k * (f p * f q * |d p|) := by
          refine sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          have hj := mem_range.1 hj
          have hk := mem_range.1 hk
          unfold M3
          split_ifs
          · simp
          · rw [abs_mul, mul_assoc |w j k|]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have u1 := V_bound p hp j (by omega)
            have u2 := V_bound q (by omega) k (by omega)
            have g1 := f_ratio' p j (by omega)
            have g2 := f_ratio' q k (by omega)
            have p1 := f_pos (p - j)
            have p2 := f_pos (q - k)
            have hU := V_nonneg k
            have e : s (p - j) - s (q - k) = (s (p - j) - s p) + z * d p - (s (q - k) - s q) := by
              rw [← hz]; ring
            have h1 : |s (p - j) - s (q - k)| ≤ (V j + 53 / 100 + 53 / 100 * V k) * |d p| := by
              rw [e]
              rw [sub_eq_add_neg]
              refine (abs_add_le _ _).trans ?_
              rw [abs_neg]
              have h2 := abs_add_le (s (p - j) - s p) (z * d p)
              have h3 : |z * d p| ≤ 53 / 100 * |d p| := by
                rw [abs_mul, abs_of_nonneg z0]
                exact mul_le_mul_of_nonneg_right z1 D0.le
              have h4 : V k * |d q| ≤ V k * (53 / 100 * |d p|) := mul_le_mul_of_nonneg_left dq hU
              linarith
            rw [abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2]
            calc _ ≤ ((17 / 14) ^ j * f p) * ((17 / 14) ^ k * f q) *
                  ((V j + 53 / 100 + 53 / 100 * V k) * |d p|) :=
                  mul_le_mul (mul_le_mul g1 g2 p2.le (by positivity)) h1 (abs_nonneg _)
                    (by positivity)
              _ = _ := by rw [pow_add]; ring
      _ = (∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), M3 j k) * (f p * f q * |d p|) := by
          simp only [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (M3_sum _ _) (by positivity)
  obtain ⟨A3, A4, u3, u4, hA3, hA4, hu3, hu4, f3, f4, s3, s4⟩ := loc p hp
  obtain ⟨B3, B4, v3, v4, hB3, hB4, hv3, hv4, g3, g4, r3, r4⟩ := loc q (by omega)
  have main := B_bd (s_mem p hp).1 (s_mem p hp).2 (s_mem q (by omega)).1 (s_mem q (by omega)).2
    hA3 hB3 hA4 hB4 hu3 hv3 hu4 hv4 z0 z1 zy hY Y1 y1
  have fp1 : f (p - 1) = s p * f p := by
    have := f_pred (p - 1); rwa [show p - 1 + 1 = p by omega] at this
  have fq1 : f (q - 1) = s q * f q := by
    have := f_pred (q - 1); rwa [show q - 1 + 1 = q by omega] at this
  have hd : s (p - 1) = s p - d p := by unfold d; ring
  have hdq : s (q - 1) = s q - y * d p := by rw [← hy]; unfold d; ring
  have c2 : ∀ k, w 2 k = 0 := fun k => by simp [w, c]
  have c2' : ∀ j, w j 2 = 0 := fun j => by simp [w, c]
  have key : E p q = f p * f q * d p * B z y (s p) (s q) A3 B3 A4 B4 u3 v3 u4 v4 +
      ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j + k < 5 then 0 else
        w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k))) := by
    unfold E
    rw [split_tri _ p q (by omega) (by omega) (fun k => by rw [c2, zero_mul])
      (fun j => by rw [c2', zero_mul])]
    congr 1
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := w_vals
    have q3 : s (q - 3) = s q + v3 * (y * d p) := by rw [← hy, ← r3]; ring
    have q4 : s (q - 4) = s q + v4 * (y * d p) := by rw [← hy, ← r4]; ring
    have p3 : s (p - 3) = s p + u3 * d p := by rw [← s3]; ring
    have p4 : s (p - 4) = s p + u4 * d p := by rw [← s4]; ring
    have sq : s q = s p - z * d p := by rw [← hz]; ring
    simp only [Nat.sub_zero, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, fp1, fq1, f3, f4, g3, g4,
      hd, hdq, q3, q4, p3, p4]
    unfold B
    generalize s q = b at *
    have : d p * z = s p - b := by rw [sq]; ring
    linear_combination (f p * f q * (1 / 6 - 1 / 24 * b - 1 / 24 * s p + 1 / 120 * (s p * b) +
      1 / 720 * A3 + 1 / 720 * B3 - 1 / 5040 * A4 - 1 / 5040 * B4 - 1 / 5040 * (A3 * b) -
      1 / 5040 * (s p * B3))) * (-this)
  have hσ : (-1) ^ (p + 1) * d p = |d p| := by
    rw [← abs_of_pos hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  set R := ∑ j ∈ range (p + 1), ∑ k ∈ range (q + 1), if j + k < 5 then (0 : ℚ) else
      w j k * (f (p - j) * f (q - k) * (s (p - j) - s (q - k)))
  have hR : |(-1) ^ (p + 1) * R| ≤ 39 / 10000 * (f p * f q * |d p|) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact rest
  have P : 0 < f p * f q * |d p| := by positivity
  have e : (-1) ^ (p + 1) * E p q = B z y (s p) (s q) A3 B3 A4 B4 u3 v3 u4 v4 *
      (f p * f q * |d p|) + (-1) ^ (p + 1) * R := by rw [key, ← hσ]; ring
  have h1 := mul_le_mul_of_nonneg_right main.1 P.le
  have h2 := mul_le_mul_of_nonneg_right main.2 P.le
  have h3 := abs_le.1 hR
  rw [e]
  constructor <;> linarith [h3.1, h3.2]

theorem E_antisymm (p q : ℕ) : E p q = -E q p := by
  unfold E
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have : w j k = w k j := by unfold w; rw [mul_comm (c j), add_comm j k]
  rw [this]; ring

theorem E_diag (p : ℕ) : E p p = 0 := by
  have := E_antisymm p p
  linarith

/-- The upper bound without information on `q - p`. -/
theorem E_up (p q : ℕ) (hp : 9 ≤ p) (hq : p < q) :
    (-1) ^ (p + 1) * E p q ≤ 973 / 10000 * (f p * f q * |d p|) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = p + 1 + r := ⟨q - p - 1, by omega⟩
  obtain ⟨z, z0, z1, z2, hz⟩ := z_bound (r + 1) p hp
  obtain ⟨x, x0, x1, -, hx⟩ := z_bound r p hp
  have z2 := z2 (by omega)
  rw [show p + (r + 1) = p + 1 + r by ring] at hz
  have hy : d (p + 1 + r) = (x - z) * d p := by
    rw [sub_mul, ← hx, ← hz]; unfold d
    rw [show p + 1 + r - 1 = p + r by omega]; ring
  have D0 : 0 < |d p| := abs_pos.2 (d_ne p hp)
  have hY : |x - z| ≤ 53 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have h := (E_bd p (p + 1 + r) hp hq z (x - z) (53 / 100) hz hy z0 z1 (by linarith) hY le_rfl
    (by linarith)).2
  have P : 0 < f p * f (p + 1 + r) * |d p| :=
    mul_pos (mul_pos (f_pos _) (f_pos _)) D0
  refine h.trans (mul_le_mul_of_nonneg_right ?_ P.le)
  have : -(53 / 100) ≤ x - z := by linarith
  linarith

theorem s_pred (p : ℕ) (hp : 9 ≤ p) : 12 / 10 ≤ s (p - 1) := by
  rcases Nat.eq_or_lt_of_le hp with rfl | h
  · decide +kernel
  · linarith [(s_mem (p - 1) (by omega)).1]

theorem S_low (p q : ℕ) (hp : 9 ≤ p) (hq : 9 ≤ q) : 84 / 1000 * (f p * f q) ≤ S (p - 1) q := by
  have fp := f_pos p
  have fq := f_pos q
  have fa := f_pos (p - 1)
  have ha : f (p - 1) = s p * f p := by
    have := f_pred (p - 1); rwa [show p - 1 + 1 = p by omega] at this
  have hb : f (q - 1) = s q * f q := by
    have := f_pred (q - 1); rwa [show q - 1 + 1 = q by omega] at this
  have ha' : f (p - 1 - 1) = s (p - 1) * f (p - 1) := by
    have := f_pred (p - 1 - 1); rwa [show p - 1 - 1 + 1 = p - 1 by omega] at this
  have rest : |∑ j ∈ range (p - 1 + 1), ∑ k ∈ range (q + 1), if j < 2 ∧ k < 2 then 0 else
      w j k * (f (p - 1 - j) * f (q - k))| ≤ 73 / 10000 * (f (p - 1) * f q) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ range (p - 1 + 1), ∑ k ∈ range (q + 1), M0 j k * (f (p - 1) * f q) := by
          refine sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          have hj := mem_range.1 hj
          have hk := mem_range.1 hk
          unfold M0
          split_ifs
          · simp
          · rw [abs_mul, mul_assoc |w j k|]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have g1 := f_ratio' (p - 1) j (by omega)
            have g2 := f_ratio' q k (by omega)
            have p1 := f_pos (p - 1 - j)
            have p2 := f_pos (q - k)
            rw [abs_of_pos (mul_pos p1 p2)]
            calc _ ≤ ((17 / 14) ^ j * f (p - 1)) * ((17 / 14) ^ k * f q) :=
                  mul_le_mul g1 g2 p2.le (by positivity)
              _ = _ := by rw [pow_add]; ring
      _ = (∑ j ∈ range (p - 1 + 1), ∑ k ∈ range (q + 1), M0 j k) * (f (p - 1) * f q) := by
          simp only [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (M0_sum _ _) (by positivity)
  obtain ⟨w1, w2, w3, w4, -⟩ := w_vals
  unfold S
  rw [split_block _ (p - 1) q (by omega) (by omega)]
  simp only [Nat.sub_zero, w1, w2, w3, w4, hb, ha']
  have h1 := (abs_le.1 rest).1
  have a1 := s_pred p hp
  have a2 := s_le (p - 1)
  obtain ⟨b1, b2⟩ := s_mem q hq
  have ab : 12 / 10 * (1208 / 1000) ≤ s (p - 1) * s q := mul_le_mul a1 b1 (by norm_num) (by linarith)
  have P : 0 < f (p - 1) * f q := by positivity
  have h2 : 7 / 100 ≤ 1 / 6 - 1 / 24 * s q - 1 / 24 * s (p - 1) + 1 / 120 * (s (p - 1) * s q) -
      73 / 10000 := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 P.le
  have h4 : 84 / 1000 * (f p * f q) ≤ 7 / 100 * (f (p - 1) * f q) := by
    rw [ha]
    have : 1208 / 1000 * (f p * f q) ≤ s p * (f p * f q) :=
      mul_le_mul_of_nonneg_right (s_mem p hp).1 (by positivity)
    have : 0 < f p * f q := by positivity
    linarith
  refine h4.trans (h3.trans ?_)
  linarith

theorem d_small (p : ℕ) (hp : 9 ≤ p) : |d p| ≤ 18 / 10000 := by
  have h9 : |d 9| ≤ 18 / 10000 := by decide +kernel
  rcases Nat.eq_or_lt_of_le hp with rfl | h
  · exact h9
  · obtain ⟨r, rfl⟩ : ∃ r, p = 9 + 1 + r := ⟨p - 10, by omega⟩
    have := d_le r 9 le_rfl
    linarith

theorem fin_step {A A' X W P l u : ℚ} (hA : 0 < A) (hA' : 995 / 1000 * A ≤ A') (hP : 0 < P)
    (hl : 0 < l) (hX : l * P ≤ X) (hW : W ≤ u * P) (h : u < 995 / 1000 * l) :
    0 < A' * X - A * W := by
  have h1 : 995 / 1000 * A * (l * P) ≤ A' * X := mul_le_mul hA' hX (by positivity) (by linarith)
  have h2 : A * W ≤ A * (u * P) := mul_le_mul_of_nonneg_left hW hA.le
  have h3 : 0 < A * P * (995 / 1000 * l - u) := mul_pos (by positivity) (by linarith)
  nlinarith

theorem ff_ratio (p q : ℕ) (hp : 8 ≤ p) (hq : 8 ≤ q) :
    f (p + 1) * f q ≤ 1003 / 1000 * (f p * f (q + 1)) := by
  rw [f_pred p, f_pred q]
  have h1 := (s_mem (q + 1) (by omega)).2
  have h2 := (s_mem (p + 1) (by omega)).1
  have P := mul_pos (f_pos (p + 1)) (f_pos (q + 1))
  have h3 : s (q + 1) ≤ 1003 / 1000 * s (p + 1) := by linarith
  have := mul_le_mul_of_nonneg_right h3 P.le
  linarith

theorem ratio_large (p q : ℕ) (hp : 9 ≤ p) (hq : p + 3 ≤ q) :
    0 < (-1) ^ (p + 1) * (S (p + 1) (q - 2) * E p q - S (p - 1) q * E (p + 2) (q - 2)) := by
  have fp := f_pos p
  have fq := f_pos q
  have D0 : 0 < |d p| := abs_pos.2 (d_ne p hp)
  have P : 0 < f p * f q * |d p| := by positivity
  have hσ : |(-1 : ℚ) ^ (p + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hA := S_low p q hp (by omega)
  have A0 : 0 < S (p - 1) q := lt_of_lt_of_le (by positivity) hA
  have e1 : E p q = S (p - 1) q - S p (q - 1) := by
    have := E_split (p - 1) (q - 1)
    rwa [show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega] at this
  have e2 : E (p + 1) (q - 1) = S p (q - 1) - S (p + 1) (q - 2) := by
    have := E_split p (q - 2)
    rwa [show q - 2 + 1 = q - 1 by omega] at this
  have up1 := E_up p q hp (by omega)
  have lo1 := sign p q (by omega) (by omega)
  have up2 := E_up (p + 1) (q - 1) (by omega) (by omega)
  have lo2 := sign (p + 1) (q - 1) (by omega) (by omega)
  obtain ⟨k, k1, k2, hk⟩ := kap p hp
  have dk : |d (p + 1)| = k * |d p| := by
    rw [hk, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
  have ff1 : f (p + 1) * f (q - 1) ≤ 1003 / 1000 * (f p * f q) := by
    have := ff_ratio p (q - 1) (by omega) (by omega)
    rwa [show q - 1 + 1 = q by omega] at this
  have ds := d_small p hp
  have hA' : 995 / 1000 * S (p - 1) q ≤ S (p + 1) (q - 2) := by
    have h1 : |E p q| ≤ 973 / 10000 * (f p * f q * |d p|) := by
      rw [← abs_of_pos lo1, abs_mul, hσ, one_mul] at up1; exact up1
    have h2 : |E (p + 1) (q - 1)| ≤ 973 / 10000 * (f (p + 1) * f (q - 1) * |d (p + 1)|) := by
      have hσ' : |(-1 : ℚ) ^ (p + 1 + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [← abs_of_pos lo2, abs_mul, hσ', one_mul] at up2; exact up2
    have h3 : f (p + 1) * f (q - 1) * |d (p + 1)| ≤
        1003 / 1000 * (f p * f q) * (53 / 100 * |d p|) := by
      refine mul_le_mul ff1 ?_ (abs_nonneg _) (by positivity)
      rw [dk]; exact mul_le_mul_of_nonneg_right k2 D0.le
    have h4 : f p * f q * |d p| ≤ f p * f q * (18 / 10000) :=
      mul_le_mul_of_nonneg_left ds (by positivity)
    have h5 := (abs_le.1 h1).2
    have h6 := (abs_le.1 h2).2
    have PP : 0 < f p * f q := by positivity
    linarith
  rcases Nat.eq_or_lt_of_le hq with rfl | hq4
  · -- the case q = p + 3
    obtain ⟨m, m1, m2, hm⟩ := kap (p + 1) (by omega)
    obtain ⟨n, n1, n2, hn⟩ := kap (p + 2) (by omega)
    have dm : d (p + 2) = k * m * d p := by
      rw [show p + 2 = p + 1 + 1 by ring, hm, hk]; ring
    have dn : d (p + 3) = -(k * m * n) * d p := by
      rw [show p + 3 = p + 2 + 1 by ring, hn, dm]; ring
    have t1 : d (p + 1) = s (p + 1) - s p := rfl
    have t2 : d (p + 2) = s (p + 2) - s (p + 1) := rfl
    have t3 : d (p + 3) = s (p + 3) - s (p + 2) := rfl
    have hz : s p - s (p + 3) = k * (1 - m * (1 - n)) * d p := by
      rw [show s p - s (p + 3) = -(d (p + 1) + d (p + 2) + d (p + 3)) by rw [t1, t2, t3]; ring,
        dn, dm, hk]; ring
    have mn1 : 47 / 100 * (47 / 100) ≤ m * (1 - n) :=
      mul_le_mul m1 (by linarith) (by norm_num) (by linarith)
    have mn2 : m * (1 - n) ≤ 53 / 100 * (53 / 100) :=
      mul_le_mul m2 (by linarith) (by linarith) (by norm_num)
    have nm1 : 47 / 100 * (47 / 100) ≤ m * n := mul_le_mul m1 n1 (by norm_num) (by linarith)
    have nm2 : m * n ≤ 53 / 100 * (53 / 100) := mul_le_mul m2 n2 (by linarith) (by norm_num)
    have z1 : k * (1 - 53 / 100 * (53 / 100)) ≤ k * (1 - m * (1 - n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have z2 : k * (1 - m * (1 - n)) ≤ 53 / 100 * 1 :=
      mul_le_mul k2 (by linarith) (by linarith) (by norm_num)
    have y1 : k * (47 / 100 * (47 / 100)) ≤ k * (m * n) :=
      mul_le_mul_of_nonneg_left nm1 (by linarith)
    have y2 : k * (m * n) ≤ k * (53 / 100 * (53 / 100)) :=
      mul_le_mul_of_nonneg_left nm2 (by linarith)
    have low := (E_bd p (p + 3) hp (by omega) (k * (1 - m * (1 - n))) (-(k * m * n)) (k * m * n) hz dn
      (by linarith) (by linarith) (by linarith)
      (by rw [abs_neg, abs_of_nonneg (by rw [mul_assoc]; linarith)]) (by rw [mul_assoc]; linarith)
      (by rw [mul_assoc]; linarith)).1
    have hz' : s (p + 1) - s (p + 2) = m * d (p + 1) := by
      rw [show s (p + 1) - s (p + 2) = -d (p + 2) by rw [t2]; ring,
        show p + 2 = p + 1 + 1 by ring, hm]; ring
    have upp := (E_bd (p + 1) (p + 2) (by omega) (by omega) m (-m) m hz' hm (by linarith) (by linarith)
      (by linarith) (by rw [abs_neg, abs_of_nonneg (by linarith)]) (by linarith) (by linarith)).2
    have hW : (-1) ^ (p + 1) * E (p + 2) (p + 3 - 2) ≤
        1003 / 1000 * k * (972 / 10000) * (f p * f (p + 3) * |d p|) := by
      rw [show p + 3 - 2 = p + 1 by omega, E_antisymm,
        show (-1 : ℚ) ^ (p + 1) * -E (p + 1) (p + 2) = (-1) ^ (p + 1 + 1) * E (p + 1) (p + 2) by
          rw [pow_succ _ (p + 1)]; ring]
      refine upp.trans ?_
      rw [show p + 3 - 1 = p + 2 by omega] at ff1
      have P1 : 0 ≤ f (p + 1) * f (p + 2) * |d (p + 1)| :=
        mul_nonneg (mul_nonneg (f_pos _).le (f_pos _).le) (abs_nonneg _)
      have P2 : f (p + 1) * f (p + 2) * |d (p + 1)| ≤
          1003 / 1000 * (f p * f (p + 3)) * (k * |d p|) := by
        rw [dk]; exact mul_le_mul_of_nonneg_right ff1 (mul_nonneg (by linarith) D0.le)
      calc _ ≤ 972 / 10000 * (f (p + 1) * f (p + 2) * |d (p + 1)|) :=
            mul_le_mul_of_nonneg_right (by linarith) P1
        _ ≤ 972 / 10000 * (1003 / 1000 * (f p * f (p + 3)) * (k * |d p|)) :=
            mul_le_mul_of_nonneg_left P2 (by norm_num)
        _ = _ := by ring
    have hX : (2418 / 100000 + 646 / 10000 * k) * (f p * f (p + 3) * |d p|) ≤
        (-1) ^ (p + 1) * E p (p + 3) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ P.le) low
      rw [mul_assoc k m n]; linarith
    have := fin_step A0 hA' P (by linarith) hX hW (by linarith)
    calc 0 < _ := this
      _ = _ := by ring
  rcases Nat.eq_or_lt_of_le hq4 with hq5 | hq5
  · -- the case q = p + 4
    obtain rfl : q = p + 4 := by omega
    rw [show p + 4 - 2 = p + 2 by omega, E_diag, mul_zero, sub_zero, mul_left_comm]
    rw [show p + 4 - 2 = p + 2 by omega] at hA'
    exact mul_pos (by linarith) lo1
  · -- the case q ≥ p + 5
    obtain ⟨r, rfl⟩ : ∃ r, q = p + 2 + 1 + r := ⟨q - p - 3, by omega⟩
    obtain ⟨m, m1, m2, hm⟩ := kap (p + 1) (by omega)
    obtain ⟨n, n1, n2, hn⟩ := kap (p + 2) (by omega)
    obtain ⟨x, x0, x1, -, hx⟩ := z_bound r (p + 3) (by omega)
    have dm : d (p + 2) = k * m * d p := by
      rw [show p + 2 = p + 1 + 1 by ring, hm, hk]; ring
    have dn : d (p + 3) = -(k * m * n) * d p := by
      rw [show p + 3 = p + 2 + 1 by ring, hn, dm]; ring
    have t1 : d (p + 1) = s (p + 1) - s p := rfl
    have t2 : d (p + 2) = s (p + 2) - s (p + 1) := rfl
    have t3 : d (p + 3) = s (p + 3) - s (p + 2) := rfl
    have hz : s p - s (p + 2 + 1 + r) = k * (1 - m * (1 - n * (1 - x))) * d p := by
      rw [show s p - s (p + 2 + 1 + r) =
        -(d (p + 1) + d (p + 2) + d (p + 3)) + (s (p + 3) - s (p + 3 + r)) by
          rw [t1, t2, t3]; ring_nf, hx, dn, dm, hk]; ring
    have a1 : 47 / 100 * (47 / 100) ≤ n * (1 - x) :=
      mul_le_mul n1 (by linarith) (by norm_num) (by linarith)
    have a2 : n * (1 - x) ≤ 53 / 100 * 1 :=
      mul_le_mul n2 (by linarith) (by linarith) (by norm_num)
    have b1 : 47 / 100 * (47 / 100) ≤ m * (1 - n * (1 - x)) :=
      mul_le_mul m1 (by linarith) (by norm_num) (by linarith)
    have b2 : m * (1 - n * (1 - x)) ≤ 53 / 100 * (1 - 47 / 100 * (47 / 100)) :=
      mul_le_mul m2 (by linarith) (by linarith) (by norm_num)
    have c1 : 47 / 100 * (1 - 53 / 100 * (1 - 47 / 100 * (47 / 100))) ≤
        k * (1 - m * (1 - n * (1 - x))) := mul_le_mul k1 (by linarith) (by norm_num) (by linarith)
    have c2 : k * (1 - m * (1 - n * (1 - x))) ≤ 53 / 100 * 1 :=
      mul_le_mul k2 (by linarith) (by linarith) (by norm_num)
    have km2 : k * m ≤ 53 / 100 * (53 / 100) := mul_le_mul k2 m2 (by linarith) (by norm_num)
    have km0 : 0 ≤ k * m := mul_nonneg (by linarith) (by linarith)
    have dq : |d (p + 2 + 1 + r)| ≤ 1489 / 10000 * |d p| := by
      have h1 := d_le r (p + 2) (by omega)
      have h2 : |d (p + 2)| ≤ 53 / 100 * (53 / 100) * |d p| := by
        rw [dm, abs_mul, abs_of_nonneg km0]; exact mul_le_mul_of_nonneg_right km2 D0.le
      linarith
    set y := d (p + 2 + 1 + r) / d p with hy
    have dn0 := d_ne p hp
    have hyd : d (p + 2 + 1 + r) = y * d p := by rw [hy]; field_simp
    have hY : |y| ≤ 1489 / 10000 := by
      rw [hy, abs_div, div_le_iff₀ D0]; exact dq
    have hY' := abs_le.1 hY
    have low := (E_bd p (p + 2 + 1 + r) hp (by omega) _ y (1489 / 10000) hz hyd (by linarith)
      (by linarith) (by linarith [hY'.1]) hY (by norm_num) (by linarith [hY'.2])).1
    have hX : 415 / 10000 * (f p * f (p + 2 + 1 + r) * |d p|) ≤
        (-1) ^ (p + 1) * E p (p + 2 + 1 + r) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ P.le) low
      linarith [hY'.2]
    have up3 := E_up (p + 2) (p + 2 + 1 + r - 2) (by omega) (by omega)
    have hW : (-1) ^ (p + 1) * E (p + 2) (p + 2 + 1 + r - 2) ≤
        28 / 1000 * (f p * f (p + 2 + 1 + r) * |d p|) := by
      rw [show (-1 : ℚ) ^ (p + 1) = (-1) ^ (p + 2 + 1) by
        rw [show p + 2 + 1 = p + 1 + 2 by ring, pow_add _ (p + 1) 2]; norm_num]
      refine up3.trans ?_
      have ff2 : f (p + 2) * f (p + 2 + 1 + r - 2) ≤
          1003 / 1000 * (f (p + 1) * f (p + 2 + 1 + r - 1)) := by
        have := ff_ratio (p + 1) (p + 2 + 1 + r - 2) (by omega) (by omega)
        rwa [show p + 2 + 1 + r - 2 + 1 = p + 2 + 1 + r - 1 by omega] at this
      have h2 : |d (p + 2)| ≤ 53 / 100 * (53 / 100) * |d p| := by
        rw [dm, abs_mul, abs_of_nonneg km0]; exact mul_le_mul_of_nonneg_right km2 D0.le
      have ff3 : f (p + 2) * f (p + 2 + 1 + r - 2) ≤ 1007 / 1000 * (f p * f (p + 2 + 1 + r)) := by
        have : 0 < f p * f (p + 2 + 1 + r) := by positivity
        linarith
      have h3 := mul_le_mul ff3 h2 (abs_nonneg _) (by positivity)
      linarith
    have := fin_step A0 hA' P (by norm_num) hX hW (by norm_num)
    calc 0 < _ := this
      _ = _ := by ring

/-! ### Small values of `p` -/

theorem fs_le_one' : ∀ m < 11, (0 ≤ f m ∧ f m ≤ 1) ∧ 0 ≤ f m * s m ∧ f m * s m ≤ 1 := by
  decide +kernel

theorem abs_wsum_le' (p k : ℕ) (hp : p < 11) (F : ℕ → ℚ) (hF : ∀ m < 11, 0 ≤ F m ∧ F m ≤ 1) :
    |∑ j ∈ range (p + 1), w j k * F (p - j)| ≤ 11 / ((k + 3).factorial : ℚ) := by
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
    _ ≤ 11 * (1 / ((k + 3).factorial : ℚ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((p + 1 : ℕ) : ℚ) ≤ (11 : ℕ) := by exact_mod_cast hp
        exact_mod_cast this
    _ = _ := by ring

/-- Center and radius of an interval for a linear form in `f (q - k) / f q`. -/
def cen (α β : ℕ → ℚ) : ℚ := ∑ k ∈ range 9, (α k * lo ^ k - β k * lo ^ (k + 1))
def rad (α β : ℕ → ℚ) : ℚ := ∑ k ∈ range 9, (|α k| * (hi ^ k - lo ^ k) +
  |β k| * (hi ^ (k + 1) - lo ^ (k + 1))) + 1 / 1000000

theorem lin_bd (α β : ℕ → ℚ) (hα : ∀ k, |α k| ≤ 11 / ((k + 3).factorial : ℚ))
    (hβ : ∀ k, |β k| ≤ 11 / ((k + 3).factorial : ℚ)) (q : ℕ) (hq : 26 ≤ q) :
    |∑ k ∈ range (q + 1), (α k * f (q - k) - β k * (f (q - k) * s (q - k))) - cen α β * f q| ≤
      rad α β * f q := by
  have fq := f_pos q
  rw [show q + 1 = 9 + (q - 8) by omega, sum_range_add]
  have h1 : |∑ k ∈ range 9, (α k * f (q - k) - β k * (f (q - k) * s (q - k))) - cen α β * f q| ≤
      (∑ k ∈ range 9, (|α k| * (hi ^ k - lo ^ k) + |β k| * (hi ^ (k + 1) - lo ^ (k + 1)))) *
        f q := by
    unfold cen
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk := mem_range.1 hk
    have a1 := f_lohi q k (by omega)
    have a2 := f_lohi q (k + 1) (by omega)
    have h5 := f_mul_s (q - (k + 1)) (f_pos _).ne'
    rw [show q - (k + 1) + 1 = q - k by omega] at h5
    rw [h5, show α k * f (q - k) - β k * f (q - (k + 1)) - (α k * lo ^ k - β k * lo ^ (k + 1)) * f q =
      α k * (f (q - k) - lo ^ k * f q) + -(β k * (f (q - (k + 1)) - lo ^ (k + 1) * f q)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 a1.1),
      abs_of_nonneg (sub_nonneg.2 a2.1), add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [a1.2]) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (by linarith [a2.2]) (abs_nonneg _))
  have h2 : |∑ i ∈ range (q - 8), (α (9 + i) * f (q - (9 + i)) -
      β (9 + i) * (f (q - (9 + i)) * s (q - (9 + i))))| ≤ 1 / 1000000 * f q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ range (q - 8), 25 / 4000 * (1 / 3) ^ (9 + i) * f q := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.1 hi
          have c1 := hα (9 + i)
          have c2 := hβ (9 + i)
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
          have F0 : (0 : ℚ) ≤ 11 / ((9 + i + 3).factorial : ℚ) := by positivity
          calc _ ≤ 11 / ((9 + i + 3).factorial : ℚ) * f (q - (9 + i)) +
                11 / ((9 + i + 3).factorial : ℚ) * (f (q - (9 + i)) * (17 / 14)) :=
                add_le_add (mul_le_mul_of_nonneg_right c1 c4.le)
                  (mul_le_mul c2 c8 (mul_nonneg c4.le c6) F0)
            _ = 11 * (31 / 14) / ((9 + i + 3).factorial : ℚ) * f (q - (9 + i)) := by ring
            _ ≤ 11 * (31 / 14) / ((9 + i + 3).factorial : ℚ) * ((17 / 14) ^ (9 + i) * f q) :=
                mul_le_mul_of_nonneg_left c3 (by positivity)
            _ = 11 * (31 / 14) * f q * ((17 / 14) ^ (9 + i) / ((9 + i + 3).factorial : ℚ)) := by
                ring
            _ ≤ 11 * (31 / 14) * f q * (1 / 4000 * (1 / 3) ^ (9 + i)) :=
                mul_le_mul_of_nonneg_left c7 (by positivity)
            _ ≤ _ := by
                have : 0 ≤ f q * (1 / 3) ^ (9 + i) := by positivity
                nlinarith
      _ = (∑ i ∈ range (q - 8), (25 / 4000 * (1 / 3) ^ 9) * (1 / 3 : ℚ) ^ i) * f q := by
          rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ fq.le
          refine (tail_bound _ 0 (25 / 4000 * (1 / 3) ^ 9) (1 / 3) (fun j => by positivity)
            (by norm_num) (by norm_num) (by norm_num) (fun j _ => le_rfl) _).trans ?_
          norm_num
  unfold rad
  rw [add_sub_right_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem S_eq (a q : ℕ) : S a q =
    ∑ k ∈ range (q + 1), (cb a k * f (q - k) - 0 * (f (q - k) * s (q - k))) := by
  unfold S cb
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, zero_mul, sub_zero]
  exact sum_congr rfl fun j _ => by ring

theorem ca_le (p : ℕ) (hp : p < 11) (k : ℕ) : |ca p k| ≤ 11 / ((k + 3).factorial : ℚ) :=
  abs_wsum_le' p k hp (fun m => f m * s m) fun m hm => (fs_le_one' m hm).2

theorem cb_le (p : ℕ) (hp : p < 11) (k : ℕ) : |cb p k| ≤ 11 / ((k + 3).factorial : ℚ) :=
  abs_wsum_le' p k hp f fun m hm => (fs_le_one' m hm).1

theorem ratio_num : ∀ p < 9, 1 ≤ p →
    0 < cen (cb (p - 1)) (fun _ => 0) - rad (cb (p - 1)) (fun _ => 0) ∧
    0 < cen (cb (p + 1)) (fun _ => 0) - rad (cb (p + 1)) (fun _ => 0) ∧
    0 < (-1) ^ (p + 1) * cen (ca p) (cb p) - rad (ca p) (cb p) ∧
    0 ≤ (-1) ^ (p + 1) * cen (ca (p + 2)) (cb (p + 2)) + rad (ca (p + 2)) (cb (p + 2)) ∧
    (cen (cb (p - 1)) (fun _ => 0) + rad (cb (p - 1)) (fun _ => 0)) *
      ((-1) ^ (p + 1) * cen (ca (p + 2)) (cb (p + 2)) + rad (ca (p + 2)) (cb (p + 2))) <
    (cen (cb (p + 1)) (fun _ => 0) - rad (cb (p + 1)) (fun _ => 0)) *
      ((-1) ^ (p + 1) * cen (ca p) (cb p) - rad (ca p) (cb p)) := by
  decide +kernel

theorem ratio_small (p q : ℕ) (hp : p < 9) (hp1 : 1 ≤ p) (hq : 28 ≤ q) :
    0 < (-1) ^ (p + 1) * (S (p + 1) (q - 2) * E p q - S (p - 1) q * E (p + 2) (q - 2)) := by
  have fq := f_pos q
  have fr := f_pos (q - 2)
  have hσ : |(-1 : ℚ) ^ (p + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have z0 : ∀ k : ℕ, |(fun _ => (0 : ℚ)) k| ≤ 11 / ((k + 3).factorial : ℚ) := fun k => by
    simp only [abs_zero]; positivity
  have h1 := lin_bd _ _ (cb_le (p - 1) (by omega)) z0 q (by omega)
  have h2 := lin_bd _ _ (cb_le (p + 1) (by omega)) z0 (q - 2) (by omega)
  have h3 := lin_bd _ _ (ca_le p (by omega)) (cb_le p (by omega)) q (by omega)
  have h4 := lin_bd _ _ (ca_le (p + 2) (by omega)) (cb_le (p + 2) (by omega)) (q - 2) (by omega)
  rw [← S_eq] at h1 h2
  rw [← E_eq] at h3 h4
  obtain ⟨n1, n2, n3, n4, n5⟩ := ratio_num p hp hp1
  rw [← one_mul |_ - _|, ← hσ, ← abs_mul] at h3 h4
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 h3
  have h4 := abs_le.1 h4
  generalize cen (cb (p - 1)) (fun _ => 0) = c1 at *
  generalize rad (cb (p - 1)) (fun _ => 0) = r1 at *
  generalize cen (cb (p + 1)) (fun _ => 0) = c2 at *
  generalize rad (cb (p + 1)) (fun _ => 0) = r2 at *
  generalize cen (ca p) (cb p) = c3 at *
  generalize rad (ca p) (cb p) = r3 at *
  generalize cen (ca (p + 2)) (cb (p + 2)) = c4 at *
  generalize rad (ca (p + 2)) (cb (p + 2)) = r4 at *
  generalize (-1 : ℚ) ^ (p + 1) = σ at *
  have k1 : S (p - 1) q ≤ (c1 + r1) * f q := by linarith [h1.2]
  have k1' : 0 ≤ S (p - 1) q := by
    have : 0 < (c1 - r1) * f q := mul_pos n1 fq
    linarith [h1.1]
  have k2 : (c2 - r2) * f (q - 2) ≤ S (p + 1) (q - 2) := by linarith [h2.1]
  have k3 : (σ * c3 - r3) * f q ≤ σ * E p q := by linarith [h3.1]
  have k4 : σ * E (p + 2) (q - 2) ≤ (σ * c4 + r4) * f (q - 2) := by linarith [h4.2]
  have m1 : (c2 - r2) * f (q - 2) * ((σ * c3 - r3) * f q) ≤ S (p + 1) (q - 2) * (σ * E p q) :=
    mul_le_mul k2 k3 (by positivity) (le_trans (by positivity) k2)
  have m2 : S (p - 1) q * (σ * E (p + 2) (q - 2)) ≤
      (c1 + r1) * f q * ((σ * c4 + r4) * f (q - 2)) :=
    (mul_le_mul_of_nonneg_left k4 k1').trans
      (mul_le_mul_of_nonneg_right k1 (mul_nonneg n4 fr.le))
  have m3 := mul_lt_mul_of_pos_right n5 (mul_pos fq fr)
  linarith

/-- The two products of values of `S` that are compared. -/
def G4 (a q : ℕ) : ℚ := (-1) ^ a * (S a q * S (a + 3) (q - 3) - S (a + 1) (q - 1) * S (a + 2) (q - 2))

theorem G4_eq (a q : ℕ) (hq : 3 ≤ q) : G4 a q =
    (-1) ^ (a + 1 + 1) * (S (a + 1 + 1) (q - 2) * E (a + 1) q -
      S (a + 1 - 1) q * E (a + 1 + 2) (q - 2)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have e1 := E_split a (q + 2)
  have e2 := E_split (a + 2) q
  unfold G4
  rw [show q + 3 - 2 = q + 1 by omega, show q + 3 - 3 = q by omega, show q + 3 - 1 = q + 2 by omega,
    show a + 1 - 1 = a by omega, show q + 3 = q + 2 + 1 by ring, e1, show a + 1 + 2 = a + 2 + 1 by ring,
    e2, pow_succ, pow_succ]
  ring

theorem G4_0 : ∀ q < 28, 5 ≤ q → 0 < G4 0 q := by decide +kernel
theorem G4_1 : ∀ q < 28, 5 ≤ q → 0 < G4 1 q := by decide +kernel
theorem G4_2 : ∀ q < 28, 6 ≤ q → 0 < G4 2 q := by decide +kernel
theorem G4_3 : ∀ q < 28, 7 ≤ q → 0 < G4 3 q := by decide +kernel
theorem G4_4 : ∀ q < 28, 8 ≤ q → 0 < G4 4 q := by decide +kernel
theorem G4_5 : ∀ q < 28, 9 ≤ q → 0 < G4 5 q := by decide +kernel
theorem G4_6 : ∀ q < 28, 10 ≤ q → 0 < G4 6 q := by decide +kernel
theorem G4_7 : ∀ q < 28, 11 ≤ q → 0 < G4 7 q := by decide +kernel

theorem G4_pos (a q : ℕ) (hq : a + 4 ≤ q) (h : ¬(a = 0 ∧ q = 4)) : 0 < G4 a q := by
  rcases Nat.lt_or_ge a 8 with ha | ha
  · rcases Nat.lt_or_ge q 28 with hq' | hq'
    · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact G4_0 q hq' (by omega)
      · exact G4_1 q hq' hq
      · exact G4_2 q hq' hq
      · exact G4_3 q hq' hq
      · exact G4_4 q hq' hq
      · exact G4_5 q hq' hq
      · exact G4_6 q hq' hq
      · exact G4_7 q hq' hq
    · rw [G4_eq a q (by omega)]
      exact ratio_small (a + 1) q (by omega) (by omega) hq'
  · rw [G4_eq a q (by omega)]
    exact ratio_large (a + 1) q (by omega) (by omega)

/-- **Zhu's conjecture on the quotients `dd i n / dd (i + 1) n`**, with its only exception. -/
theorem quotient_pattern (i n : ℕ) (hi : 2 ≤ i) (hn : 2 * (i + 1) < n) (h : ¬(i = 2 ∧ n = 7)) :
    (Even i → dd (i + 1) n * dd (i + 2) n < dd i n * dd (i + 3) n) ∧
    (Odd i → dd i n * dd (i + 3) n < dd (i + 1) n * dd (i + 2) n) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨q, rfl⟩ : ∃ q, n = a + 3 + (q + 3) := ⟨n - a - 6, by omega⟩
  have h0 := dd_eq a (q + 3)
  have h1 := dd_eq (a + 1) (q + 2)
  have h2 := dd_eq (a + 2) (q + 1)
  have h3 := dd_eq (a + 3) q
  rw [show a + 1 + 3 + (q + 2) = a + 3 + (q + 3) by ring, show a + 1 + 2 = a + 2 + 1 by ring] at h1
  rw [show a + 2 + 3 + (q + 1) = a + 3 + (q + 3) by ring] at h2
  rw [show a + 3 + 3 + q = a + 3 + (q + 3) by ring, show a + 3 + 2 = a + 2 + 3 by ring] at h3
  have key := G4_pos a (q + 3) (by omega) (by omega)
  unfold G4 at key
  rw [show q + 3 - 3 = q by omega, show q + 3 - 1 = q + 2 by omega,
    show q + 3 - 2 = q + 1 by omega] at key
  have N : (0 : ℚ) < ((a + 3 + (q + 3)).factorial : ℚ) ^ 2 := by positivity
  have key2 : (0 : ℚ) < (-1) ^ a * ((dd (a + 2) (a + 3 + (q + 3)) : ℚ) *
      dd (a + 2 + 3) (a + 3 + (q + 3)) - (dd (a + 2 + 1) (a + 3 + (q + 3)) : ℚ) *
      dd (a + 2 + 2) (a + 3 + (q + 3))) := by
    rw [h0, h1, h2, h3]
    calc _ < _ := mul_pos N key
      _ = _ := by ring
  have par : ∀ m, (Even (m + 2) ↔ Even m) ∧ (Odd (m + 2) ↔ Odd m) := fun m => by
    constructor
    · simp [Nat.even_add]
    · simp [Nat.odd_iff]
  constructor
  · intro he
    rw [((par a).1.1 he).neg_one_pow, one_mul, sub_pos] at key2
    exact_mod_cast key2
  · intro ho
    rw [((par a).2.1 ho).neg_one_pow, neg_one_mul, neg_sub, sub_pos] at key2
    exact_mod_cast key2

/-- The exception: for `n = 7` and `i = 2` the inequality is false. -/
theorem quotient_exception : dd 2 7 = 426 ∧ dd 3 7 = 363 ∧ dd 4 7 = 462 ∧ dd 5 7 = 363 := by
  have h0 := dd_eq 0 4
  have h1 := dd_eq 1 3
  have h2 := dd_eq 2 2
  have h3 := dd_eq 3 1
  have e : ((0 + 3 + 4).factorial : ℚ) * S 0 4 = 426 ∧ ((1 + 3 + 3).factorial : ℚ) * S 1 3 = 363 ∧
      ((2 + 3 + 2).factorial : ℚ) * S 2 2 = 462 ∧ ((3 + 3 + 1).factorial : ℚ) * S 3 1 = 363 := by
    decide +kernel
  rw [e.1] at h0
  rw [e.2.1] at h1
  rw [e.2.2.1] at h2
  rw [e.2.2.2] at h3
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

end DoubleDescent
