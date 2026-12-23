import Proofs.LehmerChar_Slope
import Mathlib.Tactic.LinearCombination

/-!
Closed forms of the bulk sums for the windows `D = 4, 6, 8`.
-/

namespace LehmerHomomesy

open Finset

theorem G_1 (N b : ℕ) :
    G 1 N b = (N : ℤ) - 2*(b : ℤ) - 1 := by
  rw [G_succ, G_zero, G_zero]; push_cast; ring

theorem G_2 (N b : ℕ) :
    G 2 N b = (N : ℤ)^2 - 4*(N : ℤ)*(b : ℤ) - (N : ℤ) + 4*(b : ℤ)^2 + 4*(b : ℤ) + 2 := by
  rw [G_succ, G_1, G_1]; push_cast; ring

theorem G_3 (N b : ℕ) :
    G 3 N b = (N : ℤ)^3 - 6*(N : ℤ)^2*(b : ℤ) + 12*(N : ℤ)*(b : ℤ)^2 + 6*(N : ℤ)*(b : ℤ) + 5*(N
      : ℤ) - 8*(b : ℤ)^3 - 12*(b : ℤ)^2 - 16*(b : ℤ) - 6 := by
  rw [G_succ, G_2, G_2]; push_cast; ring

theorem G_4 (N b : ℕ) :
    G 4 N b = (N : ℤ)^4 - 8*(N : ℤ)^3*(b : ℤ) + 2*(N : ℤ)^3 + 24*(N : ℤ)^2*(b : ℤ)^2 + 11*(N :
      ℤ)^2 - 32*(N : ℤ)*(b : ℤ)^3 - 24*(N : ℤ)*(b : ℤ)^2 - 56*(N : ℤ)*(b : ℤ) - 14*(N : ℤ) +
      16*(b : ℤ)^4 + 32*(b : ℤ)^3 + 80*(b : ℤ)^2 + 64*(b : ℤ) + 24 := by
  rw [G_succ, G_3, G_3]; push_cast; ring

theorem G_5 (N b : ℕ) :
    G 5 N b = (N : ℤ)^5 - 10*(N : ℤ)^4*(b : ℤ) + 5*(N : ℤ)^4 + 40*(N : ℤ)^3*(b : ℤ)^2 - 20*(N :
      ℤ)^3*(b : ℤ) + 25*(N : ℤ)^3 - 80*(N : ℤ)^2*(b : ℤ)^3 - 150*(N : ℤ)^2*(b : ℤ) - 5*(N : ℤ)^2
      + 80*(N : ℤ)*(b : ℤ)^4 + 80*(N : ℤ)*(b : ℤ)^3 + 360*(N : ℤ)*(b : ℤ)^2 + 180*(N : ℤ)*(b :
      ℤ) + 94*(N : ℤ) - 32*(b : ℤ)^5 - 80*(b : ℤ)^4 - 320*(b : ℤ)^3 - 400*(b : ℤ)^2 - 368*(b :
      ℤ) - 120 := by
  rw [G_succ, G_4, G_4]; push_cast; ring

def P41 (b k v e : ℤ) : ℤ :=
  -b^2*e + b^2 + b*e*k + b*e + b*k - 2*b*v - b

theorem sum_P41 (k v : ℕ) (e : ℤ) (b : ℕ) :
    1 * ∑ g ∈ range b, (e * G 1 (k + 1) g + ((g + 1 : ℤ) * G 0 (k + 2) (g + 1) + (k - 2 * v - 1
      + g : ℤ) * G 0 (k + 2) g)) = P41 b k v e := by
  induction b with
  | zero => simp [P41]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_1, G_zero, G_zero]
    unfold P41
    push_cast
    ring

def P42 (b k v e : ℤ) : ℤ :=
  -b^2*e - b^2 + b*e*k + b*e + b*k + 2*b*v + 3*b

theorem sum_P42 (k v : ℕ) (e : ℤ) (b : ℕ) :
    1 * ∑ g ∈ range b, (e * G 1 (k + 1) g + (-(g - 2 * v - 1 : ℤ) * G 0 (k + 2) (g + 1) + (k + 1
      - g : ℤ) * G 0 (k + 2) g)) = P42 b k v e := by
  induction b with
  | zero => simp [P42]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_1, G_zero, G_zero]
    unfold P42
    push_cast
    ring

def P61 (b k v e : ℤ) : ℤ :=
  -6*b^4*e + 6*b^4 + 12*b^3*e*k + 12*b^3*e - 4*b^3*k - 8*b^3*v - 12*b^3 - 9*b^2*e*k^2 -
    27*b^2*e*k - 30*b^2*e - 3*b^2*k^2 + 12*b^2*k*v + 3*b^2*k + 24*b^2*v + 30*b^2 + 3*b*e*k^3 +
    18*b*e*k^2 + 39*b*e*k + 24*b*e + 3*b*k^3 - 6*b*k^2*v + 12*b*k^2 - 30*b*k*v + b*k - 40*b*v -
    24*b

theorem sum_P61 (k v : ℕ) (e : ℤ) (b : ℕ) :
    3 * ∑ g ∈ range b, (e * G 3 (k + 1) g + ((g + 1 : ℤ) * G 2 (k + 2) (g + 1) + (k - 2 * v - 1
      + g : ℤ) * G 2 (k + 2) g)) = P61 b k v e := by
  induction b with
  | zero => simp [P61]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_3, G_2, G_2]
    unfold P61
    push_cast
    ring

def P62 (b k v e : ℤ) : ℤ :=
  -6*b^4*e - 6*b^4 + 12*b^3*e*k + 12*b^3*e + 12*b^3*k + 8*b^3*v + 20*b^3 - 9*b^2*e*k^2 -
    27*b^2*e*k - 30*b^2*e - 9*b^2*k^2 - 12*b^2*k*v - 39*b^2*k - 30*b^2 + 3*b*e*k^3 + 18*b*e*k^2
    + 39*b*e*k + 24*b*e + 3*b*k^3 + 6*b*k^2*v + 24*b*k^2 + 6*b*k*v + 45*b*k + 16*b*v + 40*b

theorem sum_P62 (k v : ℕ) (e : ℤ) (b : ℕ) :
    3 * ∑ g ∈ range b, (e * G 3 (k + 1) g + (-(g - 2 * v - 1 : ℤ) * G 2 (k + 2) (g + 1) + (k + 1
      - g : ℤ) * G 2 (k + 2) g)) = P62 b k v e := by
  induction b with
  | zero => simp [P62]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_3, G_2, G_2]
    unfold P62
    push_cast
    ring

def P81 (b k v e : ℤ) : ℤ :=
  -80*b^6*e + 80*b^6 + 240*b^5*e*k + 240*b^5*e - 144*b^5*k - 96*b^5*v - 240*b^5 - 300*b^4*e*k^2
    - 900*b^4*e*k - 1400*b^4*e + 60*b^4*k^2 + 240*b^4*k*v + 420*b^4*k + 480*b^4*v + 1400*b^4 +
    200*b^3*e*k^3 + 1200*b^3*e*k^2 + 3400*b^3*e*k + 2400*b^3*e + 40*b^3*k^3 - 240*b^3*k^2*v -
    1200*b^3*k*v - 1480*b^3*k - 1920*b^3*v - 2400*b^3 - 75*b^2*e*k^4 - 750*b^2*e*k^3 -
    3225*b^2*e*k^2 - 5550*b^2*e*k - 3920*b^2*e - 45*b^2*k^4 + 120*b^2*k^3*v - 330*b^2*k^3 +
    1080*b^2*k^2*v - 375*b^2*k^2 + 3600*b^2*k*v + 1710*b^2*k + 3840*b^2*v + 3920*b^2 +
    15*b*e*k^5 + 225*b*e*k^4 + 1375*b*e*k^3 + 3975*b*e*k^2 + 5570*b*e*k + 2760*b*e + 15*b*k^5 -
    30*b*k^4*v + 195*b*k^4 - 420*b*k^3*v + 875*b*k^3 - 2250*b*k^2*v + 1245*b*k^2 - 5220*b*k*v -
    1106*b*k - 4464*b*v - 2760*b

theorem sum_P81 (k v : ℕ) (e : ℤ) (b : ℕ) :
    15 * ∑ g ∈ range b, (e * G 5 (k + 1) g + ((g + 1 : ℤ) * G 4 (k + 2) (g + 1) + (k - 2 * v - 1
      + g : ℤ) * G 4 (k + 2) g)) = P81 b k v e := by
  induction b with
  | zero => simp [P81]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_5, G_4, G_4]
    unfold P81
    push_cast
    ring

def P82 (b k v e : ℤ) : ℤ :=
  -80*b^6*e - 80*b^6 + 240*b^5*e*k + 240*b^5*e + 240*b^5*k + 96*b^5*v + 336*b^5 - 300*b^4*e*k^2
    - 900*b^4*e*k - 1400*b^4*e - 300*b^4*k^2 - 240*b^4*k*v - 1140*b^4*k - 1400*b^4 +
    200*b^3*e*k^3 + 1200*b^3*e*k^2 + 3400*b^3*e*k + 2400*b^3*e + 200*b^3*k^3 + 240*b^3*k^2*v +
    1440*b^3*k^2 + 240*b^3*k*v + 3640*b^3*k + 960*b^3*v + 3360*b^3 - 75*b^2*e*k^4 -
    750*b^2*e*k^3 - 3225*b^2*e*k^2 - 5550*b^2*e*k - 3920*b^2*e - 75*b^2*k^4 - 120*b^2*k^3*v -
    870*b^2*k^3 - 360*b^2*k^2*v - 3585*b^2*k^2 - 1440*b^2*k*v - 6990*b^2*k - 3920*b^2 +
    15*b*e*k^5 + 225*b*e*k^4 + 1375*b*e*k^3 + 3975*b*e*k^2 + 5570*b*e*k + 2760*b*e + 15*b*k^5 +
    30*b*k^4*v + 255*b*k^4 + 180*b*k^3*v + 1555*b*k^3 + 810*b*k^2*v + 4785*b*k^2 + 660*b*k*v +
    6230*b*k + 1104*b*v + 3864*b

theorem sum_P82 (k v : ℕ) (e : ℤ) (b : ℕ) :
    15 * ∑ g ∈ range b, (e * G 5 (k + 1) g + (-(g - 2 * v - 1 : ℤ) * G 4 (k + 2) (g + 1) + (k +
      1 - g : ℤ) * G 4 (k + 2) g)) = P82 b k v e := by
  induction b with
  | zero => simp [P82]
  | succ b ih =>
    rw [sum_range_succ, mul_add, ih, G_5, G_4, G_4]
    unfold P82
    push_cast
    ring

/-! ### Splitting the sum at the two pattern values -/

theorem sum_split_less {N a b : ℕ} (f1 f2 F : ℕ → ℤ) (hab : a ≤ b) (hb : b ≤ N)
    (h1 : ∀ g < a, F g = f1 g) (h2 : ∀ g, a ≤ g → g < b → F g = -f1 g)
    (h3 : ∀ g, b ≤ g → F g = f2 g) :
    ∑ g ∈ range N, F g = 2 * ∑ g ∈ range a, f1 g - ∑ g ∈ range b, f1 g +
      ∑ g ∈ range N, f2 g - ∑ g ∈ range b, f2 g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [sum_range_add F, sum_range_add F, sum_range_add f1, sum_range_add f2 (a + c),
    sum_congr rfl fun g hg => h1 g (mem_range.1 hg),
    sum_congr rfl fun g hg => h2 (a + g) (by omega) (by have := mem_range.1 hg; omega),
    sum_congr rfl fun g _ => h3 (a + c + g) (by omega), sum_neg_distrib]
  ring

theorem sum_split_greater {N a b : ℕ} (f1 f2 F : ℕ → ℤ) (hab : a ≤ b) (hb : b ≤ N)
    (h1 : ∀ g < a, F g = f1 g) (h2 : ∀ g, a ≤ g → g < b → F g = -f2 g)
    (h3 : ∀ g, b ≤ g → F g = f2 g) :
    ∑ g ∈ range N, F g = ∑ g ∈ range a, f1 g + ∑ g ∈ range a, f2 g -
      2 * ∑ g ∈ range b, f2 g + ∑ g ∈ range N, f2 g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [sum_range_add F, sum_range_add F, sum_range_add f2 (a + c), sum_range_add f2 a,
    sum_congr rfl fun g hg => h1 g (mem_range.1 hg),
    sum_congr rfl fun g hg => h2 (a + g) (by omega) (by have := mem_range.1 hg; omega),
    sum_congr rfl fun g _ => h3 (a + c + g) (by omega), sum_neg_distrib]
  ring

/-- The two bulk sums together. -/
noncomputable def tot (s k v3 v4 : ℕ) : ℤ := sumA (s + 1) k v3 v4 + sumB s k v3 v4

theorem tot_eq (s k v3 v4 : ℕ) : tot s k v3 v4 = ∑ g ∈ range (k + 1),
    sg (v3 < g) * sg (v4 < g) *
      (sg (v4 < v3) * G (s + 1) (k + 1) g + wSum (G s (k + 2)) k v4 g) := by
  unfold tot sumA sumB
  rw [← sum_add_distrib]
  exact sum_congr rfl fun g _ => by ring

theorem tot_less {s k v3 v4 : ℕ} (h : v3 < v4) (hk : v4 < k) (f1 f2 : ℕ → ℤ)
    (h1 : f1 = fun g : ℕ => 1 * G (s + 1) (k + 1) g +
      ((g + 1 : ℤ) * G s (k + 2) (g + 1) + (k - 2 * v4 - 1 + g : ℤ) * G s (k + 2) g))
    (h2 : f2 = fun g : ℕ => 1 * G (s + 1) (k + 1) g +
      (-(g - 2 * v4 - 1 : ℤ) * G s (k + 2) (g + 1) + (k + 1 - g : ℤ) * G s (k + 2) g)) :
    tot s k v3 v4 = 2 * ∑ g ∈ range (v3 + 1), f1 g - ∑ g ∈ range (v4 + 1), f1 g +
      ∑ g ∈ range (k + 1), f2 g - ∑ g ∈ range (v4 + 1), f2 g := by
  subst h1 h2
  rw [tot_eq]
  refine sum_split_less _ _ _ (by omega) (by omega) ?_ ?_ ?_
  · intro g hg
    rw [sg_neg (by omega), sg_neg (by omega), sg_neg (by omega), wSum, if_pos (by omega)]
    ring
  · intro g hg hg'
    rw [sg_pos (by omega), sg_neg (by omega), sg_neg (by omega), wSum, if_pos (by omega)]
    ring
  · intro g hg
    rw [sg_pos (by omega), sg_pos (by omega), sg_neg (by omega), wSum, if_neg (by omega)]
    ring

theorem tot_greater {s k v3 v4 : ℕ} (h : v4 < v3) (hk : v3 < k) (f1 f2 : ℕ → ℤ)
    (h1 : f1 = fun g : ℕ => -1 * G (s + 1) (k + 1) g +
      ((g + 1 : ℤ) * G s (k + 2) (g + 1) + (k - 2 * v4 - 1 + g : ℤ) * G s (k + 2) g))
    (h2 : f2 = fun g : ℕ => -1 * G (s + 1) (k + 1) g +
      (-(g - 2 * v4 - 1 : ℤ) * G s (k + 2) (g + 1) + (k + 1 - g : ℤ) * G s (k + 2) g)) :
    tot s k v3 v4 = ∑ g ∈ range (v4 + 1), f1 g + ∑ g ∈ range (v4 + 1), f2 g -
      2 * ∑ g ∈ range (v3 + 1), f2 g + ∑ g ∈ range (k + 1), f2 g := by
  subst h1 h2
  rw [tot_eq]
  refine sum_split_greater _ _ _ (by omega) (by omega) ?_ ?_ ?_
  · intro g hg
    rw [sg_neg (by omega), sg_neg (by omega), sg_pos (by omega), wSum, if_pos (by omega)]
    ring
  · intro g hg hg'
    rw [sg_neg (by omega), sg_pos (by omega), sg_pos (by omega), wSum, if_neg (by omega)]
    ring
  · intro g hg
    rw [sg_pos (by omega), sg_pos (by omega), sg_pos (by omega), wSum, if_neg (by omega)]
    ring

/-! ### Window 4 -/

theorem tot4_less {k v3 v4 : ℕ} (h : v3 < v4) (hk : v4 < k) :
    tot 0 k v3 v4 = 2 * (k - v4 : ℤ) * (2 * v3 - v4 + 1) := by
  have h1 := sum_P41 k v4 1 (v3 + 1)
  have h2 := sum_P41 k v4 1 (v4 + 1)
  have h3 := sum_P42 k v4 1 (k + 1)
  have h4 := sum_P42 k v4 1 (v4 + 1)
  rw [tot_less h hk _ _ rfl rfl]
  unfold P41 at h1 h2
  unfold P42 at h3 h4
  push_cast at h1 h2 h3 h4
  linear_combination 2 * h1 - h2 + h3 - h4

theorem tot4_greater {k v3 v4 : ℕ} (h : v4 < v3) (hk : v3 < k) :
    tot 0 k v3 v4 = 2 * (v4 + 1 : ℤ) * (k - 2 * v3 + v4) := by
  have h1 := sum_P41 k v4 (-1) (v4 + 1)
  have h2 := sum_P42 k v4 (-1) (v4 + 1)
  have h3 := sum_P42 k v4 (-1) (v3 + 1)
  have h4 := sum_P42 k v4 (-1) (k + 1)
  rw [tot_greater h hk _ _ rfl rfl]
  unfold P41 at h1
  unfold P42 at h2 h3 h4
  push_cast at h1 h2 h3 h4
  linear_combination h1 + h2 - 2 * h3 + h4

/-! ### Window 6 when the window 4 sum vanishes -/

theorem tot6_less {k v3 v4 c : ℕ} (hc : 1 ≤ c) (h3 : v3 + 1 = c) (h4 : v4 + 1 = 2 * c)
    (hk : v4 < k) :
    3 * tot 2 k v3 v4 = 8 * c * (k + 1 - 2 * c) * (k + 2 - 2 * c) * (5 * c - 3 - k : ℤ) := by
  have h1 := sum_P61 k v4 1 (v3 + 1)
  have h2 := sum_P61 k v4 1 (v4 + 1)
  have h5 := sum_P62 k v4 1 (k + 1)
  have h6 := sum_P62 k v4 1 (v4 + 1)
  rw [tot_less (by omega) hk _ _ rfl rfl]
  have e3 : (v3 : ℤ) = c - 1 := by omega
  have e4 : (v4 : ℤ) = 2 * c - 1 := by omega
  unfold P61 at h1 h2
  unfold P62 at h5 h6
  push_cast at h1 h2 h5 h6
  have key := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (2 * ·) h1) h2)
    (congrArg₂ (· - ·) h5 h6)
  refine Eq.trans ?_ (key.trans ?_)
  · ring
  · rw [e3, e4]; ring

theorem tot6_greater {k v3 v4 c : ℕ} (hc : 1 ≤ c) (h3 : v3 + c = k) (h4 : v4 + 2 * c = k) :
    3 * tot 2 k v3 v4 = 8 * c * (k + 1 - 2 * c) * (k + 2 - 2 * c) * (5 * c - 3 - k : ℤ) := by
  have h1 := sum_P61 k v4 (-1) (v4 + 1)
  have h2 := sum_P62 k v4 (-1) (v4 + 1)
  have h5 := sum_P62 k v4 (-1) (v3 + 1)
  have h6 := sum_P62 k v4 (-1) (k + 1)
  rw [tot_greater (by omega) (by omega) _ _ rfl rfl]
  have e3 : (v3 : ℤ) = k - c := by omega
  have e4 : (v4 : ℤ) = k - 2 * c := by omega
  unfold P61 at h1
  unfold P62 at h2 h5 h6
  push_cast at h1 h2 h5 h6
  have key := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2)
    (congrArg (2 * ·) h5)) h6
  refine Eq.trans ?_ (key.trans ?_)
  · ring
  · rw [e3, e4]; ring

/-! ### Window 8 when the window 4 and window 6 sums vanish -/

theorem tot8_less {k v3 v4 c : ℕ} (hc : 1 ≤ c) (h3 : v3 + 1 = c) (h4 : v4 + 1 = 2 * c)
    (hk : v4 < k) (hkc : k + 3 = 5 * c) :
    15 * tot 4 k v3 v4 =
      3 * (64 * c ^ 2 * (c - 1) * (2 * c - 1) * (3 * c - 2) * (3 * c - 1) : ℤ) := by
  have h1 := sum_P81 k v4 1 (v3 + 1)
  have h2 := sum_P81 k v4 1 (v4 + 1)
  have h5 := sum_P82 k v4 1 (k + 1)
  have h6 := sum_P82 k v4 1 (v4 + 1)
  rw [tot_less (by omega) hk _ _ rfl rfl]
  have e3 : (v3 : ℤ) = c - 1 := by omega
  have e4 : (v4 : ℤ) = 2 * c - 1 := by omega
  have e5 : (k : ℤ) = 5 * c - 3 := by omega
  unfold P81 at h1 h2
  unfold P82 at h5 h6
  push_cast at h1 h2 h5 h6
  have key := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (2 * ·) h1) h2)
    (congrArg₂ (· - ·) h5 h6)
  refine Eq.trans ?_ (key.trans ?_)
  · ring
  · rw [e3, e4, e5]; ring

theorem tot8_greater {k v3 v4 c : ℕ} (hc : 1 ≤ c) (h3 : v3 + c = k) (h4 : v4 + 2 * c = k)
    (hkc : k + 3 = 5 * c) :
    15 * tot 4 k v3 v4 =
      3 * (64 * c ^ 2 * (c - 1) * (2 * c - 1) * (3 * c - 2) * (3 * c - 1) : ℤ) := by
  have h1 := sum_P81 k v4 (-1) (v4 + 1)
  have h2 := sum_P82 k v4 (-1) (v4 + 1)
  have h5 := sum_P82 k v4 (-1) (v3 + 1)
  have h6 := sum_P82 k v4 (-1) (k + 1)
  rw [tot_greater (by omega) (by omega) _ _ rfl rfl]
  have e3 : (v3 : ℤ) = 4 * c - 3 := by omega
  have e4 : (v4 : ℤ) = 3 * c - 3 := by omega
  have e5 : (k : ℤ) = 5 * c - 3 := by omega
  unfold P81 at h1
  unfold P82 at h2 h5 h6
  push_cast at h1 h2 h5 h6
  have key := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2)
    (congrArg (2 * ·) h5)) h6
  refine Eq.trans ?_ (key.trans ?_)
  · ring
  · rw [e3, e4, e5]; ring

end LehmerHomomesy
