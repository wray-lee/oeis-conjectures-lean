import Proofs.GuGamma

/-!
# The weights of the gamma expansion and the pointwise inequality

`wt a b k = a.choose k * b.choose k / (a + b - k).choose k`, written with factorials.
-/

namespace GammaULC
open Finset Nat

/-- The weight of the `k`-th gamma coefficient in the normalised coefficient at `(a, b)`. -/
noncomputable def wt (a b k : ℕ) : ℝ :=
  ((a + b - 2 * k)! * a.descFactorial k * b.descFactorial k : ℕ) / (k ! * (a + b - k)! : ℕ)

theorem wt_nonneg (a b k : ℕ) : 0 ≤ wt a b k := by unfold wt; positivity

theorem wt_symm (a b k : ℕ) : wt a b k = wt b a k := by
  unfold wt
  rw [add_comm a b]
  congr 2
  ring

theorem wt_zero_left {a b k : ℕ} (h : a < k) : wt a b k = 0 := by
  unfold wt
  rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
  simp

theorem wt_zero_right {a b k : ℕ} (h : b < k) : wt a b k = 0 := by
  rw [wt_symm, wt_zero_left h]

theorem desc_add (k x : ℕ) : ((k + x).descFactorial k : ℝ) = (k + x)! / x ! := by
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_right k x)
  rw [Nat.add_sub_cancel_left] at h
  have hx : (x ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hx]
  exact_mod_cast (by rw [mul_comm]; exact h)

theorem wt_add (k x y : ℕ) : wt (k + x) (k + y) k
    = (x + y)! * (k + x)! * (k + y)! / (x ! * y ! * k ! * (k + x + y)!) := by
  unfold wt
  have e1 : k + x + (k + y) - 2 * k = x + y := by omega
  have e2 : k + x + (k + y) - k = k + x + y := by omega
  rw [e1, e2]
  push_cast
  rw [desc_add, desc_add]
  have hx : (x ! : ℝ) ≠ 0 := by positivity
  have hy : (y ! : ℝ) ≠ 0 := by positivity
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hn : ((k + x + y)! : ℝ) ≠ 0 := by positivity
  field_simp

theorem wt_ne {a b k : ℕ} (h : wt a b k ≠ 0) : k ≤ a ∧ k ≤ b := by
  constructor
  · by_contra hc; exact h (wt_zero_left (not_le.1 hc))
  · by_contra hc; exact h (wt_zero_right (not_le.1 hc))

theorem ratio_down {a b k : ℕ} (hab : a ≤ b) (hk : k ≤ a + 1) :
    wt a (b + 2) k = wt (a + 1) (b + 1) k
      * (((b : ℝ) + 2) * (a + 1 - k) / ((a + 1) * (b + 2 - k))) := by
  rcases Nat.lt_or_ge a k with h | h
  · obtain rfl : k = a + 1 := by omega
    rw [wt_zero_left h]
    push_cast
    simp
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (h.trans hab)
    have e1 : k + y + 2 = k + (y + 2) := by ring
    have e2 : k + x + 1 = k + (x + 1) := by ring
    have e3 : k + y + 1 = k + (y + 1) := by ring
    rw [e1, e2, e3, wt_add, wt_add]
    have f1 : x + (y + 2) = x + 1 + (y + 1) := by ring
    have f2 : k + x + (y + 2) = k + (x + 1) + (y + 1) := by ring
    rw [f1, f2]
    have g1 : (k + (y + 2))! = (k + y + 2) * (k + (y + 1))! := by
      rw [show k + (y + 2) = (k + (y + 1)) + 1 by ring, Nat.factorial_succ]; ring
    have g2 : (y + 2)! = (y + 2) * (y + 1)! := by rw [Nat.factorial_succ]
    have g3 : (k + (x + 1))! = (k + x + 1) * (k + x)! := by
      rw [show k + (x + 1) = (k + x) + 1 by ring, Nat.factorial_succ]
    have g4 : (x + 1)! = (x + 1) * x ! := by rw [Nat.factorial_succ]
    rw [g1, g2, g3, g4]
    push_cast
    have hx : (x ! : ℝ) ≠ 0 := by positivity
    have hy : ((y + 1)! : ℝ) ≠ 0 := by positivity
    have hk0 : (k ! : ℝ) ≠ 0 := by positivity
    have hn : ((k + (x + 1) + (y + 1))! : ℝ) ≠ 0 := by positivity
    have hd1 : (k : ℝ) + x + 1 ≠ 0 := by positivity
    have hd2 : (k : ℝ) + y + 2 - k ≠ 0 := by
      rw [show (k : ℝ) + y + 2 - k = y + 2 by ring]; positivity
    have hd3 : (y : ℝ) + 2 ≠ 0 := by positivity
    have hd4 : (x : ℝ) + 1 ≠ 0 := by positivity
    rw [show (k : ℝ) + y + 2 - k = y + 2 by ring, show (k : ℝ) + x + 1 - k = x + 1 by ring]
    field_simp

theorem ratio_up {a b k : ℕ} (hk : k ≤ a + 1) (hb : k ≤ b + 1) :
    wt (a + 2) b k = wt (a + 1) (b + 1) k
      * (((a : ℝ) + 2) * (b + 1 - k) / ((b + 1) * (a + 2 - k))) := by
  rcases Nat.lt_or_ge b k with h | h
  · obtain rfl : k = b + 1 := by omega
    rw [wt_zero_right h]
    push_cast
    simp
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hk
    have ha : (a : ℝ) = k + x - 1 := by
      have : ((a + 1 : ℕ) : ℝ) = ((k + x : ℕ) : ℝ) := by rw [hx]
      push_cast at this; linarith
    have e1 : a + 2 = k + (x + 1) := by omega
    have e2 : k + y + 1 = k + (y + 1) := by ring
    rw [e1, hx, e2, wt_add, wt_add, ha]
    have f1 : x + 1 + y = x + (y + 1) := by ring
    have f2 : k + (x + 1) + y = k + x + (y + 1) := by ring
    rw [f1, f2]
    have g1 : (k + (y + 1))! = (k + y + 1) * (k + y)! := by
      rw [show k + (y + 1) = (k + y) + 1 by ring, Nat.factorial_succ]
    have g2 : (y + 1)! = (y + 1) * y ! := by rw [Nat.factorial_succ]
    have g3 : (k + (x + 1))! = (k + x + 1) * (k + x)! := by
      rw [show k + (x + 1) = (k + x) + 1 by ring, Nat.factorial_succ]
    have g4 : (x + 1)! = (x + 1) * x ! := by rw [Nat.factorial_succ]
    rw [g1, g2, g3, g4]
    push_cast
    have hx : (x ! : ℝ) ≠ 0 := by positivity
    have hy : (y ! : ℝ) ≠ 0 := by positivity
    have hk0 : (k ! : ℝ) ≠ 0 := by positivity
    have hn : ((k + x + (y + 1))! : ℝ) ≠ 0 := by positivity
    have hd1 : (k : ℝ) + y + 1 ≠ 0 := by positivity
    have hd3 : (y : ℝ) + 1 ≠ 0 := by positivity
    have hd4 : (x : ℝ) + 1 ≠ 0 := by positivity
    rw [show (k : ℝ) + y + 1 - k = y + 1 by ring, show (k : ℝ) + x - 1 + 2 - k = x + 1 by ring,
      show (k : ℝ) + x - 1 + 2 = k + x + 1 by ring]
    field_simp

/-- The factor between `wt a b (k - 1)` and `wt a b k`. -/
noncomputable def ef (a b k : ℝ) : ℝ :=
  k * (a + b - 2 * k + 2) * (a + b - 2 * k + 1) / ((a + b - k + 1) * (a - k + 1) * (b - k + 1))

theorem ratio_shift {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    shift (wt a b) k = wt a b k * ef a b k := by
  rcases k with _ | k
  · simp [shift, ef]
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [shift]
    have e1 : k + 1 + x = k + (x + 1) := by ring
    have e2 : k + 1 + y = k + (y + 1) := by ring
    rw [show wt (k + 1 + x) (k + 1 + y) k = wt (k + (x + 1)) (k + (y + 1)) k by rw [e1, e2],
      wt_add, wt_add]
    have g1 : (x + 1 + (y + 1))! = (x + y + 2) * ((x + y + 1) * (x + y)!) := by
      rw [show x + 1 + (y + 1) = (x + y + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have g2 : (k + (x + 1) + (y + 1))! = (k + x + y + 2) * (k + 1 + x + y)! := by
      rw [show k + (x + 1) + (y + 1) = (k + 1 + x + y) + 1 by ring, Nat.factorial_succ]; ring
    have g3 : (k + 1)! = (k + 1) * k ! := by rw [Nat.factorial_succ]
    have g4 : (x + 1)! = (x + 1) * x ! := by rw [Nat.factorial_succ]
    have g5 : (y + 1)! = (y + 1) * y ! := by rw [Nat.factorial_succ]
    rw [g1, g2, g3, g4, g5, ← e1, ← e2]
    unfold ef
    push_cast
    have hx : (x ! : ℝ) ≠ 0 := by positivity
    have hy : (y ! : ℝ) ≠ 0 := by positivity
    have hk0 : (k ! : ℝ) ≠ 0 := by positivity
    have hn : ((k + 1 + x + y)! : ℝ) ≠ 0 := by positivity
    have hd1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (k : ℝ) + x + y + 2 ≠ 0 := by positivity
    have hd3 : (y : ℝ) + 1 ≠ 0 := by positivity
    have hd4 : (x : ℝ) + 1 ≠ 0 := by positivity
    rw [show (k : ℝ) + 1 + x + (k + 1 + y) - 2 * (k + 1) + 2 = x + y + 2 by ring,
      show (k : ℝ) + 1 + x + (k + 1 + y) - 2 * (k + 1) + 1 = x + y + 1 by ring,
      show (k : ℝ) + 1 + x + (k + 1 + y) - (k + 1) + 1 = k + x + y + 2 by ring,
      show (k : ℝ) + 1 + x - (k + 1) + 1 = x + 1 by ring,
      show (k : ℝ) + 1 + y - (k + 1) + 1 = y + 1 by ring]
    field_simp

theorem wt_top {a b : ℕ} (h : a ≤ b) : wt a b a = 1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
  have := wt_add a 0 y
  simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] at this
  rw [this]
  have hy : (y ! : ℝ) ≠ 0 := by positivity
  have hk0 : (a ! : ℝ) ≠ 0 := by positivity
  have hn : ((a + y)! : ℝ) ≠ 0 := by positivity
  field_simp

end GammaULC
