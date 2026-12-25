import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Coefficients of the powers of `(1 + x + y) (1 + 1/x + 1/y) - 1`
-/

namespace Hesitating

/-- Multiplication by the Laurent polynomial `(1 + x + y) (1 + 1/x + 1/y) - 1`. -/
def T (f : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ :=
  2 * f i j + f (i - 1) j + f (i + 1) j + f i (j - 1) + f i (j + 1) + f (i - 1) (j + 1) +
    f (i + 1) (j - 1)

/-- `c n i j` is the coefficient of `x ^ i y ^ j` in the `n`-th power. -/
def c : ℕ → ℤ → ℤ → ℤ
  | 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | n + 1 => T (c n)

theorem c_swap (n : ℕ) (i j : ℤ) : c n i j = c n j i := by
  induction n generalizing i j with
  | zero => simp only [c, and_comm]
  | succ n ih =>
    simp only [c, T]
    rw [ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j - 1), ih i (j + 1), ih (i - 1) (j + 1),
      ih (i + 1) (j - 1)]
    ring

theorem c_refl (n : ℕ) (i j : ℤ) : c n i j = c n (i + j) (-j) := by
  induction n generalizing i j with
  | zero => simp only [c]; congr 1; simp only [eq_iff_iff]; omega
  | succ n ih =>
    simp only [c, T]
    rw [ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j - 1), ih i (j + 1), ih (i - 1) (j + 1),
      ih (i + 1) (j - 1)]
    ring_nf

theorem c_support (n : ℕ) (i j : ℤ) (h : (n : ℤ) < i ∨ (n : ℤ) < i + j) : c n i j = 0 := by
  induction n generalizing i j with
  | zero => simp only [c]; rw [if_neg]; push_cast at h; omega
  | succ n ih =>
    push_cast at h
    simp only [c, T]
    rw [ih i j (by omega), ih (i - 1) j (by omega), ih (i + 1) j (by omega),
      ih i (j - 1) (by omega), ih i (j + 1) (by omega), ih (i - 1) (j + 1) (by omega),
      ih (i + 1) (j - 1) (by omega)]
    norm_num

/-- The operator `(y ∂S/∂y) x ∂/∂x - (x ∂S/∂x) y ∂/∂y` on coefficients. -/
def E (f : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ :=
  -j * f (i - 1) j + j * f (i + 1) j + i * f i (j - 1) - i * f i (j + 1) -
    (i + j) * f (i - 1) (j + 1) + (i + j) * f (i + 1) (j - 1)

theorem E_T (f : ℤ → ℤ → ℤ) (i j : ℤ) : E (T f) i j = T (E f) i j := by
  simp only [E, T]; ring_nf

theorem E_c (n : ℕ) (i j : ℤ) : E (c n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    simp only [E, c]
    split_ifs <;> first | omega | (simp only [mul_one, mul_zero]; omega)
  | succ n ih =>
    change E (T (c n)) i j = 0
    rw [E_T]; simp only [T, ih]; norm_num

/-- The relation at `(2, 1)`. -/
theorem relation (n : ℕ) :
    2 * c n 2 0 + 3 * c n 3 0 - c n 1 1 - 3 * c n 2 1 + c n 3 1 - 2 * c n 2 2 = 0 := by
  have h := E_c n 2 1
  have h1 := c_swap n 1 2
  simp only [E] at h
  norm_num at h
  linarith

/-- The reflection sum for the octant `0 ≤ y ≤ x`. -/
def oct (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  f x y - f (x + 1) (y - 1) + f (x + 3) (y - 2) - f (x + 4) (y - 2) + f (x + 5) (y - 1) -
    f (x + 5) y + f (x + 4) (y + 2) - f (x + 3) (y + 3) + f (x + 1) (y + 4) - f x (y + 4) +
    f (x - 1) (y + 3) - f (x - 1) (y + 2)

/-- The reflection sum for the quadrant. -/
def quad (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  f x y - f (x + 2) (y - 1) - f (x - 1) (y + 2) + f x (y + 3) + f (x + 3) y - f (x + 2) (y + 2)

theorem oct_T (f : ℤ → ℤ → ℤ) (x y : ℤ) : oct (T f) x y = T (oct f) x y := by
  simp only [oct, T]; ring_nf

theorem quad_T (f : ℤ → ℤ → ℤ) (x y : ℤ) : quad (T f) x y = T (quad f) x y := by
  simp only [quad, T]; ring_nf

/-- Antisymmetry of the octant sum under the reflection in `y = x + 1`. -/
theorem oct_anti (n : ℕ) (x y : ℤ) : oct (c n) (y - 1) (x + 1) = -oct (c n) x y := by
  simp only [oct]
  rw [c_swap n (y - 1), c_swap n (y - 1 + 1), c_swap n (y - 1 + 3), c_swap n (y - 1 + 4),
    c_swap n (y - 1 + 5), c_swap n (y - 1 + 5), c_swap n (y - 1 + 4), c_swap n (y - 1 + 3),
    c_swap n (y - 1 + 1), c_swap n (y - 1), c_swap n (y - 1 - 1), c_swap n (y - 1 - 1)]
  ring_nf

theorem oct_diag (n : ℕ) (x : ℤ) : oct (c n) x (x + 1) = 0 := by
  have := oct_anti n x (x + 1)
  rw [show x + 1 - 1 = x by ring] at this
  omega

theorem oct_bottom (n : ℕ) (x : ℤ) : oct (c n) x (-1) = 0 := by
  have h1 := c_refl n x (-1)
  have h2 := c_refl n (x + 1) (-2)
  have h3 := c_refl n (x + 3) (-3)
  have h4 := c_refl n (x + 4) (-3)
  have h5 := c_refl n (x + 5) (-2)
  have h6 := c_refl n (x + 5) (-1)
  simp only [oct]
  ring_nf at *
  linarith

theorem quad_bottom (n : ℕ) (x : ℤ) : quad (c n) x (-1) = 0 := by
  have h1 := c_refl n x (-1)
  have h2 := c_refl n (x + 2) (-2)
  have h3 := c_refl n (x + 3) (-1)
  simp only [quad]
  ring_nf at *
  linarith

theorem quad_swap (n : ℕ) (x y : ℤ) : quad (c n) x y = quad (c n) y x := by
  simp only [quad]
  rw [c_swap n x y, c_swap n (x + 2) (y - 1), c_swap n (x - 1) (y + 2), c_swap n x (y + 3),
    c_swap n (x + 3) y, c_swap n (x + 2) (y + 2)]
  ring

theorem quad_left (n : ℕ) (y : ℤ) : quad (c n) (-1) y = 0 := by
  rw [quad_swap, quad_bottom]

/-! ### Telescoping -/

/-- Partial sums along the axis. -/
def PA (f : ℤ → ℤ → ℤ) (x : ℤ) : ℤ :=
  f x 0 + f (x + 1) 0 + f (x + 2) 0 + f (x + 3) 0 + f (x + 4) 0 -
    f x 1 - f (x + 1) 1 - f (x + 2) 1 - f (x + 3) 1 -
    f (x - 1) 2 - f x 2 - f (x + 2) 2 - f (x + 3) 2 +
    f (x - 1) 3 + f x 3 + f (x + 1) 3 + f (x + 2) 3 - f x 4

/-- Partial sums along the thick diagonal. -/
def PD (f : ℤ → ℤ → ℤ) (y : ℤ) : ℤ :=
  f y y + f (y + 1) (y + 1) + f (y + 2) (y + 2) +
    f (y + 1) y + f (y + 2) (y + 1) + f (y + 3) (y + 2) -
    f (y + 1) (y - 1) - 2 * f (y + 2) y - 2 * f (y + 3) (y + 1) -
    2 * f (y + 2) (y - 1) - f (y + 3) y - f (y + 4) (y + 1) +
    f (y + 3) (y - 1) + f (y + 3) (y - 2) + f (y + 4) (y - 1) + f (y + 5) (y - 1) -
    f (y + 5) (y - 2)

theorem oct_axis (n : ℕ) (x : ℤ) : oct (c n) x 0 = PA (c n) x - PA (c n) (x + 1) := by
  have h2 := c_refl n (x + 1) (-1)
  have h3 := c_refl n (x + 3) (-2)
  have h4 := c_refl n (x + 4) (-2)
  have h5 := c_refl n (x + 5) (-1)
  simp only [oct, PA]
  ring_nf at *
  linarith

theorem oct_thick (n : ℕ) (y : ℤ) :
    oct (c n) y y + oct (c n) (y + 1) y = PD (c n) y - PD (c n) (y + 1) := by
  have h1 := c_swap n (y + 1) (y + 4)
  have h2 := c_swap n y (y + 4)
  have h3 := c_swap n (y - 1) (y + 3)
  have h4 := c_swap n (y - 1) (y + 2)
  have h5 := c_swap n (y + 2) (y + 4)
  have h6 := c_swap n (y + 1) (y + 4)
  have h7 := c_swap n y (y + 3)
  have h8 := c_swap n y (y + 2)
  simp only [oct, PD]
  ring_nf at *
  linarith

theorem PA_large (n : ℕ) (x : ℤ) (h : (n : ℤ) < x) : PA (c n) x = 0 := by
  simp only [PA]
  repeat rw [c_support n _ _ (by omega)]
  norm_num

theorem PD_large (n : ℕ) (y : ℤ) (h : (n : ℤ) < y) : PD (c n) y = 0 := by
  simp only [PD]
  repeat rw [c_support n _ _ (by omega)]
  norm_num

/-- The three boundary values agree. -/
theorem PA_zero (n : ℕ) : PA (c n) 0 = quad (c n) 0 0 := by
  have h1 := c_refl n (-1) 2
  have h2 := c_refl n (-1) 3
  have h3 := c_refl n 2 (-1)
  have h4 := c_refl n 1 (-2)
  have h5 := c_refl n 2 (-3)
  have h6 := c_swap n (-1) 2
  have h7 := c_swap n (-1) 3
  have h8 := c_refl n 3 (-1)
  have h9 := c_swap n 0 1
  have h10 := c_swap n 0 2
  have h11 := c_swap n 0 3
  have h12 := c_swap n 0 4
  have h13 := c_swap n 1 2
  have h14 := c_swap n 1 3
  have h15 := c_swap n 2 3
  simp only [PA, quad]
  norm_num at *
  linarith

theorem PD_zero (n : ℕ) : PD (c n) 0 = PA (c n) 0 := by
  have h0 := relation n
  have h1 := c_refl n 1 (-1)
  have h2 := c_refl n 2 (-1)
  have h3 := c_refl n 3 (-1)
  have h4 := c_refl n 3 (-2)
  have h5 := c_refl n 4 (-1)
  have h6 := c_refl n 5 (-1)
  have h7 := c_refl n 5 (-2)
  have h8 := c_swap n (-1) 2
  have h9 := c_swap n (-1) 3
  have h10 := c_swap n 0 1
  have h11 := c_swap n 0 2
  have h12 := c_swap n 0 3
  have h13 := c_swap n 0 4
  have h14 := c_swap n 1 2
  have h15 := c_swap n 1 3
  have h16 := c_swap n 2 3
  simp only [PA, PD]
  norm_num at *
  linarith

end Hesitating
