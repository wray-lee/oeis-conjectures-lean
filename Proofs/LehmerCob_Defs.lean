import Proofs.LehmerHomomesy_Orbit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coboundaries of digit polynomials under Lehmer code rotation

For `b ≥ 2` the polynomial `gB b m x = x (x-1) ⋯ (x-b+2) (m-x)` vanishes at `x = 0` and at `x = m`.
Therefore its value at a rotated digit is `gB b m (x + 1)`, also when the digit wraps around.
`pot a b` is the sum over increasing `r`-tuples of positions `p` of the products
`∏ p_i ^ a_i * gB b_i (n - p_i) (L_{p_i})`, and `cob a b = pot a b ∘ T - pot a b` is homomesic.
-/

open Finset

namespace LehmerHomomesy

/-- Falling factorial `x (x-1) ⋯ (x-s+1)`. -/
def fall (s : ℕ) (x : ℤ) : ℤ := ∏ i ∈ range s, (x - i)

/-- A polynomial of degree `b` in `x` that vanishes at `0` (for `b ≥ 2`) and at `m`. -/
def gB (b : ℕ) (m x : ℤ) : ℤ := fall (b - 1) x * (m - x)

theorem fall_succ (s : ℕ) (x : ℤ) : fall (s + 1) x = fall s x * (x - s) := prod_range_succ _ _

theorem fall_succ' (s : ℕ) (x : ℤ) : fall (s + 1) (x + 1) = (x + 1) * fall s x := by
  unfold fall
  rw [prod_range_succ', mul_comm]
  congr 1
  · push_cast; ring
  · exact prod_congr rfl fun i _ => by push_cast; ring

/-- `(x+1)_s = (x)_s + s (x)_{s-1}`. -/
theorem fall_add_one (s : ℕ) (x : ℤ) : fall (s + 1) (x + 1) = fall (s + 1) x + (s + 1) * fall s x := by
  rw [fall_succ', fall_succ]; ring

theorem fall_nat (s x : ℕ) : fall s x = (x.descFactorial s : ℤ) := by
  induction s with
  | zero => simp [fall]
  | succ s ih =>
    rw [fall_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt s x with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt h]; simp

theorem gB_zero {b : ℕ} (hb : 2 ≤ b) (m : ℤ) : gB b m 0 = 0 := by
  unfold gB fall
  rw [prod_eq_zero (i := 0) (mem_range.mpr (by omega)) (by simp), zero_mul]

theorem gB_self (b : ℕ) (m : ℤ) : gB b m m = 0 := by simp [gB]

/-- The difference of `gB` is a combination of falling factorials of degree at most `b - 1`. -/
theorem gB_add_one (b : ℕ) (m x : ℤ) :
    gB (b + 2) m (x + 1) - gB (b + 2) m x = fall b x * ((b + 1) * (m - 1 - x) - (x - b)) := by
  unfold gB
  rw [show b + 2 - 1 = b + 1 from rfl, fall_succ', fall_succ]
  ring

theorem gB_mod {b : ℕ} (hb : 2 ≤ b) {m x : ℕ} (hx : x < m) :
    gB b m (((x + 1) % m : ℕ) : ℤ) = gB b m (x + 1) := by
  rcases Nat.lt_or_ge (x + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]; push_cast; rfl
  · obtain rfl : m = x + 1 := by omega
    rw [Nat.mod_self, Nat.cast_zero, gB_zero hb]
    push_cast
    rw [gB_self]

/-- The potential as a function of the digits. -/
def potC {n r : ℕ} (a b : Fin r → ℕ) (x : Fin n → ℤ) : ℤ :=
  ∑ p ∈ (univ : Finset (Fin r → Fin n)).filter (fun p => StrictMono p),
    ∏ i, ((p i).1 : ℤ) ^ a i * gB (b i) ((n - (p i).1 : ℕ) : ℤ) (x (p i))

/-- The digits of `σ` as integers. -/
def dig {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n) : ℤ := (lehmerCodeOf σ p).1

/-- The potential `G`. -/
def pot {n r : ℕ} (a b : Fin r → ℕ) (σ : Equiv.Perm (Fin n)) : ℤ := potC a b (dig σ)

/-- The coboundary `G ∘ T - G`. -/
noncomputable def cob {n r : ℕ} (a b : Fin r → ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  pot a b (lehmerRot σ) - pot a b σ

/-- The rotated potential is the polynomial at the shifted digits, without any wrap-around. -/
theorem pot_lehmerRot {n r : ℕ} (a : Fin r → ℕ) {b : Fin r → ℕ} (hb : ∀ i, 2 ≤ b i)
    (σ : Equiv.Perm (Fin n)) : pot a b (lehmerRot σ) = potC a b (fun p => dig σ p + 1) := by
  refine sum_congr rfl fun p _ => prod_congr rfl fun i _ => ?_
  congr 1
  have h := lehmerRot_pow_apply 1 σ (p i)
  rw [pow_one] at h
  unfold dig
  rw [h]
  exact gB_mod (hb i) (lehmerCodeOf σ (p i)).2

theorem cob_eq {n r : ℕ} (a : Fin r → ℕ) {b : Fin r → ℕ} (hb : ∀ i, 2 ≤ b i)
    (σ : Equiv.Perm (Fin n)) :
    cob a b σ = potC a b (fun p => dig σ p + 1) - potC a b (dig σ) := by
  rw [cob, pot_lehmerRot a hb]; rfl

theorem sum_orbit_coboundary {n : ℕ} (G : Equiv.Perm (Fin n) → ℤ) (σ : Equiv.Perm (Fin n)) :
    ∑ x ∈ orbitFinset σ, (G (lehmerRot x) - G x) = 0 := by
  have h : ∀ k, G (lehmerRot ((lehmerRot ^ k) σ)) = G ((lehmerRot ^ (k + 1)) σ) := fun k => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [sum_orbitFinset_eq_sum_range, sum_congr rfl fun k _ => by rw [h k],
    sum_range_sub (fun k => G ((lehmerRot ^ k) σ)), lehmerRot_pow_orbitPeriod, pow_zero, sub_self]

theorem cob_homomesic {n r : ℕ} (a b : Fin r → ℕ) :
    IsHomomesicZ (cob a b : Equiv.Perm (Fin n) → ℤ) := fun σ τ => by
  unfold cob
  rw [sum_orbit_coboundary, sum_orbit_coboundary, zero_mul, zero_mul]

end LehmerHomomesy
