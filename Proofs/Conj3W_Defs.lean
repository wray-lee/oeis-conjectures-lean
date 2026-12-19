import Mathlib.Data.Nat.GCD.Basic

namespace Leaper

/-- Chain weights for α = 3: 1, 3, 18, 90, 468, 2412, … -/
def g3 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | (n + 2) => 4 * g3 (n + 1) + 6 * g3 n

/-- 从 12 出发，走 h 个 S 后落在 01 的权重。 -/
def w3E : ℕ → ℕ
  | 0 => 0
  | h + 1 => 3 * g3 h + w3E h

theorem w3_step (h : ℕ) : g3 (h+1) = 3 * g3 h + 3 * w3E h ∧
    w3E (h+1) = 3 * g3 h + w3E h := by
  refine ⟨?_, rfl⟩
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [g3, w3E]
    omega

theorem w3_param_eq {a b : ℕ} (hcop : Nat.Coprime a b)
    (h3 : b / (b - a) = 3) (hd : 2 < b - a) :
    let d := b - a
    let r := a % d
    a = 2*d+r ∧ b = 3*d+r ∧ 2 * (b / d) * b - d = 6*b-d ∧
      0 < r ∧ r < d ∧ Nat.Coprime r d := by
  intro d r
  have e : b = d + a := by dsimp [d]; omega
  have m : b % d = r := by rw [e, Nat.add_mod_left]
  have h := Nat.div_add_mod b d
  change b / d = 3 at h3
  change 2 < d at hd
  rw [h3, m] at h
  have c : Nat.Coprime a d := by rwa [e, Nat.coprime_add_self_right] at hcop
  have c' : Nat.Coprime ((r+d)+d) d := by rwa [show r+d+d = a by omega]
  rw [Nat.coprime_add_self_left, Nat.coprime_add_self_left] at c'
  have p : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, Nat.coprime_zero_left] at c'
    omega
  exact ⟨by omega, by omega, by rw [h3], p, Nat.mod_lt _ (by omega), c'⟩

theorem w3_large_r {d r : ℕ} (h : d < 2*r) :
    g3 ((d-r)/r+1) ^ ((d-r)%r) * g3 ((d-r)/r) ^ (r-(d-r)%r) = 3^(d-r) := by
  have lt : d-r < r := by omega
  simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, g3]

#print axioms w3_step
#print axioms w3_param_eq
#print axioms w3_large_r
end Leaper
