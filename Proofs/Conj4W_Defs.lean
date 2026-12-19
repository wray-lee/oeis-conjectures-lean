import Mathlib.Data.Nat.GCD.Basic

namespace Leaper



def g4 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 28
  | (n + 3) => 7 * g4 (n + 2) + 23 * g4 (n + 1) - 20 * g4 n

def w4State : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,1)
  | h+1 =>
    let (x,y,z) := w4State h
    (6*x+2*y+6*z, x+3*z, 3*x+3*y+z)

theorem w4_step (h : ℕ) : (w4State h).2.2 = g4 h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    match h with
    | 0 | 1 | 2 => rfl
    | n+3 =>
      rw [g4, ← ih (n+2) (by omega), ← ih (n+1) (by omega), ← ih n (by omega)]
      simp only [w4State]
      generalize w4State n = v
      obtain ⟨x,y,z⟩ := v
      dsimp
      omega

theorem w4_param_eq {a b : ℕ} (hcop : Nat.Coprime a b)
    (h4 : b / (b - a) = 4) (hd : 2 < b - a) :
    let d := b - a
    let r := a % d
    a = 3*d+r ∧ b = 4*d+r ∧ 2 * (b / d) * b - d = 8*b-d ∧
      0 < r ∧ r < d ∧ Nat.Coprime r d := by
  intro d r
  have e : b = d + a := by dsimp [d]; omega
  have m : b % d = r := by rw [e, Nat.add_mod_left]
  have h := Nat.div_add_mod b d
  change b / d = 4 at h4
  change 2 < d at hd
  rw [h4, m] at h
  have c : Nat.Coprime a d := by rwa [e, Nat.coprime_add_self_right] at hcop
  have c' : Nat.Coprime (r+d+d+d) d := by rwa [show r+d+d+d = a by omega]
  rw [Nat.coprime_add_self_left, Nat.coprime_add_self_left, Nat.coprime_add_self_left] at c'
  have p : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, Nat.coprime_zero_left] at c'
    omega
  exact ⟨by omega, by omega, by rw [h4], p, Nat.mod_lt _ (by omega), c'⟩

theorem w4_large_r {d r : ℕ} (h : d < 2*r) :
    g4 ((d-r)/r+1) ^ ((d-r)%r) * g4 ((d-r)/r) ^ (r-(d-r)%r) = 1 := by
  have lt : d-r < r := by omega
  simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, g4]

#print axioms w4_step
#print axioms w4_param_eq
#print axioms w4_large_r
end Leaper
