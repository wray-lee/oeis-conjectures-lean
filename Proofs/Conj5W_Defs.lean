import Mathlib.Data.Nat.GCD.Basic

namespace Leaper

def g5 : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 325
  | (n + 3) => 26 * g5 (n + 2) + 225 * g5 (n + 1) - 350 * g5 n

def w5State : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,1)
  | h+1 =>
    let (x,y,z) := w5State h
    (20*x+5*y+10*z, 10*x+y+10*z, 20*x+10*y+5*z)

theorem w5_step (h : ℕ) : (w5State h).2.2 = g5 h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    match h with
    | 0 | 1 | 2 => rfl
    | n+3 =>
      rw [g5, ← ih (n+2) (by omega), ← ih (n+1) (by omega), ← ih n (by omega)]
      simp only [w5State]
      generalize w5State n = v
      obtain ⟨x,y,z⟩ := v
      dsimp
      omega

theorem w5_param_eq {a b : ℕ} (hcop : Nat.Coprime a b)
    (h5 : b / (b - a) = 5) (hd : 2 < b - a) :
    let d := b - a
    let r := a % d
    a = 4*d+r ∧ b = 5*d+r ∧ 2 * (b / d) * b - d = 10*b-d ∧
      0 < r ∧ r < d ∧ Nat.Coprime r d := by
  intro d r
  have e : b = d + a := by dsimp [d]; omega
  have m : b % d = r := by rw [e, Nat.add_mod_left]
  have h := Nat.div_add_mod b d
  change b / d = 5 at h5
  change 2 < d at hd
  rw [h5, m] at h
  have c : Nat.Coprime a d := by rwa [e, Nat.coprime_add_self_right] at hcop
  have c' : Nat.Coprime (r+d+d+d+d) d := by rwa [show r+d+d+d+d = a by omega]
  rw [Nat.coprime_add_self_left, Nat.coprime_add_self_left, Nat.coprime_add_self_left,
    Nat.coprime_add_self_left] at c'
  have p : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, Nat.coprime_zero_left] at c'
    omega
  exact ⟨by omega, by omega, by rw [h5], p, Nat.mod_lt _ (by omega), c'⟩

theorem w5_large_r {d r : ℕ} (h : d < 2*r) :
    g5 ((d-r)/r+1) ^ ((d-r)%r) * g5 ((d-r)/r) ^ (r-(d-r)%r) = 5^(d-r) := by
  have lt : d-r < r := by omega
  simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, g5]

#print axioms w5_step
#print axioms w5_param_eq
#print axioms w5_large_r
end Leaper
