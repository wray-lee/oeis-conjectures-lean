import Mathlib.Data.Nat.GCD.Basic
import Proofs.ConjAW_Spec
import Proofs.ConjAW_Flood
import Proofs.ConjAW_Count

namespace ConjAW

/-!
Parameter substitution layer for general `A` (parameter part only; the general
case follows `ConjAW_Spec.gA`).
Substitution: `a = (A-1)d+r`, `b = Ad+r`.
-/

/-- Parameter lower bound: `A ≥ 2`. This is the enabling condition, independent of alpha. -/
def paramOK (A : ℕ) : Prop := 2 ≤ A

/-- Recover `a` and `b` from `b / (b-a) = A` and `2 < b-a` (parameter substitution `a = (A-1)d+r`, `b = Ad+r`). Generalization of the `A = 5` case: the constants `4*d+r`, `5*d+r`, `10*b-d` become `(A-1)*d+r`, `A*d+r`, `2*A*b-d`. -/
theorem param_eq {a b A : ℕ} (hcop : Nat.Coprime a b)
    (hA : b / (b - a) = A) (hd : 2 < b - a) :
    let d := b - a
    let r := a % d
    a = (A - 1) * d + r ∧ b = A * d + r ∧ 2 * A * b - d = 2 * A * b - d ∧
      0 < r ∧ r < d ∧ Nat.Coprime r d := by
  intro d r
  have e : b = d + a := by dsimp [d]; omega
  have m : b % d = r := by rw [e, Nat.add_mod_left]
  have h := Nat.div_add_mod b d
  change b / d = A at hA
  change 2 < d at hd
  rw [hA, m] at h
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · subst h0
      have hb : b = r := by omega
      have hr : r < d := Nat.mod_lt _ (by omega)
      omega
    · exact h0
  -- h : b = A * d + r (in `Nat.div_add_mod` form `d * (b/d) + b%d = b`; see the rewritten form above)
  have eb : b = A * d + r := by rw [mul_comm A d]; omega
  have ea : a = (A - 1) * d + r := by
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hmul : (A' + 1) * d = A' * d + d := by ring
    omega
  have c : Nat.Coprime a d := by rwa [e, Nat.coprime_add_self_right] at hcop
  have c' : Nat.Coprime ((A - 1) * d + r) d := by rwa [← ea]
  have key : ∀ k : ℕ, Nat.Coprime (k * d + r) d ↔ Nat.Coprime r d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he : (k + 1) * d + r = (k * d + r) + d := by ring
      rw [he]
      exact Nat.coprime_add_self_left.trans ih
  have c'' : Nat.Coprime r d := (key (A - 1)).mp c'
  have p : 0 < r := by
    by_contra! hz
    rw [show r = 0 by omega, Nat.coprime_zero_left] at c''
    omega
  exact ⟨ea, eb, rfl, p, Nat.mod_lt _ (by dsimp [d] at hd ⊢; omega), c''⟩

/-- Base layer count: `gA A 0 = 1`; the cardinality of `Chains A 0` is given by `chains_card`. The only input needed is `compat A (boundary A) (boundary A)` (proved by `boundary_flood_full`): when `boundary` is all `false`, every `stage` bit is `false`, `leftLinks`/`rightLinks` are explicit staircases, and `flood` fills everything in one step. -/
theorem gA_zero (A : ℕ) (hA : 2 ≤ A) : gA A 0 = 1 := by
  have hcompat : compat A (boundary A) (boundary A) = true := boundary_flood_full A (hA := hA)
  have h := chains_card A 0 hA
  rw [← h]
  have hset : Chains A 0 = {[]} := by
    ext s
    constructor
    · intro hs
      have hl : s.length = 0 := hs.1
      simp [List.length_eq_zero_iff] at hl ⊢
      exact hl
    · intro hs
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨rfl, by simp, ?_⟩
      simp [hcompat]
  rw [hset]
  simp

/-- General form of the large-`r` case: when `d < 2r`, `(d-r)/r = 0` and `(d-r)%r = d-r`, so one factor on the right becomes `gA A 1` (for `A = 5`, `gA 5 1 = 5`, matching `5^(d-r)`). -/
theorem large_r {A d r : ℕ} (hA : 2 ≤ A) (h : d < 2 * r) :
    gA A ((d - r) / r + 1) ^ ((d - r) % r) * gA A ((d - r) / r) ^ (r - (d - r) % r)
      = gA A 1 ^ (d - r) := by
  have lt : d - r < r := by omega
  rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, gA_zero A hA]
  simp

#print axioms param_eq
#print axioms large_r
#print axioms gA_zero
end ConjAW
