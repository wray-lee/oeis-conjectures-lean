import Mathlib.Data.Nat.GCD.Basic

namespace ConjAW

/-!
Definitions for the general alpha layer (target domain `A ≥ 2`): column heights
`Lvec A k`, carries `tK` giving `t_k`, parity quantities `vK` giving `v_k`,
`nK` giving `n_k`, block bounds `loK`/`hiK`, total degrees `Qk`, the step
specification `spec A k = (L_k, L_{k+1}, t_k)`, the six regimes `regime`, and
the specification table `specTable`.
-/

/-- Column height `L_k` (columns `0..2A-1`; for `k > 2A-1` the value is given by the `k > A` branch, as a definitional extension). -/
def Lvec (A k : ℕ) : ℕ :=
  if k < A then (if k % 2 = A % 2 then A + 1 else A)
  else if k = A then A
  else (if k % 2 ≠ A % 2 then A + 1 else A)

theorem Lvec_lt {A k : ℕ} (hk : k < A) :
    Lvec A k = if k % 2 = A % 2 then A + 1 else A := by
  unfold Lvec
  rw [if_pos hk]

theorem Lvec_self (A : ℕ) : Lvec A A = A := by
  unfold Lvec
  rw [if_neg (by omega), if_pos rfl]

theorem Lvec_gt {A k : ℕ} (hk : A < k) :
    Lvec A k = if k % 2 ≠ A % 2 then A + 1 else A := by
  unfold Lvec
  rw [if_neg (by omega), if_neg (by omega)]

theorem Lvec_ge (A k : ℕ) : A ≤ Lvec A k := by
  unfold Lvec
  split_ifs <;> omega

/-- Column heights are always `A` or `A+1` (for all `k`). -/
theorem Lvec_eq (A k : ℕ) : Lvec A k = A ∨ Lvec A k = A + 1 := by
  unfold Lvec
  split_ifs <;> simp

theorem Lvec_le {A k : ℕ} (_hk : k ≤ 2 * A - 1) :
    Lvec A k = A ∨ Lvec A k = A + 1 :=
  Lvec_eq A k

theorem Lvec_symm_aux {A : ℕ} (hA : 1 ≤ A) (k : ℕ) (hk : k ≤ 2 * A - 1) :
    Lvec A (2 * A - 1 - k) = Lvec A k := by
  by_cases h1 : k < A
  · by_cases h2 : k = A - 1
    · subst k
      have e : 2 * A - 1 - (A - 1) = A := by omega
      rw [e, Lvec_self, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
    · have hgt : A < 2 * A - 1 - k := by omega
      rw [Lvec_gt hgt, Lvec_lt h1]
      split_ifs <;> omega
  · by_cases h3 : k = A
    · subst k
      have e : 2 * A - 1 - A = A - 1 := by omega
      rw [e, Lvec_self, Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
    · have hgt : A < k := by omega
      have hlt : 2 * A - 1 - k < A := by omega
      rw [Lvec_gt hgt, Lvec_lt hlt]
      split_ifs <;> omega

/-- `L_{N-k} = L_k` for `N = 2A-1`. -/
theorem Lvec_symm (A k : ℕ) (hk : k ≤ 2 * A - 1) :
    Lvec A (2 * A - 1 - k) = Lvec A k := by
  rcases A with _ | A'
  · have h0 : k = 0 := by omega
    subst h0
    rfl
  · exact Lvec_symm_aux (by omega) k hk

/-- Carry `t_k = [L_{k+1} = L_k + 1]`. -/
def tK (A k : ℕ) : ℕ :=
  if Lvec A (k + 1) = Lvec A k + 1 then 1 else 0

/-- `v_k = 2` if `k+A` is odd, and `0` otherwise. -/
def vK (A k : ℕ) : ℕ :=
  if (k + A) % 2 = 1 then 2 else 0

theorem vK_cases (A k : ℕ) : vK A k = 0 ∨ vK A k = 2 := by
  unfold vK
  split_ifs <;> simp

theorem vK_symm {A : ℕ} (hA : 1 ≤ A) {k : ℕ} (hk : k ≤ 2 * A - 1) :
    vK A (2 * A - 1 - k) = 2 - vK A k := by
  unfold vK
  by_cases h : (k + A) % 2 = 1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-- `n_k = min(k+1, A, 2A-k)`. -/
def nK (A k : ℕ) : ℕ :=
  min (k + 1) (min A (2 * A - k))

theorem nK_le_A (A k : ℕ) : nK A k ≤ A := by
  unfold nK
  exact le_trans (min_le_right _ _) (min_le_left _ _)

theorem nK_symm {A k : ℕ} (hk : k ≤ 2 * A - 1) :
    nK A (2 * A - 1 - k) = nK A k := by
  unfold nK
  omega

theorem nK_lt {A k : ℕ} (_hA : 1 ≤ A) (hk : k < A) : nK A k = k + 1 := by
  unfold nK
  omega

theorem nK_gt {A k : ℕ} (hk : A < k) : nK A k = 2 * A - k := by
  unfold nK
  omega

theorem nK_self {A : ℕ} (hA : 1 ≤ A) : nK A A = A := by
  unfold nK
  omega

/-- `lo*_k = (L_k - n_k)/2` (the difference is always even, see `two_loK_add_nK`). -/
def loK (A k : ℕ) : ℕ :=
  (Lvec A k - nK A k) / 2

def hiK (A k : ℕ) : ℕ :=
  loK A k + nK A k

theorem two_loK_add_nK {A k : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1) :
    2 * loK A k + nK A k = Lvec A k := by
  have hev : (Lvec A k - nK A k) % 2 = 0 := by
    by_cases h1 : k < A
    · rw [Lvec_lt h1, nK_lt hA h1]
      split_ifs <;> omega
    · by_cases h2 : k = A
      · subst h2
        rw [Lvec_self, nK_self hA]
        simp
      -- case k = A
      · have hgt : A < k := by omega
        rw [Lvec_gt hgt, nK_gt hgt]
        split_ifs <;> omega
  have hLn : nK A k ≤ Lvec A k := le_trans (nK_le_A A k) (Lvec_ge A k)
  unfold loK
  omega

/-- `Q_k = (L_k - n_k) + (n_k - 1) * v_k + 1` (closed form). -/
def Qk (A k : ℕ) : ℕ :=
  Lvec A k - nK A k + (nK A k - 1) * vK A k + 1

theorem Qk_eq (A k : ℕ) :
    Qk A k = Lvec A k - nK A k + (nK A k - 1) * vK A k + 1 :=
  rfl

/-- `Q_k + Q_{N-k} = 2 L_k`. -/
theorem Qk_add_symm {A k : ℕ} (hA : 1 ≤ A) (hk : k ≤ 2 * A - 1) :
    Qk A k + Qk A (2 * A - 1 - k) = 2 * Lvec A k := by
  have hL : Lvec A (2 * A - 1 - k) = Lvec A k := Lvec_symm A k hk
  have hn : nK A (2 * A - 1 - k) = nK A k := nK_symm hk
  have hv : vK A (2 * A - 1 - k) = 2 - vK A k := vK_symm hA hk
  have hLn : nK A k ≤ Lvec A k := le_trans (nK_le_A A k) (Lvec_ge A k)
  have hsub : Lvec A k - nK A k + nK A k = Lvec A k := Nat.sub_add_cancel hLn
  have h1 : Qk A k = (Lvec A k - nK A k) + (nK A k - 1) * vK A k + 1 := rfl
  have hge : 1 ≤ nK A k := by
    unfold nK
    omega
  have h2 : Qk A (2 * A - 1 - k)
      = (Lvec A k - nK A k) + (nK A k - 1) * (2 - vK A k) + 1 := by
    unfold Qk
    rw [hL, hn, hv]
  rw [h1, h2]
  rcases vK_cases A k with h | h <;> rw [h] <;> omega

/-- Step specification `spec(k) = (w, v, t) = (L_k, L_{k+1}, t_k)`. -/
def spec (A k : ℕ) : ℕ × ℕ × ℕ :=
  (Lvec A k, Lvec A (k + 1), tK A k)

/-- The six regimes (table; the parity branches are by `(k+A)%2`). -/
inductive Regime | R1a | R1b | R2 | R3 | R4a | R4b
  deriving DecidableEq, Repr

def regime (A k : ℕ) : Regime :=
  if k < A - 1 then (if (k + A) % 2 = 1 then .R1b else .R1a)
  else if k = A - 1 then .R2
  else if k = A then .R3
  else if (k + A) % 2 = 1 then .R4a else .R4b

/-- The specification triple `(w, v, t)` of each regime (table). -/
def specTable (A : ℕ) : Regime → ℕ × ℕ × ℕ
  | .R1a => (A + 1, A, 0)
  | .R1b => (A, A + 1, 1)
  | .R2 => (A, A, 0)
  | .R3 => (A, A + 1, 1)
  | .R4a => (A + 1, A, 0)
  | .R4b => (A, A + 1, 1)

theorem spec_regimes_aux {A : ℕ} (hA : 1 ≤ A) {k : ℕ} (hk : k < 2 * A - 1) :
    spec A k = specTable A (regime A k) := by
  by_cases h1 : k < A - 1
  · have hkA : k < A := by omega
    have hk1A : k + 1 < A := by omega
    by_cases hp : (k + A) % 2 = 1
    · have hr : regime A k = .R1b := by
        unfold regime
        rw [if_pos h1, if_pos hp]
      have e1 : Lvec A k = A := by
        rw [Lvec_lt hkA, if_neg (by omega)]
      have e2 : Lvec A (k + 1) = A + 1 := by
        rw [Lvec_lt hk1A, if_pos (by omega)]
      rw [hr]
      unfold spec tK
      rw [e1, e2, if_pos rfl]
      rfl
    · have hr : regime A k = .R1a := by
        unfold regime
        rw [if_pos h1, if_neg hp]
      have e1 : Lvec A k = A + 1 := by
        rw [Lvec_lt hkA, if_pos (by omega)]
      have e2 : Lvec A (k + 1) = A := by
        rw [Lvec_lt hk1A, if_neg (by omega)]
      rw [hr]
      unfold spec tK
      rw [e1, e2, if_neg (by omega)]
      rfl
  · by_cases h2 : k = A - 1
    · subst k
      have hr : regime A (A - 1) = .R2 := by
        unfold regime
        rw [if_neg h1, if_pos rfl]
      have e1 : Lvec A (A - 1) = A := by
        rw [Lvec_lt (by omega : A - 1 < A), if_neg (by omega)]
      have e2 : Lvec A (A - 1 + 1) = A := by
        rw [show A - 1 + 1 = A by omega, Lvec_self]
      rw [hr]
      unfold spec tK
      rw [e1, e2, if_neg (by omega)]
      rfl
    · by_cases h3 : k = A
      · subst k
        have hr : regime A A = .R3 := by
          unfold regime
          rw [if_neg h1, if_neg h2, if_pos rfl]
        have e2 : Lvec A (A + 1) = A + 1 := by
          rw [Lvec_gt (by omega : A < A + 1), if_pos (by omega)]
        rw [hr]
        unfold spec tK
        rw [Lvec_self, e2, if_pos rfl]
        rfl
      · have hgt : A < k := by omega
        by_cases hp : (k + A) % 2 = 1
        · have hr : regime A k = .R4a := by
            unfold regime
            rw [if_neg h1, if_neg h2, if_neg h3, if_pos hp]
          have e1 : Lvec A k = A + 1 := by
            rw [Lvec_gt hgt, if_pos (by omega)]
          have e2 : Lvec A (k + 1) = A := by
            rw [Lvec_gt (by omega : A < k + 1), if_neg (by omega)]
          rw [hr]
          unfold spec tK
          rw [e1, e2, if_neg (by omega)]
          rfl
        · have hr : regime A k = .R4b := by
            unfold regime
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg hp]
          have e1 : Lvec A k = A := by
            rw [Lvec_gt hgt, if_neg (by omega)]
          have e2 : Lvec A (k + 1) = A + 1 := by
            rw [Lvec_gt (by omega : A < k + 1), if_pos (by omega)]
          rw [hr]
          unfold spec tK
          rw [e1, e2, if_pos rfl]
          rfl

/-- For every step `k < 2A-1`, the specification is the specification triple of its regime (by unfolding definitions, not by `decide`): the regime of `k` lies in `{R1a, R1b, R2, R3, R4a, R4b}` and `spec` agrees entrywise with the table. -/
theorem spec_regimes (A k : ℕ) (hk : k < 2 * A - 1) :
    spec A k = specTable A (regime A k) := by
  rcases A with _ | A'
  · exact (Nat.not_lt_zero k hk).elim
  · exact spec_regimes_aux (by omega) hk

#print axioms Lvec_symm
#print axioms Lvec_le
#print axioms spec_regimes
#print axioms Qk_add_symm
#print axioms Qk_eq
#print axioms two_loK_add_nK

end ConjAW
