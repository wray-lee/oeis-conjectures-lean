import Proofs.LehmerChar_RootBound
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Large lengths: for `k ≥ 40`, a single vincular pattern whose mask is not `1…101` is never
homomesic under Lehmer code rotation.

Homomesy gives the root bound `n - k ≤ 4 * (k + 2) ^ 3` and the integrality condition
`k! ∣ orbitPeriod n * (number of placements)`, whose `2`-adic part is `2 ^ v₂(k!) ≤ n²`. The two
contradict each other for `k ≥ 40`; the inequality is checked on `40 ≤ k ≤ 63` by the kernel and
propagated over dyadic blocks.
-/

namespace LehmerHomomesy

/-! ### The numerical bound -/

/-- `v₂(k!) = k - s₂(k)` where `s₂` is the binary digit sum. -/
lemma factorization_two_factorial (k : ℕ) :
    (k.factorial).factorization 2 = k - (Nat.digits 2 k).sum := by
  have h := Nat.sub_one_mul_factorization_factorial (p := 2) (n := k) Nat.prime_two
  simp only [Nat.reduceSub] at h
  have h1 : (2 - 1) * (k.factorial).factorization 2 = (k.factorial).factorization 2 := by
    simp
  rw [h1] at h
  exact h

/-- The binary digit sum is at most `log₂ k + 1`. -/
lemma digits_two_sum_le (k : ℕ) (hk : 1 ≤ k) :
    (Nat.digits 2 k).sum ≤ Nat.log 2 k + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hlen : (Nat.digits 2 k).length = Nat.log 2 k + 1 :=
    Nat.length_digits 2 k (by norm_num) hk0
  have hsum : (Nat.digits 2 k).sum ≤ (Nat.digits 2 k).length * 1 := by
    have h := List.sum_le_length_nsmul (Nat.digits 2 k) 1 (fun d hd => by
      have hlt := Nat.digits_lt_base (b := 2) (m := k) (d := d) (by norm_num) hd
      omega)
    simpa using h
  rw [hlen] at hsum
  simpa using hsum

/-- `v₂(k!) ≥ k - log₂ k - 1`. -/
lemma factorization_two_factorial_ge (k : ℕ) (hk : 1 ≤ k) :
    k - (Nat.log 2 k + 1) ≤ (k.factorial).factorization 2 := by
  rw [factorization_two_factorial]
  have h := digits_two_sum_le k hk
  omega

/-- On the first dyadic block `40 ≤ k ≤ 63` the numerical bound holds;
checked on literals via the Legendre sum. -/
lemma two_pow_factorization_gt_block1 {k : ℕ} (h1 : 40 ≤ k) (h2 : k ≤ 63) :
    (k + 4 * (k + 2) ^ 3) ^ 2 < 2 ^ ((k.factorial).factorization 2) := by
  have hge := factorization_two_factorial_ge k (by omega)
  have hlog : Nat.log 2 k ≤ 5 := by
    by_contra hgt
    push_neg at hgt
    have h1' : 2 ^ 6 ≤ k := by
      calc (2 : ℕ) ^ 6 ≤ 2 ^ (Nat.log 2 k) :=
            Nat.pow_le_pow_right (by norm_num) hgt
        _ ≤ k := Nat.pow_log_le_self 2 (by omega)
    norm_num at h1'
    omega
  interval_cases k
  all_goals
    rw [factorization_two_factorial]
    decide +kernel

/-- `2^t ≥ 6t + 20` for `t ≥ 6`, by induction. -/
lemma two_pow_ge_six_mul_add {t : ℕ} (ht : 6 ≤ t) : 6 * t + 20 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    omega

/-- Dyadic endpoint bound: `(2^(t+1) - 1 + 4 * (2^(t+1) + 1)^3)^2 < 2^(2^t - 1)`
for `t ≥ 6`. -/
lemma endpoint_bound {t : ℕ} (ht : 6 ≤ t) :
    ((2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3) ^ 2 < 2 ^ (2 ^ t - 1) := by
  have hpow : (0 : ℕ) < 2 ^ t := (by positivity : (0:ℕ) < 2 ^ t)
  have hstep : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  have h1 : (2 ^ (t + 1) - 1) + 2 = 2 ^ (t + 1) + 1 := by
    have hpos : (0 : ℕ) < 2 ^ (t + 1) := (by positivity : (0:ℕ) < 2 ^ (t + 1))
    omega
  have h2 : 2 ^ (t + 1) + 1 ≤ 2 ^ (t + 2) := by
    have h3 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring
    have hpos : (0 : ℕ) < 2 ^ (t + 1) := (by positivity : (0:ℕ) < 2 ^ (t + 1))
    omega
  have h3 : (2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3 ≤ 2 ^ (3 * t + 9) := by
    obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ t := ⟨_, rfl⟩
    have hp1 : 2 ^ (t + 1) = 2 * p := by rw [hp]; rw [pow_succ]; ring
    have hp2 : 2 ^ (t + 2) = 4 * p := by rw [hp]; rw [pow_succ, pow_succ]; ring
    have hp3 : 2 ^ (3 * t) = p ^ 3 := by rw [hp]; rw [← pow_mul]; ring_nf
    have hp6 : 2 ^ (3 * t + 6) = 64 * p ^ 3 := by
      rw [pow_add, hp3]; norm_num
      ring
    have hp9 : 2 ^ (3 * t + 9) = 512 * p ^ 3 := by
      rw [pow_add, hp3]; norm_num
      ring
    have hppos : 0 < p := by rw [hp]; positivity
    have hple : 6 * t + 20 ≤ p := by
      have h := two_pow_ge_six_mul_add ht
      omega
    have h2p : 2 * p + 1 ≤ 4 * p := by omega
    have hcube : (2 * p + 1) ^ 3 ≤ (4 * p) ^ 3 := Nat.pow_le_pow_left h2p 3
    have hcube2 : (4 * p) ^ 3 = 64 * p ^ 3 := by ring
    rw [h1, hp1, hp9]
    have hle1 : 2 * p - 1 + 4 * (2 * p + 1) ^ 3 ≤ 2 * p + 4 * (64 * p ^ 3) := by
      have hcc : (2 * p + 1) ^ 3 ≤ 64 * p ^ 3 := by
        rw [← hcube2]
        exact hcube
      have hsub : 2 * p - 1 ≤ 2 * p := Nat.sub_le _ _
      omega
    have hle2 : 2 * p + 4 * (64 * p ^ 3) ≤ 512 * p ^ 3 := by
      have h256 : 4 * (64 * p ^ 3) = 256 * p ^ 3 := by ring
      rw [h256]
      have h2ple : 2 * p ≤ p ^ 3 := by
        calc 2 * p ≤ 2 * (p * p) := by
              apply Nat.mul_le_mul_left
              calc p = p * 1 := by ring
                _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
          _ ≤ p ^ 3 := by
              have e : p ^ 3 = p * p * p := by ring
              rw [e]
              have hpp : (1 : ℕ) ≤ p := by omega
              calc 2 * (p * p) = (p * p) * 2 := by ring
                _ ≤ (p * p) * p := Nat.mul_le_mul_left _ (by omega)
      omega
    exact le_trans hle1 hle2
  have hsq : (((2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3)) ^ 2 ≤
      (2 ^ (3 * t + 9)) ^ 2 :=
    Nat.pow_le_pow_left h3 2
  have hexp : (2 ^ (3 * t + 9)) ^ 2 = 2 ^ (6 * t + 18) := by
    rw [← pow_mul]
    congr 1
    ring
  have hlt : 6 * t + 18 < 2 ^ t - 1 := by
    have h := two_pow_ge_six_mul_add ht
    have hpos : (0 : ℕ) < 2 ^ t := by positivity
    omega
  have hlt2 : 2 ^ (6 * t + 18) < 2 ^ (2 ^ t - 1) :=
    Nat.pow_lt_pow_right (by norm_num) hlt
  calc (((2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3)) ^ 2
      ≤ (2 ^ (3 * t + 9)) ^ 2 := hsq
    _ = 2 ^ (6 * t + 18) := hexp
    _ < 2 ^ (2 ^ t - 1) := hlt2

/-- Dyadic block bound: for `t ≥ 6` and `2^t ≤ k ≤ 2^(t+1) - 1`,
`2 ^ v₂(k!) > (k + 4 * (k + 2) ^ 3)²`. -/
lemma two_pow_factorization_gt_block {t k : ℕ} (ht : 6 ≤ t)
    (h1 : 2 ^ t ≤ k) (h2 : k ≤ 2 ^ (t + 1) - 1) :
    (k + 4 * (k + 2) ^ 3) ^ 2 < 2 ^ ((k.factorial).factorization 2) := by
  classical
  have hkpos : k ≠ 0 := by
    have hpos : 0 < 2 ^ t := (by positivity : (0:ℕ) < 2 ^ t)
    omega
  have hB : Nat.log 2 (2 ^ t) < Nat.log 2 k + 1 := by
    have h1' : Nat.log 2 (2 ^ t) ≤ Nat.log 2 k := Nat.log_mono_right h1
    omega
  have hmono : ((2 ^ t).factorial).factorization 2 ≤ (k.factorial).factorization 2 := by
    rw [Nat.factorization_factorial Nat.prime_two (n := 2 ^ t) (b := Nat.log 2 k + 1) hB,
      Nat.factorization_factorial Nat.prime_two (n := k) (b := Nat.log 2 k + 1)
        (Nat.lt_succ_self _)]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.div_le_div_right h1
  have hv0 : ((2 ^ t).factorial).factorization 2 = 2 ^ t - 1 := by
    have h := factorization_two_factorial (2 ^ t)
    rw [h]
    have hdig : (Nat.digits 2 (2 ^ t)).sum = 1 := by
      have hrep : Nat.digits 2 (2 ^ t) = List.replicate t 0 ++ [1] := by
        have h1 : Nat.digits 2 (2 ^ t) =
            List.replicate t 0 ++ Nat.digits 2 1 := by
          have h := Nat.digits_base_pow_mul (b := 2) (k := t) (m := 1) (by norm_num) (by norm_num)
          simpa using h
        have h2 : Nat.digits 2 1 = [1] := by decide
        rw [h2] at h1
        exact h1
      rw [hrep]
      simp
    rw [hdig]
  have hRHS : k + 4 * (k + 2) ^ 3 ≤
      (2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3 := by
    have hke : k ≤ 2 ^ (t + 1) - 1 := h2
    have hkle : k + 2 ≤ (2 ^ (t + 1) - 1) + 2 := by omega
    have hpow : (k + 2) ^ 3 ≤ ((2 ^ (t + 1) - 1) + 2) ^ 3 :=
      Nat.pow_le_pow_left hkle 3
    omega
  have hsq : (k + 4 * (k + 2) ^ 3) ^ 2 ≤
      (((2 ^ (t + 1) - 1) + 4 * ((2 ^ (t + 1) - 1) + 2) ^ 3)) ^ 2 :=
    Nat.pow_le_pow_left hRHS 2
  have hend := endpoint_bound ht
  have hge : 2 ^ (2 ^ t - 1) ≤ 2 ^ ((k.factorial).factorization 2) := by
    apply Nat.pow_le_pow_right (by norm_num)
    rw [← hv0]
    exact hmono
  omega

/-- The numerical bound for all `k ≥ 40`. -/
lemma two_pow_factorization_gt {k : ℕ} (hk : 40 ≤ k) :
    (k + 4 * (k + 2) ^ 3) ^ 2 < 2 ^ ((k.factorial).factorization 2) := by
  by_cases h63 : k ≤ 63
  · exact two_pow_factorization_gt_block1 hk h63
  · push_neg at h63
    obtain ⟨t, htlog⟩ : ∃ t, Nat.log 2 k = t := ⟨Nat.log 2 k, rfl⟩
    have ht6 : 6 ≤ Nat.log 2 k := by
      by_contra hlt
      push_neg at hlt
      have h1 : k < 2 ^ 6 := by
        have h2 : Nat.log 2 k < 6 := by omega
        have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
        have h4 : Nat.log 2 k + 1 ≤ 6 := by omega
        calc k < 2 ^ (Nat.log 2 k + 1) := h3
          _ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h4
      norm_num at h1
      omega
    have h1 : 2 ^ (Nat.log 2 k) ≤ k :=
      Nat.pow_log_le_self 2 (by omega)
    have h2 : k ≤ 2 ^ (Nat.log 2 k + 1) - 1 := by
      have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
      omega
    exact two_pow_factorization_gt_block ht6 h1 h2

/-! ### Main theorems -/

/-- For `k ≥ 40`, a single vincular pattern whose mask is not `1…101`
is never homomesic: homomesy gives both `n - k ≤ 4 * (k + 2) ^ 3` and
`2 ^ v₂(k!) ≤ n²`, contradicting the numerical bound. -/
theorem vincular_single_not_homomesic_of_large {k n : ℕ} (hk : 40 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧
      adj ⟨k - 3, by omega⟩ = false ∧ adj ⟨k - 2, by omega⟩ = true)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ)) := by
  classical
  intro hhom
  have hk4 : 4 ≤ k := by omega
  have hroot := root_bound_of_homomesic hk4 hn pat adj hadj hhom
  have hle := factorization_factorial_le_of_homomesic hk4 hn pat adj hhom
  have hBlog : blocksBefore (maskOf adj) k ≤ k := by
    have h := blocksBefore_le (m := maskOf adj) (j := k) (by omega)
    exact h
  have hmB : n - k + blocksBefore (maskOf adj) k ≤ n := by
    have h1 : blocksBefore (maskOf adj) k ≤ k := hBlog
    omega
  have hlogB : Nat.log 2 (n - k + blocksBefore (maskOf adj) k) ≤ Nat.log 2 n :=
    Nat.log_mono_right hmB
  have hv : (k.factorial).factorization 2 ≤ 2 * Nat.log 2 n := by omega
  have hpowle : 2 ^ ((k.factorial).factorization 2) ≤ n ^ 2 := by
    have h1 : 2 ^ ((k.factorial).factorization 2) ≤ 2 ^ (2 * Nat.log 2 n) :=
      Nat.pow_le_pow_right (by norm_num) hv
    have h2 : (2 : ℕ) ^ (2 * Nat.log 2 n) = (2 ^ (Nat.log 2 n)) ^ 2 := by
      rw [← pow_mul]
      ring_nf
    have h3 : 2 ^ (Nat.log 2 n) ≤ n :=
      Nat.pow_log_le_self 2 (by omega)
    have h4 : (2 ^ (Nat.log 2 n)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h3 2
    omega
  have hnle : n ≤ k + 4 * (k + 2) ^ 3 := by omega
  have hnum := two_pow_factorization_gt hk
  have hsq : n ^ 2 ≤ (k + 4 * (k + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left hnle 2
  omega

/-- Classical patterns, large length: apply the vincular theorem with the
all-false mask; the excluded mask `1…101` does not occur. -/
theorem classical_single_not_homomesic_of_large {k n : ℕ} (hk : 40 ≤ k) (hn : k ≤ n)
    (pat : Equiv.Perm (Fin k)) :
    ¬ IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occClassical pat σ : ℤ)) := by
  have h := vincular_single_not_homomesic_of_large hk hn pat (fun _ => false) (by
    intro hcon
    obtain ⟨-, -, h2⟩ := hcon
    simp at h2)
  exact h

end LehmerHomomesy
