import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

/-!
# Keith short-profile partitions: 3-adic cyclotomic divisibility

A generalization of Theorem 1 of W. J. Keith, *A note on partitions with short profile
steps*, INTEGERS 20 (2020) #A78, from `m = 3` to every `m ≥ 1`. Formalized here (section
numbers refer to the unpublished working proof `proof5.md`): Theorem A(1), the closed
formula (4), Theorem B, and the proved parts of the additional statements of §4.3.

`Pm m N` is the generating function of partitions into parts at most `N` in which
every part occurs fewer than `m` times and consecutive distinct parts (including
the smallest part and `0`) differ by less than `3`.  It is defined by the
recurrence (1) of the source with the general initial values of §1.

`Phi j` is `Φ_{3^j} = 1 + q^{3^{j-1}} + q^{2·3^{j-1}}` (for `j ≥ 1`), `A m N` is
the geometric sum `Σ_{a<m} q^{aN}` and `B m N = A m N - 1`.
-/

open Polynomial
open scoped BigOperators

namespace Keith3Adic

/-- `Φ_{3^j} = 1 + q^{3^{j-1}} + q^{2·3^{j-1}}` (the intended use is `j ≥ 1`). -/
noncomputable def Phi (j : ℕ) : ℤ[X] := 1 + X ^ (3 ^ (j - 1)) + X ^ (2 * 3 ^ (j - 1))

/-- `A m N = Σ_{a=0}^{m-1} q^{aN}`. -/
noncomputable def A (m N : ℕ) : ℤ[X] := ∑ a ∈ Finset.range m, X ^ (a * N)

/-- `B m N = A m N - 1`. -/
noncomputable def B (m N : ℕ) : ℤ[X] := A m N - 1

/-- `Pm m N = P_N^{(m)}`, defined by the recurrence (1) with the initial values of §1. -/
noncomputable def Pm (m : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => A m 1
  | 2 => A m 1 * A m 2
  | n + 3 => A m (n + 3) * Pm m (n + 2) - B m (n + 3) * Pm m n

lemma Pm_zero (m : ℕ) : Pm m 0 = 1 := by rw [Pm]
lemma Pm_one (m : ℕ) : Pm m 1 = A m 1 := by rw [Pm]
lemma Pm_two (m : ℕ) : Pm m 2 = A m 1 * A m 2 := by rw [Pm]
lemma Pm_rec (m n : ℕ) :
    Pm m (n + 3) = A m (n + 3) * Pm m (n + 2) - B m (n + 3) * Pm m n := by rw [Pm]

lemma A_zero_left (N : ℕ) : A 0 N = 0 := by simp [A]

lemma A_succ (m N : ℕ) : A (m + 1) N = A m N + X ^ (m * N) := by
  simp [A, Finset.sum_range_succ]

/-- `3^j = 3 * 3^{j-1}` for `j ≥ 1`. -/
lemma three_pow_eq_mul {j : ℕ} (hj : 1 ≤ j) : 3 ^ j = 3 * 3 ^ (j - 1) := by
  rw [← Nat.sub_add_cancel hj, pow_succ']
  rfl

/-! ### The abstract geometric-sum lemmas -/

/-- Block decomposition `Σ_{a<3q} x^{aN} = (1 + x^N + x^{2N}) Σ_{b<q} x^{3bN}`. -/
lemma block_sum {S : Type*} [CommRing S] (x : S) (N : ℕ) (q : ℕ) :
    ∑ a ∈ Finset.range (3 * q), x ^ (a * N)
      = (1 + x ^ N + x ^ (2 * N)) * ∑ b ∈ Finset.range q, x ^ (3 * b * N) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h3 : 3 * (q + 1) = (3 * q + 2) + 1 := by ring
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have e1 : (3 * q + 1) * N = 3 * q * N + N := by ring
    have e2 : (3 * q + 2) * N = 3 * q * N + 2 * N := by ring
    rw [e1, e2, pow_add, pow_add]
    ring

/-- If `u^3 = 1`, `1 + u + u^2 = 0` and `3 ∤ M` then `1 + u^M + u^{2M} = 0`. -/
lemma one_add_pow_add_pow {S : Type*} [CommRing S] {u : S}
    (hu : 1 + u + u ^ 2 = 0) (hu3 : u ^ 3 = 1) {M : ℕ} (hM : ¬ 3 ∣ M) :
    1 + u ^ M + u ^ (2 * M) = 0 := by
  have h1 : u ^ M = u ^ (M % 3) := by
    conv_lhs => rw [← Nat.div_add_mod M 3]
    rw [pow_add, pow_mul, hu3, one_pow, one_mul]
  have h2 : u ^ (2 * M) = u ^ ((2 * M) % 3) := by
    conv_lhs => rw [← Nat.div_add_mod (2 * M) 3]
    rw [pow_add, pow_mul, hu3, one_pow, one_mul]
  rw [h1, h2]
  have h0 : M % 3 ≠ 0 := by
    intro h0; exact hM (Nat.dvd_of_mod_eq_zero h0)
  have hmod := Nat.mod_lt M (by norm_num : 0 < 3)
  have hcases : M % 3 = 1 ∨ M % 3 = 2 := by omega
  rcases hcases with hm | hm
  · have e : (2 * M) % 3 = 2 := by simp [Nat.mul_mod, hm]
    rw [hm, e]
    simpa using hu
  · have e : (2 * M) % 3 = 1 := by simp [Nat.mul_mod, hm]
    rw [hm, e]
    simpa [add_comm, add_left_comm, add_assoc] using hu

/-- Lemma 1, first part: in a ring with `1 + x^{3^{j-1}} + x^{2·3^{j-1}} = 0` and
`x^{3^j} = 1`, the sum `Σ_{a<m} x^{aN}` vanishes whenever `3^j ∣ m` and `3^j ∤ N`. -/
lemma geom_zero_aux {S : Type*} [CommRing S] :
    ∀ (j : ℕ) (x : S), 1 ≤ j →
      (1 + x ^ (3 ^ (j - 1)) + x ^ (2 * 3 ^ (j - 1)) = 0) →
      x ^ (3 ^ j) = 1 →
      ∀ (m N : ℕ), 3 ^ j ∣ m → ¬ 3 ^ j ∣ N → ∑ a ∈ Finset.range m, x ^ (a * N) = 0 := by
  intro j
  induction j with
  | zero => intro x hj; omega
  | succ j ih =>
    intro x hj hPhi hpow m N hm hN
    rcases j with _ | j
    · -- index 1: 3 ∣ m, 3 ∤ N
      obtain ⟨q, hq⟩ := hm
      have hmq : m = 3 * q := by simpa using hq
      rw [hmq, block_sum x N q]
      have hu : 1 + x + x ^ 2 = 0 := by simpa using hPhi
      have hu3 : x ^ 3 = 1 := by simpa using hpow
      have hfac : 1 + x ^ N + x ^ (2 * N) = 0 := one_add_pow_add_pow hu hu3 hN
      rw [hfac, zero_mul]
    · -- index j + 2 (displayed as `j + 1 + 1`)
      obtain ⟨t, ht⟩ := hm
      have hmq : m = 3 * (3 ^ (j + 1) * t) := by
        rw [ht, show 3 ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) by rw [pow_succ]; ring]
        ring
      rw [hmq, block_sum x N (3 ^ (j + 1) * t)]
      have hPhi' : 1 + (x ^ 3) ^ (3 ^ j) + (x ^ 3) ^ (2 * 3 ^ j) = 0 := by
        have h1 : (x ^ 3) ^ (3 ^ j) = x ^ (3 ^ (j + 1)) := by
          rw [← pow_mul]
          rw [show 3 * 3 ^ j = 3 ^ (j + 1) by rw [pow_succ]; ring]
        have h2 : (x ^ 3) ^ (2 * 3 ^ j) = x ^ (2 * 3 ^ (j + 1)) := by
          rw [← pow_mul]
          rw [show 3 * (2 * 3 ^ j) = 2 * 3 ^ (j + 1) by rw [pow_succ]; ring]
        rw [h1, h2]
        have h := hPhi
        rw [show j + 1 + 1 - 1 = j + 1 by omega] at h
        exact h
      have hpow' : (x ^ 3) ^ (3 ^ (j + 1)) = 1 := by
        rw [← pow_mul]
        rw [show 3 * 3 ^ (j + 1) = 3 ^ (j + 1 + 1) by rw [pow_succ]; ring]
        exact hpow
      by_cases hdiv : 3 ^ (j + 1) ∣ N
      · -- the cube-root factor vanishes
        obtain ⟨s, rfl⟩ := hdiv
        have hs : ¬ 3 ∣ s := by
          intro h3
          apply hN
          obtain ⟨r, rfl⟩ := h3
          refine ⟨r, ?_⟩
          rw [show 3 ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) by rw [pow_succ]; ring]
          ring
        have hz : 1 + x ^ (3 ^ (j + 1)) + (x ^ (3 ^ (j + 1))) ^ 2 = 0 := by
          have h := hPhi
          rw [show j + 1 + 1 - 1 = j + 1 by omega] at h
          rw [← pow_mul]
          rw [show 3 ^ (j + 1) * 2 = 2 * 3 ^ (j + 1) by ring]
          exact h
        have hz3 : (x ^ (3 ^ (j + 1))) ^ 3 = 1 := by
          rw [← pow_mul]
          rw [show 3 ^ (j + 1) * 3 = 3 ^ (j + 1 + 1) by rw [pow_succ]; ring]
          exact hpow
        have hfac : 1 + x ^ (3 ^ (j + 1) * s) + x ^ (2 * (3 ^ (j + 1) * s)) = 0 := by
          have h := one_add_pow_add_pow hz hz3 hs
          have e1 : (x ^ (3 ^ (j + 1))) ^ s = x ^ (3 ^ (j + 1) * s) := by rw [← pow_mul]
          have e2 : (x ^ (3 ^ (j + 1))) ^ (2 * s) = x ^ (2 * (3 ^ (j + 1) * s)) := by
            rw [← pow_mul]
            congr 1
            ring
          rw [e1, e2] at h
          exact h
        rw [hfac, zero_mul]
      · -- reduce to the induction hypothesis with `x^3`
        have hsum : ∑ b ∈ Finset.range (3 ^ (j + 1) * t), x ^ (3 * b * N) = 0 := by
          have hconv : ∑ b ∈ Finset.range (3 ^ (j + 1) * t), x ^ (3 * b * N)
              = ∑ b ∈ Finset.range (3 ^ (j + 1) * t), (x ^ 3) ^ (b * N) := by
            apply Finset.sum_congr rfl
            intro b _
            symm
            conv_lhs => rw [← pow_mul]
            congr 1
            ring
          rw [hconv]
          exact ih (x ^ 3) (by omega : 1 ≤ j + 1) hPhi' hpow' (3 ^ (j + 1) * t) N
            (dvd_mul_right _ _) hdiv
        rw [hsum, mul_zero]

/-- Lemma 1, second part: if `x^{3^j} = 1` and `3^j ∣ N` then `Σ_{a<m} x^{aN} = m`. -/
lemma geom_eq_nat {S : Type*} [CommRing S] (x : S) (j : ℕ) (hpow : x ^ (3 ^ j) = 1)
    (m N : ℕ) (hN : 3 ^ j ∣ N) : ∑ a ∈ Finset.range m, x ^ (a * N) = (m : S) := by
  obtain ⟨t, rfl⟩ := hN
  have hterm : ∀ a ∈ Finset.range m, x ^ (a * (3 ^ j * t)) = 1 := by
    intro a _
    rw [show a * (3 ^ j * t) = 3 ^ j * (a * t) by ring, pow_mul, hpow, one_pow]
  rw [Finset.sum_congr rfl hterm]
  simp

/-! ### The quotient rings `R j = ℤ[q]/(Φ_{3^j})` -/

noncomputable abbrev R (j : ℕ) : Type := ℤ[X] ⧸ Ideal.span ({Phi j} : Set ℤ[X])

noncomputable abbrev π (j : ℕ) : ℤ[X] →+* R j := Ideal.Quotient.mk _

noncomputable abbrev x (j : ℕ) : R j := π j X

lemma hPhi (j : ℕ) : π j (Phi j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma dvd_iff (j : ℕ) (p : ℤ[X]) : Phi j ∣ p ↔ π j p = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma hPhi_x (j : ℕ) :
    1 + x j ^ (3 ^ (j - 1)) + x j ^ (2 * 3 ^ (j - 1)) = 0 := by
  have h := hPhi j
  simpa [Phi, map_add, map_one, map_pow] using h

/-- In `R j` one has `x^{3^j} = 1`. -/
lemma x_pow_3j (j : ℕ) (hj : 1 ≤ j) : x j ^ (3 ^ j) = 1 := by
  have hmul : Phi j * (X ^ (3 ^ (j - 1)) - 1) = X ^ (3 ^ j) - 1 := by
    have e2 : 2 * 3 ^ (j - 1) = 3 ^ (j - 1) + 3 ^ (j - 1) := by ring
    have e3 : 3 ^ j = 3 ^ (j - 1) + 3 ^ (j - 1) + 3 ^ (j - 1) := by
      rw [three_pow_eq_mul hj]; ring
    rw [Phi, e2, e3, pow_add, pow_add, pow_add]
    ring
  have h : π j (X ^ (3 ^ j) - 1) = 0 := by
    rw [← hmul, map_mul, hPhi, zero_mul]
  have h2 : x j ^ (3 ^ j) - 1 = 0 := by
    simpa [map_sub, map_one, map_pow] using h
  exact sub_eq_zero.mp h2

/-- `A m N ≡ 0 (mod Φ_j)` when `3^j ∣ m` and `3^j ∤ N`. -/
lemma A_eq_zero (j m N : ℕ) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) (hN : ¬ 3 ^ j ∣ N) :
    π j (A m N) = 0 := by
  have h := geom_zero_aux j (x j) hj (hPhi_x j) (x_pow_3j j hj) m N hm hN
  simpa [A, map_sum, map_pow] using h

/-- `A m N ≡ m (mod Φ_j)` when `3^j ∣ N`. -/
lemma A_eq_m (j m N : ℕ) (hj : 1 ≤ j) (hN : 3 ^ j ∣ N) :
    π j (A m N) = (m : R j) := by
  have h := geom_eq_nat (x j) j (x_pow_3j j hj) m N hN
  simpa [A, map_sum, map_pow] using h

lemma B_eq_zero (j m N : ℕ) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) (hN : ¬ 3 ^ j ∣ N) :
    π j (B m N) = -1 := by
  have h := A_eq_zero j m N hj hm hN
  simp only [B, map_sub, map_one]
  rw [h]
  ring

lemma B_eq_m (j m N : ℕ) (hj : 1 ≤ j) (hN : 3 ^ j ∣ N) :
    π j (B m N) = (m : R j) - 1 := by
  have h := A_eq_m j m N hj hN
  simp only [B, map_sub, map_one]
  rw [h]

lemma pi_C (j : ℕ) (c : ℤ) : π j (C c) = (c : R j) := by
  have h : (C c : ℤ[X]) = (c : ℤ[X]) := by
    simpa using (Polynomial.C_eq_intCast (R := ℤ) c)
  rw [h, map_intCast]

lemma pi_C_pow (j : ℕ) (c : ℤ) (e : ℕ) : π j (C (c ^ e)) = (c : R j) ^ e := by
  rw [pi_C]
  exact Int.cast_pow c e

/-- `3^j ∣ N → 3 ∣ N` for `j ≥ 1`. -/
lemma three_dvd_of_three_pow_dvd (j : ℕ) (hj : 1 ≤ j) {N : ℕ} (h : 3 ^ j ∣ N) :
    3 ∣ N := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨3 ^ (j - 1) * c, ?_⟩
  rw [three_pow_eq_mul hj]
  ring

lemma not_three_pow_dvd_of_lt {j N : ℕ} (hj : 1 ≤ j) (hN0 : 0 < N) (hN : N < 3) :
    ¬ 3 ^ j ∣ N := by
  intro hd
  have h3 : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have := Nat.le_of_dvd hN0 hd
  omega

lemma pow_three_dvd_mul {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    3 ^ j ∣ 3 * n ↔ 3 ^ (j - 1) ∣ n := by
  have h : 3 ^ j = 3 * 3 ^ (j - 1) := three_pow_eq_mul hj
  rw [h, Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)]

lemma natDegree_Phi (j : ℕ) (hj : 1 ≤ j) : (Phi j).natDegree = 2 * 3 ^ (j - 1) := by
  have he : 0 < 3 ^ (j - 1) := Nat.pow_pos (by norm_num)
  have hdeg1 : (1 + X ^ (3 ^ (j - 1)) : ℤ[X]).natDegree ≤ 3 ^ (j - 1) := by
    calc (1 + X ^ (3 ^ (j - 1)) : ℤ[X]).natDegree
        ≤ max (1 : ℤ[X]).natDegree (X ^ (3 ^ (j - 1))).natDegree :=
          natDegree_add_le (p := (1 : ℤ[X])) (q := X ^ (3 ^ (j - 1)))
      _ = max 0 (3 ^ (j - 1)) := by rw [natDegree_one, natDegree_X_pow]
      _ = 3 ^ (j - 1) := max_eq_right (Nat.zero_le _)
  have hlt : (1 + X ^ (3 ^ (j - 1)) : ℤ[X]).natDegree
      < (X ^ (2 * 3 ^ (j - 1)) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have hsplit : Phi j = X ^ (2 * 3 ^ (j - 1)) + (1 + X ^ (3 ^ (j - 1))) := by
    unfold Phi
    ring
  rw [hsplit, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-! ### The forward half of Theorem A(1) -/

/-- `Pm m N ≡ 0 (mod Φ_j)` when `3 ∤ N` and `3^j ∣ m`. -/
lemma Pm_eq_zero_of_not_three_dvd (j m : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    ∀ N : ℕ, ¬ 3 ∣ N → π j (Pm m N) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases N with _ | _ | _ | n
    · exact absurd (dvd_zero 3) hN
    · rw [Pm_one]
      exact A_eq_zero j m 1 hj hm (not_three_pow_dvd_of_lt hj (by norm_num) (by norm_num))
    · rw [Pm_two, map_mul,
        A_eq_zero j m 1 hj hm (not_three_pow_dvd_of_lt hj (by norm_num) (by norm_num)),
        A_eq_zero j m 2 hj hm (not_three_pow_dvd_of_lt hj (by norm_num) (by norm_num)), mul_zero]
    · have hn : ¬ 3 ∣ n := by
        intro h3
        apply hN
        obtain ⟨c, rfl⟩ := h3
        exact ⟨c + 1, by ring⟩
      rw [Pm_rec, map_sub, map_mul, map_mul,
        A_eq_zero j m (n + 3) hj hm (fun hd => hN (three_dvd_of_three_pow_dvd j hj hd)),
        B_eq_zero j m (n + 3) hj hm (fun hd => hN (three_dvd_of_three_pow_dvd j hj hd)),
        ih n (by omega) hn]
      ring

/-! ### The closed formula (4) -/

/-- Closed formula (4): `Pm m (3k) ≡ (1-m)^{⌊k/3^{j-1}⌋} (mod Φ_j)`. -/
lemma Pm_three_mul (j m k : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    π j (Pm m (3 * k)) = (1 - (m : R j)) ^ (k / 3 ^ (j - 1)) := by
  induction k with
  | zero =>
    rw [show 3 * 0 = 0 from rfl, Pm_zero, map_one, Nat.zero_div, pow_zero]
  | succ k ih =>
    have h2 : π j (Pm m (3 * k + 2)) = 0 :=
      Pm_eq_zero_of_not_three_dvd j m hm0 hj hm (3 * k + 2) (by omega)
    have hstep : 3 * (k + 1) = 3 * k + 3 := by ring
    by_cases h : 3 ^ (j - 1) ∣ k + 1
    · have hN : 3 ^ j ∣ 3 * k + 3 := by
        rw [show 3 * k + 3 = 3 * (k + 1) by ring]
        exact (pow_three_dvd_mul hj (k + 1)).mpr h
      have hA : π j (A m (3 * k + 3)) = (m : R j) := A_eq_m j m (3 * k + 3) hj hN
      have hB : π j (B m (3 * k + 3)) = (m : R j) - 1 := B_eq_m j m (3 * k + 3) hj hN
      have hdiv : (k + 1) / 3 ^ (j - 1) = k / 3 ^ (j - 1) + 1 := Nat.succ_div_of_dvd h
      rw [hstep, Pm_rec, map_sub, map_mul, map_mul, h2, ih, hA, hB, hdiv, pow_succ']
      ring
    · have hN : ¬ 3 ^ j ∣ 3 * k + 3 := by
        rw [show 3 * k + 3 = 3 * (k + 1) by ring]
        exact fun hd => h ((pow_three_dvd_mul hj (k + 1)).mp hd)
      have hA : π j (A m (3 * k + 3)) = 0 :=
        A_eq_zero j m (3 * k + 3) hj hm hN
      have hB : π j (B m (3 * k + 3)) = -1 := B_eq_zero j m (3 * k + 3) hj hm hN
      have hdiv : (k + 1) / 3 ^ (j - 1) = k / 3 ^ (j - 1) := Nat.succ_div_of_not_dvd h
      rw [hstep, Pm_rec, map_sub, map_mul, map_mul, h2, ih, hA, hB, hdiv]
      ring

lemma not_dvd_of_three_dvd (j m N : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m)
    (hN : 3 ∣ N) : ¬ Phi j ∣ Pm m N := by
  obtain ⟨k, rfl⟩ := hN
  intro hd
  have h0 : π j (Pm m (3 * k)) = 0 := (dvd_iff j _).mp hd
  rw [Pm_three_mul j m k hm0 hj hm] at h0
  have hdvd : Phi j ∣ C ((1 - (m : ℤ)) ^ (k / 3 ^ (j - 1))) := by
    rw [dvd_iff, pi_C_pow]
    push_cast
    exact h0
  have hc : ((1 - (m : ℤ)) ^ (k / 3 ^ (j - 1))) ≠ 0 := by
    have hm3 : (3 : ℤ) ≤ (m : ℤ) := by
      have h3m : 3 ∣ m := three_dvd_of_three_pow_dvd j hj hm
      obtain ⟨c, rfl⟩ := h3m
      have hc1 : 1 ≤ c := by omega
      push_cast
      nlinarith
    have h1 : (1 - (m : ℤ)) ≠ 0 := by omega
    exact pow_ne_zero _ h1
  have hdeg := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hc)
  rw [natDegree_C, natDegree_Phi j hj] at hdeg
  have he : 0 < 3 ^ (j - 1) := Nat.pow_pos (by norm_num)
  omega

/-- Theorem A(1): for `1 ≤ j` and `3^j ∣ m`, `Φ_{3^j} ∣ P_N^{(m)}` iff `3 ∤ N`. -/
theorem A1 (m j N : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    (Phi j ∣ Pm m N) ↔ ¬ 3 ∣ N := by
  constructor
  · intro hd
    by_contra h3
    exact not_dvd_of_three_dvd j m N hm0 hj hm h3 hd
  · intro hN
    rw [dvd_iff]
    exact Pm_eq_zero_of_not_three_dvd j m hm0 hj hm N hN

/-- The closed formula (4) as a divisibility statement. -/
theorem formula4 (m j k : ℕ) (hm0 : 1 ≤ m) (hj : 1 ≤ j) (hm : 3 ^ j ∣ m) :
    Phi j ∣ Pm m (3 * k) - C ((1 - (m : ℤ)) ^ (k / 3 ^ (j - 1))) := by
  rw [dvd_iff, map_sub, Pm_three_mul j m k hm0 hj hm, pi_C_pow]
  push_cast
  ring

/-! ### Theorem B: the forward direction -/

lemma hPhi2 : 1 + x 2 ^ 3 + x 2 ^ 6 = 0 := by
  have h := hPhi_x 2
  simpa using h

lemma x2_pow_nine : x 2 ^ 9 = 1 := by
  have h := x_pow_3j 2 (by norm_num)
  simpa using h

/-- In `R 2`, for `m ≡ 1 (mod 9)` and `9 ∤ N` one has `A m N = 1`. -/
lemma A_eq_one_of_mod_nine (m N : ℕ) (hm : m % 9 = 1) (hN : ¬ 9 ∣ N) :
    π 2 (A m N) = 1 := by
  have hm9 : m = 9 * (m / 9) + 1 := by
    have := Nat.div_add_mod m 9
    omega
  have hsplit : A m N = A (9 * (m / 9)) N + X ^ (9 * (m / 9) * N) := by
    conv_lhs => rw [A, hm9]
    rw [Finset.sum_range_succ, A]
  rw [hsplit, map_add,
    A_eq_zero 2 (9 * (m / 9)) N (by norm_num) ⟨m / 9, rfl⟩ (by simpa using hN), zero_add]
  rw [map_pow]
  rw [show 9 * (m / 9) * N = 9 * ((m / 9) * N) by ring, pow_mul, x2_pow_nine, one_pow]

/-- Theorem B, forward: if `m ≡ 1 (mod 9)` then `Pm m N ≡ 1 (mod Φ₉)` for every `N`. -/
lemma B_one (m : ℕ) (hm0 : 1 ≤ m) (hm : m % 9 = 1) :
    ∀ N : ℕ, π 2 (Pm m N) = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | n
    · rw [Pm_zero, map_one]
    · rw [Pm_one]
      exact A_eq_one_of_mod_nine m 1 hm (by norm_num)
    · rw [Pm_two, map_mul, A_eq_one_of_mod_nine m 1 hm (by norm_num),
        A_eq_one_of_mod_nine m 2 hm (by norm_num), one_mul]
    · by_cases h9 : 9 ∣ n + 3
      · have hA : π 2 (A m (n + 3)) = (m : R 2) := A_eq_m 2 m (n + 3) (by norm_num) h9
        have hB : π 2 (B m (n + 3)) = (m : R 2) - 1 := B_eq_m 2 m (n + 3) (by norm_num) h9
        rw [Pm_rec, map_sub, map_mul, map_mul, hA, hB, ih (n + 2) (by omega), ih n (by omega)]
        ring
      · have hA : π 2 (A m (n + 3)) = 1 := A_eq_one_of_mod_nine m (n + 3) hm h9
        have hB : π 2 (B m (n + 3)) = 0 := by
          simp only [B, map_sub, map_one]
          rw [hA]
          ring
        rw [Pm_rec, map_sub, map_mul, map_mul, hA, hB, ih (n + 2) (by omega), ih n (by omega)]
        ring

/-! ### Theorem B: `R 2` is torsion-free, and evaluation at `2` -/

lemma Phi_two_monic : (Phi 2).Monic := by
  have h : Phi 2 = X ^ 6 + (X ^ 3 + 1) := by unfold Phi; ring
  rw [h]
  exact monic_X_pow_add (by compute_degree!)

lemma Phi_two_ne_zero : (Phi 2) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [Phi] at this

lemma C_mul_modByMonic (a : ℤ) (p : ℤ[X]) :
    (C a * p) %ₘ (Phi 2) = C a * (p %ₘ (Phi 2)) := by
  have h : (C a * p) %ₘ (Phi 2) = (C a * (p %ₘ (Phi 2))) %ₘ (Phi 2) := by
    apply modByMonic_eq_of_dvd_sub Phi_two_monic
    obtain ⟨s, hs⟩ := dvd_modByMonic_sub p (Phi 2)
    have hp : p %ₘ (Phi 2) = Phi 2 * s + p := by
      rw [← sub_eq_iff_eq_add]
      exact hs
    refine ⟨-(C a * s), ?_⟩
    rw [hp]
    ring
  rw [h, modByMonic_eq_self_iff Phi_two_monic]
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr Phi_two_ne_zero)
  · rw [degree_C_mul ha]
    exact degree_modByMonic_lt p Phi_two_monic

/-- Torsion-freeness of `R 2` over `ℤ` (for the scalar `C a`). -/
lemma dvd_of_C_mul_dvd {a : ℤ} (ha : a ≠ 0) {p : ℤ[X]} (h : Phi 2 ∣ C a * p) :
    Phi 2 ∣ p := by
  have h1 : (C a * p) %ₘ (Phi 2) = 0 := (modByMonic_eq_zero_iff_dvd Phi_two_monic).mpr h
  rw [C_mul_modByMonic] at h1
  have hp : p %ₘ (Phi 2) = 0 := (mul_eq_zero.mp h1).resolve_left (C_ne_zero.mpr ha)
  exact (modByMonic_eq_zero_iff_dvd Phi_two_monic).mp hp

lemma eval_A (m N : ℕ) :
    (A m N).eval 2 = ∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * N) := by
  rw [A, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_pow, Polynomial.eval_X]

lemma eval_B (m N : ℕ) :
    (B m N).eval 2 = (∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * N)) - 1 := by
  rw [B, Polynomial.eval_sub, eval_A, Polynomial.eval_one]

/-- `pe m N` is the value of `(Pm m N).eval 2`, computed directly. -/
noncomputable def pe (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => ∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * 1)
  | 2 => (∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * 1))
      * ∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * 2)
  | n + 3 => (∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * (n + 3))) * pe m (n + 2)
      - ((∑ a ∈ Finset.range m, (2 : ℤ) ^ (a * (n + 3))) - 1) * pe m n

lemma eval_Pm_eq (m : ℕ) : ∀ N : ℕ, (Pm m N).eval 2 = pe m N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | n
    · rw [Pm_zero, Polynomial.eval_one]; rfl
    · rw [Pm_one, eval_A]; rfl
    · rw [Pm_two, Polynomial.eval_mul, eval_A, eval_A]; rfl
    · rw [Pm_rec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, eval_A, eval_B,
        ih (n + 2) (by omega), ih n (by omega)]
      rfl

/-- `Φ₉(2) = 73`, so a multiple of `Φ₉` evaluates at `2` to a multiple of `73`. -/
lemma not_dvd_of_eval_two (p : ℤ[X]) (hp : p.eval 2 % 73 ≠ 0) : ¬ Phi 2 ∣ p := by
  intro hd
  obtain ⟨s, rfl⟩ := hd
  have h73 : (Phi 2).eval 2 = 73 := by unfold Phi; norm_num
  rw [Polynomial.eval_mul, h73] at hp
  exact hp (Int.emod_eq_zero_of_dvd ⟨s.eval 2, rfl⟩)

/-! ### Theorem B: `A m N` depends only on `m % 9` for `9 ∤ N`, and `Pm m N` for `N ≤ 8` -/

lemma A_mod_nine (m N : ℕ) (hN : ¬ 9 ∣ N) :
    π 2 (A m N) = π 2 (A (m % 9) N) := by
  have hm : m = 9 * (m / 9) + m % 9 := (Nat.div_add_mod m 9).symm
  have hsplit : A m N
      = A (9 * (m / 9)) N + ∑ a ∈ Finset.range (m % 9), X ^ ((9 * (m / 9) + a) * N) := by
    conv_lhs => rw [A, hm]
    rw [Finset.sum_range_add, A]
  rw [hsplit, map_add,
    A_eq_zero 2 (9 * (m / 9)) N (by norm_num) ⟨m / 9, rfl⟩ (by simpa using hN), zero_add]
  rw [show π 2 (A (m % 9) N) = ∑ a ∈ Finset.range (m % 9), π 2 (X ^ (a * N)) by
    rw [A, map_sum], map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_pow, map_pow]
  rw [show (9 * (m / 9) + a) * N = 9 * ((m / 9) * N) + a * N by ring, pow_add]
  rw [show (x 2) ^ (9 * ((m / 9) * N)) = 1 by rw [pow_mul, x2_pow_nine, one_pow]]
  rw [one_mul]

lemma Pm_dep (m : ℕ) : ∀ N : ℕ, N ≤ 8 → π 2 (Pm m N) = π 2 (Pm (m % 9) N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    rcases N with _ | _ | _ | n
    · rw [Pm_zero, Pm_zero]
    · rw [Pm_one, Pm_one]
      exact A_mod_nine m 1 (by norm_num)
    · rw [Pm_two, Pm_two, map_mul, map_mul, A_mod_nine m 1 (by norm_num),
        A_mod_nine m 2 (by norm_num)]
    · have h9 : ¬ 9 ∣ n + 3 := by omega
      have hA : π 2 (A m (n + 3)) = π 2 (A (m % 9) (n + 3)) := A_mod_nine m (n + 3) h9
      have hB : π 2 (B m (n + 3)) = π 2 (B (m % 9) (n + 3)) := by
        simp only [B, map_sub, map_one, hA]
      have hL : π 2 (Pm m (n + 3))
          = π 2 (A m (n + 3)) * π 2 (Pm m (n + 2)) - π 2 (B m (n + 3)) * π 2 (Pm m n) := by
        rw [Pm_rec, map_sub, map_mul, map_mul]
      have hR : π 2 (Pm (m % 9) (n + 3))
          = π 2 (A (m % 9) (n + 3)) * π 2 (Pm (m % 9) (n + 2))
              - π 2 (B (m % 9) (n + 3)) * π 2 (Pm (m % 9) n) := by
        rw [Pm_rec, map_sub, map_mul, map_mul]
      rw [hL, hR, hA, hB, ih (n + 2) (by omega) (by omega), ih n (by omega) (by omega)]

/-! ### Theorem B: the reverse direction -/

/-- `Pm m 9 - Pm m 6 = A m 9 * (Pm m 8 - Pm m 6)`. -/
lemma Pm_nine_sub_six (m : ℕ) :
    Pm m 9 - Pm m 6 = A m 9 * (Pm m 8 - Pm m 6) := by
  rw [show (9 : ℕ) = 6 + 3 from rfl, Pm_rec]
  simp only [B]
  ring

/-- `A m 9 ≡ m (mod Φ₉)`. -/
lemma A_nine_sub (m : ℕ) : Phi 2 ∣ A m 9 - C (m : ℤ) := by
  rw [dvd_iff, map_sub, A_eq_m 2 m 9 (by norm_num) (by norm_num : 3 ^ 2 ∣ 9), pi_C]
  push_cast
  ring

/-- If `Φ₉ ∣ Pm m 9 - Pm m 6` then `Φ₉ ∣ m * (Pm m 8 - Pm m 6)`. -/
lemma C_mul_nine_sub_six {m : ℕ} (h : Phi 2 ∣ Pm m 9 - Pm m 6) :
    Phi 2 ∣ C (m : ℤ) * (Pm m 8 - Pm m 6) := by
  rw [Pm_nine_sub_six] at h
  have h2 : Phi 2 ∣ A m 9 - C (m : ℤ) := A_nine_sub m
  have e : C (m : ℤ) * (Pm m 8 - Pm m 6)
      = A m 9 * (Pm m 8 - Pm m 6) - (A m 9 - C (m : ℤ)) * (Pm m 8 - Pm m 6) := by
    ring
  rw [e]
  apply dvd_sub h
  simpa only [mul_comm] using dvd_mul_of_dvd_right h2 (Pm m 8 - Pm m 6)

/-! ### Shift identities at `9t + 9` and the `q = 1` reduction -/

/-- `Pm m (9t+9) - Pm m (9t+6) = A m (9t+9) * (Pm m (9t+8) - Pm m (9t+6))`. -/
lemma Pm_shift_sub (m t : ℕ) :
    Pm m (9 * t + 9) - Pm m (9 * t + 6)
      = A m (9 * t + 9) * (Pm m (9 * t + 8) - Pm m (9 * t + 6)) := by
  rw [show (9 : ℕ) * t + 9 = (9 * t + 6) + 3 by ring, Pm_rec]
  simp only [B]
  ring

lemma eval_A_one (m N : ℕ) : (A m N).eval 1 = (m : ℤ) := by
  rw [A, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_pow, Polynomial.eval_X]

lemma eval_B_one (m N : ℕ) : (B m N).eval 1 = (m : ℤ) - 1 := by
  rw [B, Polynomial.eval_sub, eval_A_one, Polynomial.eval_one]

/-- `p m N = P_N^{(m)}(1)`. -/
noncomputable def p (m N : ℕ) : ℤ := (Pm m N).eval 1

lemma p_zero (m : ℕ) : p m 0 = 1 := by rw [p, Pm_zero, Polynomial.eval_one]

lemma p_one (m : ℕ) : p m 1 = (m : ℤ) := by rw [p, Pm_one, eval_A_one]

lemma p_two (m : ℕ) : p m 2 = (m : ℤ) * (m : ℤ) := by
  rw [p, Pm_two, Polynomial.eval_mul, eval_A_one, eval_A_one]

lemma p_rec (m n : ℕ) :
    p m (n + 3) = (m : ℤ) * p m (n + 2) - ((m : ℤ) - 1) * p m n := by
  rw [p, p, p, Pm_rec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_A_one, eval_B_one]

/-- `q m N = P_N^{(m)}(1) mod 3`. -/
noncomputable def q (m N : ℕ) : ZMod 3 := (p m N : ZMod 3)

lemma q_rec (m n : ℕ) :
    q m (n + 3) = (m : ZMod 3) * q m (n + 2) - ((m : ZMod 3) - 1) * q m n := by
  rw [q, q, q, p_rec]
  push_cast
  ring

lemma q_zero (m : ℕ) : q m 0 = 1 := by rw [q, p_zero]; norm_num

lemma q_two (m : ℕ) : q m 2 = (m : ZMod 3) ^ 2 := by
  rw [q, p_two]
  push_cast
  ring

/-- If `3 ∣ m` then `m = 0` in `ZMod 3`. -/
lemma natCast_zmod_three_eq_zero {m : ℕ} (hm : 3 ∣ m) : (m : ZMod 3) = 0 := by
  obtain ⟨c, rfl⟩ := hm
  push_cast
  rw [show (3 : ZMod 3) = 0 from by decide]
  ring

lemma q_add_three (m n : ℕ) (hm3 : (m : ZMod 3) = 0) : q m (n + 3) = q m n := by
  rw [q_rec, hm3]
  ring

lemma q_three_mul_add (m : ℕ) (hm3 : (m : ZMod 3) = 0) :
    ∀ (n r : ℕ), q m (3 * n + r) = q m r := by
  intro n
  induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    rw [show 3 * (n + 1) + r = (3 * n + r) + 3 by ring, q_add_three m _ hm3, ih r]

lemma q_mod_three (m N : ℕ) (hm3 : (m : ZMod 3) = 0) : q m N = q m (N % 3) := by
  conv_lhs => rw [← Nat.div_add_mod N 3]
  exact q_three_mul_add m hm3 (N / 3) (N % 3)

/-- `A m (3w) ≡ 0 (mod Φ₉)` when `3 ∣ m` and `3 ∤ w`. -/
lemma A_three_mul_add_zero (m w : ℕ) (hm : 3 ∣ m) (hw : ¬ 3 ∣ w) :
    π 2 (A m (3 * w)) = 0 := by
  have hPhi2' : 1 + x 2 ^ 3 + (x 2 ^ 3) ^ 2 = 0 := by
    have h := hPhi2
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul] at h
    exact h
  have hnine : (x 2 ^ 3) ^ 3 = 1 := by
    rw [← pow_mul]
    simpa using x2_pow_nine
  have hgeom := geom_zero_aux 1 (x 2 ^ 3) (by norm_num)
    (by simpa using hPhi2') (by simpa using hnine) m w hm hw
  rw [show π 2 (A m (3 * w)) = ∑ a ∈ Finset.range m, (x 2 ^ 3) ^ (a * w) by
    rw [A, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_pow]
    symm
    rw [← pow_mul]
    congr 1
    ring]
  exact hgeom

/-- `Pm m (9t+3) ≡ Pm m (9t) (mod Φ₉)` when `3 ∣ m`. -/
lemma shift_nine_left (m : ℕ) (hm : 3 ∣ m) (t : ℕ) :
    π 2 (Pm m (9 * t + 3)) = π 2 (Pm m (9 * t)) := by
  have hA : π 2 (A m (9 * t + 3)) = 0 := by
    rw [show 9 * t + 3 = 3 * (3 * t + 1) by ring]
    exact A_three_mul_add_zero m (3 * t + 1) hm (by omega)
  have hB : π 2 (B m (9 * t + 3)) = -1 := by
    simp only [B, map_sub, map_one]
    rw [hA]
    ring
  rw [show 9 * t + 3 = (9 * t) + 3 by ring, Pm_rec, map_sub, map_mul, map_mul, hA, hB]
  ring

/-- `Pm m (9t+6) ≡ Pm m (9t+3) (mod Φ₉)` when `3 ∣ m`. -/
lemma shift_nine_right (m : ℕ) (hm : 3 ∣ m) (t : ℕ) :
    π 2 (Pm m (9 * t + 6)) = π 2 (Pm m (9 * t + 3)) := by
  have hA : π 2 (A m (9 * t + 6)) = 0 := by
    rw [show 9 * t + 6 = 3 * (3 * t + 2) by ring]
    exact A_three_mul_add_zero m (3 * t + 2) hm (by omega)
  have hB : π 2 (B m (9 * t + 6)) = -1 := by
    simp only [B, map_sub, map_one]
    rw [hA]
    ring
  rw [show 9 * t + 6 = (9 * t + 3) + 3 by ring, Pm_rec, map_sub, map_mul, map_mul, hA, hB]
  ring

/-- `Pm m (9t+6) ≢ Pm m (9t+9) (mod Φ₉)` when `3 ∣ m`. -/
lemma c_neq (m : ℕ) (hm0 : 1 ≤ m) (hm : 3 ∣ m) (t : ℕ) :
    π 2 (Pm m (9 * t + 6)) ≠ π 2 (Pm m (9 * t + 9)) := by
  intro heq
  have hd : Phi 2 ∣ Pm m (9 * t + 9) - Pm m (9 * t + 6) := by
    rw [dvd_iff, map_sub, heq, sub_self]
  have h1 : Phi 2 ∣ A m (9 * t + 9) * (Pm m (9 * t + 8) - Pm m (9 * t + 6)) := by
    rw [← Pm_shift_sub m t]
    exact hd
  have h2 : Phi 2 ∣ A m (9 * t + 9) - C (m : ℤ) := by
    rw [dvd_iff, map_sub, A_eq_m 2 m (9 * t + 9) (by norm_num) (by omega), pi_C]
    push_cast
    ring
  have h3 : Phi 2 ∣ C (m : ℤ) * (Pm m (9 * t + 8) - Pm m (9 * t + 6)) := by
    have e : C (m : ℤ) * (Pm m (9 * t + 8) - Pm m (9 * t + 6))
        = A m (9 * t + 9) * (Pm m (9 * t + 8) - Pm m (9 * t + 6))
          - (A m (9 * t + 9) - C (m : ℤ)) * (Pm m (9 * t + 8) - Pm m (9 * t + 6)) := by
      ring
    rw [e]
    apply dvd_sub h1
    simpa only [mul_comm] using dvd_mul_of_dvd_right h2 (Pm m (9 * t + 8) - Pm m (9 * t + 6))
  have hV : Phi 2 ∣ Pm m (9 * t + 8) - Pm m (9 * t + 6) :=
    dvd_of_C_mul_dvd (by omega : (m : ℤ) ≠ 0) h3
  have h3dvd : (3 : ℤ) ∣ p m (9 * t + 8) - p m (9 * t + 6) := by
    obtain ⟨s, hs⟩ := hV
    refine ⟨s.eval 1, ?_⟩
    have hv : p m (9 * t + 8) - p m (9 * t + 6)
        = (Pm m (9 * t + 8) - Pm m (9 * t + 6)).eval 1 := by
      rw [Polynomial.eval_sub]
      rfl
    rw [hv, hs, Polynomial.eval_mul,
      show (Phi 2).eval 1 = 3 by unfold Phi; norm_num]
  have hm3 : (m : ZMod 3) = 0 := natCast_zmod_three_eq_zero hm
  have hq : q m (9 * t + 8) = q m (9 * t + 6) := by
    rw [q, q]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr (by
      have e : p m (9 * t + 6) - p m (9 * t + 8) = -(p m (9 * t + 8) - p m (9 * t + 6)) := by
        ring
      rw [e]
      exact dvd_neg.mpr h3dvd)
  have h1q : q m (9 * t + 8) = 0 := by
    rw [q_mod_three m (9 * t + 8) hm3, show (9 * t + 8) % 3 = 2 by omega, q_two, hm3]
    ring
  have h2q : q m (9 * t + 6) = 1 := by
    rw [q_mod_three m (9 * t + 6) hm3, show (9 * t + 6) % 3 = 0 by omega]
    exact q_zero m
  rw [h1q, h2q] at hq
  exact absurd hq (by decide)

/-! ### Concrete non-divisibility certificates -/

/-- `(P_3^{(2)} - 1)|_{q=2} = 126`, not divisible by `73`. -/
lemma eval_Pm3_r2 : ((Pm 2 3 - 1).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_one, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm3_r4 : ((Pm 4 3 - 1).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_one, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm3_r5 : ((Pm 5 3 - 1).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_one, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm3_r7 : ((Pm 7 3 - 1).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_one, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm3_r8 : ((Pm 8 3 - 1).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_one, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm86_r0 : ((Pm 0 8 - Pm 0 6).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, eval_Pm_eq, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm86_r3 : ((Pm 3 8 - Pm 3 6).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, eval_Pm_eq, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

lemma eval_Pm86_r6 : ((Pm 6 8 - Pm 6 6).eval 2) % 73 ≠ 0 := by
  rw [Polynomial.eval_sub, eval_Pm_eq, eval_Pm_eq]
  norm_num [pe, Finset.sum_range_succ]

/-! ### Theorem B: the period fails when `m % 9 ≠ 1` -/

/-- `Pm m (3k) ≡ Pm m (3k+3) ≡ Pm m (3k+6) (mod Φ₉)` fails for every `m % 9 ≠ 1`. -/
lemma period_fails (m : ℕ) (hm0 : 1 ≤ m) (h : m % 9 ≠ 1) :
    ¬ (∀ k : ℕ, π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
        π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) := by
  intro hper
  by_cases h0 : m % 9 = 0
  · have hm : 3 ∣ m := by
      have hdiv : 9 * (m / 9) + m % 9 = m := Nat.div_add_mod m 9
      rw [h0] at hdiv
      simp only [Nat.add_zero] at hdiv
      refine ⟨3 * (m / 9), ?_⟩
      conv_lhs => rw [← hdiv]
      ring
    exact c_neq m hm0 hm 0 (by simpa using (hper 1).2)
  by_cases h1 : m % 9 = 1
  · exact h h1
  by_cases h2 : m % 9 = 2
  · have hp3 : π 2 (Pm m 3) = 1 := by
      have h0' := (hper 0).1
      simpa [Pm_zero, map_one] using h0'.symm
    have hdep3 : π 2 (Pm m 3) = π 2 (Pm 2 3) := by
      simpa [h2] using Pm_dep m 3 (by norm_num)
    have h1' : Phi 2 ∣ Pm m 3 - 1 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hp3, map_one, sub_self])
    have h2' : Phi 2 ∣ Pm m 3 - Pm 2 3 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hdep3, sub_self])
    have h3 : Phi 2 ∣ Pm 2 3 - 1 := by
      have := dvd_sub h1' h2'
      simpa using this
    exact not_dvd_of_eval_two _ eval_Pm3_r2 h3
  by_cases h3 : m % 9 = 3
  · have hm : 3 ∣ m := by
      have hdiv : 9 * (m / 9) + m % 9 = m := Nat.div_add_mod m 9
      rw [h3] at hdiv
      refine ⟨3 * (m / 9) + 1, ?_⟩
      conv_lhs => rw [← hdiv]
      ring
    exact c_neq m hm0 hm 0 (by simpa using (hper 1).2)
  by_cases h4 : m % 9 = 4
  · have hp3 : π 2 (Pm m 3) = 1 := by
      have h0' := (hper 0).1
      simpa [Pm_zero, map_one] using h0'.symm
    have hdep3 : π 2 (Pm m 3) = π 2 (Pm 4 3) := by
      simpa [h4] using Pm_dep m 3 (by norm_num)
    have h1' : Phi 2 ∣ Pm m 3 - 1 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hp3, map_one, sub_self])
    have h2' : Phi 2 ∣ Pm m 3 - Pm 4 3 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hdep3, sub_self])
    have h5 : Phi 2 ∣ Pm 4 3 - 1 := by
      have := dvd_sub h1' h2'
      simpa using this
    exact not_dvd_of_eval_two _ eval_Pm3_r4 h5
  by_cases h5 : m % 9 = 5
  · have hp3 : π 2 (Pm m 3) = 1 := by
      have h0' := (hper 0).1
      simpa [Pm_zero, map_one] using h0'.symm
    have hdep3 : π 2 (Pm m 3) = π 2 (Pm 5 3) := by
      simpa [h5] using Pm_dep m 3 (by norm_num)
    have h1' : Phi 2 ∣ Pm m 3 - 1 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hp3, map_one, sub_self])
    have h2' : Phi 2 ∣ Pm m 3 - Pm 5 3 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hdep3, sub_self])
    have h6 : Phi 2 ∣ Pm 5 3 - 1 := by
      have := dvd_sub h1' h2'
      simpa using this
    exact not_dvd_of_eval_two _ eval_Pm3_r5 h6
  by_cases h6 : m % 9 = 6
  · have hm : 3 ∣ m := by
      have hdiv : 9 * (m / 9) + m % 9 = m := Nat.div_add_mod m 9
      rw [h6] at hdiv
      refine ⟨3 * (m / 9) + 2, ?_⟩
      conv_lhs => rw [← hdiv]
      ring
    exact c_neq m hm0 hm 0 (by simpa using (hper 1).2)
  by_cases h7 : m % 9 = 7
  · have hp3 : π 2 (Pm m 3) = 1 := by
      have h0' := (hper 0).1
      simpa [Pm_zero, map_one] using h0'.symm
    have hdep3 : π 2 (Pm m 3) = π 2 (Pm 7 3) := by
      simpa [h7] using Pm_dep m 3 (by norm_num)
    have h1' : Phi 2 ∣ Pm m 3 - 1 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hp3, map_one, sub_self])
    have h2' : Phi 2 ∣ Pm m 3 - Pm 7 3 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hdep3, sub_self])
    have h8 : Phi 2 ∣ Pm 7 3 - 1 := by
      have := dvd_sub h1' h2'
      simpa using this
    exact not_dvd_of_eval_two _ eval_Pm3_r7 h8
  by_cases h8 : m % 9 = 8
  · have hp3 : π 2 (Pm m 3) = 1 := by
      have h0' := (hper 0).1
      simpa [Pm_zero, map_one] using h0'.symm
    have hdep3 : π 2 (Pm m 3) = π 2 (Pm 8 3) := by
      simpa [h8] using Pm_dep m 3 (by norm_num)
    have h1' : Phi 2 ∣ Pm m 3 - 1 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hp3, map_one, sub_self])
    have h2' : Phi 2 ∣ Pm m 3 - Pm 8 3 :=
      (dvd_iff 2 _).mpr (by rw [map_sub, hdep3, sub_self])
    have h9 : Phi 2 ∣ Pm 8 3 - 1 := by
      have := dvd_sub h1' h2'
      simpa using this
    exact not_dvd_of_eval_two _ eval_Pm3_r8 h9
  · have hlt : m % 9 < 9 := Nat.mod_lt m (by norm_num : 0 < 9)
    omega

/-- Theorem B: in `R 2 = ℤ[q]/(Φ₉)`, the three-step period
`P_{3k} = P_{3k+3} = P_{3k+6}` holds for all `k ≥ 0` iff `m ≡ 1 (mod 9)`. -/
theorem B_iff (m : ℕ) (hm0 : 1 ≤ m) :
    (∀ k : ℕ, π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
      π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) ↔ m % 9 = 1 := by
  constructor
  · intro hper
    by_contra h
    exact period_fails m hm0 h hper
  · intro hm k
    rw [B_one m hm0 hm (3 * k), B_one m hm0 hm (3 * k + 3), B_one m hm0 hm (3 * k + 6)]
    exact ⟨rfl, rfl⟩

/-! ### The additional statements of §4.3 -/

/-- If `Pm m A ≡ Pm m B (mod Φ₉)` then `P_A(1) ≡ P_B(1) (mod 3)`. -/
lemma q_eq_of_pi_eq (m A B : ℕ) (h : π 2 (Pm m A) = π 2 (Pm m B)) :
    q m A = q m B := by
  have hd : Phi 2 ∣ Pm m A - Pm m B := (dvd_iff 2 _).mpr (by rw [map_sub, h, sub_self])
  have h3 : (3 : ℤ) ∣ p m A - p m B := by
    obtain ⟨s, hs⟩ := hd
    refine ⟨s.eval 1, ?_⟩
    have hv : p m A - p m B = (Pm m A - Pm m B).eval 1 := by
      rw [Polynomial.eval_sub]
      rfl
    rw [hv, hs, Polynomial.eval_mul, show (Phi 2).eval 1 = 3 by unfold Phi; norm_num]
  rw [q, q]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr (by
    have e : p m B - p m A = -(p m A - p m B) := by ring
    rw [e]
    exact dvd_neg.mpr h3)

/-- §4.3 (i), `⟸`: if `3 ∣ k` the three-step period holds (when `3 ∣ m`). -/
lemma Bplus_i_backward (m : ℕ) (hm : 3 ∣ m) (k : ℕ) (hk : 3 ∣ k) :
    π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
      π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6)) := by
  obtain ⟨t, rfl⟩ := hk
  constructor
  · have h1 := shift_nine_left m hm t
    have e2 : 3 * (3 * t) + 3 = 9 * t + 3 := by ring
    have e1 : 3 * (3 * t) = 9 * t := by ring
    rw [e2, e1]
    exact h1.symm
  · have h2 := shift_nine_right m hm t
    have e3 : 3 * (3 * t) + 6 = 9 * t + 6 := by ring
    have e2 : 3 * (3 * t) + 3 = 9 * t + 3 := by ring
    rw [e3, e2]
    exact h2.symm

lemma Bplus_i_fail_one (m : ℕ) (hm0 : 1 ≤ m) (hm : 3 ∣ m) (t : ℕ) :
    ¬ (π 2 (Pm m (3 * (3 * t + 1))) = π 2 (Pm m (3 * (3 * t + 1) + 3)) ∧
        π 2 (Pm m (3 * (3 * t + 1) + 3)) = π 2 (Pm m (3 * (3 * t + 1) + 6))) := by
  intro h
  have h2 := h.2
  rw [show 3 * (3 * t + 1) + 6 = 9 * t + 9 by ring,
    show 3 * (3 * t + 1) + 3 = 9 * t + 6 by ring] at h2
  exact c_neq m hm0 hm t h2

lemma Bplus_i_fail_two (m : ℕ) (hm0 : 1 ≤ m) (hm : 3 ∣ m) (t : ℕ) :
    ¬ (π 2 (Pm m (3 * (3 * t + 2))) = π 2 (Pm m (3 * (3 * t + 2) + 3)) ∧
        π 2 (Pm m (3 * (3 * t + 2) + 3)) = π 2 (Pm m (3 * (3 * t + 2) + 6))) := by
  intro h
  have h1 := h.1
  rw [show 3 * (3 * t + 2) + 3 = 9 * t + 9 by ring,
    show 3 * (3 * t + 2) = 9 * t + 6 by ring] at h1
  exact c_neq m hm0 hm t h1

/-- §4.3 (i): for `3 ∣ m`, the triple `(P_{3k}, P_{3k+3}, P_{3k+6})` is constant
if and only if `3 ∣ k`. -/
theorem Bplus_i (m : ℕ) (hm0 : 1 ≤ m) (hm : 3 ∣ m) (k : ℕ) :
    (π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
      π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) ↔ 3 ∣ k := by
  constructor
  · intro h
    by_contra hk
    have hk0 : k % 3 ≠ 0 := by
      intro h0
      exact hk (Nat.dvd_of_mod_eq_zero h0)
    have hmod := Nat.mod_lt k (by norm_num : 0 < 3)
    have hk13 : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk13 with h1 | h2
    · have hk3 : k = 3 * (k / 3) + 1 := by
        have := Nat.div_add_mod k 3
        omega
      rw [hk3] at h
      exact Bplus_i_fail_one m hm0 hm (k / 3) h
    · have hk3 : k = 3 * (k / 3) + 2 := by
        have := Nat.div_add_mod k 3
        omega
      rw [hk3] at h
      exact Bplus_i_fail_two m hm0 hm (k / 3) h
  · intro hk
    exact Bplus_i_backward m hm k hk

/-! ### §4.3 (ii): the `q = 1` sequence modulo `3` -/

/-- The `q = 1` values with `m ≡ 2 (mod 3)`, computed as a closed sequence. -/
noncomputable def qq2 : ℕ → ZMod 3
  | 0 => 1
  | 1 => 2
  | 2 => 2 * 2
  | n + 3 => 2 * qq2 (n + 2) - qq2 n

noncomputable def qq (m : ℕ) : ℕ → ZMod 3
  | 0 => 1
  | 1 => (m : ZMod 3)
  | 2 => (m : ZMod 3) * (m : ZMod 3)
  | n + 3 => (m : ZMod 3) * qq m (n + 2) - ((m : ZMod 3) - 1) * qq m n

lemma q_eq_qq (m : ℕ) : ∀ N : ℕ, q m N = qq m N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | n
    · rw [q, p_zero]
      rfl
    · rw [q, p_one]; push_cast; rfl
    · rw [q, p_two]; push_cast; rfl
    · rw [q_rec, ih (n + 2) (by omega), ih n (by omega)]
      rfl

lemma qq_rec' (m n : ℕ) (hm3 : (m : ZMod 3) = 2) :
    qq m (n + 3) = 2 * qq m (n + 2) - qq m n := by
  rw [show qq m (n + 3) = (m : ZMod 3) * qq m (n + 2) - ((m : ZMod 3) - 1) * qq m n
    from by rw [qq]]
  rw [hm3]
  ring

lemma q_eq_qq2 (m N : ℕ) (hm3 : (m : ZMod 3) = 2) : q m N = qq2 N := by
  rw [q_eq_qq m N]
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | n
    · rfl
    · rw [show qq m 1 = (m : ZMod 3) from rfl, hm3]
      rfl
    · rw [show qq m 2 = (m : ZMod 3) * (m : ZMod 3) from rfl, hm3]
      rfl
    · rw [qq_rec' m n hm3, ih (n + 2) (by omega), ih n (by omega)]
      rfl

lemma qq2_rec (n : ℕ) : qq2 (n + 3) = 2 * qq2 (n + 2) - qq2 n := rfl

lemma qq2_period : ∀ n : ℕ, qq2 (n + 8) = qq2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · have h8 : 8 ≤ n := by omega
      have hrec1 : qq2 (n + 8) = 2 * qq2 (n + 7) - qq2 (n + 5) := by
        rw [show n + 8 = (n + 5) + 3 by ring, qq2_rec]
      have hrec2 : qq2 n = 2 * qq2 (n - 1) - qq2 (n - 3) := by
        conv_lhs => rw [show n = (n - 3) + 3 by omega]
        rw [qq2_rec]
        rw [show n - 3 + 2 = n - 1 by omega]
      have ih1 : qq2 (n + 7) = qq2 (n - 1) := by
        have := ih (n - 1) (by omega)
        rwa [show n - 1 + 8 = n + 7 by omega] at this
      have ih3 : qq2 (n + 5) = qq2 (n - 3) := by
        have := ih (n - 3) (by omega)
        rwa [show n - 3 + 8 = n + 5 by omega] at this
      rw [hrec1, ih1, ih3, hrec2]

lemma qq2_eight_mul_add : ∀ (n r : ℕ), qq2 (8 * n + r) = qq2 r := by
  intro n
  induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r
    rw [show 8 * (n + 1) + r = (8 * n + r) + 8 by ring, qq2_period, ih r]

lemma qq2_mod (N : ℕ) : qq2 N = qq2 (N % 8) := by
  conv_lhs => rw [← Nat.div_add_mod N 8]
  exact qq2_eight_mul_add (N / 8) (N % 8)

lemma qq2_triple (j : ℕ) (hj : j < 8) :
    ¬ (qq2 j = qq2 ((j + 3) % 8) ∧ qq2 ((j + 3) % 8) = qq2 ((j + 6) % 8)) := by
  interval_cases j <;> decide

/-- §4.3 (ii): for `m ≡ 2 (mod 3)` the three-step period fails for every `k`. -/
theorem Bplus_ii (m : ℕ) (hm0 : 1 ≤ m) (hm : m % 3 = 2) (k : ℕ) :
    ¬ (π 2 (Pm m (3 * k)) = π 2 (Pm m (3 * k + 3)) ∧
        π 2 (Pm m (3 * k + 3)) = π 2 (Pm m (3 * k + 6))) := by
  intro h
  have hm3 : (m : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod m 3, hm]
    norm_num
  have e1 : q m (3 * k) = q m (3 * k + 3) := q_eq_of_pi_eq m _ _ h.1
  have e2 : q m (3 * k + 3) = q m (3 * k + 6) := q_eq_of_pi_eq m _ _ h.2
  have h1 : q m (3 * k) = qq2 ((3 * k) % 8) := by
    rw [q_eq_qq2 m _ hm3, qq2_mod]
  have h2 : q m (3 * k + 3) = qq2 ((3 * k + 3) % 8) := by
    rw [q_eq_qq2 m _ hm3, qq2_mod]
  have h3 : q m (3 * k + 6) = qq2 ((3 * k + 6) % 8) := by
    rw [q_eq_qq2 m _ hm3, qq2_mod]
  have e1' : qq2 ((3 * k) % 8) = qq2 ((3 * k + 3) % 8) := by
    rw [← h1, ← h2]
    exact e1
  have e2' : qq2 ((3 * k + 3) % 8) = qq2 ((3 * k + 6) % 8) := by
    rw [← h2, ← h3]
    exact e2
  have h3eq : (3 * k + 3) % 8 = ((3 * k) % 8 + 3) % 8 := by
    rw [Nat.add_mod]
  have h6eq : (3 * k + 6) % 8 = ((3 * k) % 8 + 6) % 8 := by
    rw [Nat.add_mod]
  have e3 : qq2 ((3 * k) % 8) = qq2 (((3 * k) % 8 + 3) % 8) := by
    rw [← h3eq]
    exact e1'
  have e4 : qq2 (((3 * k) % 8 + 3) % 8) = qq2 (((3 * k) % 8 + 6) % 8) := by
    rw [← h3eq, ← h6eq]
    exact e2'
  exact qq2_triple ((3 * k) % 8) (Nat.mod_lt _ (by norm_num)) ⟨e3, e4⟩

end Keith3Adic

#print axioms Keith3Adic.A1
#print axioms Keith3Adic.formula4
#print axioms Keith3Adic.B_one
#print axioms Keith3Adic.B_iff
#print axioms Keith3Adic.Bplus_i
#print axioms Keith3Adic.Bplus_ii
