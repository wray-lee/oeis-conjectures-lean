import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Fractional part of `(1 / n) * choose n m` for squarefree `m` and Rowland's Conjecture 2

This file proves Conjecture 2 of Eric Rowland, *Two binomial coefficient conjectures*,
arXiv:1102.1464 (2011), Section 3, together with its generalization to all squarefree `m ≥ 1`
(answering Rowland's question on `frac((1 / n) * choose n (p * q))`) and the exact density
of integers `n ≥ 1` satisfying `n ∣ choose n m`.
-/

open Finset

namespace RowlandBinom

/-! ### Part 1: Squarefree partial-fraction formula for `Int.fract (choose n m / n)` -/

/-- The basic absorption identity in `ℚ`: `choose n m / n = choose (n - 1) (m - 1) / m`. -/
lemma choose_div_eq_choose_pred_div {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n.choose m : ℚ) / n = ((n - 1).choose (m - 1) : ℚ) / m := by
  have hnat : n * (n - 1).choose (m - 1) = n.choose m * m := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa [Nat.succ_eq_add_one] using Nat.add_one_mul_choose_eq n' m'
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [div_eq_div_iff hn0 hm0]
  have hq : (n : ℚ) * ((n - 1).choose (m - 1) : ℚ) = (n.choose m : ℚ) * m := by
    exact_mod_cast hnat
  linarith

/-- A chosen inverse of `m / p` modulo `p` in `ℕ` (as an element of `{0, ..., p - 1}`). -/
def invCofactor (m p : ℕ) : ℕ := ((m / p : ZMod p)⁻¹).val

lemma invCofactor_mul_modEq {m p : ℕ} (hm : Squarefree m) (hp : p ∈ m.primeFactors) :
    invCofactor m p * (m / p) ≡ 1 [MOD p] := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hcop : Nat.Coprime (m / p) p := by
    rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]
    intro h
    have hpp : p * p ∣ m := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hm' : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      rw [← hm', hk]
      ring
    exact hprime.ne_one (Nat.isUnit_iff.mp (hm p hpp))
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hunit : IsUnit ((m / p : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime (m / p) p).mpr hcop
  have h1 : (((invCofactor m p * (m / p) : ℕ) : ZMod p)) = ((1 : ℕ) : ZMod p) := by
    push_cast
    rw [invCofactor, ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hunit]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1

/-- For squarefree `m ≥ 1`, the difference between `c / m` and the sum of its local
principal parts `invCofactor m p * c / p` is an integer. -/
lemma exists_int_sub_local_parts {m : ℕ} (hm : Squarefree m) (hm0 : m ≠ 0) (c : ℤ) :
    ∃ z : ℤ, (c : ℚ) / m - ∑ p ∈ m.primeFactors, (invCofactor m p : ℚ) * c / p = z := by
  have hsum : ∑ p ∈ m.primeFactors, (invCofactor m p : ℚ) * c / p =
      (c : ℚ) * (∑ p ∈ m.primeFactors, (invCofactor m p * (m / p) : ℕ) : ℚ) / m := by
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hmp : (p : ℚ) * (m / p : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
    push_cast
    field_simp [hpQ, hmQ]
    rw [← hmp]
    ring
  set S : ℕ := ∑ p ∈ m.primeFactors, invCofactor m p * (m / p)
  have hdvd_m : (m : ℤ) ∣ (1 - (S : ℤ)) := by
    have hprod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm
    have hcop_pair : Set.Pairwise (m.primeFactors : Set ℕ) (fun p q ↦ Nat.Coprime p q) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    suffices ∀ q ∈ m.primeFactors, (q : ℤ) ∣ (1 - (S : ℤ)) by
      have h1 : (∏ q ∈ m.primeFactors, (q : ℤ)) ∣ (1 - (S : ℤ)) := by
        refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ ?_) this
        exact_mod_cast hcop_pair hp hq hpq
      have h2 : (∏ q ∈ m.primeFactors, (q : ℤ)) = (m : ℤ) := by
        rw [← Nat.cast_prod, hprod]
      rwa [h2] at h1
    intro q hq
    have hq_mod : S ≡ 1 [MOD q] := by
      have hsplit : S = invCofactor m q * (m / q) +
          ∑ p ∈ m.primeFactors.erase q, invCofactor m p * (m / p) := by
        change ∑ p ∈ m.primeFactors, invCofactor m p * (m / p) = _
        rw [← Finset.add_sum_erase _ _ hq]
      rw [hsplit]
      have hrest : q ∣ ∑ p ∈ m.primeFactors.erase q, invCofactor m p * (m / p) := by
        refine Finset.dvd_sum fun p hp ↦ ?_
        have hpq : p ≠ q := Finset.ne_of_mem_erase hp
        have hp_mem : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
        have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
        have hcop : Nat.Coprime q p := hcop_pair hq hp_mem hpq.symm
        have hqm : q ∣ m / p := by
          have : q ∣ p * (m / p) := by
            rw [Nat.mul_div_cancel' hpdvd]
            exact Nat.dvd_of_mem_primeFactors hq
          exact hcop.dvd_of_dvd_mul_left this
        exact dvd_mul_of_dvd_right hqm _
      have h0 : (∑ p ∈ m.primeFactors.erase q, invCofactor m p * (m / p)) ≡ 0 [MOD q] :=
        Nat.modEq_zero_iff_dvd.mpr hrest
      simpa using (invCofactor_mul_modEq hm hq).add h0
    have hqZ : ((S : ℤ)) ≡ (1 : ℤ) [ZMOD (q : ℤ)] := by exact_mod_cast hq_mod
    exact Int.modEq_iff_dvd.mp hqZ
  obtain ⟨k, hk⟩ := hdvd_m
  refine ⟨c * k, ?_⟩
  rw [hsum]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have hSQ : (∑ p ∈ m.primeFactors, (invCofactor m p * (m / p) : ℕ) : ℚ) = (S : ℚ) := by
    simp [S]
  rw [hSQ]
  have hkQ : (1 : ℚ) - (S : ℚ) = (m : ℚ) * (k : ℚ) := by exact_mod_cast hk
  push_cast
  field_simp [hmQ]
  linear_combination (c : ℚ) * hkQ

/-- Helper: if `x - y = z` for an integer `z`, then `Int.fract x = Int.fract y`. -/
lemma fract_eq_of_sub_eq_int {x y : ℚ} {z : ℤ} (h : x - y = z) : Int.fract x = Int.fract y := by
  have hxy : x = y + z := by linarith
  rw [hxy, Int.fract_add_intCast]

lemma dvd_sub_one_mod_div {p x : ℕ} (hp : 0 < p) (hx : 1 ≤ x) (hdvd : p ∣ x) :
    (x - 1) % p = p - 1 ∧ (x - 1) / p = x / p - 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hx : k ≠ 0)
  have h1 : p * (k' + 1) - 1 = (p - 1) + p * k' := by
    rw [Nat.mul_add, mul_one]; omega
  refine ⟨?_, ?_⟩
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add,
      Nat.mul_div_cancel_left _ hp]
    omega

/-- Lucas reduction modulo `p` for `choose (n - 1) (m - 1)` when `p ∣ m`. -/
lemma choose_pred_modEq_of_dvd {n m p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdvd : p ∣ m) :
    (n - 1).choose (m - 1) ≡ (if p ∣ n then (n / p - 1).choose (m / p - 1) else 0) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n - 1) (k := m - 1) (p := p)
  obtain ⟨hm1_mod, hm1_div⟩ := dvd_sub_one_mod_div hp.pos hm hdvd
  split_ifs with hpn
  · obtain ⟨hn1_mod, hn1_div⟩ := dvd_sub_one_mod_div hp.pos hn hpn
    rw [hm1_mod, hm1_div, hn1_mod, hn1_div, Nat.choose_self, one_mul] at hluc
    exact hluc
  · have hn1_lt : (n - 1) % p < p - 1 := by
      have hrem : n % p ≠ 0 := fun h ↦ hpn (Nat.dvd_of_mod_eq_zero h)
      have hlt : n % p < p := Nat.mod_lt n hp.pos
      have hq : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
      have h1 : n - 1 = (n % p - 1) + p * (n / p) := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm1_mod, Nat.choose_eq_zero_of_lt hn1_lt, zero_mul] at hluc
    exact hluc

/-- **Theorem (Squarefree fractional part).** For any squarefree `m ≥ 1` and any `n ≥ 1`,
`Int.fract (choose n m / n)` equals the fractional part of the sum of local terms
`invCofactor m p * choose (n / p - 1) (m / p - 1) / p` over primes `p ∣ gcd(m, n)`. -/
theorem fract_choose_div_squarefree {m n : ℕ} (hm : Squarefree m) (hm1 : 1 ≤ m) (hn : 1 ≤ n) :
    Int.fract ((n.choose m : ℚ) / n) =
      Int.fract (∑ p ∈ m.primeFactors,
        if p ∣ n then (invCofactor m p : ℚ) * ((n / p - 1).choose (m / p - 1) : ℚ) / p
        else 0) := by
  rw [choose_div_eq_choose_pred_div hn hm1]
  obtain ⟨z, hz⟩ := exists_int_sub_local_parts hm (by omega) ((n - 1).choose (m - 1) : ℤ)
  have h1 : Int.fract (((n - 1).choose (m - 1) : ℚ) / m) =
      Int.fract (∑ p ∈ m.primeFactors,
        (invCofactor m p : ℚ) * ((n - 1).choose (m - 1) : ℚ) / p) :=
    fract_eq_of_sub_eq_int (by simpa using hz)
  rw [h1]
  have hdiff : ∃ w : ℤ,
      (∑ p ∈ m.primeFactors, (invCofactor m p : ℚ) * ((n - 1).choose (m - 1) : ℚ) / p) -
      (∑ p ∈ m.primeFactors,
        if p ∣ n then (invCofactor m p : ℚ) * ((n / p - 1).choose (m / p - 1) : ℚ) / p
        else 0) = w := by
    have hterm : ∀ p ∈ m.primeFactors, ∃ w : ℤ,
        (invCofactor m p : ℚ) * ((n - 1).choose (m - 1) : ℚ) / p -
        (if p ∣ n then (invCofactor m p : ℚ) * ((n / p - 1).choose (m / p - 1) : ℚ) / p
         else 0) = w := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hmod := choose_pred_modEq_of_dvd hprime hn hm1 hdvd
      have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      have hz_dvd : (p : ℤ) ∣ (((n - 1).choose (m - 1) : ℤ) -
          (if p ∣ n then ((n / p - 1).choose (m / p - 1) : ℤ) else 0)) := by
        have hmodZ : (((n - 1).choose (m - 1) : ℤ)) ≡
            (if p ∣ n then ((n / p - 1).choose (m / p - 1) : ℤ) else 0) [ZMOD (p : ℤ)] := by
          split_ifs at hmod ⊢ <;> exact_mod_cast hmod
        exact Int.modEq_iff_dvd.mp hmodZ.symm
      obtain ⟨t, ht⟩ := hz_dvd
      refine ⟨(invCofactor m p : ℤ) * t, ?_⟩
      have htQ : (((n - 1).choose (m - 1) : ℚ) -
          (if p ∣ n then ((n / p - 1).choose (m / p - 1) : ℚ) else 0)) = (p : ℚ) * (t : ℚ) := by
        split_ifs at ht ⊢ <;> exact_mod_cast ht
      split_ifs at htQ ⊢
      · push_cast
        field_simp [hpQ]
        linear_combination (invCofactor m p : ℚ) * htQ
      · push_cast
        simp only [sub_zero] at htQ ⊢
        field_simp [hpQ]
        linear_combination (invCofactor m p : ℚ) * htQ
    choose f hf using hterm
    refine ⟨∑ p ∈ m.primeFactors.attach, f p.1 p.2, ?_⟩
    rw [← Finset.sum_sub_distrib, ← Finset.sum_attach m.primeFactors]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ hf p.1 p.2
  obtain ⟨w, hw⟩ := hdiff
  exact fract_eq_of_sub_eq_int hw

/-- Explicit specialization to `m = p * q` for distinct primes `p ≠ q`, answering
Rowland's question at the end of Section 3. -/
theorem fract_choose_div_mul_primes {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : 1 ≤ n) :
    Int.fract ((n.choose (p * q) : ℚ) / n) =
      Int.fract (
        (if p ∣ n then (invCofactor (p * q) p : ℚ) * ((n / p - 1).choose (q - 1) : ℚ) / p
         else 0) +
        (if q ∣ n then (invCofactor (p * q) q : ℚ) * ((n / q - 1).choose (p - 1) : ℚ) / q
         else 0)) := by
  have hsf : Squarefree (p * q) := by
    rw [Nat.squarefree_mul (Nat.coprime_primes hp hq |>.mpr hpq)]
    exact ⟨hp.squarefree, hq.squarefree⟩
  have hm1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  rw [fract_choose_div_squarefree hsf hm1 hn]
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x; simp
  rw [hpf, Finset.sum_pair hpq, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]

/-! ### Part 2: Rowland's Conjecture 2 -/

/-- Number of zeros in the standard base-2 representation of `x` (no leading zeros;
`binZeros 0 = 0`). -/
def binZeros (x : ℕ) : ℕ := (Nat.digits 2 x).count 0

/-- The sum appearing in Rowland's Conjecture 2 for `m = 2 * p`. -/
def rowlandSum (m j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.log 2 m + 1),
    (j / 2 ^ (binZeros (m % 2 ^ (i + 1)) - if i = 1 then 1 else 0)) * ((m / 2 ^ i) % 2) * 2 ^ i

/-- The expression whose parity is studied in Rowland's Conjecture 2. -/
def rowlandExpr (p n : ℕ) : ℚ :=
  (2 : ℚ) / n * (n.choose (2 * p) : ℚ) -
    if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / p else 0

lemma rowlandExpr_eq_choose_pred {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    rowlandExpr p n =
      (((n - 1).choose (2 * p - 1) : ℚ) -
        if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) else 0) / p := by
  unfold rowlandExpr
  have h := choose_div_eq_choose_pred_div hn (by have := hp.two_le; omega : 1 ≤ 2 * p)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (2 : ℚ) / n * (n.choose (2 * p) : ℚ) = ((n - 1).choose (2 * p - 1) : ℚ) / p := by
    have h1 : (2 : ℚ) / n * (n.choose (2 * p) : ℚ) = 2 * ((n.choose (2 * p) : ℚ) / n) := by ring
    rw [h1, h]
    push_cast
    field_simp [hp0]
  rw [h2]
  split_ifs <;> ring

/-- The numerator `choose (n - 1) (2 * p - 1) - δ_{p ∣ n} * (p + 1) * (n₁ - 1)` is
divisible by `p`. -/
lemma dvd_rowland_num {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p : ℤ) ∣ (((n - 1).choose (2 * p - 1) : ℤ) -
      if p ∣ n then (p + 1 : ℤ) * ((n / p % p : ℤ) - 1) else 0) := by
  have hm1 : 1 ≤ 2 * p := by have := hp.two_le; omega
  have hluc := choose_pred_modEq_of_dvd hp hn hm1 (dvd_mul_left p 2)
  rw [Nat.mul_div_cancel _ hp.pos] at hluc
  split_ifs at hluc ⊢ with hpn
  · rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right] at hluc
    have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hmod1 : (((n - 1).choose (2 * p - 1) : ℤ)) ≡ ((n / p : ℤ) - 1) [ZMOD (p : ℤ)] := by
      have h1 : (((n - 1).choose (2 * p - 1) : ℤ)) ≡ ((n / p - 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast hluc
      rwa [Nat.cast_sub hdiv_pos, Nat.cast_one] at h1
    have hmod2 : ((n / p : ℤ) - 1) ≡ (p + 1 : ℤ) * ((n / p % p : ℤ) - 1) [ZMOD (p : ℤ)] := by
      have hnp : ((n / p : ℤ)) ≡ (n / p % p : ℤ) [ZMOD (p : ℤ)] := by
        exact_mod_cast (Nat.mod_modEq (n / p) p).symm
      have hp1 : (1 : ℤ) ≡ (p + 1 : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by ring⟩
      simpa using hp1.mul (hnp.sub_right 1)
    exact Int.modEq_iff_dvd.mp (hmod1.trans hmod2).symm
  · rw [sub_zero]
    exact_mod_cast Nat.modEq_zero_iff_dvd.mp hluc

/-- For any prime `p` and `n ≥ 1`, `rowlandExpr p n` is an integer. -/
theorem rowlandExpr_isInt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ z : ℤ, rowlandExpr p n = z := by
  obtain ⟨z, hz⟩ := dvd_rowland_num hp hn
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨z, ?_⟩
  rw [rowlandExpr_eq_choose_pred hp hn]
  have hzQ : (((n - 1).choose (2 * p - 1) : ℚ) -
      if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) else 0) =
      (p : ℚ) * (z : ℚ) := by
    split_ifs at hz ⊢ <;> exact_mod_cast hz
  rw [hzQ, mul_div_cancel_left₀ _ hp0]

/-- For an odd prime `p` and `n ≥ 1`, `rowlandExpr p n` is an odd integer if and only if
`choose (n - 1) (2 * p - 1)` is odd. -/
theorem rowlandExpr_odd_iff_choose_odd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (∃ z : ℤ, Odd z ∧ rowlandExpr p n = z) ↔ Odd ((n - 1).choose (2 * p - 1)) := by
  obtain ⟨z, hz⟩ := dvd_rowland_num hp hn
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hexpr : rowlandExpr p n = (z : ℚ) := by
    rw [rowlandExpr_eq_choose_pred hp hn]
    have hzQ : (((n - 1).choose (2 * p - 1) : ℚ) -
        if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) else 0) =
        (p : ℚ) * (z : ℚ) := by
      split_ifs at hz ⊢ <;> exact_mod_cast hz
    rw [hzQ, mul_div_cancel_left₀ _ hp0]
  have hp_odd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two hp2
  have hT_even : Even (if p ∣ n then (p + 1 : ℤ) * ((n / p % p : ℤ) - 1) else 0) := by
    split_ifs
    · exact hp_odd.add_one.mul_right _
    · exact ⟨0, by ring⟩
  constructor
  · rintro ⟨w, hw_odd, hw_eq⟩
    have hzw : z = w := by
      have : (z : ℚ) = (w : ℚ) := hexpr.symm.trans hw_eq
      exact_mod_cast this
    rw [← hzw] at hw_odd
    have hpz_odd : Odd ((p : ℤ) * z) := hp_odd.mul hw_odd
    have hc_eq : ((n - 1).choose (2 * p - 1) : ℤ) =
        (p : ℤ) * z + (if p ∣ n then (p + 1 : ℤ) * ((n / p % p : ℤ) - 1) else 0) := by
      linarith
    have hc_odd : Odd ((n - 1).choose (2 * p - 1) : ℤ) := by
      rw [hc_eq]
      exact hpz_odd.add_even hT_even
    exact_mod_cast hc_odd
  · intro hc_odd
    refine ⟨z, ?_, hexpr⟩
    have hcZ : Odd ((n - 1).choose (2 * p - 1) : ℤ) := by exact_mod_cast hc_odd
    have hpz_odd : Odd ((p : ℤ) * z) := by
      rw [← hz]
      exact hcZ.sub_even hT_even
    exact (Int.odd_mul.mp hpz_odd).2

/-! #### Bitwise and binary-representation helpers -/

lemma testBit_eq_true_iff (x i : ℕ) : x.testBit i = true ↔ (x / 2 ^ i) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

lemma testBit_eq_false_iff (x i : ℕ) : x.testBit i = false ↔ (x / 2 ^ i) % 2 = 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  have := Nat.mod_lt (x / 2 ^ i) (show 0 < 2 by decide)
  omega

lemma sum_two_pow_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  have h : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  omega

lemma mod_two_pow_succ_div (x t : ℕ) : (x % 2 ^ (t + 1)) / 2 ^ t = (x / 2 ^ t) % 2 := by
  have hpos : 0 < 2 ^ t := pow_pos (by decide) _
  have hdiv : x = 2 ^ (t + 1) * (x / 2 ^ (t + 1)) + x % 2 ^ (t + 1) := (Nat.div_add_mod _ _).symm
  have h1 : x / 2 ^ t = 2 * (x / 2 ^ (t + 1)) + (x % 2 ^ (t + 1)) / 2 ^ t := by
    have hmul : 2 ^ (t + 1) * (x / 2 ^ (t + 1)) = 2 ^ t * (2 * (x / 2 ^ (t + 1))) := by
      rw [pow_succ]; ring
    conv_lhs => rw [hdiv, hmul, Nat.mul_add_div hpos]
  have hlt : (x % 2 ^ (t + 1)) / 2 ^ t < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
    exact Nat.mod_lt x (pow_pos (by decide) _)
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma odd_two_mul_pred_div {p t : ℕ} (hp : Odd p) (ht : 2 ≤ t) :
    (2 * p - 1) / 2 ^ t = (2 * p) / 2 ^ t := by
  have hm_mod4 : (2 * p) % 4 = 2 := by obtain ⟨k, rfl⟩ := hp; omega
  have h4 : 4 ∣ 2 ^ t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [pow_add]; exact dvd_mul_left 4 _
  have hm4 : (2 * p) % 2 ^ t ≥ 2 := by
    have hmod : ((2 * p) % 2 ^ t) % 4 = 2 := by rw [Nat.mod_mod_of_dvd _ h4, hm_mod4]
    omega
  have hlt : (2 * p) % 2 ^ t < 2 ^ t := Nat.mod_lt _ (pow_pos (by decide) _)
  have hdiv := Nat.div_add_mod (2 * p) (2 ^ t)
  have h1 : 2 * p - 1 = 2 ^ t * ((2 * p) / 2 ^ t) + ((2 * p) % 2 ^ t - 1) := by omega
  have h0 : ((2 * p) % 2 ^ t - 1) / 2 ^ t = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1, Nat.mul_add_div (pow_pos (by decide) _), h0, add_zero]

lemma add_eq_or_of_and_eq_zero : ∀ x y : ℕ, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h0 : (x &&& y).testBit 0 = false := by rw [hxy]; simp
      rw [Nat.testBit_and, Bool.and_eq_false_iff, testBit_eq_false_iff, testBit_eq_false_iff,
        pow_zero, Nat.div_one, Nat.div_one] at h0
      have hdiv : (x / 2) &&& (y / 2) = 0 := by
        rw [Nat.eq_iff_testBit_eq]; intro i
        have hi := congrArg (fun z ↦ z.testBit (i + 1)) hxy
        simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
      have hrec := ih (x / 2) (Nat.div_lt_self hx (by decide)) (y / 2) hdiv
      have hmod : x % 2 + y % 2 = (x ||| y) % 2 := by
        have hx2 := Nat.mod_lt x (show 0 < 2 by decide)
        have hy2 := Nat.mod_lt y (show 0 < 2 by decide)
        have hor0 : (x ||| y).testBit 0 = (x.testBit 0 || y.testBit 0) := Nat.testBit_or x y 0
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
          at hor0
        rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
          rcases Nat.mod_two_eq_zero_or_one (x ||| y) with hxy2 | hxy2 <;>
          simp [hx2, hy2, hxy2] at h0 hor0 ⊢
      have hdiv_or : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
        rw [Nat.eq_iff_testBit_eq]; intro i
        simp [Nat.testBit_div_two, Nat.testBit_or]
      have hx_eq := Nat.div_add_mod x 2
      have hy_eq := Nat.div_add_mod y 2
      have hor_eq := Nat.div_add_mod (x ||| y) 2
      omega

lemma lt_two_pow_of_testBit_false : ∀ (L x : ℕ), (∀ i ≥ L, x.testBit i = false) → x < 2 ^ L := by
  intro L
  induction L with
  | zero =>
    intro x hx
    have h0 : x = 0 := by
      rw [Nat.eq_iff_testBit_eq]; intro i
      simpa using hx i (Nat.zero_le i)
    omega
  | succ L ih =>
    intro x hx
    have hdiv : x / 2 < 2 ^ L := by
      refine ih (x / 2) fun i hi ↦ ?_
      rw [Nat.testBit_div_two]
      exact hx (i + 1) (by omega)
    rw [pow_succ']
    have := Nat.div_add_mod x 2
    have := Nat.mod_lt x (show 0 < 2 by decide)
    omega

/-- Lucas's theorem modulo 2: `choose a b` is odd iff every binary 1-bit of `b`
is a 1-bit of `a`. -/
lemma odd_choose_iff_bit (a b : ℕ) :
    Odd (a.choose b) ↔ ∀ i, (b / 2 ^ i) % 2 = 1 → (a / 2 ^ i) % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · rw [Nat.choose_eq_zero_of_lt hb]
        simp only [Nat.not_odd_zero, false_iff, not_forall]
        have hlog : (b / 2 ^ Nat.log 2 b) % 2 = 1 := by
          have h1 : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 hb.ne'
          have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
          have hpos : 0 < 2 ^ Nat.log 2 b := pow_pos (by decide) _
          have hdiv : b / 2 ^ Nat.log 2 b = 1 := by
            apply Nat.le_antisymm
            · have : b < 2 * 2 ^ Nat.log 2 b := by rw [← pow_succ']; exact h2
              have : b / 2 ^ Nat.log 2 b < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by linarith)
              omega
            · exact Nat.div_pos h1 hpos
          rw [hdiv]
        exact ⟨Nat.log 2 b, hlog, by simp⟩
    · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := b) (p := 2)
      have hodd : Odd (a.choose b) ↔
          Odd ((a % 2).choose (b % 2)) ∧ Odd ((a / 2).choose (b / 2)) := by
        rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
        have hmod : a.choose b % 2 = ((a % 2).choose (b % 2) * (a / 2).choose (b / 2)) % 2 := hluc
        rw [hmod, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one ((a % 2).choose (b % 2)) with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one ((a / 2).choose (b / 2)) with h2 | h2 <;>
          simp [h1, h2]
      have hlt_a : a / 2 < a := Nat.div_lt_self ha (by decide)
      have hih : Odd ((a / 2).choose (b / 2)) ↔
          ∀ i, ((b / 2) / 2 ^ i) % 2 = 1 → ((a / 2) / 2 ^ i) % 2 = 1 :=
        ih (a / 2) hlt_a (b / 2)
      rw [hodd, hih]
      have hbit0 : Odd ((a % 2).choose (b % 2)) ↔ (b % 2 = 1 → a % 2 = 1) := by
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide
      rw [hbit0]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        rcases i with _ | i
        · simpa using h0 (by simpa using hi)
        · rw [pow_succ', ← Nat.div_div_eq_div_mul] at hi ⊢
          exact hrest i hi
      · intro h
        refine ⟨fun h0 ↦ by simpa using h 0 (by simpa using h0), fun i hi ↦ ?_⟩
        have := h (i + 1) (by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hi)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this

lemma odd_choose_iff_and (a b : ℕ) : Odd (a.choose b) ↔ a &&& b = b := by
  rw [odd_choose_iff_bit, Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_and, Bool.and_eq_right_iff_imp, testBit_eq_true_iff]

/-- Standard binary digits count of zeros matches filtering indices up to `Nat.log 2 x`. -/
lemma binZeros_eq_card_filter {x : ℕ} (hx : x ≠ 0) :
    binZeros x = ((Finset.range (Nat.log 2 x + 1)).filter (fun i ↦ (x / 2 ^ i) % 2 = 0)).card := by
  unfold binZeros
  have haux : ∀ k (y : ℕ), (Nat.digits 2 y).length = k →
      (Nat.digits 2 y).count 0 =
        ((Finset.range k).filter (fun i ↦ (y / 2 ^ i) % 2 = 0)).card := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [List.length_eq_zero_iff] at hy
      simp [hy]
    | succ k ih =>
      intro y hy
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hy0)] at hy ⊢
      simp only [List.length_cons, Nat.succ.injEq] at hy
      rw [List.count_cons, ih (y / 2) hy, Finset.range_add_one', Finset.filter_insert]
      have hcard_map : (((Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (y / 2 ^ i) % 2 = 0)).card =
          ((Finset.range k).filter (fun i ↦ ((y / 2) / 2 ^ i) % 2 = 0)).card := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1
        ext i
        simp [pow_succ', Nat.div_div_eq_div_mul]
      have hnotmem : (0 : ℕ) ∉ (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by simp
      have hnotmem' : (0 : ℕ) ∉ ((Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (y / 2 ^ i) % 2 = 0) := fun h ↦ hnotmem (Finset.mem_of_mem_filter _ h)
      simp only [pow_zero, Nat.div_one]
      by_cases h0 : y % 2 = 0
      · rw [ite_eq_left h0, Finset.card_insert_of_notMem hnotmem', hcard_map]
        simp [h0]
      · rw [ite_eq_right h0, hcard_map]
        have hne : (y % 2 == 0) = false := beq_false_of_ne h0
        simp [hne]
  rw [← Nat.length_digits 2 x (by decide) hx]
  exact haux (Nat.digits 2 x).length x rfl

/-- The zero-bit count function `zeroCount m r = #{t < r : ((m - 1) / 2^t) % 2 = 0}`. -/
def zeroCount (m r : ℕ) : ℕ :=
  ((Finset.range r).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0)).card

lemma zeroCount_zero (m : ℕ) : zeroCount m 0 = 0 := by simp [zeroCount]

lemma zeroCount_succ (m r : ℕ) :
    zeroCount m (r + 1) = zeroCount m r + if ((m - 1) / 2 ^ r) % 2 = 0 then 1 else 0 := by
  unfold zeroCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma card_zero_bits_eq {p k : ℕ} (hp : Odd p) (hk : 2 ≤ k) :
    ((Finset.range k).filter (fun t ↦ ((2 * p) / 2 ^ t) % 2 = 0)).card = zeroCount (2 * p) k := by
  have hbit0_m : (2 * p) % 2 = 0 := by omega
  have hbit1_m : ((2 * p) / 2) % 2 = 1 := by obtain ⟨s, rfl⟩ := hp; omega
  have hbit0_M : (2 * p - 1) % 2 = 1 := by obtain ⟨s, rfl⟩ := hp; omega
  have hbit1_M : ((2 * p - 1) / 2) % 2 = 0 := by obtain ⟨s, rfl⟩ := hp; omega
  set S1 := (Finset.range k).filter (fun t ↦ ((2 * p) / 2 ^ t) % 2 = 0)
  set S2 := (Finset.range k).filter (fun t ↦ ((2 * p - 1) / 2 ^ t) % 2 = 0)
  have h0_in : 0 ∈ S1 := by simp [S1, hbit0_m]; omega
  have h1_in : 1 ∈ S2 := by simp [S2, hbit1_M]; omega
  have herase : S1.erase 0 = S2.erase 1 := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, S1, S2]
    constructor
    · rintro ⟨ht0, htk, hmt⟩
      have ht1 : t ≠ 1 := by rintro rfl; simp at hmt; omega
      exact ⟨ht1, htk, by rw [odd_two_mul_pred_div hp (by omega)]; exact hmt⟩
    · rintro ⟨ht1, htk, hMt⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp [hbit0_M] at hMt
      exact ⟨ht0, htk, by rw [← odd_two_mul_pred_div hp (by omega)]; exact hMt⟩
  have hce : (S1.erase 0).card = (S2.erase 1).card := congrArg Finset.card herase
  have hc1 := Finset.card_erase_add_one h0_in
  have hc2 := Finset.card_erase_add_one h1_in
  unfold zeroCount
  change S1.card = S2.card
  omega

/-- For `m = 2 * p` with `p` odd, the exponent in Rowland's sum at every 1-bit `i` of `m`
equals `zeroCount m i`. -/
lemma rowland_exp_eq_zeroCount {p i : ℕ} (hp : Odd p) (hi : ((2 * p) / 2 ^ i) % 2 = 1) :
    binZeros ((2 * p) % 2 ^ (i + 1)) - (if i = 1 then 1 else 0) = zeroCount (2 * p) i := by
  set m := 2 * p
  have hbit0_m : m % 2 = 0 := by omega
  have hbit0_M : (m - 1) % 2 = 1 := by obtain ⟨s, rfl⟩ := hp; omega
  have hi0 : i ≠ 0 := by rintro rfl; simp [hbit0_m] at hi
  set r := m % 2 ^ (i + 1)
  have hr_ge : 2 ^ i ≤ r := by
    have h1 : r / 2 ^ i = 1 := by rw [mod_two_pow_succ_div, hi]
    by_contra hlt
    rw [Nat.div_eq_of_lt (by omega)] at h1
    omega
  have hr_lt : r < 2 ^ (i + 1) := Nat.mod_lt _ (pow_pos (by decide) _)
  have hr_ne : r ≠ 0 := by
    have : 0 < 2 ^ i := pow_pos (by decide) _
    omega
  have hlog_r : Nat.log 2 r = i := Nat.log_eq_of_pow_le_of_lt_pow hr_ge hr_lt
  rw [binZeros_eq_card_filter hr_ne, hlog_r]
  have hr_bit : ∀ t ≤ i, (r / 2 ^ t) % 2 = (m / 2 ^ t) % 2 := by
    intro t ht
    have hdvd : 2 ^ (t + 1) ∣ 2 ^ (i + 1) := Nat.pow_dvd_pow 2 (by omega)
    have h1 : r % 2 ^ (t + 1) = m % 2 ^ (t + 1) := Nat.mod_mod_of_dvd m hdvd
    rw [← mod_two_pow_succ_div r t, ← mod_two_pow_succ_div m t, h1]
  have hcard_r : ((Finset.range (i + 1)).filter (fun t ↦ (r / 2 ^ t) % 2 = 0)).card =
      ((Finset.range i).filter (fun t ↦ (m / 2 ^ t) % 2 = 0)).card := by
    rw [Finset.range_add_one, Finset.filter_insert]
    have hri : (r / 2 ^ i) % 2 = 1 := by rw [hr_bit i le_rfl, hi]
    rw [ite_eq_right (by omega)]
    congr 1
    refine Finset.filter_congr fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    rw [hr_bit t (by omega)]
  rw [hcard_r]
  rcases eq_or_ne i 1 with rfl | hi1
  · have hS1 : ((Finset.range 1).filter (fun t ↦ (m / 2 ^ t) % 2 = 0)).card = 1 := by
      have : (Finset.range 1).filter (fun t ↦ (m / 2 ^ t) % 2 = 0) = {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.lt_one_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; simpa using hbit0_m⟩⟩
      rw [this]; simp
    have hZ1 : zeroCount m 1 = 0 := by
      unfold zeroCount
      have : (Finset.range 1).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          Nat.lt_one_iff, not_and]
        rintro rfl; simp [hbit0_M]
      rw [this]; simp
    rw [hS1, hZ1]; simp
  · rw [ite_eq_right hi1, Nat.sub_zero]
    exact card_zero_bits_eq hp (by omega)

/-- The telescoping key identity: for `m = 2 * p` (`p` odd) and any `R ≥ 2`,
`∑_{1 ≤ r < R, bit_r(m) = 1} 2 ^ (r - zeroCount m r) = 2 ^ (R - zeroCount m R)`. -/
lemma telescope_two_pow {p : ℕ} (hp : Odd p) (R : ℕ) (hR : 2 ≤ R) :
    ∑ r ∈ (Finset.range R).filter (fun r ↦ 1 ≤ r ∧ ((2 * p) / 2 ^ r) % 2 = 1),
      2 ^ (r - zeroCount (2 * p) r) = 2 ^ (R - zeroCount (2 * p) R) := by
  set m := 2 * p
  have hbit0_M : (m - 1) % 2 = 1 := by obtain ⟨s, rfl⟩ := hp; omega
  have hbit1_M : ((m - 1) / 2) % 2 = 0 := by obtain ⟨s, rfl⟩ := hp; omega
  have hbit1_m : (m / 2) % 2 = 1 := by obtain ⟨s, rfl⟩ := hp; omega
  have hzc_le : ∀ r, zeroCount m r ≤ r := fun r ↦ by
    unfold zeroCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  induction R, hR using Nat.le_induction with
  | base =>
    have hset : (Finset.range 2).filter (fun r ↦ 1 ≤ r ∧ (m / 2 ^ r) % 2 = 1) = {1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, h1, _⟩; omega
      · rintro rfl; exact ⟨by decide, le_rfl, by simpa using hbit1_m⟩
    rw [hset, Finset.sum_singleton]
    have hz1 : zeroCount m 1 = 0 := by
      unfold zeroCount
      have : (Finset.range 1).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          Nat.lt_one_iff, not_and]
        rintro rfl; simp [hbit0_M]
      rw [this]; simp
    have hz2 : zeroCount m 2 = 1 := by
      rw [zeroCount_succ, hz1, pow_one, hbit1_M]; simp
    rw [hz1, hz2]
  | succ R hR ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hzc_succ := zeroCount_succ m R
    rw [odd_two_mul_pred_div hp hR] at hzc_succ
    have hlt2 : (m / 2 ^ R) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hleR := hzc_le R
    by_cases hbit : (m / 2 ^ R) % 2 = 1
    · rw [ite_eq_left (⟨by omega, hbit⟩ : 1 ≤ R ∧ (m / 2 ^ R) % 2 = 1),
        Finset.sum_insert (by simp), ih]
      have hne0 : (2 * p / 2 ^ R) % 2 ≠ 0 := by change (m / 2 ^ R) % 2 ≠ 0; omega
      rw [ite_eq_right hne0, add_zero] at hzc_succ
      rw [hzc_succ, show R + 1 - zeroCount m R = (R - zeroCount m R) + 1 by omega, pow_succ]
      ring
    · rw [ite_eq_right (by tauto), ih]
      have h0 : (m / 2 ^ R) % 2 = 0 := by omega
      rw [ite_eq_left h0] at hzc_succ
      rw [hzc_succ, show R + 1 - (zeroCount m R + 1) = R - zeroCount m R by omega]

/-- The bit-spread map placing the `k`-th binary digit of `j` into the `k`-th zero-bit
position of `m - 1` (within `{0, ..., log₂ m}`). -/
def bitSpread (m j : ℕ) : ℕ :=
  ∑ r ∈ (Finset.range (Nat.log 2 m + 1)).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0),
    ((j / 2 ^ zeroCount m r) % 2) * 2 ^ r

/-- Helper: extracting the `i`-th bit of a sum `∑ r ∈ S, f r * 2 ^ r` with `f r ≤ 1`. -/
lemma sum_two_pow_bit (S : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) (hf : ∀ r ∈ S, f r ≤ 1) :
    ((∑ r ∈ S, f r * 2 ^ r) / 2 ^ i) % 2 = if i ∈ S then f i else 0 := by
  have hsplit : ∑ r ∈ S, f r * 2 ^ r =
      (∑ r ∈ S.filter (· < i), f r * 2 ^ r) +
      (if i ∈ S then f i * 2 ^ i else 0) +
      2 ^ (i + 1) * (∑ r ∈ S.filter (i < ·), f r * 2 ^ (r - (i + 1))) := by
    have h1 : ∑ r ∈ S, f r * 2 ^ r =
        (∑ r ∈ S.filter (· < i), f r * 2 ^ r) + ∑ r ∈ S.filter (i ≤ ·), f r * 2 ^ r := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· < i)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp [not_lt]
    rw [h1, add_assoc]
    congr 1
    have h2 : ∑ r ∈ S.filter (i ≤ ·), f r * 2 ^ r =
        (if i ∈ S then f i * 2 ^ i else 0) + ∑ r ∈ S.filter (i < ·), f r * 2 ^ r := by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        have heq : S.filter (i ≤ ·) = insert i (S.filter (i < ·)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hr, hle⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hr, hlt⟩
          · rintro (rfl | ⟨hr, hlt⟩)
            · exact ⟨hi, le_rfl⟩
            · exact ⟨hr, hlt.le⟩
        rw [heq, Finset.sum_insert (by simp)]
      · rw [ite_eq_right hi, zero_add]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hr, hle⟩; exact ⟨hr, lt_of_le_of_ne hle (fun h ↦ hi (h ▸ hr))⟩
        · rintro ⟨hr, hlt⟩; exact ⟨hr, hlt.le⟩
    rw [h2]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri : i + 1 ≤ r := (Finset.mem_filter.mp hr).2
    calc f r * 2 ^ r = f r * (2 ^ (i + 1) * 2 ^ (r - (i + 1))) := by
          rw [← pow_add, Nat.add_sub_of_le hri]
      _ = 2 ^ (i + 1) * (f r * 2 ^ (r - (i + 1))) := by ring
  have hlow : ∑ r ∈ S.filter (· < i), f r * 2 ^ r < 2 ^ i := by
    have hle : ∑ r ∈ S.filter (· < i), f r * 2 ^ r ≤ ∑ k ∈ Finset.range i, 2 ^ k := by
      calc _ ≤ ∑ r ∈ S.filter (· < i), 2 ^ r := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            simpa using Nat.mul_le_mul_right (2 ^ r) (hf r (Finset.mem_filter.mp hr).1)
        _ ≤ ∑ k ∈ Finset.range i, 2 ^ k := by
            refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    exact hle.trans_lt (sum_two_pow_lt i)
  rw [hsplit, show 2 ^ (i + 1) * (∑ r ∈ S.filter (i < ·), f r * 2 ^ (r - (i + 1))) =
      2 ^ i * (2 * ∑ r ∈ S.filter (i < ·), f r * 2 ^ (r - (i + 1))) by rw [pow_succ]; ring]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ite_eq_left hi,
      show (∑ r ∈ S.filter (· < i), f r * 2 ^ r) + f i * 2 ^ i +
        2 ^ i * (2 * ∑ r ∈ S.filter (i < ·), f r * 2 ^ (r - (i + 1))) =
        (∑ r ∈ S.filter (· < i), f r * 2 ^ r) +
        2 ^ i * (f i + 2 * ∑ r ∈ S.filter (i < ·), f r * 2 ^ (r - (i + 1))) by ring,
      Nat.add_mul_div_left _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hf i hi; omega)]
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero,
      Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
      Nat.div_eq_of_lt hlow, zero_add, Nat.mul_mod_right]

/-- `zeroCount m` is strictly increasing (hence injective) on the zero-bit set of `m - 1`. -/
lemma zeroCount_injOn (m L : ℕ) :
    Set.InjOn (zeroCount m)
      (((Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)) : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : insert a ((Finset.range a).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0)) ⊆
        (Finset.range b).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with rfl | ⟨hta, ht0⟩
      · exact ⟨hlt, ha'.2⟩
      · exact ⟨hta.trans hlt, ht0⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at hcard
    unfold zeroCount at hab; omega
  · have hsub : insert b ((Finset.range b).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0)) ⊆
        (Finset.range a).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with rfl | ⟨htb, ht0⟩
      · exact ⟨hgt, hb'.2⟩
      · exact ⟨htb.trans hgt, ht0⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp)] at hcard
    unfold zeroCount at hab; omega

lemma zeroCount_lt_card {m L r : ℕ}
    (hr : r ∈ (Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)) :
    zeroCount m r < ((Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)).card := by
  have hr' := Finset.mem_filter.mp hr
  have hrL : r < L := Finset.mem_range.mp hr'.1
  unfold zeroCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
  · have ht' := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp ht'.1).trans hrL), ht'.2⟩
  · have : r ∈ (Finset.range r).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) := heq ▸ hr
    simp at this

/-- **Exact identity in `ℕ`**: Rowland's truncated-shift sum equals `bitSpread (2 * p) j`
for every odd `p` and every `j < 2 ^ binZeros (2 * p)`. -/
theorem rowlandSum_eq_bitSpread {p j : ℕ} (hp : Odd p) (hj : j < 2 ^ binZeros (2 * p)) :
    rowlandSum (2 * p) j = bitSpread (2 * p) j := by
  set m := 2 * p
  set L := Nat.log 2 m + 1
  set Z := (Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)
  have hp1 : 1 ≤ p := by obtain ⟨k, rfl⟩ := hp; omega
  have hm_ne : m ≠ 0 := by omega
  have hbit0_m : m % 2 = 0 := by omega
  have hbit1_m : (m / 2) % 2 = 1 := by obtain ⟨k, rfl⟩ := hp; omega
  have hbit0_M : (m - 1) % 2 = 1 := by omega
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hZcard : Z.card = binZeros m := by
    rw [binZeros_eq_card_filter hm_ne]
    exact (card_zero_bits_eq hp hL2).symm
  -- Rewrite rowlandSum using zeroCount
  have hsum1 : rowlandSum m j =
      ∑ i ∈ (Finset.range L).filter (fun i ↦ 1 ≤ i ∧ (m / 2 ^ i) % 2 = 1),
        (j / 2 ^ zeroCount m i) * 2 ^ i := by
    unfold rowlandSum
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range L)
      (fun i ↦ 1 ≤ i ∧ (m / 2 ^ i) % 2 = 1)]
    have hzero : ∑ i ∈ (Finset.range L).filter (fun i ↦ ¬(1 ≤ i ∧ (m / 2 ^ i) % 2 = 1)),
        (j / 2 ^ (binZeros (m % 2 ^ (i + 1)) - if i = 1 then 1 else 0)) * ((m / 2 ^ i) % 2) *
          2 ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter] at hi
      have hm0 : (m / 2 ^ i) % 2 = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa using hbit0_m
        · have := Nat.mod_lt (m / 2 ^ i) (show 0 < 2 by decide)
          omega
      simp [hm0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    rw [rowland_exp_eq_zeroCount hp hi.2.2, hi.2.2, mul_one]
  have hinj : Set.InjOn (zeroCount m) (Z : Set ℕ) := zeroCount_injOn m L
  have himg : Z.image (zeroCount m) = Finset.range Z.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (zeroCount_lt_card hr)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  -- Binary expansion of j / 2 ^ e for any e
  have hdiv_exp : ∀ e : ℕ, j / 2 ^ e =
      ∑ r ∈ Z, if e ≤ zeroCount m r then
        ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - e) else 0 := by
    intro e
    have hbin : ∀ N (x : ℕ), x < 2 ^ N → x = ∑ k ∈ Finset.range N, ((x / 2 ^ k) % 2) * 2 ^ k := by
      intro N
      induction N with
      | zero => intro x hx; simp; omega
      | succ N ih =>
        intro x hx
        have hx2 : x / 2 < 2 ^ N := by rw [pow_succ'] at hx; omega
        have hrec := ih (x / 2) hx2
        rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
        have hmul : ∑ k ∈ Finset.range N, ((x / 2 ^ (k + 1)) % 2) * 2 ^ (k + 1) = 2 * (x / 2) := by
          rw [hrec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          ring
        rw [hmul]
        have := Nat.div_add_mod x 2
        omega
    have hjZ : j < 2 ^ Z.card := by rwa [hZcard]
    have hj_eq : j = ∑ r ∈ Z, ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r := by
      conv_lhs => rw [hbin Z.card j hjZ, ← himg]
      rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    have hsplit : j = (∑ r ∈ Z.filter (fun r ↦ zeroCount m r < e),
        ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r) +
        2 ^ e * (∑ r ∈ Z.filter (fun r ↦ e ≤ zeroCount m r),
        ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - e)) := by
      conv_lhs => rw [hj_eq, ← Finset.sum_filter_add_sum_filter_not Z (fun r ↦ zeroCount m r < e)]
      congr 1
      rw [Finset.mul_sum]
      have hflt : Z.filter (fun r ↦ ¬ zeroCount m r < e) =
          Z.filter (fun r ↦ e ≤ zeroCount m r) := by
        ext r; simp [not_lt]
      rw [hflt]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : e ≤ zeroCount m r := (Finset.mem_filter.mp hr).2
      calc ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r
          = ((j / 2 ^ zeroCount m r) % 2) * (2 ^ e * 2 ^ (zeroCount m r - e)) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
        _ = 2 ^ e * (((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - e)) := by ring
    have hlow : ∑ r ∈ Z.filter (fun r ↦ zeroCount m r < e),
        ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r < 2 ^ e := by
      have hle : ∑ r ∈ Z.filter (fun r ↦ zeroCount m r < e),
          ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r ≤
          ∑ k ∈ Finset.range e, 2 ^ k := by
        calc _ ≤ ∑ r ∈ Z.filter (fun r ↦ zeroCount m r < e), 2 ^ zeroCount m r := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              simpa using Nat.mul_le_mul_right (2 ^ zeroCount m r)
                (show (j / 2 ^ zeroCount m r) % 2 ≤ 1 by omega)
          _ = ∑ k ∈ (Z.filter (fun r ↦ zeroCount m r < e)).image (zeroCount m), 2 ^ k := by
              symm
              refine Finset.sum_image (f := fun k ↦ 2 ^ k) ?_
              intro a ha b hb hab
              exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
          _ ≤ ∑ k ∈ Finset.range e, 2 ^ k := by
              refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      exact hle.trans_lt (sum_two_pow_lt e)
    conv_lhs => rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
      Nat.div_eq_of_lt hlow, zero_add]
    rw [Finset.sum_filter]
  -- Swap double sum and apply telescope_two_pow
  rw [hsum1]
  set Ones := (Finset.range L).filter (fun i ↦ 1 ≤ i ∧ (m / 2 ^ i) % 2 = 1)
  calc ∑ i ∈ Ones, (j / 2 ^ zeroCount m i) * 2 ^ i
      = ∑ i ∈ Ones, ∑ r ∈ Z,
          (if zeroCount m i ≤ zeroCount m r then
            ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i
          else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiv_exp (zeroCount m i), Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    _ = ∑ r ∈ Z, ∑ i ∈ Ones,
          (if zeroCount m i ≤ zeroCount m r then
            ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i
          else 0) := Finset.sum_comm
    _ = ∑ r ∈ Z, ((j / 2 ^ zeroCount m r) % 2) * 2 ^ r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrL : r < L := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr0 : ((m - 1) / 2 ^ r) % 2 = 0 := (Finset.mem_filter.mp hr).2
        have hr_ne0 : r ≠ 0 := by rintro rfl; simp [hbit0_M] at hr0
        have hinner : ∑ i ∈ Ones,
            (if zeroCount m i ≤ zeroCount m r then
              ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i
            else 0) =
            ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r *
              ∑ i ∈ Ones.filter (fun i ↦ zeroCount m i ≤ zeroCount m r),
                2 ^ (i - zeroCount m i) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hle : zeroCount m i ≤ zeroCount m r := (Finset.mem_filter.mp hi).2
          have hzi_le_i : zeroCount m i ≤ i := by
            unfold zeroCount; exact (Finset.card_filter_le _ _).trans (by simp)
          have hpow : 2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i =
              2 ^ zeroCount m r * 2 ^ (i - zeroCount m i) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc ((j / 2 ^ zeroCount m r) % 2) * 2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i
              = ((j / 2 ^ zeroCount m r) % 2) * (2 ^ (zeroCount m r - zeroCount m i) * 2 ^ i) := by
                ring
            _ = ((j / 2 ^ zeroCount m r) % 2) * (2 ^ zeroCount m r * 2 ^ (i - zeroCount m i)) := by
                rw [hpow]
            _ = ((j / 2 ^ zeroCount m r) % 2) * 2 ^ zeroCount m r * 2 ^ (i - zeroCount m i) := by
                ring
        rw [hinner]
        have hzc_mono : ∀ a b, a ≤ b → zeroCount m a ≤ zeroCount m b := by
          intro a b hab
          unfold zeroCount
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
        have hzc_gt : ∀ i, r < i → zeroCount m r < zeroCount m i := by
          intro i hi
          have h1 : zeroCount m r + 1 = zeroCount m (r + 1) := by
            rw [zeroCount_succ, ite_eq_left hr0]
          have h2 : zeroCount m (r + 1) ≤ zeroCount m i := hzc_mono _ _ hi
          omega
        rcases eq_or_ne r 1 with rfl | hr1
        · have hset : Ones.filter (fun i ↦ zeroCount m i ≤ zeroCount m 1) = {1} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Ones]
            constructor
            · rintro ⟨⟨_, hi1, _⟩, hle⟩
              by_contra hne
              have := hzc_gt i (by omega)
              omega
            · rintro rfl
              exact ⟨⟨by omega, le_rfl, by simpa using hbit1_m⟩, le_rfl⟩
          have hz1 : zeroCount m 1 = 0 := by
            unfold zeroCount
            have : (Finset.range 1).filter (fun t ↦ ((m - 1) / 2 ^ t) % 2 = 0) = ∅ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
                Nat.lt_one_iff, not_and]
              rintro rfl; simp [hbit0_M]
            rw [this]; simp
          rw [hset, Finset.sum_singleton, hz1]
          ring
        · have hr2 : 2 ≤ r := by omega
          have hbit_r_m : (m / 2 ^ r) % 2 = 0 := by
            rwa [← odd_two_mul_pred_div hp hr2]
          have hset : Ones.filter (fun i ↦ zeroCount m i ≤ zeroCount m r) =
              (Finset.range r).filter (fun i ↦ 1 ≤ i ∧ (m / 2 ^ i) % 2 = 1) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Ones]
            constructor
            · rintro ⟨⟨_, hi1, hmi⟩, hle⟩
              refine ⟨?_, hi1, hmi⟩
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
              · omega
              · have := hzc_gt i hgt; omega
            · rintro ⟨hir, hi1, hmi⟩
              exact ⟨⟨hir.trans hrL, hi1, hmi⟩, hzc_mono i r hir.le⟩
          rw [hset, telescope_two_pow hp r hr2]
          have hzr_le : zeroCount m r ≤ r := by
            unfold zeroCount; exact (Finset.card_filter_le _ _).trans (by simp)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hzr_le]

/-- Bit-spread ranges over all numbers `< 2 ^ L` whose 1-bits are disjoint from `2 * p - 1`. -/
lemma bitSpread_iff {p t : ℕ} (hp : Odd p) (ht : t < 2 ^ (Nat.log 2 (2 * p) + 1)) :
    (∃ j < 2 ^ binZeros (2 * p), bitSpread (2 * p) j = t) ↔ t &&& (2 * p - 1) = 0 := by
  set m := 2 * p
  set L := Nat.log 2 m + 1
  set Z := (Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)
  have hp1 : 1 ≤ p := by obtain ⟨k, rfl⟩ := hp; omega
  have hm_ne : m ≠ 0 := by omega
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hZcard : Z.card = binZeros m := by
    rw [binZeros_eq_card_filter hm_ne]
    exact (card_zero_bits_eq hp hL2).symm
  constructor
  · rintro ⟨j, -, rfl⟩
    rw [Nat.eq_iff_testBit_eq]
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff,
      testBit_eq_false_iff, testBit_eq_false_iff]
    rw [bitSpread, sum_two_pow_bit Z _ i (fun r _ ↦ by omega)]
    by_cases hi : i ∈ Z
    · right
      exact (Finset.mem_filter.mp hi).2
    · left
      rw [ite_eq_right hi]
  · intro htand
    set j := ∑ r ∈ Z, ((t / 2 ^ r) % 2) * 2 ^ zeroCount m r
    have hinj : Set.InjOn (zeroCount m) (Z : Set ℕ) := zeroCount_injOn m L
    have hj_lt : j < 2 ^ binZeros m := by
      rw [← hZcard]
      have hle : j ≤ ∑ k ∈ Finset.range Z.card, 2 ^ k := by
        calc j ≤ ∑ r ∈ Z, 2 ^ zeroCount m r := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              simpa using Nat.mul_le_mul_right (2 ^ zeroCount m r)
                (show (t / 2 ^ r) % 2 ≤ 1 by omega)
          _ = ∑ k ∈ Z.image (zeroCount m), 2 ^ k :=
              (Finset.sum_image (f := fun k ↦ 2 ^ k) hinj).symm
          _ ≤ ∑ k ∈ Finset.range Z.card, 2 ^ k := by
              refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (zeroCount_lt_card hr)
      exact hle.trans_lt (sum_two_pow_lt Z.card)
    refine ⟨j, hj_lt, ?_⟩
    rw [Nat.eq_iff_testBit_eq]
    intro i
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rw [bitSpread, sum_two_pow_bit Z _ i (fun r _ ↦ by omega)]
    by_cases hi : i ∈ Z
    · rw [ite_eq_left hi]
      have hj_img : j = ∑ k ∈ Z.image (zeroCount m),
          (if h : ∃ r ∈ Z, zeroCount m r = k then (t / 2 ^ h.choose) % 2 else 0) * 2 ^ k := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hex : ∃ r' ∈ Z, zeroCount m r' = zeroCount m r := ⟨r, hr, rfl⟩
        rw [dite_eq_left hex]
        have hch : hex.choose = r := hinj hex.choose_spec.1 hr hex.choose_spec.2
        rw [hch]
      rw [hj_img, sum_two_pow_bit (Z.image (zeroCount m)) _ (zeroCount m i)
        (fun k _ ↦ by split_ifs <;> omega)]
      rw [ite_eq_left (Finset.mem_image_of_mem _ hi)]
      have hex : ∃ r' ∈ Z, zeroCount m r' = zeroCount m i := ⟨i, hi, rfl⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = i := hinj hex.choose_spec.1 hi hex.choose_spec.2
      rw [hch]
    · rw [ite_eq_right hi]
      by_cases hiL : i < L
      · have hMi : ((m - 1) / 2 ^ i) % 2 = 1 := by
          have hlt2 := Nat.mod_lt ((m - 1) / 2 ^ i) (show 0 < 2 by decide)
          have : ((m - 1) / 2 ^ i) % 2 ≠ 0 := fun h0 ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, h0⟩)
          omega
        have hand := congrArg (fun x ↦ x.testBit i) htand
        rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff,
          testBit_eq_false_iff, testBit_eq_false_iff] at hand
        have ht0 : (t / 2 ^ i) % 2 = 0 := hand.resolve_right (by omega)
        rw [ht0]
      · have hdiv0 : t / 2 ^ i = 0 := by
          refine Nat.div_eq_of_lt (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hdiv0]

/-- **Rowland's Conjecture 2 (arXiv:1102.1464, Section 3).**
For any odd prime `p` and any `n ≥ 1`,
`(2 / n) * choose n (2 * p) - ((p + 1) * (n₁ - 1) / p) * δ_{p ∣ n}` is an odd integer
if and only if `n ≡ 2 * p + rowlandSum (2 * p) j [MOD 2 ^ (Nat.log 2 (2 * p) + 1)]`
for some `0 ≤ j < 2 ^ binZeros (2 * p)`, which in turn holds iff
`(n - 1) &&& (2 * p - 1) = 2 * p - 1`. -/
theorem rowland_conjecture_2 {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (∃ z : ℤ, Odd z ∧ rowlandExpr p n = z) ↔
      ∃ j < 2 ^ binZeros (2 * p),
        n ≡ 2 * p + rowlandSum (2 * p) j [MOD 2 ^ (Nat.log 2 (2 * p) + 1)] := by
  rw [rowlandExpr_odd_iff_choose_odd hp hp2 hn, odd_choose_iff_and]
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set m := 2 * p
  set L := Nat.log 2 m + 1
  have hm_pos : 0 < m := by have := hp.two_le; omega
  have hM_lt : m - 1 < 2 ^ L :=
    (Nat.sub_lt hm_pos one_pos).trans (Nat.lt_pow_succ_log_self (by decide) m)
  have hmod_and : (n - 1) &&& (m - 1) = m - 1 ↔ ((n - 1) % 2 ^ L) &&& (m - 1) = m - 1 := by
    rw [Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq]
    refine forall_congr' fun i ↦ ?_
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < L
    · simp [hi]
    · have hM0 : (m - 1).testBit i = false := by
        rw [testBit_eq_false_iff, Nat.div_eq_of_lt
          (hM_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hM0]
  rw [hmod_and]
  set a := (n - 1) % 2 ^ L
  have ha_lt : a < 2 ^ L := Nat.mod_lt _ (pow_pos (by decide) _)
  have hchar : a &&& (m - 1) = m - 1 ↔ ∃ t < 2 ^ L, t &&& (m - 1) = 0 ∧ n ≡ m + t [MOD 2 ^ L] := by
    constructor
    · intro hand
      have hsub_add : ∀ x y : ℕ, x &&& y = y → (x ^^^ y) &&& y = 0 ∧ (x ^^^ y) + y = x := by
        intro x y hxy
        have hdisj : (x ^^^ y) &&& y = 0 := by
          rw [Nat.eq_iff_testBit_eq]; intro i
          have hi := congrArg (fun z ↦ z.testBit i) hxy
          rw [Nat.testBit_and] at hi
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx, hy] at hi ⊢
        refine ⟨hdisj, ?_⟩
        have hor : (x ^^^ y) + y = (x ^^^ y) ||| y := add_eq_or_of_and_eq_zero _ _ hdisj
        rw [hor, Nat.eq_iff_testBit_eq]; intro i
        have hi := congrArg (fun z ↦ z.testBit i) hxy
        rw [Nat.testBit_and] at hi
        rw [Nat.testBit_or, Nat.testBit_xor]
        cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx, hy] at hi ⊢
      obtain ⟨hdisj, hsum⟩ := hsub_add a (m - 1) hand
      refine ⟨a ^^^ (m - 1), by omega, hdisj, ?_⟩
      have hmod1 : n ≡ a + 1 [MOD 2 ^ L] := by
        have h1 : n - 1 ≡ a [MOD 2 ^ L] := (Nat.mod_modEq (n - 1) (2 ^ L)).symm
        simpa [Nat.sub_add_cancel hn] using h1.add_right 1
      have hsum' : a + 1 = m + (a ^^^ (m - 1)) := by omega
      rwa [hsum'] at hmod1
    · rintro ⟨t, ht, hdisj, hcong⟩
      have hdisj_add : t + (m - 1) = t ||| (m - 1) := add_eq_or_of_and_eq_zero _ _ hdisj
      have hsum_lt : t + (m - 1) < 2 ^ L := by
        rw [hdisj_add]
        refine lt_two_pow_of_testBit_false L _ fun i hi ↦ ?_
        rw [Nat.testBit_or]
        have ht0 : t.testBit i = false := by
          rw [testBit_eq_false_iff, Nat.div_eq_of_lt
            (ht.trans_le (Nat.pow_le_pow_right (by decide) hi))]
        have hM0 : (m - 1).testBit i = false := by
          rw [testBit_eq_false_iff, Nat.div_eq_of_lt
            (hM_lt.trans_le (Nat.pow_le_pow_right (by decide) hi))]
        simp [ht0, hM0]
      have ha_eq : a = t + (m - 1) := by
        have h1 : (n - 1) + 1 ≡ (t + (m - 1)) + 1 [MOD 2 ^ L] := by
          have : (t + (m - 1)) + 1 = m + t := by omega
          rw [Nat.sub_add_cancel hn, this]; exact hcong
        have h2 : n - 1 ≡ t + (m - 1) [MOD 2 ^ L] := Nat.ModEq.add_right_cancel' 1 h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hsum_lt] at h2
        exact h2
      rw [ha_eq, hdisj_add, Nat.eq_iff_testBit_eq]
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases t.testBit i <;> cases (m - 1).testBit i <;> rfl
  rw [hchar]
  constructor
  · rintro ⟨t, ht, hdisj, hcong⟩
    obtain ⟨j, hj, hbj⟩ := (bitSpread_iff hp_odd ht).mpr hdisj
    refine ⟨j, hj, ?_⟩
    rwa [rowlandSum_eq_bitSpread hp_odd hj, hbj]
  · rintro ⟨j, hj, hcong⟩
    rw [rowlandSum_eq_bitSpread hp_odd hj] at hcong
    have hlt : bitSpread m j < 2 ^ L := by
      set Z := (Finset.range L).filter (fun r ↦ ((m - 1) / 2 ^ r) % 2 = 0)
      have hle : bitSpread m j ≤ ∑ k ∈ Finset.range L, 2 ^ k := by
        calc bitSpread m j ≤ ∑ r ∈ Z, 2 ^ r := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              simpa using Nat.mul_le_mul_right (2 ^ r)
                (show (j / 2 ^ zeroCount m r) % 2 ≤ 1 by omega)
          _ ≤ ∑ k ∈ Finset.range L, 2 ^ k := by
              refine Finset.sum_le_sum_of_subset fun r hr ↦ (Finset.mem_filter.mp hr).1
      exact hle.trans_lt (sum_two_pow_lt L)
    have hdisj : bitSpread m j &&& (m - 1) = 0 := (bitSpread_iff hp_odd hlt).mp ⟨j, hj, rfl⟩
    exact ⟨bitSpread m j, hlt, hdisj, hcong⟩

/-- Rowland's displayed consequence for `Int.fract (choose n (2 * p) / n)`. -/
theorem rowland_fract_2p {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    Int.fract ((n.choose (2 * p) : ℚ) / n) =
      Int.fract ((if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / (2 * p) else 0) +
        if (n - 1) &&& (2 * p - 1) = 2 * p - 1 then (1 : ℚ) / 2 else 0) := by
  have hodd :=
    (rowlandExpr_odd_iff_choose_odd hp hp2 hn).trans (odd_choose_iff_and (n - 1) (2 * p - 1))
  obtain ⟨z, hz⟩ := dvd_rowland_num hp hn
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hexpr : rowlandExpr p n = (z : ℚ) := by
    rw [rowlandExpr_eq_choose_pred hp hn]
    have hzQ : (((n - 1).choose (2 * p - 1) : ℚ) -
        if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) else 0) =
        (p : ℚ) * (z : ℚ) := by
      split_ifs at hz ⊢ <;> exact_mod_cast hz
    rw [hzQ, mul_div_cancel_left₀ _ hp0]
  have hrel : (n.choose (2 * p) : ℚ) / n =
      (if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / (2 * p) else 0) +
        (z : ℚ) / 2 := by
    have h1 : rowlandExpr p n = 2 * ((n.choose (2 * p) : ℚ) / n) -
        (if p ∣ n then ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / p else 0) := by
      unfold rowlandExpr; ring
    rw [hexpr] at h1
    split_ifs at h1 ⊢
    · have : ((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / p =
          2 * (((p + 1 : ℤ) * ((n / p % p : ℤ) - 1) : ℚ) / (2 * p)) := by ring
      linarith
    · linarith
  rw [hrel]
  by_cases hcond : (n - 1) &&& (2 * p - 1) = 2 * p - 1
  · rw [ite_eq_left hcond]
    obtain ⟨w, hw, hweq⟩ := hodd.mpr hcond
    have hzw : z = w := by exact_mod_cast hexpr.symm.trans hweq
    rw [← hzw] at hw
    obtain ⟨k, rfl⟩ := hw
    refine fract_eq_of_sub_eq_int (z := k) ?_
    push_cast; ring
  · rw [ite_eq_right hcond, add_zero]
    have hne : ¬ Odd z := fun hzo ↦ hcond (hodd.mp ⟨z, hzo, hexpr⟩)
    rw [Int.not_odd_iff_even] at hne
    obtain ⟨k, rfl⟩ := hne
    refine fract_eq_of_sub_eq_int (z := k) ?_
    push_cast; ring


/-! ### Part 3: Periodicity and exact density of `n ∣ choose n m` for squarefree `m` -/

/-- The period `∏ p ∈ m.primeFactors, p ^ (Nat.log p (m - 1) + 1)` for squarefree `m ≥ 1`. -/
def sfPeriod (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (Nat.log p (m - 1) + 1)

lemma sfPeriod_pos (m : ℕ) : 0 < sfPeriod m := by
  unfold sfPeriod
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Divisibility equivalence: for `n ≥ 1` and `m ≥ 1`,
`n ∣ choose n m ↔ m ∣ choose (n - 1) (m - 1)`. -/
lemma dvd_choose_iff_pred {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    n ∣ n.choose m ↔ m ∣ (n - 1).choose (m - 1) := by
  have hnat : n * (n - 1).choose (m - 1) = n.choose m * m := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa [Nat.succ_eq_add_one] using Nat.add_one_mul_choose_eq n' m'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : n * (n - 1).choose (m - 1) = n * (m * k) := by
      rw [hnat, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : n.choose m * m = (n * k) * m := by
      rw [← hnat, hk]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

/-- Lucas's theorem in digit form: for prime `p` and `k < p ^ L`, `choose a k` modulo `p`
depends only on `a % p ^ L`, and `¬ p ∣ choose a k` iff every base-`p` digit of `k` is `≤`
the corresponding base-`p` digit of `a`. -/
lemma choose_modEq_mod_pow {p a k L : ℕ} (hp : p.Prime) (hk : k < p ^ L) :
    a.choose k ≡ (a % p ^ L).choose k [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := a) (k := k) (p := p) L
  have h2 := Choose.choose_modEq_choose_mul_prod_range_choose (n := a % p ^ L) (k := k) (p := p) L
  rw [Nat.div_eq_of_lt hk, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1 h2
  have h1' : a.choose k ≡ ∏ i ∈ Finset.range L, (a / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]; exact mod_cast h1
  have h2' : (a % p ^ L).choose k ≡
      ∏ i ∈ Finset.range L, ((a % p ^ L) / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]; exact mod_cast h2
  have hprod : ∏ i ∈ Finset.range L, (a / p ^ i % p).choose (k / p ^ i % p) =
      ∏ i ∈ Finset.range L, ((a % p ^ L) / p ^ i % p).choose (k / p ^ i % p) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hdvd : p ^ (i + 1) ∣ p ^ L := Nat.pow_dvd_pow p (by omega)
    have hmod_eq : (a % p ^ L) % p ^ (i + 1) = a % p ^ (i + 1) := Nat.mod_mod_of_dvd a hdvd
    have hdig : ∀ x : ℕ, (x % p ^ (i + 1)) / p ^ i = (x / p ^ i) % p := by
      intro x
      have hpos : 0 < p ^ i := pow_pos hp.pos _
      have hdiv : x = p ^ (i + 1) * (x / p ^ (i + 1)) + x % p ^ (i + 1) :=
        (Nat.div_add_mod _ _).symm
      have hmul : p ^ (i + 1) * (x / p ^ (i + 1)) = p ^ i * (p * (x / p ^ (i + 1))) := by
        rw [pow_succ]; ring
      have hx : x / p ^ i = p * (x / p ^ (i + 1)) + (x % p ^ (i + 1)) / p ^ i := by
        conv_lhs => rw [hdiv, hmul, Nat.mul_add_div hpos]
      have hlt : (x % p ^ (i + 1)) / p ^ i < p := by
        rw [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
        exact Nat.mod_lt x (pow_pos hp.pos _)
      rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [← hdig a, ← hdig (a % p ^ L), hmod_eq]
  exact h1'.trans (hprod ▸ h2'.symm)

lemma not_prime_dvd_choose_iff {p a k L : ℕ} (hp : p.Prime) (hk : k < p ^ L) :
    ¬ p ∣ a.choose k ↔ ∀ i < L, (k / p ^ i) % p ≤ (a / p ^ i) % p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := a) (k := k) (p := p) L
  rw [Nat.div_eq_of_lt hk, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
  have h1' : a.choose k ≡ ∏ i ∈ Finset.range L, (a / p ^ i % p).choose (k / p ^ i % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]; exact mod_cast h1
  have hdvd_iff : p ∣ a.choose k ↔
      p ∣ ∏ i ∈ Finset.range L, (a / p ^ i % p).choose (k / p ^ i % p) := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h1'.symm.trans h, fun h ↦ h1'.trans h⟩
  have hdvd_prod : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ,
      p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      simp [Finset.mem_insert]
  rw [hdvd_iff, hdvd_prod]
  simp only [Finset.mem_range, not_exists, not_and]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  have ha_lt : a / p ^ i % p < p := Nat.mod_lt _ hp.pos
  have hk_lt : k / p ^ i % p < p := Nat.mod_lt _ hp.pos
  constructor
  · intro hnd
    by_contra hlt
    exact hnd (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _)
  · intro hle hdvd
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    have hfac : p ∣ (a / p ^ i % p).factorial := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hfac_nd : ∀ t < p, ¬ p ∣ t.factorial := by
      intro t
      induction t with
      | zero => intro _; exact hp.not_dvd_one
      | succ t iht =>
        intro ht hd
        rw [Nat.factorial_succ, hp.dvd_mul] at hd
        rcases hd with h1 | h2
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos t) h1) (by omega)
        · exact iht (by omega) h2
    exact hfac_nd _ ha_lt hfac

/-- **Theorem (Periodicity for squarefree `m`).** For any squarefree `m ≥ 1` and any `n ≥ 1`,
`Int.fract (choose (n + sfPeriod m) m / (n + sfPeriod m)) = Int.fract (choose n m / n)` and
`(n + sfPeriod m) ∣ choose (n + sfPeriod m) m ↔ n ∣ choose n m`. -/
theorem fract_choose_div_periodic {m n : ℕ} (hm : Squarefree m) (hm1 : 1 ≤ m) (hn : 1 ≤ n) :
    Int.fract (((n + sfPeriod m).choose m : ℚ) / (n + sfPeriod m)) =
      Int.fract ((n.choose m : ℚ) / n) := by
  have hc1 := choose_div_eq_choose_pred_div (n := n + sfPeriod m) (m := m) (by omega) hm1
  push_cast at hc1
  rw [hc1, choose_div_eq_choose_pred_div hn hm1]
  have hcong : (n + sfPeriod m - 1).choose (m - 1) ≡ (n - 1).choose (m - 1) [MOD m] := by
    have hcop : Set.Pairwise (m.primeFactors : Set ℕ) (fun p q ↦ Nat.Coprime p q) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    refine Nat.modEq_iff_dvd.mpr ?_
    have hprod : (∏ p ∈ m.primeFactors, (p : ℤ)) = (m : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
    rw [← hprod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ by exact_mod_cast hcop hp hq hpq) ?_
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hLp : m - 1 < p ^ (Nat.log p (m - 1) + 1) :=
      Nat.lt_pow_succ_log_self hprime.one_lt (m - 1)
    have hpL_dvd : p ^ (Nat.log p (m - 1) + 1) ∣ sfPeriod m :=
      Finset.dvd_prod_of_mem _ hp
    have hmod_eq : (n + sfPeriod m - 1) % p ^ (Nat.log p (m - 1) + 1) =
        (n - 1) % p ^ (Nat.log p (m - 1) + 1) := by
      rw [show n + sfPeriod m - 1 = (n - 1) + sfPeriod m by omega]
      obtain ⟨t, ht⟩ := hpL_dvd
      rw [ht, Nat.add_mul_mod_self_left]
    have h1 := choose_modEq_mod_pow hprime hLp (a := n + sfPeriod m - 1)
    have h2 := choose_modEq_mod_pow hprime hLp (a := n - 1)
    rw [hmod_eq] at h1
    exact Nat.modEq_iff_dvd.mp (h1.trans h2.symm)
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hcong
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine fract_eq_of_sub_eq_int (z := -k) ?_
  have hkQ : (((n - 1).choose (m - 1) : ℚ) - ((n + sfPeriod m - 1).choose (m - 1) : ℚ)) =
      (m : ℚ) * (k : ℚ) := by exact_mod_cast hk
  push_cast
  field_simp [hm0]
  linarith

theorem dvd_choose_periodic {m n : ℕ} (hm : Squarefree m) (hm1 : 1 ≤ m) (hn : 1 ≤ n) :
    (n + sfPeriod m) ∣ (n + sfPeriod m).choose m ↔ n ∣ n.choose m := by
  rw [dvd_choose_iff_pred (by omega) hm1, dvd_choose_iff_pred hn hm1]
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  have hcop : Set.Pairwise (m.primeFactors : Set ℕ) (fun p q ↦ Nat.Coprime p q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  have hiff : ∀ x : ℕ, m ∣ x ↔ ∀ p ∈ m.primeFactors, p ∣ x := by
    intro x
    constructor
    · intro h p hp; exact (Nat.dvd_of_mem_primeFactors hp).trans h
    · intro h
      rw [← hprod]
      have h1 : (∏ p ∈ m.primeFactors, (p : ℤ)) ∣ (x : ℤ) :=
        Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ by exact_mod_cast hcop hp hq hpq)
          (fun p hp ↦ by exact_mod_cast h p hp)
      rw [← Nat.cast_prod] at h1
      exact_mod_cast h1
  rw [hiff, hiff]
  refine forall₂_congr fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hLp : m - 1 < p ^ (Nat.log p (m - 1) + 1) :=
    Nat.lt_pow_succ_log_self hprime.one_lt (m - 1)
  have hpL_dvd : p ^ (Nat.log p (m - 1) + 1) ∣ sfPeriod m :=
    Finset.dvd_prod_of_mem _ hp
  have hmod_eq : (n + sfPeriod m - 1) % p ^ (Nat.log p (m - 1) + 1) =
      (n - 1) % p ^ (Nat.log p (m - 1) + 1) := by
    rw [show n + sfPeriod m - 1 = (n - 1) + sfPeriod m by omega]
    obtain ⟨t, ht⟩ := hpL_dvd
    rw [ht, Nat.add_mul_mod_self_left]
  have h1 := choose_modEq_mod_pow hprime hLp (a := n + sfPeriod m - 1)
  have h2 := choose_modEq_mod_pow hprime hLp (a := n - 1)
  rw [hmod_eq] at h1
  have h3 := h1.trans h2.symm
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ h3.symm.trans h, fun h ↦ h3.trans h⟩

/-- Chinese Remainder Theorem cardinality product for coprime moduli `A`, `B`. -/
lemma card_filter_range_mul_coprime {A B : ℕ} (hcop : Nat.Coprime A B) (hA : 0 < A) (hB : 0 < B)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((Finset.range (A * B)).filter (fun x ↦ P (x % A) ∧ Q (x % B))).card =
      ((Finset.range A).filter P).card * ((Finset.range B).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ (x % A, x % B)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt x hA, hx.2.1⟩, ⟨Nat.mod_lt x hB, hx.2.2⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hA_eq : x ≡ y [MOD A] := hxy.1
    have hB_eq : x ≡ y [MOD B] := hxy.2
    have hAB : x ≡ y [MOD A * B] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hA_eq, hB_eq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hAB
    exact hAB
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    obtain ⟨⟨ha, hPa⟩, ⟨hb, hQb⟩⟩ := hab
    let cr := Nat.chineseRemainder hcop a b
    refine ⟨cr.val % (A * B), ?_, ?_⟩
    · have hmodA : (cr.val % (A * B)) % A = a := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B), cr.property.1, Nat.mod_eq_of_lt ha]
      have hmodB : (cr.val % (A * B)) % B = b := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A), cr.property.2, Nat.mod_eq_of_lt hb]
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (Nat.mul_pos hA hB), by rwa [hmodA], by rwa [hmodB]⟩
    · have hmodA : (cr.val % (A * B)) % A = a := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B), cr.property.1, Nat.mod_eq_of_lt ha]
      have hmodB : (cr.val % (A * B)) % B = b := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A), cr.property.2, Nat.mod_eq_of_lt hb]
      exact Prod.ext hmodA hmodB

/-- Digit-wise counting lemma modulo `p ^ L`: the number of `a < p ^ L` whose base-`p`
digits satisfy `d i ≤ a_i` for all `i < L` is `∏ i ∈ range L, (p - d i)`. -/
lemma card_digits_ge {p : ℕ} (hp : 0 < p) (L : ℕ) (d : ℕ → ℕ) (hd : ∀ i < L, d i < p) :
    ((Finset.range (p ^ L)).filter (fun a ↦ ∀ i < L, d i ≤ (a / p ^ i) % p)).card =
      ∏ i ∈ Finset.range L, (p - d i) := by
  induction L generalizing d with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ']
    have h0_lt : d 0 < p := hd 0 (Nat.zero_lt_succ L)
    have ih' := ih (fun i ↦ d (i + 1)) (fun i hi ↦ hd (i + 1) (by omega))
    rw [← ih', mul_comm]
    have hcard_d0 : ((Finset.range p).filter (fun r ↦ d 0 ≤ r)).card = p - d 0 := by
      have heq : (Finset.range p).filter (fun r ↦ d 0 ≤ r) = Finset.Ico (d 0) p := by
        ext r; simp [Finset.mem_Ico]; omega
      rw [heq, Nat.card_Ico]
    rw [← hcard_d0, ← Finset.card_product]
    refine Finset.card_bij (fun a _ ↦ (a % p, a / p)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt a hp, by simpa using ha.2 0 (Nat.zero_lt_succ L)⟩,
        ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm, ← pow_succ']; exact ha.1), fun i hi ↦ ?_⟩⟩
      have := ha.2 (i + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := Nat.div_add_mod a p
      have hb := Nat.div_add_mod b p
      rw [← ha, ← hb, hab.1, hab.2]
    · rintro ⟨r, q⟩ hrq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrq
      obtain ⟨⟨hrp, hr0⟩, ⟨hqL, hqdig⟩⟩ := hrq
      refine ⟨r + p * q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · rw [pow_succ']
          have : p * (q + 1) ≤ p * p ^ L := Nat.mul_le_mul_left p hqL
          rw [Nat.mul_add, mul_one] at this
          omega
        · rcases i with _ | i
          · simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp] using hr0
          · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
              Nat.div_eq_of_lt hrp, zero_add]
            exact hqdig i (by omega)
      · exact Prod.ext (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp])
          (by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hrp, zero_add])

/-- Number of residues `a ∈ {0, ..., p ^ L - 1}` with `p ∣ choose a (m - 1)`. -/
lemma card_prime_dvd_choose {p m : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ (Nat.log p (m - 1) + 1))).filter
      (fun a ↦ p ∣ a.choose (m - 1))).card =
      p ^ (Nat.log p (m - 1) + 1) -
        ∏ i ∈ Finset.range (Nat.log p (m - 1) + 1), (p - ((m - 1) / p ^ i) % p) := by
  set L := Nat.log p (m - 1) + 1
  have hlt : m - 1 < p ^ L := Nat.lt_pow_succ_log_self hp.one_lt (m - 1)
  have hcomp : ((Finset.range (p ^ L)).filter (fun a ↦ p ∣ a.choose (m - 1))).card +
      ((Finset.range (p ^ L)).filter (fun a ↦ ¬ p ∣ a.choose (m - 1))).card = p ^ L := by
    simpa [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ L))
        (p := fun a ↦ p ∣ a.choose (m - 1))
  have hnot : ((Finset.range (p ^ L)).filter (fun a ↦ ¬ p ∣ a.choose (m - 1))).card =
      ∏ i ∈ Finset.range L, (p - ((m - 1) / p ^ i) % p) := by
    have hfeq : (Finset.range (p ^ L)).filter (fun a ↦ ¬ p ∣ a.choose (m - 1)) =
        (Finset.range (p ^ L)).filter
          (fun a ↦ ∀ i < L, ((m - 1) / p ^ i) % p ≤ (a / p ^ i) % p) := by
      refine Finset.filter_congr fun a _ ↦ not_prime_dvd_choose_iff hp hlt
    rw [hfeq]
    exact card_digits_ge hp.pos L (fun i ↦ ((m - 1) / p ^ i) % p) (fun _ _ ↦ Nat.mod_lt _ hp.pos)
  omega

/-- **Theorem (Exact count per period and natural density of `n ∣ choose n m`).**
For any squarefree `m ≥ 1`, the number of integers `n ∈ {1, ..., sfPeriod m}` such that
`n ∣ choose n m` equals
`∏ p ∈ m.primeFactors, (p ^ L_p - ∏ i < L_p, (p - ((m - 1) / p ^ i) % p))`,
where `L_p = Nat.log p (m - 1) + 1`. -/
theorem card_dvd_choose_squarefree {m : ℕ} (hm : Squarefree m) (hm1 : 1 ≤ m) :
    ((Finset.Icc 1 (sfPeriod m)).filter (fun n ↦ n ∣ n.choose m)).card =
      ∏ p ∈ m.primeFactors,
        (p ^ (Nat.log p (m - 1) + 1) -
          ∏ i ∈ Finset.range (Nat.log p (m - 1) + 1), (p - ((m - 1) / p ^ i) % p)) := by
  -- Shift n ∈ Icc 1 P to a = n - 1 ∈ range P
  have hshift : ((Finset.Icc 1 (sfPeriod m)).filter (fun n ↦ n ∣ n.choose m)).card =
      ((Finset.range (sfPeriod m)).filter
        (fun a ↦ ∀ p ∈ m.primeFactors, p ∣ a.choose (m - 1))).card := by
    have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
    have hcop : Set.Pairwise (m.primeFactors : Set ℕ) (fun p q ↦ Nat.Coprime p q) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    have hm_iff : ∀ x : ℕ, m ∣ x ↔ ∀ p ∈ m.primeFactors, p ∣ x := by
      intro x
      refine ⟨fun h p hp ↦ (Nat.dvd_of_mem_primeFactors hp).trans h, fun h ↦ ?_⟩
      rw [← hprod]
      have h1 : (∏ p ∈ m.primeFactors, (p : ℤ)) ∣ (x : ℤ) :=
        Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ by exact_mod_cast hcop hp hq hpq)
          (fun p hp ↦ by exact_mod_cast h p hp)
      rw [← Nat.cast_prod] at h1
      exact_mod_cast h1
    refine Finset.card_bij (fun n _ ↦ n - 1) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, (hm_iff _).mp ((dvd_choose_iff_pred hn.1.1 hm1).mp hn.2)⟩
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      refine ⟨a + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, (dvd_choose_iff_pred (by omega) hm1).mpr ?_⟩
      simpa using (hm_iff _).mpr ha.2
  rw [hshift]
  -- Prove by Finset.induction on s ⊆ m.primeFactors
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ((Finset.range (∏ p ∈ s, p ^ (Nat.log p (m - 1) + 1))).filter
        (fun a ↦ ∀ p ∈ s, p ∣ a.choose (m - 1))).card =
      ∏ p ∈ s,
        (p ^ (Nat.log p (m - 1) + 1) -
          ∏ i ∈ Finset.range (Nat.log p (m - 1) + 1), (p - ((m - 1) / p ^ i) % p)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp_not ih =>
      intro hpr
      have hp : p.Prime := hpr p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not]
      set A := p ^ (Nat.log p (m - 1) + 1)
      set B := ∏ q ∈ s, q ^ (Nat.log q (m - 1) + 1)
      have hA : 0 < A := pow_pos hp.pos _
      have hB : 0 < B := Finset.prod_pos fun q hq ↦ pow_pos (hs q hq).pos _
      have hcop : Nat.Coprime A B := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hq_pr : q.Prime := hs q hq
        have hpq : p ≠ q := fun h ↦ hp_not (h ▸ hq)
        exact ((Nat.coprime_primes hp hq_pr).mpr hpq).pow _ _
      have hfeq : (Finset.range (A * B)).filter (fun a ↦ ∀ q ∈ insert p s, q ∣ a.choose (m - 1)) =
          (Finset.range (A * B)).filter
            (fun a ↦ p ∣ (a % A).choose (m - 1) ∧ ∀ q ∈ s, q ∣ (a % B).choose (m - 1)) := by
        refine Finset.filter_congr fun a _ ↦ ?_
        rw [Finset.forall_mem_insert]
        refine and_congr ?_ (forall₂_congr fun q hq ↦ ?_)
        · have hlt : m - 1 < A := Nat.lt_pow_succ_log_self hp.one_lt (m - 1)
          have hmod := choose_modEq_mod_pow hp hlt (a := a)
          rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
          exact ⟨fun h ↦ hmod.symm.trans h, fun h ↦ hmod.trans h⟩
        · have hq_pr : q.Prime := hs q hq
          have hlt : m - 1 < q ^ (Nat.log q (m - 1) + 1) :=
            Nat.lt_pow_succ_log_self hq_pr.one_lt (m - 1)
          have hq_dvd : q ^ (Nat.log q (m - 1) + 1) ∣ B := Finset.dvd_prod_of_mem _ hq
          have h1 := choose_modEq_mod_pow hq_pr hlt (a := a)
          have h2 := choose_modEq_mod_pow hq_pr hlt (a := a % B)
          rw [Nat.mod_mod_of_dvd a hq_dvd] at h2
          have h3 := h1.trans h2.symm
          rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
          exact ⟨fun h ↦ h3.symm.trans h, fun h ↦ h3.trans h⟩
      rw [hfeq, card_filter_range_mul_coprime hcop hA hB (P := fun a ↦ p ∣ a.choose (m - 1))
        (Q := fun a ↦ ∀ q ∈ s, q ∣ a.choose (m - 1)), card_prime_dvd_choose hp, ih hs]
  exact hgen m.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)

/-- Specialization of the exact period count to `m = 2 * p` (`p` odd prime):
out of `sfPeriod (2 * p) = 2 ^ (Nat.log 2 (2 * p) + 1) * p ^ 2` consecutive integers,
exactly `(2 ^ (Nat.log 2 (2 * p) + 1) - 2 ^ binZeros (2 * p)) * (p ^ 2 - p + 1)` satisfy
`n ∣ choose n (2 * p)`. -/
theorem card_dvd_choose_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    sfPeriod (2 * p) = 2 ^ (Nat.log 2 (2 * p) + 1) * p ^ 2 ∧
    ((Finset.Icc 1 (sfPeriod (2 * p))).filter (fun n ↦ n ∣ n.choose (2 * p))).card =
      (2 ^ (Nat.log 2 (2 * p) + 1) - 2 ^ binZeros (2 * p)) * (p ^ 2 - p + 1) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hsf : Squarefree (2 * p) := by
    rw [Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm)]
    exact ⟨Nat.prime_two.squarefree, hp.squarefree⟩
  have hpf : (2 * p).primeFactors = {2, p} := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero, Nat.prime_two.primeFactors, hp.primeFactors]
    ext x; simp
  have hlog2 : Nat.log 2 (2 * p - 1) = Nat.log 2 (2 * p) := by
    set k := Nat.log 2 (2 * p)
    have hk1 : 2 ^ k ≤ 2 * p := Nat.pow_log_le_self 2 (by omega)
    have hk2 : 2 * p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * p)
    have hk_ne : 2 ^ k ≠ 2 * p := by
      intro heq
      have h2_le_k : 2 ≤ k := by
        have : 2 ^ 2 ≤ 2 * p := by omega
        exact Nat.le_log_of_pow_le (by decide) this
      have h4 : 4 ∣ 2 ^ k := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' h2_le_k
        rw [hs, pow_add]; exact dvd_mul_left 4 _
      rw [heq] at h4
      obtain ⟨t, ht⟩ := hp_odd
      omega
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hlogp : Nat.log p (2 * p - 1) = 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · rw [pow_one]; omega
    · rw [pow_two]; have : 2 * p ≤ p * p := by nlinarith
      omega
  refine ⟨?_, ?_⟩
  · unfold sfPeriod
    rw [hpf, Finset.prod_pair hp2.symm, hlog2, hlogp]
  · rw [card_dvd_choose_squarefree hsf (by omega), hpf, Finset.prod_pair hp2.symm, hlog2, hlogp]
    congr 1
    · -- Prime 2 factor: ∏ i < L, (2 - bit_i(2p - 1)) = 2 ^ binZeros (2 * p)
      set L := Nat.log 2 (2 * p) + 1
      have hL2 : 2 ≤ L := by
        have : 1 ≤ Nat.log 2 (2 * p) := Nat.le_log_of_pow_le (by decide) (by omega)
        omega
      have hprod2 : ∏ i ∈ Finset.range L, (2 - (2 * p - 1) / 2 ^ i % 2) = 2 ^ binZeros (2 * p) := by
        have hsplit : ∏ i ∈ Finset.range L, (2 - (2 * p - 1) / 2 ^ i % 2) =
            (∏ i ∈ (Finset.range L).filter (fun i ↦ (2 * p - 1) / 2 ^ i % 2 = 0),
              (2 - (2 * p - 1) / 2 ^ i % 2)) *
            (∏ i ∈ (Finset.range L).filter (fun i ↦ ¬ (2 * p - 1) / 2 ^ i % 2 = 0),
              (2 - (2 * p - 1) / 2 ^ i % 2)) :=
          (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
        rw [hsplit]
        have h1 : ∏ i ∈ (Finset.range L).filter (fun i ↦ (2 * p - 1) / 2 ^ i % 2 = 0),
            (2 - (2 * p - 1) / 2 ^ i % 2) = 2 ^ zeroCount (2 * p) L := by
          trans (∏ _i ∈ (Finset.range L).filter (fun i ↦ (2 * p - 1) / 2 ^ i % 2 = 0), 2)
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [(Finset.mem_filter.mp hi).2]
          · rw [Finset.prod_const]; rfl
        have h2 : ∏ i ∈ (Finset.range L).filter (fun i ↦ ¬ (2 * p - 1) / 2 ^ i % 2 = 0),
            (2 - (2 * p - 1) / 2 ^ i % 2) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hne := (Finset.mem_filter.mp hi).2
          have hlt := Nat.mod_lt ((2 * p - 1) / 2 ^ i) (show 0 < 2 by decide)
          omega
        rw [h1, h2, mul_one, ← card_zero_bits_eq hp_odd hL2, binZeros_eq_card_filter (by omega)]
      rw [hprod2]
    · -- Prime p factor: p ^ 2 - (p - (p - 1)) * (p - 1) = p ^ 2 - p + 1
      rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, Nat.div_one, pow_one]
      have hmod0 : (2 * p - 1) % p = p - 1 := by
        have : 2 * p - 1 = (p - 1) + p * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : (2 * p - 1) / p % p = 1 := by
        have : 2 * p - 1 = (p - 1) + p * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add,
          Nat.mod_eq_of_lt hp.one_lt]
      rw [hmod0, hdiv1, show (1 + 1 : ℕ) = 2 from rfl]
      have h1 : p - (p - 1) = 1 := by omega
      rw [h1, one_mul]
      have hle : p ≤ p ^ 2 := by nlinarith
      omega

end RowlandBinom
