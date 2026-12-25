import Proofs.QDivCore
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Divisibility of alternating sums of Gaussian binomial coefficients

The local estimates of `QDivCore` are applied to each cyclotomic polynomial and
the results are put together. The final theorems are Cigler's divisibility
conjectures for sums of Rogers-Szego type.
-/

namespace QDiv

open Polynomial Finset

/-! ### Transport of a setup and the digit condition -/

theorem Setup.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {π Q : R} {e : ℕ}
    (h : Setup π Q e) : Setup (φ π) (φ Q) e where
  pos := h.pos
  dvd k hk := by simpa using map_dvd φ (h.dvd k hk)
  carry n k hnk := by
    rw [← map_gb]
    exact map_dvd φ (h.carry n k hnk)

theorem succ_mod_of_ne (a e : ℕ) (he : 0 < e) (h : (a + 1) % e ≠ 0) :
    (a + 1) % e = a % e + 1 := by
  have h1 := Nat.mod_lt a he
  rw [← Nat.mod_add_mod] at h ⊢
  rcases Nat.lt_or_ge (a % e + 1) e with h2 | h2
  · exact Nat.mod_eq_of_lt h2
  · exact absurd (by rw [show a % e + 1 = e by omega]; exact Nat.mod_self e) h

/-- For a prime element the digit condition follows from the order of `Q`. -/
theorem setup_of_prime {R : Type*} [CommRing R] {π Q : R} {e : ℕ} (hπ : Prime π) (he : 0 < e)
    (hQ : ∀ k, π ∣ Q ^ k - 1 ↔ e ∣ k) : Setup π Q e where
  pos := he
  dvd k hk := (hQ k).2 hk
  carry n := by
    induction n with
    | zero =>
      intro k hk
      have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      rw [gb_of_lt _ this]
      exact dvd_zero _
    | succ n ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hk)
      have hk0 : (k + 1) % e ≠ 0 := by omega
      by_cases hn : (n + 1) % e = 0
      · have h1 : π ∣ (Q ^ (k + 1) - 1) * gb Q (n + 1) (k + 1) := by
          rw [gb_absorb]
          exact Dvd.dvd.mul_right ((hQ _).2 (Nat.dvd_of_mod_eq_zero hn)) _
        rcases hπ.dvd_or_dvd h1 with h2 | h2
        · exact absurd (Nat.mod_eq_zero_of_dvd ((hQ _).1 h2)) hk0
        · exact h2
      · have h1 := succ_mod_of_ne n e he hn
        have h2 := succ_mod_of_ne k e he hk0
        have h3 : gb Q (n + 1) (k + 1) = gb Q n k + Q ^ (k + 1) * gb Q n (k + 1) := rfl
        rw [h3]
        exact dvd_add (ih k (by omega)) (Dvd.dvd.mul_left (ih (k + 1) (by omega)) _)

/-! ### Cyclotomic polynomials -/

theorem cyc_prime {D : ℕ} (hD : 0 < D) : Prime (cyclotomic D ℤ) :=
  (cyclotomic.irreducible hD).prime

theorem cyc_relPrime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    IsRelPrime (cyclotomic a ℤ) (cyclotomic b ℤ) := by
  refine (cyclotomic.irreducible ha).isRelPrime_iff_not_dvd.2 fun h => hab ?_
  exact cyclotomic_injective (R := ℤ) (eq_of_monic_of_associated (cyclotomic.monic a ℤ)
    (cyclotomic.monic b ℤ) ((cyclotomic.irreducible ha).associated_of_dvd
      (cyclotomic.irreducible hb) h))

theorem cyc_dvd_iff {D : ℕ} (hD : 0 < D) (k : ℕ) :
    cyclotomic D ℤ ∣ (X : ℤ[X]) ^ k - 1 ↔ D ∣ k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact dvd_zero _
    rw [← prod_cyclotomic_eq_X_pow_sub_one hk ℤ] at h
    obtain ⟨a, ha, h1⟩ := (cyc_prime hD).exists_mem_finset_dvd h
    have ha' := Nat.dvd_of_mem_divisors ha
    by_contra hne
    have hDa : D ≠ a := by rintro rfl; exact hne ha'
    exact (cyc_prime hD).not_unit
      ((cyc_relPrime hD (Nat.pos_of_dvd_of_pos ha' hk) hDa) dvd_rfl h1)
  · rintro ⟨c, rfl⟩
    refine (cyclotomic.dvd_X_pow_sub_one D ℤ).trans ?_
    rw [pow_mul]
    exact sub_one_dvd_pow_sub_one _ _

theorem cyc_dvd_one_add {D a : ℕ} (hD : 0 < D) (h1 : D ∣ 2 * a) (h2 : ¬ D ∣ a) :
    cyclotomic D ℤ ∣ 1 + (X : ℤ[X]) ^ a := by
  have h := (cyc_dvd_iff hD (2 * a)).2 h1
  rw [show (X : ℤ[X]) ^ (2 * a) - 1 = (X ^ a - 1) * (1 + X ^ a) by ring] at h
  exact ((cyc_prime hD).dvd_or_dvd h).resolve_left fun h3 => h2 ((cyc_dvd_iff hD a).1 h3)

/-! ### Passing to a quotient in which `X` is a unit -/

/-- To prove `P ^ m ∣ S` in `ℤ[X]` one may work in any commutative ring in which the
image of `X` is invertible. -/
theorem local_principle {D m : ℕ} (hD : 0 < D) (S : ℤ[X])
    (h : ∀ (R : Type) [CommRing R] (φ : ℤ[X] →+* R) (q' : R), φ X * q' = 1 →
      φ (cyclotomic D ℤ) ^ m ∣ φ S) : cyclotomic D ℤ ^ m ∣ S := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set P := cyclotomic D ℤ
  let φ := Ideal.Quotient.mk (Ideal.span {P ^ m})
  have hP : φ P ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨g, hg⟩ : P ∣ X ^ D - 1 := (cyc_dvd_iff hD D).2 dvd_rfl
  have hnil : IsNilpotent (φ (P * g)) := ⟨m, by rw [map_mul, mul_pow, hP, zero_mul]⟩
  have hu : IsUnit (φ X) := by
    rw [← isUnit_pow_iff hD.ne', ← map_pow, show (X : ℤ[X]) ^ D = 1 + P * g by rw [← hg]; ring,
      map_add, map_one]
    exact hnil.isUnit_one_add
  obtain ⟨q', hq'⟩ := hu.exists_right_inv
  have h1 := h _ φ q' hq'
  rw [hP, zero_dvd_iff] at h1
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)

/-! ### Congruences -/

theorem pow_sub_pow_dvd {R : Type*} [CommRing R] {π q : R} {d a b : ℕ} (h : π ∣ q ^ d - 1)
    (hab : a ≡ b [MOD d]) : π ∣ q ^ a - q ^ b := by
  have key : ∀ a, π ∣ q ^ a - q ^ (a % d) := by
    intro a
    have h1 : q ^ a - q ^ (a % d) = q ^ (a % d) * ((q ^ d) ^ (a / d) - 1) := by
      conv_lhs => rw [← Nat.mod_add_div a d, pow_add, pow_mul]
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod]
      ring
    rw [h1]
    exact Dvd.dvd.mul_left (h.trans (sub_one_dvd_pow_sub_one _ _)) _
  have h2 := dvd_sub (key a) (key b)
  rw [show a % d = b % d from hab] at h2
  simpa using h2

theorem dvd_of_unit_mul {R : Type*} [CommRing R] {π u u' y : R} (hu : u * u' = 1)
    (h : π ∣ u * y) : π ∣ y := by
  have : y = u' * (u * y) := by linear_combination -y * hu
  rw [this]
  exact Dvd.dvd.mul_left h _

theorem exists_mul_modEq {N d : ℕ} (hd : 0 < d) (h : Nat.Coprime N d) (s : ℕ) :
    ∃ t, N * (t + 1) ≡ s [MOD d] := by
  haveI : NeZero d := ⟨hd.ne'⟩
  refine ⟨((N : ZMod d)⁻¹ * s).val + (d - 1), ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,
    show ((N : ZMod d)⁻¹ * s).val + (d - 1) + 1 = ((N : ZMod d)⁻¹ * s).val + d by omega]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ← mul_assoc,
    ZMod.coe_mul_inv_eq_one N h, one_mul]

/-! ### The local estimates -/

/-- The alternating sum. -/
noncomputable def altSum (N r m n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ N) n j

/-- The sum with positive signs. -/
noncomputable def posSum (N r m n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n + 1), X ^ (2 * r * j ^ 2 + (2 * m + 1) * j) * gb (X ^ (2 * N)) n j

theorem alt_local {N d : ℕ} (hd : Odd d) (hN : Nat.Coprime N d) (r m n : ℕ) :
    cyclotomic d ℤ ^ ((n / d + 1) / 2) ∣ altSum N r m n := by
  have hd0 : 0 < d := hd.pos
  refine local_principle hd0 _ fun R _ φ q' hq => ?_
  have hS : Setup (cyclotomic d ℤ) ((X : ℤ[X]) ^ N) d :=
    setup_of_prime (cyc_prime hd0) hd0 fun k => by
      rw [← pow_mul, cyc_dvd_iff hd0]
      exact hN.symm.dvd_mul_left
  have hS' := hS.map φ
  have hπ : φ (cyclotomic d ℤ) ∣ φ X ^ d - 1 := by
    simpa using map_dvd φ ((cyc_dvd_iff hd0 d).2 dvd_rfl)
  rw [map_pow] at hS'
  set π := φ (cyclotomic d ℤ)
  set q := φ X
  have hu : ∀ a, q ^ a * q' ^ a = 1 := fun a => by rw [← mul_pow, hq, one_pow]
  obtain ⟨c, hc⟩ := exists_mul_modEq hd0 hN (2 * r)
  obtain ⟨i, hi⟩ := exists_mul_modEq hd0 hN (r + m + N * n)
  have hx : π ∣ q ^ (r + m) * (q ^ N) ^ n * q' ^ N - (q ^ N) ^ i := by
    refine dvd_of_unit_mul (hu N) ?_
    have h1 := pow_sub_pow_dvd hπ hi.symm
    convert h1 using 1
    linear_combination (q ^ (r + m) * (q ^ N) ^ n) * hu N
  have hz : π ∣ q ^ (2 * r) * q' ^ N * (q' ^ N) ^ c - 1 := by
    refine dvd_of_unit_mul (hu (N * (c + 1))) ?_
    have h1 := pow_sub_pow_dvd hπ hc.symm
    convert h1 using 1
    linear_combination (q ^ (2 * r)) * hu (N * (c + 1))
  have h := good_main hS' c n (good_base_one hS' hd n) hx hz n le_rfl
  have hsum : φ (altSum N r m n) = ∑ j ∈ range (n + 1),
      (-(q ^ (r + m))) ^ j * (q ^ (2 * r)) ^ j.choose 2 * gb (q ^ N) n j := by
    rw [altSum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have h2 := two_mul_choose_two j
    have h3 : r * j ^ 2 + m * j = (r + m) * j + 2 * r * j.choose 2 := by
      linear_combination (-r : ℤ) * 0 + r * h2.symm
    simp only [map_mul, map_pow, map_neg, map_one, map_gb]
    rw [h3, neg_pow (q ^ (r + m)), pow_add, pow_mul, pow_mul]
    ring
  rw [hsum, sum_eq_Δ (hu N)]
  refine Dvd.dvd.mul_left ?_ _
  convert h using 3 with j
  congr 1
  · rw [one_pow, one_mul]
  · congr 1
    have h4 : (q ^ N) ^ c * (q' ^ N) ^ c = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination -(q ^ (2 * r) * q' ^ N) * h4

theorem pos_local {N c : ℕ} (hc : 0 < c) (hNo : Odd N) (hN : Nat.Coprime N c) (r m n : ℕ) :
    cyclotomic (2 * c) ℤ ^ ((n / c + 1) / 2) ∣ posSum N r m n := by
  have hD : 0 < 2 * c := by omega
  refine local_principle hD _ fun R _ φ q' hq => ?_
  have hS : Setup (cyclotomic (2 * c) ℤ) (((X : ℤ[X]) ^ N) ^ 2) c :=
    setup_of_prime (cyc_prime hD) hc fun k => by
      rw [← pow_mul, ← pow_mul, cyc_dvd_iff hD, show N * (2 * k) = 2 * (N * k) by ring,
        Nat.mul_dvd_mul_iff_left (by norm_num)]
      exact hN.symm.dvd_mul_left
  have hb : ∀ k, Odd k → φ (cyclotomic (2 * c) ℤ) ∣ 1 + (φ X ^ N) ^ (c * k) := by
    intro k hk
    have h1 : cyclotomic (2 * c) ℤ ∣ 1 + (X : ℤ[X]) ^ (N * (c * k)) := by
      refine cyc_dvd_one_add hD ⟨N * k, by ring⟩ ?_
      rw [show N * (c * k) = c * (N * k) by ring, mul_comm 2 c, Nat.mul_dvd_mul_iff_left hc]
      exact fun h => (Nat.not_even_iff_odd.2 (hNo.mul hk)) (even_iff_two_dvd.2 h)
    simpa [pow_mul] using map_dvd φ h1
  have hS' := hS.map φ
  have hπ : φ (cyclotomic (2 * c) ℤ) ∣ φ X ^ (2 * c) - 1 := by
    simpa using map_dvd φ ((cyc_dvd_iff hD (2 * c)).2 dvd_rfl)
  rw [map_pow, map_pow] at hS'
  set π := φ (cyclotomic (2 * c) ℤ)
  set q := φ X
  have hu : ∀ a, q ^ a * q' ^ a = 1 := fun a => by rw [← mul_pow, hq, one_pow]
  obtain ⟨t, ht⟩ := exists_mul_modEq hc hN r
  -- the twist `c₀ = 2 t + 1` is odd
  obtain ⟨w, hw⟩ : ∃ w, 2 * w = 2 * r + 2 * m + 1 + 2 * N * n + N * (2 * t + 1) * (2 * c - 1) := by
    have h1 : Odd (N * (2 * t + 1) * (2 * c - 1)) :=
      (hNo.mul ⟨t, rfl⟩).mul ⟨c - 1, by omega⟩
    obtain ⟨v, hv⟩ := h1
    exact ⟨r + m + N * n + v + 1, by rw [hv]; ring⟩
  obtain ⟨i, hi⟩ := exists_mul_modEq hc hN w
  have hQQ : (q ^ N) ^ 2 * (q' ^ N) ^ 2 = 1 := by rw [← mul_pow, hu, one_pow]
  have hx : π ∣ (-(q' ^ N)) ^ (2 * t + 1) *
      (-(q ^ (2 * r + 2 * m + 1)) * ((q ^ N) ^ 2) ^ n * (q' ^ N) ^ 2) - ((q ^ N) ^ 2) ^ i := by
    have h1 : N * (2 * t + 1) + 2 * (N * (i + 1)) ≡ 2 * r + 2 * m + 1 + 2 * N * n [MOD 2 * c] := by
      have h2 : 2 * (N * (i + 1)) ≡ 2 * w [MOD 2 * c] := hi.mul_left' 2
      refine (h2.add_left _).trans ?_
      have h3 : N * (2 * t + 1) + 2 * w =
          2 * r + 2 * m + 1 + 2 * N * n + 2 * c * (N * (2 * t + 1)) := by
        rw [hw]
        obtain ⟨c, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
        rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
        ring
      rw [h3]
      exact Nat.add_modulus_mul_modEq_iff.2 rfl
    have h4 := pow_sub_pow_dvd hπ h1.symm
    refine dvd_of_unit_mul (hu (N * (2 * t + 1) + 2 * N)) ?_
    convert h4 using 1
    rw [(show Odd (2 * t + 1) from ⟨t, rfl⟩).neg_pow]
    linear_combination (q ^ (2 * r + 2 * m + 1) * ((q ^ N) ^ 2) ^ n) * hu (N * (2 * t + 1) + 2 * N)
  have hz : π ∣ q ^ (4 * r) * (q' ^ N) ^ 2 * ((q' ^ N) ^ 2) ^ (2 * t + 1) - 1 := by
    have h1 : 4 * (N * (t + 1)) ≡ 4 * r [MOD 2 * c] := by
      have h2 := (ht.mul_left' 2).mul_left 2
      convert h2 using 1 <;> ring
    have h4 := pow_sub_pow_dvd hπ h1.symm
    refine dvd_of_unit_mul (hu (4 * (N * (t + 1)))) ?_
    convert h4 using 1
    linear_combination (q ^ (4 * r)) * hu (4 * (N * (t + 1)))
  have h := good_main hS' (2 * t + 1) n (good_base_neg hS' hb n) hx hz n le_rfl
  have hsum : φ (posSum N r m n) = ∑ j ∈ range (n + 1),
      (-(-(q ^ (2 * r + 2 * m + 1)))) ^ j * (q ^ (4 * r)) ^ j.choose 2 *
        gb ((q ^ N) ^ 2) n j := by
    rw [posSum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have h2 := two_mul_choose_two j
    have h3 : 2 * r * j ^ 2 + (2 * m + 1) * j =
        (2 * r + 2 * m + 1) * j + 4 * r * j.choose 2 := by
      linear_combination 2 * r * h2.symm
    simp only [map_mul, map_pow, map_gb]
    rw [h3, neg_neg, pow_add, pow_mul, pow_mul, mul_comm 2 N, pow_mul (φ X) N 2]
  rw [hsum, sum_eq_Δ hQQ]
  refine Dvd.dvd.mul_left ?_ _
  convert h using 3 with j
  congr 1
  · congr 1
    have h4 : (-(q ^ N)) ^ (2 * t + 1) * (-(q' ^ N)) ^ (2 * t + 1) = 1 := by
      rw [← mul_pow, neg_mul_neg, hu, one_pow]
    linear_combination (q ^ (2 * r + 2 * m + 1) * ((q ^ N) ^ 2) ^ n * (q' ^ N) ^ 2) * h4
  · congr 1
    have h4 : ((q ^ N) ^ 2) ^ (2 * t + 1) * ((q' ^ N) ^ 2) ^ (2 * t + 1) = 1 := by
      rw [← mul_pow, hQQ, one_pow]
    linear_combination -(q ^ (4 * r) * (q' ^ N) ^ 2) * h4

/-! ### Assembly -/

/-- A product of products of cyclotomic polynomials divides `S` as soon as every
cyclotomic polynomial divides `S` with the multiplicity it has in the product. -/
theorem assemble {s : Finset ℕ} {T : ℕ → Finset ℕ} (hT : ∀ i ∈ s, 0 ∉ T i) {S : ℤ[X]}
    (h : ∀ D, 0 < D → cyclotomic D ℤ ^ (#{i ∈ s | D ∈ T i}) ∣ S) :
    ∏ i ∈ s, ∏ D ∈ T i, cyclotomic D ℤ ∣ S := by
  have h1 : ∏ i ∈ s, ∏ D ∈ T i, cyclotomic D ℤ =
      ∏ D ∈ s.biUnion T, cyclotomic D ℤ ^ (#{i ∈ s | D ∈ T i}) := by
    rw [prod_comm' (t' := s.biUnion T) (s' := fun D => {i ∈ s | D ∈ T i})]
    · simp [prod_const]
    · intro i D
      simp only [mem_filter, mem_biUnion]
      exact ⟨fun h => ⟨h, i, h⟩, fun h => h.1⟩
  have hpos : ∀ D ∈ s.biUnion T, 0 < D := by
    intro D hD
    obtain ⟨i, hi, hDi⟩ := mem_biUnion.1 hD
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hT i hi hDi)
  rw [h1]
  refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab => ?_) fun D hD => h D (hpos D hD)
  exact (cyc_relPrime (hpos a ha) (hpos b hb) hab).pow

theorem one_add_eq_prod {a : ℕ} (ha : 0 < a) :
    1 + (X : ℤ[X]) ^ a = ∏ D ∈ (2 * a).divisors \ a.divisors, cyclotomic D ℤ := by
  have hne : (X : ℤ[X]) ^ a - 1 ≠ 0 := (monic_X_pow_sub_C (1 : ℤ) ha.ne').ne_zero
  refine mul_left_cancel₀ hne ?_
  have hsub : a.divisors ⊆ (2 * a).divisors :=
    Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl)
  have h1 := prod_sdiff (f := fun D => cyclotomic D ℤ) hsub
  rw [prod_cyclotomic_eq_X_pow_sub_one ha, prod_cyclotomic_eq_X_pow_sub_one (by omega)] at h1
  rw [mul_comm _ (∏ D ∈ _, _), h1]
  ring

theorem half_lt {n c a : ℕ} (hc : 0 < c) (h : c * (2 * a + 1) ≤ n) : a < (n / c + 1) / 2 := by
  have : 2 * a + 1 ≤ n / c := (Nat.le_div_iff_mul_le hc).2 (by rwa [mul_comm])
  omega

/-- **Alternating sums.** If `u (2 j + 1)` is a divisor of `2 j + 1` coprime to `N`, then
`∏ (1 - q ^ u (2 j + 1))` over `2 j + 1 ≤ n` divides the alternating sum. -/
theorem alt_dvd (N r m n : ℕ) (u : ℕ → ℕ)
    (hu : ∀ j, u (2 * j + 1) ∣ 2 * j + 1 ∧ Nat.Coprime (u (2 * j + 1)) N) :
    ∏ j ∈ range ((n + 1) / 2), (1 - (X : ℤ[X]) ^ u (2 * j + 1)) ∣
      ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ N) n j := by
  have hpos : ∀ j, 0 < u (2 * j + 1) := fun j => Nat.pos_of_dvd_of_pos (hu j).1 (by omega)
  have h1 : ∏ j ∈ range ((n + 1) / 2), (1 - (X : ℤ[X]) ^ u (2 * j + 1)) ∣
      ∏ j ∈ range ((n + 1) / 2), ∏ D ∈ (u (2 * j + 1)).divisors, cyclotomic D ℤ := by
    refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
    rw [prod_cyclotomic_eq_X_pow_sub_one (hpos j)]
    exact ⟨-1, by ring⟩
  refine h1.trans (assemble (fun j _ => by simp) fun D hD => ?_)
  change _ ∣ altSum N r m n
  by_cases hgood : Odd D ∧ Nat.Coprime N D
  · refine (pow_dvd_pow _ ?_).trans (alt_local hgood.1 hgood.2 r m n)
    rw [← card_range ((n / D + 1) / 2)]
    have key : ∀ j, D ∣ 2 * j + 1 → 2 * j + 1 = D * (2 * ((2 * j + 1) / D / 2) + 1) := by
      rintro j ⟨a, ha⟩
      have hodd : Odd a := (Nat.odd_mul.1 (ha ▸ (⟨j, rfl⟩ : Odd (2 * j + 1)))).2
      rw [ha, Nat.mul_div_cancel_left _ hD, Nat.two_mul_div_two_add_one_of_odd hodd]
    refine card_le_card_of_injOn (fun j => (2 * j + 1) / D / 2) ?_ ?_
    · intro j hj
      simp only [coe_filter, mem_range, Nat.mem_divisors, Set.mem_ofPred_eq] at hj
      have h2 := key j (hj.2.1.trans (hu j).1)
      simp only [coe_range, Set.mem_Iio]
      exact half_lt hD (by rw [← h2]; omega)
    · intro a ha b hb hab
      simp only [coe_filter, mem_range, Nat.mem_divisors, Set.mem_ofPred_eq] at ha hb hab
      have h2 := key a (ha.2.1.trans (hu a).1)
      have h3 := key b (hb.2.1.trans (hu b).1)
      rw [hab, ← h3] at h2
      omega
  · rw [filter_eq_empty_iff.2, card_empty, pow_zero]
    · exact one_dvd _
    · intro j _ hj
      have hj' := Nat.dvd_of_mem_divisors hj
      refine hgood ⟨?_, ((hu j).2.coprime_dvd_left hj').symm⟩
      exact Odd.of_dvd_nat ⟨j, rfl⟩ (hj'.trans (hu j).1)

/-- **Sums with positive signs.** Let `N` be odd. If `u k` is a divisor of `k` coprime to `N`
with odd cofactor, then `∏ (1 + q ^ u k)` over `1 ≤ k ≤ n` divides the sum. -/
theorem pos_dvd (N r m n : ℕ) (hN : Odd N) (u v : ℕ → ℕ)
    (hu : ∀ k, 0 < k → k = u k * v k ∧ Odd (v k) ∧ Nat.Coprime (u k) N) :
    ∏ k ∈ range n, (1 + (X : ℤ[X]) ^ u (k + 1)) ∣
      ∑ j ∈ range (n + 1), X ^ (2 * r * j ^ 2 + (2 * m + 1) * j) * gb (X ^ (2 * N)) n j := by
  have hpos : ∀ k, 0 < u (k + 1) := fun k => Nat.pos_of_ne_zero fun h => by
    have := (hu (k + 1) (by omega)).1
    rw [h] at this
    omega
  rw [prod_congr rfl fun k _ => one_add_eq_prod (hpos k)]
  refine assemble (fun j _ => by simp) fun D hD => ?_
  change _ ∣ posSum N r m n
  -- a member of the index set has the form `2 c` with `u / c` odd
  have key : ∀ k, D ∈ (2 * u (k + 1)).divisors \ (u (k + 1)).divisors →
      ∃ c a, D = 2 * c ∧ 0 < c ∧ Nat.Coprime N c ∧ k + 1 = c * (2 * a + 1) := by
    intro k hk
    simp only [mem_sdiff, Nat.mem_divisors, not_and_or, not_not] at hk
    obtain ⟨⟨h1, -⟩, h2⟩ := hk
    have h2 : ¬ D ∣ u (k + 1) := h2.resolve_right (hpos k).ne'
    have hev : Even D := by
      by_contra ho
      exact h2 ((Nat.Coprime.dvd_mul_left
        (Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 ho))).1 h1)
    obtain ⟨c, rfl⟩ := even_iff_two_dvd.1 hev
    obtain ⟨e, he⟩ := (Nat.mul_dvd_mul_iff_left (by norm_num)).1 h1
    obtain ⟨h3, h4, h5⟩ := hu (k + 1) (by omega)
    have hoe : Odd e := by
      by_contra hne
      obtain ⟨f, rfl⟩ := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hne)
      exact h2 ⟨f, by rw [he]; ring⟩
    obtain ⟨a, ha⟩ := hoe.mul h4
    exact ⟨c, a, rfl, by omega, (h5.coprime_dvd_left ⟨e, he⟩).symm, by rw [h3, he, ← ha]; ring⟩
  rcases (Finset.eq_empty_or_nonempty
    {k ∈ range n | D ∈ (2 * u (k + 1)).divisors \ (u (k + 1)).divisors}) with h0 | ⟨k0, hk0⟩
  · rw [h0, card_empty, pow_zero]
    exact one_dvd _
  · obtain ⟨c, -, rfl, hc, hcN, -⟩ := key k0 (mem_filter.1 hk0).2
    refine (pow_dvd_pow _ ?_).trans (pos_local hc hN hcN r m n)
    rw [← card_range ((n / c + 1) / 2)]
    have key' : ∀ k, 2 * c ∈ (2 * u (k + 1)).divisors \ (u (k + 1)).divisors →
        k + 1 = c * (2 * ((k + 1) / c / 2) + 1) := by
      intro k hk
      obtain ⟨c', a, h1, -, -, h2⟩ := key k hk
      obtain rfl : c = c' := by omega
      have h3 : (k + 1) / c = 2 * a + 1 := by rw [h2, Nat.mul_div_cancel_left _ hc]
      rw [h3, show (2 * a + 1) / 2 = a by omega, ← h2]
    refine card_le_card_of_injOn (fun k => (k + 1) / c / 2) ?_ ?_
    · intro k hk
      have hk := mem_filter.1 (mem_coe.1 hk)
      have h2 := key' k hk.2
      have h3 := mem_range.1 hk.1
      simp only [coe_range, Set.mem_Iio]
      exact half_lt hc (by rw [← h2]; omega)
    · intro a ha b hb hab
      have h2 := key' a (mem_filter.1 (mem_coe.1 ha)).2
      have h3 := key' b (mem_filter.1 (mem_coe.1 hb)).2
      simp only at hab
      rw [hab, ← h3] at h2
      omega

/-! ### Cigler's conjectures -/

/-- Conjecture 3.1 of the 2015 preprint (divisibility); the case `r = 0` is Conjecture 2.1 of
arXiv:1602.07850. -/
theorem cigler_two_pow (k r m n : ℕ) :
    ∏ j ∈ range ((n + 1) / 2), (1 - (X : ℤ[X]) ^ (2 * j + 1)) ∣
      ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ 2 ^ k) n j :=
  alt_dvd (2 ^ k) r m n id fun j =>
    ⟨dvd_rfl, Nat.Coprime.pow_right k (Nat.coprime_two_right.2 ⟨j, rfl⟩)⟩

/-- Conjecture 3.3 of the 2015 preprint; the case `r = 0` is Conjecture 2.2 of
arXiv:1602.07850. -/
theorem cigler_prime {p : ℕ} (hp : p.Prime) (r m n : ℕ) :
    ∏ j ∈ range ((n + 1) / 2),
        (1 - (X : ℤ[X]) ^ ((2 * j + 1) / p ^ (2 * j + 1).factorization p)) ∣
      ∑ j ∈ range (n + 1), (-1) ^ j * X ^ (r * j ^ 2 + m * j) * gb (X ^ p) n j :=
  alt_dvd p r m n (fun k => k / p ^ k.factorization p) fun j =>
    ⟨Nat.ordCompl_dvd _ _, (Nat.coprime_ordCompl hp (by omega)).symm⟩

/-- Conjecture 3.4 of the 2015 preprint (divisibility), which is Conjecture 2.3 of
arXiv:1602.07850. -/
theorem cigler_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m n : ℕ) :
    ∏ k ∈ range n, (1 + (X : ℤ[X]) ^ ((k + 1) / p ^ (k + 1).factorization p)) ∣
      ∑ j ∈ range (n + 1), X ^ ((2 * m + 1) * j) * gb (X ^ (2 * p)) n j := by
  have h := pos_dvd p 0 m n (hp.odd_of_ne_two hp2) (fun k => k / p ^ k.factorization p)
    (fun k => p ^ k.factorization p) fun k hk =>
      ⟨(Nat.div_mul_cancel (Nat.ordProj_dvd k p)).symm, (hp.odd_of_ne_two hp2).pow,
        (Nat.coprime_ordCompl hp hk.ne').symm⟩
  simpa using h

/-- The recursive definition of `gb` agrees with the quotient formula. -/
theorem gb_mul_prod {R : Type*} [CommRing R] (Q : R) (k : ℕ) : ∀ n, k ≤ n →
    gb Q n k * ∏ i ∈ range k, (Q ^ (i + 1) - 1) = ∏ i ∈ range k, (Q ^ (n - i) - 1) := by
  induction k with
  | zero => intro n _; cases n <;> simp [gb]
  | succ k ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [prod_range_succ, prod_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [← ih n (by omega)]
    linear_combination (∏ i ∈ range k, (Q ^ (i + 1) - 1)) * gb_absorb Q n k

end QDiv
