import Proofs.ContactGeo
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Regions in which the distribution of (bottom, left) depends only on the sum

This is Conjecture 6.7 of Elizalde and Rubey.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

/-- The path `E^n N^n`. -/
def low (n : ℕ) : Finset ℕ := range (2 * n) \ range n

/-- The number of paths with `i` bottom contacts and `j` left contacts depends only on `i + j`. -/
def SumOnly (m : ℕ) (T B : Finset ℕ) : Prop :=
  ∀ i j i' j', i + j = i' + j' →
    cnt m T B (fun P => ec m P B) (fun P => nc m P T) i j =
      cnt m T B (fun P => ec m P B) (fun P => nc m P T) i' j'

/-- The number of sets with given corank and nullity. -/
def N (m : ℕ) (T B : Finset ℕ) (a b : ℕ) : ℕ :=
  ((range m).powerset.filter fun A => T.card - rk m T B A = a ∧ A.card - rk m T B A = b).card

/-! ### From paths to sets -/

lemma ec_le (m : ℕ) {P Q : Finset ℕ} (hP : P ⊆ range m) : ec m P Q + P.card ≤ m := by
  have h1 : ec m P Q ≤ (range m \ P).card := card_le_card fun i hi => by
    simp only [mem_filter] at hi; exact mem_sdiff.2 ⟨hi.1, hi.2.1⟩
  have h2 := card_le_card hP
  rw [card_sdiff_of_subset hP, card_range] at h1
  rw [card_range] at h2
  omega

lemma nc_le (m : ℕ) (P Q : Finset ℕ) : nc m P Q ≤ P.card :=
  card_le_card fun i hi => (mem_filter.1 hi).2.1

lemma nc_self {m : ℕ} {P : Finset ℕ} (hP : P ⊆ range m) : nc m P P = P.card := by
  rw [nc]; congr 1; ext i
  simp only [mem_filter, and_true]
  exact ⟨fun h => h.2.1, fun h => ⟨hP h, h, h⟩⟩

lemma ec_self {m : ℕ} {P : Finset ℕ} (hP : P ⊆ range m) : ec m P P + P.card = m := by
  have h2 := card_le_card hP
  rw [card_range] at h2
  have : ec m P P = (range m \ P).card := by
    rw [ec]; congr 1; ext i
    simp only [mem_filter, and_true, mem_sdiff]
    tauto
  rw [this, card_sdiff_of_subset hP, card_range]
  omega

lemma cnt_pos {m : ℕ} {f g : Finset ℕ → ℕ} {a b : ℕ} :
    0 < cnt m T B f g a b ↔ ∃ P ∈ Paths m T B, f P = a ∧ g P = b := by
  rw [cnt, card_pos]
  exact ⟨fun ⟨P, hP⟩ => ⟨P, (mem_filter.1 hP).1, (mem_filter.1 hP).2⟩,
    fun ⟨P, h1, h2⟩ => ⟨P, mem_filter.2 ⟨h1, h2⟩⟩⟩

lemma SumOnly.len {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) : m = 2 * T.card := by
  have h1 := (cnt_pos (f := fun P => ec m P B) (g := fun P => nc m P T)).2 ⟨T, T_mem hR, rfl, rfl⟩
  have h2 := (cnt_pos (f := fun P => ec m P B) (g := fun P => nc m P T)).2 ⟨B, B_mem hR, rfl, rfl⟩
  rw [h _ _ (ec m T B + nc m T T) 0 (by simp)] at h1
  rw [h _ _ 0 (ec m B B + nc m B T) (by simp)] at h2
  obtain ⟨P, hP, h3, -⟩ := cnt_pos.1 h1
  obtain ⟨Q, hQ, -, h4⟩ := cnt_pos.1 h2
  have hP := mem_Paths.1 hP
  have hQ := mem_Paths.1 hQ
  have h5 := ec_le m (Q := B) hP.1
  have h6 := nc_le m Q T
  have h7 := nc_self hR.subT
  have h8 := ec_self hR.subB
  have h9 := hR.card
  omega

open Polynomial in
/-- The generating polynomial of the sets. -/
lemma coeff_sets (m : ℕ) (T B : Finset ℕ) (a b : ℕ) :
    ((∑ A ∈ (range m).powerset, (X : ℤ[X][X]) ^ (T.card - rk m T B A) *
      (C X) ^ (A.card - rk m T B A)).coeff a).coeff b = (N m T B a b : ℤ) := by
  rw [finsetSum_coeff, finsetSum_coeff, N, card_filter]
  push_cast
  refine sum_congr rfl fun A _ => ?_
  rw [← C_pow, coeff_X_pow_mul']
  by_cases h1 : T.card - rk m T B A = a
  · subst h1
    rw [if_pos le_rfl, Nat.sub_self, coeff_C_zero, coeff_X_pow]
    simp [eq_comm]
  · by_cases h3 : T.card - rk m T B A ≤ a
    · rw [if_pos h3, coeff_C_ne_zero (by omega)]; simp [h1]
    · simp [h3, h1]

/-- If the numbers of paths depend only on the sum, then the generating function has a simple
form. -/
lemma SumOnly.gen {m : ℕ} (h : SumOnly m T B) {R : Type*} [CommRing R] (u v : R) :
    (u - v) * ∑ P ∈ Paths m T B, u ^ ec m P B * v ^ nc m P T =
      ∑ k ∈ range (2 * m + 1), (cnt m T B (fun P => ec m P B) (fun P => nc m P T) k 0 : R) *
        (u ^ (k + 1) - v ^ (k + 1)) := by
  have h1 : ∑ P ∈ Paths m T B, u ^ ec m P B * v ^ nc m P T =
      ∑ k ∈ range (2 * m + 1), ∑ p ∈ antidiagonal k,
        (cnt m T B (fun P => ec m P B) (fun P => nc m P T) p.1 p.2 : R) * (u ^ p.1 * v ^ p.2) := by
    have h2 : ∀ P ∈ Paths m T B, u ^ ec m P B * v ^ nc m P T =
        ∑ k ∈ range (2 * m + 1), ∑ p ∈ antidiagonal k,
          if ec m P B = p.1 ∧ nc m P T = p.2 then u ^ p.1 * v ^ p.2 else 0 := by
      intro P hP
      have h3 := (mem_Paths.1 hP).1
      have h4 := ec_le m (Q := B) h3
      have h5 := nc_le m P T
      rw [sum_eq_single_of_mem (ec m P B + nc m P T) (mem_range.2 (by omega)),
        sum_eq_single_of_mem (ec m P B, nc m P T) (by simp)]
      · simp
      · rintro ⟨p, q⟩ - h6
        rw [if_neg]
        rintro ⟨h7, h8⟩
        exact h6 (by simp only at h7 h8; rw [h7, h8])
      · intro k _ hk
        refine sum_eq_zero fun p hp => if_neg ?_
        rintro ⟨h7, h8⟩
        have := mem_antidiagonal.1 hp
        omega
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [cnt, card_filter]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  rw [h1, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h2 : ∑ p ∈ antidiagonal k,
        (cnt m T B (fun P => ec m P B) (fun P => nc m P T) p.1 p.2 : R) * (u ^ p.1 * v ^ p.2) =
      (cnt m T B (fun P => ec m P B) (fun P => nc m P T) k 0 : R) *
        ∑ i ∈ range (k + 1), u ^ i * v ^ (k - i) := by
    rw [mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i hi => ?_
    rw [h i (k - i) k 0 (by have := mem_range.1 hi; omega)]
  have h3 := (Commute.all u v).mul_geom_sum₂ (k + 1)
  simp only [Nat.add_sub_cancel] at h3
  rw [h2, ← h3]
  ring

open Polynomial in
lemma SumOnly.shift {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) (a b : ℕ) :
    N m T B (a + 1) b = N m T B a (b + 1) := by
  have h1 := h.gen (R := ℤ[X][X]) (1 + C X) (1 + X)
  rw [contact_formula (X : ℤ[X][X]) (C X) hR] at h1
  set c : ℕ → ℤ := fun k => (cnt m T B (fun P => ec m P B) (fun P => nc m P T) k 0 : ℤ)
  let f : ℤ[X] := ∑ k ∈ range (2 * m + 1), C (c k) * (1 + X) ^ (k + 1)
  have h2 : ∑ k ∈ range (2 * m + 1),
      ((cnt m T B (fun P => ec m P B) (fun P => nc m P T) k 0 : ℕ) : ℤ[X][X]) *
        ((1 + C X) ^ (k + 1) - (1 + X) ^ (k + 1)) = C f - Polynomial.map (C : ℤ →+* ℤ[X]) f := by
    simp only [f, map_sum, Polynomial.map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp [c]
    ring
  rw [h2] at h1
  have h3 := congrArg (fun p : ℤ[X][X] => (p.coeff (a + 1)).coeff (b + 1)) h1
  have h4 : ((1 : ℤ[X][X]) + C X - (1 + X)) = C X - X := by ring
  simp only [h4, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_sets, coeff_C_succ,
    coeff_map, coeff_zero, sub_zero] at h3
  have h5 : (N m T B (a + 1) b : ℤ) - N m T B a (b + 1) = 0 := by simpa using h3
  omega

lemma SumOnly.N_eq {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) (a b : ℕ) :
    N m T B a b = N m T B 0 (a + b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih => rw [h.shift hR, ih]; congr 1; omega

lemma N_pos {m a b : ℕ} : 0 < N m T B a b ↔
    ∃ A ⊆ range m, T.card - rk m T B A = a ∧ A.card - rk m T B A = b := by
  rw [N, card_pos]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, mem_powerset.1 (mem_filter.1 hA).1, (mem_filter.1 hA).2⟩,
    fun ⟨A, h1, h2⟩ => ⟨A, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩⟩⟩

lemma SumOnly.N_top {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) {a b : ℕ}
    (hab : T.card < a + b) : N m T B a b = 0 := by
  by_contra h1
  have h2 : N m T B a b = N m T B (a + b) 0 := by rw [h.N_eq hR, h.N_eq hR (a + b) 0, add_zero]
  rw [h2] at h1
  obtain ⟨A, -, h3, -⟩ := N_pos.1 (Nat.pos_of_ne_zero h1)
  omega

lemma SumOnly.extremal {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) : Extremal m T B := by
  have hlen := h.len hR
  have hle : ∀ A ⊆ range m, A.card ≤ 2 * rk m T B A := by
    intro A hA
    by_contra h1
    have h2 := rk_le (T := T) (B := B) m A
    have h3 := rk_le_card (T := T) (B := B) m A
    have h4 := (N_pos (T := T) (B := B)).2 ⟨A, hA, rfl, rfl⟩
    rw [h.N_top hR (by omega)] at h4
    omega
  have hfull : rk m T B (range m) = T.card := by
    rw [rk_prefix hR le_rfl, ht_eq_card hR.subT]
  -- the numbers on the top level
  have h1 : ∀ k ≤ T.card, N m T B (T.card - k) k = 1 := by
    intro k hk
    rw [h.N_eq hR, show T.card - k + k = T.card by omega, N, card_eq_one]
    refine ⟨range m, ?_⟩
    ext A
    rw [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨h2, h3, h4⟩
      have h5 := rk_le (T := T) (B := B) m A
      have h6 := rk_le_card (T := T) (B := B) m A
      exact eq_of_subset_of_card_le h2 (by rw [card_range]; omega)
    · rintro rfl
      rw [hfull, card_range]
      exact ⟨subset_rfl, by omega, by omega⟩
  refine ⟨hlen, hle, fun k hk => ?_, fun A A' hA hA' hr => ?_, fun k => ?_⟩
  · obtain ⟨A, h2, h3, h4⟩ := N_pos.1 (by rw [h1 k hk]; exact one_pos)
    have h5 := rk_le (T := T) (B := B) m A
    have h6 := rk_le_card (T := T) (B := B) m A
    exact ⟨A, ⟨h2, by omega⟩, by omega⟩
  · have h5 := rk_le (T := T) (B := B) m A
    have h2 := (h1 (rk m T B A) h5).le
    rw [N, card_le_one] at h2
    exact h2 A (mem_filter.2 ⟨mem_powerset.2 hA.1, rfl, by have := hA.2; omega⟩) A'
      (mem_filter.2 ⟨mem_powerset.2 hA'.1, by omega, by have := hA'.2; omega⟩)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [filter_eq_empty_iff.2 (by intro A _ h2; omega), card_empty]; omega
    rcases Nat.lt_or_ge T.card k with hk' | hk'
    · rw [filter_eq_empty_iff.2 (by
        intro A _ h2; have := rk_le (T := T) (B := B) m A; omega), card_empty]; omega
    have h2 : ((range m).powerset.filter fun A => rk m T B A = k ∧ A.card + 1 = 2 * k).card ≤
        N m T B (T.card - k) (k - 1) := by
      refine card_le_card fun A hA => ?_
      rw [mem_filter] at hA ⊢
      exact ⟨hA.1, by omega, by omega⟩
    refine h2.trans ?_
    rw [h.N_eq hR]
    have h3 : N m T B 0 (T.card - k + (k - 1)) ≤ (powersetCard (m - 1) (range m)).card := by
      refine card_le_card fun A hA => ?_
      rw [mem_filter, mem_powerset] at hA
      have := rk_le (T := T) (B := B) m A
      have := rk_le_card (T := T) (B := B) m A
      exact mem_powersetCard.2 ⟨hA.1, by omega⟩
    rw [card_powersetCard, card_range] at h3
    have h4 : m.choose (m - 1) = m := by
      obtain ⟨m, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
      simp
    omega

/-- The number of paths is determined by the length. -/
lemma SumOnly.card_paths {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) :
    (Paths m T B).card + m.choose (T.card + 2) = m.choose T.card := by
  have h0 : (Paths m T B).card = N m T B 0 0 := by
    have := contact_formula (0 : ℤ) 0 hR
    simp only [add_zero, one_pow, mul_one, sum_const, nsmul_eq_mul] at this
    have h1 : ∑ A ∈ (range m).powerset,
        (0 : ℤ) ^ (T.card - rk m T B A) * 0 ^ (A.card - rk m T B A) = N m T B 0 0 := by
      rw [N, card_filter]
      push_cast
      refine sum_congr rfl fun A _ => ?_
      by_cases h1 : T.card - rk m T B A = 0 <;> by_cases h2 : A.card - rk m T B A = 0 <;>
        simp [h1, h2]
    rw [h1] at this
    exact_mod_cast this
  have key : ∀ d, m.choose (T.card + d) = ∑ a ∈ range (T.card + 1), N m T B a (a + d) := by
    intro d
    rw [← card_range m, ← card_powersetCard, card_range,
      card_eq_sum_card_fiberwise (f := fun A => T.card - rk m T B A) (t := range (T.card + 1))]
    · refine sum_congr rfl fun a ha => ?_
      rw [N]
      congr 1
      ext A
      have := rk_le (T := T) (B := B) m A
      have := rk_le_card (T := T) (B := B) m A
      have := mem_range.1 ha
      simp only [mem_filter, mem_powersetCard, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · intro A _
      simp only [coe_range, Set.mem_Iio]
      omega
  have h1 := key 0
  rw [sum_range_succ', add_zero] at h1
  rw [h1, key 2, sum_range_succ, h.N_top hR (by omega), h0, add_zero, add_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [h.shift hR]

/-! ### The two special regions -/

lemma ht_evens (n : ℕ) : ∀ i ≤ 2 * n, ht (evens n) i = (i + 1) / 2 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    by_cases h2 : i % 2 = 0
    · rw [ht_succ_mem (by simp [evens, h2]; omega), h1]; omega
    · rw [ht_succ_notMem (by simp [evens, h2]), h1]; omega

lemma ht_low (n : ℕ) : ∀ i ≤ 2 * n, ht (low n) i = i - n := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    by_cases h2 : n ≤ i
    · rw [ht_succ_mem (by simp [low]; omega), h1]; omega
    · rw [ht_succ_notMem (by simp [low]; omega), h1]; omega

lemma region_low (n : ℕ) : Region (2 * n) (evens n) (low n) where
  subT := filter_subset _ _
  subB := sdiff_subset
  card := by
    have h1 := ht_evens n (2 * n) le_rfl
    have h2 := ht_low n (2 * n) le_rfl
    rw [ht_eq_card (show evens n ⊆ range (2 * n) from filter_subset _ _)] at h1
    rw [ht_eq_card (show low n ⊆ range (2 * n) from sdiff_subset)] at h2
    omega
  lt i h1 h2 := by rw [ht_evens n i h2.le, ht_low n i h2.le]; omega

lemma card_evens (n : ℕ) : (evens n).card = n := by
  have h1 := ht_evens n (2 * n) le_rfl
  rw [ht_eq_card (show evens n ⊆ range (2 * n) from filter_subset _ _)] at h1
  omega

section special

variable {R : Type*} [CommRing R]

/-- Weights for top and right contacts. -/
def eT (T : Finset ℕ) (x : R) (j g : ℕ) : R := if j ∉ T ∧ g = ht T j then x else 1

/-- Weights for top and right contacts. -/
def vB (B : Finset ℕ) (y : R) (j g : ℕ) : R := if j ∈ B ∧ g = ht B j then y else 1

/-- The weighted sum to the point with `c` east steps and `h` north steps. -/
def w (n : ℕ) (x y : R) (c h : ℕ) : R :=
  W (evens n) (low n) (eT (evens n) x) (vB (low n) y) (c + h) h

variable (n : ℕ) (x y : R)

lemma w_zero {c : ℕ} (hc : c ≤ n) : w n x y c 0 = 1 := by
  induction c with
  | zero => exact W_zero _ _
  | succ c ih =>
    have h1 := ht_evens n (c + 1) (by omega)
    have h2 := ht_low n (c + 1) (by omega)
    have h3 := ht_evens n c (by omega)
    have h4 : eT (evens n) x c 0 = 1 := by
      refine if_neg ?_
      rintro ⟨h5, h6⟩
      have h7 : c = 0 := by omega
      subst h7
      exact h5 (by simp [evens]; omega)
    have h5 := W_succ_zero (T := evens n) (B := low n) (eT (evens n) x) (vB (low n) y) (i := c)
      ⟨by omega, by omega⟩
    rw [h4, mul_one] at h5
    exact h5.trans (ih (by omega))

/-- Steps below the diagonal. -/
lemma w_step {c h : ℕ} (hc : c + 1 ≤ n) (hh : h + 1 ≤ c + 1) :
    w n x y (c + 1) (h + 1) =
      (if h = c then x else 1) * w n x y c (h + 1) + (if c + 1 = n then y else 1) *
        w n x y (c + 1) h := by
  have h1 := ht_evens n (c + 1 + h + 1) (by omega)
  have h2 := ht_low n (c + 1 + h + 1) (by omega)
  have h3 := ht_evens n (c + 1 + h) (by omega)
  have h4 := ht_low n (c + 1 + h) (by omega)
  have h5 := W_succ_succ (T := evens n) (B := low n) (eT (evens n) x) (vB (low n) y)
    (i := c + 1 + h) (h := h) ⟨by omega, by omega⟩
  have h6 : eT (evens n) x (c + 1 + h) (h + 1) = if h = c then x else 1 := by
    unfold eT
    refine if_congr ?_ rfl rfl
    rw [h3]
    simp only [evens, mem_filter, mem_range]
    omega
  have h7 : vB (low n) y (c + 1 + h) h = if c + 1 = n then y else 1 := by
    unfold vB
    refine if_congr ?_ rfl rfl
    rw [h4]
    simp only [low, mem_sdiff, mem_range]
    omega
  rw [h6, h7] at h5
  rw [w, w, w, show c + (h + 1) = c + 1 + h by omega]
  refine h5.trans ?_
  ring

/-- The highest point of a column is reached by a north step. -/
lemma w_diag {c : ℕ} (hc : c + 1 ≤ n) : w n x y c (c + 1) = w n x y c c := by
  have h1 := ht_evens n (c + c + 1) (by omega)
  have h2 := ht_low n (c + c + 1) (by omega)
  have h3 := ht_evens n (c + c) (by omega)
  have h4 := ht_low n (c + c) (by omega)
  have h5 := W_succ_succ (T := evens n) (B := low n) (eT (evens n) x) (vB (low n) y)
    (i := c + c) (h := c) ⟨by omega, by omega⟩
  have h7 : vB (low n) y (c + c) c = 1 := if_neg fun h => by
    have h8 := h.1
    have h9 := h.2
    rw [h4] at h9
    simp only [low, mem_sdiff, mem_range] at h8
    omega
  rw [W_of_not_reg _ _ (i := c + c) (h := c + 1) (fun h => by have := h.2; rw [h3] at this; omega), h7, zero_mul,
    zero_add, mul_one] at h5
  exact h5

/-- `w (c, h + 1) - x w (c, h)` does not depend on `x` if `c < n`. -/
lemma w_const : ∀ c, c + 1 ≤ n → ∀ h, h + 1 ≤ c →
    w n x y c (h + 1) - x * w n x y c h = w n y x c (h + 1) - y * w n y x c h := by
  intro c
  induction c with
  | zero => intro _ h hh; omega
  | succ c ihc =>
    intro hc h
    induction h with
    | zero =>
      intro _
      have e1 := w_step n x y (show c + 1 ≤ n by omega) (h := 0) (by omega)
      have e2 := w_step n y x (show c + 1 ≤ n by omega) (h := 0) (by omega)
      rw [if_neg (show ¬ c + 1 = n by omega)] at e1 e2
      have z := fun x y => w_zero n x y (R := R) (show c + 1 ≤ n by omega)
      have z' := fun x y => w_zero n x y (R := R) (show c ≤ n by omega)
      rw [z] at e1 e2 ⊢
      rw [z]
      by_cases h0 : 0 = c
      · subst h0
        have d := fun x y => w_diag n x y (R := R) (c := 0) (by omega)
        rw [if_pos rfl, d, z'] at e1 e2
        linear_combination e1 - e2
      · rw [if_neg h0] at e1 e2
        have := ihc (by omega) 0 (by omega)
        rw [z', z'] at this
        linear_combination e1 - e2 + this
    | succ h ihh =>
      intro hh
      have ih := ihh (by omega)
      have e1 := w_step n x y (show c + 1 ≤ n by omega) (h := h + 1) (by omega)
      have e2 := w_step n y x (show c + 1 ≤ n by omega) (h := h + 1) (by omega)
      have e3 := w_step n x y (show c + 1 ≤ n by omega) (h := h) (by omega)
      have e4 := w_step n y x (show c + 1 ≤ n by omega) (h := h) (by omega)
      rw [if_neg (show ¬ c + 1 = n by omega)] at e1 e2 e3 e4
      rw [if_neg (show ¬ h = c by omega)] at e3 e4
      by_cases h0 : h + 1 = c
      · rw [if_pos h0] at e1 e2
        have d := fun x y => w_diag n x y (R := R) (c := c) (by omega)
        rw [← h0] at d
        rw [← h0] at e1 e2 e3 e4 ih ⊢
        rw [d] at e1 e2
        linear_combination e1 - e2 - x * e3 + y * e4 + ih
      · rw [if_neg h0] at e1 e2
        have := ihc (by omega) (h + 1) (by omega)
        linear_combination e1 - e2 - x * e3 + y * e4 + ih + this

lemma w_last (hn : 0 < n) : (x - y) * w n x y n n =
    x * (x * w n x y (n - 1) n) - y * (y * w n y x (n - 1) n) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : ∀ h ≤ c, (x - y) * w (c + 1) x y (c + 1) h =
      x * w (c + 1) x y c h - y * w (c + 1) y x c h := by
    intro h
    induction h with
    | zero =>
      intro _
      rw [w_zero _ _ _ le_rfl, w_zero _ _ _ (by omega), w_zero _ _ _ (by omega)]
      ring
    | succ h ih =>
      intro hh
      have e1 := w_step (c + 1) x y le_rfl (h := h) (by omega)
      rw [if_neg (show ¬ h = c by omega), if_pos rfl] at e1
      have e2 := w_const (c + 1) x y c le_rfl h (by omega)
      linear_combination (x - y) * e1 + y * ih (by omega) - y * e2
  have e1 := w_step (c + 1) x y le_rfl (h := c) (by omega)
  rw [if_pos rfl, if_pos rfl] at e1
  have d := fun x y => w_diag (c + 1) x y (R := R) (c := c) (by omega)
  rw [d] at e1 ⊢
  rw [d]
  linear_combination (x - y) * e1 + y * key c le_rfl

lemma w_eq_sum : w n x y n n = ∑ P ∈ Paths (2 * n) (evens n) (low n),
    x ^ ec (2 * n) P (evens n) * y ^ nc (2 * n) P (low n) := by
  rw [w, ← two_mul, Paths_eq, card_evens]
  change ∑ P ∈ PP (evens n) (low n) (2 * n) n, wt _ _ (2 * n) P = _
  refine sum_congr rfl fun P _ => ?_
  rw [wt, ec, nc, ← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ P <;> simp [hj, eT, vB]

end special

open Polynomial in
/-- The value of a polynomial expression in `x` only. -/
lemma w_map (n : ℕ) (hn : 0 < n) : ∃ f : ℤ[X],
    X * (X * w n (X : ℤ[X][X]) (C X) (n - 1) n) = Polynomial.map (C : ℤ →+* ℤ[X]) f ∧
    C X * (C X * w n (C X : ℤ[X][X]) X (n - 1) n) = C f := by
  -- before the last column the weight of the right contacts does not occur
  have key : ∀ {S : Type} [CommRing S] (φ : ℤ[X] →+* S) (z : S) (i h : ℕ), i < n + h →
      W (evens n) (low n) (eT (evens n) (φ X)) (vB (low n) z) i h =
        φ (W (evens n) (low n) (eT (evens n) X) (vB (low n) 1) i h) := by
    intro S _ φ z i
    induction i with
    | zero =>
      intro h _
      rcases h with _ | h
      · rw [W_zero, W_zero, map_one]
      · have : ¬ Reg (evens n) (low n) 0 (h + 1) := fun h1 => by have := h1.2; simp at this
        rw [W_of_not_reg _ _ this, W_of_not_reg _ _ this, map_zero]
    | succ i ih =>
      intro h hi
      have e : ∀ g, φ (eT (evens n) X i g) = eT (evens n) (φ X) i g := by
        intro g; unfold eT; split_ifs <;> simp
      by_cases h1 : Reg (evens n) (low n) (i + 1) h
      · rcases h with _ | h
        · rw [W_succ_zero _ _ h1, W_succ_zero _ _ h1, map_mul, ih 0 (by omega), e]
        · rw [W_succ_succ _ _ h1, W_succ_succ _ _ h1, map_add, map_mul, map_mul,
            ih (h + 1) (by omega), e]
          congr 1
          rcases Nat.lt_or_ge i (n + h) with h2 | h2
          · rw [ih h h2]
            congr 1
            have h3 : ¬ (i ∈ low n ∧ h = ht (low n) i) := by
              rintro ⟨h3, h4⟩
              simp only [low, mem_sdiff, mem_range] at h3
              rw [ht_low n i (by omega)] at h4
              omega
            rw [vB, vB, if_neg h3, if_neg h3, map_one]
          · omega
      · rw [W_of_not_reg _ _ h1, W_of_not_reg _ _ h1, map_zero]
  refine ⟨X * (X * W (evens n) (low n) (eT (evens n) X) (vB (low n) 1) (n - 1 + n) n), ?_, ?_⟩
  · have h1 := key (mapRingHom (C : ℤ →+* ℤ[X])) (C X) (n - 1 + n) n (by omega)
    simp only [coe_mapRingHom, map_X] at h1
    rw [w, h1]; simp
  · have h1 := key (C : ℤ[X] →+* ℤ[X][X]) X (n - 1 + n) n (by omega)
    rw [w, h1]; simp

open Polynomial in
/-- The region between `(NE)^n` and `E^n N^n`. -/
theorem sumOnly_low (n : ℕ) : SumOnly (2 * n) (evens n) (low n) := by
  have hR := region_low n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ i j, 0 < i + j → cnt (2 * 0) (evens 0) (low 0) (fun P => ec (2 * 0) P (low 0))
        (fun P => nc (2 * 0) P (evens 0)) i j = 0 := by
      intro i j hij
      by_contra h
      obtain ⟨P, -, h1, h2⟩ := cnt_pos.1 (Nat.pos_of_ne_zero h)
      simp [ec, nc] at h1 h2
      omega
    intro i j i' j' h
    rcases Nat.eq_zero_or_pos (i + j) with h1 | h1
    · have : i = 0 ∧ j = 0 ∧ i' = 0 ∧ j' = 0 := by omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      rfl
    · rw [h0 i j h1, h0 i' j' (by omega)]
  have step : ∀ a b, cnt (2 * n) (evens n) (low n) (fun P => ec (2 * n) P (low n))
        (fun P => nc (2 * n) P (evens n)) (a + 1) b =
      cnt (2 * n) (evens n) (low n) (fun P => ec (2 * n) P (low n))
        (fun P => nc (2 * n) P (evens n)) a (b + 1) := by
    intro a b
    rw [← cnt_top_right hR, ← cnt_top_right hR]
    obtain ⟨f, h1, h2⟩ := w_map n hn
    have h3 := w_last n (X : ℤ[X][X]) (C X) hn
    rw [h1, h2, w_eq_sum] at h3
    have h4 := congrArg (fun p : ℤ[X][X] => (p.coeff (a + 1)).coeff (b + 1)) h3
    simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_gen, coeff_C_succ,
      coeff_map, coeff_zero, sub_zero] at h4
    omega
  have norm : ∀ a b, cnt (2 * n) (evens n) (low n) (fun P => ec (2 * n) P (low n))
        (fun P => nc (2 * n) P (evens n)) a b =
      cnt (2 * n) (evens n) (low n) (fun P => ec (2 * n) P (low n))
        (fun P => nc (2 * n) P (evens n)) 0 (a + b) := by
    intro a
    induction a with
    | zero => intro b; rw [zero_add]
    | succ a ih => intro b; rw [step, ih]; congr 1; omega
  intro i j i' j' h
  rw [norm, h, ← norm]

/-! ### Reflection and the main theorem -/

lemma SumOnly.rf {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) :
    SumOnly m (rf m B) (rf m T) := by
  have key : ∀ a b, cnt m (Contacts.rf m B) (Contacts.rf m T)
        (fun P => ec m P (Contacts.rf m T)) (fun P => nc m P (Contacts.rf m B)) a b =
      cnt m T B (fun P => ec m P B) (fun P => nc m P T) b a := by
    intro a b
    rw [cnt_rf hR]
    simp only [ec_rf, nc_rf]
    rw [cnt, cnt]
    congr 1
    exact filter_congr fun P _ => and_comm
  intro i j i' j' hij
  rw [key, key]
  exact h j i j' i' (by omega)

lemma rf_odds (n : ℕ) : rf (2 * n) (odds n) = evens n := by
  ext i; simp only [mem_rf, odds, evens, mem_filter, mem_range]; omega

lemma rf_evens (n : ℕ) : rf (2 * n) (evens n) = odds n := by
  ext i; simp only [mem_rf, odds, evens, mem_filter, mem_range]; omega

lemma rf_low (n : ℕ) : rf (2 * n) (low n) = range n := by
  ext i; simp only [mem_rf, low, mem_sdiff, mem_range]; omega

lemma rf_range (n : ℕ) : rf (2 * n) (range n) = low n := rfl

/-- If `T` is the staircase, then `B` is the lowest path. -/
lemma SumOnly.eq_low {m : ℕ} (h : SumOnly m T B) (hR : Region m T B) (hT : T = evens T.card) :
    B = low T.card := by
  have hlen := h.len hR
  obtain ⟨n, hn⟩ : ∃ n, n = T.card := ⟨_, rfl⟩
  rw [← hn] at hlen hT ⊢
  subst hlen
  have h1 := h.card_paths hR
  rw [← hn] at h1
  have h2 := (sumOnly_low n).card_paths (region_low n)
  rw [card_evens] at h2
  have h3 : Paths (2 * n) T B ⊆ Paths (2 * n) (evens n) (low n) := by
    intro P hP
    obtain ⟨h4, h5, h6⟩ := mem_Paths.1 hP
    rw [← hn] at h5
    refine mem_Paths.2 ⟨h4, by rw [card_evens, h5], fun i hi => ⟨?_, hT ▸ (h6 i hi).2⟩⟩
    have h7 := ht_lip P hi
    rw [ht_eq_card h4, h5] at h7
    rw [ht_low n i hi]
    omega
  have h4 := eq_of_subset_of_card_le h3 (by omega)
  have h5 := B_mem (region_low n)
  rw [← h4] at h5
  have h6 := (mem_Paths.1 h5).2.2
  have h7 := (mem_Paths.1 (h3 (B_mem hR))).2.2
  have h8 : ∀ i ≤ 2 * n, ht B i = ht (low n) i := fun i hi =>
    le_antisymm (h6 i hi).1 (h7 i hi).1
  ext i
  by_cases hi : i < 2 * n
  · rw [mem_iff_ht, mem_iff_ht, h8 i hi.le, h8 (i + 1) hi]
  · exact ⟨fun h => absurd (mem_range.1 (hR.subB h)) hi,
      fun h => absurd (mem_range.1 ((region_low n).subB h)) hi⟩

/-- **Conjecture 6.7 of Elizalde and Rubey.** Let `T` and `B` be two lattice paths that meet only
at their common ends. The number of paths between them with `i` bottom and `j` left contacts
depends only on `i + j` if and only if `T = N^n E^n` and `B = (EN)^n`, or `T = (NE)^n` and
`B = E^n N^n`, for some `n`. -/
theorem sumOnly_iff {m : ℕ} (hR : Region m T B) : SumOnly m T B ↔
    ∃ n, m = 2 * n ∧ (T = range n ∧ B = odds n ∨ T = evens n ∧ B = low n) := by
  constructor
  · intro h
    have hlen := h.len hR
    refine ⟨T.card, hlen, ?_⟩
    rcases (h.extremal hR).staircase hR with h1 | h1
    · exact Or.inr ⟨h1, h.eq_low hR h1⟩
    · left
      have hc : (Contacts.rf m B).card = T.card := by
        have := card_rf hR.subB; have := hR.card; omega
      obtain ⟨n, hn⟩ : ∃ n, n = T.card := ⟨_, rfl⟩
      rw [← hn] at hlen h1 hc ⊢
      subst hlen
      have h2 : Contacts.rf (2 * n) B = evens (Contacts.rf (2 * n) B).card := by
        rw [hc, h1, rf_odds]
      have h3 := (h.rf hR).eq_low hR.rf h2
      rw [hc] at h3
      refine ⟨?_, h1⟩
      rw [← rf_rf hR.subT, h3, rf_low]
  · rintro ⟨n, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have := (sumOnly_low n).rf (region_low n)
      rwa [rf_low, rf_evens] at this
    · exact sumOnly_low n

end Contacts
