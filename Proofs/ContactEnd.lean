import Proofs.ContactMain
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The end case of Conjecture 6.6 of Elizalde and Rubey

Let `x + y = x * y`. If the pairs (bottom, left) and (bottom, top) have the same joint distribution,
then the generating function of (bottom, top) is `(x * y) ^ n`. Its lowest coefficients show that
`T = (NE)^n` if `T` starts with `NE` and there is no other column of height one.
-/

namespace Contacts

open Finset

variable {T B : Finset ℕ}

section ring

variable {R : Type*} [CommRing R] {x y u : R} {m r : ℕ}

/-- The weights of the points of height at most `r`, if `T` starts with `(NE)^r`. -/
lemma V_low (hxy : x + y = x * y) (hR : Region m T B) (dT : ∀ i ≤ m, i ≤ 2 * ht T i)
    (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (hT : ∀ i ≤ 2 * r, ht T i = (i + 1) / 2) :
    ∀ i ≤ m, ∀ h ≤ r, Reg T B i h →
      V T B x y i h = if 2 * h ≤ i then x ^ (i - h) * y ^ h else (x * y) ^ (h - 1) := by
  intro i
  induction i with
  | zero =>
    intro _ h _ hreg
    obtain rfl : h = 0 := by have := hreg.2; simpa using this
    simp [V, W_zero]
  | succ i ih =>
    intro hi h hh hreg
    have ih := ih (by omega)
    have d1 := dT i (by omega)
    have d2 := dT (i + 1) hi
    have d3 := dB i (by omega)
    have sT := ht_step T i
    have sB := ht_step B i
    have mT : i ∈ T ↔ ht T (i + 1) = ht T i + 1 := mem_iff_ht
    have mB : i ∈ B ↔ ht B (i + 1) = ht B i + 1 := mem_iff_ht
    have hlt := fun h0 : 0 < i => hR.lt i h0 (by omega)
    have t1 := hT i
    have t2 := hT (i + 1)
    have t3 : 2 * r ≤ i → r ≤ ht T i := fun h0 => by
      have := ht_mono T h0
      rw [hT (2 * r) le_rfl] at this
      omega
    obtain ⟨g1, g2⟩ := id hreg
    rcases h with _ | h
    · have hw : eBT T B x y i 0 = x := by
        unfold eBT
        rw [ite_eq_left ⟨by rw [mB]; omega, by omega⟩, ite_eq_right (by rw [mT]; omega), mul_one]
      have h1 : V T B x y (i + 1) 0 = V T B x y i 0 * eBT T B x y i 0 := W_succ_zero _ _ hreg
      rw [h1, hw, ih 0 (by omega) ⟨by omega, by omega⟩]
      simp [pow_succ]
    · rw [V_north x y hreg]
      by_cases c1 : ht B i ≤ h
      · have c2 : 2 * h ≤ i := by omega
        rw [ih h (by omega) ⟨c1, by omega⟩, ite_eq_left c2]
        rcases lt_trichotomy i (2 * h + 1) with c3 | c3 | c3
        · obtain rfl : i = 2 * h := by omega
          rw [V_of_not x y (fun h0 => by have := h0.2; omega), ite_eq_right (by omega), mul_pow]
          simp [show 2 * h - h = h by omega]
        · have hw : eBT T B x y i (h + 1) = y := by
            unfold eBT
            rw [ite_eq_right (by omega), ite_eq_left ⟨by rw [mT]; omega, by omega⟩, one_mul]
          rw [hw, ih (h + 1) hh ⟨by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega)]
          subst c3
          rw [show h + 1 - 1 = h by omega, show 2 * h + 1 - h = h + 1 by omega,
            show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega]
          linear_combination (x ^ h * y ^ h) * hxy
        · have hw : eBT T B x y i (h + 1) = 1 := by
            unfold eBT
            rw [ite_eq_right (by omega), ite_eq_right (by rw [mT]; omega), one_mul]
          rw [hw, ih (h + 1) hh ⟨by omega, by omega⟩, ite_eq_left (by omega), ite_eq_left (by omega)]
          obtain ⟨k, rfl⟩ : ∃ k, i = h + 1 + k := ⟨i - (h + 1), by omega⟩
          rw [show h + 1 + k - (h + 1) = k by omega, show h + 1 + k - h = k + 1 by omega,
            show h + 1 + k + 1 - (h + 1) = k + 1 by omega]
          linear_combination (x ^ k * y ^ h) * hxy
      · have hw : eBT T B x y i (h + 1) = x := by
          unfold eBT
          rw [ite_eq_left ⟨by rw [mB]; omega, by omega⟩, ite_eq_right (by omega), mul_one]
        rw [V_of_not x y (i := i) (h := h) (fun h0 => c1 h0.1), hw,
          ih (h + 1) hh ⟨by omega, by omega⟩, ite_eq_left (by omega), ite_eq_left (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, i = h + 1 + k := ⟨i - (h + 1), by omega⟩
        rw [show h + 1 + k - (h + 1) = k by omega, show h + 1 + k + 1 - (h + 1) = k + 1 by omega]
        ring

lemma eBT_one {i h : ℕ} (h1 : ¬ (i ∉ B ∧ h = ht B i)) (h2 : ¬ (i ∉ T ∧ h = ht T i)) :
    eBT T B x y i h = 1 := by
  rw [eBT, ite_eq_right h1, ite_eq_right h2, one_mul]

lemma dvd_eBT (hx : u ∣ x) (hy : u ∣ y) {i h : ℕ}
    (h1 : (i ∉ B ∧ h = ht B i) ∨ (i ∉ T ∧ h = ht T i)) : u ∣ eBT T B x y i h := by
  rw [eBT]
  rcases h1 with h1 | h1
  · rw [ite_eq_left h1]; exact hx.mul_right _
  · rw [ite_eq_left h1]; exact hy.mul_left _

/-- The lowest term of the weights of the points above height `r`. The number `c` is positive on
the path that runs one unit below `T`. -/
lemma V_high (hxy : x + y = x * y) (hx : u ∣ x) (hy : u ∣ y) (hR : Region m T B)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i)
    (hT : ∀ i ≤ 2 * r, ht T i = (i + 1) / 2) (hm : 2 * r + 2 ≤ m) (h2 : ht T (2 * r + 2) = r + 2)
    (hN : ∀ k, r < k → 2 * k + 2 ≤ m → ht B (2 * k) = k → ht T (2 * k + 2) = k + 1 → False) :
    ∀ i ≤ m, ∀ h, r < h → Reg T B i h →
      ∃ c : ℕ, u ^ (2 * r + 1) ∣ V T B x y i h - x ^ r * y ^ r * c ∧
        (2 * r + 1 ≤ i → (i < m → h + 1 = ht T (i + 1)) → 1 ≤ c) := by
  have hu : u ^ (2 * r) ∣ x ^ r * y ^ r := by
    rw [two_mul, pow_add]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hx r) (pow_dvd_pow_of_dvd hy r)
  intro i
  induction i with
  | zero =>
    intro _ h hh hreg
    have := hreg.2
    simp only [ht_zero] at this
    omega
  | succ i ih =>
    intro hi h hh hreg
    have ih := ih (by omega)
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have d1 := dT i (by omega)
    have d2 := dT (i + 1) hi
    have d3 := dB i (by omega)
    have sT := ht_step T i
    have sB := ht_step B i
    have sT' := ht_step T (i + 1)
    have mT : i ∈ T ↔ ht T (i + 1) = ht T i + 1 := mem_iff_ht
    have hlt := fun h0 : 0 < i => hR.lt i h0 (by omega)
    have hlt' := hR.lt (i + 1) (by omega)
    obtain ⟨g1, g2⟩ := id hreg
    have hi2 : 2 * r ≤ i := by
      by_contra h0
      have := hT (i + 1) (by omega)
      omega
    have t0 := hT (2 * r) le_rfl
    have A1 : ∃ c : ℕ, u ^ (2 * r + 1) ∣
          V T B x y i (h + 1) * eBT T B x y i (h + 1) - x ^ r * y ^ r * c ∧
        (Reg T B i (h + 1) → ¬ ((i ∉ B ∧ h + 1 = ht B i) ∨ (i ∉ T ∧ h + 1 = ht T i)) →
          2 * r + 1 ≤ i → h + 1 + 1 = ht T (i + 1) → 1 ≤ c) := by
      by_cases hr : Reg T B i (h + 1)
      · obtain ⟨c, hc, hc'⟩ := ih (h + 1) hh hr
        by_cases hw : (i ∉ B ∧ h + 1 = ht B i) ∨ (i ∉ T ∧ h + 1 = ht T i)
        · refine ⟨0, ?_, fun _ h0 => absurd hw h0⟩
          have h3 : u ^ (2 * r) ∣ V T B x y i (h + 1) := by
            have h4 := dvd_add ((pow_dvd_pow u (Nat.le_succ (2 * r))).trans hc)
              (hu.mul_right (c : R))
            simpa using h4
          rw [Nat.cast_zero, mul_zero, sub_zero, pow_succ]
          exact mul_dvd_mul h3 (dvd_eBT hx hy hw)
        · refine ⟨c, ?_, fun _ _ h3 h4 => hc' h3 fun _ => h4⟩
          rw [eBT_one (fun h0 => hw (Or.inl h0)) (fun h0 => hw (Or.inr h0)), mul_one]
          exact hc
      · exact ⟨0, by simp [V_of_not x y hr], fun h0 => absurd h0 hr⟩
    have A2 : ∃ c : ℕ, u ^ (2 * r + 1) ∣ V T B x y i h - x ^ r * y ^ r * c ∧
        (Reg T B i h → ((h = r ∧ i = 2 * r) ∨
          (r < h ∧ 2 * r + 1 ≤ i ∧ h + 1 = ht T (i + 1))) → 1 ≤ c) := by
      by_cases hr : Reg T B i h
      · rcases Nat.lt_or_ge r h with h3 | h3
        · obtain ⟨c, hc, hc'⟩ := ih h h3 hr
          exact ⟨c, hc, fun _ h4 => hc' (by omega) fun _ => by omega⟩
        · obtain rfl : h = r := by omega
          rw [V_low hxy hR dT dB hT i (by omega) h le_rfl hr, ite_eq_left hi2]
          rcases hi2.eq_or_lt with h4 | h4
          · refine ⟨1, ?_, fun _ _ => le_rfl⟩
            subst h4
            simp [show 2 * h - h = h by omega]
          · refine ⟨0, ?_, fun _ h5 => by omega⟩
            rw [Nat.cast_zero, mul_zero, sub_zero]
            refine (pow_dvd_pow u (show 2 * h + 1 ≤ (i - h) + h by omega)).trans ?_
            rw [pow_add]
            exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)
      · exact ⟨0, by simp [V_of_not x y hr], fun h0 => absurd h0 hr⟩
    obtain ⟨c1, hc1, hp1⟩ := A1
    obtain ⟨c2, hc2, hp2⟩ := A2
    refine ⟨c1 + c2, ?_, fun h3 h4 => ?_⟩
    · rw [V_north x y hreg]
      have := dvd_add hc1 hc2
      push_cast
      convert this using 1
      ring
    · by_cases h5 : i + 1 = m
      · have h6 : ht T m = T.card := ht_eq_card hR.subT
        have h7 : ht B m = T.card := by rw [ht_eq_card hR.subB, hR.card]
        have h8 := ht_mono T hm
        rw [h5] at g1 g2
        have h9 : ht T (i + 1) = T.card := by rw [h5, h6]
        have := hp2 ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega, by omega⟩)
        omega
      · have h6 := h4 (by omega)
        have h7 := hlt' (by omega)
        by_cases h8 : i = 2 * r
        · subst h8
          have := hp2 ⟨by omega, by omega⟩ (Or.inl ⟨by omega, rfl⟩)
          omega
        · have h9 := ht_mono T (show 2 * r + 2 ≤ i + 1 by omega)
          by_cases h10 : ht T (i + 1) = h + 1
          · have := hp2 ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega, by omega⟩)
            omega
          · have := hp1 ⟨by omega, by omega⟩ (by
              rintro (⟨-, h11⟩ | ⟨h11, h12⟩)
              · have h12 := dT (i + 1 + 1) (by omega)
                obtain rfl : i = 2 * (h + 1) := by omega
                exact hN (h + 1) (by omega) (by omega) h11.symm (by
                  rw [show 2 * (h + 1) + 2 = 2 * (h + 1) + 1 + 1 by omega]; omega)
              · rw [mT] at h11; omega) (by omega) (by omega)
            omega

end ring

/-! ### The identity on the curve `x + y = x * y` -/

/-- The pairs (bottom, left) and (bottom, top) have the same joint distribution. -/
def Equi (m : ℕ) (T B : Finset ℕ) : Prop :=
  ∀ i j, cnt m T B (fun P => ec m P B) (fun P => nc m P T) i j =
    cnt m T B (fun P => ec m P B) (fun P => ec m P T) i j

lemma sum_eq_cnt {R : Type*} [CommRing R] (x y : R) (m : ℕ) (f g : Finset ℕ → ℕ) (N : ℕ)
    (hf : ∀ P ∈ Paths m T B, f P < N ∧ g P < N) :
    ∑ P ∈ Paths m T B, x ^ f P * y ^ g P =
      ∑ p ∈ range N ×ˢ range N, (cnt m T B f g p.1 p.2 : R) * (x ^ p.1 * y ^ p.2) := by
  rw [← sum_fiberwise_of_maps_to (g := fun P => (f P, g P)) (t := range N ×ˢ range N)
    (fun P hP => by simpa using hf P hP)]
  refine sum_congr rfl fun p _ => ?_
  rw [cnt, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr ?_ fun P hP => ?_
  · ext P; simp [Prod.ext_iff]
  · have := (mem_filter.1 hP).2
    rw [this.1, this.2]

theorem Equi.sum_eq {m : ℕ} (h : Equi m T B) {R : Type*} [CommRing R] (x y : R) :
    ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ nc m P T =
      ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ ec m P T := by
  have h1 : ∀ P ∈ Paths m T B, ec m P B < m + 1 ∧ nc m P T < m + 1 ∧ ec m P T < m + 1 := by
    intro P hP
    have h2 := (mem_Paths.1 hP).1
    have h3 := card_le_card h2
    rw [card_range] at h3
    have h4 := ec_le m (Q := B) h2
    have h5 := ec_le m (Q := T) h2
    have h6 := nc_le m P T
    omega
  rw [sum_eq_cnt x y m _ _ (m + 1) fun P hP => ⟨(h1 P hP).1, (h1 P hP).2.1⟩,
    sum_eq_cnt x y m _ _ (m + 1) fun P hP => ⟨(h1 P hP).1, (h1 P hP).2.2⟩]
  exact sum_congr rfl fun p _ => by rw [h]

theorem sum_left_curve {R : Type*} [CommRing R] {x y : R} (hxy : x + y = x * y) {m : ℕ}
    (hR : Region m T B) (hm : m = 2 * T.card) :
    ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ nc m P T = (x * y) ^ T.card := by
  have h1 := contact_formula (y - 1) (x - 1) hR
  simp only [add_sub_cancel] at h1
  have h2 : (y - 1) * (x - 1) = 1 := by linear_combination -hxy
  rw [h1]
  have h3 : ∀ A ∈ (range m).powerset, (y - 1) ^ (T.card - rk m T B A) *
      (x - 1) ^ (A.card - rk m T B A) = (y - 1) ^ T.card * (x - 1) ^ A.card := by
    intro A _
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (rk_le (T := T) (B := B) m A)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (rk_le_card (T := T) (B := B) m A)
    generalize rk m T B A = k at ha hb
    rw [ha, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, pow_add, pow_add]
    have h4 : (y - 1) ^ k * (x - 1) ^ k = 1 := by rw [← mul_pow, h2, one_pow]
    linear_combination (-(y - 1) ^ a * (x - 1) ^ b) * h4
  rw [sum_congr rfl h3, ← mul_sum]
  have h5 : ∑ A ∈ (range m).powerset, (x - 1) ^ A.card = x ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow (x - 1) 1 (range m)
    simpa using this
  rw [h5, hm, pow_mul, ← mul_pow]
  congr 1
  linear_combination -x * hxy

open PowerSeries in
/-- The generating function of (bottom, top) on the curve `x + y = x * y`. -/
def OnCurve (m : ℕ) (T B : Finset ℕ) : Prop :=
  ∀ x y : ℤ⟦X⟧, x + y = x * y →
    ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ ec m P T = (x * y) ^ T.card

lemma Equi.onCurve {m : ℕ} (h : Equi m T B) (hR : Region m T B) (hm : m = 2 * T.card) :
    OnCurve m T B := fun x y hxy => by rw [← h.sum_eq, sum_left_curve hxy hR hm]

lemma V_end {R : Type*} [CommRing R] (x y : R) (m : ℕ) :
    V T B x y m T.card = ∑ P ∈ Paths m T B, x ^ ec m P B * y ^ ec m P T := by
  rw [V, W, ← Paths_eq]
  refine sum_congr rfl fun P _ => ?_
  rw [wt, ec, ec, ← prod_const, ← prod_const, prod_filter, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ P <;> simp [hj, eBT]

/-! ### The end case -/

open PowerSeries in
/-- There are power series `x` and `y` of order one with `x + y = x * y`. -/
lemma exists_curve : ∃ q : ℤ⟦X⟧, constantCoeff q = -1 ∧
    (X : ℤ⟦X⟧) + X * q = X * (X * q) := by
  refine ⟨-mk 1, by simp, ?_⟩
  have h := mk_one_mul_one_sub_eq_one ℤ
  linear_combination (-X : ℤ⟦X⟧) * h

/-- If `T` starts with `(NE)^r`, then it does not continue with `NN`, unless there is a column of
height one behind this point. -/
theorem no_break {m r : ℕ} (hR : Region m T B) (hF : OnCurve m T B) (hlen : m = 2 * T.card)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i)
    (hT : ∀ i ≤ 2 * r, ht T i = (i + 1) / 2) (hm : 2 * r + 2 ≤ m)
    (hN : ∀ k, r < k → 2 * k + 2 ≤ m → ht B (2 * k) = k → ht T (2 * k + 2) = k + 1 → False) :
    ht T (2 * r + 2) = r + 1 := by
  by_contra hne
  have h2 : ht T (2 * r + 2) = r + 2 := by
    have h3 := dT (2 * r + 2) hm
    have h4 := ht_lip T (show 2 * r ≤ 2 * r + 2 by omega)
    have h5 := hT (2 * r) le_rfl
    omega
  obtain ⟨q, hq, hxy⟩ := exists_curve
  have hn : r + 2 ≤ T.card := by
    have := ht_mono T hm
    rw [ht_eq_card hR.subT] at this
    omega
  obtain ⟨c, hc, hc'⟩ := V_high (u := (PowerSeries.X : PowerSeries ℤ)) hxy dvd_rfl
    (dvd_mul_right _ _) hR dT dB hT hm h2 hN m le_rfl T.card (by omega) hR.reg_end
  have hc1 := hc' (by omega) (by omega)
  rw [V_end, hF _ _ hxy] at hc
  have h3 : (PowerSeries.X : PowerSeries ℤ) ^ (2 * r + 1) ∣
      (PowerSeries.X * (PowerSeries.X * q)) ^ T.card := by
    refine (pow_dvd_pow _ (show 2 * r + 1 ≤ 2 * T.card by omega)).trans ⟨q ^ T.card, ?_⟩
    ring
  have h4 := (dvd_sub_right h3).1 hc
  have h5 : (PowerSeries.X : PowerSeries ℤ) ^ r * (PowerSeries.X * q) ^ r * (c : PowerSeries ℤ) =
      PowerSeries.X ^ (2 * r) * (q ^ r * (c : PowerSeries ℤ)) := by
    rw [mul_pow, two_mul, pow_add]; ring
  have h6 := PowerSeries.X_pow_dvd_iff.1 h4 (0 + 2 * r) (by omega)
  rw [h5, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    map_pow, hq, map_natCast] at h6
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact absurd h7 (pow_ne_zero _ (by norm_num))
  · have : c = 0 := by exact_mod_cast h7
    omega

/-- **The end case**: if `T` starts with `NE` and there is no other column of height one, then
`T = (NE)^n`. -/
theorem end_case {m : ℕ} (hR : Region m T B) (hF : OnCurve m T B) (hlen : m = 2 * T.card)
    (dT : ∀ i ≤ m, i ≤ 2 * ht T i) (dB : ∀ i ≤ m, 2 * ht B i ≤ i) (h1 : ht T 2 ≤ 1)
    (hN : ∀ k, 0 < k → 2 * k + 2 ≤ m → ht B (2 * k) = k → ht T (2 * k + 2) = k + 1 → False) :
    T = evens T.card := by
  have key : ∀ r, 2 * r ≤ m → ∀ i ≤ 2 * r, ht T i = (i + 1) / 2 := by
    intro r
    induction r with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              simp
    | succ r ih =>
      intro hr i hi
      have ih := ih (by omega)
      have h2 : ht T (2 * r + 2) = r + 1 := by
        rcases Nat.eq_zero_or_pos r with rfl | h0
        · have := dT 2 (by omega)
          simp only [mul_zero, zero_add]
          omega
        · exact no_break hR hF hlen dT dB ih (by omega) fun k hk => hN k (by omega)
      rcases Nat.lt_or_ge (2 * r) i with h3 | h3
      · have h4 := dT i (by omega)
        have h5 := ht_mono T (show i ≤ 2 * r + 2 by omega)
        omega
      · exact ih i h3
  refine eq_evens (n := T.card) (hlen ▸ hR.subT) (fun k hk => ?_) fun k hk => ?_
  · rw [key k (by omega) _ le_rfl]; omega
  · have := dT (2 * k + 1) (by omega)
    omega

end Contacts
