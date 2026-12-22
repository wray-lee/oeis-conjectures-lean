import Proofs.LehmerChar_Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Root bound for the tail sum. If a single vincular pattern of length `k ≥ 4` is homomesic in `S_n`
and its mask is not `1…101`, then `n - k ≤ 4 * (k + 2) ^ 3`.

After division by a positive binomial coefficient and multiplication by `k! * (k + 1) * (k + 2)`,
the vanishing of the tail sum is an integer equation in `m = n - k` of degree at most two, with a
nonzero constant term and coefficients bounded by multiples of `D = (k + 1) * (k + 2)`.
-/

namespace LehmerHomomesy

/-- `blocksBefore m j ≤ j` for `j ≥ 1`. -/
lemma blocksBefore_le {m : ℕ → Bool} {j : ℕ} (hj : 1 ≤ j) : blocksBefore m j ≤ j := by
  unfold blocksBefore
  rw [if_neg (by omega : j ≠ 0)]
  have hcard := Finset.card_le_card (Finset.filter_subset (fun i => m i = false) (Finset.range (j - 1)))
  simp only [Finset.card_range] at hcard
  omega

/-! ### Integer equations -/

/-- A root of an affine equation with nonzero constant term. -/
lemma lin_root {b D m c T : ℤ} (hb : 1 ≤ b) (hm : 0 ≤ m) (hc0 : c ≠ 0) (hc : |c| ≤ D)
    (h : b * c + T * m = 0) : m ≤ b * D := by
  have hT : T ≠ 0 := by
    rintro rfl
    have h1 : b * c = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · omega
    · exact hc0 h2
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  have hb0 : 0 ≤ b := by omega
  have k1 := mul_le_mul_of_nonneg_left c1 hb0
  have k2 := mul_le_mul_of_nonneg_left c2 hb0
  rcases lt_or_gt_of_ne hT with hT | hT
  · have h3 := mul_le_mul_of_nonneg_right (show T ≤ -1 by omega) hm
    linarith
  · have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ T by omega) hm
    linarith

/-- A root of an equation of degree at most two with nonzero constant term. -/
lemma quad_root {b D m c T Q : ℤ} (hD : 1 ≤ D) (hb : 2 ≤ b) (hm : 0 ≤ m) (hc0 : c ≠ 0)
    (hc : |c| ≤ D) (hT : |T| ≤ 4 * D)
    (h : b * (b - 1) * c + b * T * m + Q * (m * (m - 1)) = 0) : m ≤ 4 * (b * D) + b := by
  have hbD : 0 ≤ b * D := mul_nonneg (by omega) (by omega)
  by_cases hQ : Q = 0
  · subst hQ
    have h1 : (b - 1) * c + T * m = 0 := by
      have h2 : b * ((b - 1) * c + T * m) = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (by omega)
    have h3 := lin_root (show 1 ≤ b - 1 by omega) hm hc0 hc h1
    linarith
  · by_contra hlt
    push Not at hlt
    have hm1 : 4 * (b * D) + b ≤ m - 1 := Int.le_sub_one_of_lt hlt
    obtain ⟨c1, c2⟩ := abs_le.mp hc
    obtain ⟨t1, t2⟩ := abs_le.mp hT
    have hbb : 0 ≤ b * (b - 1) := mul_nonneg (by omega) (by omega)
    have hbm : 0 ≤ b * m := mul_nonneg (by omega) hm
    have k1 := mul_le_mul_of_nonneg_left c1 hbb
    have k2 := mul_le_mul_of_nonneg_left c2 hbb
    have l1 := mul_le_mul_of_nonneg_left t1 hbm
    have l2 := mul_le_mul_of_nonneg_left t2 hbm
    have hmm : 0 ≤ m * (m - 1) := mul_nonneg hm (by linarith)
    have q := mul_le_mul_of_nonneg_left hm1 hm
    have e : b * ((b - 1) * D) < b * m := mul_lt_mul_of_pos_left (by linarith) (by omega)
    rcases lt_or_gt_of_ne hQ with hQ | hQ
    · have h3 := mul_le_mul_of_nonneg_right (show Q ≤ -1 by omega) hmm
      linarith
    · have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ Q by omega) hmm
      linarith

/-! ### From binomial coefficients to integer equations -/

/-- The affine shape. -/
lemma eq_lin {mm b : ℕ} (hb : 1 ≤ b) {F p q : ℚ} {C T : ℤ} (hp : F * p = C) (hq : F * q = T)
    (h : ((mm + b - 1).choose (b - 1) : ℚ) * p + ((mm + b - 1).choose b : ℚ) * q = 0) :
    (b : ℤ) * C + T * (mm : ℤ) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  rw [show mm + (t + 1) - 1 = mm + t by omega, show t + 1 - 1 = t by omega] at h
  have hch : ((t : ℚ) + 1) * ((mm + t).choose (t + 1) : ℚ) = (mm : ℚ) * ((mm + t).choose t : ℚ) := by
    exact_mod_cast choose_succ_mul mm t
  have hg : ((mm + t).choose t : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : t ≤ mm + t)).ne'
  have hz : ((mm + t).choose t : ℚ) * (((t : ℚ) + 1) * C + T * mm) = 0 := by
    rw [← hp, ← hq]
    linear_combination (((t : ℚ) + 1) * F) * h - F * q * hch
  have h2 := (mul_eq_zero.mp hz).resolve_left hg
  exact_mod_cast h2

/-- The quadratic shape. -/
lemma eq_quad {mm b : ℕ} (hb : 2 ≤ b) {F p q r : ℚ} {C T Q : ℤ} (hp : F * p = C) (hq : F * q = T)
    (hr : F * r = Q)
    (h : ((mm + b - 2).choose (b - 2) : ℚ) * p + ((mm + b - 2).choose (b - 1) : ℚ) * q +
      ((mm + b - 2).choose b : ℚ) * r = 0) :
    (b : ℤ) * ((b : ℤ) - 1) * C + (b : ℤ) * T * (mm : ℤ) + Q * ((mm : ℤ) * ((mm : ℤ) - 1)) = 0 := by
  obtain ⟨-, h1, h2⟩ := choose_three_form mm b hb
  have hb1 : ((b : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    intro h0
    linarith
  have hb0 : (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    intro h0
    linarith
  have h1' : ((b : ℚ) - 1) * ((mm + b - 2).choose (b - 1) : ℚ) =
      mm * ((mm + b - 2).choose (b - 2) : ℚ) := by
    rw [h1]
    field_simp
  have h2' : (b : ℚ) * ((b : ℚ) - 1) * ((mm + b - 2).choose b : ℚ) =
      mm * ((mm : ℚ) - 1) * ((mm + b - 2).choose (b - 2) : ℚ) := by
    rw [h2]
    field_simp
  have hg : ((mm + b - 2).choose (b - 2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 2 ≤ mm + b - 2)).ne'
  have hz : ((mm + b - 2).choose (b - 2) : ℚ) *
      ((b : ℚ) * ((b : ℚ) - 1) * C + b * T * mm + Q * (mm * ((mm : ℚ) - 1))) = 0 := by
    rw [← hp, ← hq, ← hr]
    linear_combination ((b : ℚ) * ((b : ℚ) - 1) * F) * h - (b : ℚ) * F * q * h1' - F * r * h2'
  have h3 := (mul_eq_zero.mp hz).resolve_left hg
  exact_mod_cast h3

/-! ### The scaled coefficients -/

/-- `k! * D * patCoeff pat S` is the integer `coeffInt pat S`. -/
lemma scaled_coeffInt {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hS2 : 2 ≤ S.card) :
    ((k.factorial : ℚ) * (scaleD k : ℚ)) * patCoeff pat S = (coeffInt pat S : ℚ) := by
  obtain ⟨M, hM⟩ := scaled_eq_matchSum hk pat S hS4 hS2
  have h : coeffInt pat S = M := by
    unfold coeffInt
    rw [hM]
    exact Int.floor_intCast M
  rw [h, hM]

lemma abs_coeffInt_le {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) (S : Finset ℕ)
    (hS4 : ∀ t ∈ S, t < 4) (hS2 : 2 ≤ S.card) : |coeffInt pat S| ≤ (scaleD k : ℤ) := by
  have h := coeffInt_le hk pat S hS4 hS2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

lemma coeffInt_full_ne_zero {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    coeffInt pat {0, 1, 2, 3} ≠ 0 := by
  intro h0
  have h := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  rw [h0, Int.cast_zero] at h
  have hF : ((k.factorial : ℚ) * (scaleD k : ℚ)) ≠ 0 := by
    have h1 : 0 < scaleD k := by unfold scaleD; positivity
    have h2 := Nat.factorial_pos k
    positivity
  exact patCoeff_full_ne_zero hk pat ((mul_eq_zero.mp h).resolve_left hF)

lemma coeffInt_full_add_ne_zero {k : ℕ} (hk : 4 ≤ k) (pat : Equiv.Perm (Fin k)) :
    coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3} ≠ 0 := by
  intro h0
  have h1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have h2 := scaled_coeffInt hk pat {0, 2, 3} (by decide) (by decide)
  have h0q : (coeffInt pat {0, 1, 2, 3} : ℚ) + (coeffInt pat {0, 2, 3} : ℚ) = 0 := by exact_mod_cast h0
  have h : ((k.factorial : ℚ) * (scaleD k : ℚ)) *
      (patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3}) = 0 := by
    rw [mul_add, h1, h2, h0q]
  have hF : ((k.factorial : ℚ) * (scaleD k : ℚ)) ≠ 0 := by
    have h1 : 0 < scaleD k := by unfold scaleD; positivity
    have h2 := Nat.factorial_pos k
    positivity
  exact patCoeff_full_add_023_ne_zero hk pat ((mul_eq_zero.mp h).resolve_left hF)

/-! ### The four shapes -/

/-- `x = 1`, `w = 0`. -/
lemma root_bound_xt_wf {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hx : adj ⟨k - 3, by omega⟩ = true)
    (hw : adj ⟨k - 4, by omega⟩ = false)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ((n - k : ℕ) : ℤ) ≤ (blocksBefore (maskOf adj) (k - 3) : ℤ) * (scaleD k : ℤ) := by
  have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
  rw [sum_eq_x_true_w_false (by omega) hk hn pat adj hx hw] at hz
  have hb : 1 ≤ blocksBefore (maskOf adj) (k - 3) := blocksBefore_pos (by omega)
  have f1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have f2 := scaled_coeffInt hk pat {1, 2, 3} (by decide) (by decide)
  have f3 := scaled_coeffInt hk pat {0, 1, 2} (by decide) (by decide)
  have c0 := coeffInt_full_ne_zero hk pat
  have c1 := abs_coeffInt_le hk pat {0, 1, 2, 3} (by decide) (by decide)
  by_cases hy : adj ⟨k - 2, by omega⟩ = true
  · rw [if_pos hy, mul_one] at hz
    have h := eq_lin (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 1, 2})
      (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 1, 2}) hb f1
      (by rw [mul_add, f2, f3]; push_cast; ring) (by linear_combination hz)
    exact lin_root (by exact_mod_cast hb) (Int.natCast_nonneg _) c0 c1 h
  · rw [if_neg hy, mul_zero, mul_zero, add_zero] at hz
    exact lin_root (by exact_mod_cast hb) (Int.natCast_nonneg _) c0 c1 (eq_lin hb f1 f2 hz)

/-- `x = 0`, `w = 1`, a single block before the gap, `y = 0`. -/
lemma root_bound_b1 {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hx : adj ⟨k - 3, by omega⟩ = false)
    (hw : adj ⟨k - 4, by omega⟩ = true) (hy : adj ⟨k - 2, by omega⟩ = false)
    (hb : blocksBefore (maskOf adj) (k - 2) = 1)
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ((n - k : ℕ) : ℤ) ≤ 2 * (scaleD k : ℤ) + 1 := by
  have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
  rw [sum_eq_x_false_w_true_b1 (by omega) hk hn pat adj hx hw hy hb] at hz
  have f1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have f2 := scaled_coeffInt hk pat {0, 2, 3} (by decide) (by decide)
  have f3 := scaled_coeffInt hk pat {2, 3} (by decide) (by decide)
  have c1 := abs_coeffInt_le hk pat {0, 1, 2, 3} (by decide) (by decide)
  have c2 := abs_coeffInt_le hk pat {0, 2, 3} (by decide) (by decide)
  by_cases hm : 1 ≤ n - k
  · rw [if_pos hm] at hz
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hn
    have h : (1 : ℤ) * (coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3}) +
        coeffInt pat {2, 3} * (((n - k : ℕ) : ℤ) - 1) = 0 := by
      have hq : (1 : ℚ) * ((coeffInt pat {0, 1, 2, 3} : ℚ) + coeffInt pat {0, 2, 3}) +
          coeffInt pat {2, 3} * (((n - k : ℕ) : ℚ) - 1) = 0 := by
        rw [← f1, ← f2, ← f3, hcast]
        linear_combination ((k.factorial : ℚ) * (scaleD k : ℚ)) * hz
      exact_mod_cast hq
    have h2 := lin_root (D := 2 * (scaleD k : ℤ)) le_rfl (by omega)
      (coeffInt_full_add_ne_zero hk pat)
      ((abs_add_le _ _).trans (by linarith)) h
    linarith
  · have h0 : n - k = 0 := by omega
    rw [h0]
    positivity

/-- `x = 0` and at least two blocks before the gap. -/
lemma root_bound_xf {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool) (hx : adj ⟨k - 3, by omega⟩ = false)
    (hb : 2 ≤ blocksBefore (maskOf adj) (k - 2))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ((n - k : ℕ) : ℤ) ≤ 4 * ((blocksBefore (maskOf adj) (k - 2) : ℤ) * (scaleD k : ℤ)) +
      (blocksBefore (maskOf adj) (k - 2) : ℤ) := by
  have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
  have f1 := scaled_coeffInt hk pat {0, 1, 2, 3} (by decide) (by decide)
  have f2 := scaled_coeffInt hk pat {0, 2, 3} (by decide) (by decide)
  have f3 := scaled_coeffInt hk pat {1, 2, 3} (by decide) (by decide)
  have f4 := scaled_coeffInt hk pat {0, 1, 2} (by decide) (by decide)
  have f5 := scaled_coeffInt hk pat {2, 3} (by decide) (by decide)
  have f6 := scaled_coeffInt hk pat {1, 2} (by decide) (by decide)
  have c0 := coeffInt_full_ne_zero hk pat
  have c1 := abs_coeffInt_le hk pat {0, 1, 2, 3} (by decide) (by decide)
  have c2 := abs_le.mp (abs_coeffInt_le hk pat {0, 2, 3} (by decide) (by decide))
  have c3 := abs_le.mp (abs_coeffInt_le hk pat {1, 2, 3} (by decide) (by decide))
  have c4 := abs_le.mp (abs_coeffInt_le hk pat {0, 1, 2} (by decide) (by decide))
  have c1' := abs_le.mp c1
  have hD : (1 : ℤ) ≤ (scaleD k : ℤ) := by
    have h1 : 0 < scaleD k := by unfold scaleD; positivity
    exact_mod_cast h1
  have hb2 : (2 : ℤ) ≤ (blocksBefore (maskOf adj) (k - 2) : ℤ) := by exact_mod_cast hb
  have hm0 : (0 : ℤ) ≤ ((n - k : ℕ) : ℤ) := Int.natCast_nonneg _
  -- the first two rows of Pascal's triangle at the tail
  have hpas : ((n - k + blocksBefore (maskOf adj) (k - 2) - 1).choose
      (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) =
      ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
        (blocksBefore (maskOf adj) (k - 2) - 2) : ℚ) +
      ((n - k + blocksBefore (maskOf adj) (k - 2) - 2).choose
        (blocksBefore (maskOf adj) (k - 2) - 1) : ℚ) := by
    generalize blocksBefore (maskOf adj) (k - 2) = b at hb
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
    rw [show n - k + (t + 2) - 1 = (n - k + t) + 1 by omega,
      show n - k + (t + 2) - 2 = n - k + t by omega, show t + 2 - 1 = t + 1 by omega,
      show t + 2 - 2 = t by omega]
    exact_mod_cast Nat.choose_succ_succ (n - k + t) t
  by_cases hw : adj ⟨k - 4, by omega⟩ = true
  · rw [sum_eq_x_false_w_true (by omega) hk hn pat adj hx hw hb, hpas] at hz
    by_cases hy : adj ⟨k - 2, by omega⟩ = true
    · by_cases hm : 1 ≤ n - k
      · rw [if_pos hm, if_pos hy, mul_one, mul_one] at hz
        refine quad_root hD hb2 hm0 c0 c1 ?_
          (eq_quad hb (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
            (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
            (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
            (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
            (by rw [mul_add, mul_add, f1, f2, f4]; push_cast; ring)
            (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz))
        exact abs_le.mpr ⟨by linarith [c1'.1, c2.1, c4.1], by linarith [c1'.2, c2.2, c4.2]⟩
      · have h0 : n - k = 0 := by omega
        rw [h0]
        positivity
    · simp only [if_neg hy, ite_self, mul_zero, add_zero] at hz
      refine quad_root hD hb2 hm0 c0 c1 ?_
        (eq_quad hb (q := patCoeff pat {0, 1, 2, 3} + patCoeff pat {0, 2, 3})
          (T := coeffInt pat {0, 1, 2, 3} + coeffInt pat {0, 2, 3}) f1
          (by rw [mul_add, f1, f2]; push_cast; ring) f5 (by linear_combination hz))
      exact abs_le.mpr ⟨by linarith [c1'.1, c2.1], by linarith [c1'.2, c2.2]⟩
  · rw [Bool.not_eq_true] at hw
    rw [sum_eq_x_false_w_false (by omega) hk hn pat adj hx hw hb] at hz
    by_cases hy : adj ⟨k - 2, by omega⟩ = true
    · rw [if_pos hy, mul_one, mul_one] at hz
      refine quad_root hD hb2 hm0 c0 c1 ?_
        (eq_quad hb (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3} + patCoeff pat {0, 1, 2})
          (r := patCoeff pat {2, 3} + patCoeff pat {1, 2})
          (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3} + coeffInt pat {0, 1, 2})
          (Q := coeffInt pat {2, 3} + coeffInt pat {1, 2}) f1
          (by rw [mul_add, mul_add, f3, f2, f4]; push_cast; ring)
          (by rw [mul_add, f5, f6]; push_cast; ring) (by linear_combination hz))
      exact abs_le.mpr ⟨by linarith [c3.1, c2.1, c4.1], by linarith [c3.2, c2.2, c4.2]⟩
    · simp only [if_neg hy, mul_zero, add_zero] at hz
      refine quad_root hD hb2 hm0 c0 c1 ?_
        (eq_quad hb (q := patCoeff pat {1, 2, 3} + patCoeff pat {0, 2, 3})
          (T := coeffInt pat {1, 2, 3} + coeffInt pat {0, 2, 3}) f1
          (by rw [mul_add, f3, f2]; push_cast; ring) f5 (by linear_combination hz))
      exact abs_le.mpr ⟨by linarith [c3.1, c2.1], by linarith [c3.2, c2.2]⟩

/-! ### The bound -/

/-- If the first `k - 2` positions form one block, all their mask bits are `true`. -/
lemma adj_true_of_blocks_one {k : ℕ} (hk : 4 ≤ k) (adj : Fin (k - 1) → Bool)
    (hb : blocksBefore (maskOf adj) (k - 2) = 1) (i : Fin (k - 1)) (hi : i.1 + 3 < k) :
    adj i = true := by
  unfold blocksBefore at hb
  rw [if_neg (by omega : k - 2 ≠ 0)] at hb
  have hcard : ((Finset.range (k - 2 - 1)).filter fun j => maskOf adj j = false).card = 0 := by omega
  have he := Finset.card_eq_zero.mp hcard
  by_contra hne
  rw [Bool.not_eq_true] at hne
  have hmem : i.1 ∈ (Finset.range (k - 2 - 1)).filter (fun j => maskOf adj j = false) := by
    rw [Finset.mem_filter, maskOf_apply adj i.2]
    exact ⟨Finset.mem_range.mpr (by omega), hne⟩
  rw [he] at hmem
  exact Finset.notMem_empty _ hmem

/-- Explicit form of the root bound. -/
theorem root_bound_sharp {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    ((n - k : ℕ) : ℤ) ≤ 4 * (((k : ℤ) - 2) * (scaleD k : ℤ)) + ((k : ℤ) - 2) := by
  have hD : (1 : ℤ) ≤ (scaleD k : ℤ) := by
    have h1 : 0 < scaleD k := by unfold scaleD; positivity
    exact_mod_cast h1
  have hk' : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hbk : (blocksBefore (maskOf adj) (k - 2) : ℤ) ≤ (k : ℤ) - 2 := by
    have h := blocksBefore_le (m := maskOf adj) (j := k - 2) (by omega)
    omega
  have hbk' : (blocksBefore (maskOf adj) (k - 3) : ℤ) ≤ (k : ℤ) - 2 := by
    have h := blocksBefore_le (m := maskOf adj) (j := k - 3) (by omega)
    omega
  have hkD : 0 ≤ ((k : ℤ) - 2) * (scaleD k : ℤ) := mul_nonneg (by omega) (by omega)
  cases hx : adj ⟨k - 3, by omega⟩ with
  | true =>
    cases hw : adj ⟨k - 4, by omega⟩ with
    | true =>
      exfalso
      by_cases hy : adj ⟨k - 2, by omega⟩ = true
      · refine endBlock4_single_not_homomesic hk hn pat adj ?_ hhom
        intro i hi
        have hi1 : i.1 = k - 4 ∨ i.1 = k - 3 ∨ i.1 = k - 2 := by omega
        rcases hi1 with h | h | h
        · rw [show i = ⟨k - 4, by omega⟩ from Fin.ext h]; exact hw
        · rw [show i = ⟨k - 3, by omega⟩ from Fin.ext h]; exact hx
        · rw [show i = ⟨k - 2, by omega⟩ from Fin.ext h]; exact hy
      · have hz := sum_tailCoeff_eq_zero_of_homomesic (by omega : 4 ≤ n) pat adj hhom
        rw [sum_eq_xw_true (by omega) hk hn pat adj hx hw, if_neg hy, add_zero] at hz
        have hb : 1 ≤ blocksBefore (maskOf adj) (k - 2) := blocksBefore_pos (by omega)
        refine mul_ne_zero ?_ (patCoeff_full_ne_zero hk pat) hz
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
    | false =>
      have h := root_bound_xt_wf hk hn pat adj hx hw hhom
      have h2 := mul_le_mul_of_nonneg_right hbk' (by omega : (0 : ℤ) ≤ (scaleD k : ℤ))
      linarith
  | false =>
    by_cases hb1 : blocksBefore (maskOf adj) (k - 2) = 1
    · have hall := adj_true_of_blocks_one hk adj hb1
      have hy : adj ⟨k - 2, by omega⟩ = false := by
        by_contra hne
        rw [Bool.not_eq_false] at hne
        exact hadj ⟨hall, hx, hne⟩
      have h := root_bound_b1 hk hn pat adj hx (hall ⟨k - 4, by omega⟩ (by simp only; omega)) hy hb1 hhom
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℤ) ≤ (k : ℤ) - 2)
        (by omega : (0 : ℤ) ≤ (scaleD k : ℤ))
      linarith
    · have hb0 : 1 ≤ blocksBefore (maskOf adj) (k - 2) := blocksBefore_pos (by omega)
      have h := root_bound_xf hk hn pat adj hx (by omega) hhom
      have h2 := mul_le_mul_of_nonneg_right hbk (by omega : (0 : ℤ) ≤ (scaleD k : ℤ))
      linarith

/-- If a single pattern with mask different from `1…101` is homomesic, then
`n - k ≤ 4 * (k + 2) ^ 3`. -/
theorem root_bound_of_homomesic {n k : ℕ} (hk : 4 ≤ k) (hn : k ≤ n) (pat : Equiv.Perm (Fin k))
    (adj : Fin (k - 1) → Bool)
    (hadj : ¬ ((∀ i : Fin (k - 1), i.1 + 3 < k → adj i = true) ∧ adj ⟨k - 3, by omega⟩ = false ∧
      adj ⟨k - 2, by omega⟩ = true))
    (hhom : IsHomomesicZ (fun σ : Equiv.Perm (Fin n) => (occGen pat adj σ : ℤ))) :
    n - k ≤ 4 * (k + 2) ^ 3 := by
  have h := root_bound_sharp hk hn pat adj hadj hhom
  have hD : (scaleD k : ℤ) = ((k : ℤ) + 1) * ((k : ℤ) + 2) := by unfold scaleD; push_cast; ring
  rw [hD] at h
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
  have h2 : ((n - k : ℕ) : ℤ) ≤ 4 * ((k : ℤ) + 2) ^ 3 := by nlinarith [mul_nonneg hk0 hk0]
  exact_mod_cast h2

end LehmerHomomesy
